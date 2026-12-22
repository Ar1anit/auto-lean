//! Runs the source code and its Lean model on the same inputs.
//!
//! Lean proves theorems about the model, not about the source code. If the model
//! quietly repairs a bug, everything can be proven and the code is still wrong. So
//! every function that has a model is called on up to 100 inputs, the model is
//! evaluated on the same ones, and the results have to be equal.
//!
//! This is a test, not a proof. It catches models that behave differently on small,
//! extreme or random inputs, but a rare difference can go unnoticed.

mod inputs;
mod runner;
mod signature;

use std::fmt;
use std::time::Duration;

use tokio::time::timeout;

use super::{SourceLanguage, same_function, source_functions};
use crate::lean::{Definition, LeanChecker, LeanError, Spec};
use inputs::{Value, inputs};
use runner::{Observed, Outcome, Program};
use signature::Signature;

const PRELUDE: &str = include_str!("prelude.lean");
/// Names the comparison uses in the Lean file. A spec must not contain them.
pub(super) const RESERVED: [&str; 2] = ["AutoLeanCompare", "@auto-lean"];

/// How long Lean may take for the calls, on top of the time it needed for the spec.
const LEAN_LIMIT: Duration = Duration::from_secs(5);
/// If the calls are too much for Lean, only those up to this size are tried again.
const SMALLER: [u128; 2] = [1000, 20];
/// At most this many differences are reported for a model.
const MAX_MISMATCHES: usize = 3;
const MAX_NOTES: usize = 5;
/// Longer results are cut when they are shown.
const MAX_SHOWN: usize = 200;

/// How the functions of a source file relate to their Lean models.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comparison {
    /// Every function that has a model, in the order of the file.
    pub functions: Vec<ComparedFunction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComparedFunction {
    /// The name in the source file.
    pub name: String,
    pub result: Compared,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Compared {
    Agrees {
        /// On how many inputs the model did what the code does. At least one.
        inputs: usize,
        /// Sentences about inputs where that cannot be said, because the code raises
        /// an exception, for example.
        notes: Vec<String>,
    },
    /// Whether the model does what the code does is unknown, for this reason.
    NotCompared(String),
}

/// An input on which the model does not do what the code does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mismatch {
    /// The call, such as `midpoint(1, 0)`.
    pub call: String,
    /// What the code returns.
    pub code: String,
    /// What the model returns, or why it cannot be run.
    pub model: Result<String, String>,
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} returns {}, but the model ", self.call, self.code)?;
        match &self.model {
            Ok(result) => write!(f, "returns {result}"),
            Err(reason) => write!(f, "cannot be run: {reason}"),
        }
    }
}

/// Compares every function of `source` with its model in `spec`, which Lean has
/// accepted within `lean_time`. The inner error lists the differences.
pub(super) async fn compare(
    lean: &dyn LeanChecker,
    source: &str,
    language: SourceLanguage,
    spec: &Spec,
    lean_time: Duration,
    lean_runs: &mut usize,
) -> Result<Result<Comparison, Vec<Mismatch>>, LeanError> {
    let definitions = spec.definitions();
    let functions = modelled_functions(source, language, &definitions);
    let callable: Vec<_> = functions
        .iter()
        .filter_map(|function| Some((function.name.as_str(), function.signature.as_ref().ok()?)))
        .collect();
    let program = match language {
        _ if callable.is_empty() => Err("no function can be called".to_string()),
        SourceLanguage::Python => Program::python(source).await,
        SourceLanguage::Rust => Program::rust(source, &callable).await,
    };
    let literals = signature::literals(source, language);

    let mut compared = Vec::new();
    let mut mismatches = Vec::new();
    for function in functions {
        let mut results = Vec::new();
        match function.observe(&program, &literals).await {
            Err(reason) => results.push(Compared::NotCompared(reason)),
            Ok(cases) => {
                for model in &function.models {
                    let mut run = ModelRun {
                        lean,
                        spec,
                        model,
                        signed: function.has_signed_result(),
                        language,
                        cases: &cases,
                        answers: vec![None; cases.len()],
                    };
                    match run.evaluate(lean_time + LEAN_LIMIT, lean_runs).await? {
                        Err(reason) => results.push(Compared::NotCompared(reason)),
                        Ok(()) => match judge(&function.name, language, &cases, &run.answers) {
                            Ok(result) => results.push(result),
                            Err(found) => mismatches.extend(found),
                        },
                    }
                }
            }
        }
        // If there are several models, theorems may be about any of them.
        let weakest = results.into_iter().min_by_key(|result| match result {
            Compared::NotCompared(_) => 0,
            Compared::Agrees { inputs, .. } => *inputs,
        });
        compared.extend(weakest.map(|result| ComparedFunction {
            name: function.name,
            result,
        }));
    }
    Ok(if mismatches.is_empty() {
        Ok(Comparison {
            functions: compared,
        })
    } else {
        Err(mismatches)
    })
}

/// A function of the source file that has a model.
struct Function<'a> {
    name: String,
    /// Usually one.
    models: Vec<&'a Definition>,
    /// How to call the function, or why that is not possible.
    signature: Result<Signature, String>,
}

fn modelled_functions<'a>(
    source: &str,
    language: SourceLanguage,
    definitions: &'a [Definition],
) -> Vec<Function<'a>> {
    let refusal = match language {
        SourceLanguage::Python => None,
        SourceLanguage::Rust => signature::refusal(source),
    };
    let mut functions: Vec<Function<'a>> = Vec::new();
    for function in source_functions(source, language) {
        let models: Vec<_> = definitions
            .iter()
            .filter(|definition| same_function(&definition.name, &function.name))
            .collect();
        let Some(first) = models.first() else {
            continue;
        };
        if functions.iter().any(|known| known.name == function.name) {
            continue;
        }
        let has_bit_vectors = models
            .iter()
            .any(|model| model.signature.iter().any(|word| word == "BitVec"));
        let signature = match &refusal {
            Some(reason) => Err(reason.clone()),
            None => signature::signature(source, language, &function.name, &first.signature),
        };
        let signature = signature.and_then(|signature| match signature.signed_result {
            None if has_bit_vectors => Err("it is unclear whether its result is signed".into()),
            _ => Ok(signature),
        });
        functions.push(Function {
            name: function.name,
            models,
            signature,
        });
    }
    functions
}

impl Function<'_> {
    fn has_signed_result(&self) -> bool {
        let signature = self.signature.as_ref().ok();
        signature
            .and_then(|found| found.signed_result)
            .unwrap_or(false)
    }

    /// What the code does on the inputs chosen for it, or why there is nothing to
    /// compare.
    async fn observe(
        &self,
        program: &Result<Program, String>,
        literals: &[u128],
    ) -> Result<Vec<Case>, String> {
        let signature = self.signature.as_ref().map_err(String::clone)?;
        let program = program.as_ref().map_err(String::clone)?;
        let inputs = inputs(&signature.parameters, literals);
        let observed = program.run(&self.name, &inputs).await?;
        let cases: Vec<_> = inputs
            .into_iter()
            .zip(observed)
            .map(|(input, observed)| Case { input, observed })
            .collect();
        if cases.iter().any(Case::has_result) {
            Ok(cases)
        } else {
            Err(without_result(&cases))
        }
    }
}

/// One input and what the code does with it.
struct Case {
    input: Vec<Value>,
    observed: Observed,
}

impl Case {
    fn call(&self, function: &str, language: SourceLanguage) -> String {
        let arguments = self.input.iter().map(|value| value.readable(language));
        let arguments: Vec<_> = arguments.collect();
        shorten(&format!("{function}({})", arguments.join(", ")))
    }

    fn magnitude(&self) -> u128 {
        self.input.iter().map(Value::magnitude).max().unwrap_or(0)
    }

    fn has_result(&self) -> bool {
        matches!(&self.observed.outcome, Outcome::Value(text) if text != "none")
    }

    /// Whether to evaluate the model on this input. Lean interprets the model, which
    /// can take a hundred times as long as running compiled code.
    fn suits_lean(&self, language: SourceLanguage) -> bool {
        let limit = match language {
            SourceLanguage::Python => Duration::from_millis(50),
            SourceLanguage::Rust => Duration::from_millis(5),
        };
        let ended = matches!(
            self.observed.outcome,
            Outcome::Value(_) | Outcome::Fails { .. }
        );
        ended && self.observed.duration < limit
    }
}

/// Why there is nothing to compare if the code never returned a value.
fn without_result(cases: &[Case]) -> String {
    let find = |wanted: fn(&Outcome) -> bool| {
        let mut outcomes = cases.iter().map(|case| &case.observed.outcome);
        outcomes.find(|outcome| wanted(outcome))
    };
    let telling = find(|outcome| matches!(outcome, Outcome::Value(_)))
        .or_else(|| find(|outcome| matches!(outcome, Outcome::Incomparable(_))))
        .or_else(|| find(|_| true));
    match telling {
        Some(Outcome::Value(_)) => "it never returned a value".to_string(),
        Some(Outcome::Incomparable(what)) => {
            format!("it returns {what}, which cannot be compared")
        }
        Some(Outcome::Fails { message, .. }) => format!(
            "it failed on every input it was tried on ({})",
            shorten(message)
        ),
        Some(Outcome::Exhausted(what)) => format!("it {what}"),
        _ => "it does not finish in time".to_string(),
    }
}

/// What Lean says about one input: the model's result, or why it cannot be run.
/// `None` if Lean did not get that far.
type Answer = Option<Result<String, String>>;

/// The evaluation of one model.
struct ModelRun<'a> {
    lean: &'a dyn LeanChecker,
    spec: &'a Spec,
    model: &'a Definition,
    signed: bool,
    language: SourceLanguage,
    cases: &'a [Case],
    /// One for every case.
    answers: Vec<Answer>,
}

impl ModelRun<'_> {
    /// Fills in the answers. The inner error says why there are none at all.
    async fn evaluate(
        &mut self,
        limit: Duration,
        lean_runs: &mut usize,
    ) -> Result<Result<(), String>, LeanError> {
        let mut asked: Vec<usize> = (0..self.cases.len())
            .filter(|&at| self.cases[at].suits_lean(self.language))
            .collect();
        // Everything Lean has printed is lost if a call hangs or crashes.
        for largest in [u128::MAX].into_iter().chain(SMALLER) {
            let before = asked.len();
            asked.retain(|&at| self.answers[at].is_none() && self.cases[at].magnitude() <= largest);
            if asked.is_empty() || (asked.len() == before && largest < u128::MAX) {
                continue;
            }
            *lean_runs += 1;
            let (file, first_line) = self.file(&asked);
            let Ok(output) = timeout(limit, self.lean.check(&file)).await else {
                continue;
            };
            let output = output?;
            for line in output.stdout.lines() {
                if let Some((at, text)) = printed(line) {
                    if let Some(answer) = self.answers.get_mut(at) {
                        *answer = Some(Ok(text.to_string()));
                    }
                }
            }
            for error in output.diagnostics().iter().filter(|found| found.is_error()) {
                if error.line <= PRELUDE.lines().count() {
                    return Ok(Err(format!(
                        "this version of Lean does not accept the code that runs the model ({})",
                        shorten(error.summary())
                    )));
                }
                let position = error.line.checked_sub(first_line);
                if let Some(&at) = position.and_then(|position| asked.get(position)) {
                    self.answers[at].get_or_insert_with(|| Err(explain(&error.message)));
                }
            }
        }
        Ok(if self.answers.iter().any(Option::is_some) {
            Ok(())
        } else {
            Err("running its model is too much for Lean".to_string())
        })
    }

    /// The Lean file with one line for each of the cases, and the number of the
    /// first of these lines. Errors are matched to the cases by line.
    fn file(&self, asked: &[usize]) -> (String, usize) {
        let mut file = format!("{PRELUDE}{}\n\n", self.spec.source());
        let first_line = file.matches('\n').count() + 1;
        for &at in asked {
            let input = self.cases[at].input.iter();
            let arguments: String = input.map(|value| format!(" {}", value.lean())).collect();
            file.push_str(&format!(
                "#eval! _root_.AutoLeanCompare.report {at} {} (_root_.{}{arguments})\n",
                self.signed, self.model.qualified_name
            ));
        }
        (file, first_line)
    }
}

/// Reads a line `@auto-lean INDEX TEXT`.
fn printed(line: &str) -> Option<(usize, &str)> {
    let (index, text) = line.strip_prefix("@auto-lean ")?.split_once(' ')?;
    Some((index.parse().ok()?, text.trim_end()))
}

/// Why Lean cannot run a call, without details about a line nobody but this module
/// has seen.
fn explain(error: &str) -> String {
    // Results of other calls end up in the message if they are printed after it.
    let error = error.split("\n@auto-lean ").next().unwrap_or_default();
    let error = error.split("\n\nHint:").next().unwrap_or_default();
    let error = error.split("\n\nNote:").next().unwrap_or_default();
    if let Some((_, ty)) = error.split_once("AutoLeanCompare.Text ") {
        let ty = shorten(ty);
        let inner = ty.strip_prefix('(').and_then(|ty| ty.strip_suffix(')'));
        return match inner.unwrap_or(&ty) {
            function if function.contains(['→', '∀']) => {
                "it needs more arguments than the code".to_string()
            }
            ty => format!("it returns a `{ty}`, which cannot be compared with the code's result"),
        };
    }
    if error.contains("noncomputable") {
        return "it is `noncomputable`".to_string();
    }
    shorten(error)
}

/// The text on one line, cut if it is very long.
fn shorten(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(MAX_SHOWN) {
        Some((end, _)) => format!("{}...", &line[..end]),
        None => line,
    }
}

/// Whether the code and the model return the same. In Python, `True` equals `1`, and
/// a function that is said to return an `int` may well return a `bool`.
fn same(code: &str, model: &str, language: SourceLanguage) -> bool {
    let numbers = |text: &str| text.replace("true", "1").replace("false", "0");
    code == model || (language == SourceLanguage::Python && numbers(code) == numbers(model))
}

/// Compares the results. The error lists the first differences.
fn judge(
    function: &str,
    language: SourceLanguage,
    cases: &[Case],
    answers: &[Answer],
) -> Result<Compared, Vec<Mismatch>> {
    let mut agreed = 0;
    let mut mismatches: Vec<Mismatch> = Vec::new();
    let mut notes = Notes::default();
    let mut unanswered = Vec::new();
    let mut not_run = 0;
    for (case, answer) in cases.iter().zip(answers) {
        let call = || case.call(function, language);
        match (&case.observed.outcome, answer) {
            (Outcome::Value(code), Some(Ok(model))) if same(code, model, language) => agreed += 1,
            (Outcome::Value(code), Some(model)) => {
                // What keeps Lean from running the model is the same for every input.
                let known = mismatches.iter().any(|other| other.model.is_err());
                if mismatches.len() < MAX_MISMATCHES && !(known && model.is_err()) {
                    mismatches.push(Mismatch {
                        call: call(),
                        code: shorten(code),
                        model: model.clone().map(|text| shorten(&text)),
                    });
                }
            }
            (Outcome::Value(_), None) => unanswered.push(case),
            (Outcome::Fails { .. }, Some(Ok(model))) if model == "none" => agreed += 1,
            (Outcome::Fails { what, .. }, model) => notes.add(what, || match model {
                Some(Ok(model)) => {
                    format!("{}, where the model returns {}", call(), shorten(model))
                }
                _ => call(),
            }),
            (Outcome::Exhausted(what), _) => {
                notes.add(what, || format!("{}; the model has no such limit", call()));
            }
            (Outcome::Incomparable(what), _) => {
                let what = format!("returns {what}");
                notes.add(&what, || format!("{}, which cannot be compared", call()));
            }
            (Outcome::TooSlow, _) => notes.add("does not finish in time", call),
            (Outcome::NotRun, _) => not_run += 1,
        }
    }
    if !mismatches.is_empty() {
        return Err(mismatches);
    }
    if agreed == 0 {
        return Ok(Compared::NotCompared(
            "running its model is too much for Lean".to_string(),
        ));
    }
    let mut notes = notes.sentences(cases.len() - not_run);
    if let Some(first) = unanswered.first() {
        notes.push(format!(
            "inputs that are too much for Lean: {}, such as {}",
            unanswered.len(),
            first.call(function, language)
        ));
    }
    if not_run > 0 {
        notes.push(format!(
            "inputs left out because calls took too long or crashed: {not_run}"
        ));
    }
    Ok(Compared::Agrees {
        inputs: agreed,
        notes,
    })
}

/// What the code does instead of returning a value, how often, and an example.
#[derive(Default)]
struct Notes(Vec<(String, usize, String)>);

impl Notes {
    fn add(&mut self, what: &str, example: impl FnOnce() -> String) {
        match self.0.iter_mut().find(|(known, ..)| known == what) {
            Some((_, count, _)) => *count += 1,
            None => self.0.push((what.to_string(), 1, example())),
        }
    }

    fn sentences(self, inputs: usize) -> Vec<String> {
        let notes = self.0.into_iter().take(MAX_NOTES);
        notes
            .map(|(what, count, example)| {
                format!("the code {what} on {count} of {inputs} inputs, such as {example}")
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agent::testing::{ScriptedLean, accepted, hung, rejected};

    fn case(number: u128, outcome: Outcome) -> Case {
        Case {
            input: vec![Value::Int {
                negative: false,
                magnitude: number,
            }],
            observed: Observed {
                outcome,
                duration: Duration::ZERO,
            },
        }
    }

    fn value(text: &str) -> Outcome {
        Outcome::Value(text.to_string())
    }

    fn answer(text: &str) -> Answer {
        Some(Ok(text.to_string()))
    }

    fn judged(cases: Vec<(Outcome, Answer)>) -> Result<Compared, Vec<String>> {
        let (outcomes, answers): (Vec<_>, Vec<_>) = cases.into_iter().unzip();
        let cases: Vec<_> = (0..).zip(outcomes).map(|(at, o)| case(at, o)).collect();
        judge("f", SourceLanguage::Python, &cases, &answers)
            .map_err(|found| found.iter().map(ToString::to_string).collect())
    }

    #[test]
    fn the_first_differences_are_reported() {
        let mut cases = vec![(value("0"), answer("0"))];
        cases.extend((1..=5).map(|n| (value(&n.to_string()), answer("9"))));
        assert_eq!(
            judged(cases).unwrap_err(),
            [
                "f(1) returns 1, but the model returns 9",
                "f(2) returns 2, but the model returns 9",
                "f(3) returns 3, but the model returns 9"
            ]
        );
        // The same reason for every input is one difference.
        let not_run = || Some(Err("it is `noncomputable`".to_string()));
        assert_eq!(
            judged(vec![(value("0"), not_run()), (value("1"), not_run())]).unwrap_err(),
            ["f(0) returns 0, but the model cannot be run: it is `noncomputable`"]
        );
    }

    #[test]
    fn every_input_is_accounted_for() {
        let raises = || Outcome::Fails {
            what: "raises `ZeroDivisionError`".to_string(),
            message: "ZeroDivisionError: division by zero".to_string(),
        };
        let result = judged(vec![
            (value("1"), answer("1")),
            // A model can say that there is no result.
            (raises(), answer("none")),
            (raises(), answer("7")),
            (raises(), answer("7")),
            (Outcome::Incomparable("a very long result".into()), None),
            (Outcome::Exhausted("overflows its stack".into()), None),
            (Outcome::TooSlow, None),
            (value("8"), None),
            (value("9"), None),
            (Outcome::NotRun, None),
        ]);
        let notes = [
            "the code raises `ZeroDivisionError` on 2 of 9 inputs, such as f(2), where the model returns 7",
            "the code returns a very long result on 1 of 9 inputs, such as f(4), which cannot be compared",
            "the code overflows its stack on 1 of 9 inputs, such as f(5); the model has no such limit",
            "the code does not finish in time on 1 of 9 inputs, such as f(6)",
            "inputs that are too much for Lean: 2, such as f(7)",
            "inputs left out because calls took too long or crashed: 1",
        ];
        assert_eq!(
            result,
            Ok(Compared::Agrees {
                inputs: 2,
                notes: notes.map(String::from).to_vec()
            })
        );
        assert!(matches!(
            judged(vec![(value("1"), None)]),
            Ok(Compared::NotCompared(_))
        ));
    }

    #[test]
    fn a_boolean_equals_a_number_in_python_only() {
        let python = |code, model| same(code, model, SourceLanguage::Python);
        assert!(python("true", "1") && python("[false, 2]", "[0, 2]"));
        assert!(!python("true", "0"));
        assert!(!same("true", "1", SourceLanguage::Rust));
    }

    #[test]
    fn explains_why_lean_cannot_run_a_model() {
        let text = |ty: &str| {
            format!(
                "failed to synthesize instance of type class\n  AutoLeanCompare.Text {ty}\n\n\
                 Hint: Type class instance resolution failures can be inspected\n@auto-lean 3 0"
            )
        };
        for (error, expected) in [
            (text("(Int → Int)"), "it needs more arguments than the code"),
            (
                text("Prop"),
                "it returns a `Prop`, which cannot be compared with the code's result",
            ),
            (
                "failed to compile definition, consider marking it as 'noncomputable' because it \
                 depends on 'nc', which is 'noncomputable'"
                    .to_string(),
                "it is `noncomputable`",
            ),
            (
                "Function expected at\n  few 1\nbut this term has type\n  Int\n\nNote: more"
                    .to_string(),
                "Function expected at few 1 but this term has type Int",
            ),
        ] {
            assert_eq!(explain(&error), expected);
        }
    }

    /// Lean's output is lost when it has to be killed, so the calls that are most
    /// likely to be the reason are left out and the rest is tried again.
    #[tokio::test]
    async fn a_model_that_hangs_is_tried_again_with_smaller_inputs() {
        let spec = Spec::parse("def Shop.f (n : Int) : Int := n").unwrap();
        let definitions = spec.definitions();
        let numbers = [0, 1000, 1001];
        let cases = numbers.map(|number| case(number, value(&number.to_string())));
        let run = |lean| ModelRun {
            lean,
            spec: &spec,
            model: &definitions[0],
            signed: true,
            language: SourceLanguage::Python,
            cases: &cases,
            answers: vec![None; cases.len()],
        };
        // The calls follow the prelude, the spec and an empty line.
        let second_call = PRELUDE.lines().count() + 1 + 1 + 2;
        let error =
            format!("@auto-lean 0 0\nCandidate.lean:{second_call}:0: error: it is noncomputable\n");
        let lean = ScriptedLean::new([hung(), rejected(&error)]);
        let mut hanging = run(&lean);
        let mut lean_runs = 1;
        let result = hanging.evaluate(Duration::from_secs(9), &mut lean_runs);
        assert_eq!(result.await.unwrap(), Ok(()));
        assert_eq!(lean_runs, 3);
        let reason = "it is `noncomputable`".to_string();
        assert_eq!(hanging.answers, [answer("0"), Some(Err(reason)), None]);

        let sources = lean.sources();
        let calls: Vec<_> = sources
            .iter()
            .map(|source| {
                source
                    .matches("#eval! _root_.AutoLeanCompare.report")
                    .count()
            })
            .collect();
        assert_eq!(calls, [3, 2]);
        assert_eq!(
            sources[1].lines().nth(second_call - 1),
            Some("#eval! _root_.AutoLeanCompare.report 1 true (_root_.Shop.f 1000)")
        );

        // An error in the prelude says nothing about the model.
        let lean = ScriptedLean::new([accepted(
            "Candidate.lean:3:0: error: unknown identifier 'USize'\n",
        )]);
        let mut unsupported = run(&lean);
        let result = unsupported.evaluate(Duration::from_secs(9), &mut lean_runs);
        let reason = result.await.unwrap().unwrap_err();
        assert!(reason.contains("unknown identifier 'USize'"), "{reason}");
    }
}
