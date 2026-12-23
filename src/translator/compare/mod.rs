//! Runs the source code and its Lean model on the same inputs.
//!
//! Lean proves theorems about the model, not about the source code. If the model
//! quietly repairs a bug, everything can be proven and the code is still wrong. So
//! every function that has a model is called on many inputs, the model is evaluated on
//! the same ones, and the results have to be equal: first on up to 100 extreme and
//! random inputs, then on up to 10,000 combinations of small values, on larger numbers and
//! longer lists, and on what a search has found: inputs that reach parts of the code that
//! others do not, and those right at the edges, where the code begins to do something else.
//!
//! This is a test, not a proof. A difference that none of these inputs shows goes
//! unnoticed.

mod calls;
mod edges;
mod explore;
mod fit;
mod inputs;
mod patterns;
mod runner;
mod signature;
mod simplify;
mod trial;

use std::collections::HashSet;
use std::fmt;
use std::sync::LazyLock;
use std::time::{Duration, Instant};

use futures_util::stream::{self, StreamExt, TryStreamExt};
use regex::Regex;
use tokio::time::timeout;

use super::typescript::Module;
use super::{SourceLanguage, same_function, source_functions};
use crate::lean::{Definition, LeanChecker, LeanError, Spec, Structure, Theorem, guard};
use fit::{Context, Unfit};
use inputs::{Literals, Value, combinations, inputs, more_inputs, product, size, stays_exact};
use runner::{Observed, Outcome, Patience, Program};
pub(super) use signature::outline;
use signature::{Signature, Type};
pub use trial::Trial;
use trial::WHOLE;
pub(super) use trial::{Question, has_hypotheses, has_implication, try_theorems};

const PRELUDE: &str = include_str!("prelude.lean");
/// Names the comparison uses in the Lean file. A spec must not contain them.
pub(super) const RESERVED: [&str; 2] = ["AutoLeanCompare", "@auto-lean"];

/// How many functions are compared at the same time. Each of them can take two Lean runs at
/// once.
const AT_A_TIME: usize = 3;
/// How long Lean may take for the calls, on top of a multiple of the time it needed for the
/// spec, which is long if the computer is slow or busy.
const LEAN_LIMIT: Duration = Duration::from_secs(10);
const SLOWNESS: u32 = 3;
/// If the calls are too much for Lean, only those up to this size are tried again.
const SMALLER: [u128; 2] = [1000, 20];
/// At most this many combinations of small values are tried, and fewer if the code or Lean
/// takes too long for that.
const COMBINATIONS: [usize; 3] = [10_000, 2500, 400];
/// How long Lean may take for all combinations.
const COMBINATIONS_LIMIT: Duration = Duration::from_secs(15);
/// How long the code may take for all inputs of a Lean run, as a multiple of what it may take
/// for one of them. Lean needs ten to a hundred times as long, so it can be too much at first.
const TOGETHER: [u32; 2] = [50, 5];
/// If large numbers are too much for Lean, only those up to this size are tried again.
const LESS_LARGE: [u128; 2] = [10_000_000_000, 1_000_000];
/// The model `f` is only meant for inputs for which `f.precondition` is true, if the file
/// defines that.
const PRECONDITION: &str = "precondition";
/// What the Lean side prints for the other inputs.
const OUTSIDE: &str = "outside";
/// So many times more inputs are tried if there is a precondition.
const EFFORT_WITH_PRECONDITION: usize = 4;
/// At most this many differences are reported for a model.
const MAX_MISMATCHES: usize = 5;
/// How often the first one is made simpler.
const SIMPLER: usize = 4;
const MAX_NOTES: usize = 5;
/// Longer results are cut when they are shown, and so much is left in front of the place where
/// two of them differ.
const MAX_SHOWN: usize = 200;
const MAX_SIMPLEST: usize = 1000;
const MAX_BEFORE: usize = 60;
/// The same for parts of the code and conditions.
const MAX_PART: usize = 100;
/// Another time zone, in which the clocks are changed twice a year, and how many inputs are
/// tried there.
const ZONE: &str = "America/New_York";
const ZONE_INPUTS: usize = 500;
/// With fewer inputs, it takes more than half of those that were tried to call a model
/// compared.
const ENOUGH: usize = 20;

/// How the functions of a source file relate to their Lean models.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comparison {
    /// Every function that has a model, in the order of the file.
    pub functions: Vec<ComparedFunction>,
}

impl Comparison {
    /// Whether every model was compared with its function.
    pub fn is_complete(&self) -> bool {
        let compared =
            |function: &ComparedFunction| matches!(function.result, Compared::Agrees { .. });
        !self.functions.is_empty() && self.functions.iter().all(compared)
    }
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
        /// The largest number in these inputs. In TypeScript, there can be larger ones with
        /// which the code is no longer exact; then the notes say so.
        largest: Option<u128>,
        /// Whether there were no decimals among the inputs, because the model takes none.
        only_whole: bool,
        /// Why the model may still be wrong.
        caveats: Vec<Caveat>,
        /// Sentences about inputs where that cannot be said, because the code raises
        /// an exception, for example.
        notes: Vec<String>,
    },
    /// Whether the model does what the code does is unknown, for this reason.
    NotCompared(String),
}

/// What to know before relying on a comparison.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Caveat {
    /// On some inputs, the model has a result although the code has none, because it raises an
    /// exception, for example.
    NoResult,
    /// No input reached these parts of the code.
    Unreached(Vec<String>),
    /// The code returned this on every input. Only given if it is not known which parts of the
    /// code were reached.
    Constant(String),
    /// The result depends on the time zone, and was only compared in UTC.
    TimeZone,
    /// Some results are only nearly the same, because JavaScript rounds decimals.
    Rounded,
    /// So many inputs were left out because they took too long, most of them larger ones.
    LeftOut(usize),
    /// Only inputs that meet a precondition were compared.
    Precondition {
        name: String,
        /// As it is written in the file.
        condition: String,
    },
}

/// That a model does not do what the code does.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Differences {
    /// The first few, starting with the smallest inputs.
    pub examples: Vec<Mismatch>,
    /// On how many inputs the results differ. If only a few of thousands do, it is
    /// usually because the code rounds.
    pub count: usize,
    /// How many inputs were tried.
    pub inputs: usize,
    /// The functions whose models do what they do.
    pub others: Vec<ComparedFunction>,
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

static UNDEFINED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?:ReferenceError: (\S+) is|it needs `([^`]+)`, which is) not defined")
        .expect("valid regex")
});

/// What JavaScript says if something is a number where the code expects a `Date`.
static NOT_A_DATE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"([\w$]+)(?:\[[^\]]*\])?\??\.(?:get\w+|to\w+String) is not a function")
        .expect("valid regex")
});

/// Compares every function of `source` with its model in `spec`, which Lean has
/// accepted within `lean_time`. The inner error lists the differences.
pub(super) async fn compare(
    lean: &dyn LeanChecker,
    source: &str,
    language: SourceLanguage,
    spec: &Spec,
    lean_time: Duration,
    lean_runs: &mut usize,
) -> Result<Result<Comparison, Differences>, LeanError> {
    let definitions = spec.definitions();
    let functions = modelled_functions(source, language, spec, &definitions);
    let numbers = numbers(&spec.theorems());
    let callable: Vec<_> = functions
        .iter()
        .filter_map(|function| Some((function.name.as_str(), function.signature.as_ref().ok()?)))
        .collect();
    let shared = match language {
        SourceLanguage::TypeScript => None,
        _ => Some(Setup {
            program: match language {
                _ if callable.is_empty() => Err("no function can be called".to_string()),
                SourceLanguage::Rust => Program::rust(source, &callable).await,
                _ => Program::python(source).await,
            },
            literals: signature::literals(source, language).with_numbers(&numbers),
        }),
    };

    let job = Job {
        lean,
        source,
        language,
        spec,
        definitions: &definitions,
        shared: shared.as_ref(),
        numbers: &numbers,
        lean_time,
    };
    let results = functions.iter().map(|function| job.compare(function));
    let results = stream::iter(results).buffered(AT_A_TIME);
    let results: Vec<_> = results.try_collect().await?;
    let mut compared = Vec::new();
    let mut differences = Differences::default();
    for (function, result) in functions.into_iter().zip(results) {
        *lean_runs += result.lean_runs;
        differences.examples.extend(result.differences.examples);
        differences.count += result.differences.count;
        differences.inputs += result.differences.inputs;
        compared.extend(result.compared.map(|result| ComparedFunction {
            name: function.name,
            result,
        }));
    }
    Ok(if differences.count == 0 {
        Ok(Comparison {
            functions: compared,
        })
    } else {
        differences.others = compared;
        Err(differences)
    })
}

/// What it takes to compare one of the functions.
struct Job<'a> {
    lean: &'a dyn LeanChecker,
    source: &'a str,
    language: SourceLanguage,
    spec: &'a Spec,
    definitions: &'a [Definition],
    /// The program, if it is the same for all functions.
    shared: Option<&'a Setup>,
    /// The numbers in the theorems.
    numbers: &'a [u128],
    lean_time: Duration,
}

/// What came of it.
#[derive(Default)]
struct JobResult {
    compared: Option<Compared>,
    differences: Differences,
    lean_runs: usize,
}

impl Job<'_> {
    /// What the code does on the inputs chosen for it, or why there is nothing to compare.
    /// `dates` are the parameters and fields that turned out to be some.
    async fn observe(
        &self,
        function: &Function<'_>,
        setup: &Setup,
        dates: &mut Vec<String>,
    ) -> Result<(Signature, Vec<Case>), String> {
        let mut signature = function.signature.clone()?;
        if !dates.is_empty() {
            signature = self.typed(function, dates)?;
        }
        loop {
            let model = &function.models[0].name;
            let calls = calls::calls(&self.spec.theorems(), model, &signature.parameters);
            let cases = function.observe(&signature, &calls, setup).await?;
            if let Some(typed) = self.learn(function, &signature, &cases, dates) {
                signature = typed;
            } else if cases.iter().any(Case::has_result) {
                return Ok((signature, cases));
            } else {
                return Err(without_result(&cases));
            }
        }
    }

    /// If the file does not define a type, the code says itself which of the numbers should
    /// have been dates. Returns how to call it then.
    fn learn(
        &self,
        function: &Function<'_>,
        signature: &Signature,
        cases: &[Case],
        dates: &mut Vec<String>,
    ) -> Option<Signature> {
        if self.language != SourceLanguage::TypeScript {
            return None;
        }
        let known = dates.len();
        for case in cases {
            let Outcome::Fails { message, .. } = &case.observed.outcome else {
                continue;
            };
            let name = NOT_A_DATE
                .captures(message)
                .map(|found| found[1].to_string());
            dates.extend(name.filter(|name| !dates.contains(name)));
        }
        if dates.len() == known {
            return None;
        }
        self.typed(function, dates)
            .ok()
            .filter(|typed| typed != signature)
    }

    fn typed(&self, function: &Function<'_>, dates: &[String]) -> Result<Signature, String> {
        of_typescript(
            self.source,
            &function.name,
            function.models[0],
            self.spec,
            dates,
        )
    }

    async fn compare(&self, function: &Function<'_>) -> Result<JobResult, LeanError> {
        let own = match self.shared {
            Some(_) => None,
            None => Some(Setup::typescript(self.source, &function.name, self.numbers).await),
        };
        let setup = self.shared.or(own.as_ref()).expect("one of them is there");
        let mut dates = Vec::new();
        let mut lean_runs = 0;
        loop {
            let result = self.compare_with(function, setup, &mut dates).await?;
            lean_runs += result.as_ref().map_or(0, |result| result.lean_runs);
            // Otherwise, it knows more about the types and has to start again.
            if let Some(result) = result {
                return Ok(JobResult {
                    lean_runs,
                    ..result
                });
            }
        }
    }

    /// `None` if this has shown that something is a date.
    async fn compare_with(
        &self,
        function: &Function<'_>,
        setup: &Setup,
        dates: &mut Vec<String>,
    ) -> Result<Option<JobResult>, LeanError> {
        let mut result = JobResult::default();
        let (signature, cases) = match self.observe(function, setup, dates).await {
            Ok(observed) => observed,
            Err(reason) => {
                result.compared = Some(Compared::NotCompared(match self.language {
                    SourceLanguage::TypeScript => with_origin(reason, self.source),
                    _ => reason,
                }));
                return Ok(Some(result));
            }
        };
        let mut results = Vec::new();
        for model in &function.models {
            let precondition = match precondition(model, self.definitions) {
                Ok(precondition) => precondition,
                Err(reason) => {
                    results.push(Compared::NotCompared(reason));
                    continue;
                }
            };
            let mut run = ModelRun {
                lean: self.lean,
                spec: self.spec,
                model,
                precondition,
                signature: &signature,
                language: self.language,
                cases: cases.clone(),
                answers: vec![None; cases.len()],
                outside: 0,
                left_out: 0,
                manageable: 0,
            };
            let name = &function.name;
            let lean_runs = &mut result.lean_runs;
            let limit = self.lean_time * SLOWNESS + LEAN_LIMIT;
            if let Err(reason) = run.evaluate(limit, lean_runs).await? {
                results.push(Compared::NotCompared(reason));
                continue;
            }
            run.leave_out_what_is_outside();
            let mut judged = run.judge(name);
            if judged.is_ok() && (run.outside > 0 || !run.answered().is_empty()) {
                let limit = self.lean_time * SLOWNESS + COMBINATIONS_LIMIT;
                let more = tokio::join!(
                    run.combine(name, setup, limit),
                    run.enlarge(name, setup, limit)
                );
                for more in [more.0?, more.1?] {
                    *lean_runs += more.lean_runs;
                    run.left_out += more.left_out;
                    run.add(more.cases);
                }
                if self
                    .learn(function, &signature, &run.cases, dates)
                    .is_some()
                {
                    return Ok(None);
                }
                judged = run.judge(name);
            }
            if let (Ok(Compared::Agrees { caveats, notes, .. }), Ok(program)) =
                (&mut judged, &setup.program)
            {
                match program.unreached(name, &run.answered()).await {
                    Some(parts) => {
                        let parts = parts.iter().map(|part| shorten_to(part, MAX_PART));
                        let parts: Vec<_> = parts.collect();
                        caveats.retain(|caveat| !matches!(caveat, Caveat::Constant(_)));
                        if !parts.is_empty() {
                            caveats.push(Caveat::Unreached(parts));
                        }
                    }
                    None if self.language == SourceLanguage::TypeScript => notes.push(
                        "whether the inputs reached every part of the code is unknown; that takes \
                         Node.js 24.12 or newer"
                            .to_string(),
                    ),
                    None => {}
                }
                if let Some(note) = run.in_another_zone(name, program).await {
                    caveats.push(Caveat::TimeZone);
                    notes.push(note);
                }
            }
            if let (Err(found), Ok(program)) = (&mut judged, &setup.program) {
                let limit = self.lean_time * SLOWNESS + LEAN_LIMIT;
                let simplest = run.simplest(name, program, limit, lean_runs).await?;
                if let Some(simplest) = simplest {
                    // Next to it, those that are too long to be shown only confuse.
                    found
                        .examples
                        .retain(|one| *one != simplest && !one.call.ends_with("..."));
                    found.examples.insert(0, simplest);
                    found.examples.truncate(MAX_MISMATCHES);
                }
            }
            match judged {
                Ok(compared) => results.push(compared),
                Err(found) => {
                    result.differences.examples.extend(found.examples);
                    result.differences.count += found.count;
                    result.differences.inputs += found.inputs;
                }
            }
        }
        // If there are several models, theorems may be about any of them.
        result.compared = results.into_iter().min_by_key(|result| match result {
            Compared::NotCompared(_) => 0,
            Compared::Agrees { inputs, .. } => *inputs,
        });
        Ok(Some(result))
    }
}

/// The names of the definitions that say which inputs these models are meant for.
pub(super) fn preconditions<'a>(models: impl Iterator<Item = &'a str>) -> Vec<String> {
    models
        .map(|model| format!("{model}.{PRECONDITION}"))
        .collect()
}

/// The definition that says which inputs a model is meant for, if there is one. The error says
/// what is wrong with it.
fn precondition<'a>(
    model: &Definition,
    definitions: &'a [Definition],
) -> Result<Option<&'a Definition>, String> {
    let name = format!("{}.{PRECONDITION}", model.qualified_name);
    let found = definitions.iter().find(|one| one.qualified_name == name);
    let fits = found.is_none_or(|found| {
        found.parameters.len() == model.parameters.len()
            && found.signature.last().is_some_and(|word| word == "Bool")
    });
    fits.then_some(found).ok_or_else(|| {
        format!(
            "`{name}` must have the same parameters as `{}` and return `Bool`",
            model.name
        )
    })
}

/// The code that is called, and what it mentions.
struct Setup {
    program: Result<Program, String>,
    literals: Literals,
}

impl Setup {
    /// Only the function and what it needs. The rest of the file may depend on a whole
    /// project, and has numbers that have nothing to do with the function.
    async fn typescript(source: &str, function: &str, numbers: &[u128]) -> Self {
        let module = Module::read(source);
        // The strings a function can take are often listed in a type.
        let readable = module.slice(&[function], true).unwrap_or_default();
        Self {
            program: match module.slice(&[function], false) {
                Ok(code) => Program::typescript(&code).await,
                Err(reason) => Err(reason),
            },
            literals: signature::literals(&readable, SourceLanguage::TypeScript)
                .with_numbers(numbers),
        }
    }
}

/// The different numbers in the theorems, unless they are too large to be combined.
fn numbers(theorems: &[Theorem]) -> Vec<u128> {
    let numbers = theorems
        .iter()
        .flat_map(|theorem| &theorem.numbers)
        .copied();
    let mut seen = HashSet::new();
    numbers
        .filter(|number| *number <= 1_000_000 && seen.insert(*number))
        .collect()
}

/// Adds where a name comes from that is missing because imports are not followed.
fn with_origin(reason: String, source: &str) -> String {
    let missing = UNDEFINED.captures(&reason);
    let missing = missing.and_then(|found| {
        let name = found.get(1).or(found.get(2))?;
        Some(name.as_str().to_string())
    });
    match missing.and_then(|name| Some((Module::read(source).origin(&name)?, name))) {
        Some((origin, name)) => format!("it needs `{name}`, which is imported from {origin}"),
        None => reason,
    }
}

/// What is wrong with the parameters of the models of TypeScript functions.
pub(super) fn unfit_models(source: &str, spec: &Spec) -> Vec<String> {
    let (definitions, structures) = (spec.definitions(), spec.structures());
    let functions = Module::read(source).functions();
    let problems = functions.iter().filter_map(|function| {
        let mut models = definitions.iter();
        let model = models.find(|model| same_function(&model.name, function.name))?;
        let context = Context {
            structures: &structures,
            dates: &[],
        };
        match fit::signature(function, model, &context) {
            Err(Unfit::Model(problem)) => Some(problem),
            Err(Unfit::Function(_)) | Ok(_) => None,
        }
    });
    problems.collect()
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
    spec: &Spec,
    definitions: &'a [Definition],
) -> Vec<Function<'a>> {
    let refusal = match language {
        SourceLanguage::Rust => signature::refusal(source),
        SourceLanguage::Python | SourceLanguage::TypeScript => None,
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
        let signature = match (&refusal, language) {
            (Some(reason), _) => Err(reason.clone()),
            (None, SourceLanguage::TypeScript) => {
                of_typescript(source, &function.name, first, spec, &[])
            }
            (None, _) => signature::signature(source, language, &function.name, &first.signature),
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

/// How to call a TypeScript function if these parameters and fields are dates.
fn of_typescript(
    source: &str,
    name: &str,
    model: &Definition,
    spec: &Spec,
    dates: &[String],
) -> Result<Signature, String> {
    let functions = Module::read(source).functions();
    let function = functions.iter().find(|function| function.name == name);
    let function = function.ok_or("it was not found")?;
    let context = Context {
        structures: &spec.structures(),
        dates,
    };
    fit::signature(function, model, &context).map_err(|unfit| match unfit {
        Unfit::Model(reason) | Unfit::Function(reason) => reason,
    })
}

impl Function<'_> {
    /// Runs the code on these calls and on other inputs chosen for it.
    async fn observe(
        &self,
        signature: &Signature,
        calls: &[Vec<Value>],
        setup: &Setup,
    ) -> Result<Vec<Case>, String> {
        let program = setup.program.as_ref().map_err(String::clone)?;
        let mut others = inputs(&signature.parameters, &setup.literals);
        others.retain(|input| !calls.contains(input));
        let inputs = [calls, &others].concat();
        let observed = program.run(&self.name, &inputs, Patience::HIGH).await?;
        Ok(cases(inputs, observed))
    }
}

fn cases(inputs: Vec<Vec<Value>>, observed: Vec<Observed>) -> Vec<Case> {
    let cases = inputs.into_iter().zip(observed);
    let case = |(input, observed)| Case {
        input,
        observed,
        may_round: false,
    };
    cases.map(case).collect()
}

/// One input and what the code does with it.
#[derive(Clone)]
struct Case {
    input: Vec<Value>,
    observed: Observed,
    /// Whether the numbers are so large that JavaScript may not calculate exactly. Then a
    /// difference is not the fault of the model.
    may_round: bool,
}

impl Case {
    fn call(&self, function: &str, language: SourceLanguage) -> String {
        shorten(&self.text(function, language))
    }

    /// The call in full.
    fn text(&self, function: &str, language: SourceLanguage) -> String {
        let arguments = self.input.iter().map(|value| value.readable(language));
        let arguments: Vec<_> = arguments.collect();
        format!("{function}({})", arguments.join(", "))
    }

    fn magnitude(&self) -> u128 {
        size(&self.input).0
    }

    fn has_decimals(&self) -> bool {
        self.input.iter().any(Value::has_decimals)
    }

    fn has_result(&self) -> bool {
        matches!(&self.observed.outcome, Outcome::Value(text) if text != "none")
    }

    /// Whether to evaluate the model on this input. Lean interprets the model, which
    /// can take a hundred times as long as running compiled code.
    fn suits_lean(&self, language: SourceLanguage) -> bool {
        self.ended() && self.observed.duration < longest_call(language)
    }

    fn ended(&self) -> bool {
        matches!(
            self.observed.outcome,
            Outcome::Value(_) | Outcome::Fails { .. } | Outcome::Incomparable(_)
        )
    }
}

fn longest_call(language: SourceLanguage) -> Duration {
    match language {
        SourceLanguage::Python => Duration::from_millis(50),
        // Now and then, a quick call has to wait for the garbage collector.
        SourceLanguage::TypeScript => Duration::from_millis(20),
        SourceLanguage::Rust => Duration::from_millis(5),
    }
}

/// Leaves out what takes the code longest, so that all the others together take no longer than
/// this.
fn leave_out_slow(cases: &mut Vec<Case>, together: Duration) {
    let mut durations: Vec<_> = cases.iter().map(|case| case.observed.duration).collect();
    durations.sort_unstable();
    let mut left = together;
    let fits = durations.into_iter().take_while(|duration| {
        let fits = *duration <= left;
        left = left.saturating_sub(*duration);
        fits
    });
    let longest = fits.last().unwrap_or_default();
    cases.retain(|case| case.observed.duration <= longest);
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

/// Cases that were evaluated, and how many Lean runs that took.
#[derive(Default)]
struct More {
    cases: Vec<(Case, Answer)>,
    lean_runs: usize,
    /// How many took too long, if that is a relevant part of them.
    left_out: usize,
}

/// The evaluation of one model.
struct ModelRun<'a> {
    lean: &'a dyn LeanChecker,
    spec: &'a Spec,
    model: &'a Definition,
    precondition: Option<&'a Definition>,
    signature: &'a Signature,
    language: SourceLanguage,
    cases: Vec<Case>,
    /// One for every case.
    answers: Vec<Answer>,
    /// How many inputs were left out because they do not meet the precondition.
    outside: usize,
    /// How many were left out because they took too long.
    left_out: usize,
    /// Lean could cope with all inputs up to this size.
    manageable: u128,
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
            if asked.iter().all(|&at| self.answers[at].is_some()) {
                self.manageable = self.manageable.max(largest);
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
        let mut file = start_of_file(self.spec, self.language);
        let first_line = file.matches('\n').count() + 1;
        for &at in asked {
            let input = self.cases[at].input.iter().zip(&self.signature.parameters);
            let arguments =
                input.map(|(value, parameter)| format!(" {}", value.lean(&parameter.ty)));
            file.push_str(&format!(
                "#eval! _root_.AutoLeanCompare.report {at} {} {}\n",
                self.signed(),
                self.applied_to(&arguments.collect::<String>())
            ));
        }
        (file, first_line)
    }

    /// The model with these arguments, each with a space in front of it.
    fn applied_to(&self, arguments: &str) -> String {
        let call = |of: &Definition| format!("(_root_.{}{arguments})", of.qualified_name);
        let model = call(self.model);
        match self.precondition {
            Some(precondition) => format!(
                "(_root_.AutoLeanCompare.within {} fun _ => {model})",
                call(precondition)
            ),
            None => model,
        }
    }

    /// Takes out the inputs that do not meet the precondition.
    fn leave_out_what_is_outside(&mut self) {
        let cases = std::mem::take(&mut self.cases);
        let answers = std::mem::take(&mut self.answers);
        for (case, answer) in cases.into_iter().zip(answers) {
            if matches!(&answer, Some(Ok(text)) if text == OUTSIDE) {
                self.outside += 1;
            } else {
                self.cases.push(case);
                self.answers.push(answer);
            }
        }
    }

    fn signed(&self) -> bool {
        self.signature.signed_result.unwrap_or(false)
    }

    /// Adds many combinations of small values, unless the code or Lean is too slow for
    /// that. Whether they agree is left to [`Self::judge`].
    async fn combine(
        &self,
        function: &str,
        setup: &Setup,
        limit: Duration,
    ) -> Result<More, LeanError> {
        let mut more = More::default();
        let Ok(program) = &setup.program else {
            return Ok(more);
        };
        for count in COMBINATIONS {
            let values = combinations(&self.signature.parameters, &setup.literals, count);
            let Some(values) = values else { continue };
            let inputs = product(&values);
            let known = self.known();
            if inputs.iter().all(|input| known.contains(input)) {
                break;
            }
            let Ok(observed) = program.run(function, &inputs, Patience::LOW).await else {
                break;
            };
            let time: Duration = observed.iter().map(|one| one.duration).sum();
            let cases = cases(inputs, observed);
            let is_quick = time
                < match self.language {
                    SourceLanguage::Python => Duration::from_secs(2),
                    SourceLanguage::TypeScript => Duration::from_millis(200),
                    SourceLanguage::Rust => Duration::from_millis(50),
                };
            if !is_quick || !cases.iter().all(Case::ended) {
                continue;
            }
            more.lean_runs += 1;
            let file = self.file_of_combinations(&values);
            let Ok(output) = timeout(limit, self.lean.check(&file)).await else {
                continue;
            };
            let output = output?;
            let mut answers: Vec<Answer> = vec![None; cases.len()];
            for (at, text) in output.stdout.lines().filter_map(printed) {
                if let Some(answer) = answers.get_mut(at) {
                    *answer = Some(Ok(text.to_string()));
                }
            }
            if answers.contains(&None) {
                continue;
            }
            more.cases = cases.into_iter().zip(answers).collect();
            break;
        }
        Ok(more)
    }

    fn known(&self) -> HashSet<&Vec<Value>> {
        self.cases.iter().map(|case| &case.input).collect()
    }

    /// Adds the cases that are new, the smallest ones first. Differences are easiest to
    /// understand there.
    fn add(&mut self, mut more: Vec<(Case, Answer)>) {
        more.sort_by_key(|(case, _)| size(&case.input));
        let mut known: HashSet<Vec<Value>> = self.known().into_iter().cloned().collect();
        for (case, answer) in more {
            if known.insert(case.input.clone()) {
                self.cases.push(case);
                self.answers.push(answer);
            }
        }
        self.leave_out_what_is_outside();
    }

    /// Adds larger numbers and longer lists, and inputs that reach different parts of the
    /// code, as far as the code and Lean can cope with them.
    async fn enlarge(
        &self,
        function: &str,
        setup: &Setup,
        limit: Duration,
    ) -> Result<More, LeanError> {
        let mut more = More::default();
        let Ok(program) = &setup.program else {
            return Ok(more);
        };
        let parameters = &self.signature.parameters;
        let types: Vec<&Type> = parameters.iter().map(|parameter| &parameter.ty).collect();
        // If most inputs are not meant, it takes more of them.
        let effort = match self.precondition {
            Some(_) => EFFORT_WITH_PRECONDITION,
            None => 1,
        };
        let inputs = more_inputs(parameters, &setup.literals, self.language, effort);
        let (observed, found) = tokio::join!(
            program.run(function, &inputs, Patience::LOW),
            explore::explore(program, function, &types, &setup.literals, effort)
        );
        let mut all: Vec<_> = inputs
            .into_iter()
            .zip(observed.unwrap_or_default())
            .collect();
        all.extend(found);
        let (inputs, observed) = all.into_iter().unzip();
        let mut cases = cases(inputs, observed);
        let wanted: Vec<Vec<Value>> = cases.iter().map(|case| case.input.clone()).collect();
        cases.retain(|case| case.suits_lean(self.language));
        // What was too much before is not worth another attempt.
        let mut attempts = TOGETHER.map(|time| (time, self.manageable)).to_vec();
        if self.manageable == u128::MAX {
            attempts.extend(LESS_LARGE.map(|largest| (TOGETHER[1], largest)));
        }
        let mut before = 0;
        for (time, largest) in attempts {
            cases.retain(|case| case.magnitude() <= largest);
            leave_out_slow(&mut cases, longest_call(self.language) * time);
            if cases.is_empty() || cases.len() == before {
                continue;
            }
            before = cases.len();
            more.lean_runs += 1;
            let Some(answers) = self.answers_to(&cases, limit).await? else {
                continue;
            };
            for case in &mut cases {
                case.may_round =
                    self.language == SourceLanguage::TypeScript && !stays_exact(&case.input);
            }
            more.cases = cases.into_iter().zip(answers).collect();
            break;
        }
        let compared: HashSet<_> = more.cases.iter().map(|(case, _)| &case.input).collect();
        let missing = wanted.iter().filter(|input| !compared.contains(input));
        let missing: Vec<_> = missing.collect();
        let is_meant = |answer: &Answer| !matches!(answer, Some(Ok(text)) if text == OUTSIDE);
        let meant = more.cases.iter().filter(|(_, answer)| is_meant(answer));
        let meant = meant.count();
        // A few can be missing just because the computer was busy.
        let is_relevant = |missing: usize| 10 * missing > missing + meant;
        if is_relevant(missing.len()) {
            let missing = self.count_meant(&missing, limit).await?;
            more.left_out = if is_relevant(missing) { missing } else { 0 };
        }
        Ok(more)
    }

    /// What the model returns for all of these inputs, or `None` if that is too much for Lean.
    async fn answers_to(
        &self,
        cases: &[Case],
        limit: Duration,
    ) -> Result<Option<Vec<Answer>>, LeanError> {
        let inputs: Vec<_> = cases.iter().map(|case| &case.input).collect();
        self.evaluate_all(|names| self.applied_to(names), &inputs, limit)
            .await
    }

    /// How many of these inputs meet the precondition: all if there is none, or if Lean does
    /// not know either.
    async fn count_meant(
        &self,
        inputs: &[&Vec<Value>],
        limit: Duration,
    ) -> Result<usize, LeanError> {
        let Some(precondition) = self.precondition else {
            return Ok(inputs.len());
        };
        let applied = |names: &str| format!("(_root_.{}{names})", precondition.qualified_name);
        let answers = self.evaluate_all(applied, inputs, limit).await?;
        let is_meant = |answer: &&Answer| matches!(answer, Some(Ok(text)) if text == "true");
        Ok(answers.map_or(inputs.len(), |answers| {
            answers.iter().filter(is_meant).count()
        }))
    }

    /// What Lean calculates for all of these inputs, or `None` if that is too much. `applied`
    /// is about parameters with these names.
    async fn evaluate_all(
        &self,
        applied: impl Fn(&str) -> String,
        inputs: &[&Vec<Value>],
        limit: Duration,
    ) -> Result<Option<Vec<Answer>>, LeanError> {
        let words = inputs.iter().flat_map(|input| input.iter());
        let words = words.map(Value::words);
        let names = names(self.signature.parameters.len());
        let applied = applied(&names);
        let file = format!(
            "{}#eval! _root_.AutoLeanCompare.reportAll 0 \
             (_root_.AutoLeanCompare.rows {} {} {} \"{}\")\n",
            start_of_file(self.spec, self.language),
            self.signed(),
            match names.is_empty() {
                true => applied,
                false => format!("(fun{names} => {applied})"),
            },
            inputs.len(),
            words.collect::<Vec<_>>().join(" ")
        );
        let Ok(output) = timeout(limit, self.lean.check(&file)).await else {
            return Ok(None);
        };
        let output = output?;
        let mut answers: Vec<Answer> = vec![None; inputs.len()];
        for (at, text) in output.stdout.lines().filter_map(printed) {
            if let Some(answer) = answers.get_mut(at) {
                *answer = Some(Ok(text.to_string()));
            }
        }
        Ok((!answers.contains(&None)).then_some(answers))
    }

    /// The first difference in its simplest form. `None` if it cannot be made simpler.
    async fn simplest(
        &self,
        function: &str,
        program: &Program,
        limit: Duration,
        lean_runs: &mut usize,
    ) -> Result<Option<Mismatch>, LeanError> {
        let started = Instant::now();
        let rank = |case: &Case| (simplify::complexity(&case.input), size(&case.input));
        let differs = |case: &Case, answer: &Answer| {
            let (case, answer) = (std::slice::from_ref(case), std::slice::from_ref(answer));
            matches!(answer, [Some(Ok(text))] if text != OUTSIDE)
                && judge(function, self.language, case, answer).is_err()
        };
        let mut all = self.cases.iter().zip(&self.answers);
        let first = all.find(|(case, answer)| differs(case, answer));
        let Some((mut current, mut answer)) =
            first.map(|(one, answer)| (one.clone(), answer.clone()))
        else {
            return Ok(None);
        };
        let parameters = self.signature.parameters.iter();
        let types: Vec<&Type> = parameters.map(|parameter| &parameter.ty).collect();
        let mut is_simpler = false;
        for _ in 0..SIMPLER {
            let changes = simplify::changes(&types, &current.input);
            let mut best: Option<(Case, Answer)> = None;
            let mut useful = Vec::new();
            for single in [true, false] {
                let sets = match single {
                    true => changes.clone(),
                    false => simplify::together(&useful),
                };
                let inputs = sets
                    .iter()
                    .map(|set| simplify::changed(&current.input, set));
                let inputs: Vec<_> = inputs.collect();
                // All of this together may take as long as a single run.
                if inputs.is_empty() || started.elapsed() > limit {
                    break;
                }
                let Ok(observed) = program.run(function, &inputs, Patience::LOW).await else {
                    break;
                };
                *lean_runs += 1;
                let mut cases = cases(inputs, observed);
                for case in &mut cases {
                    case.may_round =
                        self.language == SourceLanguage::TypeScript && !stays_exact(&case.input);
                }
                let Some(answers) = self.answers_to(&cases, limit).await? else {
                    break;
                };
                let found = cases.into_iter().zip(answers).enumerate();
                let found = found.filter(|(_, (case, answer))| differs(case, answer));
                for (at, (case, answer)) in found {
                    if single {
                        useful.push(changes[at].clone());
                    }
                    let known = best.as_ref().map_or(&current, |(best, _)| best);
                    if rank(&case) < rank(known) {
                        best = Some((case, answer));
                    }
                }
            }
            let Some((case, text)) = best else { break };
            let (before, _) = rank(&current);
            let (after, _) = rank(&case);
            (current, answer) = (case, text);
            // Nobody would notice much of what another round brings.
            if is_simpler && after * 10 > before * 9 {
                break;
            }
            is_simpler = true;
        }
        let call = current.text(function, self.language);
        let judged = judge(function, self.language, &[current], &[answer]);
        let example = judged
            .err()
            .and_then(|found| found.examples.into_iter().next());
        Ok(example.filter(|_| is_simpler).map(|example| Mismatch {
            call: shorten_to(&call, MAX_SIMPLEST),
            ..example
        }))
    }

    /// An example of a result that depends on the time zone, if there is any.
    async fn in_another_zone(&self, function: &str, program: &Program) -> Option<String> {
        if self.language != SourceLanguage::TypeScript {
            return None;
        }
        // Everywhere in the list there are dates, so a part of it is enough.
        let step = self.cases.len().div_ceil(ZONE_INPUTS).max(1);
        let cases: Vec<&Case> = self.cases.iter().step_by(step).collect();
        let inputs: Vec<_> = cases.iter().map(|case| case.input.clone()).collect();
        let observed = program.run_in_zone(function, &inputs, ZONE).await.ok()?;
        let mut pairs = cases.into_iter().zip(observed);
        pairs.find_map(
            |(case, other)| match (&case.observed.outcome, &other.outcome) {
                (Outcome::Value(here), Outcome::Value(there)) if here != there => Some(format!(
                    "the result depends on the time zone: {} returns {} in UTC, but {} in New York",
                    case.call(function, self.language),
                    shorten(here),
                    shorten(there)
                )),
                _ => None,
            },
        )
    }

    /// The inputs for which there is a result of the model.
    fn answered(&self) -> Vec<Vec<Value>> {
        let cases = self.cases.iter().zip(&self.answers);
        let answered = cases.filter(|(_, answer)| matches!(answer, Some(Ok(_))));
        answered.map(|(case, _)| case.input.clone()).collect()
    }

    /// The Lean file that evaluates the model on all combinations, in the order of
    /// [`product`].
    fn file_of_combinations(&self, values: &[Vec<Value>]) -> String {
        let mut results = format!(
            "[_root_.AutoLeanCompare.Text.text {} {}]",
            self.signed(),
            self.applied_to(&names(values.len()))
        );
        for (index, values) in values.iter().enumerate().rev() {
            let words: Vec<_> = values.iter().map(Value::words).collect();
            results = format!(
                "_root_.AutoLeanCompare.each (fun x{index} => {results}) \"{}\"",
                words.join(" ")
            );
        }
        let file = start_of_file(self.spec, self.language);
        format!("{file}#eval! _root_.AutoLeanCompare.reportAll 0 ({results})\n")
    }

    /// Compares the results. The error lists the first differences.
    fn judge(&self, function: &str) -> Result<Compared, Differences> {
        let mut judged = judge(function, self.language, &self.cases, &self.answers)?;
        if let Compared::Agrees { caveats, .. } = &mut judged {
            let left_out = Some(self.left_out).filter(|count| *count > 0);
            caveats.extend(left_out.map(Caveat::LeftOut));
        }
        let Some(precondition) = self.precondition else {
            return Ok(judged);
        };
        let name = &precondition.name;
        if let Compared::Agrees {
            inputs, caveats, ..
        } = &mut judged
        {
            let tried = self.cases.len() + self.outside;
            if *inputs >= ENOUGH || 2 * *inputs >= tried {
                caveats.push(Caveat::Precondition {
                    name: name.clone(),
                    condition: shorten_to(&precondition.body, MAX_PART),
                });
            } else {
                judged = Compared::NotCompared(format!(
                    "only {inputs} of the {tried} inputs that were tried meet `{name}`"
                ));
            }
        } else if self.cases.is_empty() {
            judged = Compared::NotCompared(format!("no input that was tried meets `{name}`"));
        }
        Ok(judged)
    }
}

/// ` x0 x1 x2`
fn names(count: usize) -> String {
    (0..count).map(|index| format!(" x{index}")).collect()
}

/// The prelude, the definitions, and how the structures among them are read and written.
fn start_of_file(spec: &Spec, language: SourceLanguage) -> String {
    let mut file = format!("{PRELUDE}{}\n\n", guard::as_read(&spec.without_proofs()));
    if language == SourceLanguage::TypeScript {
        file.extend(spec.structures().iter().map(instances));
    }
    file
}

/// Everything the modelled functions mention.
fn literals(source: &str, language: SourceLanguage, spec: &Spec) -> Literals {
    if language != SourceLanguage::TypeScript {
        return signature::literals(source, language);
    }
    let definitions = spec.definitions();
    let module = Module::read(source);
    let functions = module.functions();
    let names = functions.iter().map(|function| function.name);
    let modelled = names.filter(|name| {
        let mut definitions = definitions.iter();
        definitions.any(|definition| same_function(&definition.name, name))
    });
    let code = module.slice(&modelled.collect::<Vec<_>>(), true);
    signature::literals(&code.unwrap_or_default(), language)
}

/// Lean code that reads and writes a structure of the spec. Fields without a value are
/// left out, as an object in JavaScript may not have them at all.
fn instances(structure: &Structure) -> String {
    let name = &structure.qualified_name;
    let mut fields: Vec<&str> = structure
        .fields
        .iter()
        .map(|one| one.name.as_str())
        .collect();
    let numbered = || (0..fields.len()).map(|index| format!("x{index}"));
    let read: String = numbered()
        .map(|field| format!("    let ({field}, ws) := _root_.AutoLeanCompare.Arg.read ws\n"))
        .collect();
    let all = numbered().collect::<Vec<_>>().join(", ");
    fields.sort_unstable();
    let texts = fields.iter().map(|field| {
        let plain = field.trim_matches(['«', '»']);
        format!("(\"{plain}\", _root_.AutoLeanCompare.Text.text s x.{field})")
    });
    format!(
        "instance : _root_.AutoLeanCompare.Text _root_.{name} where\n  \
         text s x := _root_.AutoLeanCompare.object [{}]\n\
         instance : _root_.AutoLeanCompare.Arg _root_.{name} where\n  \
         read ws :=\n{read}    (⟨{all}⟩, ws)\n",
        texts.collect::<Vec<_>>().join(", ")
    )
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
    shorten_to(text, MAX_SHOWN)
}

fn shorten_to(text: &str, longest: usize) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(longest) {
        Some((end, _)) => format!("{}...", &line[..end]),
        None => line,
    }
}

/// Two results that differ, cut around the first difference if they are long.
fn shorten_both(code: &str, model: &str) -> (String, String) {
    let same = code.chars().zip(model.chars()).take_while(|(a, b)| a == b);
    let start = same.count().saturating_sub(MAX_BEFORE);
    if start == 0 || code.chars().count().max(model.chars().count()) <= MAX_SHOWN {
        return (shorten(code), shorten(model));
    }
    let cut = |text: &str| {
        let rest: String = text.chars().skip(start).collect();
        format!("...{}", shorten(&rest))
    };
    (cut(code), cut(model))
}

/// How far a result of the code and one of the model agree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Agreement {
    None,
    /// Except for whole numbers above 2^53, of which JavaScript does not have all.
    Rough,
    /// Except for the last digits of decimals.
    Close,
    Full,
}

/// In Python, `True` equals `1`, and a function that is said to return an `int` may well
/// return a `bool`. In TypeScript, numbers have about 16 digits.
fn agreement(code: &str, model: &str, language: SourceLanguage) -> Agreement {
    let numbers = |text: &str| text.replace("true", "1").replace("false", "0");
    let is_same =
        code == model || (language == SourceLanguage::Python && numbers(code) == numbers(model));
    match language {
        _ if is_same => Agreement::Full,
        SourceLanguage::TypeScript => agreement_after_rounding(code, model),
        SourceLanguage::Python | SourceLanguage::Rust => Agreement::None,
    }
}

/// How far two results agree if one overlooks what JavaScript rounds away: digits after the
/// first 12 of a fraction, which the model has as `a/b`, or after the first 15 of a whole
/// number that is too large.
fn agreement_after_rounding(code: &str, model: &str) -> Agreement {
    let words = |text| -> Vec<String> {
        let spaced = str::replace(text, ['[', ']', '(', ')', '{', '}', ','], " , ");
        spaced.split_whitespace().map(String::from).collect()
    };
    let agreement = |(code, model): (&String, &String)| {
        if code == model {
            return Agreement::Full;
        }
        let (above, below) = model.split_once('/').unwrap_or((model, "1"));
        let numbers = (
            code.parse::<f64>(),
            above.parse::<f64>(),
            below.parse::<f64>(),
        );
        let (Ok(code), Ok(above), Ok(below)) = numbers else {
            return Agreement::None;
        };
        let exact = above / below;
        let is_within = |tolerance: f64| (code - exact).abs() <= tolerance;
        let is_fraction = model.contains('/');
        if is_fraction && code == exact {
            // As close as a number in JavaScript can be
            Agreement::Full
        } else if is_fraction && is_within(1e-12 * exact.abs().max(1.0)) {
            Agreement::Close
        } else if exact.abs() > (1u64 << 53) as f64 && is_within(1e-15 * exact.abs()) {
            Agreement::Rough
        } else {
            Agreement::None
        }
    };
    let (code, model) = (words(code), words(model));
    if code.len() != model.len() {
        return Agreement::None;
    }
    let agreements = code.iter().zip(&model).map(agreement);
    agreements.min().unwrap_or(Agreement::Full)
}

/// Compares the results. The error lists the first differences.
fn judge(
    function: &str,
    language: SourceLanguage,
    cases: &[Case],
    answers: &[Answer],
) -> Result<Compared, Differences> {
    let mut agreed = 0;
    let mut different = 0;
    let mut mismatches: Vec<Mismatch> = Vec::new();
    let mut notes = Notes::default();
    let mut unanswered = Vec::new();
    let mut without_result = 0;
    let mut not_run = 0;
    let mut largest = None;
    let mut rounded = None;
    let mut close: Option<(&Case, &str, &str)> = None;
    let agrees = |outcome: &Outcome, model: &str| match outcome {
        Outcome::Value(code) => agreement(code, model, language),
        // A model can say that there is no result.
        Outcome::Fails { .. } if model == "none" => Agreement::Full,
        _ => Agreement::None,
    };
    let mut constant = None;
    for (at, case) in cases.iter().enumerate() {
        constant = match (&case.observed.outcome, constant) {
            (Outcome::Value(text), _) if at == 0 => Some(text.clone()),
            (Outcome::Value(text), Some(constant)) if constant == *text => Some(constant),
            _ => None,
        };
    }
    for (case, answer) in cases.iter().zip(answers) {
        let call = || case.call(function, language);
        match (&case.observed.outcome, answer) {
            (outcome, Some(Ok(model))) if agrees(outcome, model) >= Agreement::Close => {
                agreed += 1;
                if let (Outcome::Value(code), Agreement::Close) = (outcome, agrees(outcome, model))
                {
                    // That a result is not a whole number, or not 0, is what matters most.
                    let is_whole = |model: &str| model.ends_with("/1");
                    if close.is_none_or(|(_, _, known)| is_whole(model) && !is_whole(known)) {
                        close = Some((case, code, model));
                    }
                }
                // Large numbers come last, in ascending order.
                if rounded.is_none() {
                    let numbers = case.input.iter().filter_map(Value::largest_number);
                    largest = largest.max(numbers.max());
                }
            }
            (Outcome::Value(code), Some(Ok(model)))
                if case.may_round || agrees(&case.observed.outcome, model) == Agreement::Rough =>
            {
                rounded.get_or_insert_with(|| {
                    format!(
                        "large numbers, with which JavaScript may not calculate exactly, make \
                         a difference: {} returns {}, but the model returns {}",
                        call(),
                        shorten(code),
                        shorten(model)
                    )
                });
            }
            (Outcome::Value(code), Some(model)) => {
                different += 1;
                // What keeps Lean from running the model is the same for every input.
                let known = mismatches.iter().any(|other| other.model.is_err());
                if mismatches.len() < MAX_MISMATCHES && !(known && model.is_err()) {
                    let (code, model) = match model {
                        Ok(model) => {
                            let (code, model) = shorten_both(code, model);
                            (code, Ok(model))
                        }
                        Err(reason) => (shorten(code), Err(shorten(reason))),
                    };
                    mismatches.push(Mismatch {
                        call: call(),
                        code,
                        model,
                    });
                }
            }
            (Outcome::Value(_), None) => unanswered.push(case),
            (Outcome::Fails { what, .. }, model) => {
                without_result += 1;
                notes.add(what, || match model {
                    Some(Ok(model)) => {
                        format!("{}, where the model returns {}", call(), shorten(model))
                    }
                    _ => call(),
                });
            }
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
    if different > 0 {
        return Err(Differences {
            examples: mismatches,
            count: different,
            inputs: cases.len() - not_run,
            others: Vec::new(),
        });
    }
    if agreed == 0 {
        return Ok(Compared::NotCompared(
            "running its model is too much for Lean".to_string(),
        ));
    }
    let tried = cases.len() - not_run;
    let mut notes = notes.sentences(tried);
    if let Some((case, code, model)) = close {
        notes.push(format!(
            "decimals only have to agree in the first 12 digits, because JavaScript rounds them: \
             {} returns {code}, and the model returns {}",
            case.call(function, language),
            WHOLE.replace_all(&shorten(model), "$1")
        ));
    }
    if agreed < ENOUGH && 2 * agreed < tried {
        let why = notes.first().map(|note| format!("; {note}"));
        return Ok(Compared::NotCompared(format!(
            "only {agreed} of {tried} inputs could be compared{}",
            why.unwrap_or_default()
        )));
    }
    notes.extend(rounded);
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
        largest,
        only_whole: !cases.iter().any(Case::has_decimals),
        caveats: [
            (without_result > 0).then_some(Caveat::NoResult),
            close.map(|_| Caveat::Rounded),
            constant
                .filter(|_| agreed > 1)
                .map(|text| Caveat::Constant(shorten(&text))),
        ]
        .into_iter()
        .flatten()
        .collect(),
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
                path: None,
            },
            may_round: false,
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
        judge("f", SourceLanguage::Python, &cases, &answers).map_err(|found| {
            let share = format!("{} of {}", found.count, found.inputs);
            let examples = found.examples.iter().map(ToString::to_string);
            examples.chain([share]).collect()
        })
    }

    #[test]
    fn the_first_differences_are_reported() {
        let mut cases = vec![(value("0"), answer("0"))];
        cases.extend((1..=7).map(|n| (value(&n.to_string()), answer("9"))));
        let found = judged(cases).unwrap_err();
        assert_eq!(found.len(), MAX_MISMATCHES + 1);
        assert_eq!(found[0], "f(1) returns 1, but the model returns 9");
        assert_eq!(found[MAX_MISMATCHES], "7 of 8");
        // The same reason for every input is one difference.
        let not_run = || Some(Err("it is `noncomputable`".to_string()));
        assert_eq!(
            judged(vec![(value("0"), not_run()), (value("1"), not_run())]).unwrap_err(),
            [
                "f(0) returns 0, but the model cannot be run: it is `noncomputable`",
                "2 of 2"
            ]
        );
    }

    #[test]
    fn every_input_is_accounted_for() {
        let raises = || Outcome::Fails {
            what: "raises `ZeroDivisionError`".to_string(),
            message: "ZeroDivisionError: division by zero".to_string(),
        };
        let few = vec![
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
        ];
        // Two of nine are not enough to say anything.
        assert_eq!(
            judged(few.clone()),
            Ok(Compared::NotCompared(
                "only 2 of 9 inputs could be compared; the code raises `ZeroDivisionError` on 2 of \
                 9 inputs, such as f(2), where the model returns 7"
                    .to_string()
            ))
        );
        let more = std::iter::repeat_n((value("0"), answer("0")), 5);
        let result = judged(few.into_iter().chain(more).collect());
        let notes = [
            "the code raises `ZeroDivisionError` on 2 of 14 inputs, such as f(2), where the model returns 7",
            "the code returns a very long result on 1 of 14 inputs, such as f(4), which cannot be compared",
            "the code overflows its stack on 1 of 14 inputs, such as f(5); the model has no such limit",
            "the code does not finish in time on 1 of 14 inputs, such as f(6)",
            "inputs that are too much for Lean: 2, such as f(7)",
            "inputs left out because calls took too long or crashed: 1",
        ];
        assert_eq!(
            result,
            Ok(Compared::Agrees {
                inputs: 7,
                largest: Some(14),
                only_whole: true,
                caveats: vec![Caveat::NoResult],
                notes: notes.map(String::from).to_vec()
            })
        );
        assert!(matches!(
            judged(vec![(value("1"), None)]),
            Ok(Compared::NotCompared(_))
        ));
    }

    /// With large numbers, JavaScript can be wrong and the model right.
    #[test]
    fn differences_that_javascript_rounds_away_are_a_note() {
        let numbers = [7, 1 << 40, 1 << 41, 1 << 50];
        let cases = |may_round: bool| -> Vec<_> {
            let cases = numbers.map(|number| case(number, value(&number.to_string())));
            let cases = cases.into_iter().map(|case| Case {
                may_round: may_round && case.magnitude() > 1 << 40,
                ..case
            });
            cases.collect()
        };
        let mut answers = numbers.map(|number| answer(&number.to_string()));
        answers[2] = answer("1");
        let judge = |may_round| judge("f", SourceLanguage::TypeScript, &cases(may_round), &answers);
        let Ok(Compared::Agrees {
            inputs,
            largest,
            notes,
            ..
        }) = judge(true)
        else {
            panic!("{:?}", judge(true));
        };
        assert_eq!((inputs, largest), (3, Some(1 << 40)));
        let expected =
            "make a difference: f(2199023255552) returns 2199023255552, but the model returns 1";
        assert!(notes[0].ends_with(expected), "{notes:?}");
        assert_eq!(judge(false).unwrap_err().count, 1);
    }

    #[test]
    fn a_boolean_equals_a_number_in_python_only() {
        let same = |code, model, language| agreement(code, model, language) == Agreement::Full;
        let python = |code, model| same(code, model, SourceLanguage::Python);
        assert!(python("true", "1") && python("[false, 2]", "[0, 2]"));
        assert!(!python("true", "0"));
        assert!(!same("true", "1", SourceLanguage::Rust));
    }

    #[test]
    fn typescript_rounds_what_a_model_has_exactly() {
        let typescript = |code, model| agreement(code, model, SourceLanguage::TypeScript);
        for (code, model) in [
            ("0.3", "3/10"),
            ("5", "5/1"),
            ("[0.3333333333333333, none]", "[1/3, none]"),
            ("[1, \"a b\"]", "(1, \"a b\")"),
            ("{a: 0.1, b: 2}", "{a: 1/10, b: 2}"),
        ] {
            assert_eq!(
                typescript(code, model),
                Agreement::Full,
                "{code} and {model}"
            );
        }
        // Good enough, but `=== 0` is false for the second one, so somebody has to be told.
        for (code, model) in [("0.30000000000000004", "3/10"), ("[-2.7e-17]", "[0/1]")] {
            assert_eq!(typescript(code, model), Agreement::Close, "{code}");
        }
        // Beyond 2^53, not every whole number exists.
        let huge = typescript("[1, 1000000000000000100000]", "[1, 1000000000000000000001]");
        assert_eq!(huge, Agreement::Rough);
        for (code, model) in [
            ("57", "58"),
            ("0.3000001", "3/10"),
            // A model that says `Int` has to be right about it.
            ("0.30000000000000004", "0"),
            ("57.00000000000001", "57"),
            ("[1, 2]", "[1]"),
            ("\"a\"", "\"b\""),
            ("1", "none"),
        ] {
            assert_eq!(
                typescript(code, model),
                Agreement::None,
                "{code} and {model}"
            );
        }
    }

    #[test]
    fn says_where_a_missing_name_comes_from() {
        let source = "import { RATE as rate } from './rates';\nconst f = (n: number) => n * rate;";
        for reason in [
            |name| format!("it failed (ReferenceError: {name} is not defined)"),
            |name| format!("it needs `{name}`, which is not defined"),
        ] {
            assert_eq!(
                with_origin(reason("rate"), source),
                "it needs `rate`, which is imported from './rates'"
            );
            assert_eq!(with_origin(reason("other"), source), reason("other"));
        }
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
        let spec =
            "def Shop.f (n : Int) : Int := n\ndef Shop.f.precondition (n : Int) : Bool := n < 1";
        let spec = Spec::parse(spec).unwrap();
        let definitions = spec.definitions();
        let numbers = [0, 1000, 1001];
        let cases = numbers.map(|number| case(number, value(&number.to_string())));
        let signature = signature::signature(
            "def f(n: int): ...",
            SourceLanguage::Python,
            "f",
            &definitions[0].signature,
        );
        let signature = Signature {
            signed_result: Some(true),
            ..signature.unwrap()
        };
        let run = |lean| ModelRun {
            lean,
            spec: &spec,
            model: &definitions[0],
            precondition: None,
            signature: &signature,
            language: SourceLanguage::Python,
            cases: cases.to_vec(),
            answers: vec![None; cases.len()],
            outside: 0,
            left_out: 0,
            manageable: 0,
        };
        // The calls follow the prelude, the spec and an empty line.
        let second_call = PRELUDE.lines().count() + 2 + 1 + 2;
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
        assert_eq!(hanging.manageable, 1000);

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

        // Inputs that the model is not meant for do not count.
        let answers = "@auto-lean 0 0\n@auto-lean 1 outside\n@auto-lean 2 outside\n";
        let lean = ScriptedLean::new([accepted(answers)]);
        let mut limited = run(&lean);
        limited.precondition = precondition(&definitions[0], &definitions).unwrap();
        let result = limited.evaluate(Duration::from_secs(9), &mut lean_runs);
        assert_eq!(result.await.unwrap(), Ok(()));
        limited.leave_out_what_is_outside();
        assert_eq!((limited.cases.len(), limited.outside), (1, 2));
        let call = "(_root_.AutoLeanCompare.within (_root_.Shop.f.precondition 1000) \
                    fun _ => (_root_.Shop.f 1000))";
        assert!(lean.sources()[0].contains(call), "{}", lean.sources()[0]);
        let reason = "only 1 of the 3 inputs that were tried meet `Shop.f.precondition`";
        assert_eq!(limited.judge("f"), Ok(Compared::NotCompared(reason.into())));
        limited.outside = 1;
        let Ok(Compared::Agrees {
            inputs: 1, caveats, ..
        }) = limited.judge("f")
        else {
            panic!("{:?}", limited.judge("f"));
        };
        let caveat = Caveat::Precondition {
            name: "Shop.f.precondition".into(),
            condition: "n < 1".into(),
        };
        assert_eq!(caveats, [caveat]);
        (limited.cases, limited.answers) = (Vec::new(), Vec::new());
        let reason = "no input that was tried meets `Shop.f.precondition`";
        assert_eq!(limited.judge("f"), Ok(Compared::NotCompared(reason.into())));
    }

    /// If Lean cannot cope with the larger inputs, nobody should believe that they were tried.
    #[tokio::test]
    async fn inputs_that_took_too_long_are_counted() {
        let Ok(program) = Program::typescript("const f = (n) => n;").await else {
            eprintln!("skipped: Node.js is not installed");
            return;
        };
        let spec = "def f (n : Int) : Int := n\ndef f.precondition (n : Int) : Bool := n < 5000";
        let spec = Spec::parse(spec).unwrap();
        let definitions = spec.definitions();
        let signature = Signature {
            parameters: vec![signature::Parameter {
                ty: Type::Int(signature::Integer::Safe),
                by_reference: false,
            }],
            signed_result: Some(true),
        };
        let setup = Setup {
            program: Ok(program),
            literals: Literals::default(),
        };
        let few_are_meant = (0..5000).map(|at| format!("@auto-lean {at} {}\n", at < 200));
        let few_are_meant = accepted(&few_are_meant.collect::<String>());
        let lean = ScriptedLean::new([
            hung(),
            hung(),
            hung(),
            hung(),
            hung(),
            hung(),
            few_are_meant,
        ]);
        let mut run = ModelRun {
            lean: &lean,
            spec: &spec,
            model: &definitions[0],
            precondition: None,
            signature: &signature,
            language: SourceLanguage::TypeScript,
            cases: vec![case(1, value("1"))],
            answers: vec![answer("1")],
            outside: 0,
            left_out: 0,
            manageable: u128::MAX,
        };
        let more = run.enlarge("f", &setup, Duration::from_secs(9));
        run.left_out = more.await.unwrap().left_out;
        assert!(run.left_out > 600, "{}", run.left_out);
        let Ok(Compared::Agrees { caveats, .. }) = run.judge("f") else {
            panic!("{:?}", run.judge("f"));
        };
        assert_eq!(caveats, [Caveat::LeftOut(run.left_out)]);

        run.precondition = Some(&definitions[1]);
        let more = run.enlarge("f", &setup, Duration::from_secs(9));
        assert_eq!(more.await.unwrap().left_out, 200);
        assert!(lean.sources()[6].contains("(fun x0 => (_root_.f.precondition x0))"));
    }

    #[test]
    fn a_precondition_has_the_parameters_of_its_model() {
        for (written, expected) in [
            ("(n : Int) (on : Bool) : Bool := on", Ok(true)),
            (": Int → Bool → Bool := fun _ on => on", Ok(true)),
            ("(n : Int) : Bool := n < 1", Err(())),
            ("(n : Int) (on : Bool) : Prop := n < 1", Err(())),
        ] {
            let model = "def f (n : Int) (on : Bool) : Int := n\n";
            let spec = Spec::parse(&format!("{model}def f.precondition {written}\n")).unwrap();
            let definitions = spec.definitions();
            let found = precondition(&definitions[0], &definitions);
            assert_eq!(
                found.map(|one| one.is_some()).map_err(|_| ()),
                expected,
                "{written}"
            );
        }
        let alone = Spec::parse("def f : Int := 1\ndef g.precondition : Bool := true\n").unwrap();
        let definitions = alone.definitions();
        assert_eq!(precondition(&definitions[0], &definitions), Ok(None));
    }

    #[test]
    fn long_results_are_cut_where_they_differ() {
        let text = |number: usize| format!("[{}{number}, 1]", "12, ".repeat(100));
        let (code, model) = shorten_both(&text(7), &text(8));
        assert!(
            code.starts_with("...") && code.ends_with("12, 7, 1]"),
            "{code}"
        );
        assert!(
            model.ends_with("12, 8, 1]") && model.len() == code.len(),
            "{model}"
        );
        assert_eq!(shorten_both("1", "2"), ("1".to_string(), "2".to_string()));
        let (code, model) = shorten_both("[]", &text(8));
        assert_eq!((code.as_str(), model.len()), ("[]", MAX_SHOWN + 3));
    }
}
