//! Tries theorems on many values before anybody spends time on proving them. A theorem
//! that fails is false, and the values say why. One whose hypotheses never hold says
//! nothing.

use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;
use std::time::Duration;

use regex::Regex;
use tokio::time::timeout;

use super::inputs::{Literals, Value, medium_inputs, product, size, spread};
use super::signature::{Integer, Type};
use super::{COMBINATIONS, SLOWNESS, literals, printed, shorten, start_of_file};
use crate::lean::guard::{TheoremBinder, as_read};
use crate::lean::{Definition, LeanChecker, LeanError, Spec, Structure, Theorem};
use crate::translator::SourceLanguage;

/// How long Lean may take for all theorems.
const LIMIT: Duration = Duration::from_secs(10);
/// At most this many combinations are tried for all theorems together.
const ALL_COMBINATIONS: usize = 60_000;
/// It takes fewer to see whether the hypotheses ever hold.
const FOR_HYPOTHESES: usize = 3000;
/// Looking at every pair of elements, as in "the list is in ascending order", takes long.
const LONGEST_LIST: usize = 24;
/// A theorem that holds for small numbers can still be false for large ones. As a date, the
/// second one is in the future.
const LARGE: [u128; 2] = [1_000_000, 2_000_000_000_000];
/// The relations whose sides are shown for a counterexample.
const RELATIONS: [&str; 9] = ["=", "≠", "≤", "<", "≥", ">", "↔", "<=", ">="];

/// A whole number, which the prelude writes with a denominator.
pub(super) static WHOLE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\b([0-9]+)/1\b").expect("valid regex"));

/// What there is to find out about a theorem.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::translator) enum Question {
    /// Nothing: it is proven, and only helps to prove others.
    None,
    /// Whether its hypotheses ever hold. It is proven, so it can only be false if something
    /// in the file deceives Lean.
    Hypotheses,
    /// Whether it is false.
    Truth,
}

/// What happened when a theorem was tried.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trial {
    /// How many combinations of values were tried.
    pub tried: usize,
    /// For how many of them all hypotheses hold.
    pub relevant: usize,
    /// Values for which the hypotheses hold but the conclusion does not, such as
    /// `lo = 1, hi = 2`, and what it says there if it is a comparison.
    pub counterexample: Option<String>,
}

/// Tries theorems about the functions in `source`. `None` stands for one that cannot be
/// tried, because it is about infinitely many values at once, for example.
pub(in crate::translator) async fn try_theorems(
    lean: &dyn LeanChecker,
    source: &str,
    language: SourceLanguage,
    spec: &Spec,
    theorems: &[(Theorem, Question)],
    lean_time: Duration,
) -> Result<Vec<Option<Trial>>, LeanError> {
    let literals = literals(source, language, spec);
    let structures = spec.structures();
    let mut start = start_of_file(spec, language);
    start.extend(structures.iter().map(|structure| {
        let name = &structure.qualified_name;
        format!("deriving instance DecidableEq for _root_.{name}\n")
    }));
    // Otherwise, Lean does not look into a hypothesis such as `h : Valid x`.
    let definitions = spec.definitions();
    let is_statement =
        |one: &&Definition| one.signature.last().is_some_and(|result| result == "Prop");
    let statements = definitions.iter().filter(is_statement);
    start.extend(statements.map(|definition| {
        let name = &definition.qualified_name;
        format!("attribute [reducible] _root_.{name}\n")
    }));
    let open = theorems.iter();
    let open = open
        .filter(|(_, question)| *question == Question::Truth)
        .count();
    let most = COMBINATIONS[0].min(ALL_COMBINATIONS / open.max(1));
    let mut trials = vec![None; theorems.len()];
    // A model that counts up to a number cannot be run with a large one.
    for (large, most) in [(&LARGE[..], most), (&[], most / 10)] {
        let candidates: Vec<_> = theorems
            .iter()
            .map(|(theorem, question)| {
                let most = match question {
                    Question::None => return None,
                    Question::Hypotheses => most.min(FOR_HYPOTHESES),
                    Question::Truth => most,
                };
                Candidate::new(theorem, *question, &structures, &literals, large, most)
            })
            .collect();
        let numbered = || candidates.iter().enumerate();
        let numbered = || numbered().filter_map(|(index, one)| Some((index, one.as_ref()?)));
        if numbered().next().is_none() {
            break;
        }
        let commands = numbered().map(|(index, candidate)| candidate.trials(index));
        let file = format!("{start}{}", commands.collect::<String>());
        let Ok(output) = timeout(lean_time * SLOWNESS + LIMIT, lean.check(&file)).await else {
            continue;
        };
        let output = output?.stdout;
        let marks: HashMap<usize, &str> = output.lines().filter_map(printed).collect();
        let mut counterexamples = Vec::new();
        for (index, candidate) in numbered() {
            let (trial, counterexample) = candidate.judge(index, &marks);
            trials[index] = (trial.tried > 0).then_some(trial);
            counterexamples.extend(counterexample.map(|input| (index, candidate, input)));
        }
        if counterexamples.is_empty() {
            break;
        }
        // Once more for these alone, to see what the theorems say there.
        let claims = counterexamples.iter();
        let claims = claims.filter_map(|(index, candidate, input)| candidate.claim(*index, input));
        let file = format!("{start}{}", claims.collect::<String>());
        let output = match timeout(lean_time * SLOWNESS + LIMIT, lean.check(&file)).await {
            Ok(output) => output?.stdout,
            Err(_) => String::new(),
        };
        let claims: HashMap<usize, &str> = output.lines().filter_map(printed).collect();
        for (index, candidate, input) in counterexamples {
            let mut text = candidate.readable(&input, language);
            if let Some(claim) = claims.get(&index).filter(|claim| !claim.is_empty()) {
                let claim = shorten(&WHOLE.replace_all(claim, "$1"));
                text.push_str(&format!(" (then it says {claim})"));
            }
            let trial = trials[index].as_mut().expect("it was tried");
            trial.counterexample = Some(text);
        }
        break;
    }
    Ok(trials)
}

/// Whether something has to hold for a theorem to say anything, as far as its form tells.
pub(in crate::translator) fn has_hypotheses(theorem: &Theorem, structures: &[Structure]) -> bool {
    let is_hypothesis = |binder: &TheoremBinder| data_type(&binder.words, structures).is_none();
    match &theorem.binders {
        Some(binders) => binders.iter().any(is_hypothesis) || has_implication(theorem),
        None => true,
    }
}

/// Whether there are hypotheses within the conclusion, as in `∀ x ∈ xs, 0 < x → ...`. They
/// are not looked at.
pub(in crate::translator) fn has_implication(theorem: &Theorem) -> bool {
    theorem.conclusion.contains(['→', '⇒']) || theorem.conclusion.contains("->")
}

/// A theorem with the values to try it on.
struct Candidate<'a> {
    theorem: &'a Theorem,
    question: Question,
    /// The variables to try values for, with their types.
    variables: Vec<(String, String)>,
    /// The other variables, in an order in which they can be calculated.
    determined: Vec<Determined>,
    /// Everything it needs to say something, or `True`.
    hypotheses: String,
    conclusion: String,
    /// All combinations of these are tried,
    values: Vec<Vec<Value>>,
    /// and these inputs.
    inputs: Vec<Vec<Value>>,
}

/// A variable that has its value from a hypothesis such as `f x = some r`. Trying values
/// for it would hardly ever fulfil that.
struct Determined {
    name: String,
    expression: String,
    is_optional: bool,
}

impl<'a> Candidate<'a> {
    fn new(
        theorem: &'a Theorem,
        question: Question,
        structures: &[Structure],
        literals: &Literals,
        large: &[u128],
        most: usize,
    ) -> Option<Self> {
        let mut variables = Vec::new();
        let mut types = Vec::new();
        let mut hypotheses = Vec::new();
        for binder in theorem.binders.as_ref()? {
            match data_type(&binder.words, structures) {
                Some(ty) => {
                    variables.push((binder.name.clone(), binder.ty.clone()));
                    types.push(ty);
                }
                None => hypotheses.push(as_read(&binder.ty)),
            }
        }
        // A hypothesis about one of two variables with the same name would be read as one
        // about the other.
        let mut names = HashSet::new();
        if !variables.iter().all(|(name, _)| names.insert(name.clone())) {
            return None;
        }
        let mut determined: Vec<Determined> = Vec::new();
        for hypothesis in &hypotheses {
            let Some(found) = determine(hypothesis, &variables) else {
                continue;
            };
            let is_needed_before = |one: &Determined| mentions(&one.expression, &found.name);
            if determined.iter().any(is_needed_before) {
                continue;
            }
            let at = variables.iter().position(|(name, _)| *name == found.name)?;
            variables.remove(at);
            types.remove(at);
            determined.push(found);
        }
        let mut hypotheses: Vec<_> = hypotheses.iter().map(|one| format!("({one})")).collect();
        if hypotheses.is_empty() {
            hypotheses.push("True".to_string());
        }
        let mut literals = literals.clone();
        let numbers = theorem.numbers.iter().chain(large);
        literals.numbers.splice(0..0, numbers.copied());
        let types: Vec<&Type> = types.iter().collect();
        Some(Self {
            theorem,
            question,
            variables,
            determined,
            hypotheses: hypotheses.join(" ∧ "),
            conclusion: as_read(&theorem.conclusion),
            values: spread(&types, &literals, most)?,
            inputs: match types.is_empty() {
                true => Vec::new(),
                false => medium_inputs(&types, &literals, most / 5, LONGEST_LIST),
            },
        })
    }

    /// Prints one mark for each combination, and one for each of the other inputs: `0` if a
    /// hypothesis does not hold, `1` if the conclusion holds, `2` if it does not.
    fn trials(&self, index: usize) -> String {
        let conclusion = &self.conclusion;
        // By itself, Lean does not look into the arms of a `match`.
        let mark = match mentions(conclusion, "match") {
            true => format!(
                "(@ite _ ({conclusion}) (by first | infer_instance | (split <;> infer_instance)) \
                 1 2)"
            ),
            false => format!("(if {conclusion} then 1 else 2)"),
        };
        let mut commands = self.marks(4 * index, &mark);
        // The conclusion of a proven theorem does not have to be one that can be calculated.
        if self.question == Question::Hypotheses {
            commands.push_str(&self.marks(4 * index + 2, "1"));
        }
        self.in_namespace(commands)
    }

    /// Prints `mark` for each combination behind `number`, and for each of the other inputs
    /// behind the next one. It is `0` where a hypothesis does not hold.
    fn marks(&self, number: usize, mark: &str) -> String {
        let mark = format!("(if {} then {mark} else 0)", self.hypotheses);
        let mark = self.with_determined(mark, "0");
        // No variable has this name, because it is reserved.
        let trial = "AutoLeanCompareTrial";
        let names = self.variables.iter().map(|(name, _)| format!(" {name}"));
        let names: String = names.collect();
        let types = self.variables.iter().map(|(_, ty)| format!("({ty}) → "));
        let types: String = types.collect();
        let function = match names.is_empty() {
            true => mark,
            false => format!("fun{names} =>\n{mark}"),
        };
        let text = format!("[_root_.AutoLeanCompare.Text.text false ({trial}{names})]");
        let mut reports = vec![report(number, &self.for_each(text, &self.values))];
        if !self.inputs.is_empty() {
            let words = self.inputs.iter().flatten().map(Value::words);
            let words = words.collect::<Vec<_>>().join(" ");
            let count = self.inputs.len();
            let rows = format!("_root_.AutoLeanCompare.rows false {trial} {count} \"{words}\"");
            reports.push(report(number + 1, &rows));
        }
        // If anything in it is wrong, Lean does not run it. A call of a definition that is wrong
        // would make Lean crash, and then nothing is known about the other theorems either.
        format!(
            "#eval! (let {trial} : {types}Nat :=\n{function};\n{})\n",
            reports.join(" *>\n")
        )
    }

    /// Prints what the conclusion says for one input. `None` if it is not a comparison, or
    /// several of them.
    fn claim(&self, index: usize, input: &[Value]) -> Option<String> {
        let claims = comparisons(&self.conclusion)?.into_iter();
        let claims = claims.map(|(left, relation, right)| {
            let text = |side: &str| format!("_root_.AutoLeanCompare.Text.text false ({side})");
            format!(
                "(if {left} {relation} {right} then [] else [{} ++ \" {relation} \" ++ {}])",
                text(left),
                text(right)
            )
        });
        let claims = claims.collect::<Vec<_>>().join(" ++ ");
        let claims = format!("[\" and \".intercalate ({claims})]");
        let values: Vec<_> = input.iter().map(|value| vec![value.clone()]).collect();
        let claims = self.for_each(self.with_determined(claims, "[]"), &values);
        Some(self.in_namespace(format!("#eval! {}\n", report(index, &claims))))
    }

    /// Gives the other variables their values. If one has none, the result is `otherwise`.
    fn with_determined(&self, mut result: String, otherwise: &str) -> String {
        for one in self.determined.iter().rev() {
            let (name, expression) = (&one.name, &one.expression);
            result = match one.is_optional {
                // A `|` must not stand further to the left than the first one.
                true => format!(
                    "(match ({expression}) with\n| some {name} =>\n{result}\n| none => {otherwise})"
                ),
                false => format!("(let {name} := {expression}; {result})"),
            };
        }
        result
    }

    /// A list of strings, given for one combination of values, for all of them.
    fn for_each(&self, mut strings: String, values: &[Vec<Value>]) -> String {
        for ((name, ty), values) in self.variables.iter().zip(values).rev() {
            let words: Vec<_> = values.iter().map(Value::words).collect();
            // Without its type, a variable could be taken for a natural number.
            strings = format!(
                "_root_.AutoLeanCompare.each (fun ({name} : {ty}) => {strings}) \"{}\"",
                words.join(" ")
            );
        }
        strings
    }

    /// The statement may use names from the namespace the theorem is in.
    fn in_namespace(&self, commands: String) -> String {
        match self.theorem.name.rsplit_once('.') {
            Some((namespace, _)) => format!("namespace {namespace}\n{commands}end {namespace}\n"),
            None => commands,
        }
    }

    /// The result, and the smallest input for which the theorem is false.
    fn judge(&self, index: usize, marks: &HashMap<usize, &str>) -> (Trial, Option<Vec<Value>>) {
        let first = [4 * index, 4 * index + 2];
        let is_there =
            |first: &usize| marks.contains_key(first) || marks.contains_key(&(first + 1));
        let first = first.into_iter().find(is_there).unwrap_or(4 * index);
        let mut trial = Trial {
            tried: 0,
            relevant: 0,
            counterexample: None,
        };
        let mut failing = Vec::new();
        for (number, inputs) in (first..).zip([product(&self.values), self.inputs.clone()]) {
            let Some(marks) = marks
                .get(&number)
                .filter(|marks| marks.len() == inputs.len())
            else {
                continue;
            };
            trial.tried += inputs.len();
            trial.relevant += marks.bytes().filter(|mark| *mark != b'0').count();
            let failed = inputs.into_iter().zip(marks.bytes());
            failing.extend(
                failed
                    .filter(|(_, mark)| *mark == b'2')
                    .map(|(input, _)| input),
            );
        }
        let smallest = failing.into_iter().min_by_key(|input| size(input));
        (trial, smallest)
    }

    fn readable(&self, input: &[Value], language: SourceLanguage) -> String {
        let values = self.variables.iter().zip(input);
        let values =
            values.map(|((name, _), value)| format!("{name} = {}", value.readable(language)));
        values.collect::<Vec<_>>().join(", ")
    }
}

/// What prints strings behind a number.
fn report(number: usize, strings: &str) -> String {
    format!("_root_.AutoLeanCompare.reportMarks {number} ({strings})")
}

/// Reads `f x = r` or `f x = some r`, where `r` is one of the variables.
fn determine(hypothesis: &str, variables: &[(String, String)]) -> Option<Determined> {
    let comparisons = comparisons(hypothesis)?;
    let [(left, "=", right)] = comparisons.as_slice() else {
        return None;
    };
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(expression, side)| {
            let is_optional = side.starts_with("some ");
            let name = side.strip_prefix("some ").unwrap_or(side).trim();
            let is_variable = variables.iter().any(|(variable, _)| variable == name);
            (is_variable && !mentions(expression, name)).then(|| Determined {
                name: name.to_string(),
                expression: expression.to_string(),
                is_optional,
            })
        })
}

fn mentions(expression: &str, name: &str) -> bool {
    let is_part_of_a_name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '«' | '»');
    let mut words = expression.split(|c| !is_part_of_a_name(c));
    words.any(|word| word == name)
}

/// Splits `a ≤ b ∧ b = c` into its comparisons. `None` if there is anything else.
fn comparisons(conclusion: &str) -> Option<Vec<(&str, &str, &str)>> {
    let mut found = Vec::new();
    let mut depth = 0usize;
    let mut start = 0;
    let mut relation: Option<(usize, &str)> = None;
    let mut at = 0;
    let ended = [(conclusion.len(), "∧")];
    let words = conclusion.split_inclusive(' ').map(|word| {
        let position = at;
        at += word.len();
        (position, word.trim_end())
    });
    for (position, word) in words.chain(ended) {
        if depth == 0 {
            if word == "∧" {
                let (at, symbol) = relation.take()?;
                let left = conclusion[start..at].trim();
                let right = conclusion[at + symbol.len()..position].trim();
                found.push((left, symbol, right));
                start = (position + word.len()).min(conclusion.len());
            } else if RELATIONS.contains(&word) {
                if relation.is_some() {
                    return None;
                }
                relation = Some((position, word));
            } else if ["∨", "→", "¬", "∀", "∃", "fun", "if", "match", "let"].contains(&word)
            {
                return None;
            }
        }
        for c in word.chars() {
            match c {
                '(' | '[' | '{' | '⟨' => depth += 1,
                ')' | ']' | '}' | '⟩' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    Some(found)
}

/// The type of a variable. `None` for everything else, which is a hypothesis.
fn data_type(words: &[String], structures: &[Structure]) -> Option<Type> {
    let boxed = |inner| data_type(inner, structures).map(Box::new);
    let fixed = |signed, bits| Some(Type::Int(Integer::Fixed { signed, bits }));
    match words {
        [open, inner @ .., close] if open == "(" && close == ")" => data_type(inner, structures),
        [one] => match one.as_str() {
            "Bool" => Some(Type::Bool),
            "Int" => Some(Type::Int(Integer::Safe)),
            "Nat" => Some(Type::Int(Integer::Natural)),
            "Rat" => Some(Type::Decimal),
            "String" => Some(Type::Text),
            "UInt8" => fixed(false, 8),
            "UInt16" => fixed(false, 16),
            "UInt32" => fixed(false, 32),
            "UInt64" | "USize" => fixed(false, 64),
            "Int8" => fixed(true, 8),
            "Int16" => fixed(true, 16),
            "Int32" => fixed(true, 32),
            "Int64" | "ISize" => fixed(true, 64),
            name => {
                let mut structures_found = structures.iter();
                let found =
                    structures_found.find(|one| one.name == name || one.qualified_name == name)?;
                let fields = found.fields.iter().map(|field| {
                    let name = field.name.trim_matches(['«', '»']).to_string();
                    Some((name, data_type(&field.ty, structures)?))
                });
                Some(Type::Object {
                    name: found.qualified_name.clone(),
                    fields: fields.collect::<Option<_>>()?,
                })
            }
        },
        [outer, inner @ ..] if outer == "Option" => Some(Type::Optional {
            ty: boxed(inner)?,
            null: true,
            undefined: false,
        }),
        [outer, inner @ ..] if outer == "List" || outer == "Array" => {
            Some(Type::List(boxed(inner)?))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn takes_a_conclusion_apart() {
        assert_eq!(
            comparisons("0 ≤ f (a = b) c ∧ f [x < y] ≠ g x"),
            Some(vec![("0", "≤", "f (a = b) c"), ("f [x < y]", "≠", "g x")])
        );
        for other in [
            "f x",
            "a = b ∧ p x",
            "a = b ∨ b = c",
            "(∀ x, x = y) → a < b",
            "a < b < c",
        ] {
            assert_eq!(comparisons(other), None, "{other}");
        }
    }
}
