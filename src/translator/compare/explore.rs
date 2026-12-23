//! Looks for inputs that reach what others do not.
//!
//! A function that wants several things at once, as in `a.id === b.id && !a.hold && a.end <=
//! now`, returns the same for nearly every random input, and so does a model that is wrong
//! where it matters. So the inputs are changed a little, again and again, as a fuzzer does it:
//! preferably those that did something rare.

use std::collections::{BTreeMap, HashSet};
use std::time::{Duration, Instant};

use super::edges::edges;
use super::inputs::{Literals, Random, Value, Variation};
use super::runner::{Observed, Outcome, Patience, Program};
use super::signature::Type;

/// How many inputs are tried in a round, and how few if the code is so slow that it takes
/// longer than this for all of them.
const PER_ROUND: [usize; 2] = [4000, 500];
const LONG_ROUND: Duration = Duration::from_millis(400);
const ROUNDS: usize = 24;
/// The search ends after so many rounds in which nothing new was found, or after this time,
/// which only a busy computer or a slow function needs. If there are parts of the code that no
/// input has reached, it takes more of both.
const FRUITLESS: [usize; 2] = [3, 10];
const LIMIT: [Duration; 2] = [Duration::from_secs(10), Duration::from_secs(40)];
/// How many different things a function can do before the search loses track.
const MAX_GROUPS: usize = 300;
/// How many kinds of results are told apart, and by how many of their characters.
const MAX_KINDS: usize = 24;
const MAX_WORD: usize = 24;
const FEW: usize = 12;
const MAX_SHAPE: usize = 60;
/// The harness looks at so many inputs together. If the first ones have reached everything
/// that is known, it notices what is new.
const TOGETHER: usize = 64;
/// How many inputs are chosen in the end, and how many numbers and other values there can be
/// in them.
const CHOSEN: usize = 600;
const MAX_VALUES: usize = 40_000;
/// From how many inputs the edges are looked for.
const STARTS: usize = 100;
/// How many inputs are made by a single change, and in how many places of an input at most.
const NEIGHBOURS: usize = 600;
const PLACES: usize = 12;

/// An input and what the code did with it.
pub(super) type Tried = (Vec<Value>, Observed);

/// Inputs from everything the code was seen to do, about the same number of each.
pub(super) async fn explore(
    program: &Program,
    function: &str,
    types: &[&Type],
    literals: &Literals,
    effort: usize,
) -> Vec<Tried> {
    let started = Instant::now();
    let mut random = Random::new(4);
    let variation = Variation::new(types, literals);
    let mut kinds = Kinds::default();
    let mut groups: BTreeMap<(Option<usize>, usize), Vec<Tried>> = BTreeMap::new();
    let mut seen = HashSet::new();
    let mut fruitless = 0;
    let mut patience = 0;
    let mut per_round = PER_ROUND[0];
    for _ in 0..ROUNDS {
        // Those that few inputs have reached come first.
        let mut rare: Vec<&Vec<Tried>> = groups.values().collect();
        rare.sort_by_key(|tried| tried.len());
        rare.truncate(TOGETHER);
        let mut inputs: Vec<Vec<Value>> = rare.iter().map(|tried| tried[0].0.clone()).collect();
        let known = inputs.len();
        for attempt in 0..per_round {
            let mut input = match rare.get(attempt % (rare.len() + 1)) {
                Some(tried) => tried[random.below(tried.len())].0.clone(),
                None => variation.fresh(&mut random),
            };
            for _ in 0..1 + random.below(3) {
                variation.change(&mut input, &mut random);
            }
            if seen.insert(input.clone()) {
                inputs.push(input);
            }
        }
        let Ok(observed) = program.run_with_paths(function, &inputs).await else {
            break;
        };
        let time: Duration = observed.iter().map(|observed| observed.duration).sum();
        let before = groups.len();
        if groups.is_empty() {
            let results = observed.iter().map(|observed| &observed.outcome);
            kinds.look_at(results);
        }
        for tried in inputs.into_iter().zip(observed).skip(known) {
            let Some(kind) = kinds.of(&tried.1.outcome) else {
                continue;
            };
            let group = (tried.1.path, kind);
            if groups.len() < MAX_GROUPS || groups.contains_key(&group) {
                groups.entry(group).or_default().push(tried);
            }
        }
        fruitless = match groups.len() == before {
            true => fruitless + 1,
            false => 0,
        };
        let is_over = |patience: usize| {
            fruitless >= FRUITLESS[patience] || started.elapsed() > LIMIT[patience]
        };
        if patience == 0 && is_over(0) {
            let one_of_each = groups.values().map(|tried| tried[0].0.clone());
            let one_of_each: Vec<_> = one_of_each.collect();
            let unreached = program.unreached(function, &one_of_each).await;
            if unreached.is_some_and(|parts| !parts.is_empty()) {
                patience = 1;
            }
        }
        if is_over(patience) {
            break;
        }
        if time > LONG_ROUND {
            per_round = PER_ROUND[1].max(per_round / 2);
        }
    }
    let groups: Vec<Vec<Tried>> = groups.into_values().collect();
    let starts = starts(&groups);
    let changed = starts.iter().take(NEIGHBOURS / PLACES);
    let changed = changed.flat_map(|start| variation.neighbours(start, PLACES, &mut random));
    let mut seen = HashSet::new();
    let changed: Vec<_> = changed.filter(|input| seen.insert(input.clone())).collect();
    let (observed, edges) = tokio::join!(
        program.run(function, &changed, Patience::LOW),
        edges(program, function, types, &starts, effort)
    );
    let changed = changed.into_iter().zip(observed.unwrap_or_default());
    let changed: Vec<Tried> = changed.collect();
    let mut chosen = choose(groups, CHOSEN * effort);
    chosen.extend(changed);
    chosen.extend(edges);
    chosen
}

/// Some inputs from every group, as different ones as possible: one of each, then the second
/// one of each and so on, those from small groups first.
fn starts(groups: &[Vec<Tried>]) -> Vec<&[Value]> {
    let mut order: Vec<_> = groups.iter().collect();
    order.sort_by_key(|group| group.len());
    let spread = order.into_iter().map(|group| {
        let step = group.len().div_ceil(STARTS).max(1);
        group.iter().step_by(step).collect::<Vec<_>>()
    });
    let spread: Vec<Vec<&Tried>> = spread.collect();
    let rounds = (0..STARTS).flat_map(|at| spread.iter().filter_map(move |group| group.get(at)));
    let starts = rounds.map(|(input, _)| input.as_slice());
    starts.take(STARTS).collect()
}

/// The kinds of results that were seen. If there are too many, the others are all the same,
/// so that they do not hide which parts of the code were reached.
#[derive(Default)]
struct Kinds {
    known: Vec<String>,
    /// Whether there are so few different results that each of them is a kind of its own.
    few: bool,
}

impl Kinds {
    /// Looks at the first results.
    fn look_at<'o>(&mut self, outcomes: impl Iterator<Item = &'o Outcome>) {
        let mut different = HashSet::new();
        for outcome in outcomes {
            if let Outcome::Value(text) = outcome {
                different.insert(text);
            }
        }
        self.few = different.len() <= FEW;
    }

    /// The number of a kind. `None` for a result that cannot be compared.
    fn of(&mut self, outcome: &Outcome) -> Option<usize> {
        let kind = match outcome {
            // Often one of a few words
            Outcome::Value(text)
                if (self.few || text.starts_with('"')) && text.len() <= MAX_WORD =>
            {
                text.clone()
            }
            Outcome::Value(text) => shape(text),
            Outcome::Fails { what, .. } => what.clone(),
            _ => return None,
        };
        let known = self.known.iter().position(|other| *other == kind);
        Some(known.unwrap_or_else(|| {
            if self.known.len() < MAX_KINDS {
                self.known.push(kind);
                self.known.len() - 1
            } else {
                MAX_KINDS
            }
        }))
    }
}

/// The beginning of a result, with `s` for each string and `0`, `1` or `-1` for each number.
fn shape(text: &str) -> String {
    let mut shape = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if shape.len() >= MAX_SHAPE {
            break;
        }
        if c == '"' {
            while let Some(c) = chars.next().filter(|c| *c != '"') {
                if c == '\\' {
                    chars.next();
                }
            }
            shape.push('s');
        } else if c.is_ascii_digit() {
            let mut is_zero = c == '0';
            while let Some(c) = chars.next_if(|c| c.is_ascii_digit() || *c == '.') {
                is_zero &= c == '0' || c == '.';
            }
            shape.push(if is_zero { '0' } else { '1' });
        } else {
            shape.push(c);
        }
    }
    shape
}

/// About the same number of inputs from every group, small and large ones.
fn choose(mut groups: Vec<Vec<Tried>>, wanted: usize) -> Vec<Tried> {
    groups.sort_by_key(Vec::len);
    let mut chosen = Vec::new();
    let mut values = 0;
    let count = groups.len();
    for (index, group) in groups.into_iter().enumerate() {
        let share = (wanted - chosen.len()).div_ceil(count - index);
        let step = group.len().div_ceil(share.max(1)).max(1);
        for tried in group.into_iter().step_by(step) {
            values += tried.0.iter().map(Value::count).sum::<usize>();
            if values > MAX_VALUES || chosen.len() == wanted {
                return chosen;
            }
            chosen.push(tried);
        }
    }
    chosen
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::translator::compare::signature::Integer;

    fn object(name: &str, fields: Vec<(&str, Type)>) -> Type {
        Type::Object {
            name: name.to_string(),
            fields: fields
                .into_iter()
                .map(|(name, ty)| (name.to_string(), ty))
                .collect(),
        }
    }

    fn optional(ty: Type) -> Type {
        Type::Optional {
            ty: Box::new(ty),
            null: true,
            undefined: false,
        }
    }

    #[test]
    fn results_are_only_told_apart_roughly() {
        assert_eq!(
            shape("{id: \"a \\\" 1\", sum: -12.5, xs: [0, 0.0, true]}"),
            "{id: s, sum: -1, xs: [0, 0, true]}"
        );
        let mut kinds = Kinds::default();
        let mut of = |text: &str| kinds.of(&Outcome::Value(text.to_string()));
        let few = [of("\"high\""), of("\"low\""), of("17"), of("4"), of("0")];
        assert_eq!(few, [Some(0), Some(1), Some(2), Some(2), Some(3)]);
        for number in 0..100 {
            of(&format!("\"{number}\""));
        }
        assert_eq!((of("\"new\""), of("\"low\"")), (Some(MAX_KINDS), Some(1)));
        assert_eq!(kinds.of(&Outcome::TooSlow), None);
    }

    /// Everything has to fit before this returns `true`: two equal names, two equal dates,
    /// one of three numbers, and dates that are far enough apart but not too far.
    #[tokio::test]
    async fn finds_what_random_inputs_never_reach() {
        let code = "\
const isRefundable = (order, slip, now) => {
  if (!order.sent || order.used || order.code !== slip.code) return false;
  if (![14, 30, 60].some((days) => days === order.days)) return false;
  if (order.sent.getTime() !== slip.sent.getTime()) return false;
  if (order.sent - order.paid < 86_400_000) return false;
  return now - order.sent >= 86_400_000 && now - order.sent <= order.days * 86_400_000;
};
";
        let Ok(program) = Program::typescript(code).await else {
            eprintln!("skipped: Node.js is not installed");
            return;
        };
        let order = object(
            "Order",
            vec![
                ("code", optional(Type::Text)),
                ("used", Type::Bool),
                ("days", Type::Int(Integer::Safe)),
                ("paid", Type::Date),
                ("sent", optional(Type::Date)),
            ],
        );
        let slip = object("Slip", vec![("code", Type::Text), ("sent", Type::Date)]);
        let literals = Literals {
            numbers: vec![14, 30, 60, 86_400_000],
            ..Literals::default()
        };
        let types = [&order, &slip, &Type::Date];
        let started = Instant::now();
        let found = explore(&program, "isRefundable", &types, &literals, 1).await;
        let positive = found
            .iter()
            .filter(|(_, observed)| observed.outcome == Outcome::Value("true".into()))
            .count();
        eprintln!(
            "{} inputs, {positive} true, {:?}",
            found.len(),
            started.elapsed()
        );
        assert!(positive >= 20, "{positive} of {}", found.len());
    }
}
