//! Finds the exact places where the code begins to do something else: 37 days, and 37 days and
//! a millisecond. That is where `<` and `≤` differ, and where nearly every other mistake in a
//! number shows.

use std::collections::{BTreeMap, HashSet};

use super::explore::Tried;
use super::inputs::{Random, Value, int};
use super::runner::{Patience, Program, Search};
use super::signature::Type;

/// How many numbers of an input are changed.
const NUMBERS: usize = 6;
/// If every step changes the result, only the path through the code tells where something else
/// begins. That takes longer, so it is done only so often.
const BY_PATH: usize = 50;
/// In so many of these cases, numbers of all magnitudes are tried.
const MAGNITUDES: usize = 6;
/// How many edges are looked at, how many inputs are chosen in the end, and how much of a
/// result tells them apart.
const MOST_TRIED: usize = 1500;
const CHOSEN: usize = 400;
const MAX_RESULT: usize = 60;
/// How long texts can become, and lists.
const MAX_TEXT: i128 = 1000;
const MAX_LIST: i128 = 100;
/// The largest numbers that JavaScript knows exactly, and the last date.
const SAFE: i128 = (1 << 53) - 1;
const LAST_DATE: i128 = 8_640_000_000_000_000;

/// A number, a date or a length in an input.
struct Size<'a> {
    input: &'a [Value],
    /// The numbers of the parameter, the field, the element and so on, and how the code finds it.
    place: Vec<usize>,
    names: Vec<serde_json::Value>,
    kind: &'static str,
    /// How much smaller and how much larger it can become.
    room: [i64; 2],
}

impl Size<'_> {
    fn search(&self, is_down: bool, by_path: bool) -> Search<'_> {
        Search {
            input: self.input,
            place: self.names.clone(),
            kind: self.kind,
            is_down,
            most: self.room[usize::from(!is_down)],
            by_path,
        }
    }

    /// The input with a smaller or larger number at this place.
    fn moved(&self, by: i64) -> Option<Vec<Value>> {
        let mut input = self.input.to_vec();
        let (parameter, inner) = self.place.split_first()?;
        move_by(value_at(input.get_mut(*parameter)?, inner)?, by);
        Some(input)
    }
}

/// Inputs on both sides of the edges around `starts`.
pub(super) async fn edges(
    program: &Program,
    function: &str,
    types: &[&Type],
    starts: &[&[Value]],
    effort: usize,
) -> Vec<Tried> {
    let sizes = sizes(types, starts);
    let directions = sizes.iter().flat_map(|size| [(size, true), (size, false)]);
    let directions: Vec<(&Size<'_>, bool)> = directions.collect();
    let mut found = find(program, function, &directions, false).await;
    let steady = found.iter().filter(|(_, _, distances)| distances[1] == 1);
    let steady: Vec<_> = steady.map(|(size, is_down, _)| (*size, *is_down)).collect();
    found.extend(every_magnitude(&spread(&steady, MAGNITUDES)));
    if program.has_coverage() {
        found.extend(find(program, function, &spread(&steady, BY_PATH), true).await);
    }
    let sides = sides(found, MOST_TRIED * effort);
    let inputs: Vec<Vec<Value>> = sides.iter().flat_map(|(_, both)| both).cloned().collect();
    let observed = program.run(function, &inputs, Patience::LOW).await;
    let mut tried = inputs.into_iter().zip(observed.unwrap_or_default());
    let sides = sides.iter().map(|(place, inputs)| {
        let both = tried.by_ref().take(inputs.len());
        (place.as_slice(), both.collect())
    });
    choose(sides.collect(), CHOSEN * effort)
}

/// How far it is to the last value with which the function does the same, and to the first one
/// with which it does not. There can be more than one of these places in a direction.
type Found<'s> = (&'s Size<'s>, bool, [i64; 2]);

async fn find<'s>(
    program: &Program,
    function: &str,
    directions: &[(&'s Size<'s>, bool)],
    by_path: bool,
) -> Vec<Found<'s>> {
    if directions.is_empty() {
        return Vec::new();
    }
    let searches = directions.iter();
    let searches = searches.map(|(size, is_down)| size.search(*is_down, by_path));
    let edges = program.edges(function, &searches.collect::<Vec<_>>()).await;
    let edges = edges.into_iter().map(|(at, same, other)| {
        let (size, is_down) = directions[at];
        (size, is_down, [same, other])
    });
    edges.collect()
}

fn spread<T: Copy>(all: &[T], count: usize) -> Vec<T> {
    let step = all.len().div_ceil(count).max(1);
    all.iter().step_by(step).copied().collect()
}

/// Numbers from small to very large ones, for lack of edges.
fn every_magnitude<'s>(directions: &[(&'s Size<'s>, bool)]) -> Vec<Found<'s>> {
    let found = directions.iter().flat_map(|&(size, is_down)| {
        let most = size.room[usize::from(!is_down)];
        let distances = (0..31).map(|power| 4i64.pow(power));
        let distances = distances.take_while(move |distance| *distance <= most);
        distances.map(move |distance| (size, is_down, [distance, distance]))
    });
    found.collect()
}

/// The inputs on both sides of at most `most` of these edges, each with the place of the number
/// that changes. Many edges are found from several starting points.
fn sides(mut found: Vec<Found<'_>>, most: usize) -> Vec<(Vec<usize>, Vec<Vec<Value>>)> {
    let mut random = Random::new(7);
    found.sort_by_cached_key(|_| random.below(1 << 30));
    let mut seen = HashSet::new();
    let sides = found.into_iter().map(|(size, is_down, distances)| {
        let distances = distances.map(|distance| if is_down { -distance } else { distance });
        let inputs = distances.into_iter().filter_map(|by| size.moved(by));
        let inputs = inputs.filter(|input| seen.insert(input.clone()));
        (size.place.clone(), inputs.collect::<Vec<_>>())
    });
    let sides = sides.filter(|(_, inputs)| !inputs.is_empty());
    sides.take(most).collect()
}

/// As different ones as possible: a few for each number and what happens on both sides.
fn choose(mut edges: Vec<(&[usize], Vec<Tried>)>, wanted: usize) -> Vec<Tried> {
    let mut seen: BTreeMap<(Vec<usize>, Vec<String>), usize> = BTreeMap::new();
    edges.sort_by_cached_key(|(place, sides)| {
        let results = sides.iter().map(|(_, observed)| {
            let result = format!("{:?}", observed.outcome);
            result.chars().take(MAX_RESULT).collect()
        });
        let count = seen.entry((place.to_vec(), results.collect())).or_default();
        *count += 1;
        *count
    });
    let tried = edges.into_iter().flat_map(|(_, sides)| sides);
    tried.take(wanted).collect()
}

/// Some of the numbers, dates and lengths in each of these inputs.
fn sizes<'a>(types: &[&Type], starts: &[&'a [Value]]) -> Vec<Size<'a>> {
    let mut random = Random::new(6);
    let mut all = Vec::new();
    for input in starts {
        let mut found = Vec::new();
        for (parameter, (ty, value)) in types.iter().zip(*input).enumerate() {
            let mut place = (vec![parameter], vec![parameter.into()]);
            collect(ty, value, &mut place, &mut |kind, place, room| {
                found.push(Size {
                    input,
                    place: place.0.clone(),
                    names: place.1.clone(),
                    kind,
                    room,
                });
            });
        }
        while found.len() > NUMBERS {
            found.swap_remove(random.below(found.len()));
        }
        all.extend(found);
    }
    all
}

/// Where something is, in numbers and in the words of the code.
type Place = (Vec<usize>, Vec<serde_json::Value>);

fn collect(
    ty: &Type,
    value: &Value,
    place: &mut Place,
    add: &mut dyn FnMut(&'static str, &Place, [i64; 2]),
) {
    let mut size = |kind, value: i128, least: i128, most: i128| {
        let room = [value.saturating_sub(least), most.saturating_sub(value)];
        let room = room.map(|room| i64::try_from(room).unwrap_or(-1));
        if room.iter().all(|room| *room >= 0) {
            add(kind, place, room);
        }
    };
    match (ty, value) {
        (Type::Choice(_), _) | (_, Value::Null | Value::Undefined) => return,
        (Type::Optional { ty, .. }, value) => return collect(ty, value, place, add),
        (_, Value::Int { .. }) => size("int", value.order(), -SAFE, SAFE),
        (_, Value::Decimal(billionths)) => size("decimal", *billionths, -SAFE, SAFE),
        (_, Value::Date(date)) => size("date", (*date).into(), -LAST_DATE, LAST_DATE),
        (_, Value::Text(text)) => size("text", text.chars().count() as i128, 0, MAX_TEXT),
        (_, Value::List(items)) if !items.is_empty() => {
            size("list", items.len() as i128, 0, MAX_LIST);
        }
        _ => {}
    }
    let parts: Vec<(serde_json::Value, &Type, &Value)> = match (ty, value) {
        (Type::List(item), Value::List(items)) => {
            let items = items.iter().enumerate();
            items
                .map(|(index, value)| (index.into(), &**item, value))
                .collect()
        }
        (Type::Object { fields, .. }, Value::Object(values)) => {
            let fields = fields.iter().zip(values);
            let fields = fields.map(|((name, ty), (_, value))| (name.as_str().into(), ty, value));
            fields.collect()
        }
        _ => Vec::new(),
    };
    for (index, (name, ty, value)) in parts.into_iter().enumerate() {
        place.0.push(index);
        place.1.push(name);
        collect(ty, value, place, add);
        place.0.pop();
        place.1.pop();
    }
}

fn value_at<'v>(value: &'v mut Value, place: &[usize]) -> Option<&'v mut Value> {
    let Some((first, rest)) = place.split_first() else {
        return Some(value);
    };
    match value {
        Value::List(items) => value_at(items.get_mut(*first)?, rest),
        Value::Object(fields) => value_at(&mut fields.get_mut(*first)?.1, rest),
        _ => None,
    }
}

/// Changes a number, a date or a length, as the harness does it.
fn move_by(value: &mut Value, by: i64) {
    fn resize<T: Clone>(items: &mut Vec<T>, by: i64, otherwise: Option<T>) {
        let length = usize::try_from(items.len() as i64 + by).unwrap_or(0);
        if let Some(last) = items.last().cloned().or(otherwise) {
            items.resize(length, last);
        }
    }
    match value {
        Value::Int { .. } => *value = int(value.order() + i128::from(by)),
        Value::Decimal(billionths) => *billionths += i128::from(by),
        Value::Date(date) => *date += by,
        Value::Text(text) => {
            let mut chars = text.chars().collect();
            resize(&mut chars, by, Some('a'));
            *text = chars.into_iter().collect();
        }
        Value::List(items) => resize(items, by, None),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::translator::SourceLanguage;
    use crate::translator::compare::signature::Integer;

    /// Both sides of an edge are found, starting from an input that has nothing to do with it.
    #[tokio::test]
    async fn finds_the_exact_edges() {
        let text = |text: &str| Value::Text(text.to_string());
        let entry = Type::Object {
            name: "Entry".to_string(),
            fields: vec![
                ("due".to_string(), Type::Date),
                ("note".to_string(), Type::Text),
            ],
        };
        let of_entry = |due, note| {
            let fields = vec![
                ("due".to_string(), Value::Date(due)),
                ("note".to_string(), note),
            ];
            Value::Object(fields)
        };
        let whole = Type::Int(Integer::Safe);
        let list = |length| Value::List(vec![int(4); length]);
        for (code, ty, start, expected) in [
            // Nobody has written down this number of days.
            (
                "(e) => e.due > (30 + 7) * 86_400_000",
                entry.clone(),
                of_entry(5, text("ab")),
                [3_196_800_000, 3_196_800_001].map(|due| of_entry(due, text("ab"))),
            ),
            (
                "(e) => e.note.length <= 7",
                entry,
                of_entry(5, text("ab")),
                ["abbbbbb", "abbbbbbb"].map(|note| of_entry(5, text(note))),
            ),
            // The result changes with every number, so only the path tells.
            (
                "(n) => { if (n < -1234) return n * 2; return n; }",
                whole.clone(),
                int(3),
                [-1234, -1235].map(int),
            ),
            (
                "(x) => (x >= 0.375 ? 'much' : 'little')",
                Type::Decimal,
                Value::Decimal(2_000_000_000),
                [375_000_000, 374_999_999].map(Value::Decimal),
            ),
            // The search goes on behind the first edge.
            (
                "(n) => [40, 700, 9000].findIndex((limit) => n < limit)",
                whole.clone(),
                int(3),
                [8999, 9000].map(int),
            ),
            (
                "(xs) => xs.length > 23",
                Type::List(Box::new(whole)),
                list(2),
                [23, 24].map(list),
            ),
        ] {
            let Ok(program) = Program::typescript(&format!("const f = {code};")).await else {
                eprintln!("skipped: Node.js is not installed");
                return;
            };
            let found = edges(&program, "f", &[&ty], &[&[start]], 1).await;
            let found: Vec<_> = found
                .into_iter()
                .map(|(mut input, _)| input.remove(0))
                .collect();
            for input in expected {
                let is_there = found.contains(&input) || !program.has_coverage();
                let readable = input.readable(SourceLanguage::TypeScript);
                assert!(is_there, "{readable} is missing for {code}: {found:?}");
            }
        }
    }
}
