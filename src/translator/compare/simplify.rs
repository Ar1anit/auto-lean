//! Makes an input on which the code and its model differ as simple as possible. In a list of
//! ten objects with many fields, nobody sees what matters.

use super::inputs::{Random, Value, missing};
use super::signature::Type;

/// At most so many changes are tried at once.
const MAX_CHANGES: usize = 600;
/// How many ways to make several changes together are tried.
const TOGETHER: usize = 400;
/// Longer lists lose only halves, not single elements.
const MAX_ELEMENTS: usize = 40;
/// How many of the dates are moved.
const MAX_DATES: usize = 10;
const DAY: i64 = 86_400_000;

/// Where something is: the number of the parameter, then those of fields and elements.
type Place = Vec<usize>;

/// Something that makes one place of an input simpler.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Change {
    place: Place,
    /// Which of these places are the same field of different elements.
    field: Place,
    /// The simpler value. `None` takes an element out of its list.
    value: Option<Value>,
}

/// Changes that are made together.
pub(super) type Changes = Vec<Change>;

/// How much there is to read and to wonder about in an input.
pub(super) fn complexity(input: &[Value]) -> usize {
    // 1000 is easier to read than 1234, but not as easy as 7.
    let digits = |number: u128| match number {
        0 => 0,
        _ => number.to_string().len() + number.to_string().trim_end_matches('0').len(),
    };
    let parts = input.iter().map(|value| match value {
        Value::Null | Value::Undefined | Value::Bool(_) => 1,
        Value::Int {
            negative,
            magnitude,
        } => 1 + digits(*magnitude) + usize::from(*negative),
        Value::Decimal(billionths) => {
            1 + digits(billionths.unsigned_abs()) + usize::from(*billionths < 0)
        }
        Value::Date(0) => 1,
        Value::Date(date) if date % DAY == 0 => 1 + (date / DAY).to_string().len(),
        Value::Date(date) => 5 + date.to_string().len(),
        Value::Text(text) => {
            1 + text
                .chars()
                .map(|c| if c.is_ascii() { 1 } else { 2 })
                .sum::<usize>()
        }
        Value::List(items) => 2 + complexity(items),
        Value::Object(fields) => {
            let values = fields
                .iter()
                .map(|(_, value)| complexity(std::slice::from_ref(value)));
            2 + values.sum::<usize>()
        }
    });
    parts.sum()
}

/// Each single change, for each place the most drastic one first, and the same change to all
/// elements of a list, because it often matters that some of them are equal.
pub(super) fn changes(types: &[&Type], input: &[Value]) -> Vec<Changes> {
    let mut single = Vec::new();
    for (index, (ty, value)) in types.iter().zip(input).enumerate() {
        collect(ty, value, &mut vec![index], &mut vec![index], &mut single);
    }
    let mut everywhere: Vec<Changes> = Vec::new();
    for change in single.iter().filter(|change| change.value.is_some()) {
        let mut groups = everywhere.iter_mut();
        match groups.find(|group| group[0].field == change.field) {
            Some(group) if group.iter().any(|known| known.place == change.place) => {}
            Some(group) => group.push(change.clone()),
            None => everywhere.push(vec![change.clone()]),
        }
    }
    everywhere.retain(|group| group.len() > 1);
    let mut values = Vec::new();
    for (index, value) in input.iter().enumerate() {
        collect_values(value, &mut vec![index], &mut values);
    }
    everywhere.extend(equal_values(&single, &values));
    everywhere.extend(moved_dates(&values));
    // The outer ones, which can make the others unnecessary, come first.
    single.sort_by_key(|change: &Change| change.place.len());
    everywhere.extend(single.into_iter().map(|change| vec![change]));
    everywhere.truncate(MAX_CHANGES);
    everywhere
}

/// The same change for all places that have the same value, such as the number of a customer.
fn equal_values(single: &[Change], values: &[(Place, &Value)]) -> Vec<Changes> {
    let mut found: Vec<Changes> = Vec::new();
    for (index, (place, value)) in values.iter().enumerate() {
        let is_new = !values[..index].iter().any(|(_, other)| other == value);
        let same: Vec<_> = values.iter().filter(|(_, other)| other == value).collect();
        if !is_new || same.len() < 2 {
            continue;
        }
        for change in single.iter().filter(|change| change.place == *place) {
            // Not every place can take every value.
            let equal = same.iter().map(|(place, _)| {
                let mut others = single.iter();
                others.find(|other| other.place == *place && other.value == change.value)
            });
            let equal: Option<Changes> = equal.map(|other| other.cloned()).collect();
            found.extend(equal.filter(|_| change.value.is_some()));
        }
    }
    found
}

/// For dates, only the time between them matters, more often than not. So all are moved
/// together, or those behind one of them come closer.
fn moved_dates(values: &[(Place, &Value)]) -> Vec<Changes> {
    let dates = values.iter().filter_map(|(place, value)| match value {
        Value::Date(date) => Some((place, *date)),
        _ => None,
    });
    let dates: Vec<_> = dates.collect();
    let mut different: Vec<i64> = dates.iter().map(|(_, date)| *date).collect();
    different.sort_unstable();
    different.dedup();
    different.truncate(MAX_DATES);
    let mut found = Vec::new();
    let mut shift = |from: i64, by: i64| {
        let moved = dates.iter().filter(|(_, date)| by != 0 && *date >= from);
        let moved = moved.map(|(place, date)| Change {
            place: place.to_vec(),
            field: place.to_vec(),
            value: Some(Value::Date(date.saturating_sub(by))),
        });
        found.push(moved.collect());
    };
    for (index, date) in different.iter().enumerate() {
        shift(i64::MIN, *date);
        if index > 0 {
            let distance = date.saturating_sub(different[index - 1]);
            for closer in [0, DAY, distance / DAY * DAY] {
                shift(*date, distance.saturating_sub(closer).max(0));
            }
        }
    }
    found.retain(|changes: &Changes| !changes.is_empty());
    found
}

/// Everything in an input that has no parts of its own.
fn collect_values<'v>(value: &'v Value, place: &mut Place, found: &mut Vec<(Place, &'v Value)>) {
    let parts: Vec<&Value> = match value {
        Value::List(items) => items.iter().collect(),
        Value::Object(fields) => fields.iter().map(|(_, value)| value).collect(),
        _ => return found.push((place.clone(), value)),
    };
    for (index, part) in parts.into_iter().enumerate() {
        place.push(index);
        collect_values(part, place, found);
        place.pop();
    }
}

fn collect(
    ty: &Type,
    value: &Value,
    place: &mut Place,
    field: &mut Place,
    found: &mut Vec<Change>,
) {
    let mut replace = |values: Vec<Value>| {
        let values = values.into_iter().filter(|simpler| simpler != value);
        found.extend(values.map(|value| Change {
            place: place.clone(),
            field: field.clone(),
            value: Some(value),
        }));
    };
    match (ty, value) {
        (_, Value::Null | Value::Undefined | Value::Bool(_)) => {}
        (
            Type::Optional {
                ty,
                null,
                undefined,
            },
            _,
        ) => {
            replace(missing(*null, *undefined).into_iter().take(1).collect());
            collect(ty, value, place, field, found);
        }
        (Type::Choice(values), _) => {
            // One of them has to be the simplest, or there would be no end.
            let before = values.iter().take_while(|other| *other != value);
            replace(before.take(1).cloned().collect());
        }
        (Type::Object { fields, .. }, Value::Object(values)) => {
            for (index, ((_, ty), (_, value))) in fields.iter().zip(values).enumerate() {
                place.push(index);
                field.push(index);
                collect(ty, value, place, field, found);
                field.pop();
                place.pop();
            }
        }
        (Type::List(item), Value::List(items)) => {
            let (first, second) = items.split_at(items.len() / 2);
            if !items.is_empty() {
                replace(
                    [&[], first, second]
                        .map(|part| Value::List(part.to_vec()))
                        .into(),
                );
            }
            for (index, value) in items.iter().enumerate().take(MAX_ELEMENTS) {
                place.push(index);
                field.push(usize::MAX);
                found.push(Change {
                    place: place.clone(),
                    field: field.clone(),
                    value: None,
                });
                collect(item, value, place, field, found);
                field.pop();
                place.pop();
            }
        }
        _ => replace(value.simpler()),
    }
}

/// The input with these changes. Those to something that is no longer there have no effect.
pub(super) fn changed(input: &[Value], changes: &[Change]) -> Vec<Value> {
    let mut changes: Vec<&Change> = changes.iter().collect();
    // From the back, so that the numbers of the elements in front stay the same.
    changes.sort_by(|first, second| second.place.cmp(&first.place));
    let mut input = input.to_vec();
    for change in changes {
        let (first, inner) = change
            .place
            .split_first()
            .expect("it starts with a parameter");
        change_at(&mut input[*first], inner, &change.value);
    }
    input
}

fn change_at(value: &mut Value, place: &[usize], new: &Option<Value>) {
    match (place, value, new) {
        ([], value, Some(new)) => *value = new.clone(),
        ([index], Value::List(items), None) if *index < items.len() => {
            items.remove(*index);
        }
        ([index, inner @ ..], Value::List(items), _) => {
            if let Some(value) = items.get_mut(*index) {
                change_at(value, inner, new);
            }
        }
        ([index, inner @ ..], Value::Object(fields), _) => {
            if let Some((_, value)) = fields.get_mut(*index) {
                change_at(value, inner, new);
            }
        }
        _ => {}
    }
}

/// Different selections of the useful changes, all of them among these.
pub(super) fn together(useful: &[Changes]) -> Vec<Changes> {
    // The first one for each place is the most drastic one.
    let mut all: Vec<&Changes> = Vec::new();
    for changes in useful {
        let is_same =
            |known: &&Changes| known.len() == changes.len() && known[0].place == changes[0].place;
        if !all.iter().any(is_same) {
            all.push(changes);
        }
    }
    if all.len() < 2 {
        return Vec::new();
    }
    let mut random = Random::new(5);
    let selections = (0..TOGETHER).map(|attempt| {
        // How many in eight, for each kind of change: sometimes nearly everything can go, and
        // sometimes only a few elements of a list.
        let mut shares = [8; 3];
        if attempt > 0 {
            shares = shares.map(|_| [0, 1, 2, 4, 6, 7, 8, 8][random.below(8)]);
        }
        let chosen = all.iter().filter(|changes| {
            let kind = match changes.as_slice() {
                [Change { value: None, .. }] => 0,
                [_] => 1,
                _ => 2,
            };
            random.below(8) < shares[kind]
        });
        chosen.flat_map(|changes| changes.iter().cloned()).collect()
    });
    selections
        .filter(|changes: &Changes| !changes.is_empty())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::translator::SourceLanguage;
    use crate::translator::compare::signature::Integer;

    fn int(value: i64) -> Value {
        Value::Int {
            negative: value < 0,
            magnitude: value.unsigned_abs().into(),
        }
    }

    fn order(net: i64, note: Value) -> Value {
        Value::Object(vec![
            ("net".to_string(), int(net)),
            ("note".to_string(), note),
        ])
    }

    /// Repeats single changes and several together, as the comparison does.
    fn simplest(types: &[&Type], input: Vec<Value>, is_wrong: impl Fn(&[Value]) -> bool) -> String {
        let text = |input: &[Value]| {
            let values = input
                .iter()
                .map(|value| value.readable(SourceLanguage::TypeScript));
            values.collect::<Vec<_>>().join(", ")
        };
        let mut current = input;
        for _ in 0..8 {
            let single = changes(types, &current);
            let useful = single
                .into_iter()
                .filter(|one| is_wrong(&changed(&current, one)));
            let useful: Vec<_> = useful.collect();
            let parts = together(&useful)
                .into_iter()
                .map(|part| changed(&current, &part));
            let single = useful.iter().map(|one| changed(&current, one));
            let candidates = parts.chain(single).filter(|input| is_wrong(input));
            match candidates.min_by_key(|input| complexity(input)) {
                Some(better) if complexity(&better) < complexity(&current) => current = better,
                _ => break,
            }
        }
        text(&current)
    }

    #[test]
    fn finds_what_matters() {
        let order_type = Type::Object {
            name: "Order".to_string(),
            fields: vec![
                ("net".to_string(), Type::Int(Integer::Safe)),
                (
                    "note".to_string(),
                    Type::Optional {
                        ty: Box::new(Type::Text),
                        null: true,
                        undefined: false,
                    },
                ),
            ],
        };
        let orders = Type::List(Box::new(order_type));
        let types = [&orders, &Type::Bool, &Type::Date];
        let text = |text: &str| Value::Text(text.to_string());
        let list = (0..12)
            .map(|at| order(100 * at, text("some words")))
            .collect();
        let input = vec![
            Value::List(list),
            Value::Bool(true),
            Value::Date(86_400_123),
        ];

        // Two orders are wrong together, and the second one only with its note.
        let is_wrong = |input: &[Value]| {
            let Value::List(orders) = &input[0] else {
                return false;
            };
            let is = |order: &Value, net: i64| matches!(order, Value::Object(fields) if fields[0].1 == int(net));
            let noted = |order: &Value| matches!(order, Value::Object(fields) if matches!(&fields[1].1, Value::Text(text) if text.contains('w')));
            orders.iter().any(|order| is(order, 300))
                && orders.iter().any(|order| is(order, 700) && noted(order))
        };
        assert_eq!(
            simplest(&types, input, is_wrong),
            "[{ net: 300, note: null }, { net: 700, note: \"w\" }], true, new Date(0)"
        );
    }

    /// Five equal elements stay equal only if all of them are changed.
    #[test]
    fn changes_all_elements_in_the_same_way() {
        let ty = Type::List(Box::new(Type::Object {
            name: "Row".to_string(),
            fields: vec![
                ("a".to_string(), Type::Text),
                ("b".to_string(), Type::Int(Integer::Safe)),
            ],
        }));
        let row = |text: &str, number| {
            let text = Value::Text(text.to_string());
            Value::Object(vec![
                ("a".to_string(), text),
                ("b".to_string(), int(number)),
            ])
        };
        let mut rows = vec![row("some words", 70); 7];
        rows.insert(3, row("others", 1));
        let is_wrong = |input: &[Value]| {
            let Value::List(rows) = &input[0] else {
                return false;
            };
            rows.iter()
                .any(|row| rows.iter().filter(|other| *other == row).count() >= 5)
        };
        let expected = ["{ a: \"\", b: 0 }"; 5].join(", ");
        assert_eq!(
            simplest(&[&ty], vec![Value::List(rows)], is_wrong),
            format!("[{expected}]")
        );
    }

    #[test]
    fn moves_all_dates_together() {
        let types = [&Type::Date, &Type::Date, &Type::Date];
        let dates = [16 - 90 * DAY, 16 - 30 * DAY, 16].map(Value::Date);
        let is_wrong = |input: &[Value]| match input {
            [Value::Date(first), Value::Date(second), Value::Date(third)] => {
                second - first >= DAY && third - second == 30 * DAY
            }
            _ => false,
        };
        assert_eq!(
            simplest(&types, dates.into(), is_wrong),
            "new Date(0), new Date(86400000), new Date(2678400000)"
        );
    }

    #[test]
    fn keeps_equal_what_has_to_be_equal() {
        let id = |text: &str| Value::Text(text.to_string());
        let optional = Type::Optional {
            ty: Box::new(Type::Text),
            null: true,
            undefined: false,
        };
        let types = [&optional, &Type::Text, &Type::Text];
        let input = vec![id("customer"), id("customer"), id("x")];
        let is_wrong = |input: &[Value]| input[0] == input[1] && input[2] != input[0];
        assert_eq!(simplest(&types, input, is_wrong), "\"\", \"\", \"x\"");
    }

    #[test]
    fn comes_to_an_end() {
        let types = [&Type::Decimal, &Type::Choice(vec![int(7), int(3), int(5)])];
        let input = vec![Value::Decimal(12_500_000_000), int(5)];
        assert_eq!(simplest(&types, input, |_| true), "0, 7");
        assert!(changes(&types, &[Value::Decimal(0), int(7)]).is_empty());
        assert!(changes(&[&Type::Text], &[Value::Text(String::new())]).is_empty());
    }
}
