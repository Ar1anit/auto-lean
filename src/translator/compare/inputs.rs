//! The inputs a function and its model are compared on. First come [`inputs`]: small
//! numbers, the limits of the type, the numbers written in the source, and random ones.
//! Then come [`combinations`] of many small values, because some differences are rare:
//! of all shares of up to 100, `Math.round((part / whole) * 100)` is only wrong for
//! 23/40 and 46/80. Last come [`more_inputs`]: larger numbers and longer lists than fit
//! into combinations.
//!
//! The random generator has a fixed seed, so every run uses the same inputs.

use std::collections::HashSet;

use super::signature::{Integer, Parameter, Type};
use crate::translator::SourceLanguage;

/// How many inputs a function is tried on at first, if there are that many.
pub(super) const INPUTS: usize = 100;
/// Random lists have at most this many elements.
const MAX_LENGTH: usize = 10;
/// At most this many values of a parameter are combined with those of the others.
const MAX_SIDE: usize = 1000;
/// Up to here, JavaScript can tell every whole number from the next.
const MAX_SAFE: u128 = (1 << 53) - 1;
/// How large the numbers and how long the lists in [`more_inputs`] are.
const MEDIUM: [(u128, usize); 6] = [
    (10, 3),
    (100, 5),
    (100, 20),
    (1000, 40),
    (10_000, 5),
    (100_000, 120),
];
const LARGE: [u128; 5] = [
    1_000_000,
    100_000_000,
    10_000_000_000,
    1_000_000_000_000,
    1_000_000_000_000_000,
];
/// How many inputs there are for each of these sizes.
const INPUTS_PER_SIZE: usize = 24;
/// At most this many strings and numbers of the source are varied to get more strings.
const MAX_TEXTS: usize = 10;
/// Random strings have at most this many characters.
const MAX_TEXT_LENGTH: usize = 40;
/// So many of the numbers in the source may be about the time between two dates.
const MAX_LITERALS_IN_DATES: usize = 20;
/// How many numbers and other values there can be in all medium-sized inputs together.
const MAX_VALUES: usize = 20_000;
/// Decimals are counted in billionths.
pub(super) const ONE: i128 = 1_000_000_000;
/// How many halves are the results of inputs, and up to which number something is the whole.
const MAX_HALVES: u128 = 400;
const LARGEST_WHOLE: u128 = 2000;
const DAY: i64 = 86_400_000;
/// Larger numbers are moments rather than durations if the code deals with dates. This is a
/// moment in September 1973, or 3.7 years.
const LARGEST_DURATION: u128 = 117_000_000_000;
/// 31 January 2026 and 29 February 2024, as months and years are not regular there.
const DATES: [i64; 2] = [1_769_817_600_000, 1_709_164_800_000];
/// In thousandths. JavaScript has none of them exactly, and it rounds 1.005 * 100 down.
const DECIMALS: [i128; 12] = [
    100, 200, 300, 10, 5, 900, 990, 1005, 2675, 8325, 33_330, 99_990,
];
/// Decimals with many digits, in billionths. None of them is exactly in the middle between
/// two rounded ones, so they tell rounding from cutting off without any doubt.
const LONG_DECIMALS: [i128; 8] = [
    400,
    1600,
    1_000,
    123_456_789,
    333_333_333,
    666_666_667,
    3_141_592_654,
    1_234_567_891_234,
];

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Value {
    Int {
        negative: bool,
        magnitude: u128,
    },
    Bool(bool),
    /// In billionths.
    Decimal(i128),
    Text(String),
    /// Milliseconds since 1970.
    Date(i64),
    Null,
    Undefined,
    List(Vec<Value>),
    Object(Vec<(String, Value)>),
}

/// What the source itself mentions. Bugs tend to sit there.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Literals {
    pub numbers: Vec<u128>,
    /// In billionths.
    pub decimals: Vec<i128>,
    pub texts: Vec<String>,
    /// Strings that match the regular expressions in it.
    pub samples: Vec<String>,
    /// Whether it deals with dates, so that a number can be a moment: milliseconds since 1970.
    pub has_dates: bool,
}

impl Literals {
    /// With numbers from somewhere else, which are less important.
    pub fn with_numbers(mut self, numbers: &[u128]) -> Self {
        for number in numbers {
            if !self.numbers.contains(number) {
                self.numbers.push(*number);
            }
        }
        self
    }

    fn without_dates(mut self) -> Self {
        self.has_dates = false;
        self
    }
}

pub(super) fn int(value: i128) -> Value {
    Value::Int {
        negative: value < 0,
        magnitude: value.unsigned_abs(),
    }
}

impl Value {
    /// One word, as the harnesses for Python and Rust read it.
    pub fn argument(&self) -> String {
        self.text(",", "true", "false")
    }

    /// As the harness for TypeScript reads it.
    pub fn json(&self) -> String {
        match self {
            Value::Text(text) => serde_json::Value::from(text.as_str()).to_string(),
            Value::Date(milliseconds) => format!("{{\"$date\":{milliseconds}}}"),
            Value::Undefined => "{\"$undefined\":true}".to_string(),
            Value::List(items) => {
                let items: Vec<_> = items.iter().map(Value::json).collect();
                format!("[{}]", items.join(","))
            }
            Value::Object(fields) => {
                let text = |text: &str| serde_json::Value::from(text).to_string();
                let fields = fields
                    .iter()
                    .map(|(name, value)| (text(name), value.json()));
                let fields: Vec<_> = fields
                    .map(|(name, value)| format!("{name}:{value}"))
                    .collect();
                format!("{{{}}}", fields.join(","))
            }
            _ => self.argument(),
        }
    }

    /// As words, from which the Lean side reads many values quickly. The kind of each value
    /// is known from its type.
    pub fn words(&self) -> String {
        let all = |values: Vec<String>| values.join(" ");
        match self {
            Value::Null | Value::Undefined => "none".to_string(),
            Value::Decimal(billionths) => billionths.to_string(),
            Value::Date(milliseconds) => milliseconds.to_string(),
            Value::Text(text) => {
                let codes = text.chars().map(|c| format!("{}.", u32::from(c)));
                format!("t{}", codes.collect::<String>())
            }
            Value::List(items) => {
                let items = items.iter().map(|item| format!("{} ", item.words()));
                format!("[ {}]", items.collect::<String>())
            }
            Value::Object(fields) => all(fields.iter().map(|(_, value)| value.words()).collect()),
            Value::Int { .. } | Value::Bool(_) => self.argument(),
        }
    }

    /// Simpler values than this number, date or string, the simplest one first.
    pub fn simpler(&self) -> Vec<Value> {
        match self {
            Value::Int { magnitude: 0, .. } | Value::Decimal(0) | Value::Date(0) => Vec::new(),
            Value::Int {
                negative,
                magnitude,
            } => {
                let mut simpler: Vec<u128> = (0..=10).collect();
                simpler.extend([4, 3, 2].map(|part| magnitude / part));
                simpler.extend([1_000_000, 1000, 100, 10].map(|round| magnitude / round * round));
                simpler.extend((1..=3).rev().map(|less| magnitude.saturating_sub(less)));
                simpler.retain(|other| other < magnitude);
                let numbers = simpler.into_iter().map(|magnitude| Value::Int {
                    negative: false,
                    magnitude,
                });
                let without_sign = Value::Int {
                    negative: false,
                    magnitude: *magnitude,
                };
                numbers.chain(negative.then_some(without_sign)).collect()
            }
            Value::Decimal(billionths) => {
                let whole = billionths / ONE * ONE;
                let numbers = [0, ONE, whole / 2 / ONE * ONE, whole, -billionths];
                let simpler = numbers.into_iter().filter(|other| {
                    other.unsigned_abs() < billionths.unsigned_abs()
                        || (*other == whole && whole != *billionths)
                        || (*other > 0 && other == &-billionths)
                });
                simpler.map(Value::Decimal).collect()
            }
            Value::Date(milliseconds) => {
                let dates = [0, milliseconds / DAY * DAY, milliseconds / 1000 * 1000];
                let simpler = dates
                    .into_iter()
                    .filter(|other| other.abs() < milliseconds.abs());
                simpler.map(Value::Date).collect()
            }
            Value::Text(text) => {
                let chars: Vec<char> = text.chars().collect();
                let part = |range: std::ops::Range<usize>| chars[range].iter().collect::<String>();
                let (half, end) = (chars.len() / 2, chars.len());
                let mut simpler = vec![String::new(), part(0..half), part(half..end)];
                if end <= MAX_TEXT_LENGTH {
                    simpler.extend((0..end).map(|at| part(0..at) + &part(at + 1..end)));
                }
                simpler.retain(|other| other.len() < text.len());
                simpler.into_iter().map(Value::Text).collect()
            }
            _ => Vec::new(),
        }
    }

    /// As shown to people and to the language model.
    pub fn readable(&self, language: SourceLanguage) -> String {
        match language {
            SourceLanguage::Python => self.text(", ", "True", "False"),
            SourceLanguage::Rust | SourceLanguage::TypeScript => self.text(", ", "true", "false"),
        }
    }

    /// As an argument of type `ty` in Lean, where `f -1` would be a subtraction.
    pub fn lean(&self, ty: &Type) -> String {
        match (self, ty) {
            (Value::Null | Value::Undefined, _) => "none".to_string(),
            (_, Type::Optional { ty, .. }) => format!("(some {})", self.lean(ty)),
            (Value::List(items), Type::List(ty)) => {
                let items: Vec<_> = items.iter().map(|item| item.lean(ty)).collect();
                format!("(_root_.AutoLeanCompare.Seq.seq [{}])", items.join(", "))
            }
            (Value::Object(values), Type::Object { name, fields }) => {
                let fields = values.iter().zip(fields);
                let fields = fields
                    .map(|((name, value), (_, ty))| format!("«{name}» := {}", value.lean(ty)));
                format!(
                    "({{ {} }} : _root_.{name})",
                    fields.collect::<Vec<_>>().join(", ")
                )
            }
            (Value::Int { negative: true, .. }, _) => format!("({})", self.argument()),
            (Value::Date(milliseconds), _) => format!("({milliseconds})"),
            (Value::Decimal(billionths), _) => format!("({billionths} / {ONE})"),
            (Value::Text(text), _) => {
                let text = text.replace('\\', "\\\\").replace('"', "\\\"");
                format!("\"{}\"", text.replace('\n', "\\n"))
            }
            _ => self.argument(),
        }
    }

    fn text(&self, separator: &str, yes: &str, no: &str) -> String {
        match self {
            Value::Int {
                negative,
                magnitude,
            } => format!("{}{magnitude}", if *negative { "-" } else { "" }),
            Value::Bool(true) => yes.to_string(),
            Value::Bool(false) => no.to_string(),
            Value::Decimal(billionths) => {
                let sign = if *billionths < 0 { "-" } else { "" };
                let (size, one) = (billionths.unsigned_abs(), ONE.unsigned_abs());
                let digits = format!("{sign}{}.{:09}", size / one, size % one);
                let digits = digits.trim_end_matches('0').trim_end_matches('.');
                digits.to_string()
            }
            Value::Text(text) => {
                let count = text.chars().count();
                match text.chars().next() {
                    Some(first) if count > 10 && text.chars().all(|c| c == first) => {
                        format!("{:?}.repeat({count})", first.to_string())
                    }
                    _ => format!("{text:?}"),
                }
            }
            Value::Date(milliseconds) => format!("new Date({milliseconds})"),
            Value::Null => "null".to_string(),
            Value::Undefined => "undefined".to_string(),
            Value::List(items) => {
                let items: Vec<_> = items.iter().map(|i| i.text(separator, yes, no)).collect();
                format!("[{}]", items.join(separator))
            }
            Value::Object(fields) => {
                let fields = fields
                    .iter()
                    .map(|(name, value)| format!("{name}: {}", value.text(separator, yes, no)));
                format!("{{ {} }}", fields.collect::<Vec<_>>().join(separator))
            }
        }
    }

    /// Gives a number another value. A decimal becomes a whole number, as JavaScript has
    /// no digits left for a fraction of a very large one.
    fn replace_number(&mut self, new_magnitude: u128, is_negative: bool) {
        match self {
            Value::Int {
                negative,
                magnitude,
            } => (*negative, *magnitude) = (is_negative, new_magnitude),
            Value::Decimal(billionths) => {
                let whole = new_magnitude as i128 * ONE;
                *billionths = if is_negative { -whole } else { whole };
            }
            _ => {}
        }
    }

    /// How many values it consists of.
    pub fn count(&self) -> usize {
        match self {
            Value::List(items) => 1 + items.iter().map(Value::count).sum::<usize>(),
            Value::Object(fields) => fields.iter().map(|(_, value)| value.count()).sum(),
            _ => 1,
        }
    }

    /// What to sort by.
    pub fn order(&self) -> i128 {
        match self {
            Value::Int {
                negative,
                magnitude,
            } => {
                let magnitude = i128::try_from(*magnitude).unwrap_or(i128::MAX);
                if *negative { -magnitude } else { magnitude }
            }
            Value::Bool(value) => i128::from(*value),
            Value::Decimal(billionths) => *billionths,
            Value::Date(milliseconds) => i128::from(*milliseconds),
            _ => 0,
        }
    }

    /// The numbers in the value that code may multiply with each other. From a list, that is
    /// one of the elements.
    fn factors(&self) -> Vec<u128> {
        match self {
            Value::Int { .. } | Value::Decimal(_) => vec![self.magnitude()],
            Value::List(items) => {
                let items = items.iter().map(Value::factors);
                items
                    .max_by_key(|factors| largest_product(factors))
                    .unwrap_or_default()
            }
            Value::Object(fields) => fields
                .iter()
                .flat_map(|(_, value)| value.factors())
                .collect(),
            _ => Vec::new(),
        }
    }

    pub fn has_decimals(&self) -> bool {
        match self {
            Value::Decimal(_) => true,
            Value::List(items) => items.iter().any(Value::has_decimals),
            Value::Object(fields) => fields.iter().any(|(_, value)| value.has_decimals()),
            _ => false,
        }
    }

    /// The largest number in the value that is not a date or a length.
    pub fn largest_number(&self) -> Option<u128> {
        match self {
            Value::Int { .. } | Value::Decimal(_) => Some(self.magnitude()),
            Value::List(items) => items.iter().filter_map(Value::largest_number).max(),
            Value::Object(fields) => {
                let fields = fields.iter();
                fields.filter_map(|(_, value)| value.largest_number()).max()
            }
            _ => None,
        }
    }

    /// The largest number in the value, or its length if that is larger.
    pub fn magnitude(&self) -> u128 {
        match self {
            Value::Int { magnitude, .. } => *magnitude,
            Value::Bool(value) => u128::from(*value),
            Value::Decimal(billionths) => billionths.unsigned_abs().div_ceil(ONE.unsigned_abs()),
            Value::Date(milliseconds) => u128::from(milliseconds.unsigned_abs()),
            Value::Text(text) => text.len() as u128,
            Value::Null | Value::Undefined => 0,
            Value::List(items) => {
                let largest = items.iter().map(Value::magnitude).max().unwrap_or(0);
                largest.max(items.len() as u128)
            }
            Value::Object(fields) => {
                let fields = fields.iter().map(|(_, value)| value.magnitude());
                fields.max().unwrap_or(0)
            }
        }
    }
}

/// Every combination of the values of each parameter. The last one changes first.
pub(super) fn product(values: &[Vec<Value>]) -> Vec<Vec<Value>> {
    let mut inputs = vec![Vec::new()];
    for values in values {
        let longer = inputs.iter().flat_map(|input: &Vec<Value>| {
            let longer = |value: &Value| [input.as_slice(), std::slice::from_ref(value)].concat();
            values.iter().map(longer)
        });
        inputs = longer.collect();
    }
    inputs
}

fn object(fields: &[(String, Type)], values: Vec<Value>) -> Value {
    let names = fields.iter().map(|(name, _)| name.clone());
    Value::Object(names.zip(values).collect())
}

/// Sorts inputs by their largest number, then by the sum of all.
pub(super) fn size(input: &[Value]) -> (u128, u128) {
    let largest = input.iter().map(Value::magnitude).max().unwrap_or(0);
    let total = input
        .iter()
        .fold(0u128, |sum, value| sum.saturating_add(value.magnitude()));
    (largest, total)
}

/// SplitMix64: a few lines, and good enough to pick inputs.
pub(super) struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    pub fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    fn pick(&mut self, values: &[Value]) -> Value {
        values[self.below(values.len())].clone()
    }
}

/// The values to choose from for one parameter.
struct Pool<'a> {
    ty: &'a Type,
    /// At least two.
    small: Vec<Value>,
    /// Starts with the small values.
    special: Vec<Value>,
}

impl<'a> Pool<'a> {
    fn new(ty: &'a Type, literals: &Literals) -> Self {
        let (small, special) = match ty {
            Type::Bool => {
                let both = vec![Value::Bool(false), Value::Bool(true)];
                (both.clone(), both)
            }
            Type::Int(integer) => integers(*integer, &literals.numbers),
            Type::Decimal => {
                let small: Vec<_> = thousandths([0, 1000, 500, 1500, 2000, -500]).collect();
                let more = [
                    250, 2500, -2500, 7000, 10_000, 100_000, 1_000_000, 12_345_678,
                ];
                let more = thousandths(DECIMALS).chain(thousandths(more));
                let more = more.chain(LONG_DECIMALS.map(Value::Decimal));
                let special = small.iter().cloned().chain(more).chain(near(literals));
                (small.clone(), unique(special))
            }
            Type::Choice(values) => {
                // A list needs two different places to take values from.
                let small: Vec<_> = values.iter().cycle().take(values.len().max(2)).collect();
                let small: Vec<_> = small.into_iter().cloned().collect();
                (small.clone(), small)
            }
            Type::Text => {
                let special = texts(literals);
                (special[..special.len().min(4)].to_vec(), special)
            }
            Type::Date => {
                let (small, special) = integers(Integer::Safe, &literals.numbers);
                let special = special.iter().filter_map(date).chain(calendar());
                (small.iter().filter_map(date).collect(), unique(special))
            }
            Type::Optional {
                ty,
                null,
                undefined,
            } => {
                let Pool { small, special, .. } = Pool::new(ty, literals);
                let or_missing = |values| [missing(*null, *undefined), values].concat();
                (or_missing(small), or_missing(special))
            }
            Type::List(item) => {
                let Pool { small, special, .. } = Pool::new(item, literals);
                let mut lists = vec![vec![]];
                lists.extend(small.iter().map(|x| vec![x.clone()]));
                for positions in [&[1, 2][..], &[2, 1], &[1, 1], &[3, 1, 2], &[1, 2, 1, 3]] {
                    let items = positions.iter().map(|&at| small[at % small.len()].clone());
                    lists.push(items.collect());
                }
                let small_lists = lists.clone();
                for x in &special[small.len()..] {
                    lists.push(vec![x.clone()]);
                    lists.push(vec![x.clone(), small[1].clone()]);
                    lists.push(vec![x.clone(), x.clone()]);
                }
                let all = |lists: Vec<Vec<Value>>| lists.into_iter().map(Value::List).collect();
                (all(small_lists), all(lists))
            }
            Type::Object { fields, .. } => {
                let pools: Vec<_> = fields
                    .iter()
                    .map(|(_, ty)| Pool::new(ty, literals))
                    .collect();
                // The same value for every field, then neighbouring ones.
                let pick = |choose: fn(&Pool<'_>) -> Vec<Value>, count: usize| {
                    let choices: Vec<_> = pools.iter().map(choose).collect();
                    let objects = (0..2 * count).map(|round| {
                        let values = choices.iter().enumerate().map(|(field, choices)| {
                            let at = round % count + field * (round / count);
                            choices[at % choices.len()].clone()
                        });
                        object(fields, values.collect())
                    });
                    unique(objects)
                };
                let count = |choose: fn(&Pool<'_>) -> usize| pools.iter().map(choose).max();
                let small = pick(
                    |pool| pool.small.clone(),
                    count(|pool| pool.small.len()).unwrap_or(1),
                );
                let special = pick(
                    |pool| pool.special.clone(),
                    count(|pool| pool.special.len()).unwrap_or(1),
                );
                (small.clone(), unique(small.into_iter().chain(special)))
            }
        };
        Self { ty, small, special }
    }

    fn random(&self, random: &mut Random, literals: &Literals) -> Value {
        match (random.below(4), self.ty) {
            (0, _) => random.pick(&self.small),
            (1, _) | (_, Type::Choice(_)) => random.pick(&self.special),
            (_, Type::Text) => random_text(MAX_LENGTH, literals, random),
            (_, Type::Optional { ty, .. }) => Pool::new(ty, literals).random(random, literals),
            (_, Type::Object { fields, .. }) => {
                let values = fields
                    .iter()
                    .map(|(_, ty)| Pool::new(ty, literals).random(random, literals));
                object(fields, values.collect())
            }
            (_, Type::List(item)) => {
                let items = Pool::new(item, literals);
                let length = random.below(MAX_LENGTH + 1);
                // Mostly small numbers, or almost every sum would overflow.
                let wild = random.below(2) == 0;
                let item = |random: &mut Random| match wild {
                    true => items.random(random, literals),
                    false => random_small(item, random).unwrap_or(items.small[0].clone()),
                };
                Value::List((0..length).map(|_| item(random)).collect())
            }
            (_, ty) => random_value(ty, random),
        }
    }
}

fn thousandths<const N: usize>(values: [i128; N]) -> impl Iterator<Item = Value> {
    let values = values.into_iter();
    values.map(|thousandths| Value::Decimal(thousandths * (ONE / 1000)))
}

fn unique(values: impl Iterator<Item = Value>) -> Vec<Value> {
    let mut seen = HashSet::new();
    values.filter(|value| seen.insert(value.clone())).collect()
}

pub(super) fn missing(null: bool, undefined: bool) -> Vec<Value> {
    let both = [(null, Value::Null), (undefined, Value::Undefined)];
    let possible = both.into_iter().filter(|(possible, _)| *possible);
    possible.map(|(_, value)| value).collect()
}

/// The strings in the source and some that are nearly the same, others that code likes to
/// treat wrongly, and some whose length is close to a number in the source. JavaScript counts
/// an emoji twice.
fn texts(literals: &Literals) -> Vec<Value> {
    let samples = literals.samples.iter().flat_map(|sample| {
        let start = literals.texts.first().map_or("Ab", String::as_str);
        [
            sample.clone(),
            format!("{start}{sample}"),
            format!("{sample}."),
        ]
    });
    let written = literals.texts.iter().cloned().chain(samples);
    let similar = literals.texts.iter().take(MAX_TEXTS).flat_map(|text| {
        [
            text.to_lowercase(),
            text.to_uppercase(),
            format!(" {text}"),
            format!("{text}x"),
        ]
    });
    let others = [
        "",
        "x",
        " ",
        "🙂",
        "A",
        " a ",
        "0",
        "10",
        "-1",
        "1.5",
        "a b",
        // Dates and times are often strings.
        "2026-01-31",
        "2024-02-29",
        "2025-12-31T23:30:00.000Z",
        "08:00",
        "23:59",
    ];
    let lengths = literals.numbers.iter().filter(|number| **number <= 1000);
    let long = lengths.take(MAX_TEXTS).flat_map(|&number| {
        let number = number as usize;
        let lengths = [number.saturating_sub(1), number, number + 1];
        let texts = lengths.map(|length| "x".repeat(length));
        texts.into_iter().chain(["🙂".repeat(number)])
    });
    let texts = written.chain(others.map(String::from)).chain(similar);
    unique(texts.chain(long).map(Value::Text))
}

/// Letters, digits, spaces and everything else that occurs in the strings of the source.
fn random_text(longest: usize, literals: &Literals, random: &mut Random) -> Value {
    match random.below(16) {
        kind @ 0..=3 => return Value::Text(written_date(kind, random)),
        4..=7 if !literals.samples.is_empty() => {
            let sample = &literals.samples[random.below(literals.samples.len())];
            let known = literals
                .texts
                .get(random.below(literals.texts.len().max(1)));
            let around = ["", "", " ", "x", "7", known.map_or("Ab", String::as_str)];
            let [before, after] = [0, 1].map(|_| around[random.below(around.len())]);
            return Value::Text(format!("{before}{sample}{after}"));
        }
        _ => {}
    }
    let mut letters: Vec<char> = "aabZ07 .,-".chars().collect();
    letters.extend(literals.texts.iter().flat_map(|text| text.chars()).take(40));
    let length = random.below(longest.min(MAX_TEXT_LENGTH) + 1);
    let text = (0..length).map(|_| match random.below(40) {
        0 => '🙂',
        _ => letters[random.below(letters.len())],
    });
    Value::Text(text.collect())
}

/// Dates and times are often strings: `2026-01-31`, `08:00` or `2026-01-31T08:00:00.000Z`.
/// Every now and then, there is no such date, as with the 31st of April or a 13th month.
fn written_date(kind: usize, random: &mut Random) -> String {
    let mut numbers = [12, 31, 24, 60, 60].map(|count| random.below(count));
    numbers[0] += 1;
    numbers[1] += 1;
    if random.below(8) == 0 {
        let at = random.below(numbers.len());
        numbers[at] = [[0, 13], [0, 32], [24, 24], [60, 60], [60, 60]][at][random.below(2)];
    }
    let [month, day, hour, minute, second] = numbers;
    let year = match random.below(8) {
        0 => 1600 + random.below(1000),
        _ => 1970 + random.below(80),
    };
    let date = format!("{year}-{month:02}-{day:02}");
    let time = format!("{hour:02}:{minute:02}");
    match kind {
        0 | 1 => date,
        2 => time,
        _ => format!("{date}T{time}:{second:02}.{:03}Z", random.below(1000)),
    }
}

/// The numbers in the source and their neighbours, as decimals.
fn near(literals: &Literals) -> impl Iterator<Item = Value> {
    let step = ONE / 1000;
    let decimals = literals.decimals.iter();
    let decimals = decimals.flat_map(move |at| [*at, at - step, at + step]);
    // Code that rounds to cents multiplies by 100. Some values that it rounds up or down:
    let rounded = literals.numbers.iter().flat_map(|&number| {
        let is_power = (2..=8).any(|digits| number == 10u128.pow(digits));
        let cents = [4, 6, 14, 16, 1236].map(|tenths| tenths * ONE / 10);
        let cents = cents.into_iter().filter(move |_| is_power);
        cents.map(move |cents| cents / number as i128)
    });
    // Doubles have about 16 digits.
    let numbers = literals
        .numbers
        .iter()
        .filter(|number| **number < 1_000_000_000);
    let numbers = numbers.flat_map(|number| {
        let number = *number as i128 * ONE;
        [number, number - ONE, number + ONE]
    });
    decimals.chain(rounded).chain(numbers).map(Value::Decimal)
}

fn date(value: &Value) -> Option<Value> {
    match value {
        Value::Int {
            negative,
            magnitude,
        } => {
            let milliseconds = i64::try_from(*magnitude).ok()?;
            let signed = if *negative {
                -milliseconds
            } else {
                milliseconds
            };
            Some(Value::Date(signed))
        }
        _ => None,
    }
}

fn calendar() -> impl Iterator<Item = Value> {
    let steps = [0, DAY, -DAY, 1, -1, 30 * DAY, 31 * DAY, 365 * DAY];
    let dates = DATES
        .into_iter()
        .flat_map(move |date| steps.map(|step| date + step));
    dates.map(Value::Date)
}

/// Small values and all special values of an integer type.
fn integers(integer: Integer, literals: &[u128]) -> (Vec<Value>, Vec<Value>) {
    let within = |values: Vec<Value>| {
        let fitting = values.into_iter().filter(|value| fits(integer, value));
        unique(fitting)
    };
    let small = [0, 1, 2, 3, -1, -2].map(int).to_vec();
    let mut special = small.clone();
    special.extend([5, 7, -7, 10, 100, 1000, -1000, 10_000, 100_000].map(int));
    for &literal in literals {
        for magnitude in [
            literal.saturating_sub(1),
            literal,
            literal.saturating_add(1),
        ] {
            special.push(Value::Int {
                negative: false,
                magnitude,
            });
        }
        special.push(Value::Int {
            negative: literal > 0,
            magnitude: literal,
        });
    }
    let limits = match integer {
        Integer::Fixed { signed, bits } => Some(limits(signed, bits)),
        // The first integer a `float` cannot hold, and one beyond 64 bits.
        Integer::Unbounded => {
            special.extend([(1 << 53) + 1, -(1 << 53) - 1].map(int));
            Some(((1 << 64) + 1, (1 << 64) + 1))
        }
        // The product of two such numbers would no longer be exact.
        Integer::Safe | Integer::Natural => None,
    };
    if let Some((largest, smallest)) = limits {
        for magnitude in [largest / 2, largest / 2 + 1, largest - 1, largest] {
            special.push(Value::Int {
                negative: false,
                magnitude,
            });
        }
        if smallest > 0 {
            for magnitude in [smallest - 1, smallest] {
                special.push(Value::Int {
                    negative: true,
                    magnitude,
                });
            }
        }
    }
    (within(small), within(special))
}

/// The magnitudes of the largest and the smallest number of an integer type.
fn limits(signed: bool, bits: u32) -> (u128, u128) {
    match signed {
        true => ((1 << (bits - 1)) - 1, 1 << (bits - 1)),
        false => (u128::MAX >> (128 - bits), 0),
    }
}

/// Whether a number is one of the type.
pub(super) fn fits(integer: Integer, value: &Value) -> bool {
    let Value::Int {
        negative,
        magnitude,
    } = value
    else {
        return false;
    };
    match integer {
        Integer::Fixed { signed, bits } => {
            let (largest, smallest) = limits(signed, bits);
            *magnitude <= if *negative { smallest } else { largest }
        }
        Integer::Safe => *magnitude <= MAX_SAFE,
        Integer::Natural => !negative && *magnitude <= MAX_SAFE,
        Integer::Unbounded => true,
    }
}

/// A small number, if the type has numbers.
fn random_small(ty: &Type, random: &mut Random) -> Option<Value> {
    if *ty == Type::Bool {
        return Some(Value::Bool(random.below(2) == 1));
    }
    let magnitude = random.below(21) as i128;
    let value = int(if random.below(3) == 0 {
        -magnitude
    } else {
        magnitude
    });
    match ty {
        Type::Int(integer) if fits(*integer, &value) => Some(value),
        Type::Int(_) => Some(int(magnitude)),
        Type::Decimal => Some(Value::Decimal(magnitude * (ONE / 4))),
        Type::Date => date(&value),
        _ => None,
    }
}

/// A moment close to today, somewhere between 1970 and 2060, or once in a while in another
/// century, as the year 2100 has no 29th of February.
fn random_moment(random: &mut Random) -> i64 {
    let day = match random.below(8) {
        0..=3 => DATES[0] + (random.below(1500) as i64 - 750) * DAY,
        4..=6 => random.below(90 * 365) as i64 * DAY,
        _ => (random.below(1000 * 365) as i64 - 370 * 365) * DAY,
    };
    let hour = random.below(24) as i64 * DAY / 24;
    let any = random.below(DAY as usize) as i64;
    day + [0, hour, any][random.below(3)]
}

/// A number with a random number of digits; half of the time a small one.
fn random_value(ty: &Type, random: &mut Random) -> Value {
    let small = random_small(ty, random).unwrap_or(Value::Null);
    if *ty == Type::Bool || random.below(2) == 0 {
        return small;
    }
    let integer = match ty {
        Type::Int(integer) => *integer,
        Type::Decimal => return decimal_below(1000, random),
        Type::Date => return Value::Date(random_moment(random)),
        _ => return small,
    };
    let bits = match integer {
        Integer::Fixed { signed, bits } => 1 + random.below((bits - u32::from(signed)) as usize),
        // Python allocates a list of a billion elements without complaint, so
        // numbers have at most 23 bits or at least 41, for which that must fail.
        Integer::Unbounded => match random.below(2) {
            0 => 1 + random.below(23),
            _ => 41 + random.below(30),
        },
        Integer::Safe | Integer::Natural => 1 + random.below(20),
    };
    let digits = u128::from(random.next()) << 64 | u128::from(random.next());
    let value = Value::Int {
        negative: random.below(2) == 0,
        magnitude: (digits | 1 << 127) >> (128 - bits),
    };
    match value {
        Value::Int { magnitude, .. } if !fits(integer, &value) => Value::Int {
            negative: false,
            magnitude,
        },
        value => value,
    }
}

/// A value next to a list is often looked up in it, so half of the time it should be one
/// that is there.
fn sometimes_look_up(mut input: Vec<Value>, pools: &[Pool<'_>], random: &mut Random) -> Vec<Value> {
    let items = input.iter().find_map(|value| match value {
        Value::List(items) if !items.is_empty() => Some(items.clone()),
        _ => None,
    });
    if let Some(items) = items.filter(|_| random.below(2) == 0) {
        let item = random.pick(&items);
        for (value, pool) in input.iter_mut().zip(pools) {
            let suits = match pool.ty {
                Type::Int(integer) => fits(*integer, &item),
                Type::Decimal => matches!(item, Value::Decimal(_)),
                Type::Text => matches!(item, Value::Text(_)),
                _ => false,
            };
            if suits {
                *value = item.clone();
            }
        }
    }
    input
}

/// Different inputs for a function with these parameters, smallest first.
pub(super) fn inputs(parameters: &[Parameter], literals: &Literals) -> Vec<Vec<Value>> {
    let mut random = Random(1);
    let pools: Vec<Pool<'_>> = parameters
        .iter()
        .map(|parameter| Pool::new(&parameter.ty, literals))
        .collect();
    let mut inputs = Vec::new();
    let mut seen = HashSet::new();
    let mut add = |input: Vec<Value>| {
        if inputs.len() < INPUTS && seen.insert(input.clone()) {
            inputs.push(input);
        }
        inputs.len() < INPUTS
    };

    // The same special value for every parameter...
    let special = pools.iter().map(|pool| pool.special.len()).max();
    let rounds = special.unwrap_or(1).min(INPUTS * 4 / 5);
    let rounds = if pools.len() > 1 {
        rounds.min(INPUTS * 2 / 5)
    } else {
        rounds
    };
    for round in 0..rounds {
        let same = |pool: &Pool<'_>| pool.special[round % pool.special.len()].clone();
        add(pools.iter().map(same).collect());
    }
    // ...then small values, which make the clearest examples...
    if pools.len() > 1 {
        for _ in 0..INPUTS / 2 {
            let input = pools.iter().map(|p| random.pick(&p.small)).collect();
            add(sometimes_look_up(input, &pools, &mut random));
        }
    }
    // ...and random ones. Few different inputs exist for `(bool, bool)`.
    for _ in 0..INPUTS * 10 {
        let input = pools
            .iter()
            .map(|pool| pool.random(&mut random, literals))
            .collect();
        if !add(sometimes_look_up(input, &pools, &mut random)) {
            break;
        }
    }

    inputs.sort_by_key(|input| size(input));
    inputs
}

/// A decimal with few or many digits after the point.
fn decimal_below(bound: u128, random: &mut Random) -> Value {
    let unit = [ONE, ONE / 10, ONE / 100, ONE / 1000, ONE / 1_000_000, 1][random.below(6)];
    let billionths = u128::from(random.next()) % (bound * ONE.unsigned_abs());
    Value::Decimal(billionths as i128 / unit * unit)
}

/// A value with numbers up to `bound` and lists of up to `length` elements, every other of
/// which is in ascending order.
fn sized(ty: &Type, bound: u128, length: usize, literals: &Literals, random: &mut Random) -> Value {
    match ty {
        Type::Int(Integer::Safe | Integer::Natural)
            if literals.has_dates && random.below(2) == 0 =>
        {
            int(i128::from(random_moment(random)))
        }
        Type::Int(integer) => {
            let bound = match integer {
                Integer::Fixed { signed, bits } => bound.min(limits(*signed, *bits).0),
                _ => bound,
            };
            let magnitude = u128::from(random.next()) % (bound + 1);
            let value = |negative| Value::Int {
                negative,
                magnitude,
            };
            let negative = value(magnitude > 0 && random.below(8) == 0);
            match fits(*integer, &negative) {
                true => negative,
                false => value(false),
            }
        }
        Type::Decimal => decimal_below(bound, random),
        Type::Date => random_value(ty, random),
        Type::Optional { ty: inner, .. } => match random.below(8) {
            0 => random.pick(&Pool::new(ty, literals).small),
            _ => sized(inner, bound, length, literals, random),
        },
        Type::List(item) => {
            let count = random.below(length + 1);
            let items = (0..count).map(|_| sized(item, bound, length, literals, random));
            let mut items: Vec<_> = items.collect();
            if random.below(2) == 0 {
                items.sort_by_key(Value::order);
            }
            Value::List(items)
        }
        Type::Object { fields, .. } => {
            let values = fields.iter();
            let values = values.map(|(_, ty)| sized(ty, bound, length, literals, random));
            object(fields, values.collect())
        }
        Type::Text => match random.below(4) {
            0 => random.pick(&texts(literals)),
            _ => random_text(length, literals, random),
        },
        Type::Choice(values) => random.pick(values),
        Type::Bool => Value::Bool(random.below(2) == 1),
    }
}

/// Up to `count` inputs with numbers and lists of medium size. No list has more than
/// `longest` elements.
pub(super) fn medium_inputs(
    types: &[&Type],
    literals: &Literals,
    count: usize,
    longest: usize,
) -> Vec<Vec<Value>> {
    let mut random = Random(3);
    let mut inputs = Vec::new();
    let mut seen = HashSet::new();
    let mut values_left = MAX_VALUES;
    let without_dates = literals.clone().without_dates();
    for (at, &(bound, length)) in MEDIUM.iter().cycle().take(count).enumerate() {
        let literals = match at % 4 {
            3 => literals,
            _ => &without_dates,
        };
        let types = types.iter();
        let length = length.min(longest);
        let values = types.map(|ty| sized(ty, bound, length, literals, &mut random));
        let input: Vec<Value> = values.collect();
        let values: usize = input.iter().map(Value::count).sum();
        values_left = values_left.saturating_sub(values);
        if values_left == 0 {
            break;
        }
        if seen.insert(input.clone()) {
            inputs.push(input);
        }
    }
    inputs
}

/// Inputs that are too large to be combined, smallest first. In TypeScript, where a number
/// has no type that would limit it, some are very large.
pub(super) fn more_inputs(
    parameters: &[Parameter],
    literals: &Literals,
    language: SourceLanguage,
    effort: usize,
) -> Vec<Vec<Value>> {
    let types: Vec<&Type> = parameters.iter().map(|parameter| &parameter.ty).collect();
    let mut inputs = medium_inputs(&types, literals, 600 * effort, usize::MAX);
    if language != SourceLanguage::Rust {
        inputs.extend(halves(&types, literals));
    }
    if language == SourceLanguage::TypeScript {
        inputs.extend(large_inputs(parameters, literals, effort));
    }
    inputs.sort_by_key(|input| size(input));
    inputs
}

/// Inputs whose results lie exactly between two whole numbers if the code calculates a
/// percentage or the like: 117 of 200 is 58.5 %, and so is 351 of 600. If rounding goes wrong
/// anywhere, it is there, but not for every such pair.
fn halves(types: &[&Type], literals: &Literals) -> Vec<Vec<Value>> {
    let mut random = Random(5);
    let mut others = Random(8);
    let literals = &literals.clone().without_dates();
    let scales = literals.numbers.iter().copied();
    let scales = scales.filter(|number| (2..=1000).contains(number));
    let scales: Vec<u128> = scales.take(2).collect();
    let mut fresh = || -> Vec<Value> {
        let types = types.iter();
        let values = types.map(|ty| sized(ty, 10, 2, literals, &mut random));
        values.collect()
    };
    let count = fresh().iter_mut().flat_map(numbers).count();
    let pairs = (0..count).flat_map(|whole| (0..count).map(move |part| (whole, part)));
    let pairs = pairs.filter(|(whole, part)| whole != part);
    let pairs: Vec<_> = pairs.take(6).collect();
    let mut inputs = Vec::new();
    for scale in &scales {
        // Every half below the scale, or as many as there is room for.
        let room = MAX_HALVES / scales.len() as u128 / pairs.len().max(1) as u128;
        let step = scale.div_ceil(room.max(1));
        for (whole, part) in &pairs {
            for half in (0..*scale).step_by(step as usize) {
                let above = half + scale * (1 + others.below(20) as u128);
                for (part_is, whole_is) in [
                    (2 * half + 1, 2 * scale),
                    same_share(2 * half + 1, 2 * scale, &mut others),
                    same_share(2 * above + 1, 2 * scale, &mut others),
                ] {
                    let mut input = fresh();
                    let mut numbers: Vec<&mut Value> = input.iter_mut().flat_map(numbers).collect();
                    if numbers.len() > *whole.max(part) {
                        numbers[*whole].replace_number(whole_is, false);
                        numbers[*part].replace_number(part_is, false);
                        inputs.push(input);
                    }
                }
            }
        }
    }
    inputs
}

/// Two other numbers with the same share, as 69 of 120 for 115 of 200.
fn same_share(part: u128, whole: u128, random: &mut Random) -> (u128, u128) {
    let (mut common, mut rest) = (whole, part);
    while rest > 0 {
        (common, rest) = (rest, common % rest);
    }
    let (part, whole) = (part / common, whole / common);
    let most = (LARGEST_WHOLE / whole).max(1);
    let factor = 1 + random.below(most as usize) as u128;
    (part * factor, whole * factor)
}

/// Inputs with large numbers. In most of them, one number is large and the others are small,
/// so that JavaScript can calculate exactly. In the others, all are large.
fn large_inputs(parameters: &[Parameter], literals: &Literals, effort: usize) -> Vec<Vec<Value>> {
    let mut random = Random(2);
    let pools: Vec<Pool<'_>> = parameters
        .iter()
        .map(|parameter| Pool::new(&parameter.ty, literals))
        .collect();
    let mut inputs = Vec::new();
    for size in LARGE {
        for round in 0..INPUTS_PER_SIZE * effort {
            let mut input: Vec<Value> = pools
                .iter()
                .map(|pool| match round % 2 {
                    0 => random.pick(&pool.small),
                    _ => pool.random(&mut random, literals),
                })
                .collect();
            let mut numbers: Vec<&mut Value> = input.iter_mut().flat_map(numbers).collect();
            if numbers.is_empty() {
                continue;
            }
            let only = (round % 4 != 3).then(|| random.below(numbers.len()));
            for (at, number) in numbers.iter_mut().enumerate() {
                if only.is_none_or(|only| only == at) {
                    // The first ones are as large as announced.
                    let magnitude = match round {
                        0..4 => size,
                        _ => size / 10 + u128::from(random.next()) % (size - size / 10),
                    };
                    let is_negative = random.below(8) == 0;
                    number.replace_number(magnitude, is_negative);
                }
            }
            inputs.push(input);
        }
    }
    let mut seen = HashSet::new();
    inputs.retain(|input| seen.insert(input.clone()));
    inputs
}

/// The numbers in a value.
fn numbers(value: &mut Value) -> Vec<&mut Value> {
    match value {
        Value::Int { .. } | Value::Decimal(_) => vec![value],
        Value::List(items) => items.iter_mut().flat_map(numbers).collect(),
        Value::Object(fields) => fields.iter_mut().flat_map(|(_, it)| numbers(it)).collect(),
        _ => Vec::new(),
    }
}

/// The product of the three largest numbers. Code hardly ever multiplies more than that.
fn largest_product(factors: &[u128]) -> u128 {
    let mut factors = factors.to_vec();
    factors.sort_unstable_by(|a, b| b.cmp(a));
    let largest = factors.iter().take(3).map(|factor| (*factor).max(1));
    largest.fold(1, u128::saturating_mul)
}

/// Whether JavaScript can calculate with these numbers without rounding, unless the code
/// does more than to multiply some of them with each other and with a small factor.
pub(super) fn stays_exact(input: &[Value]) -> bool {
    let factors: Vec<u128> = input.iter().flat_map(Value::factors).collect();
    largest_product(&factors) <= MAX_SAFE / 1000
}

fn fresh_value(ty: &Type, literals: &Literals, random: &mut Random) -> Value {
    let bound = [3, 10, 100, 1000][random.below(4)];
    sized(ty, bound, 3, literals, random)
}

/// Makes inputs, and changes them a little.
pub(super) struct Variation<'a> {
    types: &'a [&'a Type],
    literals: &'a Literals,
    without_dates: Literals,
    /// Values for each of the simple types that occur.
    pools: Vec<(&'a Type, Vec<Value>)>,
    /// How far apart two dates can be so that the code may treat them differently.
    durations: Vec<i64>,
}

impl<'a> Variation<'a> {
    pub fn new(types: &'a [&'a Type], literals: &'a Literals) -> Self {
        let mut simple: Vec<&Type> = Vec::new();
        for ty in types.iter().flat_map(|ty| simple_types(ty)) {
            if !simple.contains(&ty) {
                simple.push(ty);
            }
        }
        let pools = simple.into_iter();
        let pools = pools.map(|ty| (ty, Pool::new(ty, literals).special));
        // A number in the code can be one of days, hours, minutes or milliseconds.
        let numbers = literals.numbers.iter().take(MAX_LITERALS_IN_DATES);
        let durations = numbers.flat_map(|&number| {
            let number = i64::try_from(number).unwrap_or(0);
            match number {
                1..5000 => vec![
                    number * DAY,
                    number * DAY,
                    number * DAY / 24,
                    number * DAY / 1440,
                ],
                5000..=1_000_000_000_000 => vec![number],
                _ => vec![],
            }
        });
        Self {
            types,
            literals,
            without_dates: literals.clone().without_dates(),
            pools: pools.collect(),
            durations: durations.chain([1, 1, 1000, DAY]).collect(),
        }
    }

    pub fn fresh(&self, random: &mut Random) -> Vec<Value> {
        let literals = match random.below(4) {
            0 => self.literals,
            _ => &self.without_dates,
        };
        let types = self.types.iter();
        let values = types.map(|ty| fresh_value(ty, literals, random));
        values.collect()
    }

    /// The input with a change in each of its places in turn, at most in `most` of them. So
    /// every condition in the code decides at least once.
    pub fn neighbours(&self, input: &[Value], most: usize, random: &mut Random) -> Vec<Vec<Value>> {
        let mut known = Vec::new();
        input
            .iter()
            .for_each(|value| simple_values(value, &mut known));
        let mut places = Vec::new();
        for (parameter, (ty, value)) in self.types.iter().zip(input).enumerate() {
            places.extend((0..count_places(ty, value)).map(|place| (parameter, place)));
        }
        while places.len() > most {
            places.swap_remove(random.below(places.len()));
        }
        let changed = places.into_iter().map(|(parameter, place)| {
            let mut input = input.to_vec();
            let ty = self.types[parameter];
            self.change_place(ty, &mut input[parameter], place, &known, random);
            input
        });
        changed.collect()
    }

    /// Changes something, more often than not to a value that is there already.
    pub fn change(&self, input: &mut [Value], random: &mut Random) {
        let mut known = Vec::new();
        input
            .iter()
            .for_each(|value| simple_values(value, &mut known));
        // In a long list, nearly everything there is to change is in one of the elements.
        if random.below(3) == 0 {
            let lists = self.types.iter().zip(input.iter_mut());
            let mut lists: Vec<_> = lists.flat_map(|(ty, value)| lists_in(ty, value)).collect();
            if !lists.is_empty() {
                let at = random.below(lists.len());
                let (item, items) = &mut lists[at];
                return self.change_list(item, items, &known, random);
            }
        }
        let places = self.types.iter().zip(input.iter());
        let places: Vec<usize> = places.map(|(ty, value)| count_places(ty, value)).collect();
        let total = places.iter().sum::<usize>();
        if total == 0 {
            return;
        }
        let mut place = random.below(total);
        for ((ty, value), count) in self.types.iter().zip(input).zip(places) {
            if place < count {
                return self.change_place(ty, value, place, &known, random);
            }
            place -= count;
        }
    }

    /// Changes the value at one of the places that [`count_places`] counts.
    fn change_place(
        &self,
        ty: &Type,
        value: &mut Value,
        place: usize,
        known: &[Value],
        random: &mut Random,
    ) {
        match (ty, value) {
            (Type::Object { fields, .. }, Value::Object(values)) => {
                let mut place = place;
                for ((_, ty), (_, value)) in fields.iter().zip(values) {
                    let count = count_places(ty, value);
                    if place < count {
                        return self.change_place(ty, value, place, known, random);
                    }
                    place -= count;
                }
            }
            (
                Type::Optional {
                    ty,
                    null,
                    undefined,
                },
                value,
            ) => {
                let is_missing = matches!(value, Value::Null | Value::Undefined);
                if place > 0 {
                    self.change_place(ty, value, place - 1, known, random);
                } else if is_missing {
                    *value = fresh_value(ty, self.literals, random);
                    let count = count_places(ty, value);
                    if count > 0 {
                        self.change_place(ty, value, random.below(count), known, random);
                    }
                } else {
                    *value = random.pick(&missing(*null, *undefined));
                }
            }
            (Type::List(item), Value::List(items)) => {
                let mut place = place;
                if place == 0 {
                    return self.change_list(item, items, known, random);
                }
                place -= 1;
                for value in items {
                    let count = count_places(item, value);
                    if place < count {
                        return self.change_place(item, value, place, known, random);
                    }
                    place -= count;
                }
            }
            (ty, value) => *value = self.other_value(ty, value, known, random),
        }
    }

    /// Repeats an element with a change in it, or takes one away.
    fn change_list(
        &self,
        item: &Type,
        items: &mut Vec<Value>,
        known: &[Value],
        random: &mut Random,
    ) {
        if items.is_empty() || random.below(8) == 0 {
            items.push(fresh_value(item, self.literals, random));
        } else if random.below(4) == 0 {
            items.remove(random.below(items.len()));
        } else if items.len() < MAX_LENGTH {
            let mut copy = random.pick(items);
            let count = count_places(item, &copy);
            for _ in 0..random.below(3) {
                if count > 0 {
                    let place = random
                        .below(count)
                        .min(count_places(item, &copy).saturating_sub(1));
                    self.change_place(item, &mut copy, place, known, random);
                }
            }
            items.insert(random.below(items.len() + 1), copy);
        }
    }

    /// Another value of a simple type: one that occurs elsewhere in the input, one that is
    /// special anyway, or one next to it.
    fn other_value(&self, ty: &Type, value: &Value, known: &[Value], random: &mut Random) -> Value {
        let suits = |value: &&Value| match (ty, value) {
            (Type::Int(integer), Value::Int { .. }) => fits(*integer, value),
            (Type::Decimal, Value::Decimal(_))
            | (Type::Text, Value::Text(_))
            | (Type::Date, Value::Date(_))
            | (Type::Bool, Value::Bool(_)) => true,
            (Type::Choice(values), value) => values.contains(value),
            _ => false,
        };
        let days = known.iter().filter_map(|value| match value {
            Value::Int {
                magnitude: days @ 1..5000,
                ..
            } => i64::try_from(*days).ok(),
            _ => None,
        });
        let days: Vec<i64> = days.collect();
        let known: Vec<Value> = known.iter().filter(suits).cloned().collect();
        let pool = self.pools.iter().find(|(other, _)| *other == ty);
        let pool = pool.map_or(&[][..], |(_, values)| values);
        let near = |random: &mut Random| {
            let up = random.below(2) == 0;
            match value {
                _ if matches!(ty, Type::Choice(_)) => random.pick(pool),
                Value::Bool(value) => Value::Bool(!value),
                Value::Int { magnitude, .. } => {
                    let step = match self.literals.has_dates && *magnitude > LARGEST_DURATION {
                        true => self.durations[random.below(self.durations.len())],
                        false => 1,
                    };
                    let step = i128::from(if up { step } else { -step });
                    let next = value.order().saturating_add(step);
                    Some(int(next))
                        .filter(|next| suits(&next))
                        .unwrap_or(value.clone())
                }
                Value::Decimal(billionths) => {
                    let step = [ONE, ONE / 100][random.below(2)];
                    Value::Decimal(billionths + if up { step } else { -step })
                }
                Value::Date(milliseconds) => {
                    let step = self.durations[random.below(self.durations.len())];
                    Value::Date(milliseconds.saturating_add(if up { step } else { -step }))
                }
                Value::Text(text) if random.below(2) == 0 && !text.is_empty() => {
                    Value::Text(with_other_character(text, random))
                }
                _ => random_text(MAX_LENGTH, self.literals, random),
            }
        };
        let literals = &self.literals.numbers;
        match random.below(8) {
            0 | 1 if known.len() > 1 => random.pick(&known),
            2 | 3 if matches!(ty, Type::Int(_)) && !literals.is_empty() => {
                let number = Value::Int {
                    negative: false,
                    magnitude: literals[random.below(literals.len())],
                };
                Some(number)
                    .filter(|number| suits(&number))
                    .unwrap_or(value.clone())
            }
            // The distance between two dates is what matters most.
            2..=4 if *ty == Type::Date && known.len() > 1 => {
                let Value::Date(other) = random.pick(&known) else {
                    return value.clone();
                };
                let distance = match random.below(4) {
                    // As in `paid + order.days * DAY`
                    0 if !days.is_empty() => days[random.below(days.len())] * DAY,
                    _ => self.durations[random.below(self.durations.len())],
                };
                let distance = if random.below(2) == 0 {
                    distance
                } else {
                    -distance
                };
                Value::Date(other.saturating_add(distance))
            }
            // Where a sum reaches a limit, for example
            4 if matches!(ty, Type::Int(_)) && known.len() > 1 => {
                let (first, second) = (random.pick(&known).order(), random.pick(&known).order());
                let related = match random.below(2) {
                    0 => first.saturating_add(second),
                    _ => first.saturating_sub(second),
                };
                Some(int(related))
                    .filter(|related| suits(&related))
                    .unwrap_or(value.clone())
            }
            4 | 5 if *ty != Type::Bool && !pool.is_empty() => random.pick(pool),
            _ => near(random),
        }
    }
}

/// The text with one character more, less or another one.
fn with_other_character(text: &str, random: &mut Random) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    let at = random.below(chars.len());
    let other: Vec<char> = match chars[at] {
        c if c.is_ascii_digit() && random.below(6) > 0 => ('0'..='9').collect(),
        c if c.is_uppercase() => c.to_lowercase().collect(),
        c if c.is_lowercase() && random.below(2) == 0 => c.to_uppercase().collect(),
        _ => "az09 -:.,/_🙂".chars().collect(),
    };
    let other = other[random.below(other.len())];
    match random.below(6) {
        0 => chars.insert(at, other),
        1 => {
            chars.remove(at);
        }
        _ => chars[at] = other,
    }
    chars.into_iter().collect()
}

/// The numbers, strings and so on that a type consists of.
fn simple_types(ty: &Type) -> Vec<&Type> {
    match ty {
        Type::Optional { ty, .. } | Type::List(ty) => simple_types(ty),
        Type::Object { fields, .. } => fields.iter().flat_map(|(_, ty)| simple_types(ty)).collect(),
        _ => vec![ty],
    }
}

/// The lists that are not within another one, with the type of their elements.
fn lists_in<'v>(ty: &'v Type, value: &'v mut Value) -> Vec<(&'v Type, &'v mut Vec<Value>)> {
    match (ty, value) {
        (Type::List(item), Value::List(items)) => vec![(item, items)],
        (Type::Optional { ty, .. }, value) => lists_in(ty, value),
        (Type::Object { fields, .. }, Value::Object(values)) => {
            let fields = fields.iter().zip(values);
            fields
                .flat_map(|((_, ty), (_, value))| lists_in(ty, value))
                .collect()
        }
        _ => Vec::new(),
    }
}

fn simple_values(value: &Value, found: &mut Vec<Value>) {
    match value {
        Value::Null | Value::Undefined => {}
        Value::List(items) => items.iter().for_each(|item| simple_values(item, found)),
        Value::Object(fields) => fields
            .iter()
            .for_each(|(_, value)| simple_values(value, found)),
        _ => found.push(value.clone()),
    }
}

/// How many things there are to change: simple values, whether something is missing, and
/// which elements a list has.
fn count_places(ty: &Type, value: &Value) -> usize {
    match (ty, value) {
        (Type::Object { fields, .. }, Value::Object(values)) => {
            let fields = fields.iter().zip(values);
            fields
                .map(|((_, ty), (_, value))| count_places(ty, value))
                .sum()
        }
        (Type::Optional { .. }, Value::Null | Value::Undefined) => 1,
        (Type::Optional { ty, .. }, value) => 1 + count_places(ty, value),
        (Type::List(item), Value::List(items)) => {
            1 + items
                .iter()
                .map(|value| count_places(item, value))
                .sum::<usize>()
        }
        _ => 1,
    }
}

/// Values for every parameter whose combinations are all worth trying: as many values as
/// possible, but at most `limit` combinations. The fields of an object count as parameters.
/// `None` if there are too many.
pub(super) fn combinations(
    parameters: &[Parameter],
    literals: &Literals,
    limit: usize,
) -> Option<Vec<Vec<Value>>> {
    let types: Vec<&Type> = parameters.iter().map(|parameter| &parameter.ty).collect();
    spread(&types, literals, limit)
}

/// As [`combinations`], for types.
pub(super) fn spread(
    types: &[&Type],
    literals: &Literals,
    limit: usize,
) -> Option<Vec<Vec<Value>>> {
    let sides = types.iter().map(|ty| Side::of(ty, literals, limit));
    let sides: Vec<Side<'_>> = sides.collect();
    let is_possible = |side: &usize| {
        let counts = sides.iter().map(|one| one.count(*side));
        counts.fold(1usize, usize::saturating_mul) <= limit
    };
    let side = (2..=MAX_SIDE).take_while(is_possible).last()?;
    Some(sides.iter().map(|one| one.values(literals, side)).collect())
}

/// Where the values of a parameter come from when they are combined with others.
enum Side<'a> {
    /// The type, and how many values of it there are.
    One(&'a Type, usize),
    /// The combinations of what the fields can be, and what the object can be instead.
    Fields(&'a [(String, Type)], Vec<Side<'a>>, Vec<Value>),
}

impl<'a> Side<'a> {
    fn of(ty: &'a Type, literals: &Literals, limit: usize) -> Self {
        let (inner, missing) = match ty {
            Type::Optional {
                ty,
                null,
                undefined,
            } => (&**ty, missing(*null, *undefined)),
            _ => (ty, Vec::new()),
        };
        if let Type::Object { fields, .. } = inner {
            let sides = fields.iter().map(|(_, ty)| Side::of(ty, literals, limit));
            let side = Side::Fields(fields, sides.collect(), missing);
            if side.count(2) <= limit {
                return side;
            }
        }
        Side::One(ty, many(ty, literals, MAX_SIDE).len())
    }

    /// How many values there are with at most `side` for each number, string and so on.
    fn count(&self, side: usize) -> usize {
        match self {
            Side::One(_, available) => side.min(*available),
            Side::Fields(_, sides, missing) => {
                let counts = sides.iter().map(|one| one.count(side));
                let product = counts.fold(1usize, usize::saturating_mul);
                product.saturating_add(missing.len())
            }
        }
    }

    fn values(&self, literals: &Literals, side: usize) -> Vec<Value> {
        match self {
            Side::One(ty, _) => many(ty, literals, side),
            Side::Fields(fields, sides, missing) => {
                let values = sides.iter().map(|one| one.values(literals, side));
                let objects = product(&values.collect::<Vec<_>>()).into_iter();
                let objects = objects.map(|values| object(fields, values));
                missing.iter().cloned().chain(objects).collect()
            }
        }
    }
}

/// Up to `count` values of a type, without larger gaps than necessary.
fn many(ty: &Type, literals: &Literals, count: usize) -> Vec<Value> {
    // The numbers in the source and their neighbours take at most half of the room. Those
    // that are small enough are there anyway.
    let is_near = |value: &Value| value.magnitude() > (count as u128 / 2) * 9 / 10;
    let fill = |near: Vec<Value>, next: &dyn Fn(i64) -> Value, fits: &dyn Fn(&Value) -> bool| {
        let near = near.into_iter().filter(fits).take(count / 2);
        // Not every number fits: an unsigned type has no negative ones.
        let numbers = (0..4 * MAX_SIDE as i64).map(next).filter(fits);
        let mut values = unique(near.chain(numbers));
        values.truncate(count);
        values
    };
    // 0, 1, 2, ... with a negative number at every tenth place.
    let whole = |step: i64| {
        if step % 10 == 9 {
            -(step / 10) - 1
        } else {
            step - step / 10
        }
    };
    match ty {
        Type::Int(integer) => {
            let (_, near) = integers(*integer, &literals.numbers);
            let near = near.into_iter().filter(is_near).collect();
            fill(near, &|step| int(whole(step).into()), &|value| {
                fits(*integer, value)
            })
        }
        Type::Date => {
            let (_, near) = integers(Integer::Safe, &literals.numbers);
            let near = near.iter().filter(|value| is_near(value)).filter_map(date);
            fill(
                calendar().chain(near).collect(),
                &|step| Value::Date(whole(step)),
                &|_| true,
            )
        }
        Type::Decimal => {
            let near = LONG_DECIMALS.map(Value::Decimal).into_iter();
            let near = near
                .chain(thousandths(DECIMALS))
                .chain(self::near(literals));
            // Rounding goes wrong at half a cent, so most steps are of that size.
            let next = |step: i64| match step % 3 {
                2 => i128::from(whole(step / 3)) * ONE,
                _ => i128::from(step - step / 3) * 5 * (ONE / 1000),
            };
            fill(near.collect(), &|step| Value::Decimal(next(step)), &|_| {
                true
            })
        }
        Type::Optional {
            ty,
            null,
            undefined,
        } => {
            let mut values = missing(*null, *undefined);
            values.extend(many(
                ty,
                literals,
                count.saturating_sub(values.len()).max(1),
            ));
            values.truncate(count);
            values
        }
        Type::List(item) => {
            let items = Pool::new(item, literals).small;
            let mut lists = vec![vec![]];
            let mut at = 0;
            while lists.len() < count && lists[at].len() < 4 {
                for item in items.iter().take(5) {
                    let longer = [lists[at].as_slice(), std::slice::from_ref(item)].concat();
                    lists.push(longer);
                }
                at += 1;
            }
            // Longer ones, with ascending values and with equal ones
            let long = [11, 20, 101].into_iter().flat_map(|length| {
                let ascending = many(item, literals, MAX_SIDE);
                let ascending = ascending.into_iter().filter(|value| value.order() >= 0);
                let mut ascending: Vec<_> = ascending.take(length).collect();
                ascending.sort_by_key(Value::order);
                [ascending, vec![items[1].clone(); length]]
            });
            let long: Vec<_> = long.take(count / 4).collect();
            lists.truncate(count - long.len());
            lists.extend(long);
            unique(lists.into_iter().map(Value::List))
        }
        Type::Bool | Type::Text | Type::Choice(_) | Type::Object { .. } => {
            let mut values = Pool::new(ty, literals).special;
            values.truncate(count);
            values
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parameter(ty: Type) -> Parameter {
        Parameter {
            ty,
            by_reference: false,
        }
    }

    fn fixed(signed: bool, bits: u32) -> Type {
        Type::Int(Integer::Fixed { signed, bits })
    }

    fn numbers(numbers: &[u128]) -> Literals {
        Literals {
            numbers: numbers.to_vec(),
            ..Literals::default()
        }
    }

    fn arguments(types: &[Type], literals: &[u128]) -> Vec<String> {
        let parameters: Vec<_> = types.iter().cloned().map(parameter).collect();
        let inputs = inputs(&parameters, &numbers(literals));
        let words = |input: &Vec<Value>| input.iter().map(Value::argument).collect::<Vec<_>>();
        inputs.iter().map(|input| words(input).join(" ")).collect()
    }

    #[test]
    fn covers_the_limits_the_literals_and_small_values() {
        let one = arguments(&[fixed(true, 8)], &[40]);
        assert_eq!(one.len(), INPUTS);
        assert_eq!(one[0], "0");
        for expected in ["-1", "127", "-128", "-127", "39", "40", "41", "-40", "63"] {
            assert!(one.iter().any(|input| input == expected), "{expected}");
        }
        for value in &one {
            value.parse::<i8>().unwrap();
        }

        let two = arguments(&[fixed(false, 128), fixed(false, 128)], &[]);
        assert_eq!(two.len(), INPUTS);
        let largest = u128::MAX.to_string();
        for expected in ["0 1", "1 0", "3 3", &format!("{largest} {largest}")] {
            assert!(two.iter().any(|input| input == expected), "{expected}");
        }

        let python = Type::Int(Integer::Unbounded);
        let one = arguments(&[python], &[12_345_678]);
        for expected in ["9007199254740993", "-18446744073709551617", "12345679"] {
            assert!(one.iter().any(|input| input == expected), "{expected}");
        }
    }

    #[test]
    fn stops_when_there_are_no_more_inputs() {
        assert_eq!(arguments(&[], &[]), [""]);
        assert_eq!(arguments(&[Type::Bool], &[]), ["false", "true"]);
        assert_eq!(arguments(&[Type::Bool, Type::Bool], &[]).len(), 4);
    }

    #[test]
    fn numbers_next_to_a_list_are_often_in_it() {
        let list = Type::List(Box::new(fixed(true, 32)));
        let inputs = arguments(&[list, fixed(true, 32)], &[]);
        assert!(inputs.iter().any(|input| input.starts_with("[] ")));
        let found = inputs.iter().filter(|input| {
            let (list, item) = input.split_once(' ').unwrap();
            let list = list.trim_matches(['[', ']']);
            list.split(',').any(|other| other == item)
        });

        assert!(found.count() > INPUTS / 5);
    }

    #[test]
    fn writes_values_for_each_reader() {
        let number = Type::Int(Integer::Safe);
        let list = Value::List(vec![int(1), int(-2)]);
        assert_eq!(list.argument(), "[1,-2]");
        assert_eq!(list.readable(SourceLanguage::Rust), "[1, -2]");
        assert_eq!(
            list.lean(&Type::List(Box::new(number.clone()))),
            "(_root_.AutoLeanCompare.Seq.seq [1, (-2)])"
        );
        assert_eq!(int(-2).lean(&number), "(-2)");
        assert_eq!(Value::Bool(true).lean(&Type::Bool), "true");
        assert_eq!(Value::Bool(true).readable(SourceLanguage::Python), "True");

        let optional = Type::Optional {
            ty: Box::new(number),
            null: true,
            undefined: false,
        };
        assert_eq!(int(-2).lean(&optional), "(some (-2))");
        for (value, json, readable, lean) in [
            (Value::Null, "null", "null", "none"),
            (
                Value::Undefined,
                "{\"$undefined\":true}",
                "undefined",
                "none",
            ),
            (
                Value::Decimal(-1_050_000_000),
                "-1.05",
                "-1.05",
                "(-1050000000 / 1000000000)",
            ),
            (
                Value::Decimal(7_000_000_001),
                "7.000000001",
                "7.000000001",
                "(7000000001 / 1000000000)",
            ),
            (Value::Date(-5), "{\"$date\":-5}", "new Date(-5)", "(-5)"),
            (
                Value::Text("a \"b\\".into()),
                "\"a \\\"b\\\\\"",
                "\"a \\\"b\\\\\"",
                "\"a \\\"b\\\\\"",
            ),
        ] {
            assert_eq!(value.json(), json);
            assert_eq!(value.readable(SourceLanguage::TypeScript), readable);
            assert_eq!(value.lean(&Type::Text), lean);
        }
        assert_eq!(
            Value::List(vec![Value::Undefined, Value::Null]).json(),
            "[{\"$undefined\":true},null]"
        );
    }

    #[test]
    fn numbers_and_lists_that_are_too_large_to_combine_follow() {
        let whole = || parameter(Type::Int(Integer::Safe));
        let list = parameter(Type::List(Box::new(Type::Decimal)));
        let typescript = more_inputs(
            &[whole(), whole(), list],
            &Literals::default(),
            SourceLanguage::TypeScript,
            1,
        );
        let largest = |input: &Vec<Value>| input.iter().filter_map(Value::largest_number).max();
        for size in LARGE {
            assert!(typescript.iter().any(|input| largest(input) == Some(size)));
        }
        // Most of them are not too large for JavaScript.
        let exact = typescript.iter().filter(|input| stays_exact(input));
        let exact: Vec<_> = exact.collect();
        assert!(exact.len() > typescript.len() / 2);
        assert!(exact.iter().any(|input| largest(input) == Some(1_000_000)));
        assert!(typescript.iter().any(|input| input[2].count() > 100));
        assert!(typescript.is_sorted_by_key(|input| size(input)));

        // A type that is smaller keeps its limits.
        let byte = parameter(fixed(false, 8));
        let rust = more_inputs(&[byte], &Literals::default(), SourceLanguage::Rust, 1);
        assert!(rust.len() > 100);
        assert!(rust.iter().all(|input| fits(
            Integer::Fixed {
                signed: false,
                bits: 8
            },
            &input[0]
        )));
    }

    #[test]
    fn hits_the_halves_of_a_percentage() {
        let whole = || Type::Int(Integer::Safe);
        let stats = Type::Object {
            name: "Stats".to_string(),
            fields: vec![
                ("done".to_string(), whole()),
                ("total".to_string(), whole()),
            ],
        };
        let code = numbers(&[100]);
        for (types, input) in [
            (vec![whole(), whole()], "117, 200"),
            (vec![Type::Text, stats], "{ done: 117, total: 200 }"),
        ] {
            let parameters: Vec<_> = types.into_iter().map(parameter).collect();
            let inputs = |language| {
                let inputs = more_inputs(&parameters, &code, language, 1).into_iter();
                let readable = |value: &Value| value.readable(SourceLanguage::TypeScript);
                inputs
                    .filter(|one| {
                        let values: Vec<_> = one.iter().map(readable).collect();
                        values.join(", ").ends_with(input)
                    })
                    .count()
            };
            assert_eq!(inputs(SourceLanguage::TypeScript), 1);
            assert_eq!(inputs(SourceLanguage::Python), 1);
        }
        let mut random = Random::new(1);
        let shares = (0..100).map(|_| same_share(115, 200, &mut random));
        let shares: HashSet<_> = shares.collect();
        assert!(shares.len() > 20);
        assert!(shares.iter().all(|(part, whole)| part * 200 == whole * 115));
        assert!(super::halves(&[&whole()], &code).is_empty());
        assert!(super::halves(&[&Type::Text, &whole()], &Literals::default()).is_empty());
    }

    #[test]
    fn combines_as_many_small_values_as_possible() {
        let sides = |types: &[Type], literals: &Literals| -> Option<Vec<usize>> {
            let parameters: Vec<_> = types.iter().cloned().map(parameter).collect();
            let values = combinations(&parameters, literals, 10_000)?;
            for values in &values {
                assert_eq!(HashSet::<&Value>::from_iter(values).len(), values.len());
            }
            Some(values.iter().map(Vec::len).collect())
        };
        let whole = || Type::Int(Integer::Safe);
        let none = Literals::default();
        assert_eq!(sides(&[whole()], &none), Some(vec![1000]));
        assert_eq!(sides(&[whole(), whole()], &none), Some(vec![100, 100]));
        assert_eq!(
            sides(&[Type::Decimal, whole(), Type::Bool], &none),
            Some(vec![70, 70, 2])
        );
        assert_eq!(sides(&[fixed(false, 8)], &none), Some(vec![256]));
        assert_eq!(sides(&vec![whole(); 20], &none), None);

        // Small numbers without a gap, and what is around the numbers in the source.
        let minute = combinations(
            &[parameter(whole()), parameter(whole())],
            &numbers(&[60_000]),
            10_000,
        );
        let values: Vec<_> = minute.unwrap().remove(0);
        for expected in (-5..=70).chain([59_999, 60_000, 60_001]) {
            assert!(values.contains(&int(expected)), "{expected} is missing");
        }
        // With more parameters, there is less room, and these would be left out.
        let three = [parameter(whole()), parameter(whole()), parameter(whole())];
        let values = combinations(&three, &numbers(&[40]), 10_000).unwrap();
        for expected in [0, 1, 7, 39, 40, 41] {
            assert!(values[2].contains(&int(expected)), "{expected} is missing");
        }
        let list = Type::List(Box::new(whole()));
        let lists = many(&list, &none, 40);
        assert_eq!(lists.len(), 40);
        assert_eq!(lists[0], Value::List(vec![]));
        assert_eq!(lists[1], Value::List(vec![int(0)]));
        let longest = lists.iter().map(Value::count).max();
        assert_eq!(longest, Some(1 + 101));
        let cents = many(&Type::Decimal, &numbers(&[1_000_000]), 1000);
        for expected in thousandths([0, 5, 10, 1005, 2675, 100_000, -1000]) {
            assert!(cents.contains(&expected), "{expected:?} is missing");
        }
        // What tells rounding to a millionth from cutting off the rest
        assert!(cents.contains(&Value::Decimal(1600)));
        let optional = Type::Optional {
            ty: Box::new(Type::Text),
            null: true,
            undefined: true,
        };
        let literals = Literals {
            texts: vec!["week".to_string()],
            ..Literals::default()
        };
        assert_eq!(many(&optional, &literals, 9).len(), 9);
        assert!(many(&Type::Date, &none, 100).contains(&Value::Date(DATES[0] - DAY)));
    }

    /// Of 23 out of 40 and 46 out of 80, none was tried while an object counted as a single
    /// parameter.
    #[test]
    fn the_fields_of_an_object_count_as_parameters() {
        let object_of = |types: Vec<Type>| {
            let names = (0..).map(|index| format!("f{index}"));
            Type::Object {
                name: "Stats".to_string(),
                fields: names.zip(types).collect(),
            }
        };
        let values = |ty: Type| {
            let values = combinations(&[parameter(ty)], &Literals::default(), 10_000);
            values.unwrap().remove(0)
        };
        let whole = || Type::Int(Integer::Safe);
        let pair = object_of(vec![whole(), whole()]);
        let of = |a, b| {
            let fields = [("f0", a), ("f1", b)];
            Value::Object(fields.map(|(name, b)| (name.to_string(), b)).to_vec())
        };
        let pairs = values(pair.clone());
        assert_eq!(pairs.len(), 10_000);
        assert!(pairs.contains(&of(int(23), int(40))) && pairs.contains(&of(int(46), int(80))));

        let nested = values(Type::Optional {
            ty: Box::new(object_of(vec![pair, Type::Bool])),
            null: true,
            undefined: false,
        });
        assert_eq!(
            (nested[0].clone(), nested.len()),
            (Value::Null, 1 + 2 * 70 * 70)
        );
        // Too many fields to combine them, but some values are there.
        assert!((10..1000).contains(&values(object_of(vec![whole(); 20])).len()));
    }

    #[test]
    fn strings_vary_in_what_code_treats_differently() {
        let literals = Literals {
            numbers: vec![280, 5_000_000],
            texts: vec!["Pro".to_string()],
            samples: vec!["-beta".to_string()],
            ..Literals::default()
        };
        let texts = texts(&literals);
        let long = ["x".repeat(279), "x".repeat(281), "🙂".repeat(280)];
        for expected in [
            "Pro", "pro", " Pro", "", " ", "🙂", " a ", "-beta", "Pro-beta",
        ]
        .into_iter()
        .chain(long.iter().map(String::as_str))
        {
            let expected = Value::Text(expected.to_string());
            assert!(texts.contains(&expected), "{expected:?}");
        }
        assert_eq!(HashSet::<&Value>::from_iter(&texts).len(), texts.len());
        assert_eq!(inputs(&[parameter(Type::Text)], &literals).len(), INPUTS);
        let readable =
            |text: &str| Value::Text(text.to_string()).readable(SourceLanguage::TypeScript);
        assert_eq!(readable(&long[2]), "\"🙂\".repeat(280)");
        assert_eq!(readable("aaaaaaaaab"), "\"aaaaaaaaab\"");
    }

    #[test]
    fn code_about_dates_gets_moments_and_dates_that_do_not_exist() {
        let whole = Type::Int(Integer::Safe);
        let moments = |has_dates| {
            let literals = Literals {
                has_dates,
                ..Literals::default()
            };
            let inputs = medium_inputs(&[&whole], &literals, 600, 10).into_iter();
            let moments = inputs.filter(|input| input[0].magnitude() > LARGEST_DURATION);
            moments.count()
        };
        assert_eq!(moments(false), 0);
        assert!((30..150).contains(&moments(true)), "{}", moments(true));

        let mut random = Random::new(1);
        let dates: Vec<String> = (0..2000).map(|_| written_date(3, &mut random)).collect();
        for odd in ["-13-", "-00-", "-02-30T", "-32T", "T24:", ":60:", ":60."] {
            assert!(dates.iter().any(|date| date.contains(odd)), "{odd}");
        }
        assert!(dates.iter().any(|date| date.as_str() < "1900"));
    }

    #[test]
    fn neighbours_differ_in_a_single_place() {
        let entry = Type::Object {
            name: "Entry".to_string(),
            fields: vec![
                ("size".to_string(), Type::Int(Integer::Safe)),
                ("open".to_string(), Type::Bool),
            ],
        };
        let types = [&entry, &Type::Bool];
        let literals = numbers(&[40]);
        let variation = Variation::new(&types, &literals);
        let mut random = Random::new(1);
        let input = variation.fresh(&mut random);
        let words = |input: &[Value]| {
            let words = input.iter().map(Value::words).collect::<Vec<_>>();
            words
                .join(" ")
                .split(' ')
                .map(String::from)
                .collect::<Vec<_>>()
        };
        let neighbours = variation.neighbours(&input, 12, &mut random);
        assert_eq!(neighbours.len(), 3);
        for (place, neighbour) in neighbours.iter().enumerate() {
            let pairs = words(&input).into_iter().zip(words(neighbour));
            let differences = pairs
                .enumerate()
                .filter(|(_, (before, after))| before != after);
            let places: Vec<usize> = differences.map(|(place, _)| place).collect();
            assert!(places.iter().all(|other| *other == place), "{places:?}");
        }
        assert_eq!(variation.neighbours(&input, 2, &mut random).len(), 2);
    }
}
