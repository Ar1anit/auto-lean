//! The inputs a function and its model are compared on: small numbers, the limits of
//! the type, the numbers written in the source, and random ones. The random generator
//! has a fixed seed, so every run uses the same inputs.

use std::collections::HashSet;

use super::signature::{Parameter, Scalar, Type};
use crate::translator::SourceLanguage;

/// How many inputs a function is tried on, if there are that many.
pub(super) const INPUTS: usize = 100;
/// Random lists have at most this many elements.
const MAX_LENGTH: usize = 10;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Value {
    Int { negative: bool, magnitude: u128 },
    Bool(bool),
    List(Vec<Value>),
}

fn int(value: i128) -> Value {
    Value::Int {
        negative: value < 0,
        magnitude: value.unsigned_abs(),
    }
}

impl Value {
    /// One word, as the harnesses read it.
    pub fn argument(&self) -> String {
        self.text(",", "true", "false")
    }

    /// As shown to people and to the language model.
    pub fn readable(&self, language: SourceLanguage) -> String {
        match language {
            SourceLanguage::Python => self.text(", ", "True", "False"),
            SourceLanguage::Rust => self.text(", ", "true", "false"),
        }
    }

    /// As an argument in Lean, where `f -1` would be a subtraction.
    pub fn lean(&self) -> String {
        let text = self.text(", ", "true", "false");
        match self {
            Value::Int { negative: true, .. } => format!("({text})"),
            Value::List(_) => format!("(_root_.AutoLeanCompare.Seq.seq {text})"),
            _ => text,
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
            Value::List(items) => {
                let items: Vec<_> = items.iter().map(|i| i.text(separator, yes, no)).collect();
                format!("[{}]", items.join(separator))
            }
        }
    }

    /// The largest number in the value, or its length if that is larger.
    pub fn magnitude(&self) -> u128 {
        match self {
            Value::Int { magnitude, .. } => *magnitude,
            Value::Bool(value) => u128::from(*value),
            Value::List(items) => {
                let largest = items.iter().map(Value::magnitude).max().unwrap_or(0);
                largest.max(items.len() as u128)
            }
        }
    }
}

/// SplitMix64: a few lines, and good enough to pick inputs.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    fn pick(&mut self, values: &[Value]) -> Value {
        values[self.below(values.len())].clone()
    }
}

/// The values to choose from for one parameter.
struct Pool {
    ty: Type,
    small: Vec<Value>,
    /// Starts with the small values.
    special: Vec<Value>,
}

impl Pool {
    fn new(ty: Type, literals: &[u128]) -> Self {
        let (small, special) = match ty {
            Type::Scalar(scalar) => scalars(scalar, literals),
            Type::List(scalar) => {
                let (small, special) = scalars(scalar, literals);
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
        };
        Self { ty, small, special }
    }

    fn random(&self, random: &mut Random, literals: &[u128]) -> Value {
        match (random.below(4), self.ty) {
            (0, _) => random.pick(&self.small),
            (1, _) => random.pick(&self.special),
            (_, Type::Scalar(scalar)) => random_scalar(scalar, random),
            (_, Type::List(scalar)) => {
                let items = Pool::new(Type::Scalar(scalar), literals);
                let length = random.below(MAX_LENGTH + 1);
                // Mostly small numbers, or almost every sum would overflow.
                let wild = random.below(2) == 0;
                let item = |random: &mut Random| match wild {
                    true => items.random(random, literals),
                    false => random_small(scalar, random),
                };
                Value::List((0..length).map(|_| item(random)).collect())
            }
        }
    }
}

/// Small values and all special values of a type. There are always at least two.
fn scalars(scalar: Scalar, literals: &[u128]) -> (Vec<Value>, Vec<Value>) {
    if scalar == Scalar::Bool {
        let both = vec![Value::Bool(false), Value::Bool(true)];
        return (both.clone(), both);
    }
    let within = |values: Vec<Value>| -> Vec<Value> {
        let mut seen = HashSet::new();
        let fitting = values.into_iter().filter(|value| fits(scalar, value));
        fitting.filter(|value| seen.insert(value.clone())).collect()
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
    let (largest, smallest) = match scalar {
        Scalar::Fixed { signed, bits } => limits(signed, bits),
        // The first integer a `float` cannot hold, and one beyond 64 bits.
        _ => {
            special.extend([(1 << 53) + 1, -(1 << 53) - 1].map(int));
            ((1 << 64) + 1, (1 << 64) + 1)
        }
    };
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
    (within(small), within(special))
}

/// The magnitudes of the largest and the smallest number of an integer type.
fn limits(signed: bool, bits: u32) -> (u128, u128) {
    match signed {
        true => ((1 << (bits - 1)) - 1, 1 << (bits - 1)),
        false => (u128::MAX >> (128 - bits), 0),
    }
}

fn fits(scalar: Scalar, value: &Value) -> bool {
    match (scalar, value) {
        (
            Scalar::Fixed { signed, bits },
            Value::Int {
                negative,
                magnitude,
            },
        ) => {
            let (largest, smallest) = limits(signed, bits);
            *magnitude <= if *negative { smallest } else { largest }
        }
        _ => true,
    }
}

fn random_small(scalar: Scalar, random: &mut Random) -> Value {
    if scalar == Scalar::Bool {
        return Value::Bool(random.below(2) == 1);
    }
    let magnitude = random.below(21) as i128;
    let value = int(if random.below(3) == 0 {
        -magnitude
    } else {
        magnitude
    });
    if fits(scalar, &value) {
        value
    } else {
        int(magnitude)
    }
}

/// A number with a random number of digits; half of the time a small one.
fn random_scalar(scalar: Scalar, random: &mut Random) -> Value {
    let bits = match scalar {
        Scalar::Bool => return random_small(scalar, random),
        _ if random.below(2) == 0 => return random_small(scalar, random),
        Scalar::Fixed { signed, bits } => 1 + random.below((bits - u32::from(signed)) as usize),
        // Python allocates a list of a billion elements without complaint, so
        // numbers have at most 23 bits or at least 41, for which that must fail.
        Scalar::Unbounded => match random.below(2) {
            0 => 1 + random.below(23),
            _ => 41 + random.below(30),
        },
    };
    let digits = u128::from(random.next()) << 64 | u128::from(random.next());
    let value = Value::Int {
        negative: random.below(2) == 0,
        magnitude: (digits | 1 << 127) >> (128 - bits),
    };
    match value {
        Value::Int { magnitude, .. } if !fits(scalar, &value) => Value::Int {
            negative: false,
            magnitude,
        },
        value => value,
    }
}

/// A number next to a list is often looked up in it, so half of the time it should be
/// one that is there.
fn sometimes_look_up(mut input: Vec<Value>, pools: &[Pool], random: &mut Random) -> Vec<Value> {
    let items = input.iter().find_map(|value| match value {
        Value::List(items) if !items.is_empty() => Some(items.clone()),
        _ => None,
    });
    if let Some(items) = items.filter(|_| random.below(2) == 0) {
        let item = random.pick(&items);
        for (value, pool) in input.iter_mut().zip(pools) {
            let is_number = |value: &Value| matches!(value, Value::Int { .. });
            let same_kind = is_number(value) && is_number(&item);
            if matches!(pool.ty, Type::Scalar(scalar) if same_kind && fits(scalar, &item)) {
                *value = item.clone();
            }
        }
    }
    input
}

/// Different inputs for a function with these parameters, smallest first.
pub(super) fn inputs(parameters: &[Parameter], literals: &[u128]) -> Vec<Vec<Value>> {
    let mut random = Random(1);
    let pools: Vec<Pool> = parameters
        .iter()
        .map(|parameter| Pool::new(parameter.ty, literals))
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
        let same = |pool: &Pool| pool.special[round % pool.special.len()].clone();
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

    inputs.sort_by_key(|input| {
        let largest = input.iter().map(Value::magnitude).max().unwrap_or(0);
        let total: u128 = input
            .iter()
            .fold(0, |sum, value| sum.saturating_add(value.magnitude()));
        (largest, total)
    });
    inputs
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
        Type::Scalar(Scalar::Fixed { signed, bits })
    }

    fn arguments(types: &[Type], literals: &[u128]) -> Vec<String> {
        let parameters: Vec<_> = types.iter().copied().map(parameter).collect();
        let inputs = inputs(&parameters, literals);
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

        let python = Type::Scalar(Scalar::Unbounded);
        let one = arguments(&[python], &[12_345_678]);
        for expected in ["9007199254740993", "-18446744073709551617", "12345679"] {
            assert!(one.iter().any(|input| input == expected), "{expected}");
        }
    }

    #[test]
    fn stops_when_there_are_no_more_inputs() {
        let boolean = Type::Scalar(Scalar::Bool);
        assert_eq!(arguments(&[], &[]), [""]);
        assert_eq!(arguments(&[boolean], &[]), ["false", "true"]);
        assert_eq!(arguments(&[boolean, boolean], &[]).len(), 4);
    }

    #[test]
    fn numbers_next_to_a_list_are_often_in_it() {
        let item = Scalar::Fixed {
            signed: true,
            bits: 32,
        };
        let inputs = arguments(&[Type::List(item), Type::Scalar(item)], &[]);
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
        let list = Value::List(vec![int(1), int(-2)]);
        assert_eq!(list.argument(), "[1,-2]");
        assert_eq!(list.readable(SourceLanguage::Rust), "[1, -2]");
        assert_eq!(list.lean(), "(_root_.AutoLeanCompare.Seq.seq [1, -2])");
        assert_eq!(int(-2).lean(), "(-2)");
        assert_eq!(Value::Bool(true).lean(), "true");
        assert_eq!(Value::Bool(true).readable(SourceLanguage::Python), "True");
    }
}
