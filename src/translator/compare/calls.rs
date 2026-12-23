//! Reads the calls with concrete values in theorems, such as `percent 23 40 = 58`. Nobody
//! should be able to prove something about such a call that the code answers differently, so
//! the code is run on every one of them.

use super::inputs::{ONE, Value, fits};
use super::signature::{Integer, Parameter, Type};
use crate::lean::Theorem;

/// The arguments of all calls of `model` that consist of nothing but values.
pub(super) fn calls(
    theorems: &[Theorem],
    model: &str,
    parameters: &[Parameter],
) -> Vec<Vec<Value>> {
    let mut found = Vec::new();
    for words in theorems.iter().flat_map(|theorem| theorem.behind(model)) {
        let mut reader = Reader(words);
        let arguments = parameters
            .iter()
            .map(|parameter| reader.argument(&parameter.ty));
        let arguments: Option<Vec<_>> = arguments.collect();
        if let Some(arguments) = arguments.filter(|arguments| !found.contains(arguments)) {
            found.push(arguments);
        }
    }
    found
}

/// The words and symbols that are left to read.
struct Reader<'a>(&'a [String]);

impl Reader<'_> {
    fn skip(&mut self, word: &str) -> bool {
        let found = self.0.first().is_some_and(|first| first == word);
        self.0 = &self.0[usize::from(found)..];
        found
    }

    /// The next word, if `read` can make something of it.
    fn take<T>(&mut self, read: impl Fn(&str) -> Option<T>) -> Option<T> {
        let (first, rest) = self.0.split_first()?;
        let value = read(first)?;
        self.0 = rest;
        Some(value)
    }

    /// A value that needs no brackets, or has some.
    fn argument(&mut self, ty: &Type) -> Option<Value> {
        if self.skip("(") {
            let value = self.value(ty)?;
            // As in `(5 : Int)`
            if self.skip(":") {
                let end = self.0.iter().position(|word| word == ")")?;
                self.0 = &self.0[end..];
            }
            return self.skip(")").then_some(value);
        }
        match ty {
            Type::Optional { null, .. } => self.skip("none").then_some(match null {
                true => Value::Null,
                false => Value::Undefined,
            }),
            Type::Bool => self.take(|word| word.parse().ok()).map(Value::Bool),
            Type::Text => self
                .take(|word| serde_json::from_str(word).ok())
                .map(Value::Text),
            Type::Int(_) | Type::Date | Type::Decimal => {
                let billionths = self.take(in_billionths)?;
                number(billionths, ty)
            }
            Type::Choice(values) => {
                // Its first value tells what it is about.
                let ty = match values.first()? {
                    Value::Text(_) => Type::Text,
                    Value::Decimal(_) => Type::Decimal,
                    _ => Type::Int(Integer::Safe),
                };
                self.argument(&ty).filter(|value| values.contains(value))
            }
            Type::List(item) => {
                let mut items = Vec::new();
                if !self.skip("[") {
                    return None;
                }
                while !self.skip("]") {
                    if !(items.is_empty() || self.skip(",")) {
                        return None;
                    }
                    items.push(self.value(item)?);
                }
                Some(Value::List(items))
            }
            Type::Object { fields, .. } => self.object(fields).map(Value::Object),
        }
    }

    /// `⟨1, 2⟩` or `{ a := 1, b := 2 }`
    fn object(&mut self, fields: &[(String, Type)]) -> Option<Vec<(String, Value)>> {
        let mut values = vec![None; fields.len()];
        let is_named = self.skip("{");
        if !(is_named || self.skip("⟨")) {
            return None;
        }
        for position in 0..fields.len() {
            if position > 0 && !self.skip(",") {
                return None;
            }
            let field = match is_named {
                true => {
                    let field = fields.iter().position(|(name, _)| self.skip(name))?;
                    self.skip(":=").then_some(field)?
                }
                false => position,
            };
            values[field] = Some(self.value(&fields[field].1)?);
        }
        let is_closed = self.skip(if is_named { "}" } else { "⟩" });
        let names = fields.iter().map(|(name, _)| name.clone());
        let values = names.zip(values).map(|(name, value)| Some((name, value?)));
        values.collect::<Option<_>>().filter(|_| is_closed)
    }

    /// A value within brackets, where a sign or a fraction does not need any of its own.
    fn value(&mut self, ty: &Type) -> Option<Value> {
        match ty {
            Type::Optional { ty, .. } if self.skip("some") => self.argument(ty),
            Type::Int(_) | Type::Date | Type::Decimal => {
                let sign = if self.skip("-") { -1 } else { 1 };
                let Some(mut billionths) = self.take(in_billionths) else {
                    return self.argument(ty).filter(|_| sign == 1);
                };
                if *ty == Type::Decimal && self.skip("/") {
                    let divisor = self.take(in_billionths)?;
                    let dividend = billionths.checked_mul(ONE)?;
                    let is_exact = divisor != 0 && dividend % divisor == 0;
                    billionths = is_exact.then(|| dividend / divisor)?;
                }
                number(sign * billionths, ty)
            }
            _ => self.argument(ty),
        }
    }
}

/// Reads a number such as `-12`, as a decimal or as a whole one.
pub(super) fn number_in(text: &str, decimal: bool) -> Option<Value> {
    let (sign, digits) = text
        .strip_prefix('-')
        .map_or((1, text), |digits| (-1, digits));
    let ty = match decimal {
        true => Type::Decimal,
        false => Type::Int(Integer::Safe),
    };
    number(sign * in_billionths(digits)?, &ty)
}

/// Reads `12` or `0.25`.
fn in_billionths(word: &str) -> Option<i128> {
    let (whole, fraction) = word.split_once('.').unwrap_or((word, ""));
    let is_number = |digits: &str| digits.bytes().all(|digit| digit.is_ascii_digit());
    if whole.is_empty() || fraction.len() > 9 || !is_number(whole) || !is_number(fraction) {
        return None;
    }
    let fraction: i128 = format!("{fraction:0<9}").parse().ok()?;
    let whole: i128 = whole.parse().ok()?;
    whole.checked_mul(ONE)?.checked_add(fraction)
}

fn number(billionths: i128, ty: &Type) -> Option<Value> {
    let whole = (billionths % ONE == 0).then_some(billionths / ONE);
    match ty {
        Type::Int(integer) => {
            let whole = whole?;
            let value = Value::Int {
                negative: whole < 0,
                magnitude: whole.unsigned_abs(),
            };
            fits(*integer, &value).then_some(value)
        }
        Type::Date => Some(Value::Date(whole?.try_into().ok()?)),
        Type::Decimal => Some(Value::Decimal(billionths)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::Spec;
    use crate::translator::SourceLanguage;

    #[test]
    fn finds_the_calls_with_concrete_values() {
        let whole = || Type::Int(Integer::Safe);
        let list = |ty| Type::List(Box::new(ty));
        let optional = |ty| Type::Optional {
            ty: Box::new(ty),
            null: true,
            undefined: false,
        };
        let stats = || Type::Object {
            name: "Stats".to_string(),
            fields: vec![
                ("done".to_string(), whole()),
                ("rate".to_string(), Type::Decimal),
            ],
        };
        for (types, statement, expected) in [
            (vec![whole(), whole()], "f 23 (-40) = 58", "23, -40"),
            (
                vec![whole()],
                "0 ≤ f 1 ∧ (f (2 : Int)) = f 1 ∧ f x = f (x + 3)",
                "1; 2",
            ),
            (
                vec![Type::Bool, Type::Text],
                "f true \"a \\\" b\" = 0",
                "true, \"a \\\" b\"",
            ),
            (
                vec![Type::Choice(vec![
                    Value::Text("a".into()),
                    Value::Text("b".into()),
                ])],
                "f \"b\" = 0 ∧ f \"c\" = 0",
                "\"b\"",
            ),
            (
                vec![Type::Decimal, Type::Decimal, Type::Decimal],
                "f 0.1 (-1 / 4) (3 : Rat) = 0 ∧ f 1 (1 / 3) 1 = 0",
                "0.1, -0.25, 3",
            ),
            (
                vec![stats()],
                "f ⟨23, 0.5⟩ = f { rate := 1 / 2, done := -1 }",
                "{ done: 23, rate: 0.5 }; { done: -1, rate: 0.5 }",
            ),
            (
                vec![list(optional(whole())), optional(stats())],
                "f [some 1, none, some (-2)] none = f [] (some ⟨1, 2⟩)",
                "[1, null, -2], null; [], { done: 1, rate: 2 }",
            ),
            // Another number than it seems to be, and one that is no value
            (
                vec![Type::Int(Integer::Fixed {
                    signed: false,
                    bits: 8,
                })],
                "f 300 = 44 ∧ f 1.5 = 1",
                "",
            ),
            // This one is a variable.
            (vec![whole()], "∀ f : Int → Int, f 1 = f 1", ""),
        ] {
            let spec = format!("theorem t : {statement} := by simp\n");
            let theorems = Spec::parse(&spec).unwrap().theorems();
            let parameters = types.into_iter().map(|ty| Parameter {
                ty,
                by_reference: false,
            });
            let found = calls(&theorems, "f", &parameters.collect::<Vec<_>>());
            let readable = |value: &Value| value.readable(SourceLanguage::TypeScript);
            let found = found.iter().map(|input| {
                let values: Vec<_> = input.iter().map(readable).collect();
                values.join(", ")
            });
            assert_eq!(
                found.collect::<Vec<_>>().join("; "),
                expected,
                "{statement}"
            );
        }
    }
}
