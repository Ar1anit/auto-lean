//! What the comparison has to know about the source file: the parameters of a
//! function, the numbers worth trying, and whether the file may be run at all.

use std::sync::LazyLock;

use regex::Regex;

use crate::translator::SourceLanguage;

/// At most this many different numbers are picked up from the source.
const MAX_LITERALS: usize = 20;

static TOKEN: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\w+|[^\w\s]").expect("valid regex"));
static RUST_FN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^(?:pub(?:\s*\([^)]*\))?\s+)?(?:const\s+)?fn\s+(\w+)\s*").expect("valid regex")
});
static PYTHON_DEF: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^def\s+(\w+)\s*").expect("valid regex"));
static LITERAL: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\b(?:0[xX]([0-9a-fA-F_]+)|0[bB]([01_]+)|0[oO]([0-7_]+)|([0-9][0-9_]*))")
        .expect("valid regex")
});
static RUST_REFUSED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"\b(?:(unsafe|extern)\b|(include(?:_str|_bytes)?)\s*!|(mod\s+\w+)\s*;|(fs|net|process|os)\s*::|use\b[^;]*\b(fs|net|process|os)\b)",
    )
    .expect("valid regex")
});

/// A type for which inputs can be generated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Type {
    Scalar(Scalar),
    List(Scalar),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Scalar {
    Bool,
    /// One of Rust's integer types.
    Fixed {
        signed: bool,
        bits: u32,
    },
    /// Python's `int`.
    Unbounded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Parameter {
    pub ty: Type,
    /// Rust only: the function takes `&T` or a slice.
    pub by_reference: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Signature {
    pub parameters: Vec<Parameter>,
    /// Rust only: whether the integers in the result are signed, which the `BitVec`
    /// of a model does not tell. `None` if that is unclear.
    pub signed_result: Option<bool>,
}

/// Replaces comments and the contents of strings by spaces. Everything else stays
/// at its byte position, so a match can be looked up in the original.
pub(super) fn blank_out(source: &str, language: SourceLanguage) -> String {
    let mut out = String::with_capacity(source.len());
    let mut rest = source;
    // `r"..."` is a string, but the `r` in `bar"..."` belongs to a word.
    let mut in_word = false;
    while let Some(c) = rest.chars().next() {
        let hidden = match language {
            SourceLanguage::Rust => rust_hidden(rest, in_word),
            SourceLanguage::Python => python_hidden(rest),
        };
        let length = hidden.unwrap_or(c.len_utf8());
        for c in rest[..length].chars() {
            if hidden.is_some() && c != '\n' {
                out.extend(std::iter::repeat_n(' ', c.len_utf8()));
            } else {
                out.push(c);
            }
        }
        in_word = hidden.is_none() && (c.is_alphanumeric() || c == '_');
        rest = &rest[length..];
    }
    out
}

/// The length of the comment, string or character literal `text` starts with.
fn rust_hidden(text: &str, in_word: bool) -> Option<usize> {
    if text.starts_with("//") {
        return Some(text.find('\n').unwrap_or(text.len()));
    }
    if text.starts_with("/*") {
        let mut depth = 0;
        let mut at = 0;
        while at < text.len() {
            let rest = &text[at..];
            if rest.starts_with("/*") {
                depth += 1;
                at += 2;
            } else if rest.starts_with("*/") {
                depth -= 1;
                at += 2;
                if depth == 0 {
                    return Some(at);
                }
            } else {
                at += rest.chars().next().map_or(1, char::len_utf8);
            }
        }
        return Some(text.len());
    }
    if let Some(after) = text.strip_prefix('\'') {
        // `'a'` and `'\n'` are characters, `'a` is a lifetime.
        let mut chars = after.char_indices();
        let (_, first) = chars.next()?;
        if first == '\\' {
            let (_, escaped) = chars.next()?;
            let from = 1 + escaped.len_utf8();
            return after[from..].find('\'').map(|end| 1 + from + end + 1);
        }
        return match chars.next() {
            Some((end, '\'')) => Some(1 + end + 1),
            _ => None,
        };
    }
    if text.starts_with('"') {
        return Some(quoted(text, "\""));
    }
    if in_word {
        return None;
    }
    let raw = ["r", "br", "cr"]
        .iter()
        .find_map(|prefix| text.strip_prefix(prefix))?;
    let hashes = raw.len() - raw.trim_start_matches('#').len();
    let body = raw[hashes..].strip_prefix('"')?;
    let end = format!("\"{}", "#".repeat(hashes));
    let closed = body.find(&end).map_or(body.len(), |at| at + end.len());
    Some(text.len() - body.len() + closed)
}

fn python_hidden(text: &str) -> Option<usize> {
    if text.starts_with('#') {
        return Some(text.find('\n').unwrap_or(text.len()));
    }
    ["\"\"\"", "'''", "\"", "'"]
        .iter()
        .find(|quote| text.starts_with(**quote))
        .map(|quote| quoted(text, quote))
}

/// The length of a string in which a backslash escapes the next character. In
/// Python that includes raw strings, as far as finding the end is concerned.
fn quoted(text: &str, quote: &str) -> usize {
    let mut at = quote.len();
    while at < text.len() {
        let rest = &text[at..];
        if rest.starts_with(quote) {
            return at + quote.len();
        }
        let mut chars = rest.chars();
        let c = chars.next().unwrap_or_default();
        at += c.len_utf8();
        if c == '\\' {
            at += chars.next().map_or(0, char::len_utf8);
        }
    }
    text.len()
}

/// Splits at every `separator` that is not inside brackets.
fn split(text: &str, separator: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    let mut previous = ' ';
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            // Not the arrow in `fn(u32) -> u32`.
            '>' if previous != '-' => depth -= 1,
            _ if c == separator && depth == 0 => {
                parts.push(&text[start..at]);
                start = at + c.len_utf8();
            }
            _ => {}
        }
        previous = c;
    }
    parts.push(&text[start..]);
    parts
}

/// The text inside the brackets `text` starts with, and what follows them.
fn bracketed(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut previous = ' ';
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            '>' if previous == '-' => {}
            ')' | ']' | '}' | '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&text[1..at], &text[at + 1..]));
                }
            }
            _ => {}
        }
        previous = c;
    }
    None
}

/// What it takes to call the function `name`, or why that is not possible.
/// `model` has the identifiers in the signature of its Lean model.
pub(super) fn signature(
    source: &str,
    language: SourceLanguage,
    name: &str,
    model: &[String],
) -> Result<Signature, String> {
    let blanked = blank_out(source, language);
    let definition = match language {
        SourceLanguage::Rust => &*RUST_FN,
        SourceLanguage::Python => &*PYTHON_DEF,
    };
    // A later `def` replaces an earlier one of the same name.
    let start = definition
        .captures_iter(&blanked)
        .filter(|found| &found[1] == name)
        .last()
        .and_then(|found| found.get(0))
        .ok_or("only plain functions at the top level of the file can be called")?
        .end();
    let mut rest = &blanked[start..];
    if rest.starts_with(['<', '[']) {
        let (generics, after) = bracketed(rest).ok_or("its signature is unusual")?;
        if !split(generics, ',')
            .iter()
            .all(|g| g.trim().starts_with('\''))
        {
            return Err("it is generic".to_string());
        }
        rest = after.trim_start();
    }
    let (parameters, after) = Some(rest)
        .filter(|rest| rest.starts_with('('))
        .and_then(bracketed)
        .ok_or("its signature is unusual")?;

    let types = model_types(model);
    let parameters = split(parameters, ',')
        .into_iter()
        // Nothing follows the last comma, and `/` only marks a position in Python.
        .filter(|parameter| !matches!(parameter.trim(), "" | "/"))
        .enumerate()
        .map(|(position, parameter)| match language {
            SourceLanguage::Rust => rust_parameter(parameter),
            SourceLanguage::Python => {
                // A quoted annotation is only visible in the original text.
                let at = parameter.as_ptr() as usize - blanked.as_ptr() as usize;
                let original = &source[at..at + parameter.len()];
                python_parameter(parameter, original, types.get(position).copied().flatten())
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    let result = after.split(['{', ';', '\n']).next().unwrap_or_default();
    Ok(Signature {
        parameters,
        signed_result: signed_result(result),
    })
}

fn tokens(text: &str) -> Vec<&str> {
    TOKEN.find_iter(text).map(|found| found.as_str()).collect()
}

/// A readable form of the text, for messages.
fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn rust_parameter(parameter: &str) -> Result<Parameter, String> {
    let supported = parameter
        .split_once(':')
        .filter(|(pattern, _)| matches!(tokens(pattern).as_slice(), [_] | ["mut", _]))
        .and_then(|(_, ty)| rust_type(&tokens(ty)));
    supported.ok_or_else(|| {
        format!(
            "no inputs can be generated for its parameter `{}`",
            one_line(parameter)
        )
    })
}

fn rust_type(tokens: &[&str]) -> Option<Parameter> {
    let (by_reference, tokens) = match tokens {
        ["&", "'", _, rest @ ..] | ["&", rest @ ..] => (true, rest),
        rest => (false, rest),
    };
    let ty = match tokens {
        ["[", item, "]"] if by_reference => Type::List(rust_scalar(item)?),
        ["Vec", "<", item, ">"] => Type::List(rust_scalar(item)?),
        [item] => Type::Scalar(rust_scalar(item)?),
        _ => return None,
    };
    Some(Parameter { ty, by_reference })
}

fn rust_scalar(name: &str) -> Option<Scalar> {
    if name == "bool" {
        return Some(Scalar::Bool);
    }
    let signed = name.starts_with('i');
    let bits = match name.strip_prefix(['i', 'u'])? {
        "8" => 8,
        "16" => 16,
        "32" => 32,
        "64" | "size" => 64,
        "128" => 128,
        _ => return None,
    };
    Some(Scalar::Fixed { signed, bits })
}

fn signed_result(result: &str) -> Option<bool> {
    let words = tokens(result);
    let scalars: Vec<_> = words.iter().filter_map(|word| rust_scalar(word)).collect();
    let mut signs = scalars.iter().filter_map(|scalar| match scalar {
        Scalar::Fixed { signed, .. } => Some(*signed),
        _ => None,
    });
    match signs.next() {
        Some(first) => signs.all(|other| other == first).then_some(first),
        // For `bool` it makes no difference; anything else may be an alias.
        None => (!scalars.is_empty()).then_some(false),
    }
}

fn python_parameter(
    parameter: &str,
    original: &str,
    in_model: Option<Type>,
) -> Result<Parameter, String> {
    // `name: annotation = default`, where a default may contain a `:` itself.
    let declared = split(parameter, '=')[0];
    let (name, annotation) = match declared.split_once(':') {
        Some((name, annotation)) if annotation.trim().is_empty() => {
            let quoted = &original[name.len() + 1..declared.len()];
            (name.trim(), quoted.split(['"', '\'']).nth(1))
        }
        Some((name, annotation)) => (name.trim(), Some(annotation)),
        None => (declared.trim(), None),
    };
    if name.starts_with('*') {
        return Err(format!("it takes `{name}`"));
    }
    let ty = match annotation {
        Some(annotation) => python_type(&tokens(annotation)),
        // The model was written for the types it declares; try those.
        None => in_model,
    };
    let ty = ty.ok_or_else(|| {
        let annotation = annotation.map_or(String::new(), |text| format!(": {}", one_line(text)));
        format!("no inputs can be generated for its parameter `{name}{annotation}`")
    })?;
    Ok(Parameter {
        ty,
        by_reference: false,
    })
}

fn python_type(mut tokens: &[&str]) -> Option<Type> {
    while let [_, ".", rest @ ..] = tokens {
        tokens = rest;
    }
    match tokens {
        ["list" | "List" | "Sequence" | "Iterable", "[", item, "]"] => {
            Some(Type::List(python_scalar(item)?))
        }
        [item] => Some(Type::Scalar(python_scalar(item)?)),
        _ => None,
    }
}

fn python_scalar(name: &str) -> Option<Scalar> {
    match name {
        "int" => Some(Scalar::Unbounded),
        "bool" => Some(Scalar::Bool),
        _ => None,
    }
}

/// The types of the model's parameters in order, for unannotated Python code.
/// `(xs : List Int) (a b : Int) : Int` arrives as `xs List Int a b Int Int`.
fn model_types(model: &[String]) -> Vec<Option<Type>> {
    let is_type = |word: &str| word.starts_with(char::is_uppercase);
    let scalar = |word: &str| match word {
        "Int" => Some(Scalar::Unbounded),
        "Bool" => Some(Scalar::Bool),
        _ => None,
    };
    let mut types = Vec::new();
    let mut words = model.iter().map(String::as_str).peekable();
    while words.peek().is_some() {
        let mut names = 0;
        while words.next_if(|word| !is_type(word)).is_some() {
            names += 1;
        }
        let mut words_of_type = Vec::new();
        while let Some(word) = words.next_if(|word| is_type(word)) {
            words_of_type.push(word);
        }
        // The last group also has the result type.
        let ty = match words_of_type.as_slice() {
            ["List" | "Array", item, ..] => scalar(item).map(Type::List),
            [item, ..] => scalar(item).map(Type::Scalar),
            [] => None,
        };
        types.extend(std::iter::repeat_n(ty, names));
    }
    types
}

/// The different integers written in the file, in order. Bugs tend to sit at the
/// numbers the code itself mentions.
pub(super) fn literals(source: &str, language: SourceLanguage) -> Vec<u128> {
    let blanked = blank_out(source, language);
    let mut found = Vec::new();
    for literal in LITERAL.captures_iter(&blanked) {
        let value = [(1, 16), (2, 2), (3, 8), (4, 10)]
            .into_iter()
            .find_map(|(group, radix)| Some((literal.get(group)?.as_str(), radix)))
            .and_then(|(digits, radix)| u128::from_str_radix(&digits.replace('_', ""), radix).ok());
        if let Some(value) = value {
            if !found.contains(&value) {
                found.push(value);
            }
        }
        if found.len() == MAX_LITERALS {
            break;
        }
    }
    found
}

/// Why a Rust file is not run, if it isn't. Running compiled code cannot be
/// restricted in a portable way, so files that could do more than compute are left
/// alone. Safe Rust reaches files, the network and other programs only through the
/// modules named here. This prevents accidents; it is not a sandbox.
pub(super) fn refusal(source: &str) -> Option<String> {
    let blanked = blank_out(source, SourceLanguage::Rust);
    let found = RUST_REFUSED.captures(&blanked)?;
    let (group, what) = (1..found.len()).find_map(|group| Some((group, found.get(group)?)))?;
    let what = one_line(what.as_str());
    Some(match group {
        1 => format!("the file contains `{what}`"),
        2 => format!("the file contains `{what}!`"),
        3 => format!("the file needs another one (`{what};`)"),
        _ => format!("the file uses the module `{what}`"),
    })
}

#[cfg(test)]
mod tests {
    use super::SourceLanguage::{Python, Rust};
    use super::*;

    const U32: Scalar = Scalar::Fixed {
        signed: false,
        bits: 32,
    };

    fn types(source: &str, language: SourceLanguage, name: &str) -> Result<Vec<Type>, String> {
        signature(source, language, name, &[])
            .map(|found| found.parameters.iter().map(|p| p.ty).collect())
    }

    #[test]
    fn comments_and_strings_are_blanked_in_place() {
        let rust =
            "a // é fn b\n/* x /* y */ z */ c \"\\\" d\" r#\"e\" \"#f 'g' '\\'' &'h bar\"i\"";
        let blanked = blank_out(rust, Rust);
        assert_eq!(blanked.len(), rust.len());
        assert_eq!(
            blanked.split_whitespace().collect::<Vec<_>>(),
            ["a", "c", "f", "&'h", "bar"]
        );
        assert_eq!(blanked.find("&'h"), rust.find("&'h"));

        let python = "a # it's\nb = '''x\n\"def y'''; c = \"\\\"#\" + d";
        let blanked = blank_out(python, Python);
        assert_eq!(blanked.len(), python.len());
        assert_eq!(
            blanked.split_whitespace().collect::<Vec<_>>(),
            ["a", "b", "=", ";", "c", "=", "+", "d"]
        );
        assert_eq!(blanked.lines().count(), python.lines().count());
    }

    #[test]
    fn reads_rust_signatures() {
        let source = r#"
// fn total(x: String)
pub(crate) const fn total<'a>(
    xs: &'a [u32], // the values, in order
    mut limit: i64,
) -> Option<i64> { None }
impl Cart { fn method(&self, x: u32) -> u32 { x } }
fn generic<T: Copy>(x: T) -> T { x }
fn text(x: u8, name: &str) {}
fn change(xs: &mut Vec<u8>) {}
fn pair((a, b): (u32, u32)) -> u32 { a + b }
fn callback(f: fn(u32, u32) -> u32, x: u32) -> u32 { f(x, x) }
fn owned(xs: Vec<bool>, x: &u8) -> u128 { 1 }
"#;
        let total = signature(source, Rust, "total", &[]).unwrap();
        assert_eq!(
            total.parameters,
            [
                Parameter {
                    ty: Type::List(U32),
                    by_reference: true
                },
                Parameter {
                    ty: Type::Scalar(Scalar::Fixed {
                        signed: true,
                        bits: 64
                    }),
                    by_reference: false
                },
            ]
        );
        assert_eq!(total.signed_result, Some(true));
        let owned = signature(source, Rust, "owned", &[]).unwrap();
        assert_eq!(owned.parameters[0].ty, Type::List(Scalar::Bool));
        assert_eq!(owned.signed_result, Some(false));

        let reason = |name| types(source, Rust, name).unwrap_err();
        assert!(reason("method").contains("top level"));
        assert_eq!(reason("generic"), "it is generic");
        assert!(reason("text").ends_with("`name: &str`"));
        assert!(reason("change").ends_with("`xs: &mut Vec<u8>`"));
        assert!(reason("pair").ends_with("`(a, b): (u32, u32)`"));
        assert!(reason("callback").ends_with("`f: fn(u32, u32) -> u32`"));
    }

    #[test]
    fn reads_python_signatures() {
        let source = r#"
def apply(
    price: int,  # in cents, not str
    flags: "list[bool]" = [],
    *,
    rate=1,
) -> int: ...
def first(xs: typing.Sequence[int], strict: bool = f(a=1, b=2), /) -> int: ...
def last(
    a: int,  # the count
    b: "list[bool]",  # one per item
    /,
    c,  # not a word: about it
): ...
def one(xs, k, ys): ...
def many(*args, **options): ...
def ratio(x: float): ...
class Cart:
    def method(self, x: int): ...
"#;
        assert_eq!(
            types(source, Python, "first").unwrap(),
            [Type::List(Scalar::Unbounded), Type::Scalar(Scalar::Bool)]
        );
        let with_model = |name, model: &str| -> Vec<Type> {
            let model: Vec<_> = model.split(' ').map(str::to_string).collect();
            let found = signature(source, Python, name, &model).unwrap();
            found.parameters.iter().map(|p| p.ty).collect()
        };
        assert_eq!(
            with_model("one", "xs List Int k Int ys Array Bool Int"),
            [
                Type::List(Scalar::Unbounded),
                Type::Scalar(Scalar::Unbounded),
                Type::List(Scalar::Bool)
            ]
        );
        assert_eq!(
            with_model("last", "a Int b List Bool c Int Int"),
            [
                Type::Scalar(Scalar::Unbounded),
                Type::List(Scalar::Bool),
                Type::Scalar(Scalar::Unbounded)
            ]
        );

        let reason = |name| types(source, Python, name).unwrap_err();
        assert_eq!(reason("apply"), "it takes `*`");
        assert_eq!(reason("many"), "it takes `*args`");
        assert!(reason("one").ends_with("`xs`"));
        assert!(reason("last").ends_with("`c`"));
        assert!(reason("ratio").ends_with("`x: float`"));
        assert!(reason("method").contains("top level"));
    }

    #[test]
    fn finds_the_numbers_in_the_code() {
        let source =
            "const MAX: u32 = 10_000u32; // 77\nx1 + 0xFF_u8 as u32 + 0b101 + 10_000 + 0.5";
        assert_eq!(literals(source, Rust), [10_000, 255, 5, 0]);
    }

    #[test]
    fn refuses_rust_code_that_can_do_more_than_compute() {
        for source in [
            "use std::fs;",
            "use std::{collections::HashMap, fs as files};",
            "fn f() { std::process::exit(1) }",
            "fn f() { unsafe { g() } }",
            "extern \"C\" { fn abs(x: i32) -> i32; }",
            "const X: &str = include_str!(\"x\");",
            "mod helper;",
        ] {
            assert!(refusal(source).is_some(), "{source}");
        }
        for source in [
            "fn f(gross: u32, tax: u32) -> u32 { let net = gross - tax; net }",
            "// unsafe, std::fs::write\nfn f() -> &'static str { \"unsafe fs::\" }",
            "use std::collections::HashMap;\nmod inner { pub fn f() {} }",
        ] {
            assert_eq!(refusal(source), None, "{source}");
        }
    }
}
