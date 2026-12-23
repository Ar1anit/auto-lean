//! A small reader for TypeScript and JavaScript files.
//!
//! In a real project, a calculation sits next to decorators, classes and imports that
//! only work inside that project. So the file is not run as a whole: [`Module::slice`]
//! cuts out the functions under test and what they need from the same file.
//!
//! This is not a parser. It knows just enough of the syntax to tell where a statement
//! at the top level begins, what it declares and which names occur in it. Code that it
//! misreads does not run, and is then reported as "not compared".

use std::collections::{BTreeSet, HashSet};
use std::ops::Range;
use std::sync::LazyLock;

use regex::Regex;

use super::list::{Calculation, line_of};

static NUMBER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:0[xXbBoO][0-9a-fA-F_]+|(?:[0-9][0-9_]*(?:\.[0-9_]*)?|\.[0-9][0-9_]*)(?:[eE][+-]?[0-9]+)?)n?",
    )
    .expect("valid regex")
});

/// Symbols that must not be taken apart. None of them starts with `>`, because each `>`
/// in `Map<string, Array<number>>` closes a list of its own.
const LONG_SYMBOLS: &[&str] = &[
    "...", "===", "!==", "**=", "??=", "&&=", "||=", "=>", "==", "!=", "<=", "**", "??", "?.",
    "&&", "||", "++", "--", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=",
];
/// Words that start a declaration.
const DECLARING: &[&str] = &[
    "import",
    "export",
    "const",
    "let",
    "var",
    "function",
    "async",
    "class",
    "abstract",
    "interface",
    "type",
    "enum",
    "declare",
    "namespace",
];
/// Words after which a statement goes on, even if the line ends.
const UNFINISHED: &[&str] = &[
    "export",
    "import",
    "const",
    "let",
    "var",
    "function",
    "class",
    "interface",
    "enum",
    "namespace",
    "new",
    "typeof",
    "keyof",
    "default",
    "async",
    "abstract",
    "declare",
    "extends",
    "implements",
    "readonly",
    "as",
    "satisfies",
    "in",
    "of",
    "instanceof",
    "void",
    "delete",
    "await",
    "throw",
    "case",
    "else",
    "do",
    "infer",
    "is",
];
/// Words that continue the statement of the previous line.
const CONTINUING: &[&str] = &[
    "extends",
    "implements",
    "as",
    "satisfies",
    "in",
    "of",
    "instanceof",
    "is",
    "from",
    "else",
    "catch",
    "finally",
];
/// Words after which a `/` starts a regular expression.
const BEFORE_REGEX: &[&str] = &["return", "typeof", "case", "in", "of", "void", "delete"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Word,
    Number,
    /// A string, a regular expression, or a part of a template: `` `a${ ``, `}b${`, `` }c` ``.
    Text,
    Symbol,
}

#[derive(Debug, Clone, Copy)]
struct Token<'a> {
    kind: Kind,
    text: &'a str,
    /// Byte position in the source.
    start: usize,
    /// Whether it is the first one on its line.
    new_line: bool,
}

impl Token<'_> {
    fn is(&self, text: &str) -> bool {
        self.text == text && self.kind != Kind::Text
    }

    fn end(&self) -> usize {
        self.start + self.text.len()
    }

    /// How the token changes the number of open brackets, before and after itself.
    fn brackets(&self) -> (usize, usize) {
        match (self.kind, self.text) {
            (Kind::Symbol, "(" | "[" | "{") => (0, 1),
            (Kind::Symbol, ")" | "]" | "}") => (1, 0),
            (Kind::Text, text) => (
                usize::from(text.starts_with('}')),
                usize::from(text.ends_with("${")),
            ),
            _ => (0, 0),
        }
    }
}

/// Turns settings with comments and superfluous commas into plain JSON.
pub(super) fn without_comments(source: &str) -> String {
    let tokens = tokenize(source);
    let mut text = String::new();
    for (at, token) in tokens.iter().enumerate() {
        let next = tokens.get(at + 1);
        let is_last = next.is_some_and(|next| next.is("}") || next.is("]"));
        if !(token.is(",") && is_last) {
            text.push_str(token.text);
        }
    }
    text
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '$'
}

fn tokenize(source: &str) -> Vec<Token<'_>> {
    let mut tokens: Vec<Token<'_>> = Vec::new();
    // For every open `{`, whether it is the one of a `${` in a template.
    let mut braces = Vec::new();
    let mut new_line = true;
    let mut at = 0;
    while let Some(c) = source[at..].chars().next() {
        let rest = &source[at..];
        let skipped = if c.is_whitespace() || c == '\u{feff}' {
            c.len_utf8()
        } else if rest.starts_with("//") || (at == 0 && rest.starts_with("#!")) {
            rest.find('\n').unwrap_or(rest.len())
        } else if rest.starts_with("/*") {
            rest.find("*/").map_or(rest.len(), |end| end + 2)
        } else {
            0
        };
        if skipped > 0 {
            new_line |= rest[..skipped].contains('\n');
            at += skipped;
            continue;
        }

        let in_template = c == '}' && braces.pop() == Some(true);
        let (kind, length) = if in_template || c == '`' {
            let length = 1 + template_part(&rest[1..]);
            if rest[..length].ends_with("${") {
                braces.push(true);
            }
            (Kind::Text, length)
        } else if let Some(length) = quoted(rest).or_else(|| regex(rest, tokens.last())) {
            (Kind::Text, length)
        } else if let Some(number) = NUMBER.find(rest) {
            (Kind::Number, number.end())
        } else if is_word_char(c) {
            let end = rest.find(|c| !is_word_char(c));
            (Kind::Word, end.unwrap_or(rest.len()))
        } else {
            if c == '{' {
                braces.push(false);
            }
            let long = LONG_SYMBOLS.iter().find(|long| rest.starts_with(**long));
            (Kind::Symbol, long.map_or(c.len_utf8(), |long| long.len()))
        };
        tokens.push(Token {
            kind,
            text: &rest[..length],
            start: at,
            new_line,
        });
        new_line = false;
        at += length;
    }
    tokens
}

/// The length of the text up to and including `${` or the closing backtick.
fn template_part(text: &str) -> usize {
    let mut chars = text.char_indices();
    while let Some((at, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '`' => return at + 1,
            '$' if text[at + 1..].starts_with('{') => return at + 2,
            _ => {}
        }
    }
    text.len()
}

/// The length of the string that `text` starts with. An apostrophe in the text of a JSX
/// element is not closed on its line, and does not start a string.
fn quoted(text: &str) -> Option<usize> {
    let quote = text.chars().next().filter(|c| matches!(c, '\'' | '"'))?;
    let mut chars = text.char_indices().skip(1);
    while let Some((at, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '\n' => return None,
            _ if c == quote => return Some(at + 1),
            _ => {}
        }
    }
    None
}

/// The length of the regular expression that `text` starts with, unless the `/` is a
/// division or belongs to a tag such as `</p>`.
fn regex(text: &str, previous: Option<&Token<'_>>) -> Option<usize> {
    if !text.starts_with('/') {
        return None;
    }
    let after_value = previous.is_some_and(|token| match token.kind {
        Kind::Word => !BEFORE_REGEX.contains(&token.text),
        Kind::Number | Kind::Text => true,
        Kind::Symbol => matches!(token.text, ")" | "]" | "}" | "<"),
    });
    if after_value {
        return None;
    }
    let mut in_class = false;
    let mut chars = text.char_indices().skip(1);
    while let Some((at, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '\n' => return None,
            '[' => in_class = true,
            ']' => in_class = false,
            '/' if !in_class => {
                let flags = text[at + 1..].find(|c: char| !c.is_ascii_alphabetic());
                return Some(flags.map_or(text.len(), |length| at + 1 + length));
            }
            _ => {}
        }
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Declares {
    Function,
    Constant,
    /// `let` or `var`
    Variable,
    /// A class, an enum or a namespace.
    Class,
    /// Something that is gone once the types are removed.
    Type,
    Import,
    Nothing,
}

#[derive(Debug, Clone)]
struct Statement<'a> {
    declares: Declares,
    names: Vec<&'a str>,
    /// Its tokens, without a leading `export`.
    tokens: Range<usize>,
}

/// What the type of a parameter says, as far as it matters for the comparison.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Ty {
    Number,
    Boolean,
    Text,
    Date,
    Null,
    Undefined,
    /// One of these numbers or strings, the strings in double quotes.
    Choice(Vec<String>),
    List(Box<Ty>),
    Union(Vec<Ty>),
    /// An object with these fields.
    Object(Vec<(String, Ty)>),
    /// A type from another file, for example.
    Other,
}

impl Ty {
    /// Whether the file says enough about it to generate values.
    fn is_known(&self) -> bool {
        match self {
            Ty::Number | Ty::Date | Ty::Boolean | Ty::Text | Ty::Null | Ty::Undefined => true,
            Ty::Choice(_) => true,
            Ty::Other => false,
            Ty::List(item) => item.is_known(),
            Ty::Union(members) => members.iter().all(Ty::is_known),
            // The function does not have to use all of the fields.
            Ty::Object(fields) => fields.iter().any(|(_, ty)| ty.is_known()),
        }
    }

    /// Whether a number or a date is in it, or could be.
    fn has_number(&self) -> bool {
        match self {
            Ty::Number | Ty::Date | Ty::Other => true,
            Ty::Boolean | Ty::Text | Ty::Null | Ty::Undefined => false,
            Ty::Choice(values) => !values.iter().any(|value| value.starts_with('"')),
            Ty::List(item) => item.has_number(),
            Ty::Union(members) => members.iter().any(Ty::has_number),
            Ty::Object(fields) => fields.iter().any(|(_, ty)| ty.has_number()),
        }
    }

    /// A number or string as it is written in the source.
    fn literal(text: &str) -> Ty {
        let inner = text.strip_prefix(['\'', '"']);
        if let Some(inner) = inner.and_then(|inner| inner.strip_suffix(['\'', '"'])) {
            return Ty::Choice(vec![serde_json::Value::from(inner).to_string()]);
        }
        let number = text.replace('_', "").parse::<f64>();
        number.map_or(Ty::Other, |number| Ty::Choice(vec![number.to_string()]))
    }

    /// The type of a value that is one or the other.
    pub fn or(self, other: Ty) -> Ty {
        /// Whether it is about strings or about numbers.
        fn kind(ty: &Ty) -> Option<bool> {
            match ty {
                Ty::Text => Some(true),
                Ty::Number => Some(false),
                Ty::Choice(values) => Some(values.iter().any(|value| value.starts_with('"'))),
                _ => None,
            }
        }
        let mut members: Vec<Ty> = Vec::new();
        for ty in [self, other] {
            let new = match ty {
                Ty::Union(members) => members,
                ty => vec![ty],
            };
            for ty in new {
                let is_same = |known: &Ty| kind(known).is_some() && kind(known) == kind(&ty);
                let at = members
                    .iter()
                    .position(|known| is_same(known) || *known == ty);
                match (at.map(|at| &mut members[at]), ty) {
                    (Some(Ty::Choice(known)), Ty::Choice(more)) => {
                        let more = more.into_iter().filter(|value| !known.contains(value));
                        let more: Vec<_> = more.collect();
                        known.extend(more);
                    }
                    (Some(known), ty) => {
                        if matches!(known, Ty::Choice(_)) {
                            *known = ty;
                        }
                    }
                    (None, ty) => members.push(ty),
                }
            }
        }
        match members.len() {
            1 => members.remove(0),
            _ => Ty::Union(members),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Parameter {
    /// As it is written, on one line.
    pub text: String,
    pub ty: Ty,
    /// `x?: number`
    pub optional: bool,
    /// `x = 0`
    pub has_default: bool,
}

/// A name that an `import` makes available.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Import<'a> {
    /// What it is called in this file.
    pub local: &'a str,
    /// What it is called where it comes from: `default` for the main thing, and `*` for
    /// everything there is.
    pub name: &'a str,
    /// The file or package.
    pub from: &'a str,
    /// The whole statement, as positions in the source.
    pub statement: Range<usize>,
}

/// Where something is that a file exports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Exported<'a> {
    /// In the file itself, under this name.
    Here(&'a str),
    /// In another file, under this name.
    There(&'a str, &'a str),
    /// In one of these files, under the same name, or nowhere.
    Perhaps(Vec<&'a str>),
}

/// What a statement is that declares a name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Declared {
    Type,
    /// Both a value and a type.
    Enum,
    Value,
}

/// A function at the top level of the file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Function<'a> {
    pub name: &'a str,
    /// Its parameters, or why it cannot be called.
    pub parameters: Result<Vec<Parameter>, String>,
}

/// A file, split into its top-level statements.
#[derive(Debug)]
pub(super) struct Module<'a> {
    source: &'a str,
    tokens: Vec<Token<'a>>,
    statements: Vec<Statement<'a>>,
}

impl<'a> Module<'a> {
    pub fn read(source: &'a str) -> Self {
        let tokens = tokenize(source);
        let statements = split_statements(&tokens)
            .into_iter()
            .map(|range| read_statement(&tokens, range))
            .collect();
        Self {
            source,
            tokens,
            statements,
        }
    }

    /// The functions that can be called by name, including `const f = (x) => ...`. Of
    /// overloads, only the one with a body counts.
    pub fn functions(&self) -> Vec<Function<'a>> {
        let functions = self.declared_functions();
        functions.map(|(function, _)| function).collect()
    }

    /// The functions with the tokens of their statements.
    fn declared_functions(&self) -> impl Iterator<Item = (Function<'a>, &[Token<'a>])> {
        self.statements.iter().filter_map(|statement| {
            let tokens = &self.tokens[statement.tokens.clone()];
            let (&name, from) = match (statement.declares, statement.names.as_slice()) {
                (Declares::Function, [name]) => {
                    let has_body = tokens.iter().rfind(|token| !token.is(";"))?.is("}");
                    (name, has_body.then_some(0)?)
                }
                (Declares::Constant, [name]) => (name, find(tokens, "=")? + 1),
                _ => return None,
            };
            let function = Function {
                name,
                parameters: self.parameters(&tokens[from..])?,
            };
            Some((function, tokens))
        })
    }

    /// The functions that calculate something from numbers or dates, and do so right away.
    pub fn calculations(&self) -> Vec<Calculation> {
        let mut found = Vec::new();
        for (function, tokens) in self.declared_functions() {
            let body = body(tokens);
            let (parameters, written) = match &function.parameters {
                Ok(parameters) => {
                    let texts = parameters.iter().map(|parameter| parameter.text.as_str());
                    (parameters.as_slice(), texts.collect::<Vec<_>>().join(", "))
                }
                // Such as an asynchronous function, which waits for something.
                Err(_) => continue,
            };
            let has_number = |parameter: &Parameter| parameter.ty.has_number();
            if parameters.iter().any(has_number) && calculates(body) {
                found.push(Calculation {
                    name: function.name.to_string(),
                    line: line_of(self.source, tokens[0].start),
                    parameters: written,
                    obstacle: self.obstacle(function.name, parameters, body),
                });
            }
        }
        found
    }

    /// What could keep a function from being compared with a model, as far as its text
    /// tells.
    fn obstacle(
        &self,
        function: &str,
        parameters: &[Parameter],
        body: &[Token<'_>],
    ) -> Option<String> {
        let included = match self.needed(&[function], false) {
            Ok((included, _)) => included,
            Err(reason) => return Some(reason),
        };
        if asks_for_the_time(body) {
            return Some("it asks for the current time".to_string());
        }
        let mut missing: Vec<(&str, Vec<String>)> = Vec::new();
        for index in included {
            let range = self.statements[index].tokens.clone();
            for at in range.filter(|&at| self.is_value(at)) {
                let name = self.tokens[at].text;
                let Some(origin) = self.origin(name) else {
                    continue;
                };
                let name = format!("`{name}`");
                match missing.iter_mut().find(|(from, _)| *from == origin) {
                    Some((_, names)) if names.contains(&name) => {}
                    Some((_, names)) => names.push(name),
                    None => missing.push((origin, vec![name])),
                }
            }
        }
        if !missing.is_empty() {
            let missing = missing.iter();
            let missing = missing.map(|(from, names)| format!("{} from {from}", names.join(", ")));
            let missing: Vec<_> = missing.collect();
            return Some(format!("it needs {}", missing.join(" and ")));
        }
        // JavaScript does not say what a parameter is, and here TypeScript says that it can be
        // anything.
        let says_nothing = |parameter: &&Parameter| {
            let (_, ty) = parameter.text.rsplit_once(':').unwrap_or(("", "any"));
            matches!(ty.trim(), "any" | "unknown")
        };
        let unknown = parameters
            .iter()
            .find(|parameter| !parameter.ty.is_known() && !says_nothing(parameter))?;
        Some(format!(
            "the file does not define the type of `{}`",
            unknown.text
        ))
    }

    /// Whether the name at this position is used while the code runs, not only as a
    /// type. By convention, types are written `LikeThis`, and constants and functions are not.
    fn is_value(&self, at: usize) -> bool {
        let next = self.tokens.get(at + 1);
        let is_next = |symbols: &[&str]| {
            next.is_some_and(|next| symbols.iter().any(|symbol| next.is(symbol)))
        };
        let previous = at.checked_sub(1).map(|at| &self.tokens[at]);
        let is_previous = |symbols: &[&str]| {
            previous.is_some_and(|previous| symbols.iter().any(|symbol| previous.is(symbol)))
        };
        let name = self.tokens[at].text;
        let like_a_type = name.starts_with(char::is_uppercase) && name.contains(char::is_lowercase);
        self.tokens[at].kind == Kind::Word
            && !is_previous(&[".", "?."])
            && (!like_a_type || is_next(&[".", "(", "?."]) || is_previous(&["new", "instanceof"]))
    }

    /// The statements that declare the functions and everything they refer to, in the
    /// order of the file. Only those that are needed to run them, unless they are
    /// `for_reading`: then types and imports are included.
    pub fn slice(&self, functions: &[&str], for_reading: bool) -> Result<String, String> {
        let (included, _) = self.needed(functions, for_reading)?;
        let texts = included.into_iter().map(|index| {
            let statement = &self.statements[index];
            let tokens = &self.tokens[statement.tokens.clone()];
            let text = &self.source[tokens[0].start..tokens[tokens.len() - 1].end()];
            let object = self.as_object(statement).filter(|_| !for_reading);
            object.unwrap_or_else(|| text.to_string())
        });
        Ok(texts.collect::<Vec<_>>().join("\n\n"))
    }

    /// The statements that [`Self::slice`] is made of, and all names in them.
    #[allow(clippy::type_complexity)]
    fn needed<'n>(
        &'n self,
        functions: &[&'n str],
        for_reading: bool,
    ) -> Result<(BTreeSet<usize>, HashSet<&'n str>), String> {
        let mut included = BTreeSet::new();
        let mut wanted: Vec<&str> = functions.to_vec();
        let mut known: HashSet<&str> = functions.iter().copied().collect();
        while let Some(name) = wanted.pop() {
            for (index, statement) in self.statements.iter().enumerate() {
                let relevant = match statement.declares {
                    Declares::Type | Declares::Import if !for_reading => false,
                    Declares::Nothing => self.changes(statement, name),
                    _ => statement.names.contains(&name),
                };
                if !relevant || !included.insert(index) {
                    continue;
                }
                if statement.declares == Declares::Variable && !for_reading {
                    return Err(format!("it uses the variable `{name}`, which can change"));
                }
                if statement.declares != Declares::Import {
                    let new = self.references(statement);
                    wanted.extend(new.filter(|reference| known.insert(reference)));
                }
            }
        }
        Ok((included, known))
    }

    /// What these functions need from other files, for their types as well.
    pub fn imports(&self, functions: &[&str]) -> Vec<Import<'a>> {
        let Ok((included, known)) = self.needed(functions, true) else {
            return Vec::new();
        };
        let statements = included.into_iter().map(|index| &self.statements[index]);
        let imports = statements.filter(|statement| statement.declares == Declares::Import);
        let imports = imports.flat_map(|statement| self.bindings(statement));
        imports
            .filter(|import| known.contains(import.local))
            .collect()
    }

    /// Reads `import a, { b as c, type d } from 'e'` and `import * as f from 'g'`.
    fn bindings(&self, statement: &Statement<'a>) -> Vec<Import<'a>> {
        let tokens = &self.tokens[statement.tokens.clone()];
        let range = tokens[0].start..tokens[tokens.len() - 1].end();
        let Some(at) = tokens.iter().rposition(|token| token.kind == Kind::Text) else {
            return Vec::new();
        };
        let from = tokens[at].text.trim_matches(['\'', '"']);
        let mut found = Vec::new();
        let mut add = |name, local| {
            found.push(Import {
                local,
                name,
                from,
                statement: range.clone(),
            });
        };
        let mut rest = &tokens[1..at];
        if rest.first().is_some_and(|first| first.is("type"))
            && rest
                .get(1)
                .is_some_and(|next| !next.is("from") && !next.is(","))
        {
            rest = &rest[1..];
        }
        if let Some(main) = rest.first().filter(|first| first.kind == Kind::Word) {
            add("default", main.text);
        }
        if let Some(star) = rest.iter().position(|token| token.is("*")) {
            if let Some(name) = rest.get(star + 2) {
                add("*", name.text);
            }
        }
        for (name, local) in names_in_braces(rest) {
            add(name, local);
        }
        found
    }

    /// Where `name` is that another file imports from this one.
    pub fn exported(&self, name: &str) -> Exported<'a> {
        let before = |statement: &Statement<'_>| {
            let previous = statement.tokens.start.checked_sub(1);
            previous.map_or("", |at| self.tokens[at].text)
        };
        let mut everything = Vec::new();
        for statement in &self.statements {
            let tokens = &self.tokens[statement.tokens.clone()];
            let from = tokens.iter().rfind(|token| token.kind == Kind::Text);
            let from = from.map(|token| token.text.trim_matches(['\'', '"']));
            match (before(statement), statement.declares) {
                ("default", _) if name == "default" => {
                    let is_name = tokens.len() <= 2 && tokens[0].kind == Kind::Word;
                    let own = statement.names.first().copied();
                    if let Some(own) = own.or(is_name.then_some(tokens[0].text)) {
                        return Exported::Here(own);
                    }
                }
                ("export", Declares::Nothing) if tokens[0].is("*") => {
                    if tokens.get(1).is_some_and(|next| next.is("from")) {
                        everything.extend(from);
                    }
                }
                ("export", Declares::Nothing) if tokens[0].is("{") => {
                    let mut names = names_in_braces(tokens).into_iter();
                    if let Some((original, _)) = names.find(|(_, other)| *other == name) {
                        let after = closing(tokens).map(|end| &tokens[end + 1..]);
                        let is_there = after.and_then(<[_]>::first);
                        return match (is_there.is_some_and(|next| next.is("from")), from) {
                            (true, Some(from)) => Exported::There(original, from),
                            _ => Exported::Here(original),
                        };
                    }
                }
                _ => {}
            }
        }
        let own = self.statements.iter().filter(|statement| {
            statement.declares != Declares::Import && statement.declares != Declares::Nothing
        });
        let mut own = own.flat_map(|statement| &statement.names);
        match own.find(|own| **own == name) {
            Some(own) => Exported::Here(own),
            None => Exported::Perhaps(everything),
        }
    }

    /// Where a name comes from that this file only imports itself.
    pub fn imported(&self, name: &str) -> Option<Import<'a>> {
        let imports = self.statements.iter();
        let imports = imports.filter(|statement| statement.declares == Declares::Import);
        let mut imports = imports.flat_map(|statement| self.bindings(statement));
        imports.find(|import| import.local == name)
    }

    /// What the statement is that declares `name`.
    pub fn declared(&self, name: &str) -> Option<Declared> {
        let mut statements = self.statements.iter().filter(|statement| {
            statement.declares != Declares::Import && statement.names.contains(&name)
        });
        let statement = statements.next()?;
        Some(match statement.declares {
            Declares::Type => Declared::Type,
            _ if self.members(statement).is_some() => Declared::Enum,
            _ => Declared::Value,
        })
    }

    /// What the code uses of everything that is imported as `name`: `a` in `name.a`.
    pub fn members_of(&self, name: &str) -> Vec<&'a str> {
        let mut found = Vec::new();
        for around in self.tokens.windows(3) {
            if around[0].is(name) && around[1].is(".") && !found.contains(&around[2].text) {
                found.push(around[2].text);
            }
        }
        found
    }

    /// Whether everything that `name` needs is in this file.
    pub fn is_complete(&self, name: &str) -> bool {
        let Ok((included, _)) = self.needed(&[name], false) else {
            return false;
        };
        let mut ranges = included
            .into_iter()
            .map(|index| self.statements[index].tokens.clone());
        !ranges.any(|mut range| {
            range.any(|at| self.is_value(at) && self.origin(self.tokens[at].text).is_some())
        })
    }

    /// The names that this file declares or imports.
    pub fn names(&self) -> impl Iterator<Item = &'a str> {
        self.statements
            .iter()
            .flat_map(|statement| statement.names.iter().copied())
    }

    /// The type `name` with all others that it is made of, each with its name.
    pub fn types_for(&self, name: &str) -> Vec<(&'a str, String)> {
        let Ok((included, _)) = self.needed(&[name], true) else {
            return Vec::new();
        };
        let statements = included.into_iter().map(|index| &self.statements[index]);
        let types = statements.filter_map(|statement| {
            let name = *statement.names.first()?;
            let tokens = &self.tokens[statement.tokens.clone()];
            let text = &self.source[tokens[0].start..tokens[tokens.len() - 1].end()];
            match self.members(statement) {
                Some(members) => {
                    let values: Vec<_> = members.into_iter().map(|(_, value)| value).collect();
                    Some((name, format!("type {name} = {};", values.join(" | "))))
                }
                None if statement.declares == Declares::Type => Some((name, text.to_string())),
                None => None,
            }
        });
        types.collect()
    }

    /// The names and values of an `enum`, as they would be written. `None` if one of the
    /// values has to be calculated.
    fn members(&self, statement: &Statement<'a>) -> Option<Vec<(&'a str, String)>> {
        let tokens = &self.tokens[statement.tokens.clone()];
        let keyword = tokens.iter().take(2).position(|token| token.is("enum"))?;
        let body = tokens.get(keyword + 2..)?;
        let end = closing(body)?;
        let mut next = Some(0);
        let members = split(&body[1..end], ",").into_iter();
        let members = members.filter(|member| !member.is_empty()).map(|member| {
            let value = match member {
                [_] => next?.to_string(),
                [_, equals, minus, value] if equals.is("=") && minus.is("-") => {
                    format!("-{}", value.text)
                }
                [_, equals, value] if equals.is("=") => value.text.to_string(),
                _ => return None,
            };
            let whole = value.parse::<i64>().ok();
            if whole.is_none() && !value.starts_with(['\'', '"']) {
                return None;
            }
            next = whole.map(|value| value + 1);
            Some((member[0].text.trim_matches(['\'', '"']), value))
        });
        members.collect()
    }

    /// An `enum` as the object that it is in JavaScript. Node.js only takes types away.
    fn as_object(&self, statement: &Statement<'a>) -> Option<String> {
        let members = self.members(statement)?.into_iter();
        let fields = members.map(|(name, value)| match value.starts_with(['\'', '"']) {
            true => format!("'{name}': {value}"),
            false => format!("'{name}': {value}, '{value}': '{name}'"),
        });
        let fields: Vec<_> = fields.collect();
        Some(format!(
            "const {} = {{ {} }};",
            statement.names.first()?,
            fields.join(", ")
        ))
    }

    /// The file or package `name` is imported from.
    pub fn origin(&self, name: &str) -> Option<&'a str> {
        let import = self.statements.iter().find(|statement| {
            statement.declares == Declares::Import && statement.names.contains(&name)
        })?;
        let mut tokens = self.tokens[import.tokens.clone()].iter();
        tokens
            .find(|token| token.kind == Kind::Text)
            .map(|token| token.text)
    }

    /// The strings in the file, without their quotes and without the names of other files.
    pub fn strings(&self) -> impl Iterator<Item = &'a str> {
        let statements = self.statements.iter();
        let statements = statements.filter(|statement| statement.declares != Declares::Import);
        let texts = statements.flat_map(|statement| &self.tokens[statement.tokens.clone()]);
        let texts = texts.filter(|token| token.kind == Kind::Text);
        texts.filter_map(|token| {
            let quote = ['"', '\'', '`']
                .into_iter()
                .find(|q| token.text.starts_with(*q))?;
            let inner = token.text[1..].strip_suffix(quote)?;
            (!inner.contains('\\')).then_some(inner)
        })
    }

    /// The regular expressions in the file, without the slashes around them.
    pub fn patterns(&self) -> impl Iterator<Item = &'a str> {
        let tokens = self.tokens.iter().filter(|token| token.kind == Kind::Text);
        let patterns = tokens.filter_map(|token| token.text.strip_prefix('/')?.rsplit_once('/'));
        patterns.map(|(pattern, _)| pattern)
    }

    /// Whether the code deals with dates.
    pub fn has_dates(&self) -> bool {
        let is_date = |token: &Token<'_>| token.is("Date") || token.is("Intl");
        self.tokens.iter().any(is_date)
    }

    /// The numbers in the file as they are written, a product such as `60 * 60 * 1000`
    /// as one list.
    pub fn numbers(&self) -> Vec<Vec<&'a str>> {
        let mut found: Vec<Vec<&str>> = Vec::new();
        for (index, token) in self.tokens.iter().enumerate() {
            if token.kind != Kind::Number {
                continue;
            }
            let continues = index >= 2
                && self.tokens[index - 1].is("*")
                && self.tokens[index - 2].kind == Kind::Number;
            match found.last_mut() {
                Some(product) if continues => product.push(token.text),
                _ => found.push(vec![token.text]),
            }
        }
        found
    }

    /// Whether a statement that declares nothing may give `name` another value or content,
    /// such as `RATES.push(7)` or `for (const more of MORE) RATES.push(more)`. A function is
    /// often handed over to something else, as in `register(rate)`, which does not change it.
    fn changes(&self, statement: &Statement<'_>, name: &str) -> bool {
        let previous = statement
            .tokens
            .start
            .checked_sub(1)
            .map(|at| &self.tokens[at]);
        let is_exported = previous.is_some_and(|one| one.is("export") || one.is("default"));
        let tokens = &self.tokens[statement.tokens.clone()];
        let Some(first) = tokens.first().filter(|_| !is_exported) else {
            return false;
        };
        let is_constant = || {
            let mut constants = self
                .statements
                .iter()
                .filter(|other| matches!(other.declares, Declares::Constant | Declares::Variable));
            let mut functions = self.declared_functions();
            constants.any(|constant| constant.names.contains(&name))
                && !functions.any(|(function, _)| function.name == name)
        };
        let mentions = || tokens.iter().any(|token| token.is(name));
        first.is(name)
            || (!(first.is("module") || first.is("exports")) && mentions() && is_constant())
    }

    /// The names in a statement, except for those that follow a dot.
    fn references(&self, statement: &Statement<'a>) -> impl Iterator<Item = &'a str> {
        let range = statement.tokens.clone();
        let words = range.filter(|&at| self.tokens[at].kind == Kind::Word);
        let free = words.filter(|&at| {
            at == 0 || !(self.tokens[at - 1].is(".") || self.tokens[at - 1].is("?."))
        });
        free.map(|at| self.tokens[at].text)
    }

    /// The parameters of the function that `tokens` start with. `None` if they are
    /// something else.
    fn parameters(&self, tokens: &[Token<'a>]) -> Option<Result<Vec<Parameter>, String>> {
        let mut rest = tokens;
        let mut skip = |word: &str| {
            let found = rest.first().is_some_and(|token| token.is(word));
            rest = &rest[usize::from(found)..];
            found
        };
        let is_async = skip("async");
        let is_function = skip("function");
        let is_generator = is_function && skip("*");
        if is_function && rest.first()?.kind == Kind::Word {
            rest = &rest[1..];
        }
        if rest.first()?.is("<") {
            rest = &rest[closing(rest)? + 1..];
        }
        let parameters = if rest.first()?.is("(") {
            let end = closing(rest)?;
            let after = &rest[end + 1..];
            let is_arrow = match after.first() {
                Some(next) if next.is(":") => find(after, "=>").is_some(),
                next => next.is_some_and(|next| next.is("=>")),
            };
            if !is_function && !is_arrow {
                return None;
            }
            &rest[1..end]
        } else {
            let single = rest[0].kind == Kind::Word && rest.get(1)?.is("=>");
            &rest[..usize::from(single.then_some(true)?)]
        };
        if is_async || is_generator {
            let what = if is_async {
                "asynchronous"
            } else {
                "a generator"
            };
            return Some(Err(format!("it is {what}")));
        }
        let parameters = split(parameters, ",").into_iter();
        let parameters = parameters.filter(|parameter| {
            // Nothing follows the last comma, and `this` is not passed as an argument.
            parameter.first().is_some_and(|first| !first.is("this"))
        });
        Some(
            parameters
                .map(|parameter| self.parameter(parameter))
                .collect(),
        )
    }

    fn parameter(&self, tokens: &[Token<'a>]) -> Result<Parameter, String> {
        let end = tokens[tokens.len() - 1].end();
        let text = self.source[tokens[0].start..end].split_whitespace();
        let text = text.collect::<Vec<_>>().join(" ");
        if tokens[0].is("...") {
            return Err(format!("it takes `{text}`"));
        }
        // The name, or a pattern such as `{ a, b }`.
        let named = match tokens[0].brackets() {
            (_, 1) => closing(tokens).map_or(tokens.len(), |end| end + 1),
            _ => 1,
        };
        let rest = &tokens[named..];
        let optional = rest.first().is_some_and(|token| token.is("?"));
        let rest = &rest[usize::from(optional)..];
        let (declared, default) = match find(rest, "=") {
            Some(at) => (&rest[..at], Some(&rest[at + 1..])),
            None => (rest, None),
        };
        let ty = match (declared.split_first(), default) {
            (Some((colon, annotation)), _) if colon.is(":") => self.ty(annotation, 0),
            (_, Some(default)) => type_of_default(default),
            _ => Ty::Other,
        };
        Ok(Parameter {
            text,
            ty,
            optional,
            has_default: default.is_some(),
        })
    }

    fn ty(&self, tokens: &[Token<'a>], depth: usize) -> Ty {
        // The first alternative may have a `|` in front of it, too.
        let alternatives = split(tokens, "|")
            .into_iter()
            .filter(|part| !part.is_empty());
        let types = alternatives.map(|alternative| {
            let parts = split(alternative, "&").into_iter();
            let parts = parts.filter(|part| !part.is_empty());
            let types = parts.map(|part| self.single_type(part, depth));
            types.reduce(both).unwrap_or(Ty::Other)
        });
        types.reduce(Ty::or).unwrap_or(Ty::Other)
    }

    fn single_type(&self, tokens: &[Token<'a>], depth: usize) -> Ty {
        match tokens {
            [first, rest @ ..] if first.is("readonly") => self.single_type(rest, depth),
            [inner @ .., open, close] if open.is("[") && close.is("]") && !inner.is_empty() => {
                Ty::List(Box::new(self.single_type(inner, depth)))
            }
            [open, inner @ .., close]
                if open.is("(") && close.is(")") && find(inner, "=>").is_none() =>
            {
                self.ty(inner, depth)
            }
            [array, open, inner @ .., close]
                if (array.is("Array") || array.is("ReadonlyArray"))
                    && open.is("<")
                    && close.is(">") =>
            {
                Ty::List(Box::new(self.ty(inner, depth)))
            }
            [open, inner @ .., close] if open.is("{") && close.is("}") => {
                self.object(inner, depth).unwrap_or(Ty::Other)
            }
            [minus, number] if minus.is("-") && number.kind == Kind::Number => {
                Ty::literal(&format!("-{}", number.text))
            }
            [typeof_, name] if typeof_.is("typeof") => self.constant(name.text),
            [keyof, of @ ..] if keyof.is("keyof") => match self.single_type(of, depth) {
                Ty::Object(fields) if !fields.is_empty() => {
                    let names = fields.iter().map(|(name, _)| format!("\"{name}\""));
                    Ty::Choice(names.collect())
                }
                _ => Ty::Other,
            },
            // `Order['net']`
            [inner @ .., open, field, close]
                if open.is("[") && close.is("]") && !inner.is_empty() =>
            {
                match (self.single_type(inner, depth), Ty::literal(field.text)) {
                    (Ty::List(item), _) if field.is("number") => *item,
                    (Ty::Object(fields), Ty::Choice(name)) if field.kind == Kind::Text => {
                        let name = name[0].trim_matches('"');
                        let found = fields.into_iter().find(|(other, _)| other == name);
                        found.map_or(Ty::Other, |(_, ty)| ty)
                    }
                    _ => Ty::Other,
                }
            }
            [name, open, inner @ .., close] if open.is("<") && close.is(">") => {
                let parts: Vec<_> = split(inner, ",");
                let ty = self.ty(parts[0], depth);
                let chosen = match parts.get(1).map(|names| self.ty(names, depth)) {
                    Some(Ty::Choice(names)) => names,
                    _ => Vec::new(),
                };
                let is_chosen = |name: &str| chosen.iter().any(|one| one.trim_matches('"') == name);
                match (name.text, ty) {
                    ("Readonly", ty) => ty,
                    ("NonNullable", Ty::Union(mut members)) => {
                        members.retain(|ty| !matches!(ty, Ty::Null | Ty::Undefined));
                        members.into_iter().reduce(Ty::or).unwrap_or(Ty::Other)
                    }
                    ("NonNullable", ty) => ty,
                    ("Pick", Ty::Object(mut fields)) if !chosen.is_empty() => {
                        fields.retain(|(name, _)| is_chosen(name));
                        Ty::Object(fields)
                    }
                    ("Omit", Ty::Object(mut fields)) if !chosen.is_empty() => {
                        fields.retain(|(name, _)| !is_chosen(name));
                        Ty::Object(fields)
                    }
                    ("Partial", Ty::Object(fields)) => {
                        let fields = fields.into_iter();
                        Ty::Object(
                            fields
                                .map(|(name, ty)| (name, ty.or(Ty::Undefined)))
                                .collect(),
                        )
                    }
                    _ => Ty::Other,
                }
            }
            [only] => match (only.kind, only.text) {
                (Kind::Number, text) => Ty::literal(text),
                (_, "number") => Ty::Number,
                (Kind::Text, text) if !text.starts_with('`') => Ty::literal(text),
                (_, "string") => Ty::Text,
                (_, "boolean" | "true" | "false") => Ty::Boolean,
                (_, "Date") => Ty::Date,
                (_, "null") => Ty::Null,
                (_, "undefined" | "void") => Ty::Undefined,
                (_, name) => self.alias(name, depth),
            },
            _ => Ty::Other,
        }
    }

    /// The fields between the braces of an object type. `None` if it has anything else,
    /// such as methods.
    fn object(&self, tokens: &[Token<'a>], depth: usize) -> Option<Ty> {
        let mut members = Vec::new();
        for member in split_statements(tokens)
            .into_iter()
            .map(|range| &tokens[range])
        {
            members.extend(split(member, ","));
        }
        let mut fields = Vec::new();
        for member in members {
            let member = match member {
                [readonly, rest @ ..] if readonly.is("readonly") && rest.len() > 2 => rest,
                _ => member,
            };
            let member = match member {
                [rest @ .., last] if last.is(";") => rest,
                _ => member,
            };
            let (name, ty) = match member {
                [] => continue,
                [name, mark, colon, ty @ ..] if mark.is("?") && colon.is(":") => {
                    (name, self.ty(ty, depth).or(Ty::Undefined))
                }
                [name, colon, ty @ ..] if colon.is(":") => (name, self.ty(ty, depth)),
                _ => return None,
            };
            if name.kind == Kind::Symbol {
                return None;
            }
            fields.push((name.text.trim_matches(['\'', '"']).to_string(), ty));
        }
        Some(Ty::Object(fields))
    }

    /// The type of a constant list of strings or numbers, or of an object as far as the names
    /// of its fields go.
    fn constant(&self, name: &str) -> Ty {
        let constant = self.statements.iter().find(|statement| {
            statement.declares == Declares::Constant && statement.names == [name]
        });
        let tokens = constant.map_or(&[][..], |one| &self.tokens[one.tokens.clone()]);
        let value = find(tokens, "=").map_or(&[][..], |at| &tokens[at + 1..]);
        let end = value.first().and_then(|_| closing(value));
        match value.get(..=end.unwrap_or(0)).unwrap_or_default() {
            [open, items @ .., _] if open.is("[") => {
                let items = split(items, ",")
                    .into_iter()
                    .filter(|item| !item.is_empty());
                let items = items.map(|item| match item {
                    [only] if matches!(only.kind, Kind::Number | Kind::Text) => {
                        Ty::literal(only.text)
                    }
                    _ => Ty::Other,
                });
                let item = items.reduce(Ty::or).unwrap_or(Ty::Other);
                // Without `as const`, it is a list of any strings.
                let is_constant = value[end.unwrap_or(0) + 1..]
                    .first()
                    .is_some_and(|t| t.is("as"));
                match item {
                    Ty::Choice(_) if is_constant => Ty::List(Box::new(item)),
                    _ => Ty::Other,
                }
            }
            [open, fields @ .., _] if open.is("{") => {
                let fields = split(fields, ",")
                    .into_iter()
                    .filter(|field| !field.is_empty());
                let fields = fields.map(|field| match field {
                    [name, colon, ..] if colon.is(":") && name.kind != Kind::Symbol => {
                        Some((name.text.trim_matches(['\'', '"']).to_string(), Ty::Other))
                    }
                    _ => None,
                });
                fields.collect::<Option<_>>().map_or(Ty::Other, Ty::Object)
            }
            _ => Ty::Other,
        }
    }

    /// The meaning of a type that the file defines with `type` or `interface`.
    fn alias(&self, name: &str, depth: usize) -> Ty {
        let named = |statement: &&Statement<'_>| statement.names.contains(&name);
        let mut statements = self.statements.iter().filter(named);
        if let Some(members) = statements.find_map(|statement| self.members(statement)) {
            let members = members.iter().map(|(_, value)| Ty::literal(value));
            return members.reduce(Ty::or).unwrap_or(Ty::Other);
        }
        let definition = self.statements.iter().filter(named);
        let definition = definition
            .into_iter()
            .find(|statement| statement.declares == Declares::Type);
        // A type can refer to itself.
        let Some(statement) = definition.filter(|_| depth < 8) else {
            return Ty::Other;
        };
        match &self.tokens[statement.tokens.clone()] {
            [interface, _, rest @ ..] if interface.is("interface") => {
                let Some(open) = find(rest, "{") else {
                    return Ty::Other;
                };
                let own = self.single_type(&rest[open..], depth + 1);
                match &rest[..open] {
                    [] => own,
                    [extends, others @ ..] if extends.is("extends") => {
                        let others = split(others, ",").into_iter();
                        let others = others.map(|other| self.single_type(other, depth + 1));
                        others.fold(own, both)
                    }
                    _ => Ty::Other,
                }
            }
            tokens => {
                let Some(at) = find(tokens, "=") else {
                    return Ty::Other;
                };
                let meaning = &tokens[at + 1..];
                let end = find(meaning, ";").unwrap_or(meaning.len());
                self.ty(&meaning[..end], depth + 1)
            }
        }
    }
}

/// The type of a value that is of both types: an object with all of the fields.
fn both(first: Ty, second: Ty) -> Ty {
    match (first, second) {
        (Ty::Object(mut fields), Ty::Object(more)) => {
            for (name, ty) in more {
                if !fields.iter().any(|(known, _)| *known == name) {
                    fields.push((name, ty));
                }
            }
            Ty::Object(fields)
        }
        _ => Ty::Other,
    }
}

/// What follows the parameters of a function.
fn body<'t, 'a>(tokens: &'t [Token<'a>]) -> &'t [Token<'a>] {
    let parameters = tokens.iter().position(|token| token.is("("));
    let end = parameters.and_then(|open| Some(open + closing(&tokens[open..])?));
    &tokens[end.unwrap_or(0)..]
}

/// Whether the code contains arithmetic or a comparison of numbers. Code with tags such as
/// `<p>...</p>` is about something else.
fn calculates(code: &[Token<'_>]) -> bool {
    let has_tags = code
        .windows(2)
        .any(|pair| (pair[0].is("<") && pair[1].is("/")) || (pair[0].is("/") && pair[1].is(">")));
    let calculates = |around: &[Token<'_>]| {
        let (before, operator, after) = (around[0], around[1], around[2]);
        // `a < b`, but not `Array<T>`, and `a - b`, but not `-1`. A `>=` is two tokens.
        let stands_apart = before.end() < operator.start
            && (operator.end() < after.start || (operator.is(">") && after.is("=")));
        match operator.text {
            "Math" | "*" | "/" | "%" | "**" | "<=" | "+=" | "-=" | "*=" | "/=" => {
                operator.kind != Kind::Text
            }
            "<" | ">" | "-" => stands_apart,
            "+" => stands_apart && before.kind != Kind::Text && after.kind != Kind::Text,
            _ => false,
        }
    };
    !has_tags && code.windows(3).any(calculates)
}

/// Whether the code calls `Date.now()`, `new Date()` or the like.
fn asks_for_the_time(code: &[Token<'_>]) -> bool {
    code.windows(4).any(|tokens| match tokens {
        [clock, dot, now, open] => {
            (dot.is(".") && now.is("now") && open.is("("))
                || (clock.is("new") && dot.is("Date") && now.is("(") && open.is(")"))
                || (clock.is("Math") && now.is("random"))
        }
        _ => false,
    })
}

/// The type of a parameter that only has a default value.
fn type_of_default(tokens: &[Token<'_>]) -> Ty {
    match tokens {
        [number] if number.kind == Kind::Number => Ty::Number,
        [minus, number] if minus.is("-") && number.kind == Kind::Number => Ty::Number,
        [text] if text.kind == Kind::Text => Ty::Text,
        [word] if word.is("true") || word.is("false") => Ty::Boolean,
        [new, date, ..] if new.is("new") && date.is("Date") => Ty::Date,
        _ => Ty::Other,
    }
}

/// The position of `symbol` outside of all brackets, including `<` and `>`.
fn find(tokens: &[Token<'_>], symbol: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate() {
        let (before, after) = token.brackets();
        depth = depth.saturating_sub(before + usize::from(token.is(">")));
        if depth == 0 && token.is(symbol) {
            return Some(at);
        }
        depth += after + usize::from(token.is("<"));
    }
    None
}

fn split<'t, 'a>(mut tokens: &'t [Token<'a>], symbol: &str) -> Vec<&'t [Token<'a>]> {
    let mut parts = Vec::new();
    while let Some(at) = find(tokens, symbol) {
        parts.push(&tokens[..at]);
        tokens = &tokens[at + 1..];
    }
    parts.push(tokens);
    parts
}

/// The position of the bracket that closes the first token.
fn closing(tokens: &[Token<'_>]) -> Option<usize> {
    let angles = tokens.first()?.is("<");
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate() {
        let (before, after) = token.brackets();
        depth = depth.saturating_sub(before + usize::from(angles && token.is(">")));
        if depth == 0 && at > 0 {
            return Some(at);
        }
        depth += after + usize::from(angles && token.is("<"));
    }
    None
}

fn split_statements(tokens: &[Token<'_>]) -> Vec<Range<usize>> {
    let mut statements = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate() {
        if depth == 0 && at > start && starts_statement(&tokens[start..at], token) {
            statements.push(start..at);
            start = at;
        }
        let (before, after) = token.brackets();
        depth = depth.saturating_sub(before) + after;
    }
    if start < tokens.len() {
        statements.push(start..tokens.len());
    }
    statements
}

/// Whether a new statement starts with this token, outside of all brackets. Without a
/// semicolon, that takes a new line and two tokens that cannot follow each other.
fn starts_statement(tokens: &[Token<'_>], token: &Token<'_>) -> bool {
    let (previous, before) = match tokens {
        [.., before, previous] => (previous, Some(before)),
        [previous] => (previous, None),
        [] => return false,
    };
    // Those of `x.default` and `[1, 2] as const`
    let is_complete = before.is_some_and(|before| {
        before.is(".") || before.is("?.") || (before.is("as") && previous.is("const"))
    });
    if previous.is(";") {
        return true;
    }
    if !token.new_line && !previous.is("}") {
        return false;
    }
    let finished = match previous.kind {
        Kind::Number | Kind::Text => true,
        Kind::Word => is_complete || !UNFINISHED.contains(&previous.text),
        Kind::Symbol => matches!(previous.text, ")" | "]" | "}" | "!" | "++" | "--"),
    };
    let declares = token.is("@") || DECLARING.iter().any(|word| token.is(word));
    if declares {
        return finished || previous.is(">");
    }
    finished && token.kind != Kind::Symbol && !CONTINUING.iter().any(|word| token.is(word))
}

fn read_statement<'a>(tokens: &[Token<'a>], range: Range<usize>) -> Statement<'a> {
    let is = |at: usize, text: &str| range.contains(&at) && tokens[at].is(text);
    let mut start = range.start;
    let mut declared = false;
    while start + 1 < range.end {
        if is(start, "declare") {
            declared = true;
        } else if !(is(start, "export") || is(start, "default") || is(start, "abstract")) {
            break;
        }
        start += 1;
    }
    let word_at = |at: usize| {
        let word = tokens.get(at).filter(|_| range.contains(&at));
        word.filter(|token| token.kind == Kind::Word)
            .map(|token| token.text)
    };
    let first = tokens.get(start).map_or("", |token| token.text);
    let (declares, names) = match first {
        "import" if !is(start + 1, "(") && !is(start + 1, ".") => (
            Declares::Import,
            imported_names(&tokens[start + 1..range.end]),
        ),
        "async" | "function" => {
            let keyword = start + usize::from(first == "async");
            let name = keyword + 1 + usize::from(is(keyword + 1, "*"));
            match is(keyword, "function") {
                true => (Declares::Function, word_at(name).into_iter().collect()),
                false => (Declares::Nothing, Vec::new()),
            }
        }
        "const" if is(start + 1, "enum") => {
            (Declares::Class, word_at(start + 2).into_iter().collect())
        }
        "const" => (
            Declares::Constant,
            variable_names(&tokens[start + 1..range.end]),
        ),
        "let" | "var" => (
            Declares::Variable,
            variable_names(&tokens[start + 1..range.end]),
        ),
        "class" | "enum" | "namespace" => {
            (Declares::Class, word_at(start + 1).into_iter().collect())
        }
        "interface" | "type" if word_at(start + 1).is_some() => {
            (Declares::Type, word_at(start + 1).into_iter().collect())
        }
        _ => (Declares::Nothing, Vec::new()),
    };
    Statement {
        declares: if declared { Declares::Type } else { declares },
        names,
        tokens: start..range.end,
    }
}

/// The pairs of names in `{ a, b as c, type d }`: `a` twice, `b` and `c`, and `d` twice.
fn names_in_braces<'a>(tokens: &[Token<'a>]) -> Vec<(&'a str, &'a str)> {
    let Some(open) = tokens.iter().position(|token| token.is("{")) else {
        return Vec::new();
    };
    let end = closing(&tokens[open..]).map_or(tokens.len(), |end| open + end);
    let parts = split(&tokens[open + 1..end], ",").into_iter();
    let names = parts.filter_map(|part| {
        let part = match part {
            [first, rest @ ..]
                if first.is("type") && rest.first().is_some_and(|next| !next.is("as")) =>
            {
                rest
            }
            _ => part,
        };
        match part {
            [name, _, other] => Some((name.text, other.text)),
            [name] => Some((name.text, name.text)),
            _ => None,
        }
    });
    names.collect()
}

/// The names that `import a, { b as c } from "d"` makes available: `a` and `c`.
fn imported_names<'a>(tokens: &[Token<'a>]) -> Vec<&'a str> {
    let end = tokens.iter().position(|token| token.is("from"));
    let tokens = &tokens[..end.unwrap_or(tokens.len())];
    let words = tokens.iter().enumerate().filter(|(at, token)| {
        let renamed = tokens.get(at + 1).is_some_and(|next| next.is("as"));
        token.kind == Kind::Word && !renamed && !token.is("as") && !token.is("type")
    });
    words.map(|(_, token)| token.text).collect()
}

/// The names that `a = 1, { b, c: d } = e` declares, plus a few that it only mentions.
fn variable_names<'a>(tokens: &[Token<'a>]) -> Vec<&'a str> {
    let mut names = Vec::new();
    for part in split(tokens, ",") {
        let end = part.first().and_then(|first| match first.brackets() {
            (_, 1) => closing(part),
            _ => Some(0),
        });
        let pattern = &part[..end.map_or(0, |end| end + 1)];
        let words = pattern.iter().filter(|token| token.kind == Kind::Word);
        names.extend(words.map(|token| token.text));
    }
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Calculations in a file that cannot run outside of its project.
    const SERVICE: &str = r#"
import { Injectable, NotFoundException as Missing } from '@framework/core';
import type { Database } from './database';
import * as clock from './clock';

/** `{` and it's not code: function fake(x: number) {} */
export type Plan = 'free' | 'team';
type Limit = number | null;
export interface Order { net: number; items: { cents: number }[] }

const MINUTE = 60;
export const HOUR = 60 * MINUTE
const RATES: Record<Plan, number> = { free: 0, team: 7 };
RATES.team = 9;
let calls = 0;
const { round, floor: down } = Math;

/** Half up. */
function inMinutes(seconds: number, extra = 0): number {
  return round(seconds / MINUTE) + extra; // `}` '
}
const share = (part: number, whole: number): number =>
  whole > 0 ? inMinutes(part * 60) / whole : 0;
export const label = (minutes: Limit, plan?: Plan) => `${minutes ?? `${plan}`}/${'}'} min`;

function first(a: number): number;
function first(a: string): string;
function first(a: any) { return a; }

@Injectable({ scope: 'request' })
export class Orders {
  constructor(private readonly db: Database) {}
  inMinutes(x: number) { calls += 1; return x; }
}
export async function load(id: string) { return clock.now(); }
function count() { return calls; }
export default function total({ net }: Order, ...rest: number[]) { return net; }
"#;

    fn module_functions(source: &str) -> Vec<(String, String)> {
        let functions = Module::read(source).functions();
        let described = functions.into_iter().map(|function| {
            let parameters = function.parameters.map(|parameters| {
                let types = parameters.iter().map(|p| {
                    let optional = if p.optional { "?" } else { "" };
                    let default = if p.has_default { "=" } else { "" };
                    format!("{:?}{optional}{default}", p.ty)
                });
                types.collect::<Vec<_>>().join(", ")
            });
            (
                function.name.to_string(),
                parameters.unwrap_or_else(|reason| reason),
            )
        });
        described.collect()
    }

    fn type_of(ty: &str) -> Ty {
        let source = format!(
            "type Self = Self[]; type Id = 1 | -2\ninterface Point {{ x: number }}\n\
             interface Named extends Point {{ name: string; 'at'?: Date }}\n\
             interface Foreign extends Imported {{ x: number }}\n\
             const PLANS = ['free', 'team',] as const\nconst RATES = {{ low: 0.07, 'high': 0.19 }}\n\
             const SIZES = [1, 2]\nfunction f(x: {ty}) {{}}"
        );
        let functions = Module::read(&source).functions();
        functions[0].parameters.as_ref().unwrap()[0].ty.clone()
    }

    #[test]
    fn finds_the_functions_that_can_be_called() {
        let expected = [
            ("inMinutes", "Number, Number="),
            ("share", "Number, Number"),
            (
                "label",
                r#"Union([Number, Null]), Choice(["\"free\"", "\"team\""])?"#,
            ),
            ("first", "Other"),
            ("load", "it is asynchronous"),
            ("count", ""),
            ("total", "it takes `...rest: number[]`"),
        ];
        let expected = expected.map(|(name, types)| (name.to_string(), types.to_string()));
        assert_eq!(module_functions(SERVICE), expected);

        let odd = "\
export const half = (x: number) => x / 2, other = 1
export const a = function named(x: Map<string, Array<number>>, y: number) { return y }
const b = async (x: number) => x
const c = x => x * 2
const d = (1 + 2) * 3
const e = <T,>(xs: readonly T[], from: Date = new Date()): T | undefined => xs[0]
function* f(n: number) { yield n }
const g: (x: number) => number = (x) => x
declare function h(x: number): number
export function i(this: Window, x: -1 | 1, ok = false,): { a: number } { return { a: x } }
";
        let expected = [
            ("a", "Other, Number"),
            ("b", "it is asynchronous"),
            ("c", "Other"),
            ("e", "List(Other), Date="),
            ("f", "it is a generator"),
            ("g", "Other"),
            ("i", r#"Choice(["-1", "1"]), Boolean="#),
        ];
        let expected = expected.map(|(name, types)| (name.to_string(), types.to_string()));
        assert_eq!(module_functions(odd), expected);
    }

    #[test]
    fn understands_the_types_that_matter() {
        let list = |ty| Ty::List(Box::new(ty));
        let choice = |values: &[&str]| Ty::Choice(values.iter().map(|v| v.to_string()).collect());
        let or_undefined = |ty| Ty::Union(vec![ty, Ty::Undefined]);
        let object = |fields: Vec<(&str, Ty)>| {
            Ty::Object(
                fields
                    .into_iter()
                    .map(|(name, ty)| (name.to_string(), ty))
                    .collect(),
            )
        };
        let x = || ("x", Ty::Number);
        let name = || ("name", Ty::Text);
        let at = || ("at", or_undefined(Ty::Date));
        for (written, expected) in [
            ("number", Ty::Number),
            ("| 'a' | \"b\"", choice(&["\"a\"", "\"b\""])),
            ("'a' | string", Ty::Text),
            (
                "'a' | null | 'b'",
                Ty::Union(vec![choice(&["\"a\"", "\"b\""]), Ty::Null]),
            ),
            ("true", Ty::Boolean),
            ("Id", choice(&["1", "-2"])),
            ("Id | 1_000 | 0.5 | 1", choice(&["1", "-2", "1000", "0.5"])),
            ("Id | number", Ty::Number),
            ("(typeof PLANS)[number]", choice(&["\"free\"", "\"team\""])),
            ("(typeof SIZES)[number]", Ty::Other),
            ("keyof typeof RATES", choice(&["\"low\"", "\"high\""])),
            ("keyof Point", choice(&["\"x\""])),
            ("Date | null", Ty::Union(vec![Ty::Date, Ty::Null])),
            (
                "undefined | (number | null)",
                Ty::Union(vec![Ty::Undefined, Ty::Number, Ty::Null]),
            ),
            ("readonly number[][]", list(list(Ty::Number))),
            (
                "ReadonlyArray<string | null>",
                list(Ty::Union(vec![Ty::Text, Ty::Null])),
            ),
            (
                "(number | null)[]",
                list(Ty::Union(vec![Ty::Number, Ty::Null])),
            ),
            (
                "{ readonly a: number, b?: string; 'c': { d: Date }\n e: Imported }",
                Ty::Object(vec![
                    ("a".to_string(), Ty::Number),
                    ("b".to_string(), Ty::Union(vec![Ty::Text, Ty::Undefined])),
                    (
                        "c".to_string(),
                        Ty::Object(vec![("d".to_string(), Ty::Date)]),
                    ),
                    ("e".to_string(), Ty::Other),
                ]),
            ),
            ("Point", object(vec![x()])),
            ("Named", object(vec![name(), at(), x()])),
            ("Foreign", Ty::Other),
            ("Point & { y: Date }", object(vec![x(), ("y", Ty::Date)])),
            ("Point & Imported", Ty::Other),
            ("Named['at']", or_undefined(Ty::Date)),
            ("Point[]['x']", Ty::Other),
            ("NonNullable<Named['at']>", Ty::Date),
            ("Pick<Named, 'x' | 'at'>", object(vec![at(), x()])),
            ("Omit<Named, 'x' | 'at'>", object(vec![name()])),
            (
                "Readonly<Partial<Point>>",
                object(vec![("x", or_undefined(Ty::Number))]),
            ),
            ("Record<string, number>", Ty::Other),
            ("{ [key: string]: number }", Ty::Other),
            ("{ a(): number }", Ty::Other),
            ("() => (number)", Ty::Other),
            ("(typeof X)[number]", Ty::Other),
            ("Imported", Ty::Other),
        ] {
            assert_eq!(type_of(written), expected, "{written}");
        }
        let endless = format!("{:?}", type_of("Self"));
        assert_eq!(endless.matches("List(").count(), 8, "{endless}");
    }

    #[test]
    fn cuts_out_what_a_function_needs() {
        let module = Module::read(SERVICE);
        assert_eq!(
            module.slice(&["share"], false).unwrap(),
            "const MINUTE = 60;\n\n\
             const { round, floor: down } = Math;\n\n\
             function inMinutes(seconds: number, extra = 0): number {\n  \
             return round(seconds / MINUTE) + extra; // `}` '\n}\n\n\
             const share = (part: number, whole: number): number =>\n  \
             whole > 0 ? inMinutes(part * 60) / whole : 0;"
        );
        // Types are only of interest to a reader.
        let label = module.slice(&["label"], false).unwrap();
        assert!(label.starts_with("const label = "), "{label}");
        let label = module.slice(&["label"], true).unwrap();
        assert!(
            label.starts_with("type Plan = 'free' | 'team';\n\ntype Limit = "),
            "{label}"
        );

        assert_eq!(
            module.slice(&["count"], false).unwrap_err(),
            "it uses the variable `calls`, which can change"
        );
        let load = module.slice(&["load"], true).unwrap();
        assert!(
            load.starts_with("import * as clock from './clock';"),
            "{load}"
        );
        assert_eq!(module.origin("Missing"), Some("'@framework/core'"));
        assert_eq!(module.origin("NotFoundException"), None);
    }

    #[test]
    fn turns_enums_into_what_they_are_in_javascript() {
        for (written, object, ty) in [
            (
                "export enum Level { Low, 'very high' = 5, Last, }",
                "const Level = { 'Low': 0, '0': 'Low', 'very high': 5, '5': 'very high', \
                 'Last': 6, '6': 'Last' };",
                r#"Choice(["0", "5", "6"])"#,
            ),
            (
                "const enum Level { A = 'a', B = \"b\" }",
                "const Level = { 'A': 'a', 'B': \"b\" };",
                r#"Choice(["\"a\"", "\"b\""])"#,
            ),
            (
                "enum Level { Below = -1, Same }",
                "const Level = { 'Below': -1, '-1': 'Below', 'Same': 0, '0': 'Same' };",
                r#"Choice(["-1", "0"])"#,
            ),
            // Only the compiler knows what these are.
            (
                "enum Level { A = 1 << 3, B }",
                "enum Level { A = 1 << 3, B }",
                "Other",
            ),
            (
                "enum Level { A = 'a', B }",
                "enum Level { A = 'a', B }",
                "Other",
            ),
        ] {
            let source = format!("{written}\nconst f = (x: Level) => Level[x]");
            let module = Module::read(&source);
            let code = module.slice(&["f"], false).unwrap();
            assert_eq!(
                code,
                format!("{object}\n\nconst f = (x: Level) => Level[x]")
            );
            let readable = module.slice(&["f"], true).unwrap();
            assert!(readable.contains("enum Level {"), "{readable}");
            assert_eq!(
                module_functions(&source),
                [("f".to_string(), ty.to_string())]
            );
        }
    }

    #[test]
    fn keeps_statements_that_change_a_constant() {
        let source = "const RATES = { a: 1 }\nRATES.b = 2\nObject.freeze(RATES)\nlog(RATES)\n\
                      const f = (x: number) => RATES.a * x\n";
        assert_eq!(
            Module::read(source).slice(&["f"], false).unwrap(),
            "const RATES = { a: 1 }\n\nRATES.b = 2\n\nObject.freeze(RATES)\n\nlog(RATES)\n\n\
             const f = (x: number) => RATES.a * x"
        );
        // To hand over a function changes nothing, and neither does an export.
        let source = "const TIERS = [1]\nfor (const more of [2, 3]) TIERS.push(more)\nuse(f)\n\
                      @Injectable() export class A { constructor(private x: number) {} }\n\
                      const f = (x: number) => TIERS[x]\nexport { TIERS as LIMITS }\n\
                      module.exports = { TIERS }\nexport default TIERS\n";
        assert_eq!(
            Module::read(source).slice(&["f"], false).unwrap(),
            "const TIERS = [1]\n\nfor (const more of [2, 3]) TIERS.push(more)\n\n\
             const f = (x: number) => TIERS[x]"
        );
    }

    #[test]
    fn is_not_confused_by_what_only_looks_like_code() {
        for source in [
            // Regular expressions, divisions and templates
            "const strip = (s: string) => s.replace(/[/'\"`{]+/g, '') / 2 / 3\nfunction f() {}",
            "const t = `a${ [1, 2].map((x) => { return `${x}` }) }b`\nfunction f() {}",
            "const u = `${\n  a\n}`\nfunction f() {}",
            // JSX
            "const View = () => (\n  <p>Don't {count} <br /> {x}</p>\n)\nfunction f() {}",
            // No semicolons
            "const a = b\n  ? c\n  : d\nconst e = [\n  1\n]\ncall(a)\nfunction f() {}",
            "type A =\n  | 'x'\n  | 'y'\ntype B = Array<A>\ninterface C\n  extends D {}\nfunction f() {}",
            "const x = {} as\n  const\nconst y = {}\n  satisfies Z\nexport {\n  a\n} from './a'\nfunction f() {}",
            "const x = [1] as const\nfunction f() {}",
            "const x = y.default\nfunction f() {}",
        ] {
            let module = Module::read(source);
            assert_eq!(
                module.slice(&["f"], false).unwrap(),
                "function f() {}",
                "{source}"
            );
        }
    }

    #[test]
    fn collects_numbers_and_strings() {
        let module =
            Module::read("f(24 * 60 * 60_000, 0.5e3, 'a b', \"it's\", `x`, `${y}`, 2 ** 3)");
        assert_eq!(
            module.numbers(),
            [
                vec!["24", "60", "60_000"],
                vec!["0.5e3"],
                vec!["2"],
                vec!["3"]
            ]
        );
        assert_eq!(module.strings().collect::<Vec<_>>(), ["a b", "it's", "x"]);
        let module = Module::read("a.replace(/-(b|c)$/i, '') / 2 / x.test(/[/]\\//)");
        let patterns: Vec<_> = module.patterns().collect();
        assert_eq!(patterns, ["-(b|c)$", "[/]\\/"]);
        assert!(!module.has_dates());
        assert!(Module::read("const day = (at) => new Date(at).getDay();").has_dates());
    }
}
