//! Finds the functions that calculate something, to show what in a project can be checked.
//!
//! This is a list of suggestions, found by looking at the text. Whether a function really
//! can be compared with a model shows when it is.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use regex::Regex;
use serde::Serialize;

use super::SourceLanguage;
use super::compare::outline;
use super::typescript::Module;

/// Directories without code that somebody wrote for this project, or with its tests.
pub(super) const SKIPPED_DIRECTORIES: &[&str] = &[
    "node_modules",
    "target",
    "dist",
    "build",
    "out",
    "coverage",
    "vendor",
    "venv",
    "__pycache__",
    "test",
    "tests",
    "__tests__",
    "__mocks__",
    "e2e",
];
/// Parts of the names of tests, declarations, settings and generated files.
const SKIPPED_FILES: &[&str] = &[
    ".test.",
    ".spec.",
    ".stories.",
    ".d.",
    ".config.",
    ".min.",
    "_test.py",
];

/// Something like `a * b`, `n >= 1` or `total / 2`, once comments and strings are gone.
static CALCULATES: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"[\w)\]]\s*(?:\*\*|//|[-+*/%])=?\s*[\w(]|[<>]=").expect("valid regex")
});

/// A function that calculates something.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Calculation {
    pub name: String,
    pub line: usize,
    /// Its parameters as they are written, on one line.
    pub parameters: String,
    /// What could keep it from being compared with a model, if there is anything.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub obstacle: Option<String>,
}

/// The functions at the top level of a file that calculate something, in order.
pub fn calculations(source: &str, language: SourceLanguage) -> Vec<Calculation> {
    if language == SourceLanguage::TypeScript {
        return Module::read(source).calculations();
    }
    let functions = outline(source, language).into_iter();
    let functions = functions
        .filter(|function| !function.parameters.is_empty() && CALCULATES.is_match(&function.body));
    functions
        .map(|function| Calculation {
            line: line_of(source, function.start),
            name: function.name,
            parameters: function.parameters,
            obstacle: function.obstacle,
        })
        .collect()
}

/// The source files at or below a path, in alphabetical order. Tests and dependencies are
/// left out, and so are directories below the path that cannot be read; those are added to
/// `unreadable`.
pub fn source_files(
    path: &Path,
    unreadable: &mut Vec<(PathBuf, io::Error)>,
) -> io::Result<Vec<PathBuf>> {
    if !path.is_dir() {
        return Ok(vec![path.to_path_buf()]);
    }
    let mut entries = std::fs::read_dir(path)?.collect::<io::Result<Vec<_>>>()?;
    entries.sort_by_key(std::fs::DirEntry::file_name);
    let mut files = Vec::new();
    for entry in entries {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        let kind = entry.file_type()?;
        if name.starts_with('.') {
            continue;
        }
        if kind.is_dir() && !SKIPPED_DIRECTORIES.contains(&&*name) {
            match source_files(&entry.path(), unreadable) {
                Ok(below) => files.extend(below),
                Err(error) => unreadable.push((entry.path(), error)),
            }
        }
        let is_test = SKIPPED_FILES.iter().any(|part| name.contains(part))
            || (name.starts_with("test_") && name.ends_with(".py"));
        if kind.is_file() && !is_test && SourceLanguage::from_path(&entry.path()).is_ok() {
            files.push(entry.path());
        }
    }
    Ok(files)
}

pub(super) fn line_of(source: &str, at: usize) -> usize {
    source[..at].matches('\n').count() + 1
}

#[cfg(test)]
mod tests {
    use super::*;

    fn listed(source: &str, language: SourceLanguage) -> Vec<(String, Option<String>)> {
        let found = calculations(source, language).into_iter();
        found.map(|one| (one.name, one.obstacle)).collect()
    }

    fn expected(functions: &[(&str, &str)]) -> Vec<(String, Option<String>)> {
        let functions = functions.iter();
        let functions = functions.map(|(name, obstacle)| {
            let obstacle = (!obstacle.is_empty()).then(|| obstacle.to_string());
            (name.to_string(), obstacle)
        });
        functions.collect()
    }

    #[test]
    fn finds_calculations_in_typescript() {
        let source = r#"
import { VAT, Plan, type Level } from './config';
import { clamp } from "@lib/math";
import type { Order } from './order';

const RATE = 2;
let calls = 0;
export function scaled(n: number, more = 0): number { return n * RATE; }
export const level = (score: number): Level => (score >= 80 ? 'high' : 'low');
const later = (a: Date, b: Date | null) => b !== null && a > b;
const both = ({ a, b }: { a: number; b: number }) => a + b;
function gross(net: number) { return net - net * VAT; }
const limited = (n: number) => clamp(n - 1, 0, Plan.max);
function count(n: number) { calls += n; return calls; }
const age = (from: Date) => Date.now() - from.getTime();
const sum = (order: Order) => order.net + order.tax;
// No arithmetic, nothing to calculate with, or something else:
const first = (xs: number[]): Array<number> => [xs[0], -1];
const label = (name: string) => name.slice(name.length / 2);
const View = ({ n }: { n: number }) => <p>{n * 2}</p>;
async function load(n: number) { return n * 2; }
class Cart { total(n: number) { return n * 2; } }
"#;
        let ready = [("scaled", ""), ("level", ""), ("later", ""), ("both", "")];
        let not_ready = [
            ("gross", "it needs `VAT` from './config'"),
            (
                "limited",
                "it needs `clamp` from \"@lib/math\" and `Plan` from './config'",
            ),
            ("count", "it uses the variable `calls`, which can change"),
            ("age", "it asks for the current time"),
            ("sum", "the file does not define the type of `order: Order`"),
        ];
        assert_eq!(
            listed(source, SourceLanguage::TypeScript),
            expected(&[&ready[..], &not_ready].concat())
        );
        let first = &calculations(source, SourceLanguage::TypeScript)[0];
        assert_eq!((first.line, &*first.parameters), (8, "n: number, more = 0"));
    }

    #[test]
    fn finds_calculations_in_rust_and_python() {
        let rust = "\
use std::cmp::min;
use Shape::*;
enum Shape { Round }
pub fn half(n: u32) -> u32 { min(n / 2, 7) }
/// n * 2
fn same(n: u32) -> u32 {
    n // n * 2
}
fn of<T: Copy>(x: T, n: u8) -> u8 { n * 2 }
fn cut(text: &str) -> usize { text.len() - 1 }
mod tests {
    use super::*;
    fn inner(n: u32) -> u32 { n * 2 }
}
";
        let of_rust = [
            ("half", ""),
            ("of", "it is generic"),
            (
                "cut",
                "no inputs can be generated for its parameter `text: &str`",
            ),
        ];
        assert_eq!(listed(rust, SourceLanguage::Rust), expected(&of_rust));
        for (line, obstacle) in [
            ("use serde::Serialize;", "the file needs the crate `serde`"),
            ("use crate::a;", "the file needs other files of its crate"),
            ("use std::fs;", "the file uses the module `fs`"),
        ] {
            let source = format!("{line}\nfn f(n: u32) -> u32 {{ n * 2 }}\n");
            assert_eq!(
                listed(&source, SourceLanguage::Rust),
                expected(&[("f", obstacle)])
            );
        }

        let python = "\
def price(cents: int, count=1):
    # Never less than one
    return cents * max(count, 1)

def parts(total, n):
    \"\"\"total / n\"\"\"
    return total

def ratio(a: float, b: int) -> float:

    return a / b
print(1 / 2)
";
        let of_python = [
            ("price", ""),
            (
                "ratio",
                "no inputs can be generated for its parameter `a: float`",
            ),
        ];
        assert_eq!(listed(python, SourceLanguage::Python), expected(&of_python));
    }
}
