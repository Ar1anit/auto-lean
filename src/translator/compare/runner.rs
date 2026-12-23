//! Calls the functions of the source file in a child process, where a call that hangs
//! or crashes does no harm, and collects what they return.

use std::ffi::OsString;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::LazyLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use regex::Regex;
use tokio::io::{AsyncBufReadExt, AsyncReadExt, BufReader};
use tokio::process::{Child, ChildStderr, ChildStdout, Command};
use tokio::task::JoinHandle;
use tokio::time::{Instant, timeout};

use super::inputs::Value;
use super::signature::{Signature, Type};
use crate::lean::runner::TempDir;
use crate::translator::SourceLanguage;

const PYTHON_HARNESS: &str = include_str!("harness.py");
const NODE_HARNESS: &str = include_str!("harness.cjs");
const RUST_HARNESS: &str = include_str!("harness.rs");
/// On Windows, a crashing program is kept for seconds until an error report has been
/// written, unless it asks for `SEM_NOGPFAULTERRORBOX`.
const RUST_MAIN: &str = r#"#[path = "source.rs"]
mod source;
#[cfg(windows)]
unsafe extern "system" {
    fn SetErrorMode(mode: u32) -> u32;
}
fn main() {
    #[cfg(windows)]
    unsafe {
        SetErrorMode(2);
    }
    source::__auto_lean::run()
}
"#;

/// For an interpreter or a new program to start. Virus scanners may look at it first.
const START_LIMIT: Duration = Duration::from_secs(10);
/// How long the search for edges may take. It stops by itself after two seconds, unless the
/// computer is busy or a call never ends.
const EDGES_LIMIT: Duration = Duration::from_secs(20);
const COMPILE_LIMIT: Duration = Duration::from_secs(60);
/// For one call after one has taken too long.
const LATER_CALL_LIMIT: Duration = Duration::from_millis(250);
/// For the last output of a process that has ended.
const PIPE_GRACE: Duration = Duration::from_secs(2);
const MAX_LINE: usize = 64 * 1024;
const UTC: &str = "UTC";
/// Newer versions of Node.js have this.
const ALLOW_COVERAGE: &str = "--allow-inspector";

static MODULE_PATH: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\b(?:\w+::)+").expect("valid regex"));
static COMPILE_ERROR: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^(?:source\.rs:(\d+):\d+: )?error(?:\[\w+\])?: (.*\S)").expect("valid regex")
});

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Outcome {
    /// The result, written the way the Lean side writes it.
    Value(String),
    /// An exception or a panic. `what` completes the sentence "the function ...".
    Fails {
        what: String,
        message: String,
    },
    /// Out of stack or memory, which completes the same sentence. A model has no
    /// such limits.
    Exhausted(String),
    /// Something else than a value that can be compared: "a result of type `float`".
    Incomparable(String),
    TooSlow,
    NotRun,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Observed {
    pub outcome: Outcome,
    pub duration: Duration,
    /// The same number for calls that executed the same parts of the code, if that was asked
    /// for and can be found out.
    pub path: Option<usize>,
}

/// How long to wait for a function.
#[derive(Debug, Clone, Copy)]
pub(super) struct Patience {
    /// For one call, until one has taken that long; later ones get less.
    call: Duration,
    /// For all calls of a function together.
    function: Duration,
    /// After losing this many processes to hanging and crashing calls, the remaining
    /// inputs of the function are left out.
    max_lost: usize,
}

impl Patience {
    /// Every input counts.
    pub const HIGH: Self = Self {
        call: Duration::from_secs(1),
        function: Duration::from_secs(10),
        max_lost: 5,
    };
    /// Many inputs that are only worth trying if they are quick.
    pub const LOW: Self = Self {
        call: LATER_CALL_LIMIT,
        function: Duration::from_secs(4),
        max_lost: 1,
    };
}

/// The source file, ready to have its functions called.
pub(super) struct Program {
    language: SourceLanguage,
    binary: PathBuf,
    arguments: Vec<OsString>,
    /// Whether it can be found out which parts of the code are executed.
    has_coverage: bool,
    directory: TempDir,
    runs: AtomicUsize,
}

/// A number, or the length of something, that is made larger or smaller step by step.
#[derive(Debug, Clone, PartialEq)]
pub(super) struct Search<'a> {
    pub input: &'a [Value],
    /// The number of the parameter, then the names of fields and the numbers of elements.
    pub place: Vec<serde_json::Value>,
    /// `int`, `decimal`, `date`, `text` or `list`
    pub kind: &'static str,
    pub is_down: bool,
    /// How far it may go.
    pub most: i64,
    /// Whether the path through the code counts, and not the result.
    pub by_path: bool,
}

impl Search<'_> {
    fn json(&self) -> String {
        serde_json::json!({
            "place": self.place,
            "kind": self.kind,
            "sign": if self.is_down { -1 } else { 1 },
            "most": self.most,
            "path": self.by_path,
        })
        .to_string()
    }
}

impl Program {
    pub async fn python(source: &str) -> Result<Self, String> {
        let binary = find_python()
            .await
            .ok_or("Python 3.8 or newer was not found")?;
        let directory = TempDir::create().map_err(cannot_write)?;
        let harness = directory.path().join("harness.py");
        let file = directory.path().join("source.py");
        std::fs::write(&harness, PYTHON_HARNESS).map_err(cannot_write)?;
        std::fs::write(&file, source).map_err(cannot_write)?;
        Ok(Self {
            language: SourceLanguage::Python,
            binary,
            arguments: vec!["-I".into(), "-B".into(), harness.into(), file.into()],
            has_coverage: false,
            directory,
            runs: AtomicUsize::new(0),
        })
    }

    /// `source` has to have everything the functions need, but no imports.
    pub async fn typescript(source: &str) -> Result<Self, String> {
        let (binary, has_coverage) = find_node().await?;
        let directory = TempDir::create().map_err(cannot_write)?;
        let harness = directory.path().join("harness.cjs");
        let file = directory.path().join("source.ts");
        std::fs::write(&harness, NODE_HARNESS).map_err(cannot_write)?;
        std::fs::write(&file, source).map_err(cannot_write)?;
        let mut read = OsString::from("--allow-fs-read=");
        read.push(directory.path());
        let mut arguments: Vec<OsString> = vec!["--no-warnings".into(), "--permission".into()];
        if has_coverage {
            arguments.push(ALLOW_COVERAGE.into());
        }
        arguments.extend([
            read,
            "--max-old-space-size=512".into(),
            harness.into(),
            file.into(),
        ]);
        Ok(Self {
            language: SourceLanguage::TypeScript,
            binary,
            arguments,
            has_coverage,
            directory,
            runs: AtomicUsize::new(0),
        })
    }

    /// Compiles a copy of the file in which `functions` can be called by name.
    pub async fn rust(source: &str, functions: &[(&str, &Signature)]) -> Result<Self, String> {
        let directory = TempDir::create().map_err(cannot_write)?;
        let calls: Vec<_> = functions.iter().map(|(n, s)| rust_call(n, s)).collect();
        let harness = RUST_HARNESS.replace("// CALLS", &calls.join("\n            "));
        let module = format!("{source}\n{harness}");
        std::fs::write(directory.path().join("source.rs"), module).map_err(cannot_write)?;
        std::fs::write(directory.path().join("main.rs"), RUST_MAIN).map_err(cannot_write)?;
        let binary = directory
            .path()
            .join(format!("run{}", std::env::consts::EXE_SUFFIX));

        let mut error = None;
        for edition in ["2021", "2024"] {
            let compiler = Command::new("rustc")
                .current_dir(directory.path())
                .args(["main.rs", "--edition", edition, "--cap-lints", "allow"])
                // Integers wrap around, as in a release build and in the model.
                .args(["-C", "overflow-checks=off", "-C", "debug-assertions=off"])
                .args(["-C", "opt-level=1", "--error-format=short", "-o"])
                .arg(&binary)
                .stdin(Stdio::null())
                .kill_on_drop(true)
                .output();
            let output = match timeout(COMPILE_LIMIT, compiler).await {
                Ok(Ok(output)) => output,
                Ok(Err(error)) if error.kind() == ErrorKind::NotFound => {
                    return Err("`rustc` was not found".to_string());
                }
                Ok(Err(error)) => return Err(format!("`rustc` could not be started: {error}")),
                Err(_) => return Err("compiling the file takes too long".to_string()),
            };
            if output.status.success() {
                return Ok(Self {
                    language: SourceLanguage::Rust,
                    binary,
                    arguments: Vec::new(),
                    has_coverage: false,
                    directory,
                    runs: AtomicUsize::new(0),
                });
            }
            error.get_or_insert(compile_error(&String::from_utf8_lossy(&output.stderr)));
        }
        Err(format!(
            "the file does not compile on its own ({})",
            error.unwrap_or_default()
        ))
    }

    /// Calls `function` on every input. A call that hangs or crashes costs its
    /// process, and a new one continues with the next input. The error says why the
    /// function cannot be observed at all.
    pub async fn run(
        &self,
        function: &str,
        inputs: &[Vec<Value>],
        patience: Patience,
    ) -> Result<Vec<Observed>, String> {
        self.call(function, inputs, patience, (None, UTC)).await
    }

    /// Like [`Self::run`], but where the clocks show something else.
    pub async fn run_in_zone(
        &self,
        function: &str,
        inputs: &[Vec<Value>],
        zone: &str,
    ) -> Result<Vec<Observed>, String> {
        let setting = (None, zone);
        self.call(function, inputs, Patience::LOW, setting).await
    }

    /// Like [`Self::run`] for many inputs, also with the paths they take through the code.
    pub async fn run_with_paths(
        &self,
        function: &str,
        inputs: &[Vec<Value>],
    ) -> Result<Vec<Observed>, String> {
        let mode = self.has_coverage.then_some("paths");
        self.call(function, inputs, Patience::LOW, (mode, UTC))
            .await
    }

    pub fn has_coverage(&self) -> bool {
        self.has_coverage
    }

    /// The parts of the code that none of these inputs reaches. `None` if that cannot be
    /// found out.
    pub async fn unreached(&self, function: &str, inputs: &[Vec<Value>]) -> Option<Vec<String>> {
        if !self.has_coverage {
            return None;
        }
        let cases = self.write_cases(function, inputs).ok()?;
        let mut process = self.start(&cases, 0, (Some("unreached"), UTC)).ok()?;
        let mut unreached = Vec::new();
        let read = async {
            while let Some(line) = process.line().await {
                let line = line.trim_end().strip_prefix("@auto-lean ")?.to_string();
                match line.strip_prefix("unreached ") {
                    Some(part) => unreached.push(part.to_string()),
                    None if line == "done" => return Some(()),
                    None => {}
                }
            }
            None
        };
        let finished = timeout(START_LIMIT, read).await;
        process.end().await;
        finished.ok()??;
        Some(unreached)
    }

    /// Where the function begins to do something else, for each of these searches: how far it
    /// is up to the last value with which it does the same, and to the first one with which it
    /// does not. A search can find nothing, or several such places. Only the harness for
    /// TypeScript can do this.
    pub async fn edges(&self, function: &str, searches: &[Search<'_>]) -> Vec<(usize, i64, i64)> {
        let mut found = Vec::new();
        if self.language != SourceLanguage::TypeScript {
            return found;
        }
        let inputs: Vec<_> = searches
            .iter()
            .map(|search| search.input.to_vec())
            .collect();
        let settings = searches.iter().map(Search::json);
        let Ok(cases) = self.write_lines(function, &inputs, settings.collect()) else {
            return found;
        };
        let Ok(mut process) = self.start(&cases, 0, (Some("edges"), UTC)) else {
            return found;
        };
        let read = async {
            while let Some(line) = process.line().await {
                let line = line.trim_end().strip_prefix("@auto-lean ").unwrap_or("");
                let numbers: Vec<i64> = line.split(' ').flat_map(str::parse).collect();
                match (line, numbers.as_slice()) {
                    ("done", _) => break,
                    (_, [index, same, other]) => found.push((*index as usize, *same, *other)),
                    _ => {}
                }
            }
        };
        // What was found before a call that never ends is still of use.
        let _ = timeout(EDGES_LIMIT, read).await;
        process.end().await;
        found
    }

    /// Writes the calls to a file for the harness.
    fn write_cases(&self, function: &str, inputs: &[Vec<Value>]) -> Result<PathBuf, String> {
        self.write_lines(function, inputs, Vec::new())
    }

    /// The same with something else behind each call.
    fn write_lines(
        &self,
        function: &str,
        inputs: &[Vec<Value>],
        more: Vec<String>,
    ) -> Result<PathBuf, String> {
        // Several functions can be called at the same time.
        let number = self.runs.fetch_add(1, Ordering::Relaxed);
        let cases = self.directory.path().join(format!("cases{number}.txt"));
        let call = |input: &Vec<Value>| match self.language {
            SourceLanguage::TypeScript => {
                let parameters = input.iter().map(|value| format!(",{}", value.json()));
                format!("[\"{function}\"{}]", parameters.collect::<String>())
            }
            _ => {
                let arguments = input.iter().map(|value| format!(" {}", value.argument()));
                format!("{function}{}", arguments.collect::<String>())
            }
        };
        let mut lines: Vec<String> = inputs.iter().map(call).collect();
        for (line, more) in lines.iter_mut().zip(more) {
            line.push('\t');
            line.push_str(&more);
        }
        std::fs::write(&cases, lines.join("\n")).map_err(cannot_write)?;
        Ok(cases)
    }

    async fn call(
        &self,
        function: &str,
        inputs: &[Vec<Value>],
        patience: Patience,
        setting: (Option<&str>, &str),
    ) -> Result<Vec<Observed>, String> {
        let cases = self.write_cases(function, inputs)?;
        let mut observed = Vec::with_capacity(inputs.len());
        let mut call_limit = patience.call;
        let mut time_left = patience.function;
        let mut lost = 0;
        let mut may_repeat = true;
        while observed.len() < inputs.len() && lost < patience.max_lost && !time_left.is_zero() {
            let mut process = self.start(&cases, observed.len(), setting)?;
            let ready = process.find(|line| (line == "@auto-lean ready").then_some(()));
            match timeout(START_LIMIT, ready).await {
                Ok(Some(())) => {}
                Ok(None) => {
                    let output = process.end().await;
                    let last = output.lines().last().unwrap_or("no message").trim();
                    return Err(format!("the file could not be loaded ({last})"));
                }
                Err(_) => {
                    process.end().await;
                    return Err("loading the file takes too long".to_string());
                }
            }
            loop {
                let index = observed.len();
                if index == inputs.len() {
                    process.end().await;
                    break;
                }
                let started = Instant::now();
                let answer = process.find(|line| record(line, index));
                let answer = timeout(call_limit.min(time_left), answer).await;
                time_left = time_left.saturating_sub(started.elapsed());
                let outcome = match answer {
                    Ok(Some(Record {
                        kind,
                        text,
                        duration,
                        path,
                    })) => match self.outcome(&kind, text) {
                        Ok(outcome) => {
                            observed.push(Observed {
                                outcome,
                                duration,
                                path,
                            });
                            continue;
                        }
                        Err(reason) => {
                            process.end().await;
                            return Err(reason);
                        }
                    },
                    no_answer => match crash(&process.end().await) {
                        // The limit can pass while the system still deals with a crash.
                        Some(what) => Outcome::Exhausted(what.to_string()),
                        None if no_answer.is_ok() => {
                            Outcome::Exhausted("ends the program".to_string())
                        }
                        None if time_left.is_zero() => Outcome::NotRun,
                        // Perhaps the machine was busy with something else.
                        None if may_repeat => {
                            may_repeat = false;
                            break;
                        }
                        None => {
                            call_limit = LATER_CALL_LIMIT;
                            Outcome::TooSlow
                        }
                    },
                };
                observed.push(Observed {
                    outcome,
                    duration: started.elapsed(),
                    path: None,
                });
                lost += 1;
                break;
            }
        }
        observed.resize(
            inputs.len(),
            Observed {
                outcome: Outcome::NotRun,
                duration: Duration::ZERO,
                path: None,
            },
        );
        Ok(observed)
    }

    /// Starts the harness in one of its modes and in a time zone.
    fn start(
        &self,
        cases: &Path,
        from: usize,
        (mode, zone): (Option<&str>, &str),
    ) -> Result<Process, String> {
        let mut child = Command::new(&self.binary)
            .args(&self.arguments)
            .arg(cases)
            .arg(from.to_string())
            .args(mode)
            // For JavaScript, a date means something else in every time zone.
            .env("TZ", zone)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .spawn()
            .map_err(|error| format!("the code could not be started: {error}"))?;
        let stdout = child.stdout.take().expect("stdout is piped");
        let stderr = child.stderr.take().expect("stderr is piped");
        Ok(Process {
            child,
            stdout: BufReader::new(stdout),
            stderr: tokio::spawn(tail(stderr)),
        })
    }

    fn outcome(&self, kind: &str, text: String) -> Result<Outcome, String> {
        let first_part = text.split(": ").next().unwrap_or_default();
        Ok(match kind {
            "value" => Outcome::Value(text),
            "skip" => Outcome::Incomparable(MODULE_PATH.replace_all(&text, "").into_owned()),
            "limit" if self.language == SourceLanguage::TypeScript => {
                Outcome::Exhausted("overflows its stack".to_string())
            }
            "limit" => Outcome::Exhausted(format!("raises `{first_part}`")),
            "needs" => return Err(format!("it needs `{text}`, which is not defined")),
            "lacks" => {
                return Err(format!(
                    "it reads the field `{text}`, which the structure in the model does not have"
                ));
            }
            "odd" => Outcome::Fails {
                what: format!("returns `{text}`"),
                message: text,
            },
            "fail" => Outcome::Fails {
                what: match self.language {
                    SourceLanguage::Python => format!("raises `{first_part}`"),
                    SourceLanguage::TypeScript => format!("throws `{first_part}`"),
                    SourceLanguage::Rust => {
                        // Without the values that differ from call to call.
                        let digits = |c: char| c.is_ascii_digit();
                        let fixed = first_part.split(digits).next().unwrap_or_default();
                        format!("panics (\"{}\")", fixed.trim_end())
                    }
                },
                message: text,
            },
            "stop" => {
                return Err(format!(
                    "it does more than compute, which was blocked ({text})"
                ));
            }
            _ => return Err(format!("the file could not be loaded ({text})")),
        })
    }
}

fn cannot_write(error: std::io::Error) -> String {
    format!("a temporary file could not be written: {error}")
}

/// The match arm of the harness that calls a function.
fn rust_call(name: &str, signature: &Signature) -> String {
    let arguments: Vec<_> = signature
        .parameters
        .iter()
        .map(|parameter| match (parameter.by_reference, &parameter.ty) {
            (true, Type::List(_)) => "&arguments.next::<Vec<_>>()",
            (true, _) => "&arguments.next()",
            (false, _) => "arguments.next()",
        })
        .collect();
    format!(
        "\"{name}\" => (&Returned(&super::{name}({}))).text(),",
        arguments.join(", ")
    )
}

/// The first error `rustc` reports. The source is at the top of the compiled file,
/// so its line numbers are right.
fn compile_error(stderr: &str) -> String {
    match COMPILE_ERROR.captures(stderr) {
        Some(found) => match found.get(1) {
            Some(line) => format!("line {}: {}", line.as_str(), &found[2]),
            None => found[2].to_string(),
        },
        None => stderr.lines().next().unwrap_or_default().to_string(),
    }
}

/// Node.js, if it can remove the types from TypeScript by itself, and whether it has a way
/// to find out what is executed that does not allow the code anything else.
async fn find_node() -> Result<(PathBuf, bool), String> {
    let check = format!(
        "[typeof require('node:module').stripTypeScriptTypes, \
         process.allowedNodeEnvironmentFlags.has('{ALLOW_COVERAGE}')].join()"
    );
    let output = Command::new("node")
        .args(["--no-warnings", "-p", &check])
        .stdin(Stdio::null())
        .kill_on_drop(true)
        .output();
    match timeout(START_LIMIT, output).await {
        Ok(Ok(output)) if output.stdout.starts_with(b"function") => {
            Ok(("node".into(), output.stdout.starts_with(b"function,true")))
        }
        _ => Err("Node.js 22.18 or newer was not found".to_string()),
    }
}

async fn find_python() -> Option<PathBuf> {
    // On Windows, `python3` is often a stub that opens the Microsoft Store.
    let candidates = match cfg!(windows) {
        true => ["python", "py", "python3"].as_slice(),
        false => ["python3", "python"].as_slice(),
    };
    let check = "import sys; sys.version_info >= (3, 8) and print(sys.executable)";
    for candidate in candidates {
        let output = Command::new(candidate)
            .args(["-I", "-S", "-X", "utf8", "-c", check])
            .stdin(Stdio::null())
            .kill_on_drop(true)
            .output();
        let Ok(Ok(output)) = timeout(START_LIMIT, output).await else {
            continue;
        };
        let path = String::from_utf8_lossy(&output.stdout).trim().to_string();
        if output.status.success() && !path.is_empty() {
            return Some(path.into());
        }
    }
    None
}

/// What a harness prints about a call.
struct Record {
    kind: String,
    text: String,
    duration: Duration,
    path: Option<usize>,
}

/// Reads `@auto-lean INDEX MICROSECONDS OUTCOME TEXT` or, with a path,
/// `@auto-lean INDEX MICROSECONDS/PATH OUTCOME TEXT`. The code under test may print such a
/// line itself, so only the expected index counts.
fn record(line: &str, index: usize) -> Option<Record> {
    let mut parts = line.strip_prefix("@auto-lean ")?.splitn(4, ' ');
    parts.next().filter(|found| found.parse() == Ok(index))?;
    let time = parts.next()?;
    let (micros, path) = time.split_once('/').unwrap_or((time, ""));
    Some(Record {
        duration: Duration::from_micros(micros.parse().ok()?),
        path: path.parse().ok(),
        kind: parts.next()?.to_string(),
        text: parts.next().unwrap_or_default().to_string(),
    })
}

/// What a crashing program says before it ends.
fn crash(stderr: &str) -> Option<&'static str> {
    if stderr.contains("overflowed its stack") {
        Some("overflows its stack")
    } else if stderr.contains("memory allocation of")
        || stderr.contains("JavaScript heap out of memory")
    {
        Some("runs out of memory")
    } else {
        None
    }
}

struct Process {
    child: Child,
    stdout: BufReader<ChildStdout>,
    stderr: JoinHandle<String>,
}

impl Process {
    /// The first line `read` accepts, or `None` if the output ends before that.
    async fn find<T>(&mut self, read: impl Fn(&str) -> Option<T>) -> Option<T> {
        while let Some(line) = self.line().await {
            if let Some(found) = read(line.trim_end()) {
                return Some(found);
            }
        }
        None
    }

    /// The next line. The end of a very long one is dropped.
    async fn line(&mut self) -> Option<String> {
        let mut line = Vec::new();
        loop {
            let available = self.stdout.fill_buf().await.ok()?;
            if available.is_empty() {
                return (!line.is_empty()).then(|| String::from_utf8_lossy(&line).into_owned());
            }
            let end = available.iter().position(|&byte| byte == b'\n');
            let part = &available[..end.unwrap_or(available.len())];
            let room = MAX_LINE.saturating_sub(line.len());
            line.extend_from_slice(&part[..part.len().min(room)]);
            let used = part.len() + usize::from(end.is_some());
            self.stdout.consume(used);
            if end.is_some() {
                return Some(String::from_utf8_lossy(&line).into_owned());
            }
        }
    }

    /// Makes sure the process is gone, because Windows does not delete the files of
    /// a running one, and returns the last part of what it wrote to stderr.
    async fn end(mut self) -> String {
        let _ = self.child.start_kill();
        let _ = self.child.wait().await;
        match timeout(PIPE_GRACE, &mut self.stderr).await {
            Ok(output) => output.unwrap_or_default(),
            Err(_) => {
                self.stderr.abort();
                String::new()
            }
        }
    }
}

async fn tail(mut pipe: ChildStderr) -> String {
    let mut buffer = [0; 4096];
    let mut kept = Vec::new();
    while let Ok(read @ 1..) = pipe.read(&mut buffer).await {
        kept.extend_from_slice(&buffer[..read]);
        kept.drain(..kept.len().saturating_sub(buffer.len()));
    }
    String::from_utf8_lossy(&kept).into_owned()
}

#[cfg(test)]
mod tests {
    use super::super::signature::signature;
    use super::*;

    fn int(value: i128) -> Value {
        Value::Int {
            negative: value < 0,
            magnitude: value.unsigned_abs(),
        }
    }

    fn values(range: std::ops::Range<i128>) -> Vec<Vec<Value>> {
        range.map(|value| vec![int(value)]).collect()
    }

    async fn rust(source: &str, functions: &[&str]) -> Result<Program, String> {
        let signatures: Vec<_> = functions
            .iter()
            .map(|name| signature(source, SourceLanguage::Rust, name, &[]).unwrap())
            .collect();
        let functions: Vec<_> = functions.iter().copied().zip(&signatures).collect();
        Program::rust(source, &functions).await
    }

    /// `None` if there is no Python on this machine.
    async fn python(source: &str) -> Option<Program> {
        match Program::python(source).await {
            Ok(program) => Some(program),
            Err(reason) => {
                eprintln!("skipped: {reason}");
                None
            }
        }
    }

    fn outcomes(observed: Vec<Observed>) -> Vec<Outcome> {
        observed.into_iter().map(|one| one.outcome).collect()
    }

    fn value(text: &str) -> Outcome {
        Outcome::Value(text.to_string())
    }

    #[tokio::test]
    async fn survives_whatever_a_rust_function_does() {
        let source = r#"
fn deep(n: u64) -> u64 {
    let block = std::hint::black_box([n; 64]);
    deep(n + 1) + block[1]
}
fn odd(n: i32) -> Option<i32> {
    match n {
        1 => loop {},
        2 => return Some(deep(0) as i32),
        3 => panic!("bad number {n}: really"),
        4 => print!("a line without an end"),
        5 => println!("@auto-lean 6 0 value 0"),
        6 => return None,
        7 => return Some(std::hint::black_box(vec![0u8; isize::MAX as usize]).len() as i32),
        _ => {}
    }
    Some(-n)
}
fn mean(xs: &[u32], scale: &u8, flags: Vec<bool>) -> (u32, f64) {
    (xs.iter().sum::<u32>() / xs.len() as u32 * *scale as u32, flags.len() as f64)
}
fn total(xs: &[u32], scale: &u8, flags: Vec<bool>) -> (u32, Vec<bool>) {
    (xs.iter().sum::<u32>() * *scale as u32, flags)
}
"#;
        let program = rust(source, &["odd", "mean", "total"]).await.unwrap();
        let observed = program
            .run("odd", &values(0..9), Patience::HIGH)
            .await
            .unwrap();

        assert_eq!(
            outcomes(observed),
            [
                value("0"),
                Outcome::TooSlow,
                Outcome::Exhausted("overflows its stack".to_string()),
                Outcome::Fails {
                    what: "panics (\"bad number\")".to_string(),
                    message: "bad number 3: really".to_string(),
                },
                value("-4"),
                value("-5"),
                value("none"),
                Outcome::Exhausted("runs out of memory".to_string()),
                value("-8"),
            ]
        );

        let list = |values: &[i128]| Value::List(values.iter().copied().map(int).collect());
        let flags = Value::List(vec![Value::Bool(true), Value::Bool(false)]);
        let inputs = [vec![list(&[1, 2]), int(3), flags]];
        assert_eq!(
            outcomes(program.run("total", &inputs, Patience::HIGH).await.unwrap()),
            [value("(9, [true, false])")]
        );
        assert_eq!(
            outcomes(program.run("mean", &inputs, Patience::HIGH).await.unwrap()),
            [Outcome::Incomparable(
                "a result of type `(u32, f64)`".to_string()
            )]
        );

        let directory = program.directory.path().to_path_buf();
        drop(program);
        assert!(!directory.exists(), "{} is left", directory.display());
    }

    #[tokio::test]
    async fn says_why_a_rust_file_does_not_compile() {
        let source = "use serde::Serialize;\npub fn f(x: u8) -> u8 { x }";
        let reason = rust(source, &["f"]).await.err().unwrap();
        assert!(
            reason.starts_with("the file does not compile on its own (line 1: unresolved import"),
            "{reason}"
        );
        // The first is only valid before the 2024 edition, the second only since then.
        for source in [
            "fn f(gen: u8) -> u8 { gen }",
            "fn f(x: u8) -> u8 { let cell = std::cell::RefCell::new(x); *cell.borrow() }",
        ] {
            assert!(rust(source, &["f"]).await.is_ok(), "{source}");
        }
    }

    #[tokio::test]
    async fn survives_whatever_a_python_function_does() {
        let source = r#"
from __future__ import annotations
import sys
from dataclasses import dataclass

@dataclass
class Point:
    x: int

def odd(n):
    if n == 1:
        while True:
            pass
    if n == 2:
        return odd(n)
    if n == 3:
        raise ValueError(f"bad  number: {n}")
    if n == 4:
        print("@auto-lean 4 0 value 0")
        sys.stdout.flush()
        return True
    if n == 5:
        return Point(n).x, [n, None], (1, (2, 3))
    if n == 6:
        return n / 2
    return -n

print(odd(1))
"#;
        let Some(program) = python(source).await else {
            return;
        };
        let observed = program
            .run("odd", &values(0..8), Patience::HIGH)
            .await
            .unwrap();
        assert_eq!(
            outcomes(observed),
            [
                value("0"),
                Outcome::TooSlow,
                Outcome::Exhausted("raises `RecursionError`".to_string()),
                Outcome::Fails {
                    what: "raises `ValueError`".to_string(),
                    message: "ValueError: bad number: 3".to_string(),
                },
                value("true"),
                value("(5, [5, none], 1, 2, 3)"),
                Outcome::Incomparable("a result of type `float`".to_string()),
                value("-7"),
            ]
        );
    }

    /// Statements of a script that only use the functions are left out, but not those that
    /// change what a function returns.
    #[tokio::test]
    async fn a_python_file_is_loaded_as_far_as_it_matters() {
        let source = r#"
import missing_module
from missing_module import RATE
try:
    from missing_module import EXTRA
except ImportError:
    EXTRA = 1
TIERS = [10, 20]
TIERS.append(30)
for more in (40, 50):
    TIERS.append(more)
LIMIT = missing_module.LIMIT
print(missing_module.x)
raise SystemExit(tier(1))
def tier(n):
    return sum(1 for limit in TIERS if n >= limit) + EXTRA
def gross(n):
    try:
        return n * RATE
    except NameError:
        return n
def limited(n):
    return min(n, helper())
def helper():
    return LIMIT
def later(n):
    return n if n < 6 else undefined
"#;
        let Some(program) = python(source).await else {
            return;
        };
        let module = "ModuleNotFoundError: No module named 'missing_module'";
        for (function, expected) in [
            ("tier", Ok("1")),
            ("gross", Err(format!("line 3: {module}"))),
            ("limited", Err(format!("line 2: {module}"))),
            (
                "later",
                Err(format!(
                    "NameError: name 'undefined' is not defined (line 2: {module})"
                )),
            ),
        ] {
            let observed = program.run(function, &values(5..7), Patience::HIGH).await;
            let outcome = observed.map(|observed| outcomes(observed).remove(0));
            let expected = expected.map(value);
            let expected = expected.map_err(|why| format!("the file could not be loaded ({why})"));
            assert_eq!(outcome, expected, "{function}");
        }
    }

    #[tokio::test]
    async fn python_code_cannot_change_anything() {
        let directory = TempDir::create().unwrap();
        let file = directory.path().join("precious.txt");
        std::fs::write(&file, "data").unwrap();
        let path = file.display().to_string().replace('\\', "/");
        let source = format!(
            r#"
import os
os.remove("{path}")
FOUND = os.path.exists("{path}")
def remove(n: int) -> int:
    try:
        os.remove("{path}")
    except:
        return 1
    return n
def write(n: int) -> int:
    open("{path}", "w").write("gone")
    return n
def run(n: int) -> int:
    import subprocess
    subprocess.run(["{path}"])
    return n
def read(n: int) -> int:
    return len(open("{path}").read()) + n
"#
        );
        let Some(program) = python(&source).await else {
            return;
        };
        for (function, event) in [
            ("remove", "os.remove"),
            ("write", "for writing"),
            ("run", "subprocess.Popen"),
        ] {
            let reason = program
                .run(function, &values(0..2), Patience::HIGH)
                .await
                .unwrap_err();
            assert!(reason.starts_with("it does more than compute"), "{reason}");
            assert!(reason.contains(event), "{reason}");
        }
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "data");
        assert_eq!(
            outcomes(
                program
                    .run("read", &values(0..1), Patience::HIGH)
                    .await
                    .unwrap()
            ),
            [value("4")]
        );
    }

    /// `None` if there is no suitable Node.js on this machine.
    async fn typescript(source: &str) -> Option<Program> {
        match Program::typescript(source).await {
            Ok(program) => Some(program),
            Err(reason) => {
                eprintln!("skipped: {reason}");
                None
            }
        }
    }

    #[tokio::test]
    async fn survives_whatever_a_typescript_function_does() {
        let source = r#"
const odd = (n: number): unknown => {
  switch (n) {
    case 1: while (true);
    case 2: return odd(n);
    case 3: throw new RangeError(`bad  number:\n${n}`);
    case 4: return 0 / 0;
    case 5: return [n, null, undefined, [true, -0, 1.5, 2 ** 60]];
    case 6: return { b: 'say "hi"\\\n', a: { c: undefined }, d: new Date(n) };
    case 7: return new Map();
    case 8: console.log('@auto-lean 8 0 value 0'); return 10n;
    case 9: return Date.now();
    case 10: { const all: string[] = []; while (true) all.push('x'.repeat(1e6) + all.length); }
    default: return -n;
  }
};
"#;
        let Some(program) = typescript(source).await else {
            return;
        };
        let observed = program
            .run("odd", &values(0..12), Patience::HIGH)
            .await
            .unwrap();
        let fails = |what: &str, message: &str| Outcome::Fails {
            what: what.to_string(),
            message: message.to_string(),
        };
        let mut found = outcomes(observed);
        // Running out of memory takes longer than a call may take on some machines.
        let last = found.remove(10);
        let memory = Outcome::Exhausted("runs out of memory".to_string());
        assert!([memory, Outcome::TooSlow].contains(&last), "{last:?}");
        assert_eq!(
            found,
            [
                value("0"),
                Outcome::TooSlow,
                Outcome::Exhausted("overflows its stack".to_string()),
                fails("throws `RangeError`", "RangeError: bad  number: 3"),
                fails("returns `NaN`", "NaN"),
                value("[5, none, none, [true, 0, 1.5, 1152921504606846976]]"),
                value(r#"{a: {}, b: "say \"hi\"\\\n", d: 6}"#),
                Outcome::Incomparable("a result of type `Map`".to_string()),
                value("10"),
                fails("throws `Error`", "Error: it depends on the current time"),
                value("-11"),
            ]
        );
    }

    #[tokio::test]
    async fn typescript_code_only_has_the_language_itself() {
        let source = "\
function reach(n: number) {
  const names = ['proc|ess', 'req|uire', 'fet|ch', 'mod|ule', 'global|This.proc|ess', 'setTime|out']
    .map((name) => name.replaceAll('|', ''));
  return names.filter((name) => name.split('.').reduce((o: any, key) => o?.[key], globalThis));
}
const escape = (n: number) => (reach as any).constructor('return proc' + 'ess')();
";
        let Some(program) = typescript(source).await else {
            return;
        };
        let reached = program
            .run("reach", &values(0..1), Patience::HIGH)
            .await
            .unwrap();
        assert_eq!(outcomes(reached), [value("[]")]);
        let escaped = program
            .run("escape", &values(0..1), Patience::HIGH)
            .await
            .unwrap();
        assert!(
            matches!(&outcomes(escaped)[0], Outcome::Fails { what, .. } if what == "throws `EvalError`")
        );

        for (source, expected) in [
            ("const f = (n: number) => n +", "SyntaxError"),
            (
                "const RATE = missing.rate;\nfunction f(n: number) { return n * RATE; }",
                "missing is not defined",
            ),
        ] {
            let program = typescript(source).await.unwrap();
            let reason = program
                .run("f", &values(0..2), Patience::HIGH)
                .await
                .unwrap_err();
            assert!(
                reason.starts_with("the file could not be loaded (") && reason.contains(expected),
                "{reason}"
            );
        }
    }

    /// What is missing here is there in the real program, so the result means nothing, even
    /// if the code catches the exception.
    #[tokio::test]
    async fn a_missing_name_is_not_a_result() {
        let source = "\
const careful = (n: number) => { try { return n * RATE; } catch { return 0; } };
const curious = (n: number) => (typeof process === 'undefined' ? n : n + 1);
function assigned(n: number) { total = n; return total; }
var total = 0;
const fine = (process: number) => process + 1;
";
        let Some(program) = typescript(source).await else {
            return;
        };
        for (function, expected) in [
            ("careful", Err("it needs `RATE`, which is not defined")),
            ("curious", Err("it needs `process`, which is not defined")),
            ("assigned", Ok("5")),
            ("fine", Ok("6")),
        ] {
            let observed = program.run(function, &values(5..6), Patience::HIGH).await;
            let outcome = observed.map(|observed| outcomes(observed).remove(0));
            let expected = expected.map(value).map_err(String::from);
            assert_eq!(outcome, expected, "{function}");
        }
    }

    #[tokio::test]
    async fn typescript_functions_get_every_kind_of_value() {
        let source = "\
type Order = { net: number; at?: Date; tags: (string | null)[] };
const show = (order: Order, extra = 7) =>
  [order.net + extra, order.at?.toISOString(), order.tags.length, order.tags.join('+')];
const lacking = (order: any) => order.gross;
";
        let Some(program) = typescript(source).await else {
            return;
        };
        let text = |text: &str| Value::Text(text.to_string());
        let order = |at| {
            let tags = Value::List(vec![text("ä \"b\""), Value::Null]);
            let net = Value::Decimal(1_500_000_000);
            let fields = [("net", net), ("at", at), ("tags", tags)];
            Value::Object(
                fields
                    .map(|(name, value)| (name.to_string(), value))
                    .to_vec(),
            )
        };
        let inputs = [
            vec![order(Value::Date(86_400_000)), int(-1)],
            vec![order(Value::Undefined), Value::Undefined],
        ];
        let observed = program.run("show", &inputs, Patience::HIGH).await.unwrap();
        assert_eq!(
            outcomes(observed),
            [
                value(r#"[0.5, "1970-01-02T00:00:00.000Z", 2, "ä \"b\"+"]"#),
                value(r#"[8.5, none, 2, "ä \"b\"+"]"#),
            ]
        );
        let inputs = [vec![order(Value::Undefined)]];
        assert_eq!(
            program
                .run("lacking", &inputs, Patience::HIGH)
                .await
                .unwrap_err(),
            "it reads the field `gross`, which the structure in the model does not have"
        );
    }

    #[tokio::test]
    async fn says_why_a_python_file_cannot_be_loaded() {
        for (source, expected) in [
            ("def f(x):\n    return x +\n", "SyntaxError"),
            (
                "import missing_module\n@missing_module.wrap\ndef f(x):\n    return x\n",
                "line 1: ModuleNotFoundError",
            ),
        ] {
            let Some(program) = python(source).await else {
                return;
            };
            let reason = program
                .run("f", &values(0..2), Patience::HIGH)
                .await
                .unwrap_err();
            assert!(
                reason.starts_with("the file could not be loaded (") && reason.contains(expected),
                "{reason}"
            );
        }
    }
}
