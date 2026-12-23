//! Command-line interface: `auto-lean verify | solve | prove-code | list | guide`.

use std::fmt::Display;
use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, anyhow};
use clap::{Args, Parser, Subcommand, ValueEnum};
use console::{StyledObject, style};
use serde::Serialize;

use auto_lean::agent::llm::{
    AnthropicProvider, FoundryProvider, LlmProvider, MockProvider, OpenAiProvider,
};
use auto_lean::agent::prompts::{clip, count};
use auto_lean::agent::{
    DEFAULT_MAX_ITERS, Rejection, SolveConfig, SolveEvent, SolveReport, Solver,
};
use auto_lean::lean::guard;
use auto_lean::lean::{
    AuditOutcome, LeanDiagnostic, LeanOutput, LeanRunner, Severity, Spec, Target, Violation,
};
use auto_lean::translator::check::{CheckStatus, CheckedTheorem, CodeCheck, check_code};
use auto_lean::translator::imports::Project;
use auto_lean::translator::list::{Calculation, calculations, source_files};
use auto_lean::translator::{
    Caveat, Compared, ComparedFunction, Comparison, Differences, Mismatch, SourceLanguage,
    SpecProblem, TranslateEvent, Translation, Translator, choose_function,
};

/// Environment variable naming the script the `mock` provider replays.
const MOCK_SCRIPT_ENV: &str = "AUTO_LEAN_MOCK_SCRIPT";

/// How a coding agent can use this tool with its own language model. The front matter
/// makes it a skill for agents that support those.
const GUIDE: &str = include_str!("../skills/auto-lean/SKILL.md");
/// What the guide only mentions, because few proofs need it.
const ROUNDING: &str = include_str!("../skills/auto-lean/rounding.lean");

/// How many parts of the code that no input reached are listed in the verdict.
const MAX_PARTS: usize = 3;
/// Lines of a diagnostic shown before the rest is elided (see `--verbose`).
const EXCERPT_LINES: usize = 14;

const EXIT_NOT_VERIFIED: u8 = 1;
const EXIT_ERROR: u8 = 2;

/// How long stopping may take before the program ends without tidying up.
const STOP_LIMIT: Duration = Duration::from_secs(2);

/// Like the macros of the standard library, but nobody has to read to the end, so
/// `auto-lean list | head` is fine.
macro_rules! print {
    ($($text:tt)*) => { printed(write!(std::io::stdout(), $($text)*)) };
}
macro_rules! println {
    ($($text:tt)*) => { printed(writeln!(std::io::stdout(), $($text)*)) };
}
macro_rules! eprint {
    ($($text:tt)*) => { printed(write!(std::io::stderr(), $($text)*)) };
}
macro_rules! eprintln {
    ($($text:tt)*) => { printed(writeln!(std::io::stderr(), $($text)*)) };
}

fn printed(result: std::io::Result<()>) {
    if let Err(error) = result {
        let unread = error.kind() == ErrorKind::BrokenPipe;
        assert!(unread, "failed to print: {error}");
    }
}

#[derive(Parser)]
#[command(
    name = "auto-lean",
    version,
    about = "Prove Lean 4 theorems and verify pure Python, Rust and TypeScript functions with an LLM in a compiler-feedback loop",
    after_help = "Coding agents: run `auto-lean guide` first.\n\
                  Exit status: 0 = verified, 1 = not verified, 2 = error.\n\
                  Environment: ANTHROPIC_API_KEY, OPENAI_API_KEY, OPENAI_BASE_URL, \
                  FOUNDRY_RESOURCE_ENDPOINT, FOUNDRY_API_KEY, AUTO_LEAN_LEAN_BIN."
)]
struct Cli {
    #[command(subcommand)]
    command: Command,

    /// Path to the `lean` binary [env: AUTO_LEAN_LEAN_BIN] [default: lean]
    #[arg(long, global = true, value_name = "PATH")]
    lean_bin: Option<PathBuf>,

    /// Seconds before a single Lean invocation is stopped
    #[arg(long, global = true, value_name = "SECS", default_value_t = 30, value_parser = clap::value_parser!(u64).range(1..))]
    timeout: u64,

    /// Show Lean's diagnostics in full instead of an excerpt
    #[arg(long, short, global = true)]
    verbose: bool,
}

#[derive(Subcommand)]
enum Command {
    /// Run the anti-cheat guard and `lean` on a file and report the result
    Verify {
        /// Lean file to check
        path: PathBuf,
        /// Original file with `sorry` holes: also check that its statements were
        /// kept intact and that the proofs only use standard axioms
        #[arg(long, value_name = "PATH")]
        spec: Option<PathBuf>,
        /// Python, Rust, TypeScript or JavaScript file the Lean file is about: also check
        /// that its models do what the code does, by running both on the same inputs
        #[arg(long, value_name = "PATH")]
        source: Option<PathBuf>,
        /// With --source: do not run the source code. Without the comparison, the result is
        /// NOT COMPARED at best
        #[arg(long, requires = "source")]
        no_run: bool,
        /// Print the report as JSON
        #[arg(long)]
        json: bool,
    },

    /// Prove every `sorry` in a Lean file
    Solve {
        /// Lean file containing theorems with `sorry`
        path: PathBuf,
        #[command(flatten)]
        options: ProverOptions,
    },

    /// Translate a pure Python, Rust, TypeScript or JavaScript function to Lean 4 and prove its invariants
    ProveCode {
        /// Source file containing the function
        path: PathBuf,
        /// The function to translate, if the file has several
        #[arg(long, value_name = "NAME")]
        function: Option<String>,
        /// Stop after generating the Lean spec (theorems still end in `sorry`)
        #[arg(long)]
        spec_only: bool,
        /// Do not run the source code. By default, its functions are called with
        /// thousands of inputs to check that the Lean model returns the same results
        #[arg(long)]
        no_run: bool,
        #[command(flatten)]
        options: ProverOptions,
    },

    /// List the functions of a project that calculate something and can be checked
    List {
        /// Files or directories to look through
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
        /// Also list functions that probably cannot be checked as they are, and why
        #[arg(long)]
        all: bool,
        /// Print the list as JSON
        #[arg(long)]
        json: bool,
    },

    /// Print instructions for coding agents, which write the proofs themselves and have
    /// them checked with `verify --source`
    Guide {
        /// Print something else that the instructions refer to
        #[arg(value_enum)]
        topic: Option<Topic>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum Topic {
    /// A Lean model of JavaScript's rounding, to be copied into a proof
    Rounding,
}

#[derive(Args)]
struct ProverOptions {
    /// Maximum number of proof attempts
    #[arg(long, value_name = "N", default_value_t = DEFAULT_MAX_ITERS, value_parser = parse_iterations)]
    max_iters: usize,

    /// Which model API to use
    #[arg(long, value_enum, default_value_t = ProviderKind::Anthropic)]
    provider: ProviderKind,

    /// Model name [default: claude-opus-5-5 for anthropic, gpt-6.2-astra for openai; required for foundry, where it is the deployment name]
    #[arg(long, value_name = "NAME")]
    model: Option<String>,

    /// Write the resulting Lean file here instead of printing it
    #[arg(long, value_name = "PATH")]
    out: Option<PathBuf>,

    /// Skip the final `#print axioms` check of the proven theorems
    #[arg(long)]
    no_axiom_audit: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum ProviderKind {
    /// Claude via the Anthropic API (ANTHROPIC_API_KEY)
    Anthropic,
    /// OpenAI, or any OpenAI-compatible server via OPENAI_BASE_URL (OPENAI_API_KEY)
    Openai,
    /// A deployment in Microsoft Foundry, Claude or OpenAI-compatible; name it with --model (FOUNDRY_RESOURCE_ENDPOINT, FOUNDRY_API_KEY)
    Foundry,
    /// Replay canned replies from the file named by AUTO_LEAN_MOCK_SCRIPT (offline demos and tests)
    Mock,
}

fn parse_iterations(value: &str) -> Result<usize, String> {
    match value.parse::<usize>() {
        Ok(n) if n >= 1 => Ok(n),
        _ => Err("must be a whole number of at least 1".to_string()),
    }
}

#[tokio::main]
async fn main() -> ExitCode {
    let cli = Cli::parse();
    let result = tokio::select! {
        // Ctrl+C ends Lean as well, which must not look like a failed proof.
        biased;
        // Giving up the work ends Lean and the code under test and deletes their files.
        Ok(signal) = tokio::spawn(stopped()) => end_by(signal),
        result = run(cli) => result,
    };
    match result {
        Ok(code) => code,
        Err(error) => {
            eprintln!("{} {error:#}", red("error:").bold());
            ExitCode::from(EXIT_ERROR)
        }
    }
}

/// Waits until the program is told to stop, with Ctrl+C or because its time is up, and
/// returns the signal for that.
async fn stopped() -> i32 {
    #[cfg(unix)]
    let terminated = async {
        use tokio::signal::unix::{SignalKind, signal};
        signal(SignalKind::terminate()).ok()?.recv().await
    };
    #[cfg(not(unix))]
    let terminated = std::future::pending::<Option<()>>();
    let signal = tokio::select! {
        Ok(()) = tokio::signal::ctrl_c() => 2,
        Some(()) = terminated => 15,
        else => std::future::pending().await,
    };
    std::thread::spawn(move || {
        std::thread::sleep(STOP_LIMIT);
        end_by(signal)
    });
    signal
}

/// Ends the program by the signal it got. A shell only leaves a loop after Ctrl+C if that is
/// what ended the program in it; an exit code is not enough.
fn end_by(signal: i32) -> ! {
    #[cfg(unix)]
    // SAFETY: this takes back the handler and has no other effect on the program.
    unsafe {
        libc::signal(signal, libc::SIG_DFL);
        libc::raise(signal);
    }
    std::process::exit(128 + signal)
}

async fn run(cli: Cli) -> Result<ExitCode> {
    let mut runner = LeanRunner::new().with_timeout(Duration::from_secs(cli.timeout));
    if let Some(binary) = cli.lean_bin {
        runner = runner.with_binary(binary);
    }
    let app = App {
        runner,
        verbose: cli.verbose,
    };

    match cli.command {
        Command::Verify {
            path,
            spec,
            source: Some(source),
            no_run,
            json,
        } => {
            let files = (path.as_path(), source.as_path(), spec.as_deref());
            app.verify_code(files, no_run, json).await
        }
        Command::Verify {
            path, spec, json, ..
        } => app.verify(&path, spec.as_deref(), json).await,
        Command::Solve { path, options } => app.solve(&path, &options).await,
        // On a thread of its own, so that it can be stopped at any time.
        Command::List { paths, all, json } => {
            tokio::task::spawn_blocking(move || list(&paths, all, json)).await?
        }
        Command::Guide { topic } => {
            print!("{}", topic.map_or(GUIDE, |Topic::Rounding| ROUNDING));
            Ok(ExitCode::SUCCESS)
        }
        Command::ProveCode {
            path,
            function,
            spec_only,
            no_run,
            options,
        } => {
            app.prove_code(&path, function, spec_only, no_run, &options)
                .await
        }
    }
}

/// A calculation and the file it is in, as printed by `list --json`.
#[derive(Serialize)]
struct Listed {
    file: String,
    #[serde(flatten)]
    calculation: Calculation,
}

fn list(paths: &[PathBuf], all: bool, json: bool) -> Result<ExitCode> {
    let mut files = Vec::new();
    // Like the folder of a database in a container, which belongs to somebody else.
    let mut unreadable = Vec::new();
    for path in paths {
        let below = source_files(path, &mut unreadable);
        files.extend(below.with_context(|| format!("failed to read {}", path.display()))?);
    }
    let shown = |path: &Path| path.strip_prefix(".").unwrap_or(path).display().to_string();
    let mut found = Vec::new();
    let mut project = Project::default();
    let mut read = 0;
    for file in &files {
        let language = SourceLanguage::from_path(file)?;
        let source = match std::fs::read(file) {
            Err(error) if !paths.contains(file) => {
                unreadable.push((file.clone(), error));
                continue;
            }
            source => source.with_context(|| format!("failed to read {}", file.display()))?,
        };
        read += 1;
        let source = String::from_utf8_lossy(&source);
        let mut calculations = calculations(&source, language);
        if calculations.iter().any(|one| one.obstacle.is_some()) {
            // Perhaps what is missing is in another file.
            let complete = with_imports(&mut project, file, &source, language);
            let again = auto_lean::translator::list::calculations(&complete, language);
            for calculation in &mut calculations {
                let mut again = again.iter();
                if let Some(same) = again.find(|other| other.name == calculation.name) {
                    calculation.obstacle.clone_from(&same.obstacle);
                }
            }
        }
        let file = shown(file);
        found.extend(calculations.into_iter().map(|calculation| Listed {
            file: file.clone(),
            calculation,
        }));
    }
    for (path, error) in &unreadable {
        let warning = yellow("warning:").bold();
        eprintln!("{warning} failed to read {}: {error}", shown(path));
    }
    let total = found.len();
    let is_ready = |listed: &Listed| listed.calculation.obstacle.is_none();
    let ready = found.iter().filter(|listed| is_ready(listed)).count();
    found.retain(|listed| all || is_ready(listed));
    if json {
        println!("{}", serde_json::to_string_pretty(&found)?);
        return Ok(ExitCode::SUCCESS);
    }

    let mut file = "";
    for listed in &found {
        if listed.file != file {
            file = &listed.file;
            println!("{}", style(file).bold());
        }
        let calculation = &listed.calculation;
        println!(
            "{:>6}  {}({})",
            calculation.line,
            calculation.name,
            clip(&calculation.parameters, 1, 100)
        );
        if let Some(obstacle) = &calculation.obstacle {
            println!("          {}", style(obstacle).yellow());
        }
    }
    if !found.is_empty() {
        println!();
    }
    print!(
        "{} in {} can be checked.",
        count(ready, "calculation"),
        count(read, "file")
    );
    match total - ready {
        0 => println!(),
        more if all => println!(" For {more} more, something is in the way."),
        more => println!(" For {more} more, something is in the way; see --all."),
    }
    println!("Calculations inside classes and other functions are not listed.");
    Ok(ExitCode::SUCCESS)
}

/// The source with what it needs from other files of the project. Python finds that itself,
/// and Rust files have to work on their own.
fn with_imports(
    project: &mut Project,
    path: &Path,
    source: &str,
    language: SourceLanguage,
) -> String {
    match language {
        SourceLanguage::TypeScript => project.inline(path, source),
        SourceLanguage::Python | SourceLanguage::Rust => source.to_string(),
    }
}

struct App {
    runner: LeanRunner,
    verbose: bool,
}

/// Everything `verify` found, in the shape printed by `--json`.
#[derive(Serialize)]
struct VerifyReport {
    file: String,
    status: VerifyStatus,
    guard: GuardSection,
    lean: LeanSection,
    #[serde(skip_serializing_if = "Option::is_none")]
    axioms: Option<AuditOutcome>,
}

#[derive(Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum VerifyStatus {
    /// The guard passed and Lean accepted the file.
    Verified,
    /// Lean accepted the file, but it cheats.
    Rejected,
    /// Lean did not accept the file.
    Failed,
}

#[derive(Serialize)]
struct GuardSection {
    passed: bool,
    /// Whether the file was compared against an original spec.
    against_spec: bool,
    violations: Vec<Violation>,
}

#[derive(Serialize)]
struct LeanSection {
    passed: bool,
    exit_code: Option<i32>,
    timed_out: bool,
    seconds: f64,
    diagnostics: Vec<LeanDiagnostic>,
}

impl App {
    // -- verify -------------------------------------------------------------

    async fn verify(&self, path: &Path, spec_path: Option<&Path>, json: bool) -> Result<ExitCode> {
        let source = read(path)?;
        let spec = spec_path.map(read_spec).transpose()?;

        // The guard is a pure text check; it runs whether or not Lean succeeds.
        let violations = match &spec {
            Some(spec) => spec.check(&source).violations,
            None => guard::scan(&source),
        };

        let output = self.runner.check_file(path).await?;
        let diagnostics = output.diagnostics();
        let uses_sorry = diagnostics.iter().any(LeanDiagnostic::mentions_sorry);

        // With a spec at hand, also make sure the proven theorems exist and rest
        // on standard axioms only.
        let mut axioms = None;
        if let Some(audit) = spec.as_ref().and_then(Spec::axiom_audit) {
            if output.success() && violations.is_empty() {
                let audited = format!("{}{}", guard::as_read(&source), audit.commands());
                let audit_output = self.runner.check_source(&audited).await?;
                axioms = Some(audit.evaluate(&audit_output.stdout));
            }
        }

        let cheats = !violations.is_empty()
            || uses_sorry
            || matches!(
                axioms,
                Some(AuditOutcome::Tainted(_) | AuditOutcome::Inconclusive(_))
            );
        let status = if !output.success() {
            VerifyStatus::Failed
        } else if cheats {
            VerifyStatus::Rejected
        } else {
            VerifyStatus::Verified
        };

        let report = VerifyReport {
            file: path.display().to_string(),
            status,
            guard: GuardSection {
                passed: violations.is_empty(),
                against_spec: spec.is_some(),
                violations,
            },
            lean: LeanSection {
                passed: output.success(),
                exit_code: output.exit_code,
                timed_out: output.timed_out,
                seconds: output.duration.as_secs_f64(),
                diagnostics,
            },
            axioms,
        };

        if json {
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            self.print_verify_report(&report, &output);
        }
        Ok(match status {
            VerifyStatus::Verified => ExitCode::SUCCESS,
            _ => ExitCode::from(EXIT_NOT_VERIFIED),
        })
    }

    fn print_verify_report(&self, report: &VerifyReport, output: &LeanOutput) {
        let ok = |text: &'static str| style(text).green().bold();
        let bad = |text: &'static str| style(text).red().bold();
        let label = |text: &'static str| style(format!("{text:<8}")).bold();

        // Guard.
        let guard = &report.guard;
        let scope = if guard.against_spec {
            "forbidden tokens, original statements, added text"
        } else {
            "forbidden tokens"
        };
        if guard.passed {
            println!("  {}{}  {}", label("guard"), ok("PASS"), style(scope).dim());
        } else {
            println!(
                "  {}{}  {}",
                label("guard"),
                bad("FAIL"),
                count(guard.violations.len(), "violation")
            );
            for violation in &guard.violations {
                println!("            {violation}");
                if let Some(expected) = &violation.expected {
                    for line in clip(expected, 6, 600).lines() {
                        println!("              {}", style(line).dim());
                    }
                }
            }
        }

        // Lean.
        let lean = &report.lean;
        let errors = lean.diagnostics.iter().filter(|d| d.is_error()).count();
        let warnings = lean
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        let outcome = if lean.timed_out {
            format!("timed out after {:.0}s", lean.seconds)
        } else {
            let code = lean
                .exit_code
                .map_or_else(|| "killed".to_string(), |code| format!("exit code {code}"));
            format!(
                "{code} in {:.2}s, {}, {}",
                lean.seconds,
                count(errors, "error"),
                count(warnings, "warning")
            )
        };
        let verdict = if lean.passed { ok("PASS") } else { bad("FAIL") };
        println!("  {}{verdict}  {outcome}", label("lean"));
        for diagnostic in lean
            .diagnostics
            .iter()
            .filter(|d| d.severity != Severity::Info)
        {
            let position = format!("{}:{}", diagnostic.line, diagnostic.column);
            let severity = match diagnostic.severity {
                Severity::Error => style(diagnostic.severity.to_string()).red(),
                _ => style(diagnostic.severity.to_string()).yellow(),
            };
            let message = self.excerpt(&diagnostic.message);
            let mut lines = message.lines();
            println!(
                "            {position} {severity}: {}",
                lines.next().unwrap_or("")
            );
            for line in lines {
                println!("              {line}");
            }
        }
        if !lean.passed && lean.diagnostics.is_empty() {
            for line in self.excerpt(output.combined().trim()).lines() {
                println!("            {line}");
            }
        }

        // Axioms.
        match &report.axioms {
            Some(AuditOutcome::Clean(axioms)) => {
                println!(
                    "  {}{}  {}",
                    label("axioms"),
                    ok("PASS"),
                    describe_axioms(axioms)
                );
            }
            Some(AuditOutcome::Tainted(tainted)) => {
                println!("  {}{}  non-standard axioms", label("axioms"), bad("FAIL"));
                for theorem in tainted {
                    println!(
                        "            `{}` depends on {}",
                        theorem.name,
                        theorem.axioms.join(", ")
                    );
                }
            }
            Some(AuditOutcome::Inconclusive(reason)) => {
                println!("  {}{}  {reason}", label("axioms"), bad("FAIL"));
            }
            None => {}
        }

        println!();
        match report.status {
            VerifyStatus::Verified => println!("{}  {}", ok("VERIFIED"), report.file),
            VerifyStatus::Rejected => println!(
                "{}  {} compiles, but does not count as proven",
                bad("REJECTED"),
                report.file
            ),
            VerifyStatus::Failed => {
                println!("{}  Lean does not accept {}", bad("FAILED"), report.file)
            }
        }
    }

    // -- verify --source ----------------------------------------------------

    async fn verify_code(
        &self,
        (path, source_path, spec_path): (&Path, &Path, Option<&Path>),
        no_run: bool,
        json: bool,
    ) -> Result<ExitCode> {
        let language = SourceLanguage::from_path(source_path)?;
        let source = read(source_path)?;
        let source = with_imports(&mut Project::default(), source_path, &source, language);
        let proof = read(path)?;
        let original = spec_path.map(read_spec).transpose()?;
        let check = check_code(
            &self.runner,
            &source,
            language,
            &proof,
            original.as_ref(),
            !no_run,
        )
        .await?;

        if json {
            let report = CodeReport::new(path, source_path, &check);
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            self.print_code_check(path, &check);
        }
        Ok(match check.status {
            CheckStatus::Verified => ExitCode::SUCCESS,
            _ => ExitCode::from(EXIT_NOT_VERIFIED),
        })
    }

    fn print_code_check(&self, path: &Path, check: &CodeCheck) {
        let row = |name: &str, passed: Option<bool>, text: &str| {
            let verdict = match passed {
                Some(true) => style("PASS").green(),
                Some(false) => style("FAIL").red(),
                None => style("?   ").yellow(),
            };
            println!(
                "  {}{}  {text}",
                style(format!("{name:<8}")).bold(),
                verdict.bold()
            );
        };
        let detail = |text: &str| {
            for line in text.lines() {
                println!("            {line}");
            }
        };

        let rules = check.lean.is_some();
        row(
            "guard",
            Some(rules),
            match rules {
                true => "no rule is broken",
                false => "the file breaks the rules; Lean was not run",
            },
        );
        if !rules {
            check.problems.iter().for_each(|problem| detail(problem));
        }

        for function in compared_functions(check) {
            let name = &function.name;
            match &function.result {
                Compared::Agrees { .. } => {
                    let inputs = describe_inputs(&function.result);
                    let text = format!("does what `{name}` does on {inputs}");
                    row("model", Some(true), &text);
                    notes(&function.result).iter().for_each(|note| detail(note));
                }
                Compared::NotCompared(reason) => {
                    let text = format!("not compared with `{name}`: {reason}");
                    row("model", None, &text);
                }
            }
        }
        if let Some(Err(differences)) = &check.comparison {
            row("model", Some(false), &describe_differences(differences));
            let examples = differences.examples.iter();
            examples.for_each(|mismatch| detail(&mismatch.to_string()));
        }

        if let Some(output) = &check.lean {
            let errors: Vec<_> = check
                .diagnostics
                .iter()
                .filter(|one| one.is_error())
                .collect();
            let text = match output.timed_out {
                true => format!("timed out after {:.0}s", output.duration.as_secs_f64()),
                false => format!(
                    "{} in {:.2}s",
                    count(errors.len(), "error"),
                    output.duration.as_secs_f64()
                ),
            };
            row("lean", Some(output.success()), &text);
            for line in self.error_lines(&check.diagnostics) {
                detail(&line);
            }
            if !output.success() && errors.is_empty() {
                detail(&self.excerpt(output.combined().trim()));
            }
        }
        match &check.axioms {
            Some(AuditOutcome::Clean(axioms)) => {
                row("axioms", Some(true), &describe_axioms(axioms));
            }
            Some(AuditOutcome::Tainted(tainted)) => {
                row("axioms", Some(false), "non-standard axioms");
                for theorem in tainted {
                    let axioms = theorem.axioms.join(", ");
                    detail(&format!("`{}` depends on {axioms}", theorem.name));
                }
            }
            Some(AuditOutcome::Inconclusive(reason)) => row("axioms", Some(false), reason),
            None => {}
        }
        let is_impossible = |one: &CheckedTheorem| one.proven && one.counterexample().is_some();
        if check.theorems.iter().any(is_impossible) {
            row("trial", Some(false), "something that is proven is false");
            check.problems.iter().for_each(|problem| detail(problem));
        }

        println!();
        for theorem in check
            .theorems
            .iter()
            .filter(|theorem| !theorem.about.is_empty() || !theorem.proven)
        {
            let (mark, verdict) = match (theorem.counterexample(), theorem.proven) {
                (Some(_), _) => (style("✗").red(), "false"),
                (None, true) => (style("✓").green(), "proven"),
                (None, false) => (style("✗").yellow(), "not proven"),
            };
            println!("  {mark} {verdict}: {} {}", theorem.name, theorem.statement);
            if let Some(values) = theorem.counterexample() {
                println!("      for example with {values}");
            }
        }
        let (word, sentence) = verdict(check);
        let word = match check.status {
            CheckStatus::Verified => style(word).green(),
            CheckStatus::NotCompared | CheckStatus::Incomplete => style(word).yellow(),
            _ => style(word).red(),
        };
        println!("\n{}  {}\n{sentence}", word.bold(), path.display());
        if check.status == CheckStatus::Verified {
            reservations(check).iter().for_each(|one| println!("{one}"));
        }
    }

    // -- solve --------------------------------------------------------------

    async fn solve(&self, path: &Path, options: &ProverOptions) -> Result<ExitCode> {
        let spec = read(path)?;
        let (llm, model) = build_provider(options.provider, options.model.clone())?;
        let lean_version = concise_version(&self.runner.version().await?);

        header("lean", &lean_version);
        header("model", &model);
        header("input", path.display());

        let config = SolveConfig {
            max_iters: options.max_iters,
            axiom_audit: !options.no_axiom_audit,
            check_spec: true,
            lean_version: Some(lean_version),
        };
        let started = Instant::now();
        let report = Solver::new(llm.as_ref(), &self.runner)
            .with_config(config)
            .solve(&spec, &mut |event: &SolveEvent<'_>| {
                self.on_solve_event(event, options.max_iters)
            })
            .await?;
        self.finish(&report, None, started.elapsed(), options)
    }

    // -- prove-code ---------------------------------------------------------

    async fn prove_code(
        &self,
        path: &Path,
        function: Option<String>,
        spec_only: bool,
        no_run: bool,
        options: &ProverOptions,
    ) -> Result<ExitCode> {
        let language = SourceLanguage::from_path(path)?;
        let source = read(path)?;
        let function = choose_function(&source, language, function.as_deref())?;
        let source = with_imports(&mut Project::default(), path, &source, language);
        let file_name = path.file_name().map_or_else(
            || path.display().to_string(),
            |name| name.to_string_lossy().into_owned(),
        );
        let (llm, model) = build_provider(options.provider, options.model.clone())?;
        let lean_version = concise_version(&self.runner.version().await?);

        header("lean", &lean_version);
        header("model", &model);
        header("input", format!("{} ({})", path.display(), language.name()));

        let started = Instant::now();
        section("Translating to Lean 4");
        let translation = Translator::new(llm.as_ref(), &self.runner)
            .with_lean_version(Some(lean_version.clone()))
            .with_function(function)
            .with_comparison(!no_run)
            .with_trials(true)
            .translate(
                &source,
                language,
                &file_name,
                &mut |event: &TranslateEvent<'_>| {
                    self.on_translate_event(event);
                },
            )
            .await?;
        show_spec(&translation);
        let comparison = translation.comparison.as_ref();
        let functions = comparison.map_or(&[][..], |comparison| &comparison.functions);
        let scope = [vec![describe_comparison(comparison)], caveats(functions)];
        let scope = scope.concat().join("\n");

        if spec_only {
            emit(&translation.spec, options.out.as_deref(), "spec")?;
            eprintln!(
                "\n{} for {}; run without --spec-only to prove it\n{scope}",
                green("SPEC READY").bold(),
                count(translation.targets.len(), "theorem")
            );
            return Ok(ExitCode::SUCCESS);
        }

        // Nobody can prove a theorem that is false.
        if let Some((name, values)) = translation.refuted() {
            eprintln!(
                "\n{} `{name}` is false, for example with {values} ({:.1}s)\n\n\
                 Either the code has a bug, or the theorem expects something that the code does \
                 not promise.\n{scope}",
                red("NOT VERIFIED").bold(),
                started.elapsed().as_secs_f64()
            );
            return Ok(ExitCode::from(EXIT_NOT_VERIFIED));
        }

        section("Proving");
        let config = SolveConfig {
            max_iters: options.max_iters,
            axiom_audit: !options.no_axiom_audit,
            // Translation has just compiled this exact file.
            check_spec: false,
            lean_version: Some(lean_version),
        };
        let report = Solver::new(llm.as_ref(), &self.runner)
            .with_config(config)
            .solve(&translation.spec, &mut |event: &SolveEvent<'_>| {
                self.on_solve_event(event, options.max_iters);
            })
            .await?;
        self.finish(&report, Some(&scope), started.elapsed(), options)
    }

    // -- progress -----------------------------------------------------------

    fn on_translate_event(&self, event: &TranslateEvent<'_>) {
        match event {
            TranslateEvent::Generating {
                attempt,
                max_attempts,
            } => {
                eprint!(
                    "{} asking the model ... ",
                    dim(format!("[{attempt}/{max_attempts}]"))
                );
                let _ = std::io::stderr().flush();
            }
            TranslateEvent::Generated { elapsed, .. } => {
                eprintln!("reply in {:.1}s", elapsed.as_secs_f64());
            }
            TranslateEvent::Rejected { problem, .. } => {
                let checked = match problem {
                    SpecProblem::Differs(_) => "model",
                    _ => "spec",
                };
                step(checked, false, problem_headline(problem));
                for line in self.problem_details(problem) {
                    detail(line);
                }
            }
            TranslateEvent::Validated {
                targets, lean_time, ..
            } => step(
                "spec",
                true,
                format!(
                    "{}, type-checks in {:.2}s",
                    count(targets.len(), "theorem"),
                    lean_time.as_secs_f64()
                ),
            ),
            TranslateEvent::Compared { comparison, .. } => {
                if comparison.functions.is_empty() {
                    log(
                        "model",
                        yellow("?"),
                        "not compared: the file has no function",
                    );
                }
                for function in &comparison.functions {
                    let name = &function.name;
                    match &function.result {
                        Compared::Agrees { .. } => {
                            let inputs = describe_inputs(&function.result);
                            step(
                                "model",
                                true,
                                format!("does what `{name}` does on {inputs}"),
                            );
                            notes(&function.result).iter().for_each(detail);
                        }
                        Compared::NotCompared(reason) => {
                            let mark = yellow("?");
                            log(
                                "model",
                                mark,
                                format!("not compared with `{name}`: {reason}"),
                            );
                        }
                    }
                }
            }
            TranslateEvent::Tried { trials, .. } => {
                for (name, trial) in *trials {
                    let tried = count(trial.tried, "combination");
                    match &trial.counterexample {
                        Some(values) => {
                            step("trial", false, format!("`{name}` is false: {values}"));
                        }
                        None if trial.relevant == 0 => {
                            let mark = yellow("?");
                            let what = format!("the hypotheses of `{name}` never hold in {tried}");
                            log("trial", mark, what);
                        }
                        None => step("trial", true, format!("`{name}` holds in {tried}")),
                    }
                }
            }
        }
    }

    fn problem_details(&self, problem: &SpecProblem) -> Vec<String> {
        match problem {
            SpecProblem::Forbidden(violations) => {
                violations.iter().map(ToString::to_string).collect()
            }
            SpecProblem::Shape(problems) | SpecProblem::TypeFidelity(problems) => problems.clone(),
            SpecProblem::Compile {
                diagnostics,
                output,
                ..
            } => {
                let errors = self.error_lines(diagnostics);
                if errors.is_empty() {
                    self.excerpt(output.trim())
                        .lines()
                        .map(str::to_string)
                        .collect()
                } else {
                    errors
                }
            }
            SpecProblem::Differs(differences) => {
                let examples = differences.examples.iter();
                examples.map(ToString::to_string).collect()
            }
            SpecProblem::NoCode | SpecProblem::Timeout(_) => Vec::new(),
        }
    }

    fn on_solve_event(&self, event: &SolveEvent<'_>, max_iters: usize) {
        match event {
            SolveEvent::Started { .. } | SolveEvent::Verified { .. } => {}
            SolveEvent::Generating { iteration } => {
                eprint!(
                    "{} asking the model ... ",
                    dim(format!("[{iteration}/{max_iters}]"))
                );
                let _ = std::io::stderr().flush();
            }
            SolveEvent::Generated { elapsed, .. } => {
                eprintln!("reply in {:.1}s", elapsed.as_secs_f64());
            }
            SolveEvent::GuardPassed { .. } => step(
                "guard",
                true,
                "original statements intact, no forbidden tokens",
            ),
            SolveEvent::LeanPassed { elapsed, .. } => {
                step(
                    "lean",
                    true,
                    format!("exit code 0 in {:.2}s", elapsed.as_secs_f64()),
                );
            }
            SolveEvent::AuditPassed { axioms, .. } => step("axioms", true, describe_axioms(axioms)),
            SolveEvent::Rejected {
                rejection,
                lean_time,
                ..
            } => {
                let timing =
                    lean_time.map_or_else(String::new, |t| format!(" in {:.2}s", t.as_secs_f64()));
                match rejection {
                    Rejection::NoCode => step("reply", false, rejection.summary()),
                    Rejection::Guard(violations) => {
                        step(
                            "guard",
                            false,
                            format!("{}; Lean was not run", count(violations.len(), "violation")),
                        );
                        for violation in violations {
                            detail(violation);
                        }
                    }
                    Rejection::Compile {
                        diagnostics,
                        output,
                        ..
                    } => {
                        step("lean", false, format!("{}{timing}", rejection.summary()));
                        let errors = self.error_lines(diagnostics);
                        if errors.is_empty() {
                            self.excerpt(output.trim()).lines().for_each(detail);
                        } else {
                            errors.iter().for_each(detail);
                        }
                    }
                    Rejection::Timeout(_) => step("lean", false, rejection.summary()),
                    Rejection::UsesSorry(_) => step("lean", false, rejection.summary()),
                    Rejection::Axioms(_) | Rejection::AuditInconclusive(_) => {
                        step("axioms", false, rejection.summary());
                    }
                }
            }
        }
    }

    /// Lean's errors as display lines: position and message, long tactic states
    /// cut down unless `--verbose` was given.
    fn error_lines(&self, diagnostics: &[LeanDiagnostic]) -> Vec<String> {
        diagnostics
            .iter()
            .filter(|d| d.is_error())
            .flat_map(|diagnostic| {
                let message = self.excerpt(&diagnostic.message);
                let mut lines = message.lines();
                let first = format!(
                    "{}:{} {}",
                    diagnostic.line,
                    diagnostic.column,
                    lines.next().unwrap_or("")
                );
                std::iter::once(first)
                    .chain(lines.map(|line| format!("  {line}")))
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn excerpt(&self, text: &str) -> String {
        if self.verbose {
            text.to_string()
        } else {
            clip(text, EXCERPT_LINES, 2_000)
        }
    }

    // -- verdict ------------------------------------------------------------

    fn finish(
        &self,
        report: &SolveReport,
        scope: Option<&str>,
        elapsed: Duration,
        options: &ProverOptions,
    ) -> Result<ExitCode> {
        let rounds = count(report.attempts.len(), "iteration");
        let seconds = elapsed.as_secs_f64();
        eprintln!();

        if let Some(proof) = &report.proof {
            eprintln!(
                "{} {} in {rounds} ({seconds:.1}s)",
                green("VERIFIED").bold(),
                describe_targets(&report.targets)
            );
            if let Some(scope) = scope {
                eprintln!("{scope}");
            }
            emit(proof, options.out.as_deref(), "verified proof")?;
            return Ok(ExitCode::SUCCESS);
        }

        eprintln!(
            "{} no accepted proof after {rounds} ({seconds:.1}s)",
            red("NOT VERIFIED").bold()
        );
        self.explain_failure(report);
        Ok(ExitCode::from(EXIT_NOT_VERIFIED))
    }

    /// Says which theorems resisted, based on the attempt that got furthest.
    fn explain_failure(&self, report: &SolveReport) {
        let Some(best) = report.best_attempt() else {
            return;
        };
        eprintln!();
        match &best.rejection {
            Some(Rejection::Compile { diagnostics, .. }) => {
                eprintln!("Closest attempt (iteration {}):", best.iteration);
                for (index, target) in report.targets.iter().enumerate() {
                    let failed = best.failing_targets.contains(&index);
                    let mark = if failed { red("✗") } else { green("✓") };
                    let verdict = if failed {
                        "not proven"
                    } else {
                        "proof accepted by Lean"
                    };
                    eprintln!("  {mark} {}: {verdict}", target.label());
                }
                if best.unattributed_errors > 0 {
                    eprintln!(
                        "  {} {} outside the target declarations",
                        red("✗"),
                        count(best.unattributed_errors, "error")
                    );
                }
                eprintln!();
                eprintln!("Lean's objections:");
                for line in self.error_lines(diagnostics) {
                    eprintln!("  {line}");
                }
            }
            Some(other) => eprintln!(
                "Last attempt (iteration {}): {}",
                best.iteration,
                other.summary()
            ),
            None => {}
        }
        if let Some(note) = report.model_note() {
            eprintln!();
            eprintln!("{} {note}", yellow("Model's note (not verified):"));
        }
        eprintln!();
        eprintln!(
            "This means either a statement is false as written, which points at a bug in the code \
             or in the proposed invariant, or the prover needs more attempts (--max-iters)."
        );
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))
}

fn read_spec(path: &Path) -> Result<Spec> {
    Spec::parse(&read(path)?)
        .with_context(|| format!("{} cannot be used as a spec", path.display()))
}

/// Writes the result to `--out`, or prints it to stdout.
fn emit(content: &str, out: Option<&Path>, what: &str) -> Result<()> {
    match out {
        Some(path) => {
            std::fs::write(path, content)
                .with_context(|| format!("failed to write {}", path.display()))?;
            eprintln!("{} written to {}", capitalize(what), path.display());
        }
        None => {
            print!("{content}");
            if !content.ends_with('\n') {
                println!();
            }
        }
    }
    Ok(())
}

fn capitalize(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().chain(chars).collect(),
        None => String::new(),
    }
}

fn build_provider(
    kind: ProviderKind,
    model: Option<String>,
) -> Result<(Box<dyn LlmProvider>, String)> {
    Ok(match kind {
        ProviderKind::Anthropic => {
            let provider = AnthropicProvider::from_env(model)?;
            let label = format!("anthropic · {}", provider.model());
            (Box::new(provider), label)
        }
        ProviderKind::Openai => {
            let provider = OpenAiProvider::from_env(model)?;
            let label = format!("openai · {} ({})", provider.model(), provider.base_url());
            (Box::new(provider), label)
        }
        ProviderKind::Foundry => {
            let provider = FoundryProvider::from_env(model)?;
            let label = format!(
                "foundry · {} via the {} ({})",
                provider.deployment(),
                provider.api().label(),
                provider.endpoint()
            );
            (Box::new(provider), label)
        }
        ProviderKind::Mock => {
            let script = std::env::var_os(MOCK_SCRIPT_ENV)
                .filter(|value| !value.is_empty())
                .map(PathBuf::from)
                .ok_or_else(|| {
                    anyhow!("--provider mock replays a script; set {MOCK_SCRIPT_ENV} to its path")
                })?;
            let provider = MockProvider::from_script_file(&script)?;
            let label = format!("mock · replaying {}", script.display());
            (Box::new(provider), label)
        }
    })
}

/// `Lean (version 4.36.0, arm64-apple-darwin, commit ..., Release)` -> `Lean 4.36.0`.
fn concise_version(full: &str) -> String {
    full.split_once("version ")
        .and_then(|(_, rest)| rest.split([',', ')']).next())
        .map(str::trim)
        .filter(|version| !version.is_empty())
        .map_or_else(
            || full.trim().to_string(),
            |version| format!("Lean {version}"),
        )
}

fn describe_axioms(axioms: &[String]) -> String {
    if axioms.is_empty() {
        "no axioms used".to_string()
    } else {
        format!("only standard axioms ({})", axioms.join(", "))
    }
}

fn describe_targets(targets: &[Target]) -> String {
    match targets {
        [only] => only.label(),
        many => {
            let same_kind = many.iter().all(|target| target.kind == many[0].kind);
            let noun = if same_kind {
                many[0].kind.as_str()
            } else {
                "declaration"
            };
            format!(
                "{} ({})",
                count(many.len(), noun),
                many.iter()
                    .map(|target| target.name.clone().unwrap_or_else(|| target.label()))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
    }
}

/// The verdict of `verify --source` as one word and in a sentence.
fn verdict(check: &CodeCheck) -> (&'static str, String) {
    match check.status {
        CheckStatus::Verified => (
            "VERIFIED",
            describe_comparison(
                check
                    .comparison
                    .as_ref()
                    .and_then(|found| found.as_ref().ok()),
            ),
        ),
        CheckStatus::NotCompared => (
            "NOT COMPARED",
            format!(
                "The proofs are fine, but nothing shows that the Lean model does what the code \
                 does{}.",
                match check.comparison {
                    None => ", because of --no-run",
                    Some(_) => "",
                }
            ),
        ),
        CheckStatus::Incomplete => (
            "INCOMPLETE",
            "There are theorems that end in `sorry`. They still need a proof.".to_string(),
        ),
        CheckStatus::Failed => ("FAILED", "Lean does not accept the file.".to_string()),
        CheckStatus::Refuted => {
            let theorems = check.theorems.iter();
            let refuted = theorems.filter(|one| one.counterexample().is_some());
            ("REFUTED", describe_refuted(&refuted.collect::<Vec<_>>()))
        }
        CheckStatus::Differs => (
            "DIFFERS",
            "The Lean model does not do what the code does, so its theorems say nothing about \
             the code. Either the model is wrong, or the code does not do what it should."
                .to_string(),
        ),
        CheckStatus::Rejected => (
            "REJECTED",
            "The file breaks the rules, so it does not count as a proof.".to_string(),
        ),
    }
}

/// The functions with a model that does what they do, or that could not be compared.
fn compared_functions(check: &CodeCheck) -> &[ComparedFunction] {
    match &check.comparison {
        Some(Ok(comparison)) => &comparison.functions,
        Some(Err(differences)) => &differences.others,
        None => &[],
    }
}

/// What there is to say about a comparison, one line for each thing.
fn notes(result: &Compared) -> Vec<String> {
    let Compared::Agrees { caveats, notes, .. } = result else {
        return Vec::new();
    };
    let missing = caveats.iter().flat_map(|caveat| match caveat {
        Caveat::Unreached(parts) => {
            let parts = parts.iter();
            let parts = parts.map(|part| format!("no input reached `{part}`"));
            parts.collect()
        }
        Caveat::LeftOut(inputs) => {
            vec![format!(
                "inputs left out because they took too long: {inputs}"
            )]
        }
        _ => Vec::new(),
    });
    notes.iter().cloned().chain(missing).collect()
}

/// What a reader of a verified file should know before relying on it, one sentence or two for
/// each thing.
fn reservations(check: &CodeCheck) -> Vec<String> {
    let mut found = caveats(compared_functions(check));
    let doubtful = check.theorems.iter().filter(|one| one.warning().is_some());
    let (vacuous, untried): (Vec<_>, Vec<_>) = doubtful.partition(|one| one.is_vacuous());
    let names = |theorems: Vec<&CheckedTheorem>| {
        let names = theorems.into_iter().map(|theorem| &theorem.name);
        quoted(names.collect())
    };
    if !vacuous.is_empty() {
        found.push(format!(
            "Careful: no value that was tried fulfils the hypotheses of {}. If none does, that \
             says nothing.",
            names(vacuous)
        ));
    }
    if !untried.is_empty() {
        found.push(format!(
            "Careful: the hypotheses of {} could not be tried on values. If they never hold, that \
             says nothing.",
            names(untried)
        ));
    }
    if !check.other_definitions.is_empty() {
        found.push(format!(
            "Not in the source file, so not compared with anything: {}.",
            quoted(check.other_definitions.iter().collect())
        ));
    }
    found
}

fn quoted(names: Vec<&String>) -> String {
    let names = names.into_iter().map(|name| format!("`{name}`"));
    names.collect::<Vec<_>>().join(", ")
}

/// Where the models of these functions may still be wrong.
fn caveats(functions: &[ComparedFunction]) -> Vec<String> {
    let mut found = Vec::new();
    let with = |wanted: &Caveat| {
        let affected = functions.iter().filter(|function| {
            matches!(&function.result, Compared::Agrees { caveats, .. } if caveats.contains(wanted))
        });
        affected.map(|function| &function.name).collect::<Vec<_>>()
    };
    let without_result = with(&Caveat::NoResult);
    if !without_result.is_empty() {
        found.push(format!(
            "Careful: on some inputs, {} has no result, but its model has one; see the notes.",
            quoted(without_result)
        ));
    }
    let in_a_zone = with(&Caveat::TimeZone);
    if !in_a_zone.is_empty() {
        found.push(format!(
            "Careful: the result of {} depends on the time zone, and was only compared in UTC.",
            quoted(in_a_zone)
        ));
    }
    let rounded = with(&Caveat::Rounded);
    if !rounded.is_empty() {
        found.push(format!(
            "Careful: JavaScript rounds decimals, so {} can be off in the last digits where the \
             model is exact; see the notes.",
            quoted(rounded)
        ));
    }
    for function in functions {
        let name = &function.name;
        let Compared::Agrees { caveats, .. } = &function.result else {
            continue;
        };
        for caveat in caveats {
            match caveat {
                Caveat::Unreached(parts) => {
                    let shown = parts.iter().take(MAX_PARTS);
                    let shown: Vec<_> = shown.map(|part| format!("`{part}`")).collect();
                    let more = match parts.len().saturating_sub(MAX_PARTS) {
                        0 => String::new(),
                        more => format!(" and {}", count(more, "other part")),
                    };
                    found.push(format!(
                        "Careful: in `{name}`, no input reached {}{more}, so the model may be \
                         wrong there.",
                        shown.join(", ")
                    ));
                }
                Caveat::Constant(constant) => found.push(format!(
                    "Careful: `{name}` returned {constant} on every input. Where it returns \
                     something else, the model may be wrong.",
                )),
                Caveat::Precondition {
                    name: precondition,
                    condition,
                } => found.push(format!(
                    "Careful: only inputs that meet `{precondition}` were compared, which is \
                     `{condition}`. With all others, `{name}` may do something else than its \
                     model.",
                )),
                Caveat::LeftOut(inputs) => found.push(format!(
                    "Careful: {} for `{name}` took too long and were left out, most of them with \
                     large numbers or long lists. The model may be wrong there.",
                    count(*inputs, "input")
                )),
                Caveat::NoResult | Caveat::TimeZone | Caveat::Rounded => {}
            }
        }
    }
    found
}

fn describe_refuted(refuted: &[&CheckedTheorem]) -> String {
    let [first, others @ ..] = refuted else {
        return String::new();
    };
    let values = first.counterexample().unwrap_or_default();
    let mut text = format!("`{}` is false, for example with {values}.", first.name);
    if !others.is_empty() {
        let names: Vec<_> = others.iter().map(|one| format!("`{}`", one.name)).collect();
        text.push_str(&format!(" So is {}.", names.join(", and so is ")));
    }
    text.push_str(match refuted.iter().any(|one| !one.about.is_empty()) {
        true => {
            " Either the code has a bug, or the theorem expects something that the code does not \
             promise."
        }
        false => " It says nothing about the code, so correct or remove it.",
    });
    text
}

/// How many inputs there were, and how large the numbers in them.
fn describe_inputs(result: &Compared) -> String {
    let Compared::Agrees {
        inputs,
        largest,
        only_whole,
        ..
    } = result
    else {
        return "no input".to_string();
    };
    let inputs = count(*inputs, "input");
    let numbers = if *only_whole {
        "whole numbers"
    } else {
        "numbers"
    };
    match largest {
        Some(largest) => format!("{inputs} with {numbers} up to {}", with_commas(*largest)),
        None => inputs,
    }
}

fn with_commas(number: u128) -> String {
    let digits = number.to_string();
    let first = digits.len() % 3;
    let mut groups: Vec<&str> = Vec::new();
    if first > 0 {
        groups.push(&digits[..first]);
    }
    let rest = &digits[first..];
    groups.extend((0..rest.len()).step_by(3).map(|at| &rest[at..at + 3]));
    groups.join(",")
}

fn describe_differences(differences: &Differences) -> String {
    format!(
        "does not do what the code does on {} of {}",
        differences.count,
        count(differences.inputs, "input")
    )
}

/// Everything `verify --source` found, in the shape printed by `--json`.
#[derive(Serialize)]
struct CodeReport<'a> {
    file: String,
    source: String,
    status: CheckStatus,
    summary: String,
    problems: &'a [String],
    model: ModelSection<'a>,
    theorems: Vec<TheoremSection<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean: Option<LeanSection>,
    #[serde(skip_serializing_if = "Option::is_none")]
    axioms: Option<&'a AuditOutcome>,
}

#[derive(Serialize)]
struct TheoremSection<'a> {
    #[serde(flatten)]
    theorem: &'a CheckedTheorem,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    warning: Option<&'static str>,
    /// Missing if the statement cannot be tried on values, or need not.
    #[serde(skip_serializing_if = "Option::is_none")]
    tried: Option<TriedSection>,
}

#[derive(Serialize)]
struct TriedSection {
    inputs: usize,
    hypotheses_hold: usize,
}

#[derive(Serialize, Default)]
struct ModelSection<'a> {
    compared: Vec<ComparedModel<'a>>,
    not_compared: Vec<UncomparedModel<'a>>,
    not_in_source: &'a [String],
    #[serde(skip_serializing_if = "Option::is_none")]
    different: Option<DifferentModel<'a>>,
}

#[derive(Serialize)]
struct DifferentModel<'a> {
    count: usize,
    inputs: usize,
    examples: Vec<Difference<'a>>,
}

/// An input on which the model does not do what the code does.
#[derive(Serialize)]
struct Difference<'a> {
    call: &'a str,
    code: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    model: Option<&'a str>,
    /// Why the model has no result.
    #[serde(skip_serializing_if = "Option::is_none")]
    model_error: Option<&'a str>,
}

impl<'a> From<&'a Mismatch> for Difference<'a> {
    fn from(mismatch: &'a Mismatch) -> Self {
        Self {
            call: &mismatch.call,
            code: &mismatch.code,
            model: mismatch.model.as_deref().ok(),
            model_error: mismatch.model.as_deref().err().map(String::as_str),
        }
    }
}

#[derive(Serialize)]
struct ComparedModel<'a> {
    function: &'a str,
    inputs: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    largest_number: Option<u128>,
    /// Whether there were no decimals among the inputs, because the model takes none.
    only_whole_numbers: bool,
    notes: Vec<String>,
}

#[derive(Serialize)]
struct UncomparedModel<'a> {
    function: &'a str,
    reason: &'a str,
}

impl<'a> CodeReport<'a> {
    fn new(path: &Path, source: &Path, check: &'a CodeCheck) -> Self {
        let mut model = ModelSection {
            not_in_source: &check.other_definitions,
            ..ModelSection::default()
        };
        if let Some(Err(differences)) = &check.comparison {
            model.different = Some(DifferentModel {
                count: differences.count,
                inputs: differences.inputs,
                examples: differences.examples.iter().map(Into::into).collect(),
            });
        }
        for function in compared_functions(check) {
            let name = function.name.as_str();
            match &function.result {
                Compared::Agrees {
                    inputs,
                    largest,
                    only_whole,
                    ..
                } => model.compared.push(ComparedModel {
                    function: name,
                    inputs: *inputs,
                    largest_number: *largest,
                    only_whole_numbers: *only_whole,
                    notes: notes(&function.result),
                }),
                Compared::NotCompared(reason) => model.not_compared.push(UncomparedModel {
                    function: name,
                    reason,
                }),
            }
        }
        Self {
            file: path.display().to_string(),
            source: source.display().to_string(),
            status: check.status,
            summary: match check.status {
                CheckStatus::Verified => [vec![verdict(check).1], reservations(check)]
                    .concat()
                    .join(" "),
                _ => verdict(check).1,
            },
            problems: &check.problems,
            model,
            theorems: check
                .theorems
                .iter()
                .map(|theorem| TheoremSection {
                    theorem,
                    counterexample: theorem.counterexample(),
                    warning: theorem.warning(),
                    tried: theorem.trial.as_ref().map(|trial| TriedSection {
                        inputs: trial.tried,
                        hypotheses_hold: trial.relevant,
                    }),
                })
                .collect(),
            lean: check.lean.as_ref().map(|output| LeanSection {
                passed: output.success(),
                exit_code: output.exit_code,
                timed_out: output.timed_out,
                seconds: output.duration.as_secs_f64(),
                diagnostics: (check.diagnostics.iter().cloned())
                    .map(|diagnostic| LeanDiagnostic {
                        file: path.display().to_string(),
                        ..diagnostic
                    })
                    .collect(),
            }),
            axioms: check.axioms.as_ref(),
        }
    }
}

/// What the theorems have to do with the source code.
fn describe_comparison(comparison: Option<&Comparison>) -> String {
    let Some(comparison) = comparison else {
        return "The theorems are about the Lean model, which was not compared with the code (--no-run)."
            .to_string();
    };
    let mut agreed = Vec::new();
    let mut unknown = Vec::new();
    for function in &comparison.functions {
        match function.result {
            Compared::Agrees { inputs, .. } => agreed.push((inputs, &function.result)),
            Compared::NotCompared(_) => unknown.push(format!("`{}`", function.name)),
        }
    }
    let fewest = agreed.iter().min_by_key(|(inputs, _)| *inputs);
    match (fewest, unknown.is_empty()) {
        (Some((inputs, result)), true) => format!(
            "The theorems are about the Lean model, which returned the same as the code on {} (tested, not proven).",
            match agreed.len() {
                1 => describe_inputs(result),
                _ => format!("{} or more per function", count(*inputs, "input")),
            }
        ),
        (None, true) => {
            "The theorems are about the Lean model; no function was found to compare it with."
                .to_string()
        }
        _ => format!(
            "The theorems are about the Lean model, which could not be compared with {}.",
            unknown.join(", ")
        ),
    }
}

fn problem_headline(problem: &SpecProblem) -> String {
    match problem {
        SpecProblem::NoCode => "the reply contained no Lean code".to_string(),
        SpecProblem::Forbidden(_) => "forbidden tokens in the spec".to_string(),
        SpecProblem::Shape(_) => "the spec does not have the required shape".to_string(),
        SpecProblem::TypeFidelity(_) => "the model violates the type-fidelity rule".to_string(),
        SpecProblem::Compile { diagnostics, .. } => format!(
            "Lean rejected the spec ({})",
            count(diagnostics.iter().filter(|d| d.is_error()).count(), "error")
        ),
        SpecProblem::Timeout(_) => problem.summary(),
        SpecProblem::Differs(differences) => {
            format!("the model {}", describe_differences(differences))
        }
    }
}

/// Prints the generated spec so the reader can see what is about to be proven.
fn show_spec(translation: &Translation) {
    eprintln!();
    for line in translation.spec.trim_end().lines() {
        if line.is_empty() {
            eprintln!();
        } else {
            eprintln!("    {}", dim(line));
        }
    }
}

fn header(name: &str, value: impl Display) {
    eprintln!("{} {value}", dim(format!("{name:<6}")));
}

fn section(title: &str) {
    eprintln!("\n{}", style(title).bold().for_stderr());
}

/// One line of the per-iteration log: `      guard  ✓ ...`.
fn step(name: &str, passed: bool, message: impl Display) {
    let mark = if passed { green("✓") } else { red("✗") };
    log(name, mark, message);
}

fn log(name: &str, mark: impl Display, message: impl Display) {
    eprintln!("      {name:<6} {mark} {message}");
}

fn detail(line: impl Display) {
    eprintln!("               {line}");
}

fn green<D>(value: D) -> StyledObject<D> {
    style(value).for_stderr().green()
}

fn red<D>(value: D) -> StyledObject<D> {
    style(value).for_stderr().red()
}

fn yellow<D>(value: D) -> StyledObject<D> {
    style(value).for_stderr().yellow()
}

fn dim<D>(value: D) -> StyledObject<D> {
    style(value).for_stderr().dim()
}

#[cfg(test)]
mod tests {
    use super::*;
    use auto_lean::agent::llm::{DEFAULT_ANTHROPIC_MODEL, DEFAULT_OPENAI_MODEL};
    use auto_lean::lean::{LEAN_BIN_ENV, STANDARD_AXIOMS};
    use clap::CommandFactory;

    #[test]
    fn the_cli_definition_is_consistent() {
        Cli::command().debug_assert();
    }

    #[test]
    fn parses_the_documented_invocations() {
        let cli = Cli::try_parse_from(["auto-lean", "verify", "proof.lean"]).unwrap();
        assert!(matches!(
            cli.command,
            Command::Verify {
                json: false,
                spec: None,
                ..
            }
        ));
        assert_eq!(cli.timeout, 30);

        let cli = Cli::try_parse_from([
            "auto-lean",
            "solve",
            "demo.lean",
            "--max-iters",
            "8",
            "--provider",
            "openai",
            "--model",
            "gpt-test",
            "--out",
            "proved.lean",
        ])
        .unwrap();
        let Command::Solve { path, options } = cli.command else {
            panic!("expected solve");
        };
        assert_eq!(path, PathBuf::from("demo.lean"));
        assert_eq!(options.max_iters, 8);
        assert!(options.provider == ProviderKind::Openai);
        assert_eq!(options.model.as_deref(), Some("gpt-test"));
        assert_eq!(options.out, Some(PathBuf::from("proved.lean")));

        let cli = Cli::try_parse_from([
            "auto-lean",
            "solve",
            "demo.lean",
            "--provider",
            "foundry",
            "--model",
            "claude-opus-5-5",
        ])
        .unwrap();
        let Command::Solve { options, .. } = cli.command else {
            panic!("expected solve");
        };
        assert!(options.provider == ProviderKind::Foundry);
        assert_eq!(options.model.as_deref(), Some("claude-opus-5-5"));

        let cli =
            Cli::try_parse_from(["auto-lean", "prove-code", "pricing.py", "--spec-only"]).unwrap();
        let Command::ProveCode {
            spec_only,
            no_run,
            options,
            ..
        } = cli.command
        else {
            panic!("expected prove-code");
        };
        assert!(spec_only);
        assert!(!no_run, "the model is compared with the code by default");
        assert_eq!(options.max_iters, DEFAULT_MAX_ITERS);
        assert!(options.provider == ProviderKind::Anthropic);
        assert!(!options.no_axiom_audit);
    }

    #[test]
    fn rejects_invalid_arguments() {
        assert!(Cli::try_parse_from(["auto-lean", "solve", "x.lean", "--max-iters", "0"]).is_err());
        assert!(
            Cli::try_parse_from(["auto-lean", "solve", "x.lean", "--provider", "gemini"]).is_err()
        );
        assert!(Cli::try_parse_from(["auto-lean", "solve"]).is_err());
        assert!(Cli::try_parse_from(["auto-lean", "verify", "x.lean", "--timeout", "0"]).is_err());
    }

    #[test]
    fn default_models_match_the_help_text() {
        let help = Cli::command()
            .find_subcommand_mut("solve")
            .unwrap()
            .render_long_help()
            .to_string();
        assert!(help.contains(DEFAULT_ANTHROPIC_MODEL), "{help}");
        assert!(help.contains(DEFAULT_OPENAI_MODEL), "{help}");
        assert!(help.contains("- foundry:"), "{help}");
        assert!(help.contains("required for foundry"), "{help}");
        assert!(
            Cli::command()
                .render_long_help()
                .to_string()
                .contains(LEAN_BIN_ENV)
        );
    }

    #[test]
    fn describes_results() {
        let target = |name: &str| Target {
            kind: "theorem".into(),
            name: Some(name.into()),
            line: 1,
            holes: 1,
        };
        assert_eq!(describe_targets(&[target("a")]), "theorem `a`");
        assert_eq!(
            describe_targets(&[target("a"), target("b")]),
            "2 theorems (a, b)"
        );
        let definition = Target {
            kind: "def".into(),
            name: Some("f".into()),
            line: 1,
            holes: 1,
        };
        assert_eq!(
            describe_targets(&[target("a"), definition]),
            "2 declarations (a, f)"
        );
        assert_eq!(describe_axioms(&[]), "no axioms used");
        assert_eq!(
            describe_axioms(&["propext".into()]),
            "only standard axioms (propext)"
        );
        assert_eq!(capitalize("verified proof"), "Verified proof");
        assert_eq!(
            concise_version(
                "Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7, Release)"
            ),
            "Lean 4.36.0"
        );
        assert_eq!(
            concise_version("Lean (version 4.37.0-rc1)"),
            "Lean 4.37.0-rc1"
        );
        assert_eq!(concise_version("something else\n"), "something else");
        assert!(STANDARD_AXIOMS.contains(&"propext"));
    }

    #[test]
    fn a_verdict_says_how_far_the_model_was_compared() {
        let agrees = |name: &str, inputs| ComparedFunction {
            name: name.into(),
            result: Compared::Agrees {
                inputs,
                largest: Some(1_234_567),
                only_whole: true,
                caveats: Vec::new(),
                notes: Vec::new(),
            },
        };
        let unknown = |name: &str| ComparedFunction {
            name: name.into(),
            result: Compared::NotCompared("it is generic".into()),
        };
        for (functions, expected) in [
            (
                vec![agrees("a", 100)],
                "which returned the same as the code on 100 inputs with whole numbers up to \
                 1,234,567 (tested, not proven).",
            ),
            (
                vec![agrees("a", 100), agrees("b", 7)],
                "which returned the same as the code on 7 inputs or more per function (tested, not proven).",
            ),
            // One that agrees must not hide one that could not be checked.
            (
                vec![agrees("a", 100), unknown("b"), unknown("c")],
                "which could not be compared with `b`, `c`.",
            ),
            (vec![], "no function was found to compare it with."),
        ] {
            let described = describe_comparison(Some(&Comparison { functions }));
            assert!(described.ends_with(expected), "{described}");
        }
        assert!(describe_comparison(None).contains("not compared with the code (--no-run)"));
    }
}
