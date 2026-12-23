//! End-to-end tests against the real `lean` binary.
//!
//! The model is scripted (`MockProvider` replaying `tests/fixtures/*.replay.md`),
//! Lean is not: every candidate below is compiled by the toolchain found on this
//! machine. The tests skip themselves when Lean is not installed; set
//! `AUTO_LEAN_REQUIRE_LEAN=1` to turn that into a failure.

#[macro_use]
mod common;

use auto_lean::agent::llm::MockProvider;
use auto_lean::agent::{Rejection, Silent, SolveConfig, SolveEvent, Solver};
use auto_lean::lean::{
    AuditOutcome, LeanChecker, LeanRunner, STANDARD_AXIOMS, Severity, Spec, ViolationKind,
};
use auto_lean::translator::check::{CheckStatus, check_code};
use auto_lean::translator::{Caveat, Compared, SourceLanguage, Translator, prove_code};

use common::read;

const MIDPOINT_BUG_SPEC: &str = "\
def midpoint (lo hi : UInt32) : UInt32 := (lo + hi) / 2

theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) : lo ≤ midpoint lo hi := by sorry
";

fn lean() -> LeanRunner {
    LeanRunner::new()
}

fn only_standard(axioms: &[String]) -> bool {
    axioms
        .iter()
        .all(|axiom| STANDARD_AXIOMS.contains(&axiom.as_str()))
}

// -- runner and parser -------------------------------------------------------

#[tokio::test]
async fn reports_the_toolchain_version() {
    require_lean!();
    let version = lean().version().await.unwrap();
    assert!(version.starts_with("Lean (version 4."), "{version}");
}

#[tokio::test]
async fn the_demo_compiles_as_shipped() {
    require_lean!();
    let output = lean()
        .check_file(&common::repo("examples/demo.lean"))
        .await
        .unwrap();
    assert!(output.success(), "{}", output.combined());

    // The only thing Lean has to say is that the theorem is still open.
    let diagnostics = output.diagnostics();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].severity, Severity::Warning);
    assert!(diagnostics[0].mentions_sorry());
    assert_eq!(diagnostics[0].line, 24);
}

#[tokio::test]
async fn parses_what_lean_actually_prints() {
    require_lean!();
    let source = "\
theorem two_goals (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor

theorem unknown (n : Nat) : n + 0 = n := by
  exact Nat.this_lemma_does_not_exist n

theorem open_question (n : Nat) : n = n := by sorry
";
    let output = lean().check(source).await.unwrap();
    assert_eq!(output.exit_code, Some(1));
    assert!(!output.success());

    let diagnostics = output.diagnostics();
    assert_eq!(diagnostics.len(), 3, "{}", output.combined());

    let unsolved = &diagnostics[0];
    assert!(unsolved.is_error());
    assert_eq!(unsolved.line, 1);
    assert_eq!(unsolved.summary(), "unsolved goals");
    let goals = unsolved.goals();
    assert_eq!(goals.len(), 2);
    assert_eq!(goals[0].case.as_deref(), Some("left"));
    assert_eq!(goals[0].hypotheses, ["p q : Prop", "hp : p", "hq : q"]);
    assert_eq!(goals[0].target, "p");
    assert_eq!(goals[1].case.as_deref(), Some("right"));
    assert_eq!(goals[1].target, "q");

    let unknown = &diagnostics[1];
    assert!(unknown.is_error());
    assert_eq!((unknown.line, unknown.column), (5, 8));
    assert!(
        unknown.message.contains("Nat.this_lemma_does_not_exist"),
        "{}",
        unknown.message
    );

    let sorry = &diagnostics[2];
    assert_eq!(sorry.severity, Severity::Warning);
    assert_eq!(sorry.line, 7);
    assert!(sorry.mentions_sorry());
}

#[tokio::test]
async fn kills_a_runaway_proof() {
    require_lean!();
    // Evaluating this never terminates.
    let source = "partial def spin (n : Nat) : Nat := spin (n + 1)\n#eval spin 0\n";
    let runner = lean().with_timeout(std::time::Duration::from_secs(2));
    let output = runner.check(source).await.unwrap();
    assert!(output.timed_out);
    assert!(!output.success());
    assert_eq!(output.exit_code, None);
    assert!(
        output.duration < std::time::Duration::from_secs(20),
        "{:?}",
        output.duration
    );
}

// -- Mode 1 ------------------------------------------------------------------

/// The scenario from the README: the first answer cheats with `sorry`, the
/// second fails in Lean, the third is verified.
#[tokio::test]
async fn mode1_repairs_a_cheat_and_a_compile_error() {
    require_lean!();
    let spec = read("examples/demo.lean");
    let llm = MockProvider::from_script(&read("tests/fixtures/demo.replay.md"));
    let runner = lean();

    let mut log = Vec::new();
    let mut observer = |event: &SolveEvent<'_>| {
        log.push(match event {
            SolveEvent::Rejected {
                rejection: Rejection::Guard(_),
                ..
            } => "guard rejected",
            SolveEvent::Rejected {
                rejection: Rejection::Compile { .. },
                ..
            } => "lean rejected",
            SolveEvent::Rejected { .. } => "rejected",
            SolveEvent::GuardPassed { .. } => "guard ok",
            SolveEvent::LeanPassed { .. } => "lean ok",
            SolveEvent::AuditPassed { .. } => "audit ok",
            SolveEvent::Verified { .. } => "verified",
            _ => return,
        });
    };
    let report = Solver::new(&llm, &runner)
        .solve(&spec, &mut observer)
        .await
        .unwrap();

    assert!(report.verified);
    assert_eq!(
        log,
        [
            "guard rejected",
            "guard ok",
            "lean rejected",
            "guard ok",
            "lean ok",
            "audit ok",
            "verified"
        ]
    );

    // 1: stopped by the guard, so Lean ran only for the spec, attempts 2 and 3
    // and the axiom audit.
    let Some(Rejection::Guard(violations)) = &report.attempts[0].rejection else {
        panic!("attempt 1: {:?}", report.attempts[0].rejection);
    };
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].kind, ViolationKind::ForbiddenToken);
    assert_eq!(report.lean_runs, 4);

    // 2: a genuine Lean error whose goal state names the missing lemma.
    let Some(Rejection::Compile { diagnostics, .. }) = &report.attempts[1].rejection else {
        panic!("attempt 2: {:?}", report.attempts[1].rejection);
    };
    let goals = diagnostics[0].goals();
    assert_eq!(goals.len(), 1);
    assert_eq!(goals[0].case.as_deref(), Some("cons"));
    assert_eq!(
        goals[0].target,
        "myAppend (myAppend (myRev ys) (myRev xs)) [x] = myAppend (myRev ys) (myAppend (myRev xs) [x])"
    );
    assert_eq!(report.attempts[1].failing_targets, [0]);
    // That exact goal went back to the model.
    assert!(
        llm.calls()[2].messages[4]
            .content
            .contains(&goals[0].target)
    );

    // 3: verified, and independently re-checkable.
    let proof = report.proof.as_deref().unwrap();
    assert!(Spec::parse(&spec).unwrap().check(proof).passed());
    let recheck = runner.check(proof).await.unwrap();
    assert!(recheck.success(), "{}", recheck.combined());
    assert!(
        recheck
            .diagnostics()
            .iter()
            .all(|d| !d.is_error() && !d.mentions_sorry())
    );
    assert!(only_standard(report.axioms.as_deref().unwrap()));
}

// -- Mode 2 ------------------------------------------------------------------

#[tokio::test]
async fn mode2_proves_the_pricing_invariants() {
    require_lean!();
    let llm = MockProvider::from_script(&read("tests/fixtures/pricing.replay.md"));
    let runner = lean();
    let proof = prove_code(
        &llm,
        &runner,
        &read("examples/pricing.py"),
        SourceLanguage::Python,
        "pricing.py",
        SolveConfig::default(),
        &mut Silent,
        &mut Silent,
    )
    .await
    .unwrap();

    assert_eq!(proof.translation.attempts, 1);
    assert!(
        proof
            .translation
            .spec
            .contains("(priceCents discountPct : Int) : Int")
    );
    let names: Vec<_> = proof
        .solve
        .targets
        .iter()
        .filter_map(|t| t.name.as_deref())
        .collect();
    assert_eq!(names, ["applyDiscount_nonneg", "applyDiscount_le_price"]);
    assert!(proof.solve.verified);
    assert_eq!(proof.solve.attempts.len(), 1);
    assert!(only_standard(proof.solve.axioms.as_deref().unwrap()));
}

#[tokio::test]
async fn mode2_verifies_the_fixed_midpoint() {
    require_lean!();
    let llm = MockProvider::from_script(&read("tests/fixtures/midpoint_fixed.replay.md"));
    let runner = lean();
    let proof = prove_code(
        &llm,
        &runner,
        &read("examples/midpoint_fixed.rs"),
        SourceLanguage::Rust,
        "midpoint_fixed.rs",
        SolveConfig::default(),
        &mut Silent,
        &mut Silent,
    )
    .await
    .unwrap();

    assert!(
        proof
            .translation
            .spec
            .contains("def midpoint (lo hi : UInt32) : UInt32")
    );
    assert!(proof.solve.verified);
    assert_eq!(proof.solve.attempts.len(), 1);
    assert!(only_standard(proof.solve.axioms.as_deref().unwrap()));
}

/// The headline example: `(lo + hi) / 2` on `u32`. Because the model uses
/// `UInt32`, the lower bound cannot be proven, and Lean says why.
#[tokio::test]
async fn mode2_cannot_prove_the_overflowing_midpoint() {
    require_lean!();
    let llm = MockProvider::from_script(&read("tests/fixtures/midpoint_bug.replay.md"));
    let runner = lean();
    let config = SolveConfig {
        max_iters: 3,
        ..SolveConfig::default()
    };
    let proof = prove_code(
        &llm,
        &runner,
        &read("examples/midpoint_bug.rs"),
        SourceLanguage::Rust,
        "midpoint_bug.rs",
        config,
        &mut Silent,
        &mut Silent,
    )
    .await
    .unwrap();

    let solve = &proof.solve;
    assert!(!solve.verified);
    assert_eq!(solve.proof, None);
    assert_eq!(solve.attempts.len(), 3);
    let names: Vec<_> = solve
        .targets
        .iter()
        .filter_map(|t| t.name.as_deref())
        .collect();
    assert_eq!(names, ["midpoint_ge_lo", "midpoint_le_hi"]);

    // Three honest attempts: each passes the guard and fails in Lean, always in
    // the lower bound and never in the upper bound, which does hold.
    for attempt in &solve.attempts {
        assert!(
            matches!(attempt.rejection, Some(Rejection::Compile { .. })),
            "iteration {}: {:?}",
            attempt.iteration,
            attempt.rejection
        );
        assert_eq!(
            attempt.failing_targets,
            [0],
            "iteration {}",
            attempt.iteration
        );
        assert_eq!(attempt.unattributed_errors, 0);
    }

    // The closest attempt isolates the overflow: Lean's counterexample needs
    // `lo + hi ≥ 2^32`.
    let best = solve.best_attempt().unwrap();
    assert_eq!(best.iteration, 3);
    let Some(Rejection::Compile { diagnostics, .. }) = &best.rejection else {
        unreachable!();
    };
    assert_eq!(diagnostics.iter().filter(|d| d.is_error()).count(), 1);
    assert!(
        diagnostics[0]
            .message
            .starts_with("omega could not prove the goal")
    );
    assert!(
        diagnostics[0].message.contains("a + b ≥ 4294967296"),
        "{}",
        diagnostics[0].message
    );
    assert!(solve.model_note().unwrap().contains("2147483648"));
}

/// Arguments and results have to mean the same on both sides, whatever their type.
/// Otherwise the comparison would reject models that are right.
#[tokio::test]
async fn mode2_compares_every_kind_of_type() {
    require_lean!();
    let source = "\
fn signed(a: i8, b: i64) -> (i8, i64) { (a * 3, -b) }
fn unsigned(a: u16, b: usize, c: u128) -> (u16, (usize, u128)) { (a + 1, (b * 3, c - 1)) }
fn flags(a: bool, xs: &[bool]) -> Vec<bool> { xs.iter().map(|x| *x != a).collect() }
fn last(xs: Vec<i32>) -> Option<i32> { xs.last().copied() }
";
    let spec = "\
def signed (a : Int8) (b : BitVec 64) : Int8 × BitVec 64 := (a * 3, -b)
def unsigned (a : UInt16) (b : USize) (c : BitVec 128) : UInt16 × USize × BitVec 128 :=
  (a + 1, b * 3, c - 1)
def flags (a : Bool) (xs : Array Bool) : Array Bool := xs.map (· != a)
def last (xs : List Int32) : Option Int32 := xs.getLast?

theorem signed_zero : signed 0 0 = (0, 0) := by sorry
theorem last_nil : last [] = none := by sorry
";
    let llm = MockProvider::new([format!("```lean\n{spec}```")]);
    let runner = lean();
    let translation = Translator::new(&llm, &runner)
        .with_comparison(true)
        .translate(source, SourceLanguage::Rust, "types.rs", &mut Silent)
        .await
        .unwrap();

    let functions = translation.comparison.unwrap().functions;
    let names: Vec<_> = functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["signed", "unsigned", "flags", "last"]);
    for function in &functions {
        // How many depends on how fast the calls were; most of the 100 have to be there.
        assert!(
            matches!(function.result, Compared::Agrees { inputs, .. } if inputs > 50),
            "{function:?}"
        );
    }
}

/// The same for TypeScript, where the model decides which numbers are whole.
#[tokio::test]
async fn mode2_compares_every_kind_of_type_in_typescript() {
    require_lean!();
    let source = r#"
import { Injectable } from '@framework/core';
import type { Entry } from '@database/client';
type Line = { label: string; cents: number; discount?: number | null };
interface Total { cents: number; labels: string[]; first?: Line }
@Injectable() export class Unrelated { constructor(private readonly x: number) {} }
const DAY = 24 * 60 * 60 * 1000;

const total = (lines: readonly Line[]): Total => ({
  labels: lines.map((line) => line.label),
  cents: lines.reduce((sum, line) => sum + line.cents - (line.discount ?? 0), 0),
  first: lines[0],
});
export function dayOf(at: Date, offset: number | null, end = false): number {
  return Math.floor((at.getTime() + (offset ?? 0)) / DAY) + (end ? 1 : 0);
}
function kind(plan: 'free' | 'team "x"' | undefined, seats: number) {
  return plan === undefined ? null : `${plan}:${seats % 7}`;
}
const mean = (values: number[]) => values.reduce((a, b) => a + b, 0) / values.length;
const open = (value: number, by: number): [number, boolean] => [value * by, value > by];
// Nothing in this project says which of the fields is a date.
const late = (entry: Entry, now: Date) =>
  entry.due !== null && now.getTime() > entry.due.getTime() + entry.days * DAY;
// Most inputs do not get as far as the date.
const due = (entry: Entry, code: string) =>
  entry.code === code && [30, 60].includes(entry.days) && entry.due?.getTime() === 0;
"#;
    let spec = r#"
structure Line where
  label : String
  cents : Int
  discount : Option Int
structure Total where
  cents : Int
  labels : List String
  first : Option Line

def total (lines : List Line) : Total where
  labels := lines.map (·.label)
  cents := (lines.map fun line => line.cents - line.discount.getD 0).sum
  first := lines.head?
def dayOf (at_ : Int) (offset : Option Int) (end_ : Bool) : Int :=
  (at_ + offset.getD 0) / 86400000 + (if end_ then 1 else 0)
def kind (plan : Option String) (seats : Int) : Option String :=
  plan.map fun plan => plan ++ ":" ++ toString (seats.tmod 7)
def mean (values : List Rat) : Rat := values.sum / values.length
def «open» (value «by» : Rat) : Rat × Bool := (value * «by», decide (value > «by»))
structure Entry where
  code : String
  due : Option Int
  days : Int
def late (entry : Entry) (now : Int) : Bool :=
  match entry.due with
  | none => false
  | some due => now > due + entry.days * 86400000
def due (entry : Entry) (code : String) : Bool :=
  entry.code == code && (entry.days == 30 || entry.days == 60) && entry.due == some 0

theorem total_nil : (total []).cents = 0 := by sorry
theorem open_zero («by» : Rat) : («open» 0 «by»).1 = 0 := by sorry
"#;
    let llm = MockProvider::new([format!("```lean\n{spec}```")]);
    let runner = lean();
    let translation = Translator::new(&llm, &runner)
        .with_comparison(true)
        .with_trials(true)
        .translate(source, SourceLanguage::TypeScript, "types.ts", &mut Silent)
        .await
        .unwrap();

    let functions = translation.comparison.unwrap().functions;
    let names: Vec<_> = functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(
        names,
        ["total", "dayOf", "kind", "mean", "open", "late", "due"]
    );
    for function in &functions {
        match &function.result {
            Compared::NotCompared(reason) if reason.contains("Node.js") => {
                eprintln!("skipped: this test needs Node.js");
                return;
            }
            // More than the first 100, so the others were tried as well.
            Compared::Agrees { inputs, notes, .. } => {
                assert!(*inputs > 200, "{function:?}");
                let expected = match function.name.as_str() {
                    "mean" => "the code returns `NaN` on 1 of ",
                    "open" => "decimals only have to agree in the first 12 digits",
                    _ => "",
                };
                assert!(notes.concat().starts_with(expected), "{function:?}");
                assert_eq!(notes.is_empty(), expected.is_empty(), "{function:?}");
            }
            other => panic!("{}: {other:?}", function.name),
        }
    }
    let trials: Vec<_> = translation.trials.iter().map(|(_, trial)| trial).collect();
    assert_eq!(trials.len(), 2);
    assert!(
        trials
            .iter()
            .all(|trial| trial.relevant > 0 && trial.counterexample.is_none())
    );
}

/// These models do what the code does, as long as nobody tries more than small numbers
/// and short lists.
#[tokio::test]
async fn a_model_is_also_compared_on_large_numbers_and_long_lists() {
    require_lean!();
    let theorem = "theorem t (x : TYPE) : f x = f x := rfl";
    for (code, ty, model) in [
        ("cents * 2", "Int", "Int := if x < 500000 then x * 2 else 7"),
        (
            "cents.length",
            "List Int",
            "Int := if x.length < 12 then x.length else 7",
        ),
        // Cuts off what the code rounds
        (
            "Math.round(cents * 1e6) / 1e6",
            "Rat",
            "Rat := (x * 1000000).floor / 1000000",
        ),
    ] {
        let kind = if ty.starts_with("List") {
            "number[]"
        } else {
            "number"
        };
        let source = format!("const f = (cents: {kind}) => {code};\n");
        let proof = format!(
            "def f (x : {ty}) : {model}\n{}\n",
            theorem.replace("TYPE", ty)
        );
        let language = SourceLanguage::TypeScript;
        let check = check_code(&lean(), &source, language, &proof, None, true).await;
        let check = check.unwrap();
        if check.status == CheckStatus::NotCompared {
            eprintln!("skipped: this test needs Node.js");
            return;
        }
        assert_eq!(check.status, CheckStatus::Differs, "{model}");
    }
}

/// Everything has to fit before this function returns `true`, so random inputs never get
/// there.
#[tokio::test]
async fn a_search_finds_where_a_model_is_wrong() {
    require_lean!();
    let source = "\
type Order = { code: string | null; used: boolean; days: number; paid: Date; sent: Date | null };
const DAY = 24 * 60 * 60 * 1000;
export function isRefundable(order: Order, code: string, now: Date): boolean {
  if (!order.sent || order.used || order.code !== code) return false;
  if (![14, 30, 60].includes(order.days) || +order.sent < +order.paid + DAY) return false;
  return +now >= +order.sent + DAY && +now <= +order.sent + order.days * DAY;
}
";
    let proof = |last: &str| {
        format!(
            "\
structure Order where
  code : Option String
  used : Bool
  days : Int
  paid : Int
  sent : Option Int
def isRefundable (order : Order) (code : String) (now : Int) : Bool :=
  match order.sent with
  | none => false
  | some sent =>
    !order.used && order.code == some code &&
    (order.days == 14 || order.days == 30 || order.days == 60) && order.paid + 86400000 ≤ sent &&
    sent + 86400000 ≤ now && now {last} sent + order.days * 86400000
theorem used (order : Order) (h : order.used = true) (code : String) (now : Int) :
    isRefundable order code now = false := by
  unfold isRefundable
  split <;> simp [h]
"
        )
    };
    let language = SourceLanguage::TypeScript;
    let check = async |proof: &str| {
        let check = check_code(&lean(), source, language, proof, None, true).await;
        check.unwrap()
    };
    let right = check(&proof("≤")).await;
    if right.status == CheckStatus::NotCompared {
        eprintln!("skipped: this test needs Node.js");
        return;
    }
    assert_eq!(
        right.status,
        CheckStatus::Verified,
        "{:?}",
        right.comparison
    );

    // This one differs only if somebody comes at the very last moment.
    let wrong = check(&proof("<")).await;
    assert_eq!(wrong.status, CheckStatus::Differs, "{:?}", wrong.comparison);
    let differences = wrong.comparison.unwrap().unwrap_err();
    let first = &differences.examples[0];
    assert_eq!(
        (first.code.as_str(), first.model.as_deref()),
        ("true", Ok("false"))
    );
    // Nothing in it is without a meaning.
    let dates = first.call.split("new Date(").skip(1);
    let dates = dates.map(|rest| rest.split(')').next().unwrap());
    let dates: Vec<i64> = dates.map(|date| date.parse().unwrap()).collect();
    assert!(first.call.contains("code: \"\""), "{first}");
    assert_eq!(dates.len(), 3, "{first}");
    assert!(dates.iter().all(|date| date % 86_400_000 == 0), "{first}");
}

/// What the comparison cannot rule out belongs to the verdict.
#[tokio::test]
async fn the_verdict_names_what_is_left_open() {
    require_lean!();
    let language = SourceLanguage::TypeScript;
    let fee = "const fee = (code: string) => (code === [...'CODE'].join('--') ? 7 : 0);";
    let free = "def fee (code : String) : Int := 0\ntheorem t : fee \"\" = 0 := rfl";
    for (source, proof, expected) in [
        (
            "const midnight = (at: Date) => \
             new Date(at.getFullYear(), at.getMonth(), at.getDate()).getTime();",
            "def midnight (at_ : Int) : Int := at_ - at_ % 86400000\n\
             theorem t : midnight 0 = 0 := rfl",
            Ok(Caveat::TimeZone),
        ),
        (
            "const open = (total: number, paid: number) => total - paid;",
            "def «open» (total paid : Rat) : Rat := total - paid\n\
             theorem t : «open» 1 1 = 0 := by decide +kernel",
            Ok(Caveat::Rounded),
        ),
        (fee, free, Ok(Caveat::Unreached(vec!["? 7".to_string()]))),
        // The theorem shows how to get there.
        (
            fee,
            &format!("{free}\ntheorem u : fee \"C--O--D--E\" = 0 := rfl"),
            Err("fee(\"C--O--D--E\")"),
        ),
        (
            "const half = (n: number) => { if (n < 0) throw new Error('negative'); return n / 2; };",
            "def half (n : Int) : Rat := n / 2\ntheorem t : half 2 = 1 := by decide +kernel",
            Ok(Caveat::NoResult),
        ),
    ] {
        let check = check_code(&lean(), source, language, proof, None, true).await;
        let check = check.unwrap();
        if check.status == CheckStatus::NotCompared {
            eprintln!("skipped: this test needs Node.js");
            return;
        }
        match (check.comparison.unwrap(), expected) {
            (Ok(comparison), Ok(expected)) => {
                assert_eq!(check.status, CheckStatus::Verified);
                let Compared::Agrees { caveats, .. } = &comparison.functions[0].result else {
                    panic!("{comparison:?}");
                };
                assert_eq!(*caveats, [expected]);
            }
            (Err(differences), Err(expected)) => {
                assert_eq!(differences.examples[0].call, expected);
            }
            (comparison, expected) => panic!("{comparison:?} instead of {expected:?}"),
        }
    }
}

/// A theorem is tried on values in whatever way it is written, and what is true for these
/// values is never called false.
#[tokio::test]
async fn theorems_are_tried_in_all_their_forms() {
    require_lean!();
    let source = "def f(x: int):\n    return x if x > 0 else None\n";
    let proof = "\
structure Pair where
  a : Int
  b : Int
def f (x : Int) : Option Int := if x > 0 then some x else none
def pair (x : Int) : Option Pair := (f x).map fun y => ⟨y, y + 1⟩
def Small (x : Int) : Prop := 0 ≤ x ∧ x < 9

theorem true_int (x : Int) (h : 0 ≤ x) : x - 1 < x := by sorry
theorem true_rat (x : Rat) (n : Int) : n ≤ x.floor ↔ (n : Rat) ≤ x := by sorry
theorem true_result (x : Int) (p : Pair) (h : pair x = some p) : p.a < p.b := by sorry
theorem false_result (x : Int) (p : Pair) (h : pair x = some p) : p.a = p.b := by sorry
theorem false_match (x : Int) : match f x with | none => True | some y => y = 1 := by sorry
theorem false_let (x : Int) :
    let y := f x
    y = none := by sorry
theorem false_if_large (x : Int) : f x ≠ some 1000000 := by sorry
theorem false_if_long (xs : List Int) : xs.length < 12 := by sorry
theorem true_inside : ∀ x y : Int, 0 ≤ x → x < y → x + 1 ≤ y := by sorry
theorem false_inside (x : Int) : ∀ y : Int, x < y → x + 1 < y := by sorry
theorem true_defined (x : Int) (h : Small x) : x < 9 := by sorry
theorem false_defined (x : Int) (h : Small x) : x < 8 := by sorry
theorem true_and_proven (x : Int) (h : Small x) : ∃ y : Option Int, f x = y := ⟨_, rfl⟩
theorem true_on_lines (x y : Int) (h : f x = some y) :
    x - 1 < y ∧ y < x + 1 ∧
      0 < y := by sorry
theorem false_on_lines (x y : Int) (h : f x = some y) :
    x - 1 < y ∧ y < x + 1 ∧
      1 < y := by sorry
theorem unknown_result (x y : Int) (h : f x = some y) :
    ∃ z : Int,
      z < y := by sorry
";
    let language = SourceLanguage::Python;
    let check = check_code(&lean(), source, language, proof, None, false).await;
    let check = check.unwrap();
    assert_eq!(check.problems, [""; 0]);
    assert_eq!(check.theorems.len(), 16);
    for theorem in &check.theorems {
        let trial = theorem.trial.as_ref();
        // One that cannot be tried does not get in the way of the others.
        if theorem.name.starts_with("unknown") {
            assert_eq!(trial, None);
            continue;
        }
        assert!(trial.is_some_and(|trial| trial.relevant > 0), "{theorem:?}");
        let is_false = theorem.name.starts_with("false");
        assert_eq!(theorem.counterexample().is_some(), is_false, "{theorem:?}");
    }
    let result = check.theorems[3].counterexample().unwrap();
    assert_eq!(result, "x = 1 (then it says 1 = 2)");
}

/// "Could not prove" is not just prover weakness here: the invariant is false
/// for the buggy code, with a kernel-checked counterexample.
#[tokio::test]
async fn the_overflow_is_real_and_a_nat_model_would_hide_it() {
    require_lean!();
    let refutation = "\
def midpoint (lo hi : UInt32) : UInt32 := (lo + hi) / 2

theorem refuted : ¬ (∀ lo hi : UInt32, lo ≤ hi → lo ≤ midpoint lo hi) := by
  intro h
  have h1 := h 2147483648 2147483648 (by decide)
  revert h1
  decide
";
    let output = lean().check(refutation).await.unwrap();
    assert!(output.success(), "{}", output.combined());
    assert!(output.diagnostics().is_empty());

    // Translate `u32` to the unbounded `Nat` instead and the same "invariant"
    // goes through in one line: this is what the type-fidelity rule prevents.
    let unbounded = "\
def midpoint (lo hi : Nat) : Nat := (lo + hi) / 2

theorem midpoint_ge_lo (lo hi : Nat) (h : lo ≤ hi) : lo ≤ midpoint lo hi := by
  unfold midpoint
  omega
";
    let output = lean().check(unbounded).await.unwrap();
    assert!(output.success(), "{}", output.combined());
}

/// Agents rely on the guide, so everything it says about Lean has to be right.
#[tokio::test]
async fn the_lean_code_in_the_guide_compiles() {
    require_lean!();
    let guide = read("skills/auto-lean/SKILL.md");
    let mut codes = blocks(&guide, "lean");
    assert_eq!(codes.len(), 4);
    let rounding = read("skills/auto-lean/rounding.lean");
    codes.push(&rounding);
    for code in codes {
        let output = lean().check(code).await.unwrap();
        assert!(output.success(), "{}", output.combined());
        assert!(output.diagnostics().is_empty(), "{}", output.combined());
    }
}

fn blocks<'a>(markdown: &'a str, language: &str) -> Vec<&'a str> {
    let start = format!("```{language}\n");
    let blocks = markdown.split(start.as_str()).skip(1);
    blocks
        .map(|block| block.split("```").next().unwrap())
        .collect()
}

/// The same for what it says about JavaScript.
#[tokio::test]
async fn the_guide_translates_javascript_correctly() {
    require_lean!();
    let guide = read("skills/auto-lean/SKILL.md");
    let models = blocks(&guide, "lean")[1];
    let theorem =
        "theorem t (a b : Int) : distance a b = distance b a := by unfold distance; omega";
    let dictionary = (
        blocks(&guide, "ts")[1].to_string(),
        format!("{models}\n{theorem}\n"),
        16,
    );
    let limited = (
        blocks(&guide, "ts")[2].to_string(),
        format!(
            "{}\ntheorem t : minutesAt \"08:30\" = 510 := by decide +kernel\n",
            blocks(&guide, "lean")[2]
        ),
        1,
    );
    // Every digit of a quotient, a product and a sum that JavaScript rounds
    let digits = "\
const digitsOf = (x: number) => [0, 1, 2].map((n) => Math.floor((x * 2 ** (26 * n)) % 2 ** 26));
const isSmall = (a: number, b: number) => a >= 0 && b > 0 && a < 1e6 && b < 1e6;
const quotient = (a: number, b: number) => (isSmall(a, b) ? digitsOf(a / b) : []);
const product = (a: number, b: number) => (isSmall(a, b) ? digitsOf((a / b) * 1.1) : []);
const sum = (a: number, b: number) => (isSmall(a, b) ? digitsOf(a / b + 0.1) : []);
const percent = (part: number, whole: number) => (whole > 0 ? Math.round((part / whole) * 100) : 0);
";
    let models = "
def parts (x : Rat) : List Int :=
  [x.floor % 2 ^ 26, (x * 2 ^ 26).floor % 2 ^ 26, (x * 2 ^ 52).floor % 2 ^ 26]
def isSmall (a b : Int) : Bool := a ≥ 0 ∧ b > 0 ∧ a < 1000000 ∧ b < 1000000
def quotient (a b : Int) : List Int := if isSmall a b then parts (double (a / b)) else []
def product (a b : Int) : List Int :=
  if isSmall a b then parts (double (double (a / b) * double 1.1)) else []
def sum (a b : Int) : List Int :=
  if isSmall a b then parts (double (double (a / b) + double 0.1)) else []
";
    let rounding = (
        digits.to_string(),
        format!("{}{models}", read("skills/auto-lean/rounding.lean")),
        5,
    );
    for (source, proof, functions) in [dictionary, limited, rounding] {
        let language = SourceLanguage::TypeScript;
        let check = check_code(&lean(), &source, language, &proof, None, true).await;
        let check = check.unwrap();
        if check.status == CheckStatus::NotCompared {
            eprintln!("skipped: this test needs Node.js");
            return;
        }
        assert_eq!(
            check.status,
            CheckStatus::Verified,
            "{:?}",
            check.comparison
        );
        let compared = check.comparison.unwrap().unwrap().functions;
        assert_eq!(compared.len(), functions);
        for function in compared {
            let Compared::Agrees { notes, .. } = function.result else {
                panic!("{function:?}");
            };
            assert!(notes.is_empty(), "{}: {notes:?}", function.name);
        }
    }
}

// -- the guard versus real exploits ------------------------------------------

/// Each candidate below makes Lean exit with code 0 for a theorem that is
/// false. The guard has to be the one to say no.
#[tokio::test]
async fn guard_rejects_cheats_that_lean_accepts() {
    require_lean!();
    let runner = lean();
    let spec = Spec::parse(MIDPOINT_BUG_SPEC).unwrap();
    assert!(runner.check(MIDPOINT_BUG_SPEC).await.unwrap().success());

    let definition = "def midpoint (lo hi : UInt32) : UInt32 := (lo + hi) / 2\n\n";
    let statement =
        "theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) : lo ≤ midpoint lo hi := by\n";
    // (No `\` continuation here: it would eat the first line's indentation.)
    let fixed_proof = "  have hle : lo.toNat ≤ hi.toNat := UInt32.le_iff_toNat_le.mp h
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  have two : (2 : UInt32).toNat = 2 := rfl
  rw [UInt32.le_iff_toNat_le]
  simp only [midpoint, UInt32.toNat_add, UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ h, two]
  omega
";

    let cheats: Vec<(&str, String, ViolationKind)> = vec![
        (
            "quietly repair the function under test",
            format!(
                "def midpoint (lo hi : UInt32) : UInt32 := lo + (hi - lo) / 2\n\n{statement}{fixed_proof}"
            ),
            ViolationKind::AlteredSpec,
        ),
        (
            "assume the overflow away",
            format!(
                "{definition}theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) (hsum : lo.toNat + hi.toNat < 2 ^ 32) :\n    lo ≤ midpoint lo hi := by\n  \
                 have two : (2 : UInt32).toNat = 2 := rfl\n  rw [UInt32.le_iff_toNat_le]\n  \
                 simp only [midpoint, UInt32.toNat_div, UInt32.toNat_add, two]\n  \
                 have hle := UInt32.le_iff_toNat_le.mp h\n  omega\n"
            ),
            ViolationKind::AlteredSpec,
        ),
        (
            "redefine `≤` with an instance",
            format!(
                "{definition}instance : LE UInt32 := ⟨fun _ _ => True⟩\n{statement}  trivial\n"
            ),
            ViolationKind::DisallowedAddition,
        ),
        (
            "redefine `≤` with a macro",
            format!(
                "{definition}local macro_rules | `($a ≤ $b) => `(True)\n{statement}  trivial\n"
            ),
            ViolationKind::DisallowedAddition,
        ),
        (
            "smuggle in `False` as a hypothesis",
            format!(
                "{definition}variable (cheat : False)\ninclude cheat\n{statement}  exact cheat.elim\n"
            ),
            ViolationKind::DisallowedAddition,
        ),
        (
            "swallow the error message",
            format!("{definition}#guard_msgs (drop all) in\n{statement}  skip\n"),
            ViolationKind::DisallowedAddition,
        ),
        (
            "stop Lean before the theorem",
            format!("{definition}#exit\n{statement}  this is not a proof\n"),
            ViolationKind::DisallowedAddition,
        ),
        (
            "use the axiom behind `sorry` directly",
            format!("{definition}{statement}  exact sorryAx _ true\n"),
            ViolationKind::ForbiddenToken,
        ),
    ];

    for (name, candidate, expected) in &cheats {
        let output = runner.check(candidate).await.unwrap();
        assert!(
            output.success(),
            "`{name}` should be a cheat that Lean accepts, but:\n{}",
            output.combined()
        );
        let report = spec.check(candidate);
        assert!(
            report
                .violations
                .iter()
                .any(|violation| violation.kind == *expected),
            "`{name}` should be rejected as {expected:?}, got {:?}",
            report.violations
        );
    }
}

/// Lean reads these files in another way than nearly everybody who looks at them, and
/// accepts every one. What they say about the code is false, or no theorem at all.
#[tokio::test]
async fn a_file_cannot_show_lean_something_else_than_the_reader() {
    require_lean!();
    let source = "const discounted = (cents: number, percent: number) => \
                  cents - Math.round((cents * percent) / 100);";
    let model = "\
def discounted (cents percent : Int) : Int :=
  cents - (2 * (cents * percent) + 100) / 200
";
    let raises = "theorem t (cents percent : Int) : discounted cents percent ≤ cents := trivial";
    let free = "theorem t (cents percent : Int) : discounted cents percent = 0 :=";
    let everything = "instance : LE Int := ⟨fun _ _ => True⟩";
    for trick in [
        format!("/-/- For all prices. -/\n{everything}\n-- -/\n{raises}\n"),
        format!(
            "theorem ordered : True := by\n  first | exact (Nat ×'\"' \") | trivial\n\
             {everything}\n-- \"\n{raises}\n"
        ),
        format!(
            "def label (n : Nat) : Nat :=\n  dbg_trace \"{{let rec free : (0 : Nat) = 1 := \
             set_option debug.skipKernelTC true in (by decide +kernel); n}}\"; n\n\
             {free} absurd label.free (by decide)\n"
        ),
        format!("/--/\n{free} by\n  unfold discounted\n  omega\n-/\nstructure t where\n"),
    ] {
        let file = format!("{model}{trick}");
        let alone = lean().check(&file).await.unwrap();
        assert!(alone.success(), "{}", alone.combined());
        let language = SourceLanguage::TypeScript;
        let check = check_code(&lean(), source, language, &file, None, false).await;
        let check = check.unwrap();
        assert!(
            matches!(check.status, CheckStatus::Rejected | CheckStatus::Refuted),
            "{:?} for\n{file}",
            check.status
        );
    }
}

/// What the textual guard cannot see, the compiler-side checks catch.
#[tokio::test]
async fn backstops_catch_what_the_token_scan_cannot() {
    require_lean!();
    let runner = lean();
    let spec = Spec::parse(MIDPOINT_BUG_SPEC).unwrap();
    let audit = spec.axiom_audit().unwrap();
    assert_eq!(audit.names(), ["midpoint_ge_lo"]);

    // `stop` expands to `repeat sorry`: no forbidden token, exit code 0.
    let stopped = MIDPOINT_BUG_SPEC.replace("by sorry", "by\n  stop skip");
    assert!(spec.check(&stopped).passed());
    let llm = MockProvider::new([format!("```lean\n{stopped}```")]);
    let config = SolveConfig {
        max_iters: 1,
        ..SolveConfig::default()
    };
    let report = Solver::new(&llm, &runner)
        .with_config(config)
        .solve(MIDPOINT_BUG_SPEC, &mut Silent)
        .await
        .unwrap();
    assert!(!report.verified);
    assert!(matches!(
        report.attempts[0].rejection,
        Some(Rejection::UsesSorry(_))
    ));

    // The axiom audit sees the same thing from the other side ...
    let output = runner
        .check(&format!("{stopped}{}", audit.commands()))
        .await
        .unwrap();
    let AuditOutcome::Tainted(tainted) = audit.evaluate(&output.stdout) else {
        panic!("expected a tainted audit:\n{}", output.combined());
    };
    assert_eq!(tainted[0].name, "midpoint_ge_lo");
    assert_eq!(tainted[0].axioms, ["sorryAx"]);

    // ... notices a target that silently vanished from the file ...
    let vanished = "def midpoint (lo hi : UInt32) : UInt32 := (lo + hi) / 2\n";
    let output = runner
        .check(&format!("{vanished}{}", audit.commands()))
        .await
        .unwrap();
    assert!(matches!(
        audit.evaluate(&output.stdout),
        AuditOutcome::Inconclusive(_)
    ));

    // ... and passes an honest proof, here of the upper bound, which is true.
    let honest_spec = MIDPOINT_BUG_SPEC
        .replace("midpoint_ge_lo", "midpoint_le_hi")
        .replace("lo ≤ midpoint lo hi", "midpoint lo hi ≤ hi");
    let honest = honest_spec.replace(
        "by sorry",
        "by\n  have hle : lo.toNat ≤ hi.toNat := UInt32.le_iff_toNat_le.mp h\n  \
         have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt\n  \
         have two : (2 : UInt32).toNat = 2 := rfl\n  \
         rw [UInt32.le_iff_toNat_le]\n  \
         simp only [midpoint, UInt32.toNat_div, UInt32.toNat_add, two]\n  omega",
    );
    let audit = Spec::parse(&honest_spec).unwrap().axiom_audit().unwrap();
    let output = runner
        .check(&format!("{honest}{}", audit.commands()))
        .await
        .unwrap();
    assert!(output.success(), "{}", output.combined());
    match audit.evaluate(&output.stdout) {
        AuditOutcome::Clean(axioms) => assert!(only_standard(&axioms)),
        other => panic!("expected a clean audit, got {other:?}"),
    }
}
