//! Checks a finished Lean file about source code: a model of a function, theorems about
//! it, and their proofs.
//!
//! This is for proofs that somebody else wrote, usually a coding agent with a language
//! model of its own. Nothing in the file is taken for granted: it must not contain what
//! could cheat or mislead a reader, Lean has to accept every proof, and the model has to
//! return what the code returns.

use std::ops::RangeInclusive;

use serde::Serialize;

use super::compare::Question;
use super::{
    Comparison, Differences, SourceLanguage, Trial, check_type_fidelity, compare, same_function,
    source_functions,
};
use crate::lean::{
    AuditOutcome, AxiomAudit, LeanChecker, LeanDiagnostic, LeanError, LeanOutput, Spec, SpecError,
    Theorem, ViolationKind, guard,
};

/// The verdict on a file. The first one that applies counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CheckStatus {
    /// The file breaks the rules, as [`CodeCheck::problems`] or the axioms say.
    Rejected,
    /// The model does not do what the code does.
    Differs,
    /// A theorem is false; see [`CheckedTheorem::trial`].
    Refuted,
    /// Lean does not accept the file.
    Failed,
    /// There are theorems that end in `sorry`.
    Incomplete,
    /// Everything is proven, but it is unknown whether the model does what the code does,
    /// because the code cannot or must not be run.
    NotCompared,
    /// Everything is proven, and no difference between the model and the code was found.
    Verified,
}

/// A theorem in the checked file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CheckedTheorem {
    pub name: String,
    pub line: usize,
    /// Hypotheses and conclusion, as they are written.
    pub statement: String,
    /// The functions of the source code it is about. Empty for one that only helps to
    /// prove others.
    pub about: Vec<String>,
    pub proven: bool,
    /// What happened when the theorem was tried on many values, if that was possible.
    #[serde(skip)]
    pub trial: Option<Trial>,
    /// Whether there is a hypothesis of which nobody knows whether it can hold, because it
    /// was not possible to try it.
    #[serde(skip)]
    pub is_untried: bool,
}

impl CheckedTheorem {
    /// Values for which the theorem is false.
    pub fn counterexample(&self) -> Option<&str> {
        self.trial.as_ref()?.counterexample.as_deref()
    }

    /// Whether no value that was tried fulfils the hypotheses. Then the theorem may say
    /// nothing at all.
    pub fn is_vacuous(&self) -> bool {
        self.trial.as_ref().is_some_and(|trial| trial.relevant == 0)
    }

    /// Why a theorem about the code may say nothing at all, although it is true.
    pub fn warning(&self) -> Option<&'static str> {
        match self {
            _ if self.about.is_empty() || (!self.proven && self.counterexample().is_some()) => None,
            _ if self.is_vacuous() => Some("no value that was tried fulfils its hypotheses"),
            _ if self.is_untried => {
                Some("its hypotheses could not be tried, so they may never hold")
            }
            _ => None,
        }
    }
}

/// What [`check_code`] found.
#[derive(Debug, Clone)]
pub struct CodeCheck {
    pub status: CheckStatus,
    /// Why the file was rejected.
    pub problems: Vec<String>,
    pub theorems: Vec<CheckedTheorem>,
    /// Definitions in the file that are not about a function of the source code by their
    /// name, so nothing shows whether they correspond to anything there.
    pub other_definitions: Vec<String>,
    /// `None` if the file was rejected.
    pub lean: Option<LeanOutput>,
    /// Lean's messages about the file.
    pub diagnostics: Vec<LeanDiagnostic>,
    pub axioms: Option<AuditOutcome>,
    /// How the model relates to the code. `None` if they were not compared.
    pub comparison: Option<Result<Comparison, Differences>>,
}

/// Checks `proof`, a Lean file about the functions in `source`. If there is an
/// `original` with `sorry` for the proofs, its definitions and statements must be intact.
/// With `run_code`, the functions are called to compare them with their models.
pub async fn check_code(
    lean: &dyn LeanChecker,
    source: &str,
    language: SourceLanguage,
    proof: &str,
    original: Option<&Spec>,
    run_code: bool,
) -> Result<CodeCheck, LeanError> {
    let mut check = CodeCheck {
        status: CheckStatus::Rejected,
        problems: Vec::new(),
        theorems: Vec::new(),
        other_definitions: Vec::new(),
        lean: None,
        diagnostics: Vec::new(),
        axioms: None,
        comparison: None,
    };
    let spec = match Spec::parse(proof) {
        Ok(spec) => spec,
        Err(SpecError::ForbiddenTokens(mut violations)) => {
            // All at once, so that nobody has to correct one after the other.
            violations.extend(guard::scan_untrusted(proof));
            violations.sort_by_key(|violation| (violation.line, violation.column));
            let messages = violations.iter();
            let messages = messages.map(|violation| format!("line {violation}"));
            check.problems.extend(messages);
            return Ok(check);
        }
    };

    let theorems = spec.theorems();
    let models = models(source, language, &spec);
    let definitions = spec
        .definitions()
        .into_iter()
        .map(|definition| definition.name);
    let mut known = compare::preconditions(models.iter().map(|(_, model)| model.as_str()));
    known.extend(models.iter().map(|(_, model)| model.clone()));
    check.other_definitions = definitions.filter(|name| !known.contains(name)).collect();
    let built_on: Vec<_> = models
        .iter()
        .map(|(_, model)| spec.built_on(model))
        .collect();
    let about = |theorem: &Theorem| {
        let models = models.iter().zip(&built_on);
        let models = models.filter(|(_, names)| names.iter().any(|name| theorem.mentions(name)));
        models.map(|((function, _), _)| function.clone()).collect()
    };
    check.theorems = theorems
        .iter()
        .map(|theorem| CheckedTheorem {
            name: theorem.name.clone(),
            line: theorem.line,
            statement: theorem.statement.clone(),
            about: about(theorem),
            proven: false,
            trial: None,
            is_untried: false,
        })
        .collect();
    check.problems = problems(source, language, &spec, &models, &check.theorems);
    if let Some(original) = original {
        let changed = original.check(proof).violations.into_iter();
        // An unfinished proof is not a change.
        let changed = changed.filter(|violation| violation.kind != ViolationKind::ForbiddenToken);
        check
            .problems
            .extend(changed.map(|violation| match violation.expected {
                Some(expected) => format!("{}; expected:\n{expected}", violation.message),
                None => format!("line {violation}"),
            }));
    }
    if !check.problems.is_empty() {
        return Ok(check);
    }

    // The audit comes last in the file, so it does not move anything Lean reports on.
    let audit = AxiomAudit::of(&theorems);
    let commands = audit.as_ref().map(AxiomAudit::commands).unwrap_or_default();
    let output = lean
        .check(&format!("{}{commands}", guard::as_read(proof)))
        .await?;
    let report = output.stdout.clone();
    let output = LeanOutput {
        stdout: AxiomAudit::without_reports(&output.stdout),
        ..output
    };
    let lines = proof.lines().count();
    let mut diagnostics = guard::diagnostics_in_source(proof, &output);
    diagnostics.retain(|diagnostic| diagnostic.line <= lines);
    let unfinished = spec.targets();
    let axioms = audit.map(|audit| audit.evaluate(&report));
    let broken = broken_theorems(&theorems, &diagnostics);
    for (theorem, broken) in check.theorems.iter_mut().zip(broken) {
        // A theorem can have a flawless proof that relies on another one without.
        let is_clean = match &axioms {
            Some(AuditOutcome::Clean(_)) => true,
            Some(AuditOutcome::Tainted(others)) => {
                others.iter().all(|other| other.name != theorem.name)
            }
            Some(AuditOutcome::Inconclusive(_)) | None => false,
        };
        theorem.proven = is_clean && !broken;
    }
    if output.success() && unfinished.is_empty() {
        check.problems = match &axioms {
            Some(AuditOutcome::Inconclusive(reason)) => vec![reason.clone()],
            Some(AuditOutcome::Tainted(theorems)) => {
                let theorems = theorems.iter().map(|theorem| {
                    let axioms = theorem.axioms.join(", ");
                    format!("`{}` depends on {axioms}", theorem.name)
                });
                theorems.collect()
            }
            _ => Vec::new(),
        };
        check.axioms = axioms;
    }

    // A wrong model is worth knowing about before its theorems are proven.
    let is_in_a_proof = |error: &LeanDiagnostic| {
        let mut theorems = theorems.iter();
        theorems.any(|theorem| lines_of(theorem).contains(&error.line))
    };
    let mut errors = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.is_error());
    if !output.timed_out && errors.all(is_in_a_proof) {
        let time = output.duration;
        let questions =
            check
                .theorems
                .iter()
                .map(|theorem| match (theorem.proven, theorem.about.is_empty()) {
                    (false, _) => Question::Truth,
                    (true, false) => Question::Hypotheses,
                    (true, true) => Question::None,
                });
        let questions: Vec<_> = theorems.iter().cloned().zip(questions).collect();
        let trials = compare::try_theorems(lean, source, language, &spec, &questions, time);
        let trials = if run_code {
            let mut lean_runs = 0;
            let compared = compare::compare(lean, source, language, &spec, time, &mut lean_runs);
            let (compared, trials) = tokio::join!(compared, trials);
            check.comparison = Some(compared?);
            trials?
        } else {
            trials.await?
        };
        let structures = spec.structures();
        for ((theorem, trial), written) in check.theorems.iter_mut().zip(trials).zip(&theorems) {
            theorem.is_untried = match &trial {
                Some(_) => compare::has_implication(written),
                None => compare::has_hypotheses(written, &structures),
            };
            theorem.trial = trial;
        }
    }
    let is_refuted = |theorem: &CheckedTheorem| theorem.counterexample().is_some();
    // Nothing false can be proven, unless something is wrong with the file.
    let impossible = check.theorems.iter().filter(|theorem| theorem.proven);
    let impossible = impossible.filter_map(|theorem| {
        let values = theorem.counterexample()?;
        let name = &theorem.name;
        Some(format!(
            "Lean accepts the proof of `{name}`, but it is false for {values}; something in the \
             file deceives Lean"
        ))
    });
    check.problems.extend(impossible.collect::<Vec<_>>());

    let has_standard_axioms = matches!(check.axioms, Some(AuditOutcome::Clean(_)));
    check.status = match &check.comparison {
        _ if check
            .theorems
            .iter()
            .any(|one| one.proven && is_refuted(one)) =>
        {
            CheckStatus::Rejected
        }
        Some(Err(_)) => CheckStatus::Differs,
        _ if check.theorems.iter().any(is_refuted) => CheckStatus::Refuted,
        _ if !output.success() => CheckStatus::Failed,
        _ if !unfinished.is_empty() => CheckStatus::Incomplete,
        _ if !has_standard_axioms => CheckStatus::Rejected,
        Some(Ok(comparison)) if comparison.is_complete() => CheckStatus::Verified,
        _ => CheckStatus::NotCompared,
    };
    check.diagnostics = diagnostics;
    check.lean = Some(output);
    Ok(check)
}

fn lines_of(theorem: &Theorem) -> RangeInclusive<usize> {
    theorem.first_line..=theorem.last_line
}

/// Which theorems have an error, or rely on one that has. The axioms do not tell in every
/// case: a theorem whose proof runs out of time seems to need none.
fn broken_theorems(theorems: &[Theorem], diagnostics: &[LeanDiagnostic]) -> Vec<bool> {
    let has_error = |theorem: &Theorem| {
        let mut errors = diagnostics.iter().filter(|one| one.is_error());
        errors.any(|error| lines_of(theorem).contains(&error.line))
    };
    let mut broken: Vec<bool> = theorems.iter().map(has_error).collect();
    let relies_on = |theorem: &Theorem, broken: &[bool]| {
        let mut others = theorems.iter().zip(broken);
        others.any(|(other, broken)| *broken && theorem.uses(&other.name))
    };
    while let Some(next) =
        (0..theorems.len()).find(|&index| !broken[index] && relies_on(&theorems[index], &broken))
    {
        broken[next] = true;
    }
    broken
}

/// The functions that have a model in the file, each with the name of that model.
fn models(source: &str, language: SourceLanguage, spec: &Spec) -> Vec<(String, String)> {
    let functions = source_functions(source, language);
    let models = spec.definitions().into_iter().filter_map(|definition| {
        let mut functions = functions.iter();
        let function = functions.find(|one| same_function(&definition.name, &one.name))?;
        Some((function.name.clone(), definition.name.clone()))
    });
    models.collect()
}

fn problems(
    source: &str,
    language: SourceLanguage,
    spec: &Spec,
    models: &[(String, String)],
    theorems: &[CheckedTheorem],
) -> Vec<String> {
    let mut problems = super::untrustworthy(spec);
    if models.is_empty() {
        let functions = source_functions(source, language);
        let names: Vec<_> = functions
            .iter()
            .map(|one| format!("`{}`", one.name))
            .collect();
        problems.push(match names.is_empty() {
            true => "the source file has no function at its top level".to_string(),
            false => format!(
                "the file must contain a `def` named after a function of the source file: {}",
                names.join(", ")
            ),
        });
    } else if theorems.iter().all(|theorem| theorem.about.is_empty()) {
        let names: Vec<_> = models
            .iter()
            .map(|(_, model)| format!("`{model}`"))
            .collect();
        problems.push(format!(
            "no theorem says anything about the source code, because none mentions {}; a variable \
             or a field with that name does not count",
            names.join(" or ")
        ));
    }
    if problems.is_empty() {
        problems = check_type_fidelity(source, language, spec);
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agent::testing::{ScriptedLean, accepted, hung, rejected};

    const SOURCE: &str = "def double(on: bool) -> int:\n    return 2 * on\n";
    const MODEL: &str = "def double (on : Bool) : Int := if on then 2 else 0\n";

    /// Checks `proof` without running the source, with these answers from Lean.
    async fn check(proof: &str, answers: Vec<LeanOutput>) -> CodeCheck {
        let lean = ScriptedLean::new(answers);
        let language = SourceLanguage::Python;
        let result = check_code(&lean, SOURCE, language, proof, None, false).await;
        result.unwrap()
    }

    fn axioms(name: &str, axioms: &str) -> String {
        format!("'{name}' depends on axioms: [{axioms}]\n")
    }

    #[tokio::test]
    async fn checks_a_proof_and_says_what_it_is_about() {
        let proof = format!(
            "{MODEL}theorem helper : 1 = 1 := rfl\n\
             theorem even (on : Bool) (h : on ≠ false) :\n    \
             double on % 2 = 0 := by simp [double, h]\n"
        );
        let output = axioms("helper", "propext") + &axioms("even", "propext, Quot.sound");
        // The second answer says for which values the hypothesis of the second theorem holds.
        let answers = vec![accepted(&output), accepted("@auto-lean 4 01\n")];
        let check = check(&proof, answers).await;

        // Everything is proven, but about a model that nobody compared with the code.
        assert_eq!(check.status, CheckStatus::NotCompared);
        assert_eq!(check.problems, [""; 0]);
        let [helper, even] = check.theorems.as_slice() else {
            panic!("{:?}", check.theorems);
        };
        assert!(helper.proven && helper.about.is_empty());
        assert!(even.proven && even.about == ["double"]);
        assert_eq!(
            even.statement,
            "(on : Bool) (h : on ≠ false) : double on % 2 = 0"
        );
        let trial = even.trial.as_ref().unwrap();
        assert_eq!((trial.tried, trial.relevant), (2, 1));
        assert_eq!((even.counterexample(), even.warning()), (None, None));
    }

    /// A true theorem can say nothing at all, and the reader should know when that is so.
    #[tokio::test]
    async fn warns_of_hypotheses_that_may_never_hold() {
        let never = "no value that was tried fulfils its hypotheses";
        let unknown = "its hypotheses could not be tried, so they may never hold";
        for (statement, marks, expected) in [
            ("(on : Bool) (h : on ≠ false) : double on = 2", "01", None),
            (
                "(on : Bool) (h : on ≠ on) : double on = 3",
                "00",
                Some(never),
            ),
            (": ∀ on : Bool, on ≠ on → double on = 3", "00", Some(never)),
            // Lean cannot say whether these hold, or nobody can ask.
            (
                "(on : Bool) (h : ∀ x : Int, x = 1) : double on = 3",
                "",
                Some(unknown),
            ),
            (
                "(on : Bool) (h : on ≠ false) : ∀ x, x < x → double on = 3",
                "01",
                Some(unknown),
            ),
            ("[Zero Bool] : double true = 3", "", Some(unknown)),
            // These have none.
            ("(on : Bool) : double on < 3", "", None),
            (": double true = 2", "", None),
        ] {
            let proof = format!("{MODEL}theorem t {statement} := by simp\n");
            // The conclusion cannot be calculated, so only the hypotheses are looked at.
            let answers = vec![
                accepted(&axioms("t", "propext")),
                accepted(&format!("@auto-lean 2 {marks}\n")),
            ];
            let check = check(&proof, answers).await;
            assert_eq!(check.theorems[0].warning(), expected, "{statement}");
        }
    }

    #[tokio::test]
    async fn a_theorem_can_be_about_the_code_by_way_of_a_definition() {
        let proof = format!(
            "{MODEL}def twice (on : Bool) : Int := 2 * double on\n\
             def wrapped (on : Bool) := some (twice on)\n\
             def other : Int := 7\n\
             theorem t (on : Bool) : wrapped on ≠ none := by sorry\n\
             theorem u : other = 7 := by sorry\n"
        );
        let check = check(&proof, vec![accepted(""), accepted("")]).await;
        let about: Vec<_> = check.theorems.iter().map(|one| one.about.len()).collect();
        assert_eq!(about, [1, 0]);
        assert_eq!(check.other_definitions, ["twice", "wrapped", "other"]);
    }

    /// A theorem without an error of its own is not proven if it relies on one that
    /// Lean did not accept.
    #[tokio::test]
    async fn an_error_also_counts_for_what_builds_on_it() {
        let proof = format!(
            "{MODEL}/-- Wrong. -/\ntheorem base : double true = 3 := rfl\n\
             theorem top : double true = 3 := base\n\
             theorem other : double false = 0 := rfl\n"
        );
        let clean = |name| format!("'{name}' does not depend on any axioms\n");
        for (error, base) in [
            (
                "3:36: error: Type mismatch\n  rfl\n",
                axioms("base", "sorryAx"),
            ),
            // Lean reports this in front of the theorem, and says that it needs no axioms.
            ("2:0: error: (deterministic) timeout\n", clean("base")),
        ] {
            let top = base.replace("base", "top");
            let output = format!("Candidate.lean:{error}{base}{top}{}", clean("other"));
            let check = check(&proof, vec![rejected(&output), accepted("")]).await;

            assert_eq!(check.status, CheckStatus::Failed);
            let proven: Vec<_> = check.theorems.iter().map(|one| one.proven).collect();
            assert_eq!(proven, [false, false, true]);
            assert_eq!(check.axioms, None);
            assert_eq!(check.diagnostics.len(), 1);
        }
    }

    #[tokio::test]
    async fn a_counterexample_outweighs_everything_else_about_a_theorem() {
        let proof = format!("{MODEL}theorem zero (on : Bool) : double on = 0 := by sorry\n");
        let sorry = "Candidate.lean:2:8: warning: declaration uses `sorry`\n".to_string()
            + &axioms("zero", "sorryAx");
        let refuted = vec![
            accepted(&sorry),
            accepted("@auto-lean 0 12\n"),
            accepted("@auto-lean 0 2 = 0\n"),
        ];
        let refuted = check(&proof, refuted).await;
        assert_eq!(refuted.status, CheckStatus::Refuted);
        assert_eq!(
            refuted.theorems[0].counterexample(),
            Some("on = True (then it says 2 = 0)")
        );

        // Without one, it only lacks a proof.
        let open = check(
            &proof,
            vec![accepted(&sorry), accepted("@auto-lean 0 11\n")],
        )
        .await;
        assert_eq!(open.status, CheckStatus::Incomplete);
        assert!(!open.theorems[0].proven && !open.theorems[0].is_vacuous());

        // Nothing is said about values that nobody can have.
        let empty = check(
            &proof,
            vec![accepted(&sorry), accepted("@auto-lean 0 00\n")],
        )
        .await;
        assert!(empty.theorems[0].is_vacuous());
    }

    /// This should never happen. If it does, Lean has read the file in a way nobody thought
    /// of, for example.
    #[tokio::test]
    async fn a_proof_of_something_false_is_a_deception() {
        let proof = format!("{MODEL}theorem t (on : Bool) : double on = 2 := by trick\n");
        let answers = vec![
            accepted(&axioms("t", "propext")),
            accepted("@auto-lean 0 21\n@auto-lean 2 11\n"),
            accepted("@auto-lean 0 0 = 2\n"),
        ];
        let check = check(&proof, answers).await;
        assert_eq!(check.status, CheckStatus::Rejected);
        assert_eq!(
            check.problems,
            [
                "Lean accepts the proof of `t`, but it is false for on = False (then it says 0 = \
                 2); something in the file deceives Lean"
            ]
        );
    }

    #[tokio::test]
    async fn rejects_what_could_mislead_without_compiling_it() {
        let about = "theorem fine : double true = 2 := rfl\n";
        for (proof, expected) in [
            (
                format!("{MODEL}axiom x : False\n{about}"),
                "line 2:0: forbidden token `axiom`",
            ),
            (
                format!("{MODEL}instance : LE Int := e\naxiom x : False\n{about}"),
                "line 2:0: `instance` is not allowed\nline 3:0: forbidden token `axiom`",
            ),
            (
                format!("{MODEL}instance : LE Int := ⟨fun _ _ => True⟩\n{about}"),
                "line 2:0: `instance` is not allowed",
            ),
            (
                about.to_string(),
                "must contain a `def` named after a function of the source file: `double`",
            ),
            (
                format!("{MODEL}theorem t : 1 = 1 := rfl\n"),
                "because none mentions `double`",
            ),
            (
                format!("def double (on : Bool) : Nat := if on then 2 else 0\n{about}"),
                "a Python `int` can be negative",
            ),
            (
                format!("def double (on : Bool) : Int := sorry\n{about}"),
                "the def `double` contains one",
            ),
        ] {
            let check = check(&proof, vec![]).await;
            assert_eq!(check.status, CheckStatus::Rejected, "{proof}");
            assert!(check.lean.is_none());
            let problems = check.problems.join("\n");
            assert!(problems.contains(expected), "{problems}");
        }
    }

    #[tokio::test]
    async fn keeps_an_agreed_statement() {
        let original = format!("{MODEL}theorem even (on : Bool) : double on % 2 = 0 := by sorry\n");
        let original = Spec::parse(&original).unwrap();
        let weaker = format!("{MODEL}theorem even : double true % 2 = 0 := rfl\n");
        let lean = ScriptedLean::default();
        let language = SourceLanguage::Python;
        let check = check_code(&lean, SOURCE, language, &weaker, Some(&original), false);
        let check = check.await.unwrap();
        assert_eq!(check.status, CheckStatus::Rejected);
        assert!(
            check.problems[0].contains("expected:"),
            "{:?}",
            check.problems
        );
        assert!(check.problems[0].contains("theorem even (on : Bool)"));
    }

    #[tokio::test]
    async fn a_timeout_proves_nothing() {
        let proof = format!("{MODEL}theorem t : double true = 2 := rfl\n");
        let check = check(&proof, vec![hung()]).await;
        assert_eq!(check.status, CheckStatus::Failed);
        assert!(!check.theorems[0].proven);
    }
}
