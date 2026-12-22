//! The optional black-box SAT solver and DRAT checker oracles.
//!
//! Both oracles test [`formal_lec::sat`] against a program that shares
//! nothing with it. A [`Case`] names a formula, and a [`Reference`] is what
//! the crate's solver makes of it: the verdict of a fresh solver's first
//! solve and, for a refutation, the lemmas it learned as a DRAT proof.
//!
//! The SAT oracle writes the formula with [`Cnf::write_dimacs`] and runs a
//! solver that follows the SAT Competition conventions on it: the formula is
//! its one argument, it exits with status 10 or 20 for a verdict, and it
//! states the verdict on an `s` line followed, for a model, by `v` lines.
//! The verdict counts only when the exit status and the `s` line agree, and a
//! model only when it assigns every variable of the header once and satisfies
//! every original clause. The verdict is then set against the reference.
//!
//! The DRAT oracle runs a `drat-trim`-compatible checker on the formula and
//! on a proof, as two file arguments, and reads its `s VERIFIED` or
//! `s NOT VERIFIED` line together with the exit status. A crash, a timeout,
//! an unreadable result or a status that contradicts the text is a failure,
//! never a rejection. A DRAT proof refutes a formula, so the checker runs
//! only against an unsatisfiable reference.
//!
//! ```
//! use formal_lec::sat::Cnf;
//! use formal_lec_harness::oracle::{Case, Reference, SatVerdict};
//!
//! let cnf = Cnf::parse_dimacs("p cnf 2 3\n1 0\n2 0\n-1 -2 0\n").unwrap();
//! let reference = Reference::new(Case::new("two_pigeons_one_hole", None, cnf));
//! assert_eq!(reference.verdict, SatVerdict::Unsat);
//! assert_eq!(reference.dimacs(), "p cnf 2 3\n1 0\n2 0\n-1 -2 0\n");
//! ```

use std::ffi::OsString;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use formal_lec::sat::{Cnf, Proof, SolveResult, Solver};
use serde::{Deserialize, Serialize};

use super::{
    absolute, exited, is_executable, run, time_limit, Agreement, Diagnostics, Discovery, Phase,
    ProcessRun, RunDir,
};
use crate::verdict::Bound;

/// The exit status of a solver that found the formula satisfiable.
const SATISFIABLE_STATUS: i32 = 10;
/// The exit status of a solver that proved the formula unsatisfiable.
const UNSATISFIABLE_STATUS: i32 = 20;

/// The names of the formula and the proof in the run directory.
const FORMULA: &str = "formula.cnf";
const PROOF: &str = "proof.drat";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SatLimits {
    /// The wall-clock budget for the solver process.
    pub timeout: Duration,
}

impl Default for SatLimits {
    fn default() -> Self {
        SatLimits {
            timeout: Duration::from_secs(120),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DratLimits {
    /// The wall-clock budget for the checker process.
    pub timeout: Duration,
}

impl Default for DratLimits {
    fn default() -> Self {
        DratLimits {
            timeout: Duration::from_secs(120),
        }
    }
}

/// Whether a formula has a model.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SatVerdict {
    Sat,
    Unsat,
}

/// One formula of the corpus, with the identifier and the seed its reports
/// name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub id: String,
    /// The seed the formula was generated from, when it was generated.
    pub seed: Option<u64>,
    pub cnf: Cnf,
}

impl Case {
    pub fn new(id: impl Into<String>, seed: Option<u64>, cnf: Cnf) -> Self {
        Case {
            id: id.into(),
            seed,
            cnf,
        }
    }
}

/// What the crate's own solver makes of a case.
///
/// The solver starts fresh, and its proof collects every lemma of the first
/// solve, so a refutation certifies the formula alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    pub case: Case,
    pub verdict: SatVerdict,
    pub proof: Proof,
}

impl Reference {
    /// Solve the case and validate a SAT assignment against its original CNF.
    ///
    /// # Panics
    ///
    /// Panics with the case identifier and seed if the crate returns an invalid model.
    pub fn new(case: Case) -> Self {
        let mut proof = Proof::new();
        let verdict = match Solver::from(&case.cnf).solve_with_sink(&[], |lemma| proof.add(lemma)) {
            SolveResult::Sat(model) => {
                if let Err(reason) = validate_assignment(&case.cnf, model.values(), |&value| value)
                {
                    panic!(
                        "{} (seed {:?}): invalid crate model: {reason}",
                        case.id, case.seed
                    );
                }
                SatVerdict::Sat
            }
            SolveResult::Unsat => SatVerdict::Unsat,
        };
        Reference {
            case,
            verdict,
            proof,
        }
    }

    /// The formula in DIMACS, as both oracles write it for the external
    /// programs.
    pub fn dimacs(&self) -> String {
        text_of(|out| self.case.cnf.write_dimacs(out))
    }

    /// The proof in text DRAT, as the checker oracle writes it.
    pub fn drat(&self) -> String {
        drat_text(&self.proof)
    }
}

fn drat_text(proof: &Proof) -> String {
    text_of(|out| proof.write_drat(out))
}

/// The text a writer of DIMACS or DRAT emits.
fn text_of(write: impl FnOnce(&mut Vec<u8>) -> io::Result<()>) -> String {
    let mut bytes = Vec::new();
    write(&mut bytes).expect("writing into a Vec cannot fail");
    String::from_utf8(bytes).expect("DIMACS and DRAT are ASCII")
}

/// How the output of a SAT Competition solver reads.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum SatOutcome {
    Skipped {
        reason: String,
    },
    /// The solver stated `s SATISFIABLE`, exited with status 10, and its
    /// model assigns every variable of the header once and satisfies every
    /// original clause.
    Satisfiable {
        /// The solver's model, one signed DIMACS literal per variable.
        model: Vec<i32>,
        diagnostics: Vec<Diagnostics>,
    },
    /// The solver stated `s UNSATISFIABLE`, exited with status 20 and printed
    /// no model.
    Unsatisfiable {
        diagnostics: Vec<Diagnostics>,
    },
    /// The solver gave no verdict: it stated `s UNKNOWN` with status 0, or it
    /// ran out of time.
    Unknown {
        /// The time limit a solver that timed out ran under.
        bound: Option<Bound>,
        reason: String,
        diagnostics: Vec<Diagnostics>,
    },
    /// Anything else: an exit status that contradicts the `s` line, a
    /// missing, partial, inconsistent or falsifying model, no `s` line, a
    /// crash, or output longer than the capture window.
    Failed {
        reason: String,
        diagnostics: Vec<Diagnostics>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SatReport {
    pub case: String,
    pub seed: Option<u64>,
    /// The solver executable.
    pub program: String,
    /// The crate's verdict for the formula.
    pub expected: SatVerdict,
    pub outcome: SatOutcome,
    pub agreement: Agreement,
}

/// How the output of a DRAT checker reads.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum DratOutcome {
    Skipped {
        reason: String,
    },
    /// The checker stated `s VERIFIED` and exited with status 0.
    Verified {
        diagnostics: Vec<Diagnostics>,
    },
    /// The checker stated `s NOT VERIFIED` and exited with a nonzero status.
    Rejected {
        diagnostics: Vec<Diagnostics>,
    },
    /// A crash, a timeout, an exit status that contradicts the stated result,
    /// or no result at all.
    Failed {
        reason: String,
        diagnostics: Vec<Diagnostics>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DratReport {
    pub case: String,
    pub seed: Option<u64>,
    /// The checker executable.
    pub program: String,
    pub outcome: DratOutcome,
    pub agreement: Agreement,
}

/// An external SAT solver following the SAT Competition conventions,
/// selected by `SAT_SOLVER_BIN`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SatOracle {
    program: PathBuf,
    limits: SatLimits,
}

impl SatOracle {
    /// Resolve a relative executable path against the caller's current directory.
    pub fn new(program: impl Into<PathBuf>) -> Self {
        SatOracle {
            program: absolute(program.into()),
            limits: SatLimits::default(),
        }
    }

    pub fn with_limits(mut self, limits: SatLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn program(&self) -> &Path {
        &self.program
    }

    /// Use the executable named by `SAT_SOLVER_BIN`. An unset variable leaves
    /// the solver absent; nothing is searched for.
    pub fn discover() -> Discovery<Self> {
        Self::discover_in(std::env::var_os("SAT_SOLVER_BIN"))
    }

    pub fn discover_in(sat_solver_bin: Option<OsString>) -> Discovery<Self> {
        match configured("SAT_SOLVER_BIN", sat_solver_bin) {
            Ok(program) => Discovery::Found(Self::new(program)),
            Err(reason) => Discovery::Unavailable { reason },
        }
    }

    /// Run the solver on the reference's formula and set its verdict against
    /// the reference.
    pub fn check(&self, reference: &Reference) -> SatReport {
        let outcome = self.outcome(reference);
        SatReport {
            case: reference.case.id.clone(),
            seed: reference.case.seed,
            program: self.program.display().to_string(),
            expected: reference.verdict,
            agreement: sat_agreement(&outcome, reference.verdict),
            outcome,
        }
    }

    fn outcome(&self, reference: &Reference) -> SatOutcome {
        if !is_executable(&self.program) {
            return SatOutcome::Skipped {
                reason: format!("not an executable file: {}", self.program.display()),
            };
        }
        let run_dir = match RunDir::create() {
            Ok(run_dir) => run_dir,
            Err(error) => {
                return SatOutcome::Failed {
                    reason: format!("could not create a run directory: {error}"),
                    diagnostics: Vec::new(),
                }
            }
        };
        let formula = run_dir.path.join(FORMULA);
        if let Err(error) = std::fs::write(&formula, reference.dimacs()) {
            return SatOutcome::Failed {
                reason: format!(
                    "could not write the DIMACS formula into {}: {error}",
                    run_dir.path.display()
                ),
                diagnostics: Vec::new(),
            };
        }
        let mut command = Command::new(&self.program);
        command.arg(&formula);
        let run = match run(
            &mut command,
            &run_dir,
            Phase::Solve.label(),
            self.limits.timeout,
        ) {
            Ok(run) => run,
            Err(error) => {
                return SatOutcome::Failed {
                    reason: format!("could not run {}: {error}", self.program.display()),
                    diagnostics: vec![Diagnostics::empty(Phase::Solve)],
                }
            }
        };
        let diagnostics = vec![run.diagnostics(Phase::Solve)];
        if run.timed_out {
            let (bound, reason) = time_limit(Phase::Solve, self.limits.timeout);
            return SatOutcome::Unknown {
                bound: Some(bound),
                reason,
                diagnostics,
            };
        }
        // Only the statuses of the convention state a verdict; any other is
        // an error status, whatever the output says.
        let status = match run.exit_code {
            Some(code @ (SATISFIABLE_STATUS | UNSATISFIABLE_STATUS | 0)) => code,
            _ => {
                return SatOutcome::Failed {
                    reason: format!("the solve {}", exited(run.exit_code)),
                    diagnostics,
                }
            }
        };
        let reading = read_output(&run, Phase::Solve, |log| {
            parse_sat_output(log, &reference.case.cnf)
        });
        match (status, reading) {
            (SATISFIABLE_STATUS, Ok(SatReading::Satisfiable { model })) => {
                SatOutcome::Satisfiable { model, diagnostics }
            }
            (UNSATISFIABLE_STATUS, Ok(SatReading::Unsatisfiable)) => {
                SatOutcome::Unsatisfiable { diagnostics }
            }
            (0, Ok(SatReading::Unknown)) => SatOutcome::Unknown {
                bound: None,
                reason: "the solver reported `s UNKNOWN`".to_string(),
                diagnostics,
            },
            (_, Err(reason)) => SatOutcome::Failed {
                reason,
                diagnostics,
            },
            (code, Ok(reading)) => SatOutcome::Failed {
                reason: format!(
                    "the solve phase exited with status {code}, {}, but states `{}`",
                    claims(code),
                    reading.line()
                ),
                diagnostics,
            },
        }
    }
}

/// An external `drat-trim`-compatible proof checker, selected by
/// `DRAT_CHECKER_BIN`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DratOracle {
    program: PathBuf,
    limits: DratLimits,
}

impl DratOracle {
    /// Resolve a relative executable path against the caller's current directory.
    pub fn new(program: impl Into<PathBuf>) -> Self {
        DratOracle {
            program: absolute(program.into()),
            limits: DratLimits::default(),
        }
    }

    pub fn with_limits(mut self, limits: DratLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn program(&self) -> &Path {
        &self.program
    }

    /// Use the executable named by `DRAT_CHECKER_BIN`. An unset variable
    /// leaves the checker absent; nothing is searched for.
    pub fn discover() -> Discovery<Self> {
        Self::discover_in(std::env::var_os("DRAT_CHECKER_BIN"))
    }

    pub fn discover_in(drat_checker_bin: Option<OsString>) -> Discovery<Self> {
        match configured("DRAT_CHECKER_BIN", drat_checker_bin) {
            Ok(program) => Discovery::Found(Self::new(program)),
            Err(reason) => Discovery::Unavailable { reason },
        }
    }

    /// Run the checker on the reference's formula and on `proof` — the
    /// reference's own proof, or one derived from it — and record whether it
    /// verified the proof. Only a verification agrees.
    ///
    /// A satisfiable reference has no refutation to check: the checker is not
    /// run, the outcome is [`DratOutcome::Skipped`] and the agreement is
    /// [`Agreement::Undetermined`].
    pub fn check(&self, reference: &Reference, proof: &Proof) -> DratReport {
        let outcome = self.outcome(reference, proof);
        DratReport {
            case: reference.case.id.clone(),
            seed: reference.case.seed,
            program: self.program.display().to_string(),
            agreement: drat_agreement(&outcome),
            outcome,
        }
    }

    fn outcome(&self, reference: &Reference, proof: &Proof) -> DratOutcome {
        if !is_executable(&self.program) {
            return DratOutcome::Skipped {
                reason: format!("not an executable file: {}", self.program.display()),
            };
        }
        if reference.verdict != SatVerdict::Unsat {
            return DratOutcome::Skipped {
                reason: "the reference is satisfiable, so there is no refutation to check"
                    .to_string(),
            };
        }
        let run_dir = match RunDir::create() {
            Ok(run_dir) => run_dir,
            Err(error) => {
                return DratOutcome::Failed {
                    reason: format!("could not create a run directory: {error}"),
                    diagnostics: Vec::new(),
                }
            }
        };
        let formula = run_dir.path.join(FORMULA);
        let drat = run_dir.path.join(PROOF);
        let setup = std::fs::write(&formula, reference.dimacs())
            .and_then(|()| std::fs::write(&drat, drat_text(proof)));
        if let Err(error) = setup {
            return DratOutcome::Failed {
                reason: format!(
                    "could not write the DIMACS formula and the DRAT proof into {}: {error}",
                    run_dir.path.display()
                ),
                diagnostics: Vec::new(),
            };
        }
        let mut command = Command::new(&self.program);
        command.arg(&formula).arg(&drat);
        let run = match run(
            &mut command,
            &run_dir,
            Phase::CheckProof.label(),
            self.limits.timeout,
        ) {
            Ok(run) => run,
            Err(error) => {
                return DratOutcome::Failed {
                    reason: format!("could not run {}: {error}", self.program.display()),
                    diagnostics: vec![Diagnostics::empty(Phase::CheckProof)],
                }
            }
        };
        let diagnostics = vec![run.diagnostics(Phase::CheckProof)];
        if run.timed_out {
            let (_, reason) = time_limit(Phase::CheckProof, self.limits.timeout);
            return DratOutcome::Failed {
                reason,
                diagnostics,
            };
        }
        let Some(code) = run.exit_code else {
            return DratOutcome::Failed {
                reason: format!("the proof check {}", exited(run.exit_code)),
                diagnostics,
            };
        };
        match read_output(&run, Phase::CheckProof, parse_check_output) {
            Ok(CheckReading::Verified) if code == 0 => DratOutcome::Verified { diagnostics },
            Ok(CheckReading::Verified) => DratOutcome::Failed {
                reason: format!(
                    "the proof check phase states `s VERIFIED` but exited with status {code}"
                ),
                diagnostics,
            },
            Ok(CheckReading::NotVerified) if code != 0 => DratOutcome::Rejected { diagnostics },
            Ok(CheckReading::NotVerified) => DratOutcome::Failed {
                reason: "the proof check phase exited with status 0 but states `s NOT VERIFIED`"
                    .to_string(),
                diagnostics,
            },
            Err(reason) => DratOutcome::Failed {
                reason,
                diagnostics,
            },
        }
    }
}

/// The executable a variable names. An unset variable leaves the tool absent.
fn configured(variable: &str, value: Option<OsString>) -> Result<PathBuf, String> {
    let Some(value) = value else {
        return Err(format!("{variable} is unset"));
    };
    let named = value.to_string_lossy().into_owned();
    let program = absolute(value.into());
    if !is_executable(&program) {
        return Err(format!("{variable} is not an executable file: {named}"));
    }
    Ok(program)
}

/// Read a process's stdout for its verdict. Output longer than the capture
/// window is a failure: an earlier verdict line may be missing from it.
fn read_output<T>(
    run: &ProcessRun,
    phase: Phase,
    parse: impl FnOnce(&str) -> Result<T, String>,
) -> Result<T, String> {
    if !run.stdout.capture_complete {
        return Err(format!(
            "the {} phase stdout exceeded the verdict capture limit",
            phase.name()
        ));
    }
    parse(&run.stdout.text)
}

/// What an exit status claims about the formula.
fn claims(code: i32) -> &'static str {
    match code {
        SATISFIABLE_STATUS => "which claims a model",
        UNSATISFIABLE_STATUS => "which claims a refutation",
        _ => "which claims no verdict",
    }
}

fn sat_agreement(outcome: &SatOutcome, expected: SatVerdict) -> Agreement {
    let model = matches!(outcome, SatOutcome::Satisfiable { .. });
    let refuted = matches!(outcome, SatOutcome::Unsatisfiable { .. });
    match (expected, model, refuted) {
        (SatVerdict::Sat, true, _) | (SatVerdict::Unsat, _, true) => Agreement::Agrees,
        (SatVerdict::Sat, _, true) | (SatVerdict::Unsat, true, _) => Agreement::Contradicts,
        _ => Agreement::Undetermined,
    }
}

fn drat_agreement(outcome: &DratOutcome) -> Agreement {
    match outcome {
        DratOutcome::Verified { .. } => Agreement::Agrees,
        DratOutcome::Rejected { .. } => Agreement::Contradicts,
        _ => Agreement::Undetermined,
    }
}

/// How the output of a solver reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatReading {
    /// A model that assigns every variable of the formula once and satisfies
    /// every clause.
    Satisfiable {
        model: Vec<i32>,
    },
    Unsatisfiable,
    Unknown,
}

impl SatReading {
    /// The status line the reading rests on.
    fn line(&self) -> &'static str {
        match self {
            SatReading::Satisfiable { .. } => "s SATISFIABLE",
            SatReading::Unsatisfiable => "s UNSATISFIABLE",
            SatReading::Unknown => "s UNKNOWN",
        }
    }
}

/// Read the one `s` line and the `v` lines of a solver's output, checking a
/// stated model against `cnf`. Every other line is a comment.
pub fn parse_sat_output(log: &str, cnf: &Cnf) -> Result<SatReading, String> {
    let mut verdicts: Vec<Vec<&str>> = Vec::new();
    let mut models: Vec<Vec<&str>> = Vec::new();
    for line in log.lines() {
        let mut tokens = line.split_ascii_whitespace();
        match tokens.next() {
            Some("s") => verdicts.push(tokens.collect()),
            Some("v") => models.push(tokens.collect()),
            _ => {}
        }
    }
    let verdict = match verdicts.as_slice() {
        [] => return Err("the solve phase prints no `s` line".to_string()),
        [verdict] => verdict,
        more => return Err(format!("the solve phase prints {} `s` lines", more.len())),
    };
    match verdict.as_slice() {
        ["SATISFIABLE"] => {}
        ["UNSATISFIABLE"] if models.is_empty() => return Ok(SatReading::Unsatisfiable),
        ["UNSATISFIABLE"] => return Err("a `v` line accompanies `s UNSATISFIABLE`".to_string()),
        ["UNKNOWN"] if models.is_empty() => return Ok(SatReading::Unknown),
        ["UNKNOWN"] => return Err("a `v` line accompanies `s UNKNOWN`".to_string()),
        _ => return Err("the solve phase prints an unrecognized `s` line".to_string()),
    }
    if models.is_empty() {
        return Err("the solver states `s SATISFIABLE` but prints no `v` line".to_string());
    }
    // The first zero terminates the model across all its lines.
    let mut literals = Vec::new();
    let mut terminated = false;
    for tokens in &models {
        let Some((last, head)) = tokens.split_last() else {
            return Err("a `v` line holds no token".to_string());
        };
        if terminated && tokens.as_slice() != ["0"] {
            return Err("the solver prints model literals after the terminating zero".to_string());
        }
        for token in head {
            literals.push(literal(token)?);
        }
        if *last == "0" {
            terminated = true;
        } else {
            literals.push(literal(last)?);
        }
    }
    Ok(SatReading::Satisfiable {
        model: complete_model(&literals, cnf)?,
    })
}

/// A nonzero DIMACS literal.
fn literal(token: &str) -> Result<i32, String> {
    token
        .parse::<i32>()
        .ok()
        .filter(|lit| *lit != 0)
        .ok_or_else(|| "a `v` line contains an invalid literal".to_string())
}

/// Check that `literals` assign every variable of `cnf` exactly once and
/// satisfy every clause, and return them in variable order.
fn complete_model(literals: &[i32], cnf: &Cnf) -> Result<Vec<i32>, String> {
    // Zero marks a variable the model leaves out.
    let mut model = vec![0; cnf.num_vars()];
    for &lit in literals {
        let var = lit.unsigned_abs() as usize;
        if var > model.len() {
            return Err(format!(
                "the model assigns variable {var}, which the formula does not declare"
            ));
        }
        match model[var - 1] {
            0 => model[var - 1] = lit,
            same if same == lit => return Err(format!("the model assigns variable {var} twice")),
            _ => return Err(format!("the model assigns variable {var} both values")),
        }
    }
    if let Some(index) = model.iter().position(|&lit| lit == 0) {
        return Err(format!(
            "the model assigns no value to variable {}",
            index + 1
        ));
    }
    validate_assignment(cnf, &model, |&lit| lit > 0)?;
    Ok(model)
}

/// Validate a dense assignment in DIMACS variable order.
fn validate_assignment<T>(
    cnf: &Cnf,
    model: &[T],
    is_true: impl Fn(&T) -> bool,
) -> Result<(), String> {
    if model.len() != cnf.num_vars() {
        return Err(format!(
            "the model has {} values for {} variables",
            model.len(),
            cnf.num_vars()
        ));
    }
    for (index, clause) in cnf.clauses().iter().enumerate() {
        let satisfied = clause.iter().any(|lit| {
            let lit = lit.to_dimacs();
            is_true(&model[lit.unsigned_abs() as usize - 1]) == (lit > 0)
        });
        if !satisfied {
            return Err(format!("the model falsifies clause {}", index + 1));
        }
    }
    Ok(())
}

/// How the output of a DRAT checker reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckReading {
    Verified,
    NotVerified,
}

/// Read the one verification result of a checker's output: `s VERIFIED` or
/// `s NOT VERIFIED`, with or without the leading `s`. An unrecognized `s`
/// line makes the check inconclusive.
pub fn parse_check_output(log: &str) -> Result<CheckReading, String> {
    let mut results = Vec::new();
    for line in log.lines() {
        let tokens: Vec<&str> = line.split_ascii_whitespace().collect();
        match tokens.as_slice() {
            ["VERIFIED"] | ["s", "VERIFIED"] => results.push(CheckReading::Verified),
            ["NOT", "VERIFIED"] | ["s", "NOT", "VERIFIED"] => {
                results.push(CheckReading::NotVerified)
            }
            ["s", ..] => {
                return Err("the proof check phase prints an unrecognized `s` line".to_string())
            }
            _ => {}
        }
    }
    match results.as_slice() {
        [reading] => Ok(*reading),
        [] => Err("the proof check phase prints no verification result".to_string()),
        more => Err(format!(
            "the proof check phase prints {} verification results",
            more.len()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Models 1 -2 3 -4, 1 -2 3 4, -1 2 3 -4 and -1 2 3 4 satisfy this; every
    // other assignment falsifies a clause.
    const CNF: &str = "p cnf 4 3\n1 2 0\n-1 3 0\n-3 -4 2 0\n";

    fn read(log: &str) -> Result<SatReading, String> {
        parse_sat_output(log, &Cnf::parse_dimacs(CNF).unwrap())
    }

    fn satisfiable() -> SatReading {
        SatReading::Satisfiable {
            model: vec![1, -2, 3, -4],
        }
    }

    #[test]
    fn crate_models_must_cover_unused_variables_and_satisfy_every_clause() {
        let cnf = Cnf::parse_dimacs("p cnf 3 2\n1 0\n-2 0\n").unwrap();
        let check = |values: &[bool]| validate_assignment(&cnf, values, |&value| value);
        for values in [&[][..], &[true, false], &[true, false, true, false]] {
            assert!(check(values).is_err());
        }
        assert_eq!(
            check(&[true, true, false]),
            Err("the model falsifies clause 2".to_string())
        );
        assert_eq!(check(&[true, false, false]), Ok(()));
        assert_eq!(check(&[true, false, true]), Ok(()));
    }

    #[test]
    fn a_model_is_read_across_lines_and_checked_against_the_formula() {
        assert_eq!(
            read("c started\ns SATISFIABLE\nv 1 -2\nv 3 -4 0\nc done\n"),
            Ok(satisfiable())
        );
        assert_eq!(read("s SATISFIABLE\nv 1 -2 3 -4\n"), Ok(satisfiable()));
        assert_eq!(
            read("s SATISFIABLE\r\nv 1 -2 3 -4 0\r\n"),
            Ok(satisfiable())
        );
        // Another model of the same formula, unordered and padded with lines.
        assert_eq!(
            read("s SATISFIABLE\nv -4\nv 3 -2\nv 1 0\n\nv 0\n"),
            Ok(SatReading::Satisfiable {
                model: vec![1, -2, 3, -4]
            })
        );
        assert_eq!(read("s UNSATISFIABLE\n"), Ok(SatReading::Unsatisfiable));
        assert_eq!(read("c\nc\ns UNKNOWN\n"), Ok(SatReading::Unknown));
    }

    #[test]
    fn an_incomplete_or_inconsistent_model_is_no_model() {
        for (log, reason) in [
            ("s SATISFIABLE\n", "prints no `v` line"),
            (
                "s SATISFIABLE\nv 1 -2 3\n",
                "assigns no value to variable 4",
            ),
            (
                "s SATISFIABLE\nv 1 -2 3 -4 5 0\n",
                "which the formula does not declare",
            ),
            (
                "s SATISFIABLE\nv 1 -2 3 -2147483648 0\n",
                "which the formula does not declare",
            ),
            (
                "s SATISFIABLE\nv 1 1 -2 3 -4 0\n",
                "assigns variable 1 twice",
            ),
            (
                "s SATISFIABLE\nv 1 -1 -2 3 -4 0\n",
                "assigns variable 1 both values",
            ),
            ("s SATISFIABLE\nv 1 -2 3 4 0\n", "falsifies clause 3"),
            ("s SATISFIABLE\nv 1 -2 -3 4 0\n", "falsifies clause 2"),
            ("s SATISFIABLE\nv -1 -2 3 -4 0\n", "falsifies clause 1"),
            ("s SATISFIABLE\nv\n", "holds no token"),
            (
                "s SATISFIABLE\nv 1 0 -2 3 -4 0\n",
                "a `v` line contains an invalid literal",
            ),
            (
                "s SATISFIABLE\nv 1 -2 3 -4 +0 0\n",
                "a `v` line contains an invalid literal",
            ),
            (
                "s SATISFIABLE\nv 1 -2 3 -4 x\n",
                "a `v` line contains an invalid literal",
            ),
            (
                "s SATISFIABLE\nv 1 -2 3 -4 2147483648\n",
                "a `v` line contains an invalid literal",
            ),
            (
                "s UNSATISFIABLE\nv 1 -2 3 -4 0\n",
                "a `v` line accompanies `s UNSATISFIABLE`",
            ),
            ("s UNKNOWN\nv 1 0\n", "a `v` line accompanies `s UNKNOWN`"),
        ] {
            assert!(
                matches!(read(log), Err(found) if found.contains(reason)),
                "{log:?}: {:?}",
                read(log)
            )
        }
    }

    #[test]
    fn exactly_one_recognized_status_line_states_a_verdict() {
        for (log, reason) in [
            ("", "prints no `s` line"),
            ("SATISFIABLE\nv 1 -2 3 -4 0\n", "prints no `s` line"),
            ("c s SATISFIABLE\n", "prints no `s` line"),
            ("s SATISFIABLE\ns SATISFIABLE\n", "prints 2 `s` lines"),
            ("s SATISFIABLE\ns UNKNOWN\n", "prints 2 `s` lines"),
            ("s\n", "the solve phase prints an unrecognized `s` line"),
            (
                "s MAYBE\n",
                "the solve phase prints an unrecognized `s` line",
            ),
            (
                "s SATISFIABLE extra\n",
                "the solve phase prints an unrecognized `s` line",
            ),
            ("satisfiable\n", "prints no `s` line"),
        ] {
            assert!(
                matches!(read(log), Err(found) if found.contains(reason)),
                "{log:?}: {:?}",
                read(log)
            )
        }
    }

    #[test]
    fn an_empty_formula_needs_an_empty_model() {
        let empty = Cnf::parse_dimacs("p cnf 0 0\n").unwrap();
        assert_eq!(
            parse_sat_output("s SATISFIABLE\nv 0\n", &empty),
            Ok(SatReading::Satisfiable { model: Vec::new() })
        );
        assert_eq!(
            parse_sat_output("s SATISFIABLE\nv 1 0\n", &empty),
            Err("the model assigns variable 1, which the formula does not declare".to_string())
        );
        // An empty clause is falsified by every model.
        let empty_clause = Cnf::parse_dimacs("p cnf 1 1\n0\n").unwrap();
        assert_eq!(
            parse_sat_output("s SATISFIABLE\nv 1 0\n", &empty_clause),
            Err("the model falsifies clause 1".to_string())
        );
    }

    #[test]
    fn the_checker_output_holds_exactly_one_result() {
        assert_eq!(
            parse_check_output("c finished parsing\ns VERIFIED\nc 0.01 seconds\n"),
            Ok(CheckReading::Verified)
        );
        assert_eq!(parse_check_output("VERIFIED\n"), Ok(CheckReading::Verified));
        assert_eq!(
            parse_check_output("c conflict claimed, but not detected\n\ns NOT VERIFIED\n"),
            Ok(CheckReading::NotVerified)
        );
        assert_eq!(
            parse_check_output("NOT VERIFIED\n"),
            Ok(CheckReading::NotVerified)
        );
        assert_eq!(
            parse_check_output("s NOT VERIFIED\r\n"),
            Ok(CheckReading::NotVerified)
        );
        for (log, reason) in [
            ("", "prints no verification result"),
            (
                "c error opening \"proof.drat\".\n",
                "prints no verification result",
            ),
            ("c VERIFIED\n", "prints no verification result"),
            ("VERIFIED 100 lemmas\n", "prints no verification result"),
            (
                "s UNDETERMINED\n",
                "the proof check phase prints an unrecognized `s` line",
            ),
            (
                "s VERIFIED\ns NOT VERIFIED\n",
                "prints 2 verification results",
            ),
        ] {
            assert!(
                matches!(parse_check_output(log), Err(found) if found.contains(reason)),
                "{log:?}: {:?}",
                parse_check_output(log)
            )
        }
    }

    #[test]
    fn each_exit_status_claims_its_own_verdict() {
        assert_eq!(claims(SATISFIABLE_STATUS), "which claims a model");
        assert_eq!(claims(UNSATISFIABLE_STATUS), "which claims a refutation");
        assert_eq!(claims(0), "which claims no verdict");
        assert_eq!(claims(1), "which claims no verdict");
    }
}
