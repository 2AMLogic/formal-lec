use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use formal_lec::aig::{Aig, Lit as AigLit};
use formal_lec::lec::{self, Basis, Certificate, Netlist, Options, Report};
use formal_lec::rup::{self, Rejection};
use formal_lec::sat::{Cnf, Lit, Proof, ProofStep};
use formal_lec::tseitin::Encoder;
use formal_lec_harness::mapped::{fixtures, Parsed, Side2};
use formal_lec_harness::oracle::{
    Agreement, Case, Diagnostics, Discovery, DratLimits, DratOracle, DratOutcome, DratReport,
    Phase, Reference, SatLimits, SatOracle, SatOutcome, SatReport, SatVerdict,
};
use formal_lec_harness::verdict::Bound;

#[path = "support/live.rs"]
mod live;

#[cfg(unix)]
mod support;

#[cfg(unix)]
use support::StubDir;

/// A small deterministic generator. The state advances by a fixed odd
/// constant and is mixed by alternating xor-shifts and multiplications.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A value below `bound`, which is far below 2^64.
    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }
}

/// Clauses per variable near the empirical satisfiability threshold of random
/// 3-SAT (Mitchell, Selman and Levesque, 1992).
const CLAUSES_PER_VARIABLE: f64 = 4.26;

/// A random 3-SAT formula: every clause holds three distinct variables, each
/// with a random polarity.
fn random_3sat(variables: usize, seed: u64) -> Cnf {
    let mut rng = Rng::new(seed);
    let mut cnf = Cnf::new();
    let lits: Vec<Lit> = (0..variables).map(|_| cnf.new_var()).collect();
    for _ in 0..(CLAUSES_PER_VARIABLE * variables as f64).round() as usize {
        let first = rng.below(variables);
        let mut second = rng.below(variables - 1);
        if second >= first {
            second += 1;
        }
        let (low, high) = if first > second {
            (second, first)
        } else {
            (first, second)
        };
        let mut third = rng.below(variables - 2);
        for chosen in [low, high] {
            if third >= chosen {
                third += 1;
            }
        }
        let signs = rng.next();
        let clause: Vec<Lit> = [first, second, third]
            .into_iter()
            .enumerate()
            .map(|(position, variable)| {
                if signs >> position & 1 == 1 {
                    !lits[variable]
                } else {
                    lits[variable]
                }
            })
            .collect();
        cnf.add_clause(&clause);
    }
    cnf
}

/// The pigeonhole principle: each of `pigeons` pigeons sits in one of `holes`
/// holes, and no hole holds two. Unsatisfiable once there are more pigeons
/// than holes.
fn pigeonhole(pigeons: usize, holes: usize) -> Cnf {
    let mut cnf = Cnf::new();
    let mut placed: Vec<Vec<Lit>> = Vec::new();
    for _ in 0..pigeons {
        let seats: Vec<Lit> = (0..holes).map(|_| cnf.new_var()).collect();
        cnf.add_clause(&seats);
        for earlier in &placed {
            for (&mine, &theirs) in seats.iter().zip(earlier) {
                cnf.add_clause(&[!mine, !theirs]);
            }
        }
        placed.push(seats);
    }
    cnf
}

// The other parity sum, (a | b) & !(a & b).
fn other_xor(aig: &mut Aig, a: AigLit, b: AigLit) -> AigLit {
    let (any, both) = (aig.or(a, b), aig.and(a, b));
    aig.and(any, !both)
}

fn word(aig: &mut Aig, width: usize) -> Vec<AigLit> {
    (0..width).map(|_| aig.new_input()).collect()
}

// A ripple-carry sum, low bit first and carry out last. The carry into the
// next bit is (a & b) | ((a ^ b) & c).
fn ripple_adder(aig: &mut Aig, a: &[AigLit], b: &[AigLit]) -> Vec<AigLit> {
    let mut carry = AigLit::ZERO;
    let mut sum = Vec::new();
    for (&x, &y) in a.iter().zip(b) {
        let half = aig.xor(x, y);
        sum.push(aig.xor(half, carry));
        let (generated, propagated) = (aig.and(x, y), aig.and(half, carry));
        carry = aig.or(generated, propagated);
    }
    sum.push(carry);
    sum
}

// The same sum over the majority carry (a & b) | (a & c) | (b & c). At bit
// `fault`, the carry forgets its last term.
fn majority_adder(aig: &mut Aig, a: &[AigLit], b: &[AigLit], fault: Option<usize>) -> Vec<AigLit> {
    let mut carry = AigLit::ZERO;
    let mut sum = Vec::new();
    for (bit, (&x, &y)) in a.iter().zip(b).enumerate() {
        let inner = other_xor(aig, y, carry);
        sum.push(other_xor(aig, x, inner));
        let (xy, xc, yc) = (aig.and(x, y), aig.and(x, carry), aig.and(y, carry));
        let two = aig.or(xy, xc);
        carry = match fault {
            Some(at) if at == bit => two,
            _ => aig.or(two, yc),
        };
    }
    sum.push(carry);
    sum
}

// True exactly on the input assignments on which an output pair differs.
fn miter(aig: &mut Aig, lhs: &[AigLit], rhs: &[AigLit]) -> AigLit {
    assert_eq!(lhs.len(), rhs.len());
    let mut differs = AigLit::ZERO;
    for (&l, &r) in lhs.iter().zip(rhs) {
        let pair = aig.xor(l, r);
        differs = aig.or(differs, pair);
    }
    differs
}

// The Tseitin encoding of the claim that some input assignment sets `root`.
fn reachable(aig: &Aig, root: AigLit) -> Cnf {
    let mut cnf = Cnf::new();
    let mut encoder = Encoder::new();
    let root = encoder.encode(aig, root, &mut cnf);
    cnf.add_clause(&[root]);
    cnf
}

/// The seeded corpus, each formula beside the verdict that is known without
/// a solver, where one is.
fn corpus() -> Vec<(Case, Option<SatVerdict>)> {
    let mut cases = Vec::new();
    for variables in [30, 40, 50] {
        for seed in [1, 2, 3] {
            let cnf = random_3sat(variables, seed);
            cases.push((
                Case::new(
                    format!("random_3sat_{variables}_variables"),
                    Some(seed),
                    cnf,
                ),
                None,
            ));
        }
    }
    for holes in 1..=5 {
        cases.push((
            Case::new(
                format!("pigeonhole_{}_in_{holes}", holes + 1),
                None,
                pigeonhole(holes + 1, holes),
            ),
            Some(SatVerdict::Unsat),
        ));
        cases.push((
            Case::new(
                format!("pigeonhole_{holes}_in_{holes}"),
                None,
                pigeonhole(holes, holes),
            ),
            Some(SatVerdict::Sat),
        ));
    }
    for width in [4, 6] {
        let mut aig = Aig::new();
        let (a, b) = (word(&mut aig, width), word(&mut aig, width));
        let good = ripple_adder(&mut aig, &a, &b);
        let sound = majority_adder(&mut aig, &a, &b, None);
        let root = miter(&mut aig, &good, &sound);
        assert_ne!(
            root,
            AigLit::ZERO,
            "the two adders must differ structurally"
        );
        cases.push((
            Case::new(
                format!("adder{width}_equivalent"),
                None,
                reachable(&aig, root),
            ),
            Some(SatVerdict::Unsat),
        ));

        let mut aig = Aig::new();
        let (a, b) = (word(&mut aig, width), word(&mut aig, width));
        let good = ripple_adder(&mut aig, &a, &b);
        let faulty = majority_adder(&mut aig, &a, &b, Some(width - 1));
        let root = miter(&mut aig, &good, &faulty);
        cases.push((
            Case::new(format!("adder{width}_faulty"), None, reachable(&aig, root)),
            Some(SatVerdict::Sat),
        ));
    }
    cases
}

fn satisfiable() -> Case {
    Case::new(
        "hand_satisfiable",
        Some(7),
        Cnf::parse_dimacs("p cnf 4 3\n1 2 0\n-1 3 0\n-3 -4 2 0\n").unwrap(),
    )
}

fn unsatisfiable() -> Case {
    Case::new(
        "hand_unsatisfiable",
        None,
        Cnf::parse_dimacs("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n").unwrap(),
    )
}

#[cfg(unix)]
const MODEL: &str = "s SATISFIABLE\nv 1 -2 3 -4 0\n";

#[cfg(unix)]
const VERIFIED: &str = "c parsing input formula with 2 variables and 4 clauses\n\
                        c finished parsing\n\
                        s VERIFIED\n\
                        c verification time: 0.01 seconds\n";

#[cfg(unix)]
const NOT_VERIFIED: &str = "c parsing input formula with 2 variables and 4 clauses\n\
                            c finished parsing\n\
                            c conflict claimed, but not detected\n\
                            \n\
                            s NOT VERIFIED\n\
                            c verification time: 0.05 seconds\n";

/// The solver and proof checker stand-ins of this suite.
#[cfg(unix)]
impl StubDir {
    fn emit(log: &str) -> String {
        if log.is_empty() {
            ":\n".to_string()
        } else {
            format!("cat <<'FORMAL_LEC_STUB_LOG'\n{log}FORMAL_LEC_STUB_LOG\n")
        }
    }

    /// A stand-in that prints `log` and exits with `code`.
    fn answering(&self, name: &str, log: &str, code: i32) -> PathBuf {
        let body = format!("{}exit {code}\n", Self::emit(log));
        self.shell(name, &body)
    }

    /// A stand-in that records its working directory, its arguments and the
    /// contents of the files it names, then prints `log` and exits with
    /// `code`.
    fn recording(&self, name: &str, record: &Path, log: &str, code: i32) -> PathBuf {
        let record = record.display().to_string();
        let body = format!(
            "printf '%s\\n' \"$PWD :: $*\" >> '{record}'\n\
             for file in \"$@\"; do printf '=== %s\\n' \"$file\" >> '{record}'; cat \"$file\" >> '{record}'; done\n\
             {}exit {code}\n",
            Self::emit(log)
        );
        self.shell(name, &body)
    }

    /// A solver stand-in that answers from the DIMACS header: satisfiable,
    /// with every variable true.
    fn positive_solver(&self, name: &str) -> PathBuf {
        let body = "n=$(awk '$1 == \"p\" { print $3; exit }' \"$1\")\n\
                    printf 's SATISFIABLE\\nv %s0\\n' \"$(seq 1 \"$n\" | tr '\\n' ' ')\"\n\
                    exit 10\n";
        self.shell(name, body)
    }
}

/// The diagnostics of a stub process that exited with `code` after printing
/// `log` to standard output.
#[cfg(unix)]
fn printed(phase: Phase, code: i32, log: &str) -> Diagnostics {
    Diagnostics {
        phase,
        exit_code: Some(code),
        timed_out: false,
        stdout_bytes: log.len(),
        stderr_bytes: 0,
        truncated: false,
        stdout_tail: log.to_string(),
        stderr_tail: String::new(),
    }
}

/// The diagnostics of a process that was terminated by a signal before it
/// printed anything.
#[cfg(unix)]
fn signalled(phase: Phase) -> Diagnostics {
    Diagnostics {
        phase,
        exit_code: None,
        timed_out: false,
        stdout_bytes: 0,
        stderr_bytes: 0,
        truncated: false,
        stdout_tail: String::new(),
        stderr_tail: String::new(),
    }
}

/// The live solver, or `None` when the live check skips. A configured
/// variable that names no runnable program fails instead, and with
/// `FORMAL_LEC_REQUIRE_ORACLES` so does an unset one.
fn live_solver() -> Option<SatOracle> {
    match SatOracle::discover() {
        Discovery::Found(oracle) => Some(oracle),
        Discovery::Unavailable { reason } => {
            live::missing("the SAT solver", &reason);
            assert!(
                std::env::var_os("SAT_SOLVER_BIN").is_none(),
                "SAT_SOLVER_BIN does not name a usable solver: {reason}"
            );
            eprintln!("skipping: {reason}");
            None
        }
    }
}

/// The live proof checker, on the terms of [`live_solver`].
fn live_checker() -> Option<DratOracle> {
    match DratOracle::discover() {
        Discovery::Found(oracle) => Some(oracle),
        Discovery::Unavailable { reason } => {
            live::missing("the DRAT checker", &reason);
            assert!(
                std::env::var_os("DRAT_CHECKER_BIN").is_none(),
                "DRAT_CHECKER_BIN does not name a usable checker: {reason}"
            );
            eprintln!("skipping: {reason}");
            None
        }
    }
}

#[test]
fn a_missing_executable_yields_a_clean_skip() {
    let missing = PathBuf::from("/nonexistent/formal-lec-harness/tool");
    let reference = Reference::new(satisfiable());
    let report = SatOracle::new(&missing).check(&reference);
    assert_eq!(
        report.outcome,
        SatOutcome::Skipped {
            reason: format!("not an executable file: {}", missing.display())
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.case, "hand_satisfiable");
    assert_eq!(report.seed, Some(7));
    assert_eq!(report.expected, SatVerdict::Sat);
    assert_eq!(report.program, missing.display().to_string());

    let report = DratOracle::new(&missing).check(&reference, &reference.proof);
    assert_eq!(
        report.outcome,
        DratOutcome::Skipped {
            reason: format!("not an executable file: {}", missing.display())
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.case, "hand_satisfiable");
    assert_eq!(report.seed, Some(7));
    assert_eq!(report.program, missing.display().to_string());
}

#[test]
fn the_reference_is_the_verdict_and_proof_of_a_fresh_solver() {
    let sat = Reference::new(satisfiable());
    assert_eq!(sat.verdict, SatVerdict::Sat);
    assert_eq!(sat.case.id, "hand_satisfiable");
    assert_eq!(sat.case.seed, Some(7));
    assert_eq!(sat.dimacs(), "p cnf 4 3\n1 2 0\n-1 3 0\n-3 -4 2 0\n");

    let unsat = Reference::new(unsatisfiable());
    assert_eq!(unsat.verdict, SatVerdict::Unsat);
    assert_eq!(unsat.case.seed, None);
    // Neither a unit clause nor a contradiction at the root: the refutation
    // needs a lemma before the empty clause.
    assert!(unsat.proof.steps().len() > 1);
    assert_eq!(
        unsat.proof.steps().last(),
        Some(&ProofStep::Add(Vec::new()))
    );
    assert_eq!(rup::check(&unsat.case.cnf, &unsat.proof), Ok(()));
    let drat = unsat.drat();
    assert!(drat.ends_with("0\n"));
    assert_eq!(Proof::parse_drat(&drat), Ok(unsat.proof.clone()));
}

#[test]
fn the_corpus_spans_both_verdicts_and_matches_its_known_answers() {
    let references: Vec<(Option<SatVerdict>, Reference)> = corpus()
        .into_iter()
        .map(|(case, known)| (known, Reference::new(case)))
        .collect();
    assert!(references.iter().any(|(_, r)| r.case.seed.is_some()));
    for (known, reference) in &references {
        if let Some(known) = known {
            assert_eq!(reference.verdict, *known, "{}", reference.case.id);
        }
        let dimacs = reference.dimacs();
        assert_eq!(Cnf::parse_dimacs(&dimacs).as_ref(), Ok(&reference.case.cnf));
        if reference.verdict == SatVerdict::Unsat {
            assert_eq!(
                reference.proof.steps().last(),
                Some(&ProofStep::Add(Vec::new())),
                "{}",
                reference.case.id
            );
            assert_eq!(
                rup::check(&reference.case.cnf, &reference.proof),
                Ok(()),
                "{}",
                reference.case.id
            );
        }
    }
    let random: Vec<SatVerdict> = references
        .iter()
        .filter(|(_, r)| r.case.seed.is_some())
        .map(|(_, r)| r.verdict)
        .collect();
    assert_eq!(random.len(), 9);
    assert!(
        random.contains(&SatVerdict::Sat) && random.contains(&SatVerdict::Unsat),
        "the random formulas should straddle the threshold: {random:?}"
    );
    assert!(references
        .iter()
        .any(|(_, r)| r.verdict == SatVerdict::Unsat && r.proof.steps().len() > 1));
}

#[test]
fn discovery_reads_the_variable_and_requires_an_executable() {
    assert_eq!(
        SatOracle::discover_in(None),
        Discovery::Unavailable {
            reason: "SAT_SOLVER_BIN is unset".to_string()
        }
    );
    assert_eq!(
        SatOracle::discover_in(Some("/nonexistent/solver".into())),
        Discovery::Unavailable {
            reason: "SAT_SOLVER_BIN is not an executable file: /nonexistent/solver".to_string()
        }
    );
    assert_eq!(
        DratOracle::discover_in(None),
        Discovery::Unavailable {
            reason: "DRAT_CHECKER_BIN is unset".to_string()
        }
    );
    assert_eq!(
        DratOracle::discover_in(Some("/nonexistent/drat-trim".into())),
        Discovery::Unavailable {
            reason: "DRAT_CHECKER_BIN is not an executable file: /nonexistent/drat-trim"
                .to_string()
        }
    );
    match SatOracle::discover() {
        Discovery::Found(oracle) => assert!(oracle.program().is_absolute()),
        Discovery::Unavailable { reason } => assert!(!reason.is_empty()),
    }
    match DratOracle::discover() {
        Discovery::Found(oracle) => assert!(oracle.program().is_absolute()),
        Discovery::Unavailable { reason } => assert!(!reason.is_empty()),
    }
}

#[cfg(unix)]
#[test]
fn a_configured_variable_resolves_to_the_named_program() {
    let stubs = StubDir::new("discovery");
    let reference = Reference::new(satisfiable());
    let solver = stubs.answering("solver", "s UNSATISFIABLE\n", 20);
    let found = SatOracle::discover_in(Some(solver.clone().into_os_string()));
    assert!(matches!(&found, Discovery::Found(oracle) if oracle.program() == solver));
    let checker = stubs.answering("checker", VERIFIED, 0);
    let found = DratOracle::discover_in(Some(checker.clone().into_os_string()));
    assert!(matches!(&found, Discovery::Found(oracle) if oracle.program() == checker));

    let Discovery::Found(sat) = SatOracle::discover_in(Some(solver.into_os_string())) else {
        panic!("the configured solver is found")
    };
    assert!(sat.program().is_absolute());
    assert_eq!(sat.check(&reference).agreement, Agreement::Contradicts);
    let Discovery::Found(drat) = DratOracle::discover_in(Some(checker.into_os_string())) else {
        panic!("the configured checker is found")
    };
    assert!(drat.program().is_absolute());
    let refuted = Reference::new(unsatisfiable());
    assert_eq!(
        drat.check(&refuted, &refuted.proof).agreement,
        Agreement::Agrees
    );
}

#[cfg(unix)]
#[test]
fn a_relative_program_path_is_resolved_before_the_working_directory_changes() {
    let stubs = StubDir::in_dir(Path::new("."), "relative");
    let reference = Reference::new(satisfiable());
    let oracle = SatOracle::new(stubs.answering("solver", MODEL, 10));
    assert!(oracle.program().is_absolute());
    assert_eq!(oracle.check(&reference).agreement, Agreement::Agrees);
    let oracle = DratOracle::new(stubs.answering("checker", VERIFIED, 0));
    assert!(oracle.program().is_absolute());
    let refuted = Reference::new(unsatisfiable());
    assert_eq!(
        oracle.check(&refuted, &refuted.proof).agreement,
        Agreement::Agrees
    );
}

#[cfg(unix)]
#[test]
fn a_verdict_agrees_only_with_the_matching_reference() {
    let stubs = StubDir::new("verdicts");
    let sat = Reference::new(satisfiable());
    let unsat = Reference::new(unsatisfiable());

    let solver = stubs.positive_solver("positive");
    let report = SatOracle::new(&solver).check(&sat);
    assert_eq!(
        report.outcome,
        SatOutcome::Satisfiable {
            model: vec![1, 2, 3, 4],
            diagnostics: vec![printed(Phase::Solve, 10, "s SATISFIABLE\nv 1 2 3 4 0\n")],
        }
    );
    assert_eq!(report.agreement, Agreement::Agrees);
    assert_eq!(report.expected, SatVerdict::Sat);
    assert_eq!(report.program, solver.display().to_string());
    // Every variable true falsifies the unsatisfiable formula, so the claimed
    // model is a tool failure, never a disagreement.
    let report = SatOracle::new(&solver).check(&unsat);
    assert!(
        matches!(&report.outcome, SatOutcome::Failed { reason, diagnostics } if reason == "the model falsifies clause 4" && diagnostics.len() == 1),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let solver = stubs.answering("negative", "s UNSATISFIABLE\n", 20);
    let report = SatOracle::new(&solver).check(&unsat);
    assert_eq!(
        report.outcome,
        SatOutcome::Unsatisfiable {
            diagnostics: vec![printed(Phase::Solve, 20, "s UNSATISFIABLE\n")]
        }
    );
    assert_eq!(report.agreement, Agreement::Agrees);
    assert_eq!(report.expected, SatVerdict::Unsat);
    let report = SatOracle::new(&solver).check(&sat);
    assert!(matches!(report.outcome, SatOutcome::Unsatisfiable { .. }));
    assert_eq!(report.agreement, Agreement::Contradicts);
}

#[cfg(unix)]
#[test]
fn a_model_may_span_lines_and_may_omit_its_terminator() {
    let stubs = StubDir::new("split-model");
    let reference = Reference::new(satisfiable());
    let check = |log: &str| SatOracle::new(stubs.answering("solver", log, 10)).check(&reference);
    let log = "c started\ns SATISFIABLE\nv 1 -2\nv 3 -4 0\nc finished\n\n";
    let report = check(log);
    assert_eq!(
        report.outcome,
        SatOutcome::Satisfiable {
            model: vec![1, -2, 3, -4],
            diagnostics: vec![printed(Phase::Solve, 10, log)],
        }
    );
    assert_eq!(report.agreement, Agreement::Agrees);
    for log in [
        "s SATISFIABLE\r\nv 1 -2 3 -4\r\n",
        "s SATISFIABLE\nv 1 -2 3 -4\n",
        "s SATISFIABLE\nv 1\nv -2\nv 3\nv -4 0\n",
    ] {
        let report = check(log);
        assert!(
            matches!(&report.outcome, SatOutcome::Satisfiable { model, .. } if model == &[1, -2, 3, -4]),
            "{log:?}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Agrees, "{log:?}");
    }
    // Another model of the same formula is equally fine.
    let report = check("s SATISFIABLE\nv 1 2 3 4 0\n");
    assert!(
        matches!(&report.outcome, SatOutcome::Satisfiable { model, .. } if model == &[1, 2, 3, 4])
    );
    assert_eq!(report.agreement, Agreement::Agrees);
}

#[cfg(unix)]
#[test]
fn a_missing_partial_inconsistent_or_falsifying_model_is_a_failure() {
    let stubs = StubDir::new("models");
    let reference = Reference::new(satisfiable());
    let check = |log: &str| SatOracle::new(stubs.answering("solver", log, 10)).check(&reference);
    for (log, reason) in [
        (
            "s SATISFIABLE\n",
            "the solver states `s SATISFIABLE` but prints no `v` line",
        ),
        (
            "s SATISFIABLE\nc no model\n",
            "the solver states `s SATISFIABLE` but prints no `v` line",
        ),
        (
            "s SATISFIABLE\nv 1 -2 3\n",
            "the model assigns no value to variable 4",
        ),
        (
            "s SATISFIABLE\nv 1 -2\nv 3\n",
            "the model assigns no value to variable 4",
        ),
        (
            "s SATISFIABLE\nv 1 -2 0\nv 3 -4 0\n",
            "the solver prints model literals after the terminating zero",
        ),
        (
            "s SATISFIABLE\nv 1 -2 3 -4 5 0\n",
            "the model assigns variable 5, which the formula does not declare",
        ),
        (
            "s SATISFIABLE\nv 1 -2 3 -4 -5 0\n",
            "the model assigns variable 5, which the formula does not declare",
        ),
        (
            "s SATISFIABLE\nv 0 1 -2 3 -4 0\n",
            "a `v` line contains an invalid literal",
        ),
        (
            "s SATISFIABLE\nv 1 -2 3 -4 x 0\n",
            "a `v` line contains an invalid literal",
        ),
        (
            "s SATISFIABLE\nv 1 -2 3 -4.0 0\n",
            "a `v` line contains an invalid literal",
        ),
        ("s SATISFIABLE\nv\n", "a `v` line holds no token"),
        (
            "s SATISFIABLE\nv 1 1 -2 3 -4 0\n",
            "the model assigns variable 1 twice",
        ),
        (
            "s SATISFIABLE\nv 1 -2\nv -1 3 -4 0\n",
            "the model assigns variable 1 both values",
        ),
        (
            "s SATISFIABLE\nv 1 -2 -3 4 0\n",
            "the model falsifies clause 2",
        ),
        (
            "s SATISFIABLE\nv -1 -2 3 -4 0\n",
            "the model falsifies clause 1",
        ),
    ] {
        let report = check(log);
        assert!(
            matches!(&report.outcome, SatOutcome::Failed { reason: found, diagnostics } if *found == reason && diagnostics.len() == 1),
            "{log:?}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{log:?}");
    }
}

#[cfg(unix)]
#[test]
fn the_exit_status_and_the_stated_verdict_must_agree() {
    let stubs = StubDir::new("status");
    let reference = Reference::new(satisfiable());
    let check = |log: &str, code: i32| {
        SatOracle::new(stubs.answering("solver", log, code)).check(&reference)
    };
    for (log, code, reason) in [
        (
            MODEL,
            20,
            "the solve phase exited with status 20, which claims a refutation, but states `s SATISFIABLE`",
        ),
        (
            "s UNSATISFIABLE\n",
            10,
            "the solve phase exited with status 10, which claims a model, but states `s UNSATISFIABLE`",
        ),
        (
            "s UNSATISFIABLE\n",
            0,
            "the solve phase exited with status 0, which claims no verdict, but states `s UNSATISFIABLE`",
        ),
        (
            "s UNKNOWN\n",
            10,
            "the solve phase exited with status 10, which claims a model, but states `s UNKNOWN`",
        ),
        (
            "s UNKNOWN\n",
            20,
            "the solve phase exited with status 20, which claims a refutation, but states `s UNKNOWN`",
        ),
        (MODEL, 1, "the solve phase exited with status 1"),
        ("s UNSATISFIABLE\n", 255, "the solve phase exited with status 255"),
    ] {
        let report = check(log, code);
        assert!(
            matches!(&report.outcome, SatOutcome::Failed { reason: found, diagnostics } if *found == reason && diagnostics.len() == 1),
            "{log:?} exit {code}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{log:?} exit {code}");
    }
    let report = check("c giving up\ns UNKNOWN\n", 0);
    assert_eq!(
        report.outcome,
        SatOutcome::Unknown {
            bound: None,
            reason: "the solver reported `s UNKNOWN`".to_string(),
            diagnostics: vec![printed(Phase::Solve, 0, "c giving up\ns UNKNOWN\n")],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    // Output without exactly one verdict line states no verdict.
    for (log, code, reason) in [
        ("", 10, "the solve phase prints no `s` line"),
        ("c nothing\n", 10, "the solve phase prints no `s` line"),
        (MODEL, 0, "the solve phase exited with status 0, which claims no verdict, but states `s SATISFIABLE`"),
        ("SATISFIABLE\nv 1 -2 3 -4 0\n", 10, "the solve phase prints no `s` line"),
        ("s MAYBE\n", 0, "the solve phase prints an unrecognized `s` line"),
        ("s SATISFIABLE extra\n", 10, "the solve phase prints an unrecognized `s` line"),
        ("s SATISFIABLE\ns SATISFIABLE\n", 10, "the solve phase prints 2 `s` lines"),
        (
            "s UNSATISFIABLE\ns SATISFIABLE\n",
            10,
            "the solve phase prints 2 `s` lines",
        ),
        (
            "s UNSATISFIABLE\nv 1 -2 3 -4 0\n",
            20,
            "a `v` line accompanies `s UNSATISFIABLE`",
        ),
        ("s UNKNOWN\nv 1 0\n", 0, "a `v` line accompanies `s UNKNOWN`"),
    ] {
        let report = check(log, code);
        assert!(
            matches!(&report.outcome, SatOutcome::Failed { reason: found, .. } if *found == reason),
            "{log:?} exit {code}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{log:?} exit {code}");
    }
}

#[cfg(unix)]
#[test]
fn malformed_tool_output_has_a_bounded_failure_reason() {
    let stubs = StubDir::new("malformed-output");
    let reference = Reference::new(satisfiable());
    let token = "x".repeat(65_536);
    for (log, expected_reason) in [
        (
            format!("s {token}\n"),
            "the solve phase prints an unrecognized `s` line",
        ),
        (
            format!("s SATISFIABLE\nv {token}\n"),
            "a `v` line contains an invalid literal",
        ),
    ] {
        let solver = SatOracle::new(stubs.answering("solver", &log, 10));
        let report = solver.check(&reference);
        assert_eq!(report.agreement, Agreement::Undetermined);
        let SatOutcome::Failed { reason, .. } = report.outcome else {
            panic!("expected malformed tool output to fail");
        };
        assert!(
            reason.len() <= 8 * 1024,
            "failure reason was {} bytes",
            reason.len()
        );
        assert_eq!(reason, expected_reason);
    }
}

#[cfg(unix)]
#[test]
fn a_timed_out_solver_is_unknown_while_a_crash_and_oversized_output_are_failures() {
    let stubs = StubDir::new("limits");
    let reference = Reference::new(satisfiable());
    let limits = SatLimits {
        timeout: Duration::from_secs(1),
    };

    let hanging = stubs.shell("solver", "exec sleep 30");
    let started = Instant::now();
    let report = SatOracle::new(&hanging)
        .with_limits(limits)
        .check(&reference);
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the hung solver was not killed"
    );
    let SatOutcome::Unknown {
        bound,
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected an unknown outcome, got {:?}", report.outcome);
    };
    assert_eq!(*bound, Some(Bound::Seconds { seconds: 1 }));
    assert_eq!(reason, "the solve phase exceeded its 1 s time limit");
    assert_eq!(diagnostics.len(), 1);
    assert!(diagnostics[0].timed_out);
    assert_eq!(report.agreement, Agreement::Undetermined);

    let crashing = stubs.shell("solver", "kill -SEGV $$");
    let report = SatOracle::new(&crashing).check(&reference);
    assert_eq!(
        report.outcome,
        SatOutcome::Failed {
            reason: "the solve phase was terminated by a signal".to_string(),
            diagnostics: vec![signalled(Phase::Solve)],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let padding = "diagnostic\n".repeat(100_000);
    assert!(padding.len() > 1 << 20);
    // A verdict at the end of an oversized output is read, but an earlier
    // verdict line may have scrolled out of the capture window.
    let oversized = stubs.answering("solver", &format!("{padding}{MODEL}"), 10);
    let report = SatOracle::new(&oversized).check(&reference);
    let SatOutcome::Failed {
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected a failure, got {:?}", report.outcome);
    };
    assert_eq!(
        reason,
        "the solve phase stdout exceeded the verdict capture limit"
    );
    assert_eq!(diagnostics.len(), 1);
    assert!(diagnostics[0].truncated);
    assert_eq!(diagnostics[0].stdout_bytes, padding.len() + MODEL.len());
    assert!(diagnostics[0].stdout_tail.ends_with(MODEL));
    assert_eq!(report.agreement, Agreement::Undetermined);
    // Padding after a complete answer is equally incomplete.
    let oversized = stubs.answering("solver", &format!("{MODEL}{padding}"), 10);
    let report = SatOracle::new(&oversized).check(&reference);
    assert!(
        matches!(&report.outcome, SatOutcome::Failed { reason, .. } if reason == "the solve phase stdout exceeded the verdict capture limit"),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    // Shorter padding leaves the whole output for parsing.
    let padded = format!("{}{MODEL}", "diagnostic\n".repeat(1000));
    let report = SatOracle::new(stubs.answering("solver", &padded, 10)).check(&reference);
    assert_eq!(report.agreement, Agreement::Agrees);
}

#[cfg(unix)]
#[test]
fn a_verification_result_counts_only_with_a_matching_exit_status() {
    let stubs = StubDir::new("checker");
    let unsat = Reference::new(unsatisfiable());
    let checker = stubs.answering("checker", VERIFIED, 0);
    let report = DratOracle::new(&checker).check(&unsat, &unsat.proof);
    assert_eq!(
        report.outcome,
        DratOutcome::Verified {
            diagnostics: vec![printed(Phase::CheckProof, 0, VERIFIED)]
        }
    );
    assert_eq!(report.agreement, Agreement::Agrees);
    assert_eq!(report.case, "hand_unsatisfiable");
    assert_eq!(report.seed, None);
    assert_eq!(report.program, checker.display().to_string());
    // The status line without its `s` reads the same.
    let report =
        DratOracle::new(stubs.answering("bare", "VERIFIED\n", 0)).check(&unsat, &unsat.proof);
    assert!(matches!(report.outcome, DratOutcome::Verified { .. }));

    let rejecting = stubs.answering("rejecting", NOT_VERIFIED, 1);
    let report = DratOracle::new(&rejecting).check(&unsat, &unsat.proof);
    assert_eq!(
        report.outcome,
        DratOutcome::Rejected {
            diagnostics: vec![printed(Phase::CheckProof, 1, NOT_VERIFIED)]
        }
    );
    assert_eq!(report.agreement, Agreement::Contradicts);
    let report =
        DratOracle::new(stubs.answering("bare", "NOT VERIFIED\n", 1)).check(&unsat, &unsat.proof);
    assert!(matches!(report.outcome, DratOutcome::Rejected { .. }));

    // The proof stripped of every lemma claims the contradiction without
    // deriving it, which the crate's checker rejects as well.
    let mut forged = Proof::new();
    forged.add(&[]);
    assert_eq!(
        rup::check(&unsat.case.cnf, &forged),
        Err(Rejection::NotImplied { step: 0 })
    );
    let report = DratOracle::new(&rejecting).check(&unsat, &forged);
    assert!(matches!(report.outcome, DratOutcome::Rejected { .. }));

    for (log, code, reason) in [
        (
            "s VERIFIED\n",
            1,
            "the proof check phase states `s VERIFIED` but exited with status 1",
        ),
        (
            "s NOT VERIFIED\n",
            0,
            "the proof check phase exited with status 0 but states `s NOT VERIFIED`",
        ),
        ("", 0, "the proof check phase prints no verification result"),
        (
            "c error opening \"proof.drat\".\n",
            255,
            "the proof check phase prints no verification result",
        ),
        (
            "c VERIFIED\n",
            0,
            "the proof check phase prints no verification result",
        ),
        (
            "s UNDETERMINED\n",
            1,
            "the proof check phase prints an unrecognized `s` line",
        ),
        (
            "s VERIFIED\ns UNKNOWN\n",
            0,
            "the proof check phase prints an unrecognized `s` line",
        ),
        (
            "s UNKNOWN\ns NOT VERIFIED\n",
            1,
            "the proof check phase prints an unrecognized `s` line",
        ),
        (
            "s VERIFIED\ns NOT VERIFIED\n",
            0,
            "the proof check phase prints 2 verification results",
        ),
    ] {
        let report =
            DratOracle::new(stubs.answering("checker", log, code)).check(&unsat, &unsat.proof);
        assert!(
            matches!(&report.outcome, DratOutcome::Failed { reason: found, diagnostics } if *found == reason && diagnostics.len() == 1),
            "{log:?} exit {code}: {:?}",
            report.outcome
        );
        assert_eq!(
            report.agreement,
            Agreement::Undetermined,
            "{log:?} exit {code}"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_proof_check_of_a_satisfiable_reference_is_undetermined() {
    let stubs = StubDir::new("inapplicable");
    let sat = Reference::new(satisfiable());
    for (log, code) in [(VERIFIED, 0), (NOT_VERIFIED, 1)] {
        let record = stubs.dir().join("invocations.txt");
        let checker = stubs.recording("checker", &record, log, code);
        let report = DratOracle::new(&checker).check(&sat, &sat.proof);
        assert_eq!(
            report.outcome,
            DratOutcome::Skipped {
                reason: "the reference is satisfiable, so there is no refutation to check"
                    .to_string()
            }
        );
        assert_eq!(report.agreement, Agreement::Undetermined);
        assert!(!record.exists(), "the checker is not run");
    }
}

#[cfg(unix)]
#[test]
fn a_crashed_timed_out_or_oversized_checker_is_a_failure_and_never_a_rejection() {
    let stubs = StubDir::new("checker-limits");
    let unsat = Reference::new(unsatisfiable());
    let limits = DratLimits {
        timeout: Duration::from_secs(1),
    };

    let hanging = stubs.shell("checker", "exec sleep 30");
    let started = Instant::now();
    let report = DratOracle::new(&hanging)
        .with_limits(limits)
        .check(&unsat, &unsat.proof);
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the hung checker was not killed"
    );
    let DratOutcome::Failed {
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected a failure, got {:?}", report.outcome);
    };
    assert_eq!(reason, "the proof check phase exceeded its 1 s time limit");
    assert_eq!(diagnostics.len(), 1);
    assert!(diagnostics[0].timed_out);
    assert_eq!(report.agreement, Agreement::Undetermined);

    let crashing = stubs.shell("checker", "kill -SEGV $$");
    let report = DratOracle::new(&crashing).check(&unsat, &unsat.proof);
    assert_eq!(
        report.outcome,
        DratOutcome::Failed {
            reason: "the proof check phase was terminated by a signal".to_string(),
            diagnostics: vec![signalled(Phase::CheckProof)],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let padding = "diagnostic\n".repeat(100_000);
    let log = format!("{padding}s VERIFIED\n");
    let oversized = stubs.answering("checker", &log, 0);
    let report = DratOracle::new(&oversized).check(&unsat, &unsat.proof);
    let DratOutcome::Failed {
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected a failure, got {:?}", report.outcome);
    };
    assert_eq!(
        reason,
        "the proof check phase stdout exceeded the verdict capture limit"
    );
    assert_eq!(diagnostics.len(), 1);
    assert!(diagnostics[0].truncated);
    assert_eq!(diagnostics[0].stdout_bytes, log.len());
    assert!(diagnostics[0].stdout_tail.ends_with("s VERIFIED\n"));
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn the_solver_receives_the_formula_and_the_checker_the_formula_and_the_proof() {
    let stubs = StubDir::new("recording");
    let record = stubs.dir().join("invocations.txt");
    let sat = Reference::new(satisfiable());
    let unsat = Reference::new(unsatisfiable());

    let solver = stubs.recording("solver", &record, MODEL, 10);
    assert_eq!(
        SatOracle::new(&solver).check(&sat).agreement,
        Agreement::Agrees
    );
    let recorded = std::fs::read_to_string(&record).expect("recorded invocation");
    let (invocation, _) = recorded.split_once('\n').expect("invocation line");
    let (solve, arguments) = invocation.split_once(" :: ").expect("pwd and arguments");
    assert!(!solve.is_empty());
    assert!(Path::new(solve) != std::env::temp_dir());
    assert_eq!(arguments, format!("{solve}/formula.cnf"));
    let (before, formula) = recorded[invocation.len()..]
        .split_once(&format!("\n=== {solve}/formula.cnf\n"))
        .expect("the formula file");
    assert!(before.is_empty(), "{before:?}");
    assert_eq!(formula, sat.dimacs());
    assert!(
        !Path::new(solve).exists(),
        "the run directory is removed afterwards"
    );

    std::fs::remove_file(&record).expect("clear the record");
    let checker = stubs.recording("checker", &record, VERIFIED, 0);
    assert_eq!(
        DratOracle::new(&checker)
            .check(&unsat, &unsat.proof)
            .agreement,
        Agreement::Agrees
    );
    let recorded = std::fs::read_to_string(&record).expect("recorded invocation");
    let (invocation, _) = recorded.split_once('\n').expect("invocation line");
    let (check, arguments) = invocation.split_once(" :: ").expect("pwd and arguments");
    assert_ne!(check, solve);
    assert_eq!(arguments, format!("{check}/formula.cnf {check}/proof.drat"));
    let (before, formula) = recorded[invocation.len()..]
        .split_once(&format!("\n=== {check}/formula.cnf\n"))
        .expect("the formula file");
    assert!(before.is_empty(), "{before:?}");
    let (formula, proof) = formula
        .split_once(&format!("=== {check}/proof.drat\n"))
        .expect("the proof file");
    assert_eq!(formula, unsat.dimacs());
    assert_eq!(proof, unsat.drat());
    assert!(
        !Path::new(check).exists(),
        "the run directory is removed afterwards"
    );
}

fn solve_diagnostics() -> Diagnostics {
    Diagnostics {
        phase: Phase::Solve,
        exit_code: Some(10),
        timed_out: false,
        stdout_bytes: 4096,
        stderr_bytes: 0,
        truncated: true,
        stdout_tail: "tail".to_string(),
        stderr_tail: String::new(),
    }
}

#[test]
fn the_sat_report_round_trips_and_bounds_diagnostics() {
    let diagnostics = solve_diagnostics();
    let timed_out = Diagnostics {
        phase: Phase::Solve,
        exit_code: None,
        timed_out: true,
        ..solve_diagnostics()
    };
    let reports = [
        SatReport {
            case: "adder6_faulty".to_string(),
            seed: None,
            program: "cadical".to_string(),
            expected: SatVerdict::Sat,
            outcome: SatOutcome::Satisfiable {
                model: vec![1, -2],
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        SatReport {
            case: "pigeonhole_6_in_5".to_string(),
            seed: None,
            program: "cadical".to_string(),
            expected: SatVerdict::Unsat,
            outcome: SatOutcome::Unsatisfiable {
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        SatReport {
            case: "random_3sat_50_variables".to_string(),
            seed: Some(3),
            program: "cadical".to_string(),
            expected: SatVerdict::Unsat,
            outcome: SatOutcome::Satisfiable {
                model: vec![1, -2],
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Contradicts,
        },
        SatReport {
            case: "adder6_equivalent".to_string(),
            seed: None,
            program: "cadical".to_string(),
            expected: SatVerdict::Unsat,
            outcome: SatOutcome::Unknown {
                bound: Some(Bound::Seconds { seconds: 120 }),
                reason: "time limit".to_string(),
                diagnostics: vec![timed_out.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        SatReport {
            case: "adder6_equivalent".to_string(),
            seed: None,
            program: "cadical".to_string(),
            expected: SatVerdict::Unsat,
            outcome: SatOutcome::Unknown {
                bound: None,
                reason: "s UNKNOWN".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        SatReport {
            case: "adder6_faulty".to_string(),
            seed: None,
            program: "cadical".to_string(),
            expected: SatVerdict::Sat,
            outcome: SatOutcome::Failed {
                reason: "no recognizable verdict".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        SatReport {
            case: "adder6_faulty".to_string(),
            seed: None,
            program: "cadical".to_string(),
            expected: SatVerdict::Sat,
            outcome: SatOutcome::Skipped {
                reason: "SAT_SOLVER_BIN is unset".to_string(),
            },
            agreement: Agreement::Undetermined,
        },
    ];
    for report in &reports {
        let text = serde_json::to_string_pretty(report).expect("serialize");
        let parsed: SatReport = serde_json::from_str(&text).expect("deserialize");
        assert_eq!(&parsed, report);
    }
    let text = serde_json::to_string(&reports[0]).unwrap();
    assert!(text.contains(r#""program":"cadical""#));
    assert!(text.contains(r#""expected":"sat""#));
    assert!(text.contains(r#""outcome":"satisfiable""#));
    assert!(text.contains(r#""phase":"solve""#));
    assert!(text.contains(r#""agreement":"agrees""#));
    let text = serde_json::to_string(&reports[2]).unwrap();
    assert!(text.contains(r#""seed":3"#));
    assert!(text.contains(r#""agreement":"contradicts""#));
    let text = serde_json::to_string(&reports[3]).unwrap();
    assert!(text.contains(r#""bound":{"kind":"seconds","seconds":120}"#));
    assert!(text.contains(r#""timed_out":true"#));
    let text = serde_json::to_string(&reports[4]).unwrap();
    assert!(text.contains(r#""bound":null"#));
    assert_eq!(
        serde_json::to_string(&reports[6].outcome).unwrap(),
        r#"{"outcome":"skipped","reason":"SAT_SOLVER_BIN is unset"}"#
    );
}

#[test]
fn the_drat_report_round_trips_and_bounds_diagnostics() {
    let diagnostics = Diagnostics {
        phase: Phase::CheckProof,
        ..solve_diagnostics()
    };
    let reports = [
        DratReport {
            case: "pigeonhole_6_in_5".to_string(),
            seed: None,
            program: "drat-trim".to_string(),
            outcome: DratOutcome::Verified {
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        DratReport {
            case: "random_3sat_50_variables".to_string(),
            seed: Some(3),
            program: "drat-trim".to_string(),
            outcome: DratOutcome::Rejected {
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Contradicts,
        },
        DratReport {
            case: "adder6_equivalent".to_string(),
            seed: None,
            program: "drat-trim".to_string(),
            outcome: DratOutcome::Failed {
                reason: "no verification result".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        DratReport {
            case: "adder6_equivalent".to_string(),
            seed: None,
            program: "drat-trim".to_string(),
            outcome: DratOutcome::Skipped {
                reason: "DRAT_CHECKER_BIN is unset".to_string(),
            },
            agreement: Agreement::Undetermined,
        },
    ];
    for report in &reports {
        let text = serde_json::to_string_pretty(report).expect("serialize");
        let parsed: DratReport = serde_json::from_str(&text).expect("deserialize");
        assert_eq!(&parsed, report);
    }
    let text = serde_json::to_string(&reports[0]).unwrap();
    assert!(text.contains(r#""program":"drat-trim""#));
    assert!(text.contains(r#""outcome":"verified""#));
    assert!(text.contains(r#""phase":"check_proof""#));
    let text = serde_json::to_string(&reports[1]).unwrap();
    assert!(text.contains(r#""seed":3"#));
    assert!(text.contains(r#""outcome":"rejected""#));
    assert_eq!(
        serde_json::to_string(&reports[3].outcome).unwrap(),
        r#"{"outcome":"skipped","reason":"DRAT_CHECKER_BIN is unset"}"#
    );
}

#[test]
fn with_a_solver_configured_every_case_agrees_and_every_model_is_valid() {
    let Some(solver) = live_solver() else {
        return;
    };
    let mut satisfiable = 0;
    let mut unsatisfiable = 0;
    for (case, _) in corpus() {
        let reference = Reference::new(case);
        let report = solver.check(&reference);
        eprintln!(
            "{}\n{}",
            report.case,
            serde_json::to_string_pretty(&report).expect("serialize")
        );
        assert_eq!(report.agreement, Agreement::Agrees, "{}", report.case);
        match (&report.outcome, reference.verdict) {
            (SatOutcome::Satisfiable { model, .. }, SatVerdict::Sat) => {
                assert_eq!(model.len(), reference.case.cnf.num_vars());
                satisfiable += 1;
            }
            (SatOutcome::Unsatisfiable { .. }, SatVerdict::Unsat) => unsatisfiable += 1,
            _ => panic!("{} does not agree", report.case),
        }
    }
    assert!(satisfiable > 0 && unsatisfiable > 0);
}

#[test]
fn with_a_checker_configured_every_proof_is_verified_and_a_corrupted_one_is_rejected() {
    let Some(checker) = live_checker() else {
        return;
    };
    let mut verified = 0;
    let mut rejected = 0;
    for (case, _) in corpus() {
        let reference = Reference::new(case);
        if reference.verdict != SatVerdict::Unsat {
            continue;
        }
        let report = checker.check(&reference, &reference.proof);
        eprintln!(
            "{}\n{}",
            report.case,
            serde_json::to_string_pretty(&report).expect("serialize")
        );
        assert!(
            matches!(report.outcome, DratOutcome::Verified { .. }),
            "{}: {:?}",
            report.case,
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Agrees, "{}", report.case);
        verified += 1;
        if reference.proof.steps().len() > 1 {
            // The refutation with every lemma dropped claims its contradiction
            // without deriving it. No sound checker accepts it, and the
            // crate's own checker refuses it as well.
            let mut corrupted = Proof::new();
            corrupted.add(&[]);
            assert_eq!(
                rup::check(&reference.case.cnf, &corrupted),
                Err(Rejection::NotImplied { step: 0 }),
                "{}",
                reference.case.id
            );
            let report = checker.check(&reference, &corrupted);
            eprintln!(
                "{}\n{}",
                report.case,
                serde_json::to_string_pretty(&report).expect("serialize")
            );
            assert!(
                matches!(report.outcome, DratOutcome::Rejected { .. }),
                "{}: {:?}",
                report.case,
                report.outcome
            );
            assert_eq!(report.agreement, Agreement::Contradicts, "{}", report.case);
            rejected += 1;
        }
    }
    assert!(
        verified > 0 && rejected > 0,
        "{verified} verified, {rejected} rejected"
    );
}

/// The certificate that `formal_lec::lec::certify` gives for the pair
/// `gold` against `gate`, both of the fixtures' sides.
fn certificate(parsed: &Parsed, gold: Side2, gate: Side2) -> Result<Certificate, Report> {
    let netlist = |side: Side2| {
        let (design, library) = match side {
            Side2::Gold => (&parsed.gold.0, &parsed.gold.1),
            Side2::Gate => (&parsed.gate.0, &parsed.gate.1),
        };
        Netlist {
            design,
            library,
            top: Some(design.modules()[0].name()),
        }
    };
    lec::certify(&netlist(gold), &netlist(gate), &Options::default())
}

/// A certificate as the oracle takes a case: its formula is the reference,
/// which has no model, and its proof is the proof under check.
fn reference(name: &str, certificate: &Certificate) -> Reference {
    Reference {
        case: Case::new(name, None, certificate.cnf().clone()),
        verdict: SatVerdict::Unsat,
        proof: certificate.proof().clone(),
    }
}

#[test]
fn with_a_checker_configured_every_certificate_of_the_mapped_pairs_is_verified() {
    let Some(checker) = live_checker() else {
        return;
    };
    let mut verified = 0;
    let mut unproven = Vec::new();
    for pair in fixtures() {
        let parsed = pair
            .parse()
            .unwrap_or_else(|error| panic!("{}: {error}", pair.name));
        let Ok(certificate) = certificate(&parsed, Side2::Gold, Side2::Gate) else {
            // A pair that differs gives no certificate.
            assert!(matches!(
                certificate(&parsed, Side2::Gold, Side2::Gate),
                Err(Report::NonEquivalent { .. })
            ));
            unproven.push(pair.name.clone());
            continue;
        };
        assert_eq!(
            rup::check(certificate.cnf(), certificate.proof()),
            Ok(()),
            "{}",
            pair.name
        );
        let reference = reference(&format!("certificate_{}", pair.name), &certificate);
        let report = checker.check(&reference, &reference.proof);
        eprintln!(
            "{}\n{}",
            report.case,
            serde_json::to_string_pretty(&report).expect("serialize")
        );
        assert!(
            matches!(report.outcome, DratOutcome::Verified { .. }),
            "{}: {:?}",
            report.case,
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Agrees, "{}", report.case);
        verified += 1;

        // The refutation with every lemma dropped claims its contradiction
        // without deriving it. Where the crate's checker refuses it, so must
        // the external one.
        let mut corrupted = Proof::new();
        corrupted.add(&[]);
        if rup::check(&reference.case.cnf, &corrupted).is_err() {
            let report = checker.check(&reference, &corrupted);
            eprintln!(
                "{}\n{}",
                report.case,
                serde_json::to_string_pretty(&report).expect("serialize")
            );
            assert!(
                matches!(report.outcome, DratOutcome::Rejected { .. }),
                "{}: {:?}",
                report.case,
                report.outcome
            );
            assert_eq!(report.agreement, Agreement::Contradicts, "{}", report.case);
        }
    }
    // The five equivalent pairs, and the faulty two that give no certificate.
    let unproven: Vec<&str> = unproven.iter().map(String::as_str).collect();
    assert_eq!(verified, 5);
    assert_eq!(unproven, ["adder8_bug", "counter_bug"]);

    // A netlist against itself is settled by structural hashing alone: the
    // formula holds the constant and the clause that some bit differs.
    let pairs = fixtures();
    let parsed = pairs[0].parse().expect("the first fixture parses");
    let certificate =
        certificate(&parsed, Side2::Gold, Side2::Gold).expect("a netlist equals itself");
    assert_eq!(certificate.basis(), Basis::StructuralHashing);
    let reference = reference("certificate_adder8_against_itself", &certificate);
    let report = checker.check(&reference, &reference.proof);
    eprintln!(
        "{}\n{}",
        report.case,
        serde_json::to_string_pretty(&report).expect("serialize")
    );
    assert!(
        matches!(report.outcome, DratOutcome::Verified { .. }),
        "{}: {:?}",
        report.case,
        report.outcome
    );
}

#[cfg(unix)]
#[test]
fn a_configured_path_that_cannot_be_run_fails_instead_of_skipping() {
    let stubs = StubDir::new("unrunnable");
    let reference = Reference::new(satisfiable());
    let refuted = Reference::new(unsatisfiable());
    let not_a_program = stubs.raw("not-a-program", "this is not an executable\n");
    let Discovery::Found(oracle) =
        SatOracle::discover_in(Some(not_a_program.clone().into_os_string()))
    else {
        panic!("an executable file is found");
    };
    let report = oracle.check(&reference);
    assert!(
        matches!(&report.outcome, SatOutcome::Failed { .. }),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    let Discovery::Found(oracle) =
        DratOracle::discover_in(Some(not_a_program.clone().into_os_string()))
    else {
        panic!("an executable file is found");
    };
    let report = oracle.check(&refuted, &refuted.proof);
    assert!(
        matches!(&report.outcome, DratOutcome::Failed { .. }),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}
