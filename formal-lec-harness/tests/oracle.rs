use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::Duration;

use formal_lec_harness::check::{self, Limits};
use formal_lec_harness::corpus;
use formal_lec_harness::design::{Design, Direction, Expectation, Pair, Port};
use formal_lec_harness::logic::{self, Bit, Signal, SignalMap};
use formal_lec_harness::oracle::{
    Agreement, Discovery, OracleLimits, OracleOutcome, OracleReport, Phase, YosysOracle,
};
use formal_lec_harness::verdict::{Bound, Verdict};

#[cfg(unix)]
const PROVEN: &str = "\
7. Executing EQUIV_STATUS pass.
Found 4 $equiv cells in equiv:
  Of those cells 4 are proven and 0 are unproven.
  Equivalence successfully proven!
";

#[cfg(unix)]
const UNPROVEN: &str = "\
7. Executing EQUIV_STATUS pass.
Found 5 $equiv cells in equiv:
  Of those cells 4 are proven and 1 are unproven.
  Unproven $equiv $auto$equiv_make.cc:258:find_same_wires$15: \\cout_gold \\cout_gate
Found a total of 1 unproven $equiv cells.
";

#[cfg(unix)]
const MODEL_FOUND: &str = "\
14. Executing SAT pass (solving SAT problems in the circuit).
Solving problem with 277 variables and 706 clauses..
SAT proof finished - model found: FAIL!

  Signal Name             Dec       Hex           Bin
  --------------- ----------- --------- -------------
  \\in_a                     0         0             0
  \\in_b                     0         0             0
  \\in_cin                   0         0             0
  \\trigger                  1         1             1

End of script. Logfile hash: 9f8e7d, time: 0.01s
";

#[cfg(unix)]
const NO_MODEL: &str = "\
14. Executing SAT pass (solving SAT problems in the circuit).
Solving problem with 277 variables and 706 clauses..
SAT proof finished - no model found: SUCCESS!
";

/// The version line of a Yosys run, as printed under the banner.
#[cfg(unix)]
const VERSION: &str = "Yosys 0.71 (git sha1 b4c586fd3, Release)";

/// `log` under the start of a Yosys log: a banner rule and the version line.
#[cfg(unix)]
fn under_banner(version: &str, log: &str) -> String {
    format!("\n \\{}/\n {version}\n\n{log}", "-".repeat(76))
}

/// The log of a `sat` run whose model shows `rows`: each a signal and its
/// binary digits, most significant first.
#[cfg(unix)]
fn model_found(rows: &[(&str, &str)]) -> String {
    let mut log = String::from(
        "14. Executing SAT pass (solving SAT problems in the circuit).\n\
         Solving problem with 277 variables and 706 clauses..\n\
         SAT proof finished - model found: FAIL!\n\n",
    );
    log.push_str("  Signal Name             Dec       Hex           Bin\n");
    log.push_str("  --------------- ----------- --------- -------------\n");
    for (signal, digits) in rows {
        let value = u64::from_str_radix(digits, 2).expect("binary digits");
        log.push_str(&format!(
            "  \\{signal:<14} {value:>11} {value:>9x} {digits:>13}\n"
        ));
    }
    log.push_str("\nEnd of script. Logfile hash: 9f8e7d, time: 0.01s\n");
    log
}

const PREFIXED_GOLD: &str = "\
module prefixed_minterm (
    input        in_a,
    input  [1:0] in_,
    input        trigger,
    output       y
);
    wire n0;

    not (n0, in_[0]);
    and (y, in_a, in_[1], n0, trigger);
endmodule
";

const PREFIXED_GATE: &str = "\
module prefixed_never (
    input        in_a,
    input  [1:0] in_,
    input        trigger,
    output       y
);
    wire na;

    not (na, in_a);
    and (y, in_a, na, in_[1], in_[0], trigger);
endmodule
";

static PREFIXED_PORTS: &[Port] = &[
    Port {
        name: "in_a",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "in_",
        direction: Direction::Input,
        width: 2,
    },
    Port {
        name: "trigger",
        direction: Direction::Input,
        width: 1,
    },
    Port {
        name: "y",
        direction: Direction::Output,
        width: 1,
    },
];

fn prefixed_output(terms: impl IntoIterator<Item = Bit>) -> SignalMap {
    [("y".to_string(), Signal::new(vec![Bit::all(terms)]))]
        .into_iter()
        .collect()
}

fn prefixed_minterm(inputs: &SignalMap) -> SignalMap {
    let (a, pair, trigger) = (inputs["in_a"].bit(0), &inputs["in_"], &inputs["trigger"]);
    prefixed_output([a, pair.bit(1), pair.bit(0).not(), trigger.bit(0)])
}

fn prefixed_never(inputs: &SignalMap) -> SignalMap {
    let (a, pair, trigger) = (inputs["in_a"].bit(0), &inputs["in_"], &inputs["trigger"]);
    prefixed_output([a, a.not(), pair.bit(1), pair.bit(0), trigger.bit(0)])
}

/// A pair whose inputs are named like the signals of the witness miter:
/// `in_a` and `in_` start with the prefix the miter adds to every input, and
/// `trigger` is the name of its output. The designs differ on exactly one
/// assignment: `in_a` = 1, `in_` = 10, `trigger` = 1.
fn prefixed() -> Pair {
    let design = |module, source, evaluate| Design {
        module,
        path: "tests/oracle.rs",
        source,
        ports: PREFIXED_PORTS,
        evaluate,
    };
    Pair {
        name: "prefixed_minterm",
        summary: "one minterm over inputs named in_a, in_ and trigger against constant zero",
        gold: design("prefixed_minterm", PREFIXED_GOLD, prefixed_minterm),
        gate: design("prefixed_never", PREFIXED_GATE, prefixed_never),
        expected: Expectation::NonEquivalent,
        four_state: &[],
    }
}

fn prefixed_witness() -> SignalMap {
    logic::signals(&[("in_", "2'b10"), ("in_a", "1'b1"), ("trigger", "1'b1")]).expect("witness")
}

#[cfg(unix)]
struct StubDir {
    dir: PathBuf,
}

#[cfg(unix)]
impl StubDir {
    fn new(name: &str) -> StubDir {
        Self::in_dir(&std::env::temp_dir(), name)
    }

    fn in_dir(parent: &Path, name: &str) -> StubDir {
        let dir = parent.join(format!(
            "formal-lec-harness-stub-{}-{name}",
            std::process::id()
        ));
        std::fs::create_dir(&dir).expect("stub directory");
        StubDir { dir }
    }

    fn write(&self, body: &str) -> YosysOracle {
        self.script(&format!("#!/bin/sh\n{body}"))
    }

    fn script(&self, text: &str) -> YosysOracle {
        use std::os::unix::fs::PermissionsExt;
        let path = self.dir.join("yosys");
        std::fs::write(&path, text).expect("stub script");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))
            .expect("executable stub");
        YosysOracle::new(&path)
    }

    fn oracle(&self, prove: &str, witness: &str, exit: i32) -> YosysOracle {
        self.oracle_phases(prove, exit, witness, exit, None)
    }

    fn oracle_phases(
        &self,
        prove: &str,
        prove_exit: i32,
        witness: &str,
        witness_exit: i32,
        record: Option<&Path>,
    ) -> YosysOracle {
        let record = record.map(|record| record.display().to_string());
        let mut script = String::new();
        if let Some(record) = &record {
            script.push_str(&format!("printf '%s\\n' \"$PWD :: $*\" >> '{record}'\n"));
        }
        script.push_str(
            "script=\n\
             while [ $# -gt 0 ]; do\n\
               if [ \"$1\" = \"-s\" ]; then shift; script=\"$1\"; fi\n\
               shift\n\
             done\n",
        );
        if let Some(record) = &record {
            script.push_str(&format!(
                "cat \"$script\" >> '{record}'\n\
                 cat gold.v >> '{record}'\n"
            ));
        }
        script.push_str(&format!(
            "case \"$script\" in\n\
               *witness.ys)\n\
                 {}\n\
                 exit {witness_exit}\n\
                 ;;\n\
               *)\n\
                 {}\n\
                 exit {prove_exit}\n\
                 ;;\n\
             esac\n",
            Self::emit(witness),
            Self::emit(prove)
        ));
        self.write(&script)
    }

    fn emit(log: &str) -> String {
        if log.is_empty() {
            ":".to_string()
        } else {
            format!("cat <<'FORMAL_LEC_STUB_LOG'\n{log}FORMAL_LEC_STUB_LOG")
        }
    }
}

#[cfg(unix)]
impl Drop for StubDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

#[cfg(unix)]
fn carrying() -> OracleReport {
    let stubs = StubDir::new("carrying");
    stubs
        .oracle(UNPROVEN, MODEL_FOUND, 0)
        .check(corpus::get("carry_polarity").expect("fixture"))
}

#[test]
fn a_missing_executable_yields_a_clean_skip() {
    let missing = PathBuf::from("/nonexistent/formal-lec-harness/yosys");
    let report = YosysOracle::new(&missing).check(corpus::get("adder8").expect("fixture"));
    assert_eq!(
        report.outcome,
        OracleOutcome::Skipped {
            reason: format!("not an executable file: {}", missing.display())
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.version, None);
    assert_eq!(report.fixture, "adder8");
    assert_eq!(report.program, missing.display().to_string());
}

#[cfg(unix)]
#[test]
fn discovery_prefers_yosys_bin_then_path() {
    let stubs = StubDir::new("discovery");
    let stub = stubs.oracle(PROVEN, NO_MODEL, 0).program().to_path_buf();
    let dir = stub.parent().expect("stub directory").to_path_buf();
    assert_eq!(
        YosysOracle::discover_in(
            Some(OsString::from("/nonexistent/yosys")),
            Some(dir.clone().into_os_string())
        ),
        Discovery::Unavailable {
            reason: "YOSYS_BIN is not an executable file: /nonexistent/yosys".to_string()
        }
    );
    assert_eq!(
        YosysOracle::discover_in(None, Some(stubs.dir.join("empty").into_os_string())),
        Discovery::Unavailable {
            reason: "no yosys executable on PATH".to_string()
        }
    );
    assert_eq!(
        YosysOracle::discover_in(None, None),
        Discovery::Unavailable {
            reason: "no yosys executable on PATH".to_string()
        }
    );
    let found = YosysOracle::discover_in(Some(stub.clone().into_os_string()), None);
    assert!(matches!(&found, Discovery::Found(oracle) if oracle.program() == stub));
    let found = YosysOracle::discover_in(None, Some(dir.into_os_string()));
    assert!(matches!(&found, Discovery::Found(oracle) if oracle.program() == stub));
    match YosysOracle::discover() {
        Discovery::Found(oracle) => assert!(oracle.program().is_absolute()),
        Discovery::Unavailable { reason } => assert!(!reason.is_empty()),
    }
}

#[cfg(unix)]
#[test]
fn a_relative_oracle_path_works_in_the_fixture_directory() {
    let stubs = StubDir::in_dir(Path::new("."), "relative");
    let oracle = stubs.oracle(PROVEN, NO_MODEL, 0);
    let report = oracle.check(corpus::get("demorgan").expect("fixture"));
    assert!(
        matches!(report.outcome, OracleOutcome::ProvenEquivalent { .. }),
        "{report:?}"
    );
}

#[cfg(unix)]
#[test]
fn a_reported_proof_only_agrees_with_an_equivalent_expectation() {
    let stubs = StubDir::new("proven");
    let oracle = stubs.oracle(PROVEN, NO_MODEL, 0);
    let demorgan = oracle.check(corpus::get("demorgan").expect("fixture"));
    assert_eq!(
        demorgan.outcome,
        OracleOutcome::ProvenEquivalent {
            proven_cells: 4,
            unproven_cells: 0,
            diagnostics: vec![formal_lec_harness::oracle::Diagnostics {
                phase: Phase::Prove,
                exit_code: Some(0),
                timed_out: false,
                stdout_bytes: PROVEN.len(),
                stderr_bytes: 0,
                truncated: false,
                stdout_tail: PROVEN.to_string(),
                stderr_tail: String::new(),
            }],
        }
    );
    assert_eq!(demorgan.agreement, Agreement::Agrees);
    assert_eq!(demorgan.expected, Expectation::Equivalent);

    let carry = oracle.check(corpus::get("carry_polarity").expect("fixture"));
    assert!(matches!(
        carry.outcome,
        OracleOutcome::ProvenEquivalent { .. }
    ));
    assert_eq!(carry.agreement, Agreement::Contradicts);
}

#[cfg(unix)]
#[test]
fn a_concrete_mismatch_is_replayed_before_it_agrees() {
    let report = carrying();
    let OracleOutcome::Mismatch {
        counterexample,
        diagnostics,
    } = report.outcome
    else {
        panic!("expected a mismatch, got {:?}", report.outcome);
    };
    assert_eq!(counterexample.inputs["a"], "1'b0".parse().unwrap());
    assert_eq!(counterexample.inputs["b"], "1'b0".parse().unwrap());
    assert_eq!(counterexample.inputs["cin"], "1'b0".parse().unwrap());
    assert_eq!(counterexample.gold_outputs["cout"], "1'b0".parse().unwrap());
    assert_eq!(counterexample.gate_outputs["cout"], "1'b1".parse().unwrap());
    assert_eq!(counterexample.differing_outputs, ["cout"]);
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostics| diagnostics.phase)
            .collect::<Vec<_>>(),
        [Phase::Prove, Phase::Witness]
    );
    assert!(diagnostics
        .iter()
        .all(|diagnostics| diagnostics.exit_code == Some(0) && !diagnostics.timed_out));
    assert_eq!(report.agreement, Agreement::Agrees);

    let stubs = StubDir::new("contradicting");
    let oracle = stubs.oracle(UNPROVEN, MODEL_FOUND, 0);
    let demorgan = oracle.check(corpus::get("demorgan").expect("fixture"));
    assert!(
        matches!(demorgan.outcome, OracleOutcome::Failed { .. }),
        "{:?}",
        demorgan.outcome
    );
    assert_eq!(demorgan.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn an_inconclusive_result_is_unknown_and_never_agreement() {
    let stubs = StubDir::new("inconclusive");
    let oracle = stubs
        .oracle(UNPROVEN, NO_MODEL, 0)
        .with_limits(OracleLimits {
            timeout: Duration::from_secs(30),
            induction_steps: 3,
        });
    let report = oracle.check(corpus::get("carry_polarity").expect("fixture"));
    assert_eq!(
        report.outcome,
        OracleOutcome::Unknown {
            bound: Bound::Steps { steps: 3 },
            reason: "1 of 5 $equiv cells remain unproven after equiv_simple and equiv_induct, \
                     and the SAT search found no concrete mismatch"
                .to_string(),
            diagnostics: vec![
                formal_lec_harness::oracle::Diagnostics {
                    phase: Phase::Prove,
                    exit_code: Some(0),
                    timed_out: false,
                    stdout_bytes: UNPROVEN.len(),
                    stderr_bytes: 0,
                    truncated: false,
                    stdout_tail: UNPROVEN.to_string(),
                    stderr_tail: String::new(),
                },
                formal_lec_harness::oracle::Diagnostics {
                    phase: Phase::Witness,
                    exit_code: Some(0),
                    timed_out: false,
                    stdout_bytes: NO_MODEL.len(),
                    stderr_bytes: 0,
                    truncated: false,
                    stdout_tail: NO_MODEL.to_string(),
                    stderr_tail: String::new(),
                },
            ],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_tool_failure_preserves_diagnostics_and_never_agrees() {
    let stubs = StubDir::new("failing");

    let crashing = stubs.oracle("", "", 1);
    let report = crashing.check(corpus::get("demorgan").expect("fixture"));
    assert_eq!(
        report.outcome,
        OracleOutcome::Failed {
            reason: "the proof phase exited with status 1".to_string(),
            diagnostics: vec![formal_lec_harness::oracle::Diagnostics {
                phase: Phase::Prove,
                exit_code: Some(1),
                timed_out: false,
                stdout_bytes: 0,
                stderr_bytes: 0,
                truncated: false,
                stdout_tail: String::new(),
                stderr_tail: String::new(),
            }],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.version, None);

    let garbage = stubs.oracle("nothing recognizable here\n", NO_MODEL, 0);
    let report = garbage.check(corpus::get("adder8").expect("fixture"));
    assert!(
        matches!(&report.outcome, OracleOutcome::Failed { reason, .. } if reason.contains("equiv_status"))
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let witness_crash = stubs.oracle_phases(UNPROVEN, 0, "", 1, None);
    let report = witness_crash.check(corpus::get("carry_polarity").expect("fixture"));
    assert!(
        matches!(&report.outcome, OracleOutcome::Failed { reason, diagnostics } if reason.contains("witness phase") && diagnostics.len() == 2)
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn an_aborted_witness_phase_fails_with_the_yosys_version_and_bounded_logs() {
    let stubs = StubDir::new("aborting");
    let carry = corpus::get("carry_polarity").expect("fixture");
    let proof = under_banner(VERSION, UNPROVEN);
    let noise = "the pass printed this line before it aborted\n".repeat(400);
    let aborted = under_banner(VERSION, &noise);
    assert!(aborted.len() > 2 * 8 * 1024);
    let report = stubs
        .oracle_phases(&proof, 0, &aborted, 1, None)
        .check(carry);
    let OracleOutcome::Failed {
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected a failure, got {:?}", report.outcome);
    };
    assert_eq!(reason, "the witness phase exited with status 1");
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.version.as_deref(), Some(VERSION));
    let json = serde_json::to_value(&report).expect("serialize");
    assert_eq!(json["version"], VERSION);
    assert_eq!(json["outcome"]["outcome"], "failed");

    // The kept tail no longer reaches back to the banner, so the report's
    // version field is the one place the version survives.
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostics| (diagnostics.phase, diagnostics.exit_code))
            .collect::<Vec<_>>(),
        [(Phase::Prove, Some(0)), (Phase::Witness, Some(1))]
    );
    let witness = &diagnostics[1];
    assert_eq!(witness.stdout_bytes, aborted.len());
    assert!(witness.truncated);
    assert!(witness.stdout_tail.len() <= 8 * 1024);
    assert!(!witness.stdout_tail.contains(VERSION));
    assert!(noise.ends_with(&witness.stdout_tail));

    // A proof phase that fails is reported with the version too.
    let report = stubs.oracle_phases(&proof, 1, "", 0, None).check(carry);
    assert!(
        matches!(&report.outcome, OracleOutcome::Failed { reason, .. } if reason == "the proof phase exited with status 1"),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.version.as_deref(), Some(VERSION));

    // An overlong version line is cut, not dropped.
    let long = format!("Yosys 0.71 (git sha1 b4c586fd3, {})", "x".repeat(600));
    let report = stubs
        .oracle_phases(&under_banner(&long, UNPROVEN), 0, "", 1, None)
        .check(carry);
    let version = report.version.as_deref().expect("a version");
    assert_eq!(version.len(), 200);
    assert!(long.starts_with(version));
    assert!(matches!(report.outcome, OracleOutcome::Failed { .. }));

    // Without a version line the failure is reported as before.
    let unversioned = stubs
        .oracle_phases(UNPROVEN, 0, &noise, 1, None)
        .check(carry);
    assert_eq!(unversioned.version, None);
    assert_eq!(
        serde_json::to_value(&unversioned).expect("serialize")["version"],
        serde_json::Value::Null
    );
    assert!(
        matches!(&unversioned.outcome, OracleOutcome::Failed { reason, diagnostics } if reason == "the witness phase exited with status 1" && diagnostics.len() == 2),
        "{:?}",
        unversioned.outcome
    );
    assert_eq!(unversioned.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_phase_that_aborts_after_a_megabyte_of_output_keeps_the_yosys_version() {
    let stubs = StubDir::new("verbose-abort");
    let carry = corpus::get("carry_polarity").expect("fixture");
    // Yosys prints its version once, under the banner. A run that aborts
    // never prints the closing lines that would repeat it, and here more than
    // the 1 MiB that is read back for parsing follows the banner.
    let noise = "the pass printed this line before it aborted\n".repeat(24_000);
    assert!(noise.len() > 1 << 20);
    let aborted = under_banner(VERSION, &noise);

    // The proof phase aborts, so no earlier process showed the version.
    let report = stubs.oracle_phases(&aborted, 1, "", 0, None).check(carry);
    let OracleOutcome::Failed {
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected a failure, got {:?}", report.outcome);
    };
    assert_eq!(reason, "the proof phase exited with status 1");
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.version.as_deref(), Some(VERSION));
    let json = serde_json::to_value(&report).expect("serialize");
    assert_eq!(json["version"], VERSION);
    assert_eq!(json["outcome"]["outcome"], "failed");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].stdout_bytes, aborted.len());
    assert!(diagnostics[0].truncated);
    assert!(diagnostics[0].stdout_tail.len() <= 8 * 1024);
    assert!(noise.ends_with(&diagnostics[0].stdout_tail));

    // The witness phase aborts after a proof whose log shows no version.
    let report = stubs
        .oracle_phases(UNPROVEN, 0, &aborted, 1, None)
        .check(carry);
    assert!(
        matches!(&report.outcome, OracleOutcome::Failed { reason, diagnostics } if reason == "the witness phase exited with status 1" && diagnostics.len() == 2),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.version.as_deref(), Some(VERSION));
    assert_eq!(report.agreement, Agreement::Undetermined);

    // The line read from the start of a long log is cut like any other.
    let long = format!("Yosys 0.71 (git sha1 b4c586fd3, {})", "x".repeat(600));
    let report = stubs
        .oracle_phases(&under_banner(&long, &noise), 1, "", 0, None)
        .check(carry);
    let version = report.version.as_deref().expect("a version");
    assert_eq!(version.len(), 200);
    assert!(long.starts_with(version));
    assert!(matches!(report.outcome, OracleOutcome::Failed { .. }));

    // A long log with no version line fails as before.
    let unversioned = stubs.oracle_phases(&noise, 1, "", 0, None).check(carry);
    assert_eq!(unversioned.version, None);
    assert!(
        matches!(&unversioned.outcome, OracleOutcome::Failed { reason, diagnostics } if reason == "the proof phase exited with status 1" && diagnostics.len() == 1),
        "{:?}",
        unversioned.outcome
    );
    assert_eq!(unversioned.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_process_that_cannot_be_started_fails_with_one_empty_diagnostic() {
    let stubs = StubDir::new("unlaunchable");
    let oracle = stubs.script("#!/nonexistent/formal-lec-harness/interpreter\n");
    let report = oracle.check(corpus::get("demorgan").expect("fixture"));
    let OracleOutcome::Failed {
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected a failure, got {:?}", report.outcome);
    };
    let launched = format!(
        "could not run {} for the proof phase: ",
        oracle.program().display()
    );
    assert!(
        reason.starts_with(&launched) && reason.len() > launched.len(),
        "{reason}"
    );
    assert_eq!(
        diagnostics.as_slice(),
        &[formal_lec_harness::oracle::Diagnostics {
            phase: Phase::Prove,
            exit_code: None,
            timed_out: false,
            stdout_bytes: 0,
            stderr_bytes: 0,
            truncated: false,
            stdout_tail: String::new(),
            stderr_tail: String::new(),
        }]
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_non_concrete_witness_is_rejected() {
    let stubs = StubDir::new("non-concrete");
    let undefined = MODEL_FOUND.replace(
        "\\in_a                     0         0             0",
        "\\in_a                     x         x             x",
    );
    assert_ne!(undefined, MODEL_FOUND);
    let oracle = stubs.oracle(UNPROVEN, &undefined, 0);
    let report = oracle.check(corpus::get("carry_polarity").expect("fixture"));
    assert!(
        matches!(&report.outcome, OracleOutcome::Failed { reason, .. } if reason.contains("`a`")),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_timed_out_oracle_is_unknown_under_a_seconds_bound() {
    let stubs = StubDir::new("timeout");
    let oracle = stubs.write("exec sleep 30\n").with_limits(OracleLimits {
        timeout: Duration::from_secs(1),
        induction_steps: 4,
    });
    let started = std::time::Instant::now();
    let report = oracle.check(corpus::get("mux4").expect("fixture"));
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the hung oracle was not killed"
    );
    let OracleOutcome::Unknown {
        bound,
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected an unknown outcome, got {:?}", report.outcome);
    };
    assert_eq!(*bound, Bound::Seconds { seconds: 1 });
    assert!(reason.contains("proof phase"), "{reason}");
    assert_eq!(diagnostics.len(), 1);
    assert!(diagnostics[0].timed_out);
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn the_oracle_is_invoked_with_scripts_and_fixture_sources() {
    let stubs = StubDir::new("recording");
    let record = stubs.dir.join("invocations.txt");
    let oracle = stubs.oracle_phases(PROVEN, 0, NO_MODEL, 0, Some(&record));
    let adder = corpus::get("adder8").expect("fixture");
    oracle.check(adder);
    let recorded = std::fs::read_to_string(&record).expect("recorded invocation");
    let mut lines = recorded.lines();
    let invocation = lines.next().expect("invocation line");
    let (directory, arguments) = invocation.split_once(" :: ").expect("pwd and arguments");
    assert_eq!(arguments, "-s prove.ys");
    assert!(!directory.is_empty());
    assert!(Path::new(directory) != std::env::temp_dir());
    let script = format!(
        "\n{}\n",
        lines
            .take_while(|line| *line != "module adder8_ripple (")
            .collect::<Vec<_>>()
            .join("\n")
    );
    for command in [
        "read_verilog gate.v",
        "hierarchy -top adder8_cla",
        "flatten",
        "design -stash dut",
        "read_verilog gold.v",
        "hierarchy -top adder8_ripple",
        "design -stash ref",
        "design -copy-from ref -as ref adder8_ripple",
        "design -copy-from dut -as dut adder8_cla",
        "equiv_make ref dut equiv",
        "hierarchy -top equiv",
        "equiv_simple",
        "equiv_induct -seq 4",
        "equiv_status",
    ] {
        assert!(
            script.contains(&format!("\n{command}\n")),
            "missing {command:?} in\n{script}"
        );
    }
    assert!(
        recorded.contains(adder.gold.source),
        "gold.v is written from the embedded source"
    );
    assert!(
        !std::path::Path::new(directory).exists(),
        "the run directory is removed afterwards"
    );
}

#[cfg(unix)]
#[test]
fn an_unproven_pair_is_searched_with_the_miter_script() {
    let stubs = StubDir::new("recording-witness");
    let record = stubs.dir.join("invocations.txt");
    let oracle = stubs.oracle_phases(UNPROVEN, 0, MODEL_FOUND, 0, Some(&record));
    oracle.check(corpus::get("carry_polarity").expect("fixture"));
    let recorded = std::fs::read_to_string(&record).expect("recorded invocations");
    let (_, witness) = recorded
        .split_once(" :: -s witness.ys\n")
        .expect("a witness invocation after the proof");
    let script: Vec<&str> = witness
        .lines()
        .take_while(|line| *line != "module full_adder (")
        .collect();
    assert_eq!(
        script,
        [
            "read_verilog gate.v",
            "hierarchy -top full_adder_carry_flipped",
            "flatten",
            "design -stash dut",
            "read_verilog gold.v",
            "hierarchy -top full_adder",
            "flatten",
            "design -stash ref",
            "design -copy-from ref -as ref full_adder",
            "design -copy-from dut -as dut full_adder_carry_flipped",
            "miter -equiv -flatten ref dut miter",
            "hierarchy -top miter",
            "sat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter",
        ]
    );
}

#[cfg(unix)]
#[test]
fn a_vector_model_is_mapped_back_onto_the_named_inputs() {
    let stubs = StubDir::new("vectors");
    let model = model_found(&[("in_data", "00100000"), ("in_sel", "100"), ("trigger", "1")]);
    let report = stubs
        .oracle(UNPROVEN, &model, 0)
        .check(corpus::get("shift_tap").expect("fixture"));
    let OracleOutcome::Mismatch { counterexample, .. } = report.outcome else {
        panic!("expected a mismatch, got {:?}", report.outcome);
    };
    assert_eq!(
        counterexample.inputs,
        logic::signals(&[("data", "8'b00100000"), ("sel", "3'b100")]).expect("inputs")
    );
    assert_eq!(counterexample.gold_outputs["out"], "1'b0".parse().unwrap());
    assert_eq!(counterexample.gate_outputs["out"], "1'b1".parse().unwrap());
    assert_eq!(report.agreement, Agreement::Agrees);

    // A vector that is one digit short is not padded into a witness.
    let narrow = model_found(&[("in_data", "0100000"), ("in_sel", "100"), ("trigger", "1")]);
    let report = stubs
        .oracle(UNPROVEN, &narrow, 0)
        .check(corpus::get("shift_tap").expect("fixture"));
    assert!(
        matches!(&report.outcome, OracleOutcome::Failed { reason, .. } if reason.contains("`data`") && reason.contains("8-bit")),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[test]
fn the_prefixed_pair_differs_on_exactly_one_assignment() {
    let pair = prefixed();
    for design in [pair.gold, pair.gate] {
        let declared = formal_lec_harness::verilog::ports(design.source, design.module)
            .expect("ANSI port list");
        let declared: Vec<_> = declared
            .iter()
            .map(|port| (port.name.as_str(), port.direction, port.width))
            .collect();
        let modeled: Vec<_> = PREFIXED_PORTS
            .iter()
            .map(|port| (port.name, port.direction, port.width))
            .collect();
        assert_eq!(declared, modeled, "{}", design.module);
    }
    let Verdict::NonEquivalent { counterexample } =
        check::classify(&pair, &Limits::default()).expect("classification")
    else {
        panic!("the prefixed pair should be non-equivalent");
    };
    assert_eq!(counterexample.inputs, prefixed_witness());
    let differing = (0..16u64)
        .filter(|index| {
            let stimulus: SignalMap = [
                ("in_a", Signal::from_uint(1, index & 1)),
                ("in_", Signal::from_uint(2, index >> 1)),
                ("trigger", Signal::from_uint(1, index >> 3)),
            ]
            .into_iter()
            .map(|(name, signal)| (name.to_string(), signal))
            .collect();
            check::replay(&pair, &stimulus).is_ok()
        })
        .count();
    assert_eq!(differing, 1);
}

#[cfg(unix)]
#[test]
fn an_input_named_like_a_miter_signal_loses_exactly_one_prefix() {
    let stubs = StubDir::new("prefixed");
    let pair = prefixed();
    let model = model_found(&[
        ("in_in_", "10"),
        ("in_in_a", "1"),
        ("in_trigger", "1"),
        ("trigger", "1"),
    ]);
    let report = stubs.oracle(UNPROVEN, &model, 0).check(&pair);
    let OracleOutcome::Mismatch { counterexample, .. } = report.outcome else {
        panic!("expected a mismatch, got {:?}", report.outcome);
    };
    assert_eq!(counterexample.inputs, prefixed_witness());
    assert_eq!(counterexample.differing_outputs, ["y"]);
    assert_eq!(report.agreement, Agreement::Agrees);

    // The same values under the designs' own names are not the miter's
    // inputs: `in_a` would be an input `a`, and `trigger` is the miter's
    // output, which then leaves the input `trigger` without a value.
    let cases: [(&[(&str, &str)], &str); 3] = [
        (
            &[
                ("in_in_", "10"),
                ("in_a", "1"),
                ("in_trigger", "1"),
                ("trigger", "1"),
            ],
            "`in_a`",
        ),
        (&[("in_", "10"), ("in_a", "1"), ("trigger", "1")], "`in_`"),
        (
            &[("in_in_", "10"), ("in_in_a", "1"), ("trigger", "1")],
            "no value for input `trigger`",
        ),
    ];
    for (rows, expected) in cases {
        let report = stubs.oracle(UNPROVEN, &model_found(rows), 0).check(&pair);
        assert!(
            matches!(&report.outcome, OracleOutcome::Failed { reason, .. } if reason.contains(expected)),
            "{rows:?}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{rows:?}");
    }
}

#[cfg(unix)]
#[test]
fn a_model_with_a_missing_or_unknown_input_is_a_failure() {
    let stubs = StubDir::new("model-names");
    let carry = corpus::get("carry_polarity").expect("fixture");
    // Every model assigns a = b = cin = 0, which is a witness for this pair,
    // so only the names it uses can make it fail.
    let cases: [(&[(&str, &str)], &str); 6] = [
        (
            &[("in_a", "0"), ("in_b", "0"), ("trigger", "1")],
            "no value for input `cin`",
        ),
        (
            &[
                ("in_a", "0"),
                ("in_b", "0"),
                ("in_carry", "1"),
                ("in_cin", "0"),
                ("trigger", "1"),
            ],
            "`in_carry`",
        ),
        // The table `equiv_miter` printed: unprefixed inputs and the outputs.
        (
            &[
                ("a", "0"),
                ("b", "0"),
                ("cin", "0"),
                ("cout", "0"),
                ("sum", "0"),
                ("trigger", "1"),
            ],
            "`a`",
        ),
        (
            &[
                ("in_a", "0"),
                ("in_b", "0"),
                ("in_cin", "0"),
                ("in_in_a", "0"),
                ("trigger", "1"),
            ],
            "`in_in_a`",
        ),
        (
            &[
                ("in_a", "0"),
                ("in_b", "0"),
                ("in_cin", "0"),
                ("trigger", "0"),
            ],
            "does not raise the trigger",
        ),
        (
            &[("in_a", "0"), ("in_b", "0"), ("in_cin", "0")],
            "does not raise the trigger",
        ),
    ];
    for (rows, expected) in cases {
        let report = stubs.oracle(UNPROVEN, &model_found(rows), 0).check(carry);
        assert!(
            matches!(&report.outcome, OracleOutcome::Failed { reason, diagnostics } if reason.contains(expected) && diagnostics.len() == 2),
            "{rows:?}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{rows:?}");
    }
}

#[test]
fn with_yosys_present_every_fixture_agrees_with_the_expectation() {
    let oracle = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle,
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    for pair in corpus::ALL.iter() {
        let report = oracle.check(pair);
        eprintln!(
            "{}\n{}",
            pair.name,
            serde_json::to_string_pretty(&report).expect("serialize")
        );
        assert_eq!(report.agreement, Agreement::Agrees, "{}", pair.name);
        assert!(
            report
                .version
                .as_deref()
                .is_some_and(|version| version.starts_with("Yosys ")),
            "{}: {:?}",
            pair.name,
            report.version
        );
        match pair.expected {
            Expectation::Equivalent => {
                assert!(
                    matches!(
                        report.outcome,
                        OracleOutcome::ProvenEquivalent {
                            unproven_cells: 0,
                            ..
                        }
                    ),
                    "{}",
                    pair.name
                )
            }
            Expectation::NonEquivalent => {
                let OracleOutcome::Mismatch {
                    counterexample,
                    diagnostics,
                } = report.outcome
                else {
                    panic!("{} should yield a replayed witness", pair.name);
                };
                assert!(
                    !counterexample.differing_outputs.is_empty(),
                    "{}",
                    pair.name
                );
                assert_eq!(diagnostics.len(), 2, "{}", pair.name);
            }
        }
    }
}

#[test]
fn with_yosys_present_inputs_named_like_miter_signals_are_mapped_back() {
    let oracle = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle,
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let report = oracle.check(&prefixed());
    eprintln!(
        "{}",
        serde_json::to_string_pretty(&report).expect("serialize")
    );
    let OracleOutcome::Mismatch { counterexample, .. } = report.outcome else {
        panic!("the prefixed pair should yield a replayed witness");
    };
    assert_eq!(counterexample.inputs, prefixed_witness());
    assert_eq!(counterexample.differing_outputs, ["y"]);
    assert_eq!(report.agreement, Agreement::Agrees);
}
