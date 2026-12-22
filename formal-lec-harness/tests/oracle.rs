use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::Duration;

use formal_lec_harness::corpus;
use formal_lec_harness::design::Expectation;
use formal_lec_harness::oracle::{
    Agreement, Discovery, OracleLimits, OracleOutcome, OracleReport, Phase, YosysOracle,
};
use formal_lec_harness::verdict::Bound;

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
  \\a                        0         0             0
  \\b                        0         0             0
  \\cin                      0         0             0
  \\cout                     0         0             0
  \\sum                      0         0             0
  \\trigger                  1         1             1

End of script. Logfile hash: 9f8e7d, time: 0.01s
";

#[cfg(unix)]
const NO_MODEL: &str = "\
14. Executing SAT pass (solving SAT problems in the circuit).
Solving problem with 277 variables and 706 clauses..
SAT proof finished - no model found: SUCCESS!
";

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
        "\\a                        0         0             0",
        "\\a                        x         x             x",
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
