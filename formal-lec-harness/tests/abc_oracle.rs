use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use formal_lec_harness::check::{self, Limits};
use formal_lec_harness::corpus;
use formal_lec_harness::design::Expectation;
use formal_lec_harness::logic;
use formal_lec_harness::oracle::{
    AbcLimits, AbcOracle, AbcOutcome, AbcReport, Agreement, Diagnostics, Discovery, Phase,
};
use formal_lec_harness::verdict::{Bound, Counterexample, Verdict};

#[cfg(unix)]
const EQUIVALENT: &str = "Networks are equivalent.  Time =     0.03 sec\n";

#[cfg(unix)]
const EQUIVALENT_BY_HASHING: &str = "\
Networks are equivalent after structural hashing.  Time =     0.00 sec
";

#[cfg(unix)]
const CARRY_MISMATCH: &str = "\
Networks are NOT EQUIVALENT after structural hashing.  INPUT: a = 1'h0, b = 1'h0, cin = 1'h0.  OUTPUT: cout = 1'h0, sum = 1'h0 (gold), cout = 1'h1, sum = 1'h0 (gate).
Verification failed for at least 1 outputs:  cout
Output cout: Value in Network1 = 0. Value in Network2 = 1.
Input pattern:  a=0 b=0 cin=0
Time =     0.00 sec
";

#[cfg(unix)]
const TAP_MISMATCH: &str = "\
Networks are NOT EQUIVALENT.  Time =     0.02 sec
INPUT: data = 8'h01, sel = 3'h0.  OUTPUT: out = 1'h1 (gold), out = 1'h0 (gate).
Verification failed for at least 1 outputs:  out
Output out: Value in Network1 = 1. Value in Network2 = 0.
Input pattern:  data[0]=1 sel[0]=0 sel[1]=0 sel[2]=0 data[1]=0 data[2]=0 data[3]=0 data[4]=0 data[5]=0 data[6]=0 data[7]=0
";

#[cfg(unix)]
const SAME_OUTPUTS: &str = "\
Networks are NOT EQUIVALENT.  Time =     0.01 sec
Verification failed for at least 1 outputs:  y0
Input pattern:  a=0 b=0 c=0 d=0
";

#[cfg(unix)]
struct Stubs {
    dir: PathBuf,
}

#[cfg(unix)]
impl Stubs {
    fn new(name: &str) -> Stubs {
        Self::in_dir(&std::env::temp_dir(), name)
    }

    fn in_dir(parent: &Path, name: &str) -> Stubs {
        let dir = parent.join(format!(
            "formal-lec-harness-abc-stub-{}-{name}",
            std::process::id()
        ));
        std::fs::create_dir(&dir).expect("stub directory");
        Stubs { dir }
    }

    fn executable(&self, name: &str, body: &str) -> PathBuf {
        self.script(name, &format!("#!/bin/sh\n{body}"))
    }

    fn script(&self, name: &str, text: &str) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let path = self.dir.join(name);
        std::fs::write(&path, text).expect("stub script");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))
            .expect("executable stub");
        path
    }

    fn recorder(record: Option<&Path>) -> String {
        record
            .map(|record| format!("printf '%s\\n' \"$PWD :: $*\" >> '{}'\n", record.display()))
            .unwrap_or_default()
    }

    /// A Yosys stand-in: it reads `-s <script>`, writes the BLIF network the
    /// script names when `writes_network`, and exits per side.
    fn converter(
        &self,
        record: Option<&Path>,
        gold_exit: i32,
        gate_exit: i32,
        writes_network: bool,
    ) -> PathBuf {
        let mut body = Self::recorder(record);
        body.push_str(
            "script=\n\
             while [ $# -gt 0 ]; do\n\
               if [ \"$1\" = \"-s\" ]; then shift; script=\"$1\"; fi\n\
               shift\n\
             done\n",
        );
        if let Some(record) = record {
            body.push_str(&format!(
                "case \"$script\" in\n\
                   *gold.ys) cat \"$script\" gold.v >> '{}'\n\
                     ;;\n\
                   *gate.ys) cat \"$script\" gate.v >> '{}'\n\
                     ;;\n\
                 esac\n",
                record.display(),
                record.display()
            ));
        }
        if writes_network {
            body.push_str(
                "case \"$script\" in\n\
                   *gold.ys) printf '.model gold\\n.end\\n' > gold.blif\n\
                     ;;\n\
                   *gate.ys) printf '.model gate\\n.end\\n' > gate.blif\n\
                     ;;\n\
                 esac\n",
            );
        }
        body.push_str(&format!(
            "case \"$script\" in\n\
               *gold.ys) exit {gold_exit}\n\
                 ;;\n\
               *) exit {gate_exit}\n\
                 ;;\n\
             esac\n"
        ));
        self.executable("yosys", &body)
    }

    /// An ABC stand-in: it records which networks exist, prints `log` and
    /// exits with `exit`.
    fn comparer(&self, name: &str, record: Option<&Path>, log: &str, exit: i32) -> PathBuf {
        let mut body = Self::recorder(record);
        if let Some(record) = record {
            body.push_str(&format!(
                "for network in gold.blif gate.blif; do\n\
                   if [ -f \"$network\" ]; then printf 'has %s\\n' \"$network\" >> '{}'; fi\n\
                 done\n",
                record.display()
            ));
        }
        if log.is_empty() {
            body.push_str(":\n");
        } else {
            body.push_str(&format!(
                "cat <<'FORMAL_LEC_STUB_LOG'\n{log}FORMAL_LEC_STUB_LOG\n"
            ));
        }
        body.push_str(&format!("exit {exit}\n"));
        self.executable(name, &body)
    }

    /// An oracle that runs `abc` on the networks `yosys` converts.
    fn oracle(&self, abc: &Path, yosys: &Path) -> AbcOracle {
        AbcOracle::new(abc, yosys)
    }
}

#[cfg(unix)]
impl Drop for Stubs {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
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

/// The diagnostics of a phase process that could not be started.
#[cfg(unix)]
fn unstarted(phase: Phase) -> Diagnostics {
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

#[test]
fn a_missing_executable_yields_a_clean_skip() {
    let yosys = PathBuf::from("/nonexistent/formal-lec-harness/yosys");
    let missing = PathBuf::from("/nonexistent/formal-lec-harness/abc");
    let report = AbcOracle::new(&missing, &yosys).check(corpus::get("adder8").expect("fixture"));
    assert_eq!(
        report.outcome,
        AbcOutcome::Skipped {
            reason: format!("not an executable file: {}", missing.display())
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
    assert_eq!(report.fixture, "adder8");
    assert_eq!(report.program, missing.display().to_string());
    assert_eq!(report.converter, yosys.display().to_string());

    #[cfg(unix)]
    {
        let stubs = Stubs::new("skip");
        let abc = stubs.executable("abc", "exit 0");
        let report = AbcOracle::new(&abc, &yosys).check(corpus::get("adder8").expect("fixture"));
        assert_eq!(
            report.outcome,
            AbcOutcome::Skipped {
                reason: format!(
                    "the BLIF converter is not an executable file: {}",
                    yosys.display()
                )
            }
        );
        assert_eq!(report.agreement, Agreement::Undetermined);
    }
}

#[cfg(unix)]
#[test]
fn discovery_prefers_abc_bin_then_path_and_needs_a_converter() {
    let abc_stubs = Stubs::new("discovery-abc");
    let yosys_stubs = Stubs::new("discovery-yosys");
    let abc = abc_stubs.comparer("abc", None, EQUIVALENT, 0);
    let yosys = yosys_stubs.converter(None, 0, 0, true);
    let abc_dir = abc_stubs.dir.clone().into_os_string();
    let yosys_dir = yosys_stubs.dir.clone().into_os_string();
    assert_eq!(
        AbcOracle::discover_in(
            Some(OsString::from("/nonexistent/abc")),
            None,
            Some(abc_dir.clone())
        ),
        Discovery::Unavailable {
            reason: "ABC_BIN is not an executable file: /nonexistent/abc".to_string()
        }
    );
    assert_eq!(
        AbcOracle::discover_in(
            None,
            Some("/nonexistent/yosys".into()),
            Some(abc_dir.clone())
        ),
        Discovery::Unavailable {
            reason: "YOSYS_BIN is not an executable file: /nonexistent/yosys".to_string()
        }
    );
    assert_eq!(
        AbcOracle::discover_in(
            None,
            None,
            Some(yosys_stubs.dir.join("empty").into_os_string())
        ),
        Discovery::Unavailable {
            reason: "no abc executable on PATH".to_string()
        }
    );
    assert_eq!(
        AbcOracle::discover_in(None, None, None),
        Discovery::Unavailable {
            reason: "no abc executable on PATH".to_string()
        }
    );
    assert_eq!(
        AbcOracle::discover_in(None, None, Some(abc_dir.clone())),
        Discovery::Unavailable {
            reason: "no yosys executable on PATH".to_string()
        }
    );
    for path in [
        OsString::from(format!(
            "{}:{}",
            yosys_dir.to_string_lossy(),
            abc_dir.to_string_lossy()
        )),
        OsString::from(format!(
            "{}:{}",
            abc_dir.to_string_lossy(),
            yosys_dir.to_string_lossy()
        )),
    ] {
        let found = AbcOracle::discover_in(None, None, Some(path));
        assert!(
            matches!(&found, Discovery::Found(oracle) if oracle.program() == abc && oracle.converter() == yosys),
            "{found:?}"
        );
    }
    let found = AbcOracle::discover_in(
        Some(abc.clone().into_os_string()),
        Some(yosys.clone().into_os_string()),
        None,
    );
    assert!(
        matches!(&found, Discovery::Found(oracle) if oracle.program() == abc && oracle.converter() == yosys)
    );

    let prefixed = Stubs::new("discovery-yosys-abc");
    let yosys_abc = prefixed.comparer("yosys-abc", None, EQUIVALENT, 0);
    let both = Stubs::new("discovery-both-names");
    let plain = both.comparer("abc", None, EQUIVALENT, 0);
    both.comparer("yosys-abc", None, EQUIVALENT, 0);
    let on_path = |directories: &[&PathBuf]| {
        std::env::join_paths(
            directories
                .iter()
                .copied()
                .chain(std::iter::once(&yosys_stubs.dir))
                .map(|directory| directory.display().to_string()),
        )
        .expect("a searchable PATH")
    };
    for (directories, program) in [
        (vec![&both.dir], &plain),
        (vec![&prefixed.dir], &yosys_abc),
        (vec![&prefixed.dir, &both.dir], &yosys_abc),
        (vec![&both.dir, &prefixed.dir], &plain),
    ] {
        let path = on_path(&directories);
        let found = AbcOracle::discover_in(None, None, Some(path.clone()));
        assert!(
            matches!(&found, Discovery::Found(oracle) if oracle.program() == *program && oracle.converter() == yosys),
            "{path:?}: {found:?}"
        );
    }
    let found = AbcOracle::discover_in(
        None,
        Some("/nonexistent/yosys".into()),
        Some(on_path(&[&abc_stubs.dir])),
    );
    assert_eq!(
        found,
        Discovery::Unavailable {
            reason: "YOSYS_BIN is not an executable file: /nonexistent/yosys".to_string()
        }
    );
    match AbcOracle::discover() {
        Discovery::Found(oracle) => {
            assert!(oracle.program().is_absolute());
            assert!(oracle.converter().is_absolute());
        }
        Discovery::Unavailable { reason } => assert!(!reason.is_empty()),
    }
}

#[cfg(unix)]
#[test]
fn a_relative_program_path_is_resolved_before_the_working_directory_changes() {
    let stubs = Stubs::in_dir(Path::new("."), "relative");
    let abc = stubs.comparer("abc", None, EQUIVALENT, 0);
    let yosys = stubs.converter(None, 0, 0, true);
    assert!(!abc.is_absolute() && !yosys.is_absolute());
    let oracle = AbcOracle::new(&abc, &yosys);
    assert!(oracle.program().is_absolute());
    assert!(oracle.converter().is_absolute());
    let report = oracle.check(corpus::get("demorgan").expect("fixture"));
    assert!(
        matches!(report.outcome, AbcOutcome::Equivalent { .. }),
        "{report:?}"
    );
}

#[cfg(unix)]
#[test]
fn a_reported_equivalence_only_agrees_with_an_equivalent_expectation() {
    let stubs = Stubs::new("equivalent");
    let yosys = stubs.converter(None, 0, 0, true);
    let oracle = stubs.oracle(
        &stubs.comparer("abc", None, EQUIVALENT_BY_HASHING, 0),
        &yosys,
    );
    let demorgan = oracle.check(corpus::get("demorgan").expect("fixture"));
    assert_eq!(
        demorgan.outcome,
        AbcOutcome::Equivalent {
            diagnostics: vec![
                printed(Phase::ConvertGold, 0, ""),
                printed(Phase::ConvertGate, 0, ""),
                printed(Phase::Cec, 0, EQUIVALENT_BY_HASHING),
            ],
        }
    );
    assert_eq!(demorgan.agreement, Agreement::Agrees);
    assert_eq!(demorgan.expected, Expectation::Equivalent);
    assert_eq!(demorgan.fixture, "demorgan");

    let carry = oracle.check(corpus::get("carry_polarity").expect("fixture"));
    assert!(matches!(carry.outcome, AbcOutcome::Equivalent { .. }));
    assert_eq!(carry.agreement, Agreement::Contradicts);
}

#[cfg(unix)]
#[test]
fn an_input_pattern_is_replayed_before_a_mismatch_agrees() {
    let stubs = Stubs::new("mismatch");
    let yosys = stubs.converter(None, 0, 0, true);
    let carry = stubs
        .oracle(&stubs.comparer("abc", None, CARRY_MISMATCH, 0), &yosys)
        .check(corpus::get("carry_polarity").expect("fixture"));
    let AbcOutcome::Mismatch {
        counterexample,
        diagnostics,
    } = carry.outcome
    else {
        panic!("expected a mismatch, got {:?}", carry.outcome);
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
        [Phase::ConvertGold, Phase::ConvertGate, Phase::Cec]
    );
    assert_eq!(diagnostics[2].stdout_tail, CARRY_MISMATCH);
    assert!(diagnostics
        .iter()
        .all(|diagnostics| diagnostics.exit_code == Some(0) && !diagnostics.timed_out));
    assert_eq!(carry.agreement, Agreement::Agrees);
    assert_eq!(carry.expected, Expectation::NonEquivalent);

    let tap = stubs
        .oracle(&stubs.comparer("abc", None, TAP_MISMATCH, 0), &yosys)
        .check(corpus::get("shift_tap").expect("fixture"));
    let AbcOutcome::Mismatch {
        counterexample,
        diagnostics,
    } = tap.outcome
    else {
        panic!("expected a mismatch, got {:?}", tap.outcome);
    };
    assert_eq!(
        counterexample.inputs["data"],
        "8'b00000001".parse().unwrap()
    );
    assert_eq!(counterexample.inputs["sel"], "3'b000".parse().unwrap());
    assert_eq!(counterexample.differing_outputs, ["out"]);
    assert_eq!(diagnostics.len(), 3);
    assert_eq!(tap.agreement, Agreement::Agrees);

    let demorgan = stubs
        .oracle(&stubs.comparer("abc", None, SAME_OUTPUTS, 0), &yosys)
        .check(corpus::get("demorgan").expect("fixture"));
    assert!(
        matches!(&demorgan.outcome, AbcOutcome::Failed { reason, diagnostics } if reason.contains("does not produce a differing output") && diagnostics.len() == 3),
        "{:?}",
        demorgan.outcome
    );
    assert_eq!(demorgan.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_missing_or_non_concrete_input_pattern_is_rejected() {
    let stubs = Stubs::new("pattern");
    let yosys = stubs.converter(None, 0, 0, true);
    let carry = || corpus::get("carry_polarity").expect("fixture");
    let check = |log: &str| {
        stubs
            .oracle(&stubs.comparer("abc", None, log, 0), &yosys)
            .check(carry())
    };

    let without_pattern = CARRY_MISMATCH.replace("Input pattern:  a=0 b=0 cin=0\n", "");
    assert_ne!(without_pattern, CARRY_MISMATCH);
    let report = check(&without_pattern);
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, diagnostics } if reason.contains("no input pattern") && diagnostics.len() == 3),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = check(&CARRY_MISMATCH.replace(" a=0", ""));
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, .. } if reason.contains("no value for `a`")),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = check(&CARRY_MISMATCH.replace("cin=0", "cin=x"));
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, .. } if reason.contains("`cin`") && reason.contains("not a concrete bit")),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = check(&CARRY_MISMATCH.replace("cin=0", "cin=01"));
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, .. } if reason.contains("no input pattern")),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let indexed = check(&CARRY_MISMATCH.replace(" a=0", " a[0]=0"));
    assert!(matches!(indexed.outcome, AbcOutcome::Mismatch { .. }));
    assert_eq!(indexed.agreement, Agreement::Agrees);

    for extra in ["a[0]=1", "a[0]=0", "other=x", "cout=1", "cin[1]=0"] {
        let log = CARRY_MISMATCH.replace("cin=0", &format!("cin=0 {extra}"));
        let report = check(&log);
        assert!(
            matches!(report.outcome, AbcOutcome::Failed { .. }),
            "{extra}"
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{extra}");
    }
}

#[cfg(unix)]
#[test]
fn unrecognized_or_contradictory_output_is_a_failure_and_never_agreement() {
    let stubs = Stubs::new("unrecognized");
    let yosys = stubs.converter(None, 0, 0, true);
    let demorgan = corpus::get("demorgan").expect("fixture");
    let unrecognized = [
        "".to_string(),
        "nothing recognizable here\n".to_string(),
        "Cannot open input file \"gold.blif\". \n".to_string(),
        "Networks are undetermined.  Time =     5.00 sec\n".to_string(),
        "Networks are equivalent on the sampled inputs only.\n".to_string(),
        "Networks are equivalent. Time = 0.02 sec on sampled inputs only.\n".to_string(),
        "Networks are equivalent. Time = invalid sec\n".to_string(),
        format!("{EQUIVALENT}Networks are undetermined.\n"),
        format!("Networks are undetermined.\n{EQUIVALENT}"),
        "Networks are equivalent\nNetworks are NOT EQUIVALENT.\n".to_string(),
        format!("{EQUIVALENT}{EQUIVALENT}"),
        format!("{EQUIVALENT}Input pattern:  a=0 b=0 c=0 d=0\n"),
        "Verification failed for at least 1 outputs:  y0\nNetworks are equivalent.\n".to_string(),
    ];
    for log in &unrecognized {
        let report = stubs
            .oracle(&stubs.comparer("abc", None, log, 0), &yosys)
            .check(demorgan);
        assert!(
            matches!(&report.outcome, AbcOutcome::Failed { reason, diagnostics } if reason.contains("no recognizable verdict") && diagnostics.len() == 3),
            "{log:?}: {:?}",
            report.outcome
        );
        assert_eq!(report.agreement, Agreement::Undetermined, "{log:?}");
    }

    let twice = SAME_OUTPUTS.replace(
        "Input pattern:  a=0 b=0 c=0 d=0\n",
        "Input pattern:  a=0 b=0 c=0 d=0\nInput pattern:  a=1 b=0 c=0 d=0\n",
    );
    assert_ne!(twice, SAME_OUTPUTS);
    let report = stubs
        .oracle(&stubs.comparer("abc", None, &twice, 0), &yosys)
        .check(demorgan);
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, .. } if reason.contains("no input pattern")),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn an_omitted_verdict_cannot_be_hidden_before_the_capture_window() {
    let stubs = Stubs::new("truncated-verdict");
    let yosys = stubs.converter(None, 0, 0, true);
    let demorgan = corpus::get("demorgan").expect("fixture");
    let check = |log: &str| {
        stubs
            .oracle(&stubs.comparer("abc", None, log, 0), &yosys)
            .check(demorgan)
    };

    let padding = "diagnostic\n".repeat(100_000);
    let log = format!("Networks are NOT EQUIVALENT.\n{padding}{EQUIVALENT}");
    let report = check(&log);
    assert_eq!(report.agreement, Agreement::Undetermined);
    let AbcOutcome::Failed { diagnostics, .. } = report.outcome else {
        panic!("expected an incomplete log to fail");
    };
    let cec = &diagnostics[2];
    assert!(cec.truncated);
    assert_eq!(cec.stdout_bytes, log.len());
    assert!(cec.stdout_tail.ends_with(EQUIVALENT));

    // Shortening the diagnostic tail alone still leaves the full log for parsing.
    let report = check(&format!("{}{EQUIVALENT}", "diagnostic\n".repeat(1000)));
    assert_eq!(report.agreement, Agreement::Agrees);
}

#[cfg(unix)]
#[test]
fn a_tool_failure_preserves_diagnostics_and_never_agrees() {
    let stubs = Stubs::new("failing");
    let demorgan = corpus::get("demorgan").expect("fixture");
    let abc = stubs.comparer("abc", None, EQUIVALENT, 0);
    let converted = [
        printed(Phase::ConvertGold, 0, ""),
        printed(Phase::ConvertGate, 0, ""),
    ];

    let report = AbcOracle::new(&abc, stubs.converter(None, 1, 0, true)).check(demorgan);
    assert_eq!(
        report.outcome,
        AbcOutcome::Failed {
            reason: "the gold conversion phase exited with status 1".to_string(),
            diagnostics: vec![printed(Phase::ConvertGold, 1, "")],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = AbcOracle::new(&abc, stubs.converter(None, 0, 1, true)).check(demorgan);
    assert_eq!(
        report.outcome,
        AbcOutcome::Failed {
            reason: "the gate conversion phase exited with status 1".to_string(),
            diagnostics: vec![converted[0].clone(), printed(Phase::ConvertGate, 1, ""),],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = AbcOracle::new(&abc, stubs.converter(None, 0, 0, false)).check(demorgan);
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, diagnostics } if reason.contains("wrote no BLIF network to gold.blif") && diagnostics.as_slice() == &converted[..1]),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = AbcOracle::new(
        stubs.comparer("abc", None, "", 1),
        stubs.converter(None, 0, 0, true),
    )
    .check(demorgan);
    assert_eq!(
        report.outcome,
        AbcOutcome::Failed {
            reason: "the cec phase exited with status 1".to_string(),
            diagnostics: vec![
                converted[0].clone(),
                converted[1].clone(),
                printed(Phase::Cec, 1, ""),
            ],
        }
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let report = AbcOracle::new(
        stubs.comparer("abc", None, EQUIVALENT, 1),
        stubs.converter(None, 0, 0, true),
    )
    .check(demorgan);
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, diagnostics } if reason == "the cec phase exited with status 1" && diagnostics.len() == 3 && diagnostics[2].stdout_tail == EQUIVALENT),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);

    let signalled = stubs.executable("abc", "kill -TERM $$");
    let report = AbcOracle::new(&signalled, stubs.converter(None, 0, 0, true)).check(demorgan);
    assert!(
        matches!(&report.outcome, AbcOutcome::Failed { reason, diagnostics } if reason == "the cec phase was terminated by a signal" && diagnostics.len() == 3 && diagnostics[2].exit_code.is_none()),
        "{:?}",
        report.outcome
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn a_process_that_cannot_be_started_fails_with_one_empty_diagnostic() {
    let stubs = Stubs::new("unlaunchable");
    let demorgan = corpus::get("demorgan").expect("fixture");
    let unlaunchable =
        |name: &str| stubs.script(name, "#!/nonexistent/formal-lec-harness/interpreter\n");
    let failed_to_start =
        |report: &AbcReport, program: &Path, phase: &str, diagnostics: &[Diagnostics]| {
            let AbcOutcome::Failed {
                reason,
                diagnostics: recorded,
            } = &report.outcome
            else {
                panic!("expected a failure, got {:?}", report.outcome);
            };
            let launched = format!(
                "could not run {} for the {phase} phase: ",
                program.display()
            );
            assert!(
                reason.starts_with(&launched) && reason.len() > launched.len(),
                "{reason}"
            );
            assert_eq!(recorded.as_slice(), diagnostics);
            assert_eq!(report.agreement, Agreement::Undetermined);
        };

    let abc = stubs.comparer("abc", None, EQUIVALENT, 0);
    let yosys = unlaunchable("yosys");
    failed_to_start(
        &AbcOracle::new(&abc, &yosys).check(demorgan),
        &yosys,
        "gold conversion",
        &[unstarted(Phase::ConvertGold)],
    );

    let yosys = stubs.converter(None, 0, 0, true);
    let abc = unlaunchable("abc");
    failed_to_start(
        &AbcOracle::new(&abc, &yosys).check(demorgan),
        &abc,
        "cec",
        &[
            printed(Phase::ConvertGold, 0, ""),
            printed(Phase::ConvertGate, 0, ""),
            unstarted(Phase::Cec),
        ],
    );
}

#[cfg(unix)]
#[test]
fn a_timed_out_process_is_unknown_under_a_seconds_bound() {
    let stubs = Stubs::new("timeout");
    let limits = AbcLimits {
        timeout: Duration::from_secs(1),
    };
    let mux = corpus::get("mux4").expect("fixture");

    let hanging_converter = stubs.executable("yosys", "exec sleep 30");
    let abc = stubs.comparer("abc", None, EQUIVALENT, 0);
    let started = Instant::now();
    let report = AbcOracle::new(&abc, &hanging_converter)
        .with_limits(limits)
        .check(mux);
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the hung converter was not killed"
    );
    let AbcOutcome::Unknown {
        bound,
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected an unknown outcome, got {:?}", report.outcome);
    };
    assert_eq!(*bound, Bound::Seconds { seconds: 1 });
    assert!(reason.contains("gold conversion phase"), "{reason}");
    assert_eq!(diagnostics.len(), 1);
    assert!(diagnostics[0].timed_out);
    assert_eq!(report.agreement, Agreement::Undetermined);

    let yosys = stubs.converter(None, 0, 0, true);
    let hanging_abc = stubs.executable("abc", "exec sleep 30");
    let started = Instant::now();
    let report = AbcOracle::new(&hanging_abc, &yosys)
        .with_limits(limits)
        .check(mux);
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the hung comparison was not killed"
    );
    let AbcOutcome::Unknown {
        bound,
        reason,
        diagnostics,
    } = &report.outcome
    else {
        panic!("expected an unknown outcome, got {:?}", report.outcome);
    };
    assert_eq!(*bound, Bound::Seconds { seconds: 1 });
    assert!(reason.contains("cec phase"), "{reason}");
    assert_eq!(diagnostics.len(), 3);
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostics| diagnostics.timed_out)
            .collect::<Vec<_>>(),
        [false, false, true]
    );
    assert_eq!(report.agreement, Agreement::Undetermined);
}

#[cfg(unix)]
#[test]
fn the_runner_converts_each_declared_top_and_compares_the_networks() {
    let stubs = Stubs::new("recording");
    let record = stubs.dir.join("invocations.txt");
    let yosys = stubs.converter(Some(&record), 0, 0, true);
    let abc = stubs.comparer("abc", Some(&record), EQUIVALENT, 0);
    let adder = corpus::get("adder8").expect("fixture");
    let report = AbcOracle::new(&abc, &yosys).check(adder);
    assert!(
        matches!(report.outcome, AbcOutcome::Equivalent { .. }),
        "{report:?}"
    );
    let recorded = std::fs::read_to_string(&record).expect("recorded invocation");
    let mut lines = recorded.lines();

    let invocation = lines.next().expect("invocation line");
    let (directory, arguments) = invocation.split_once(" :: ").expect("pwd and arguments");
    assert_eq!(arguments, "-s gold.ys");
    assert!(!directory.is_empty());
    assert!(Path::new(directory) != std::env::temp_dir());
    let script = |lines: &mut std::str::Lines<'_>, module: &str| {
        let mut text = String::from("\n");
        let mut followed = false;
        for line in lines.by_ref() {
            if line.starts_with(module) {
                followed = true;
                break;
            }
            text.push_str(line);
            text.push('\n');
        }
        assert!(followed, "the script is not followed by {module}");
        text
    };
    let gold_script = script(&mut lines, "module adder8_ripple (");
    for command in [
        "read_verilog gold.v",
        "hierarchy -top adder8_ripple",
        "flatten",
        "synth -noabc",
        "write_blif gold.blif",
    ] {
        assert!(
            gold_script.contains(&format!("\n{command}\n")),
            "missing {command:?} in\n{gold_script}"
        );
    }
    assert!(!gold_script.contains("adder8_cla"));
    assert!(recorded.contains(adder.gold.source));
    assert!(recorded.contains(adder.gate.source));

    let invocation = lines
        .by_ref()
        .find(|line| line.ends_with(" :: -s gate.ys"))
        .expect("gate invocation");
    assert!(invocation.starts_with(&format!("{directory} :: ")));
    let gate_script = script(&mut lines, "module adder8_cla (");
    for command in [
        "read_verilog gate.v",
        "hierarchy -top adder8_cla",
        "flatten",
        "synth -noabc",
        "write_blif gate.blif",
    ] {
        assert!(
            gate_script.contains(&format!("\n{command}\n")),
            "missing {command:?} in\n{gate_script}"
        );
    }
    assert!(!gate_script.contains("adder8_ripple"));

    let invocation = lines
        .by_ref()
        .find(|line| line.contains(" :: "))
        .expect("comparison invocation");
    assert_eq!(
        invocation,
        format!("{directory} :: -s -c cec gold.blif gate.blif")
    );
    assert_eq!(lines.next(), Some("has gold.blif"));
    assert_eq!(lines.next(), Some("has gate.blif"));
    assert!(
        !Path::new(directory).exists(),
        "the run directory is removed afterwards"
    );
}

fn counterexample() -> Counterexample {
    Counterexample {
        inputs: logic::signals(&[("a", "1'b0"), ("b", "1'b0"), ("cin", "1'b0")]).expect("inputs"),
        gold_outputs: logic::signals(&[("sum", "1'b0"), ("cout", "1'b0")]).expect("gold"),
        gate_outputs: logic::signals(&[("sum", "1'b0"), ("cout", "1'b1")]).expect("gate"),
        differing_outputs: vec!["cout".to_string()],
    }
}

#[test]
fn the_abc_report_round_trips_and_bounds_diagnostics() {
    let diagnostics = Diagnostics {
        phase: Phase::Cec,
        exit_code: Some(0),
        timed_out: false,
        stdout_bytes: 4096,
        stderr_bytes: 0,
        truncated: true,
        stdout_tail: "tail".to_string(),
        stderr_tail: String::new(),
    };
    let converted = Diagnostics {
        phase: Phase::ConvertGold,
        exit_code: Some(0),
        timed_out: false,
        stdout_bytes: 8192,
        stderr_bytes: 0,
        truncated: true,
        stdout_tail: "gold".to_string(),
        stderr_tail: String::new(),
    };
    let reports = [
        AbcReport {
            fixture: "adder8".to_string(),
            program: "abc".to_string(),
            converter: "yosys".to_string(),
            expected: Expectation::Equivalent,
            outcome: AbcOutcome::Equivalent {
                diagnostics: vec![converted.clone(), diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        AbcReport {
            fixture: "carry_polarity".to_string(),
            program: "yosys-abc".to_string(),
            converter: "yosys".to_string(),
            expected: Expectation::NonEquivalent,
            outcome: AbcOutcome::Mismatch {
                counterexample: counterexample(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        AbcReport {
            fixture: "mux4".to_string(),
            program: "abc".to_string(),
            converter: "yosys".to_string(),
            expected: Expectation::Equivalent,
            outcome: AbcOutcome::Unknown {
                bound: Bound::Seconds { seconds: 120 },
                reason: "time limit".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        AbcReport {
            fixture: "demorgan".to_string(),
            program: "abc".to_string(),
            converter: "yosys".to_string(),
            expected: Expectation::Equivalent,
            outcome: AbcOutcome::Failed {
                reason: "no recognizable verdict".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        AbcReport {
            fixture: "shift_tap".to_string(),
            program: "abc".to_string(),
            converter: "yosys".to_string(),
            expected: Expectation::NonEquivalent,
            outcome: AbcOutcome::Skipped {
                reason: "not an executable file: abc".to_string(),
            },
            agreement: Agreement::Undetermined,
        },
    ];
    for report in &reports {
        let text = serde_json::to_string_pretty(report).expect("serialize");
        let parsed: AbcReport = serde_json::from_str(&text).expect("deserialize");
        assert_eq!(&parsed, report);
    }
    let text = serde_json::to_string(&reports[0]).unwrap();
    assert!(text.contains(r#""converter":"yosys""#));
    assert!(text.contains(r#""outcome":"equivalent""#));
    assert!(text.contains(r#""phase":"convert_gold""#));
    assert!(text.contains(r#""agreement":"agrees""#));
    assert_eq!(
        serde_json::to_string(&reports[4].outcome).unwrap(),
        r#"{"outcome":"skipped","reason":"not an executable file: abc"}"#
    );
}

#[test]
fn with_abc_and_yosys_present_every_fixture_agrees_with_the_independent_evaluator() {
    let oracle = match AbcOracle::discover() {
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
        let classification = check::classify(pair, &Limits::default()).expect("classification");
        assert!(
            matches!(classification, Verdict::Equivalent)
                == (pair.expected == Expectation::Equivalent),
            "{}",
            pair.name
        );
        assert_eq!(report.agreement, Agreement::Agrees, "{}", pair.name);
        match (&classification, &report.outcome) {
            (Verdict::Equivalent, AbcOutcome::Equivalent { diagnostics }) => {
                assert_eq!(diagnostics.len(), 3, "{}", pair.name);
            }
            (
                Verdict::NonEquivalent { .. },
                AbcOutcome::Mismatch {
                    counterexample,
                    diagnostics,
                },
            ) => {
                assert!(
                    !counterexample.differing_outputs.is_empty(),
                    "{}",
                    pair.name
                );
                assert_eq!(diagnostics.len(), 3, "{}", pair.name);
            }
            _ => panic!(
                "{} disagrees with the evaluator: {:?}",
                pair.name, report.outcome
            ),
        }
    }
}
