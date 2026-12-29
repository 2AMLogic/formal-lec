//! The checker against the Yosys and ABC oracles on mapped netlists.
//!
//! With the tools installed, the live tests compare every fixture of
//! `formal-lec/fixtures/lec/` and more than a hundred seeded mutants, and
//! require the two tools to agree. Without them those tests skip. The other
//! tests run a stand-in `yosys` that prints canned logs, so every outcome of
//! the adapter and every class of the check are covered without the tools.

use formal_lec::lec::{Constraints, Endpoint, EndpointKind, Report, Witness};
use formal_lec_harness::lec::{self, Class, LecOptions, LecReport, OracleVerdict, WitnessReplay};
use formal_lec_harness::mapped::{fixtures, MappedPair, Side};
use formal_lec_harness::oracle::{
    AbcOracle, AbcOutcome, Discovery, EvalReplay, MappedOutcome, OracleLimits, ProofMethod,
    YosysOracle,
};
use formal_lec_harness::verdict::Bound;

#[cfg(unix)]
mod support;

#[cfg(unix)]
use support::StubDir;

#[cfg(unix)]
#[path = "support/yosys_log.rs"]
mod yosys_log;

#[cfg(unix)]
use yosys_log::{model_found, under_banner, VERSION};

/// The log of a `yosys` run that proves every `$equiv` cell.
#[cfg(unix)]
const PROVEN: &str = "\
7. Executing EQUIV_STATUS pass.
Found 18 $equiv cells in equiv:
  Of those cells 18 are proven and 0 are unproven.
  Equivalence successfully proven!
";

/// The log of a `yosys` run that leaves cells unproven.
#[cfg(unix)]
const UNPROVEN: &str = "\
7. Executing EQUIV_STATUS pass.
Found 18 $equiv cells in equiv:
  Of those cells 12 are proven and 6 are unproven.
Found a total of 6 unproven $equiv cells.
";

/// The model Yosys finds for the faulty adder: on these inputs `sum`
/// differs, and the evaluator confirms it.
#[cfg(unix)]
const ADDER_MODEL: &[(&str, &str)] = &[
    ("in_a", "10001100"),
    ("in_b", "01101010"),
    ("in_cin", "1"),
    ("trigger", "1"),
];

/// A `yosys` stand-in that answers by the script it is given. `prove` and
/// `witness` are the logs of those phases, and `record`, when named, is a
/// file that receives the name of every script. An `eval` script is
/// answered with one `Eval result` per `-show` of the script: its value is
/// looked up by signal in `gold` or `gate`, a signal and its digits per
/// line, according to the side, and is `1'0` for a signal not named.
#[cfg(unix)]
fn stub(
    stubs: &StubDir,
    name: &str,
    prove: &str,
    witness: &str,
    gold: &str,
    gate: &str,
    record: Option<&str>,
) -> YosysOracle {
    let values = |side: &str, text: &str| stubs.raw(&format!("{name}-{side}"), text);
    let (gold, gate) = (values("gold", gold), values("gate", gate));
    let script = format!(
        "script=\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-s\" ]; then shift; script=\"$1\"; fi\n  shift\ndone\n\
         if [ -n '{record}' ]; then printf '%s\\n' \"$script\" >> '{record}'; fi\n\
         case \"$script\" in\n  \
         *prove.ys) cat <<'FORMAL_LEC_STUB_LOG'\n{prove}\nFORMAL_LEC_STUB_LOG\n  exit 0 ;;\n  \
         *witness.ys) cat <<'FORMAL_LEC_STUB_LOG'\n{witness}\nFORMAL_LEC_STUB_LOG\n  exit 0 ;;\n  \
         *replay_gold.ys) values='{gold}' ;;\n  \
         *replay_gate.ys) values='{gate}' ;;\n  \
         *) echo 'no such script' >&2; exit 1 ;;\nesac\n\
         for show in $(grep -o ' -show \\\\[^ ]*' \"$script\" | sed 's/.*\\\\//'); do\n  \
           value=$(grep \"^$show \" \"$values\" | awk '{{print $2}}')\n  \
           [ -n \"$value\" ] || value=\"1'0\"\n  \
           printf 'Eval result: \\\\%s = %s.\\n' \"$show\" \"$value\"\ndone\nexit 0\n",
        prove = under_banner(VERSION, prove).trim_end(),
        witness = under_banner(VERSION, witness).trim_end(),
        record = record.unwrap_or(""),
        gold = gold.display(),
        gate = gate.display()
    );
    YosysOracle::new(stubs.shell("yosys", &script))
}

fn options() -> LecOptions {
    LecOptions::default()
}

fn live_yosys() -> Option<YosysOracle> {
    match YosysOracle::discover() {
        Discovery::Found(oracle) => Some(oracle),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            None
        }
    }
}

fn live_abc() -> Option<AbcOracle> {
    match AbcOracle::discover() {
        Discovery::Found(oracle) => Some(oracle),
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            None
        }
    }
}

fn print(report: &LecReport) {
    for entry in &report.entries {
        if entry.class != Class::Agree || entry.mutation.is_none() {
            eprintln!(
                "{}: {} ({}) {:?}",
                entry.identity(),
                entry.class.name(),
                entry.reason,
                entry.oracle_verdict
            );
        }
    }
    eprintln!("mutants: {:?}", report.mutants);
    eprintln!("failures: {:?}", report.failures());
}

#[test]
fn with_yosys_present_every_fixture_agrees_with_the_oracle() {
    let Some(yosys) = live_yosys() else {
        return;
    };
    let report = lec::check(
        &fixtures(),
        Some(&yosys),
        None,
        &LecOptions::default(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert!(report
        .yosys_version
        .as_deref()
        .is_some_and(|version| version.starts_with("Yosys ")));
    assert_eq!(report.entries.len(), 7);
    for entry in &report.entries {
        assert_eq!(entry.class, Class::Agree, "{}", entry.identity());
        assert!(entry
            .oracle
            .as_ref()
            .is_some_and(|oracle| oracle.version.is_some()));
        match entry.checker.as_ref().expect("a verdict") {
            Report::Equivalent { .. } => assert!(
                matches!(entry.oracle_verdict, Some(OracleVerdict::Equivalent { .. })),
                "{}",
                entry.identity()
            ),
            Report::NonEquivalent { .. } => {
                assert!(
                    matches!(
                        entry.oracle_verdict,
                        Some(OracleVerdict::NonEquivalent { .. })
                    ),
                    "{}",
                    entry.identity()
                );
                assert_eq!(
                    entry.witness_replay,
                    Some(WitnessReplay::Confirmed),
                    "{}",
                    entry.identity()
                );
            }
            Report::Unknown { .. } => panic!("{} gives no verdict", entry.identity()),
        }
    }
    let rotator = report
        .entries
        .iter()
        .find(|entry| entry.fixture == "rotator")
        .expect("the rotator");
    assert_eq!(
        rotator.oracle_verdict,
        Some(OracleVerdict::Equivalent {
            method: ProofMethod::Sat,
            basis: "sat found no model of the miter".to_owned()
        }),
        "the equiv passes leave the rotator unproven and the miter proves it"
    );
    let counter_bug = report
        .entries
        .iter()
        .find(|entry| entry.fixture == "counter_bug")
        .expect("the counter");
    assert!(
        matches!(
            &counter_bug.oracle.as_ref().expect("the oracle ran").outcome,
            MappedOutcome::Unknown {
                bound: Bound::Steps { steps },
                ..
            } if *steps == OracleLimits::default().induction_steps
        ),
        "{:?}",
        counter_bug.oracle
    );
    assert!(report.passed, "{:?}", report.failures());
}

#[test]
fn with_yosys_present_seeded_mutants_agree_with_the_oracle() {
    let Some(yosys) = live_yosys() else {
        return;
    };
    let report = lec::check(
        &fixtures(),
        Some(&yosys),
        None,
        &LecOptions {
            mutants: 16,
            ..LecOptions::default()
        },
        &lec::formal_lec_checker,
    );
    print(&report);
    let counts = report.mutants;
    assert!(counts.total >= 100, "{counts:?}");
    assert!(
        counts.decisive > 0,
        "the oracle is inconclusive on every mutant: {counts:?}"
    );
    assert!(
        counts.equivalent > 0,
        "no mutant is equivalent to its original"
    );
    assert_eq!((counts.disagree, counts.tool_failure), (0, 0), "{counts:?}");
    let fixtures_with_mutants = report
        .entries
        .iter()
        .filter(|entry| entry.mutation.is_some())
        .map(|entry| entry.fixture.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    assert!(fixtures_with_mutants.len() >= 3);
    for entry in report
        .entries
        .iter()
        .filter(|entry| entry.mutation.is_some())
    {
        assert_eq!(entry.class, Class::Agree, "{}", entry.identity());
        let mutation = entry.mutation.as_ref().expect("a mutant");
        assert!(mutation.seed < 16 && !mutation.instance.is_empty());
        assert!(
            matches!(
                entry.oracle_verdict,
                Some(OracleVerdict::Equivalent { .. }) | Some(OracleVerdict::NonEquivalent { .. })
            ),
            "{}",
            entry.identity()
        );
    }
    assert!(report.passed, "{:?}", report.failures());
    let json = report.to_json_string();
    let back: LecReport = serde_json::from_str(&json).expect("the report reads back");
    assert_eq!(back, report);
    assert!(json.contains("\"seed\":"));
}

#[test]
fn with_abc_present_combinational_pairs_agree_with_cec() {
    let Some(abc) = live_abc() else {
        return;
    };
    let report = lec::check(
        &fixtures(),
        live_yosys().as_ref(),
        Some(&abc),
        &LecOptions::default(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert!(
        report
            .abc_version
            .as_deref()
            .is_some_and(|version| version.starts_with("UC Berkeley, ABC")),
        "{:?}",
        report.abc_version
    );
    let mut compared = 0;
    for entry in &report.entries {
        let Some(abc) = entry.abc.as_ref() else {
            assert!(entry.fixture.starts_with("counter"), "{}", entry.identity());
            continue;
        };
        let equivalent = matches!(entry.checker, Some(Report::Equivalent { .. }));
        assert!(
            matches!(
                (&abc.outcome, equivalent),
                (AbcOutcome::Equivalent { .. }, true) | (AbcOutcome::Mismatch { .. }, false)
            ),
            "{}: {:?}",
            entry.identity(),
            abc.outcome
        );
        compared += 1;
    }
    assert_eq!(compared, 5, "the two counter pairs are sequential");
}

#[cfg(unix)]
#[test]
fn a_reported_proof_agrees_with_the_checker_without_a_witness_search() {
    let stubs = StubDir::new("lec-proven");
    let record = stubs.dir().join("record");
    let yosys = stub(
        &stubs,
        "proven",
        PROVEN,
        "",
        "",
        "",
        Some(&record.display().to_string()),
    );
    let pairs: Vec<MappedPair> = fixtures()[..2].to_vec();
    let report = lec::check(
        &pairs,
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert!(
        !report.passed,
        "the stand-in proves the faulty adder equivalent"
    );
    let recorded = std::fs::read_to_string(&record).expect("the record");
    assert_eq!(recorded.matches("prove.ys").count(), 2);
    assert!(
        !recorded.contains("witness.ys"),
        "a proof needs no witness search"
    );
    assert_eq!(
        recorded.matches("replay_gold.ys").count(),
        1,
        "only the faulty adder has a witness"
    );
    let adder8 = &report.entries[0];
    assert_eq!(adder8.class, Class::Agree);
    assert_eq!(adder8.witness_replay, None);
    assert_eq!(
        adder8.oracle_verdict,
        Some(OracleVerdict::Equivalent {
            method: ProofMethod::Equiv,
            basis: "equiv_make, equiv_simple and equiv_induct proved every $equiv cell".to_owned()
        })
    );
    assert_eq!(
        adder8
            .oracle
            .as_ref()
            .expect("the oracle")
            .version
            .as_deref(),
        Some(VERSION)
    );
    // The stand-in echoes `1'0` on both sides: the checker's witness of the
    // faulty adder is refuted, and the proof stands against the checker.
    assert_eq!(report.entries[1].class, Class::Disagree);
    assert!(matches!(
        report.entries[1].witness_replay,
        Some(WitnessReplay::Refuted { .. })
    ));
}

#[cfg(unix)]
#[test]
fn a_sat_witness_is_replayed_through_the_evaluator_before_it_counts() {
    let stubs = StubDir::new("lec-witness");
    let model = model_found(ADDER_MODEL);
    let yosys = stub(
        &stubs,
        "witness",
        UNPROVEN,
        &model,
        "sum 8'00110000\n",
        "sum 8'01110000\n",
        None,
    );
    let report = lec::check(
        &fixtures()[..2],
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    let faulty = &report.entries[1];
    assert_eq!(faulty.fixture, "adder8_bug");
    assert_eq!(faulty.class, Class::Agree);
    assert_eq!(
        faulty.oracle_verdict,
        Some(OracleVerdict::NonEquivalent {
            basis: "a SAT model of the miter replayed with differing outputs".to_owned()
        })
    );
    assert_eq!(faulty.witness_replay, Some(WitnessReplay::Confirmed));
    let MappedOutcome::Mismatch {
        counterexample,
        diagnostics,
    } = &faulty.oracle.as_ref().expect("the oracle ran").outcome
    else {
        panic!("{:?}", faulty.oracle);
    };
    assert_eq!(counterexample.inputs["a"].to_string(), "8'b10001100");
    assert_eq!(counterexample.differing_outputs, ["cout", "sum"]);
    assert_eq!(diagnostics.len(), 2, "the proof and the witness search");
    let Some(EvalReplay::Evaluated { diagnostics, .. }) = &faulty.oracle.as_ref().unwrap().replay
    else {
        panic!("{:?}", faulty.oracle);
    };
    assert_eq!(diagnostics.len(), 2, "one replay per side");
    // The same model is no mismatch for the good adder: the evaluator
    // finds both sides agreeing, so the witness does not count.
    assert_eq!(report.entries[0].class, Class::ToolFailure);
}

#[cfg(unix)]
#[test]
fn a_refuted_witness_is_a_disagreement_whatever_the_oracle_found() {
    let stubs = StubDir::new("lec-refuted");
    let yosys = stub(
        &stubs,
        "refuted",
        UNPROVEN,
        &model_found(ADDER_MODEL),
        "sum 8'00110000\n",
        "sum 8'00110000\n",
        None,
    );
    let report = lec::check(
        &fixtures()[1..2],
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert_eq!(report.entries[0].class, Class::Disagree);
}

#[cfg(unix)]
#[test]
fn a_sat_witness_that_does_not_differ_is_a_tool_failure() {
    let stubs = StubDir::new("lec-same-witness");
    // All zero is no mismatch for the faulty adder.
    let model = model_found(&[
        ("in_a", "00000000"),
        ("in_b", "00000000"),
        ("in_cin", "0"),
        ("trigger", "1"),
    ]);
    let yosys = stub(&stubs, "same", UNPROVEN, &model, "", "", None);
    let report = lec::check(
        &fixtures()[1..2],
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    let entry = &report.entries[0];
    assert_eq!(entry.class, Class::ToolFailure);
    assert!(matches!(
        entry.oracle.as_ref().expect("the oracle ran").outcome,
        MappedOutcome::Failed { ref reason, .. } if reason.contains("does not produce a differing output")
    ));
    assert!(report.failures()[0].starts_with("adder8_bug: tool failure"));
}

/// A checker report for the faulty counter that differs at the next state
/// of `count_reg_2` from the state 0001: the reference computes `t2` as 0
/// and the faulty netlist 1.
#[cfg(unix)]
fn state_witness() -> Report {
    Report::NonEquivalent {
        endpoints: 14,
        differing: 1,
        truncated: false,
        witnesses: vec![Witness {
            endpoint: Endpoint {
                kind: EndpointKind::NextState,
                name: "count_reg_2".to_owned(),
            },
            inputs: [
                ("en".to_owned(), "1'b1".to_owned()),
                ("rst_n".to_owned(), "1'b1".to_owned()),
                ("clk".to_owned(), "1'b0".to_owned()),
            ]
            .into_iter()
            .collect(),
            state: [
                ("count_reg_0".to_owned(), "1'b1".to_owned()),
                ("count_reg_1".to_owned(), "1'b0".to_owned()),
                ("count_reg_2".to_owned(), "1'b0".to_owned()),
                ("count_reg_3".to_owned(), "1'b0".to_owned()),
            ]
            .into_iter()
            .collect(),
            gate_state: Default::default(),
            gate_endpoint: None,
            black_boxes: Default::default(),
            gold: "1'b0".to_owned(),
            gate: "1'b1".to_owned(),
        }],
        registers: Default::default(),
        constraints: Constraints::default(),
    }
}

#[cfg(unix)]
fn with_state_witness(
    _parsed: &formal_lec_harness::mapped::Parsed,
    _pair: &MappedPair,
    _limits: &formal_lec::lec::Limits,
) -> Report {
    state_witness()
}

#[cfg(unix)]
#[test]
fn a_confirmed_witness_against_a_proof_is_a_documented_scope_difference() {
    let stubs = StubDir::new("lec-scope");
    let confirm = stub(
        &stubs,
        "confirm",
        PROVEN,
        "",
        "count_reg_2.D 1'0\n",
        "count_reg_2.D 1'1\n",
        None,
    );
    let report = lec::check(
        &fixtures()[6..7],
        Some(&confirm),
        None,
        &options(),
        &with_state_witness,
    );
    print(&report);
    let entry = &report.entries[0];
    assert_eq!(entry.class, Class::ScopeDifference);
    assert_eq!(entry.witness_replay, Some(WitnessReplay::Confirmed));
    assert!(entry.reason.contains("eval confirms"));
    assert!(
        !report.passed,
        "a fixture must get a decisive oracle verdict"
    );
    assert!(report.failures()[0].starts_with("counter_bug: scope difference"));
    // The same proof with `eval` reading the same `D` on both sides: the
    // checker's witness does not hold in Yosys, which is a disagreement.
    let stubs = StubDir::new("lec-scope-refuted");
    let refute = stub(
        &stubs,
        "refute",
        PROVEN,
        "",
        "count_reg_2.D 1'0\n",
        "count_reg_2.D 1'0\n",
        None,
    );
    let report = lec::check(
        &fixtures()[6..7],
        Some(&refute),
        None,
        &options(),
        &with_state_witness,
    );
    let entry = &report.entries[0];
    assert_eq!(entry.class, Class::Disagree);
    assert!(!report.passed);
    // A witness the evaluator cannot replay is a disagreement of its own,
    // before any oracle runs: the values above, at the state 0000.
    let stubs = StubDir::new("lec-scope-bogus");
    let oracle = stub(&stubs, "bogus", PROVEN, "", "", "", None);
    let report = lec::check(
        &fixtures()[6..7],
        Some(&oracle),
        None,
        &options(),
        &|parsed, pair, limits| {
            let _ = (pair, limits);
            let Report::NonEquivalent {
                endpoints,
                differing,
                truncated,
                registers,
                constraints,
                mut witnesses,
            } = state_witness()
            else {
                unreachable!()
            };
            witnesses[0]
                .state
                .insert("count_reg_0".to_owned(), "1'b0".to_owned());
            let _ = parsed;
            Report::NonEquivalent {
                endpoints,
                differing,
                truncated,
                witnesses,
                registers,
                constraints,
            }
        },
    );
    let entry = &report.entries[0];
    assert_eq!(entry.class, Class::Disagree);
    assert!(
        entry.oracle.is_none(),
        "no oracle runs for a witness that does not replay"
    );
    assert!(entry.reason.contains("does not replay"));
}

#[cfg(unix)]
#[test]
fn an_unrecognized_proof_log_is_a_tool_failure_and_never_agreement() {
    let stubs = StubDir::new("lec-unrecognized");
    let yosys = stub(
        &stubs,
        "unrecognized",
        "Found 5 $equiv cells in equiv:\n",
        "",
        "",
        "",
        None,
    );
    let report = lec::check(
        &fixtures()[..1],
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    let entry = &report.entries[0];
    assert_eq!(entry.class, Class::ToolFailure);
    assert_eq!(entry.oracle_verdict, Some(OracleVerdict::Undetermined));
    assert!(report.failures()[0].starts_with("adder8: tool failure"));
    assert!(matches!(
        entry.oracle.as_ref().expect("the oracle ran").outcome,
        MappedOutcome::Failed { ref reason, .. } if reason.contains("no equiv_status summary")
    ));
}

#[cfg(unix)]
#[test]
fn a_mutant_that_ties_two_drivers_is_checker_unknown_and_runs_no_oracle() {
    let stubs = StubDir::new("lec-unknown");
    let record = stubs.dir().join("record");
    let yosys = stub(
        &stubs,
        "unknown",
        PROVEN,
        "",
        "",
        "",
        Some(&record.display().to_string()),
    );
    // The select4 gate with its select tied to the output of a NAND.
    let select4 = &fixtures()[4];
    let tied = MappedPair {
        name: "select4_tied".to_owned(),
        gold: select4.gold.clone(),
        gate: Side {
            source: select4.gate.source.replace(
                "nd2 u_mb0 (.A1(b[0]), .A2(s), .ZN(nb[0]));",
                "nd2 u_mb0 (.A1(b[0]), .A2(nb[1]), .ZN(s));",
            ),
            ..select4.gate.clone()
        },
    };
    assert_ne!(tied.gate.source, select4.gate.source);
    let report = lec::check(
        std::slice::from_ref(&tied),
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    let entry = &report.entries[0];
    assert_eq!(entry.class, Class::CheckerUnknown);
    assert!(
        entry.reason.contains("MultipleDrivers `s`"),
        "{}",
        entry.reason
    );
    assert!(entry.oracle.is_none());
    assert!(!record.exists(), "no process ran");
    assert!(report.failures()[0].starts_with("select4_tied: checker unknown"));
}

#[test]
fn without_an_oracle_every_verdict_is_a_tool_failure() {
    let report = lec::check(
        &fixtures(),
        None,
        None,
        &LecOptions {
            mutants: 2,
            ..LecOptions::default()
        },
        &lec::formal_lec_checker,
    );
    assert!(!report.passed);
    assert_eq!(report.entries.len(), 7 + 14);
    assert!(report.entries.iter().all(|entry| {
        entry.class == Class::ToolFailure && entry.reason == "no Yosys oracle was given"
    }));
    assert_eq!(report.mutants.total, 14);
    assert!(report
        .failures()
        .iter()
        .any(|failure| failure.contains("inconclusive on every")));
    assert!(
        report
            .failures()
            .iter()
            .filter(|failure| failure.contains("tool failure"))
            .count()
            == 21
    );
}

/// A stand-in that tells the faulty adder from the good one by its netlist
/// and acts as Yosys does on each: a proof for the good adder and, for the
/// faulty one, a model of the miter whose witness it also echoes on both
/// sides.
#[cfg(unix)]
fn yosys_like(stubs: &StubDir) -> YosysOracle {
    let script = format!(
        "script=\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-s\" ]; then shift; script=\"$1\"; fi\n  shift\ndone\n\
         if grep -q 'u_t5 (.A1(p\\[5\\]), .A2(c\\[4\\])' gate.v; then faulty=1; else faulty=0; fi\n\
         case \"$script\" in\n  \
         *prove.ys)\n    if [ \"$faulty\" = 1 ]; then cat <<'FORMAL_LEC_STUB_LOG'\n{}\nFORMAL_LEC_STUB_LOG\n    \
           else cat <<'FORMAL_LEC_STUB_LOG'\n{}\nFORMAL_LEC_STUB_LOG\n    fi\n    exit 0 ;;\n  \
         *witness.ys) cat <<'FORMAL_LEC_STUB_LOG'\n{}\nFORMAL_LEC_STUB_LOG\n    exit 0 ;;\n  \
         *replay_gold.ys) echo \"Eval result: \\\\sum = 8'00110000.\"; exit 0 ;;\n  \
         *replay_gate.ys) echo \"Eval result: \\\\sum = 8'01110000.\"; exit 0 ;;\nesac\n",
        under_banner(VERSION, UNPROVEN).trim_end(),
        under_banner(VERSION, PROVEN).trim_end(),
        model_found(&[
            ("in_a", "00000000"),
            ("in_b", "00101111"),
            ("in_cin", "1"),
            ("trigger", "1"),
        ])
        .trim_end()
    );
    YosysOracle::new(stubs.shell("yosys", &script))
}

#[cfg(unix)]
#[test]
fn a_checker_that_reports_the_wrong_verdict_fails_the_check_and_names_the_pair() {
    let stubs = StubDir::new("lec-negative");
    let yosys = yosys_like(&stubs);
    // The stand-in and the real checker agree on both adders.
    let report = lec::check(
        &fixtures()[..2],
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert!(report.passed, "{:?}", report.failures());
    assert_eq!(
        report.entries[1].witness_replay,
        Some(WitnessReplay::Confirmed)
    );
    // A checker that misses the fault of the adder.
    let blind = lec::check(
        &fixtures()[..2],
        Some(&yosys),
        None,
        &options(),
        &|parsed, pair, limits| match lec::formal_lec_checker(parsed, pair, limits) {
            Report::NonEquivalent { endpoints, .. } => Report::Equivalent {
                endpoints,
                registers: Default::default(),
                constraints: Constraints::default(),
            },
            report => report,
        },
    );
    print(&blind);
    assert!(!blind.passed);
    let failures = blind.failures();
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert!(
        failures[0].starts_with("adder8_bug: disagree"),
        "{failures:?}"
    );
    assert_eq!(blind.entries[0].class, Class::Agree);
    // A checker that reports a difference where there is none, with a
    // witness that does not replay.
    let hallucinated = lec::check(
        &fixtures()[..1],
        Some(&yosys),
        None,
        &options(),
        &|parsed, pair, limits| {
            let _ = (parsed, pair, limits);
            Report::NonEquivalent {
                endpoints: 2,
                differing: 1,
                truncated: false,
                witnesses: vec![Witness {
                    endpoint: Endpoint {
                        kind: EndpointKind::Output,
                        name: "sum".to_owned(),
                    },
                    inputs: [
                        ("a".to_owned(), "8'b00000001".to_owned()),
                        ("b".to_owned(), "8'b00000000".to_owned()),
                        ("cin".to_owned(), "1'b0".to_owned()),
                    ]
                    .into_iter()
                    .collect(),
                    state: [].into_iter().collect(),
                    gate_state: Default::default(),
                    gate_endpoint: None,
                    black_boxes: Default::default(),
                    gold: "8'b00000001".to_owned(),
                    gate: "8'b00000000".to_owned(),
                }],
                registers: Default::default(),
                constraints: Constraints::default(),
            }
        },
    );
    print(&hallucinated);
    assert!(!hallucinated.passed);
    assert!(hallucinated.failures()[0].starts_with("adder8: disagree"));
}

#[test]
fn with_yosys_present_an_open_state_output_replays_as_an_omitted_one() {
    let Some(yosys) = live_yosys() else {
        return;
    };
    // `.QN()` leaves the pin as open as omitting it does, so the witness of
    // either spelling is confirmed.
    let cells = r#"library (l) {
        cell (DFF) {
            ff (IQ, IQN) { next_state : "D"; clocked_on : "CK"; }
            pin (D) { direction : input; }
            pin (CK) { direction : input; clock : true; }
            pin (Q) { direction : output; function : "IQ"; }
            pin (QN) { direction : output; function : "IQN"; }
        }
        cell (AND2) {
            pin (A) { direction : input; } pin (B) { direction : input; }
            pin (Y) { direction : output; function : "A & B"; }
        }
        cell (OR2) {
            pin (A) { direction : input; } pin (B) { direction : input; }
            pin (Y) { direction : output; function : "A | B"; }
        }
    }"#;
    let pairs: Vec<MappedPair> = ["", ", .QN()"]
        .into_iter()
        .map(|open| {
            let side = |gate: &str| Side {
                module: "m".to_owned(),
                source: format!(
                    "module m (input d, input clk, output y);\n  wire q;\n  \
                     DFF r (.D(d), .CK(clk), .Q(q){open});\n  \
                     {gate} g (.A(q), .B(d), .Y(y));\nendmodule\n"
                ),
                liberty: cells.to_owned(),
            };
            MappedPair {
                name: format!("open{open}"),
                gold: side("AND2"),
                gate: side("OR2"),
            }
        })
        .collect();
    let report = lec::check(
        &pairs,
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert_eq!(report.entries.len(), 2);
    for entry in &report.entries {
        assert_eq!(entry.class, Class::Agree, "{}", entry.identity());
        assert_eq!(entry.witness_replay, Some(WitnessReplay::Confirmed));
    }
}

#[test]
fn with_yosys_present_concatenated_assignments_agree_with_the_oracle() {
    let Some(yosys) = live_yosys() else {
        return;
    };
    let side = |body: &str| Side {
        module: "m".to_owned(),
        source: format!(
            "module m (input [7:0] a, input [0:3] b, input c,\n  \
             output [3:0] y, output [0:3] z, output [4:0] w);\n{body}\nendmodule\n"
        ),
        liberty: "library (l) { cell (BUF) { pin (A) { direction : input; } \
                  pin (Y) { direction : output; function : \"A\"; } } }"
            .to_owned(),
    };
    // Nesting on both sides, both range directions, a right side that is
    // cut and one that is extended.
    let gold = side(
        "  assign { y[3:2], {z[0:1], y[1:0]} } = { c, a[7:6], {b[1:2], {1'b1, c}}, a[0] };\n  \
         assign { z[2:3], w } = ~{ b[0], {a[5:4]} };",
    );
    // The same function, one bit at a time.
    let bits = "  assign y[3] = a[6];\n  assign y[2] = b[1];\n  assign z[0] = b[2];\n  \
                assign z[1] = 1'b1;\n  assign y[1] = c;\n  assign y[0] = a[0];\n  \
                assign z[2] = 1'b1;\n  assign z[3] = 1'b1;\n  assign w[4] = 1'b1;\n  \
                assign w[3] = 1'b1;\n  assign w[2] = ~b[0];\n  assign w[1] = ~a[5];\n  \
                wire n;\n  assign n = ~a[4];\n  BUF u (.A(n), .Y(w[0]));";
    let pair = |name: &str, gate: &str| MappedPair {
        name: name.to_owned(),
        gold: gold.clone(),
        gate: side(gate),
    };
    let swapped = bits
        .replace("y[1] = c;", "y[1] = a[0];")
        .replace("y[0] = a[0];", "y[0] = c;");
    assert_ne!(swapped, bits);
    let report = lec::check(
        &[pair("concat", bits), pair("concat_swapped", &swapped)],
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert_eq!(report.entries.len(), 2);
    for entry in &report.entries {
        assert_eq!(entry.class, Class::Agree, "{}", entry.identity());
    }
    assert!(matches!(
        report.entries[0].checker,
        Some(Report::Equivalent { .. })
    ));
    assert!(matches!(
        report.entries[1].checker,
        Some(Report::NonEquivalent { .. })
    ));
    assert_eq!(
        report.entries[1].witness_replay,
        Some(WitnessReplay::Confirmed)
    );
    assert!(report.passed, "{:?}", report.failures());
}

const REGISTER_CELLS: &str = r#"library ( registers ) {
    cell ( DFF ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; }
        pin ( D ) { direction : input; } pin ( CK ) { direction : input; }
        pin ( Q ) { direction : output; function : "IQ"; }
        pin ( QN ) { direction : output; function : "IQN"; }
    }
    cell ( DFFP ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; }
        pin ( D ) { direction : input; } pin ( CK ) { direction : input; }
        pin ( Q ) { direction : output; function : "IQ"; }
        pin ( QN ) { direction : output; function : "!Q"; }
    }
    cell ( DFFR ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN"; }
        pin ( D ) { direction : input; } pin ( CK ) { direction : input; }
        pin ( RN ) { direction : input; }
        pin ( Q ) { direction : output; function : "IQ"; }
    }
    cell ( DFFS ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; preset : "!SN"; }
        pin ( D ) { direction : input; } pin ( CK ) { direction : input; }
        pin ( SN ) { direction : input; }
        pin ( QN ) { direction : output; function : "IQN"; }
    }
}"#;

/// The production check replays a witness at the paired register of the
/// netlist under test, in its own polarity.
#[test]
fn with_yosys_present_witnesses_of_renamed_and_complemented_pairs_replay() {
    let Some(yosys) = live_yosys() else { return };
    let side = |register: &str| Side {
        module: "m".to_owned(),
        source: format!(
            "module m (input d, input r, input clk, output q);\n  {register}\nendmodule\n"
        ),
        liberty: REGISTER_CELLS.to_owned(),
    };
    let pair = |name: &str, gold: &str, gate: &str| MappedPair {
        name: name.to_owned(),
        gold: side(gold),
        gate: side(gate),
    };
    let plain = "DFF _1_ (.D(d), .CK(clk), .Q(q));";
    let pairs = [
        pair("renamed", plain, "DFF _7_ (.D(1'b0), .CK(clk), .Q(q));"),
        pair("complemented", plain, "DFF _7_ (.D(d), .CK(clk), .QN(q));"),
        pair(
            "through_a_pin",
            plain,
            "DFFP _7_ (.D(d), .CK(clk), .QN(q));",
        ),
        // The clear of one side is the preset of the other.
        pair(
            "clear_to_preset",
            "DFFR _1_ (.D(d), .CK(clk), .RN(r), .Q(q));",
            "wire n; assign n = ~d; DFFS _7_ (.D(n), .CK(clk), .SN(1'b1), .QN(q));",
        ),
        // The netlist under test has no preset to read.
        pair(
            "clear_to_nothing",
            "DFFR _1_ (.D(d), .CK(clk), .RN(r), .Q(q));",
            "wire n; assign n = ~d; DFF _7_ (.D(n), .CK(clk), .QN(q));",
        ),
    ];
    let report = lec::check(
        &pairs,
        Some(&yosys),
        None,
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert_eq!(report.entries.len(), pairs.len());
    for entry in &report.entries {
        assert!(
            matches!(entry.checker, Some(Report::NonEquivalent { .. })),
            "{}",
            entry.identity()
        );
        assert_eq!(
            entry.witness_replay,
            Some(WitnessReplay::Confirmed),
            "{}: {}",
            entry.identity(),
            entry.reason
        );
        assert!(
            matches!(entry.class, Class::Agree | Class::ScopeDifference),
            "{}: {}",
            entry.identity(),
            entry.reason
        );
    }
}

/// Concatenations of expressions, replications and conditionals against the
/// same function one bitwise operator at a time, and against a mutant of one
/// bit, under Yosys and, when it is present, ABC `cec`.
#[test]
fn with_yosys_present_structural_expressions_agree_with_the_oracles() {
    let Some(yosys) = live_yosys() else {
        return;
    };
    let abc = live_abc();
    let side = |body: &str| Side {
        module: "m".to_owned(),
        source: format!(
            "module m (input s, input [1:0] b, input [2:0] v, input a,\n  \
             output [3:0] y, output [3:0] z, output [3:0] w);\n{body}\nendmodule\n"
        ),
        liberty: "library (l) { cell (BUF) { pin (A) { direction : input; } \
                  pin (Y) { direction : output; function : \"A\"; } } }"
            .to_owned(),
    };
    let gold = side(
        "  assign y = v ? ~a : b;\n  assign z = {2{s ^ a, b[0] ~^ b[1]}};\n  \
         assign w = {a & s, ~b, s ? a : b[1]};",
    );
    let bits = "  wire t, p, q;\n  assign t = v[2] | v[1] | v[0];\n  \
                assign y[3] = t;\n  assign y[2] = t;\n  assign y[1] = t | b[1];\n  \
                assign y[0] = t & ~a | ~t & b[0];\n  assign p = s & ~a | ~s & a;\n  \
                assign q = b[0] & b[1] | ~b[0] & ~b[1];\n  assign z[3] = p;\n  \
                assign z[2] = q;\n  assign z[1] = p;\n  assign z[0] = q;\n  \
                assign w[3] = a & s;\n  assign w[2] = ~b[1];\n  assign w[1] = ~b[0];\n  \
                assign w[0] = s & a | ~s & b[1];";
    let mutant = bits.replace("y[1] = t | b[1];", "y[1] = t | ~b[1];");
    assert_ne!(mutant, bits);
    let pair = |name: &str, gate: &str| MappedPair {
        name: name.to_owned(),
        gold: gold.clone(),
        gate: side(gate),
    };
    let report = lec::check(
        &[pair("structural", bits), pair("structural_mutant", &mutant)],
        Some(&yosys),
        abc.as_ref(),
        &options(),
        &lec::formal_lec_checker,
    );
    print(&report);
    assert_eq!(report.entries.len(), 2);
    for entry in &report.entries {
        assert_eq!(entry.class, Class::Agree, "{}", entry.identity());
        if abc.is_some() {
            let outcome = &entry.abc.as_ref().expect("ABC compares the pair").outcome;
            assert!(
                matches!(
                    (outcome, &entry.checker),
                    (
                        AbcOutcome::Equivalent { .. },
                        Some(Report::Equivalent { .. })
                    ) | (
                        AbcOutcome::Mismatch { .. },
                        Some(Report::NonEquivalent { .. })
                    )
                ),
                "{}: {outcome:?}",
                entry.identity()
            );
        }
    }
    assert!(matches!(
        report.entries[0].checker,
        Some(Report::Equivalent { .. })
    ));
    assert!(matches!(
        report.entries[1].checker,
        Some(Report::NonEquivalent { .. })
    ));
    assert_eq!(
        report.entries[1].witness_replay,
        Some(WitnessReplay::Confirmed)
    );
    assert!(report.passed, "{:?}", report.failures());
}
