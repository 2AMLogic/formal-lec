use formal_lec_harness::design::Expectation;
use formal_lec_harness::logic;
use formal_lec_harness::oracle::{Agreement, Diagnostics, OracleOutcome, OracleReport, Phase};
use formal_lec_harness::verdict::{Bound, Counterexample, Verdict};
use serde_json::json;

fn counterexample() -> Counterexample {
    Counterexample {
        inputs: logic::signals(&[("a", "8'b00000001"), ("b", "8'b00000000"), ("cin", "1'b0")])
            .expect("inputs"),
        gold_outputs: logic::signals(&[("sum", "8'b00000001"), ("cout", "1'b0")]).expect("gold"),
        gate_outputs: logic::signals(&[("sum", "8'b00000010"), ("cout", "1'b0")]).expect("gate"),
        differing_outputs: vec!["sum".to_string()],
    }
}

#[test]
fn verdict_json_round_trips_all_three_variants() {
    let non_equivalent = Verdict::NonEquivalent {
        counterexample: counterexample(),
    };
    let verdicts = [
        Verdict::Equivalent,
        non_equivalent.clone(),
        Verdict::Unknown {
            bound: Bound::Inputs { assignments: 8 },
            reason: "sample only".to_string(),
        },
        Verdict::Unknown {
            bound: Bound::Steps { steps: 4 },
            reason: "unproven cells".to_string(),
        },
        Verdict::Unknown {
            bound: Bound::Seconds { seconds: 60 },
            reason: "time limit".to_string(),
        },
    ];
    for verdict in &verdicts {
        let text = serde_json::to_string(verdict).expect("serialize");
        let parsed: Verdict = serde_json::from_str(&text).expect("deserialize");
        assert_eq!(&parsed, verdict);
    }
}

#[test]
fn verdict_json_is_deterministic_and_explicit() {
    assert_eq!(
        serde_json::to_string(&Verdict::Equivalent).unwrap(),
        r#"{"verdict":"equivalent"}"#
    );
    assert_eq!(
        serde_json::to_string(&Verdict::NonEquivalent {
            counterexample: counterexample()
        })
        .unwrap(),
        r#"{"verdict":"non_equivalent","counterexample":{"inputs":{"a":"8'b00000001","b":"8'b00000000","cin":"1'b0"},"gold_outputs":{"cout":"1'b0","sum":"8'b00000001"},"gate_outputs":{"cout":"1'b0","sum":"8'b00000010"},"differing_outputs":["sum"]}}"#
    );
    let unknown = Verdict::Unknown {
        bound: Bound::Steps { steps: 4 },
        reason: "unproven cells".to_string(),
    };
    assert_eq!(
        serde_json::to_string(&unknown).unwrap(),
        r#"{"verdict":"unknown","bound":{"kind":"steps","steps":4},"reason":"unproven cells"}"#
    );
    assert_eq!(
        serde_json::to_string(&Bound::Inputs { assignments: 1024 }).unwrap(),
        r#"{"kind":"inputs","assignments":1024}"#
    );
    assert_eq!(
        serde_json::to_string(&Bound::Seconds { seconds: 60 }).unwrap(),
        r#"{"kind":"seconds","seconds":60}"#
    );
}

#[test]
fn verdict_json_rejects_malformed_documents() {
    assert!(serde_json::from_str::<Verdict>(r#"{"verdict":"proven"}"#).is_err());
    assert!(serde_json::from_str::<Verdict>(r#"{"verdict":"non_equivalent"}"#).is_err());
    assert!(serde_json::from_str::<Verdict>(
        r#"{"verdict":"unknown","bound":{"kind":"steps","steps":4}}"#
    )
    .is_err());
    assert!(serde_json::from_str::<Verdict>(
        r#"{"verdict":"non_equivalent","counterexample":{"inputs":{"a":"2'b00x"},"gold_outputs":{},"gate_outputs":{},"differing_outputs":[]}}"#
    )
    .is_err());
}

#[test]
fn counterexample_literals_accept_every_four_state_digit() {
    let counterexample = counterexample();
    let mut value = serde_json::to_value(&counterexample).unwrap();
    value["inputs"]["cin"] = json!("1'bz");
    let parsed: Counterexample = serde_json::from_value(value).expect("z is a valid literal");
    assert_eq!(parsed.inputs["cin"], "1'bz".parse().unwrap());
}

#[test]
fn oracle_report_json_round_trips_and_bounds_diagnostics() {
    let diagnostics = Diagnostics {
        phase: Phase::Prove,
        exit_code: Some(0),
        timed_out: false,
        stdout_bytes: 4096,
        stderr_bytes: 0,
        truncated: true,
        stdout_tail: "tail".to_string(),
        stderr_tail: String::new(),
    };
    let reports = [
        OracleReport {
            fixture: "adder8".to_string(),
            program: "yosys".to_string(),
            version: Some("Yosys 0.71 (git sha1 b4c586fd3)".to_string()),
            expected: Expectation::Equivalent,
            outcome: OracleOutcome::ProvenEquivalent {
                proven_cells: 25,
                unproven_cells: 0,
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        OracleReport {
            fixture: "carry_polarity".to_string(),
            program: "yosys".to_string(),
            version: Some("Yosys 0.71 (git sha1 b4c586fd3)".to_string()),
            expected: Expectation::NonEquivalent,
            outcome: OracleOutcome::Mismatch {
                counterexample: counterexample(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Agrees,
        },
        OracleReport {
            fixture: "mux4".to_string(),
            program: "yosys".to_string(),
            version: Some("Yosys 0.71 (git sha1 b4c586fd3)".to_string()),
            expected: Expectation::Equivalent,
            outcome: OracleOutcome::Unknown {
                bound: Bound::Steps { steps: 4 },
                reason: "no concrete mismatch".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        OracleReport {
            fixture: "demorgan".to_string(),
            program: "yosys".to_string(),
            version: Some("Yosys 0.71 (git sha1 b4c586fd3)".to_string()),
            expected: Expectation::Equivalent,
            outcome: OracleOutcome::Failed {
                reason: "exit code 1".to_string(),
                diagnostics: vec![diagnostics.clone()],
            },
            agreement: Agreement::Undetermined,
        },
        OracleReport {
            fixture: "shift_tap".to_string(),
            program: "yosys".to_string(),
            version: None,
            expected: Expectation::NonEquivalent,
            outcome: OracleOutcome::Skipped {
                reason: "no executable".to_string(),
            },
            agreement: Agreement::Undetermined,
        },
    ];
    for report in &reports {
        let text = serde_json::to_string_pretty(report).expect("serialize");
        let parsed: OracleReport = serde_json::from_str(&text).expect("deserialize");
        assert_eq!(&parsed, report);
    }
    let text = serde_json::to_string(&reports[0]).unwrap();
    assert!(text.starts_with(
        r#"{"fixture":"adder8","program":"yosys","version":"Yosys 0.71 (git sha1 b4c586fd3)","expected":"equivalent","#
    ));
    assert!(text.contains(r#""outcome":"proven_equivalent""#));
    assert!(text.contains(r#""phase":"prove""#));
    assert!(text.contains(r#""agreement":"agrees""#));
    // A report with no version says so, and a document without the key reads
    // as one.
    let skipped = serde_json::to_string(&reports[4]).unwrap();
    assert!(skipped.contains(r#""program":"yosys","version":null,"#));
    let parsed: OracleReport =
        serde_json::from_str(&skipped.replace(r#""version":null,"#, "")).expect("deserialize");
    assert_eq!(parsed, reports[4]);
}
