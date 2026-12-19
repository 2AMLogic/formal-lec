use formal_lec_harness::check::Limits;
use formal_lec_harness::corpus;
use formal_lec_harness::design::{Expectation, FourStateVector, Pair};
use formal_lec_harness::oracle::{Agreement, Discovery, OracleOutcome, YosysOracle};
use formal_lec_harness::report::{self, HarnessReport};
use formal_lec_harness::verdict::Verdict;

#[test]
fn a_four_state_failure_is_recorded_next_to_the_classification() {
    let mux = corpus::get("mux4").expect("fixture");
    let vector = mux
        .four_state
        .iter()
        .find(|vector| vector.name == "unknown_select")
        .expect("vector");
    let tampered: &'static [FourStateVector] = Box::leak(
        vec![FourStateVector {
            gold: &[("y", "1'b0")],
            ..*vector
        }]
        .into_boxed_slice(),
    );
    let pair = Pair {
        four_state: tampered,
        ..*mux
    };
    let fixture = report::check_fixture(&pair, None, &Limits::default()).expect("fixture report");
    assert_eq!(fixture.classification, Verdict::Equivalent);
    assert!(fixture.matches_expectation);
    assert_eq!(fixture.four_state_vectors, 0);
    assert_eq!(
        fixture.four_state_error.as_deref(),
        Some("vector `unknown_select`: the gold design gives y = 1'bx, expected 1'b0")
    );
    let json = serde_json::to_value(&fixture).expect("serialize");
    assert_eq!(json["four_state_vectors"], 0);
    assert!(json["four_state_error"].is_string());
}

#[test]
fn corpus_report_classifies_every_fixture_deterministically() {
    let first = report::check_corpus(None, &Limits::default()).expect("corpus report");
    let second = report::check_corpus(None, &Limits::default()).expect("corpus report");
    assert_eq!(first.fixtures.len(), corpus::ALL.len());
    assert_eq!(first.to_json_string(), second.to_json_string());
    for (fixture, pair) in first.fixtures.iter().zip(corpus::ALL.iter()) {
        assert_eq!(fixture.fixture, pair.name);
        assert_eq!(fixture.expected, pair.expected);
        assert!(fixture.matches_expectation, "{}", pair.name);
        assert_eq!(
            fixture.four_state_vectors,
            pair.four_state.len(),
            "{}",
            pair.name
        );
        assert!(fixture.oracle.is_none(), "{}", pair.name);
        match pair.expected {
            Expectation::Equivalent => {
                assert_eq!(fixture.classification, Verdict::Equivalent, "{}", pair.name)
            }
            Expectation::NonEquivalent => {
                assert!(
                    matches!(fixture.classification, Verdict::NonEquivalent { .. }),
                    "{}",
                    pair.name
                )
            }
        }
    }
    let text = first.to_json_string();
    assert!(text.starts_with(r#"{"fixtures":[{"classification":{"verdict":"equivalent"}"#));
    let parsed: HarnessReport = serde_json::from_str(&text).expect("the report round-trips");
    assert_eq!(parsed, first);
}

#[test]
fn an_unavailable_oracle_leaves_the_classification_intact_and_is_reported_as_skipped() {
    let missing = YosysOracle::new("/nonexistent/formal-lec-harness/yosys");
    let harness = report::check_corpus(Some(&missing), &Limits::default()).expect("corpus report");
    assert_eq!(
        harness
            .to_json_string()
            .matches("\"outcome\":\"skipped\"")
            .count(),
        corpus::ALL.len()
    );
    for (fixture, pair) in harness.fixtures.iter().zip(corpus::ALL.iter()) {
        assert!(fixture.matches_expectation, "{}", pair.name);
        let oracle = fixture.oracle.as_ref().expect("oracle report");
        assert_eq!(
            oracle.outcome,
            OracleOutcome::Skipped {
                reason: format!("not an executable file: {}", missing.program().display())
            }
        );
        assert_eq!(oracle.agreement, Agreement::Undetermined);
    }
}

#[test]
fn corpus_report_carries_the_oracle_agreement_when_yosys_is_present() {
    let oracle = match YosysOracle::discover() {
        Discovery::Found(oracle) => oracle,
        Discovery::Unavailable { reason } => {
            eprintln!("skipping: {reason}");
            return;
        }
    };
    let harness = report::check_corpus(Some(&oracle), &Limits::default()).expect("corpus report");
    for (fixture, pair) in harness.fixtures.iter().zip(corpus::ALL.iter()) {
        let oracle_report = fixture.oracle.as_ref().expect("oracle report");
        assert_eq!(oracle_report.agreement, Agreement::Agrees, "{}", pair.name);
        match pair.expected {
            Expectation::Equivalent => assert!(fixture.classification == Verdict::Equivalent),
            Expectation::NonEquivalent => {
                assert!(matches!(
                    fixture.classification,
                    Verdict::NonEquivalent { .. }
                ));
                assert!(
                    matches!(oracle_report.outcome, OracleOutcome::Mismatch { .. }),
                    "{}",
                    pair.name
                );
            }
        }
    }
    let text = harness.to_json_string();
    assert_eq!(
        text.matches("\"agreement\":\"agrees\"").count(),
        corpus::ALL.len()
    );
}
