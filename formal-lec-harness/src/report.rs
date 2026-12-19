//! The per-fixture report: the evaluator's verdict, the four-state check and
//! the oracle's verdict side by side, as deterministic JSON.

use serde::{Deserialize, Serialize};

use crate::check::{self, CheckError, Limits};
use crate::corpus;
use crate::design::{Expectation, Pair};
use crate::oracle::{OracleReport, YosysOracle};
use crate::verdict::Verdict;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FixtureReport {
    pub classification: Verdict,
    pub matches_expectation: bool,
    pub four_state_vectors: usize,
    /// The reason the four-state check stopped early, when it did.
    pub four_state_error: Option<String>,
    /// The Yosys comparison, present only when an oracle was given.
    pub oracle: Option<OracleReport>,
    pub fixture: String,
    pub expected: Expectation,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HarnessReport {
    /// One entry per fixture, in [`corpus::ALL`] order.
    pub fixtures: Vec<FixtureReport>,
}

impl HarnessReport {
    /// The report as compact JSON; fixture order and every map are sorted, so
    /// equal reports give equal text.
    pub fn to_json_string(&self) -> String {
        serde_json::to_string(self).expect("a harness report always serializes")
    }
}

/// Check one fixture; `oracle` adds the Yosys comparison when one is given.
pub fn check_fixture(
    pair: &Pair,
    oracle: Option<&YosysOracle>,
    limits: &Limits,
) -> Result<FixtureReport, CheckError> {
    let classification = check::classify(pair, limits)?;
    let matches_expectation = matches(pair.expected, &classification);
    let (four_state_vectors, four_state_error) = match check::check_four_state(pair) {
        Ok(vectors) => (vectors, None),
        Err(error) => (0, Some(error.to_string())),
    };
    Ok(FixtureReport {
        classification,
        matches_expectation,
        four_state_vectors,
        four_state_error,
        oracle: oracle.map(|oracle| oracle.check(pair)),
        fixture: pair.name.to_string(),
        expected: pair.expected,
    })
}

/// Check every fixture of the corpus.
pub fn check_corpus(
    oracle: Option<&YosysOracle>,
    limits: &Limits,
) -> Result<HarnessReport, CheckError> {
    let fixtures = corpus::ALL
        .iter()
        .map(|pair| check_fixture(pair, oracle, limits))
        .collect::<Result<_, _>>()?;
    Ok(HarnessReport { fixtures })
}

fn matches(expected: Expectation, verdict: &Verdict) -> bool {
    matches!(
        (expected, verdict),
        (Expectation::Equivalent, Verdict::Equivalent)
            | (Expectation::NonEquivalent, Verdict::NonEquivalent { .. })
    )
}
