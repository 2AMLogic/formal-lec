//! The JSON verdict schema shared by the evaluator and the oracle.

use serde::{Deserialize, Serialize};

use crate::logic::SignalMap;

/// The outcome of comparing a reference (`gold`) design with a design under
/// test (`gate`) over their shared primary inputs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Verdict {
    Equivalent,
    NonEquivalent { counterexample: Counterexample },
    Unknown { bound: Bound, reason: String },
}

/// A concrete input assignment at which the two designs produce different
/// outputs, with the outputs each design was observed to produce.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counterexample {
    /// A concrete value for every shared primary input.
    pub inputs: SignalMap,
    /// The outputs of the reference design under `inputs`.
    pub gold_outputs: SignalMap,
    /// The outputs of the design under test under `inputs`.
    pub gate_outputs: SignalMap,
    /// The outputs whose values differ, in port order.
    pub differing_outputs: Vec<String>,
}

impl Counterexample {
    /// The counterexample `inputs` witnesses when the observed outputs differ
    /// on at least one named output, else `None`.
    pub fn observe(
        inputs: SignalMap,
        gold_outputs: SignalMap,
        gate_outputs: SignalMap,
    ) -> Option<Counterexample> {
        let differing_outputs: Vec<String> = gold_outputs
            .iter()
            .filter(|(name, value)| gate_outputs.get(*name) != Some(*value))
            .map(|(name, _)| (*name).clone())
            .collect();
        if differing_outputs.is_empty() {
            return None;
        }
        Some(Counterexample {
            inputs,
            gold_outputs,
            gate_outputs,
            differing_outputs,
        })
    }
}

/// The limit an `Unknown` verdict ran into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Bound {
    /// At most this many concrete input assignments were examined.
    Inputs { assignments: u64 },
    /// An oracle proof considered at most this many time steps.
    Steps { steps: u32 },
    /// An oracle run was limited to this many seconds.
    Seconds { seconds: u64 },
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::logic::signals;

    #[test]
    fn a_counterexample_requires_a_differing_named_output() {
        let inputs = signals(&[("a", "1'b1")]).unwrap();
        let same = signals(&[("y", "1'b0")]).unwrap();
        assert_eq!(
            Counterexample::observe(inputs.clone(), same.clone(), same),
            None
        );

        let gold = signals(&[("y", "2'b01"), ("z", "1'b1")]).unwrap();
        let gate = signals(&[("y", "2'b11"), ("z", "1'b1")]).unwrap();
        let counterexample =
            Counterexample::observe(inputs.clone(), gold.clone(), gate.clone()).unwrap();
        assert_eq!(counterexample.inputs, inputs);
        assert_eq!(counterexample.gold_outputs, gold);
        assert_eq!(counterexample.gate_outputs, gate);
        assert_eq!(counterexample.differing_outputs, ["y"]);
    }
}
