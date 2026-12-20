//! The oracle-free checks: exhaustive classification, witness replay and the
//! four-state vectors.

use std::fmt;

use crate::design::{Direction, EvalError, InterfaceMismatch, Pair};
use crate::logic::{Signal, SignalMap, SignalParseError};
use crate::verdict::{Bound, Counterexample, Verdict};

/// Resource bounds for the exhaustive check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The largest input space that is enumerated in full. A pair with more
    /// assignments than this is sampled up to the bound and can therefore
    /// never be classified `Equivalent`.
    pub max_assignments: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            max_assignments: 1 << 20,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckError {
    Interface(InterfaceMismatch),
    Evaluation(EvalError),
    WitnessIncomplete {
        missing: Vec<String>,
    },
    WitnessUnknownSignal {
        name: String,
    },
    WitnessNotConcrete {
        name: String,
    },
    WitnessWidth {
        name: String,
        expected: usize,
        found: usize,
    },
    WitnessNoDifference,
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CheckError::Interface(mismatch) => {
                write!(f, "the designs do not share an interface: {mismatch}")
            }
            CheckError::Evaluation(error) => {
                write!(f, "the evaluator rejected the stimulus: {error}")
            }
            CheckError::WitnessIncomplete { missing } => {
                write!(f, "the witness names no value for {}", missing.join(", "))
            }
            CheckError::WitnessUnknownSignal { name } => {
                write!(f, "`{name}` is not a primary input")
            }
            CheckError::WitnessNotConcrete { name } => write!(f, "`{name}` carries an x or z"),
            CheckError::WitnessWidth {
                name,
                expected,
                found,
            } => {
                write!(f, "`{name}` is {expected} bits wide, not {found}")
            }
            CheckError::WitnessNoDifference => write!(f, "both designs produce the same outputs"),
        }
    }
}

impl std::error::Error for CheckError {}

impl From<InterfaceMismatch> for CheckError {
    fn from(mismatch: InterfaceMismatch) -> Self {
        CheckError::Interface(mismatch)
    }
}

impl From<EvalError> for CheckError {
    fn from(error: EvalError) -> Self {
        CheckError::Evaluation(error)
    }
}

/// The number of primary-input bits the two designs share.
pub fn input_bits(pair: &Pair) -> u64 {
    pair.gold.input_ports().map(|port| port.width as u64).sum()
}

/// The number of concrete input assignments, or `None` when it exceeds `u64`.
pub fn input_space(pair: &Pair) -> Option<u64> {
    1u64.checked_shl(u32::try_from(input_bits(pair)).unwrap_or(u32::MAX))
}

/// Classify a pair over its shared concrete primary inputs.
///
/// Assignments are enumerated up to `limits.max_assignments` and the first
/// differing one becomes the counterexample. With none found, `Equivalent` is
/// returned only when the whole input space was examined; else `Unknown`.
pub fn classify(pair: &Pair, limits: &Limits) -> Result<Verdict, CheckError> {
    pair.check_interface()?;
    let space = input_space(pair);
    let assignments = space.unwrap_or(u64::MAX).min(limits.max_assignments);
    for index in 0..assignments {
        let stimulus = assignment(pair, index);
        let gold = pair.gold.evaluate(&stimulus)?;
        let gate = pair.gate.evaluate(&stimulus)?;
        if let Some(counterexample) = Counterexample::observe(stimulus, gold, gate) {
            return Ok(Verdict::NonEquivalent { counterexample });
        }
    }
    if space == Some(assignments) {
        return Ok(Verdict::Equivalent);
    }
    let space_text = match space {
        Some(space) => format!("{space} primary-input assignments"),
        None => format!(
            "{} primary-input bits, an input space of at least 2^64 assignments,",
            input_bits(pair)
        ),
    };
    Ok(Verdict::Unknown {
        bound: Bound::Inputs { assignments },
        reason: format!(
            "{space_text} exceed the exhaustive bound of {} assignments; \
             matching samples are not an equivalence proof",
            limits.max_assignments
        ),
    })
}

/// Input assignment number `index`: ports in declaration order, the least
/// significant bits of `index` belonging to the first port. Ports that start
/// at or beyond bit 64 are always zero.
fn assignment(pair: &Pair, index: u64) -> SignalMap {
    let mut offset = 0;
    pair.gold
        .input_ports()
        .map(|port| {
            let value = u32::try_from(offset)
                .ok()
                .and_then(|shift| index.checked_shr(shift))
                .unwrap_or(0);
            offset += port.width;
            (port.name.to_string(), Signal::from_uint(port.width, value))
        })
        .collect()
}

/// Replay a witness: it must name exactly the pair's primary inputs with
/// concrete values of the right width, and the two designs must produce a
/// differing named output under it.
pub fn replay(pair: &Pair, witness: &SignalMap) -> Result<Counterexample, CheckError> {
    pair.check_interface()?;
    let stimulus = validate_witness(pair, witness)?;
    let gold = pair.gold.evaluate(&stimulus)?;
    let gate = pair.gate.evaluate(&stimulus)?;
    Counterexample::observe(stimulus, gold, gate).ok_or(CheckError::WitnessNoDifference)
}

fn validate_witness(pair: &Pair, witness: &SignalMap) -> Result<SignalMap, CheckError> {
    let is_input = |name: &str| {
        pair.gold
            .ports
            .iter()
            .any(|port| port.direction == Direction::Input && port.name == name)
    };
    if let Some(name) = witness.keys().find(|name| !is_input(name)) {
        return Err(CheckError::WitnessUnknownSignal { name: name.clone() });
    }
    let missing: Vec<String> = pair
        .gold
        .input_ports()
        .filter(|port| !witness.contains_key(port.name))
        .map(|port| port.name.to_string())
        .collect();
    if !missing.is_empty() {
        return Err(CheckError::WitnessIncomplete { missing });
    }
    let mut stimulus = SignalMap::new();
    for port in pair.gold.input_ports() {
        let signal = &witness[port.name];
        if signal.width() != port.width {
            return Err(CheckError::WitnessWidth {
                name: port.name.to_string(),
                expected: port.width,
                found: signal.width(),
            });
        }
        if !signal.is_concrete() {
            return Err(CheckError::WitnessNotConcrete {
                name: port.name.to_string(),
            });
        }
        stimulus.insert(port.name.to_string(), signal.clone());
    }
    Ok(stimulus)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DesignKind {
    Gold,
    Gate,
}

impl DesignKind {
    fn label(self) -> &'static str {
        match self {
            DesignKind::Gold => "gold",
            DesignKind::Gate => "gate",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FourStateError {
    BadLiteral {
        vector: &'static str,
        literal: String,
        source: SignalParseError,
    },
    OutputSet {
        vector: &'static str,
        design: DesignKind,
        expected: Vec<String>,
        actual: Vec<String>,
    },
    Mismatch {
        vector: &'static str,
        design: DesignKind,
        port: String,
        expected: String,
        actual: String,
    },
    Evaluation {
        vector: &'static str,
        design: DesignKind,
        source: EvalError,
    },
}

impl fmt::Display for FourStateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FourStateError::BadLiteral {
                vector,
                literal,
                source,
            } => {
                write!(
                    f,
                    "vector `{vector}`: `{literal}` is not a signal literal: {source}"
                )
            }
            FourStateError::OutputSet {
                vector,
                design,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "vector `{vector}`: the {} design gives the outputs {actual:?}, expected {expected:?}",
                    design.label()
                )
            }
            FourStateError::Mismatch {
                vector,
                design,
                port,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "vector `{vector}`: the {} design gives {port} = {actual}, expected {expected}",
                    design.label()
                )
            }
            FourStateError::Evaluation {
                vector,
                design,
                source,
            } => {
                write!(
                    f,
                    "vector `{vector}`: the {} design rejected the stimulus: {source}",
                    design.label()
                )
            }
        }
    }
}

impl std::error::Error for FourStateError {}

/// Evaluate every four-state vector of a pair on both designs and compare
/// with the recorded expectations; returns the number of vectors checked.
pub fn check_four_state(pair: &Pair) -> Result<usize, FourStateError> {
    for vector in pair.four_state {
        let inputs = literal_map(vector.name, vector.inputs)?;
        for (kind, design, expected) in [
            (DesignKind::Gold, pair.gold, vector.gold),
            (DesignKind::Gate, pair.gate, vector.gate),
        ] {
            let expected = literal_map(vector.name, expected)?;
            let actual = design
                .evaluate(&inputs)
                .map_err(|source| FourStateError::Evaluation {
                    vector: vector.name,
                    design: kind,
                    source,
                })?;
            if expected.keys().ne(actual.keys()) {
                return Err(FourStateError::OutputSet {
                    vector: vector.name,
                    design: kind,
                    expected: expected.keys().cloned().collect(),
                    actual: actual.keys().cloned().collect(),
                });
            }
            for ((port, expected), actual) in expected.iter().zip(actual.values()) {
                if expected != actual {
                    return Err(FourStateError::Mismatch {
                        vector: vector.name,
                        design: kind,
                        port: port.clone(),
                        expected: expected.to_string(),
                        actual: actual.to_string(),
                    });
                }
            }
        }
    }
    Ok(pair.four_state.len())
}

fn literal_map(
    vector: &'static str,
    entries: &[(&'static str, &'static str)],
) -> Result<SignalMap, FourStateError> {
    let mut map = SignalMap::new();
    for (name, literal) in entries {
        map.insert(
            name.to_string(),
            Signal::parse(literal).map_err(|source| FourStateError::BadLiteral {
                vector,
                literal: literal.to_string(),
                source,
            })?,
        );
    }
    Ok(map)
}
