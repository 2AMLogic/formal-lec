//! Fixture-scoped designs: a Verilog module tied to its evaluated behavior.
//!
//! A [`Design`] binds a structural Verilog module to the interface it exposes
//! and to the function that evaluates that interface over four-state values.
//! Nothing here reads the body of the Verilog; the binding is checked against
//! the module header by [`crate::verilog::ports`].

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::logic::SignalMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Input,
    Output,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Port {
    pub name: &'static str,
    pub direction: Direction,
    pub width: usize,
}

/// Evaluates a design from its input values; the width of every input is
/// validated before the function runs.
pub type Evaluate = fn(&SignalMap) -> SignalMap;

#[derive(Clone, Copy, Debug)]
pub struct Design {
    /// The Verilog module name.
    pub module: &'static str,
    /// The fixture path the source is embedded from.
    pub path: &'static str,
    /// The Verilog source, embedded at compile time.
    pub source: &'static str,
    pub ports: &'static [Port],
    pub evaluate: Evaluate,
}

impl Design {
    pub fn input_ports(&self) -> impl Iterator<Item = &'static Port> {
        self.ports
            .iter()
            .filter(|port| port.direction == Direction::Input)
    }

    pub fn output_ports(&self) -> impl Iterator<Item = &'static Port> {
        self.ports
            .iter()
            .filter(|port| port.direction == Direction::Output)
    }

    /// Evaluate the design, rejecting an input map that is not exactly one
    /// concrete-width signal per input port and an output set that is not
    /// exactly one signal per output port.
    pub fn evaluate(&self, inputs: &SignalMap) -> Result<SignalMap, EvalError> {
        for port in self.input_ports() {
            match inputs.get(port.name) {
                None => {
                    return Err(EvalError::MissingInput {
                        port: port.name.to_string(),
                    })
                }
                Some(signal) if signal.width() != port.width => {
                    return Err(EvalError::InputWidth {
                        port: port.name.to_string(),
                        expected: port.width,
                        found: signal.width(),
                    })
                }
                _ => {}
            }
        }
        if let Some(name) = inputs.keys().find(|name| {
            !self
                .ports
                .iter()
                .any(|port| port.direction == Direction::Input && port.name == name.as_str())
        }) {
            return Err(EvalError::UnexpectedInput { port: name.clone() });
        }
        let outputs = (self.evaluate)(inputs);
        for port in self.output_ports() {
            match outputs.get(port.name) {
                None => {
                    return Err(EvalError::MissingOutput {
                        port: port.name.to_string(),
                    })
                }
                Some(signal) if signal.width() != port.width => {
                    return Err(EvalError::OutputWidth {
                        port: port.name.to_string(),
                        expected: port.width,
                        found: signal.width(),
                    })
                }
                _ => {}
            }
        }
        if let Some(name) = outputs.keys().find(|name| {
            !self
                .ports
                .iter()
                .any(|port| port.direction == Direction::Output && port.name == name.as_str())
        }) {
            return Err(EvalError::UnexpectedOutput { port: name.clone() });
        }
        Ok(outputs)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    MissingInput {
        port: String,
    },
    UnexpectedInput {
        port: String,
    },
    InputWidth {
        port: String,
        expected: usize,
        found: usize,
    },
    MissingOutput {
        port: String,
    },
    UnexpectedOutput {
        port: String,
    },
    OutputWidth {
        port: String,
        expected: usize,
        found: usize,
    },
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::MissingInput { port } => write!(f, "no value for input `{port}`"),
            EvalError::UnexpectedInput { port } => write!(f, "`{port}` is not an input port"),
            EvalError::InputWidth {
                port,
                expected,
                found,
            } => {
                write!(f, "input `{port}` is {expected} bits wide, not {found}")
            }
            EvalError::MissingOutput { port } => write!(f, "the model produced no output `{port}`"),
            EvalError::UnexpectedOutput { port } => write!(
                f,
                "the model produced `{port}`, which is not an output port"
            ),
            EvalError::OutputWidth {
                port,
                expected,
                found,
            } => {
                write!(f, "output `{port}` is {expected} bits wide, not {found}")
            }
        }
    }
}

impl std::error::Error for EvalError {}

/// The classification a fixture is expected to receive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expectation {
    Equivalent,
    NonEquivalent,
}

/// A reference design and a design under test with the same port interface.
#[derive(Clone, Copy, Debug)]
pub struct Pair {
    pub name: &'static str,
    pub summary: &'static str,
    pub gold: Design,
    pub gate: Design,
    pub expected: Expectation,
    pub four_state: &'static [FourStateVector],
}

/// One input vector with the outputs each design is expected to produce
/// under four-state evaluation.
#[derive(Clone, Copy, Debug)]
pub struct FourStateVector {
    pub name: &'static str,
    pub inputs: &'static [(&'static str, &'static str)],
    pub gold: &'static [(&'static str, &'static str)],
    pub gate: &'static [(&'static str, &'static str)],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InterfaceMismatch {
    Missing {
        side: &'static str,
        port: String,
    },
    Direction {
        port: String,
        gold: Direction,
        gate: Direction,
    },
    Width {
        port: String,
        gold: usize,
        gate: usize,
    },
}

impl fmt::Display for InterfaceMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InterfaceMismatch::Missing { side, port } => {
                write!(f, "the {side} design has no port `{port}`")
            }
            InterfaceMismatch::Direction { port, gold, gate } => {
                write!(f, "port `{port}` is {gold:?} in gold but {gate:?} in gate")
            }
            InterfaceMismatch::Width { port, gold, gate } => {
                write!(
                    f,
                    "port `{port}` is {gold} bits wide in gold but {gate} bits in gate"
                )
            }
        }
    }
}

impl std::error::Error for InterfaceMismatch {}

impl Pair {
    /// The shared interface, which both designs must declare identically.
    pub fn ports(&self) -> &'static [Port] {
        self.gold.ports
    }

    /// Reject a pair whose designs do not expose the same ports.
    pub fn check_interface(&self) -> Result<(), InterfaceMismatch> {
        for port in self.gold.ports.iter() {
            match self.gate.ports.iter().find(|other| other.name == port.name) {
                None => {
                    return Err(InterfaceMismatch::Missing {
                        side: "gate",
                        port: port.name.to_string(),
                    })
                }
                Some(other) if other.direction != port.direction => {
                    return Err(InterfaceMismatch::Direction {
                        port: port.name.to_string(),
                        gold: port.direction,
                        gate: other.direction,
                    })
                }
                Some(other) if other.width != port.width => {
                    return Err(InterfaceMismatch::Width {
                        port: port.name.to_string(),
                        gold: port.width,
                        gate: other.width,
                    })
                }
                _ => {}
            }
        }
        if let Some(port) = self
            .gate
            .ports
            .iter()
            .find(|port| !self.gold.ports.iter().any(|other| other.name == port.name))
        {
            return Err(InterfaceMismatch::Missing {
                side: "gold",
                port: port.name.to_string(),
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::logic::{Bit, Signal};

    static PORTS: &[Port] = &[
        Port {
            name: "a",
            direction: Direction::Input,
            width: 2,
        },
        Port {
            name: "y",
            direction: Direction::Output,
            width: 1,
        },
    ];
    static WIDER_OUTPUT: &[Port] = &[
        Port {
            name: "a",
            direction: Direction::Input,
            width: 2,
        },
        Port {
            name: "y",
            direction: Direction::Output,
            width: 2,
        },
    ];
    static REVERSED: &[Port] = &[
        Port {
            name: "y",
            direction: Direction::Output,
            width: 1,
        },
        Port {
            name: "a",
            direction: Direction::Input,
            width: 2,
        },
    ];
    static EXTRA_INPUT: &[Port] = &[
        Port {
            name: "a",
            direction: Direction::Input,
            width: 2,
        },
        Port {
            name: "en",
            direction: Direction::Input,
            width: 1,
        },
        Port {
            name: "y",
            direction: Direction::Output,
            width: 1,
        },
    ];
    static INPUT_Y: &[Port] = &[
        Port {
            name: "y",
            direction: Direction::Input,
            width: 1,
        },
        Port {
            name: "a",
            direction: Direction::Input,
            width: 2,
        },
    ];

    fn design(ports: &'static [Port], evaluate: Evaluate) -> Design {
        Design {
            module: "m",
            path: "fixtures/m.v",
            source: "",
            ports,
            evaluate,
        }
    }

    fn low_bit(inputs: &SignalMap) -> SignalMap {
        [("y".to_string(), Signal::new(vec![inputs["a"].bit(0)]))]
            .into_iter()
            .collect()
    }

    fn with_stray_output(inputs: &SignalMap) -> SignalMap {
        let mut outputs = low_bit(inputs);
        outputs.insert("stray".to_string(), Signal::new(vec![Bit::One]));
        outputs
    }

    #[test]
    fn evaluation_validates_the_stimulus_and_the_outputs_against_the_ports() {
        let under_test = design(PORTS, low_bit);
        let inputs = [("a".to_string(), Signal::parse("2'b10").unwrap())]
            .into_iter()
            .collect();
        assert_eq!(
            under_test.evaluate(&inputs).unwrap()["y"],
            Signal::parse("1'b0").unwrap()
        );

        let empty = SignalMap::new();
        assert_eq!(
            under_test.evaluate(&empty),
            Err(EvalError::MissingInput {
                port: "a".to_string()
            })
        );

        let wide = [("a".to_string(), Signal::zero(3))].into_iter().collect();
        assert_eq!(
            under_test.evaluate(&wide),
            Err(EvalError::InputWidth {
                port: "a".to_string(),
                expected: 2,
                found: 3
            })
        );

        let mut stray_input = inputs.clone();
        stray_input.insert("en".to_string(), Signal::zero(1));
        assert_eq!(
            under_test.evaluate(&stray_input),
            Err(EvalError::UnexpectedInput {
                port: "en".to_string()
            })
        );

        assert_eq!(
            design(WIDER_OUTPUT, low_bit).evaluate(&inputs),
            Err(EvalError::OutputWidth {
                port: "y".to_string(),
                expected: 2,
                found: 1
            })
        );
        assert_eq!(
            design(PORTS, with_stray_output).evaluate(&inputs),
            Err(EvalError::UnexpectedOutput {
                port: "stray".to_string()
            })
        );
        let no_output = |_: &SignalMap| SignalMap::new();
        assert_eq!(
            design(PORTS, no_output).evaluate(&inputs),
            Err(EvalError::MissingOutput {
                port: "y".to_string()
            })
        );
    }

    #[test]
    fn an_interface_mismatch_names_the_port_and_the_side() {
        let pair = |gold: &'static [Port], gate: &'static [Port]| Pair {
            name: "test",
            summary: "",
            gold: design(gold, low_bit),
            gate: design(gate, low_bit),
            expected: Expectation::Equivalent,
            four_state: &[],
        };
        assert_eq!(pair(PORTS, PORTS).check_interface(), Ok(()));
        assert_eq!(pair(PORTS, REVERSED).check_interface(), Ok(()));
        assert_eq!(
            pair(EXTRA_INPUT, PORTS).check_interface(),
            Err(InterfaceMismatch::Missing {
                side: "gate",
                port: "en".to_string()
            })
        );
        assert_eq!(
            pair(PORTS, EXTRA_INPUT).check_interface(),
            Err(InterfaceMismatch::Missing {
                side: "gold",
                port: "en".to_string()
            })
        );
        assert_eq!(
            pair(PORTS, INPUT_Y).check_interface(),
            Err(InterfaceMismatch::Direction {
                port: "y".to_string(),
                gold: Direction::Output,
                gate: Direction::Input
            })
        );
        assert_eq!(
            pair(WIDER_OUTPUT, PORTS).check_interface(),
            Err(InterfaceMismatch::Width {
                port: "y".to_string(),
                gold: 2,
                gate: 1
            })
        );
        assert_eq!(
            InterfaceMismatch::Width {
                port: "y".to_string(),
                gold: 2,
                gate: 1
            }
            .to_string(),
            "port `y` is 2 bits wide in gold but 1 bits in gate"
        );
    }
}
