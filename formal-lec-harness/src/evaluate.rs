//! An independent evaluator of mapped netlists.
//!
//! The harness's own corpus carries a hand-written Rust model per design
//! ([`crate::design`]). A mapped netlist has none: its behavior is its
//! Liberty cells. [`Evaluator`] computes that behavior directly from the
//! parsed netlist and the parsed library, with no graph and no solver: each
//! statement is retried until no further bit becomes known. The checker
//! under test ([`formal_lec::lec`]) lowers the same parse into an AIG and
//! queries a SAT solver, so the two share only the front end.
//!
//! Values are written as the checker writes them: sized binary constants,
//! most significant bit first.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use formal_lec::frontend::liberty::{Cell, Expr, Library, Reference, Sequential};
use formal_lec::frontend::verilog::{BitExpr, Connection, Gate, Module, PinConnection, Signal};
use formal_lec::lec::{Endpoint, EndpointKind, Witness};

/// Named values, each a sized binary constant such as `8'b00010110`.
pub type Values = BTreeMap<String, String>;

/// One state element of a module: the instance that holds it, with its cell
/// and its pin connections.
pub struct StateElement<'a> {
    pub instance: &'a str,
    pub cell: &'a Cell,
    pub pins: &'a [PinConnection],
    pub sequential: &'a Sequential,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// The assignment does not name exactly the input ports.
    Inputs { reason: String },
    /// A value is not a sized binary constant of the width of its net.
    Value { name: String, reason: String },
    /// A net bit that nothing drives, or that a loop keeps from settling.
    Unsettled { name: String },
    /// An instance of a cell the library does not hold.
    UnknownCell { instance: String },
    /// A cell that holds other than exactly one state element.
    StateElements { instance: String, count: usize },
    /// A pin a connection names that the cell lacks.
    UnknownPin { instance: String, pin: String },
    /// A cell instance whose pins are connected by position, which the
    /// evaluator does not read: only a module of the design has its ports
    /// in a known order.
    Positional { instance: String },
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::Inputs { reason } => {
                write!(f, "the assignment is not the input set: {reason}")
            }
            EvalError::Value { name, reason } => write!(f, "`{name}`: {reason}"),
            EvalError::Unsettled { name } => write!(f, "`{name}` does not settle"),
            EvalError::UnknownCell { instance } => write!(f, "instance `{instance}` has no cell"),
            EvalError::StateElements { instance, count } => write!(
                f,
                "instance `{instance}` holds {count} state elements, not one"
            ),
            EvalError::UnknownPin { instance, pin } => {
                write!(
                    f,
                    "instance `{instance}` names pin `{pin}`, which its cell lacks"
                )
            }
            EvalError::Positional { instance } => {
                write!(f, "instance `{instance}` connects its pins by position")
            }
        }
    }
}

impl std::error::Error for EvalError {}

/// Evaluates one mapped module.
pub struct Evaluator<'a> {
    module: &'a Module,
    library: &'a Library,
}

impl<'a> Evaluator<'a> {
    pub fn new(module: &'a Module, library: &'a Library) -> Self {
        Evaluator { module, library }
    }

    pub fn module(&self) -> &'a Module {
        self.module
    }

    /// The input ports in declaration order, with their widths.
    pub fn inputs(&self) -> Vec<(&str, usize)> {
        self.module
            .inputs()
            .map(|net| (net.name(), net.width()))
            .collect()
    }

    /// The output ports in declaration order, with their widths.
    pub fn outputs(&self) -> Vec<(&str, usize)> {
        self.module
            .outputs()
            .map(|net| (net.name(), net.width()))
            .collect()
    }

    /// The instances that hold exactly one state element, by name.
    pub fn state_elements(&self) -> Result<Vec<StateElement<'a>>, EvalError> {
        let mut elements = Vec::new();
        for connection in self.module.connections() {
            let (name, cell, pins) = match connection {
                Connection::Instance { name, cell, pins } => (name, cell, pins),
                // Which pins these connect is unknown, so whether the
                // instance holds state cannot be said either.
                Connection::Positional { name, .. } => {
                    return Err(EvalError::Positional {
                        instance: name.clone(),
                    })
                }
                Connection::Gate { .. } | Connection::Assign { .. } => continue,
            };
            let cell = self.library.cell(cell).ok_or(EvalError::UnknownCell {
                instance: name.clone(),
            })?;
            match cell.sequential() {
                [] => continue,
                [sequential] => elements.push(StateElement {
                    instance: name.as_str(),
                    cell,
                    pins,
                    sequential,
                }),
                many => {
                    return Err(EvalError::StateElements {
                        instance: name.clone(),
                        count: many.len(),
                    })
                }
            }
        }
        Ok(elements)
    }

    /// Whether any instance of the module holds a state element.
    pub fn sequential(&self) -> Result<bool, EvalError> {
        Ok(!self.state_elements()?.is_empty())
    }

    /// Every endpoint the checker compares on this side: the outputs, and
    /// each expression each state element gives. An expression the cell
    /// does not give is no endpoint here; the checker reads it as 0.
    pub fn endpoints(&self) -> Result<Vec<Endpoint>, EvalError> {
        let mut endpoints: Vec<Endpoint> = self
            .module
            .outputs()
            .map(|net| Endpoint {
                kind: EndpointKind::Output,
                name: net.name().to_owned(),
            })
            .collect();
        for element in self.state_elements()? {
            for kind in [
                EndpointKind::NextState,
                EndpointKind::ClockedOn,
                EndpointKind::DataIn,
                EndpointKind::Enable,
                EndpointKind::Clear,
                EndpointKind::Preset,
            ] {
                if control(element.sequential, kind).is_some() {
                    endpoints.push(Endpoint {
                        kind,
                        name: element.instance.to_owned(),
                    });
                }
            }
        }
        Ok(endpoints)
    }

    /// The value of every bit of the module under an assignment, or the
    /// first output bit or state pin that does not settle.
    pub fn settle(&self, inputs: &Values, state: &Values) -> Result<Vec<Option<bool>>, EvalError> {
        let ports = self.inputs();
        let named: BTreeSet<&str> = inputs.keys().map(String::as_str).collect();
        let declared: BTreeSet<&str> = ports.iter().map(|(name, _)| *name).collect();
        if declared != named {
            let names = |set: &BTreeSet<&str>| list(&set.iter().copied().collect::<Vec<_>>());
            return Err(EvalError::Inputs {
                reason: format!("expected {}, found {}", names(&declared), names(&named)),
            });
        }
        let mut bits = vec![None; self.module.bit_count() as usize];
        for (name, width) in ports {
            for (bit, value) in digits(&inputs[name], width)?.into_iter().enumerate() {
                let index = self
                    .module
                    .net(name)
                    .expect("an input port is a net")
                    .bits()
                    .nth(bit)
                    .expect("a bit within the width")
                    .index() as usize;
                bits[index] = Some(value);
            }
        }
        loop {
            let known = bits.iter().flatten().count();
            for connection in self.module.connections() {
                match connection {
                    Connection::Gate {
                        gate,
                        outputs,
                        inputs,
                        ..
                    } => {
                        let read: Option<Vec<bool>> = inputs
                            .iter()
                            .map(|&input| signal_value(&bits, input))
                            .collect();
                        let Some(read) = read else { continue };
                        let ones = read.iter().filter(|&&value| value).count();
                        let value = match gate {
                            Gate::And => ones == read.len(),
                            Gate::Nand => ones != read.len(),
                            Gate::Or => ones != 0,
                            Gate::Nor => ones == 0,
                            Gate::Xor => ones % 2 == 1,
                            Gate::Xnor => ones % 2 == 0,
                            Gate::Buf => read[0],
                            Gate::Not => !read[0],
                        };
                        for output in outputs {
                            bits[output.index() as usize] = Some(value);
                        }
                    }
                    Connection::Assign { assignments } => {
                        for assignment in assignments {
                            if let Some(value) = bit_expr_value(&bits, &assignment.source) {
                                bits[assignment.target.index() as usize] = Some(value);
                            }
                        }
                    }
                    Connection::Instance { name, cell, pins } => {
                        let Some(cell) = self.library.cell(cell) else {
                            return Err(EvalError::UnknownCell {
                                instance: name.clone(),
                            });
                        };
                        for connection in pins {
                            let Some(pin) = cell.pin(&connection.pin) else {
                                return Err(EvalError::UnknownPin {
                                    instance: name.clone(),
                                    pin: connection.pin.clone(),
                                });
                            };
                            let (Some(function), [Signal::Net(target)]) =
                                (pin.function(), &connection.bits[..])
                            else {
                                continue;
                            };
                            let value = cell_expr_value(&bits, cell, name, pins, state, function);
                            if let Some(value) = value {
                                bits[target.index() as usize] = Some(value);
                            }
                        }
                    }
                    Connection::Positional { name, .. } => {
                        return Err(EvalError::Positional {
                            instance: name.clone(),
                        });
                    }
                }
            }
            if bits.iter().flatten().count() == known {
                return Ok(bits);
            }
        }
    }

    /// The output ports under an assignment. Every output bit must settle.
    pub fn output_values(&self, inputs: &Values, state: &Values) -> Result<Values, EvalError> {
        let bits = self.settle(inputs, state)?;
        let mut outputs = Values::new();
        for (name, _) in self.outputs() {
            outputs.insert(name.to_owned(), self.net_value(&bits, name)?);
        }
        Ok(outputs)
    }

    /// The value of net `name` among settled bits, or the error that it does
    /// not settle.
    pub fn net_value(&self, bits: &[Option<bool>], name: &str) -> Result<String, EvalError> {
        let net = self.module.net(name).ok_or_else(|| EvalError::Unsettled {
            name: name.to_owned(),
        })?;
        let word: Option<Vec<bool>> = net.bits().map(|bit| bits[bit.index() as usize]).collect();
        word.ok_or(EvalError::Unsettled {
            name: name.to_owned(),
        })
        .map(|word| sized(&word))
    }

    /// The value of one endpoint among settled bits. An expression the cell
    /// does not give is the constant 0, as the checker reads it.
    pub fn endpoint_value(
        &self,
        bits: &[Option<bool>],
        state: &Values,
        endpoint: &Endpoint,
    ) -> Result<String, EvalError> {
        if endpoint.kind == EndpointKind::Output {
            return self.net_value(bits, &endpoint.name);
        }
        let element = self
            .state_elements()?
            .into_iter()
            .find(|element| element.instance == endpoint.name)
            .ok_or(EvalError::Unsettled {
                name: endpoint.name.clone(),
            })?;
        let value = match control(element.sequential, endpoint.kind) {
            None => false,
            Some(expr) => cell_expr_value(
                bits,
                element.cell,
                element.instance,
                element.pins,
                state,
                expr,
            )
            .ok_or(EvalError::Unsettled {
                name: endpoint.name.clone(),
            })?,
        };
        Ok(sized(&[value]))
    }

    /// Whether the two sides differ at any endpoint under an assignment,
    /// and the first endpoint at which they do, with both values.
    pub fn difference(
        &self,
        gate: &Evaluator<'_>,
        inputs: &Values,
        state: &Values,
    ) -> Result<Option<(Endpoint, String, String)>, EvalError> {
        let (gold_bits, gate_bits) = (self.settle(inputs, state)?, gate.settle(inputs, state)?);
        let mut endpoints: BTreeSet<Endpoint> = self.endpoints()?.into_iter().collect();
        endpoints.extend(gate.endpoints()?);
        for endpoint in endpoints {
            let gold_value = self.endpoint_value(&gold_bits, state, &endpoint)?;
            let gate_value = gate.endpoint_value(&gate_bits, state, &endpoint)?;
            if gold_value != gate_value {
                return Ok(Some((endpoint, gold_value, gate_value)));
            }
        }
        Ok(None)
    }
}

fn list(names: &[&str]) -> String {
    if names.is_empty() {
        return "no inputs".to_owned();
    }
    names.join(", ")
}

/// The expression of a state element that an endpoint kind compares.
pub fn control(element: &Sequential, kind: EndpointKind) -> Option<&Expr> {
    match (element, kind) {
        (_, EndpointKind::Clear) => element.clear(),
        (_, EndpointKind::Preset) => element.preset(),
        (Sequential::FlipFlop { next_state, .. }, EndpointKind::NextState) => next_state.as_ref(),
        (Sequential::FlipFlop { clocked_on, .. }, EndpointKind::ClockedOn) => clocked_on.as_ref(),
        (Sequential::Latch { data_in, .. }, EndpointKind::DataIn) => data_in.as_ref(),
        (Sequential::Latch { enable, .. }, EndpointKind::Enable) => enable.as_ref(),
        _ => None,
    }
}

fn sized(bits: &[bool]) -> String {
    let digits: String = bits
        .iter()
        .map(|&bit| if bit { '1' } else { '0' })
        .collect();
    format!("{}'b{digits}", bits.len())
}

/// The bits of a sized binary constant of exactly `width` bits.
pub fn digits(value: &str, width: usize) -> Result<Vec<bool>, EvalError> {
    let reason = |expected: usize| EvalError::Value {
        name: value.to_owned(),
        reason: format!("not a sized binary constant of {expected} bits"),
    };
    let invalid = || EvalError::Value {
        name: value.to_owned(),
        reason: "not a sized binary constant".to_owned(),
    };
    let Some((size, digits)) = value.split_once("'b") else {
        return Err(invalid());
    };
    let Ok(parsed) = size.parse::<usize>() else {
        return Err(invalid());
    };
    if parsed != width || digits.len() != width {
        return Err(reason(width));
    }
    digits
        .chars()
        .map(|digit| match digit {
            '0' => Ok(false),
            '1' => Ok(true),
            _ => Err(invalid()),
        })
        .collect()
}

fn signal_value(bits: &[Option<bool>], signal: Signal) -> Option<bool> {
    match signal {
        Signal::Const(value) => Some(value),
        Signal::Net(bit) => bits[bit.index() as usize],
    }
}

fn bit_expr_value(bits: &[Option<bool>], expr: &BitExpr) -> Option<bool> {
    Some(match expr {
        BitExpr::Const(value) => *value,
        BitExpr::Net(bit) => bits[bit.index() as usize]?,
        BitExpr::Not(operand) => !bit_expr_value(bits, operand)?,
        BitExpr::And(lhs, rhs) => bit_expr_value(bits, lhs)? & bit_expr_value(bits, rhs)?,
        BitExpr::Or(lhs, rhs) => bit_expr_value(bits, lhs)? | bit_expr_value(bits, rhs)?,
        BitExpr::Xor(lhs, rhs) => bit_expr_value(bits, lhs)? ^ bit_expr_value(bits, rhs)?,
        BitExpr::Mux(select, then, otherwise) => {
            let chosen = if bit_expr_value(bits, select)? {
                then
            } else {
                otherwise
            };
            bit_expr_value(bits, chosen)?
        }
    })
}

/// A Liberty expression of one instance, once every name it reads is known.
/// A state symbol reads the state value named after the instance.
fn cell_expr_value(
    bits: &[Option<bool>],
    cell: &Cell,
    instance: &str,
    pins: &[PinConnection],
    state: &Values,
    expr: &Expr,
) -> Option<bool> {
    let depth = cell.pins().count();
    pin_expr_value(bits, cell, instance, pins, state, expr, depth)
}

/// [`cell_expr_value`], entering at most `depth` functions of other pins.
fn pin_expr_value(
    bits: &[Option<bool>],
    cell: &Cell,
    instance: &str,
    pins: &[PinConnection],
    state: &Values,
    expr: &Expr,
    depth: usize,
) -> Option<bool> {
    let read = |name: &str| match cell.resolve(name)? {
        Reference::State(element) => {
            let held = digits(state.get(instance)?, 1).ok()?;
            Some(held[0] == (element.symbols()[0] == name))
        }
        // A pin with a function has that value whether or not it is tied to
        // a net.
        Reference::Pin(pin) => match pin.function() {
            Some(function) => pin_expr_value(
                bits,
                cell,
                instance,
                pins,
                state,
                function,
                depth.checked_sub(1)?,
            ),
            None => {
                let connection = pins.iter().find(|connection| connection.pin == name)?;
                signal_value(bits, *connection.bits.first()?)
            }
        },
    };
    let known = expr.supports().into_iter().all(|name| read(name).is_some());
    known.then(|| expr.evaluate(|name| read(name).expect("every support is known")))
}

/// The complement of a one-bit value.
pub fn complement(value: &str) -> Result<String, EvalError> {
    Ok(sized(&[!digits(value, 1)?[0]]))
}

/// Replays a witness of the checker: both sides are evaluated under its
/// assignment, each with its own state and at its own endpoint
/// ([`Witness::revised_endpoint`]), and the two must take the values it
/// reports, which must differ.
pub fn replay_witness(
    gold: &Evaluator<'_>,
    gate: &Evaluator<'_>,
    witness: &Witness,
) -> Result<(), ReplayError> {
    let gold_bits = gold
        .settle(&witness.inputs, &witness.state)
        .map_err(|error| ReplayError::Gold(error.to_string()))?;
    let gate_state = witness.revised_state();
    let (gate_endpoint, complemented) = witness.revised_endpoint();
    let gate_bits = gate
        .settle(&witness.inputs, gate_state)
        .map_err(|error| ReplayError::Gate(error.to_string()))?;
    let gold_value = gold
        .endpoint_value(&gold_bits, &witness.state, &witness.endpoint)
        .map_err(|error| ReplayError::Gold(error.to_string()))?;
    let gate_value = gate
        .endpoint_value(&gate_bits, gate_state, &gate_endpoint)
        .and_then(|value| {
            if complemented {
                complement(&value)
            } else {
                Ok(value)
            }
        })
        .map_err(|error| ReplayError::Gate(error.to_string()))?;
    if gold_value != witness.gold || gate_value != witness.gate {
        return Err(ReplayError::Values {
            gold: gold_value,
            gate: gate_value,
        });
    }
    if gold_value == gate_value {
        return Err(ReplayError::Equal { value: gold_value });
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayError {
    Gold(String),
    Gate(String),
    /// The endpoint takes other values than the witness reports.
    Values {
        gold: String,
        gate: String,
    },
    /// The endpoint takes the reported values, which are equal.
    Equal {
        value: String,
    },
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReplayError::Gold(reason) => {
                write!(f, "the reference side does not evaluate: {reason}")
            }
            ReplayError::Gate(reason) => write!(f, "the gate side does not evaluate: {reason}"),
            ReplayError::Values { gold, gate } => write!(
                f,
                "the endpoint evaluates to {gold} and {gate}, not the reported values"
            ),
            ReplayError::Equal { value } => write!(
                f,
                "the endpoint evaluates to {value} on both sides, which do not differ"
            ),
        }
    }
}

impl std::error::Error for ReplayError {}

#[cfg(test)]
mod tests {
    use super::*;
    use formal_lec::frontend::liberty::Library;
    use formal_lec::frontend::verilog::Design;

    const CELLS: &str = r#"library ( cells ) {
        cell ( INV ) { pin ( A ) { direction : input; } pin ( Y ) { direction : output; function : "!A"; } }
        cell ( ND2 ) { pin ( A ) { direction : input; } pin ( B ) { direction : input; }
            pin ( Y ) { direction : output; function : "!(A & B)"; } }
        cell ( DFF ) {
            ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN"; }
            pin ( D ) { direction : input; } pin ( CK ) { direction : input; } pin ( RN ) { direction : input; }
            pin ( Q ) { direction : output; function : "IQ"; } pin ( QN ) { direction : output; function : "IQN"; }
        }
    }"#;

    fn evaluator(source: &str) -> Evaluator<'static> {
        let (design, library) = Box::leak(Box::new((
            Design::parse(source).expect("the netlist parses"),
            Library::parse(CELLS).expect("the library parses"),
        )));
        Evaluator::new(design.module("m").expect("the module"), library)
    }

    #[test]
    fn evaluates_cells_gates_and_assignments_from_the_library() {
        let gold = evaluator(
            "module m (input a, input b, output y);
                wire n; assign n = a & b; INV u0 (.A(n), .Y(y));
            endmodule",
        );
        let gate = evaluator(
            "module m (input a, input b, output y);
                wire n; ND2 u0 (.A(a), .B(b), .Y(n)); assign y = n;
            endmodule",
        );
        let other = evaluator(
            "module m (input a, input b, output y);
                wire n; ND2 u0 (.A(a), .B(a), .Y(n)); assign y = n;
            endmodule",
        );
        let assignment = |a: &str, b: &str| -> Values {
            [
                ("a".to_owned(), a.to_owned()),
                ("b".to_owned(), b.to_owned()),
            ]
            .into_iter()
            .collect()
        };
        let inputs = assignment("1'b1", "1'b1");
        assert_eq!(
            gold.output_values(&inputs, &Values::new()).unwrap()["y"],
            "1'b0"
        );
        assert_eq!(
            gate.output_values(&inputs, &Values::new()).unwrap()["y"],
            "1'b0"
        );
        assert_eq!(
            other.output_values(&inputs, &Values::new()).unwrap()["y"],
            "1'b0"
        );
        for (a, b) in [
            ("1'b0", "1'b0"),
            ("1'b0", "1'b1"),
            ("1'b1", "1'b0"),
            ("1'b1", "1'b1"),
        ] {
            let inputs = assignment(a, b);
            assert!(gold
                .difference(&gate, &inputs, &Values::new())
                .unwrap()
                .is_none());
        }
        let inputs = assignment("1'b1", "1'b0");
        assert_eq!(
            gold.difference(&other, &inputs, &Values::new()).unwrap(),
            Some((
                Endpoint {
                    kind: EndpointKind::Output,
                    name: "y".to_owned()
                },
                "1'b1".to_owned(),
                "1'b0".to_owned()
            ))
        );
    }

    #[test]
    fn reads_the_state_through_both_symbols_and_names_every_endpoint() {
        let source = "module m (input d, input ck, input rn, output q, output qn);
            DFF r0 (.D(d), .CK(ck), .RN(rn), .Q(q), .QN(qn));
        endmodule";
        let side = evaluator(source);
        assert!(side.sequential().unwrap());
        assert_eq!(
            side.endpoints()
                .unwrap()
                .iter()
                .map(|endpoint| (endpoint.kind, endpoint.name.as_str()))
                .collect::<Vec<_>>(),
            [
                (EndpointKind::Output, "q"),
                (EndpointKind::Output, "qn"),
                (EndpointKind::NextState, "r0"),
                (EndpointKind::ClockedOn, "r0"),
                (EndpointKind::Clear, "r0"),
            ]
        );
        let inputs: Values = [
            ("d".to_owned(), "1'b1".to_owned()),
            ("ck".to_owned(), "1'b1".to_owned()),
            ("rn".to_owned(), "1'b1".to_owned()),
        ]
        .into_iter()
        .collect();
        let state: Values = [("r0".to_owned(), "1'b0".to_owned())].into_iter().collect();
        let outputs = side.output_values(&inputs, &state).unwrap();
        assert_eq!(outputs["q"], "1'b0");
        assert_eq!(outputs["qn"], "1'b1");
        let bits = side.settle(&inputs, &state).unwrap();
        assert_eq!(
            side.endpoint_value(
                &bits,
                &state,
                &Endpoint {
                    kind: EndpointKind::NextState,
                    name: "r0".to_owned()
                }
            )
            .unwrap(),
            "1'b1"
        );
        let short: Values = [("a".to_owned(), "1'b0".to_owned())].into_iter().collect();
        assert!(matches!(
            side.settle(&short, &state),
            Err(EvalError::Inputs { .. })
        ));
    }

    #[test]
    fn a_connection_by_position_is_an_error_wherever_state_is_asked_for() {
        let side =
            evaluator("module m (input d, input ck, output q); DFF r0 (d, ck, q); endmodule");
        let error = EvalError::Positional {
            instance: "r0".to_owned(),
        };
        assert_eq!(side.sequential(), Err(error.clone()));
        assert_eq!(side.endpoints().unwrap_err(), error);
    }

    #[test]
    fn a_bit_that_does_not_settle_is_an_error_not_a_value() {
        let side = evaluator("module m (input a, output y, output z); assign y = ~a; endmodule");
        let inputs: Values = [("a".to_owned(), "1'b0".to_owned())].into_iter().collect();
        assert!(matches!(
            side.output_values(&inputs, &Values::new()),
            Err(EvalError::Unsettled { name }) if name == "z"
        ));
        assert_eq!(digits("2'b01", 2).unwrap(), vec![false, true]);
        assert!(digits("2'b0", 2).is_err());
        assert!(digits("2'b0x", 2).is_err());
        assert!(digits("1'h1", 1).is_err());
    }
}
