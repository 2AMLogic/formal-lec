//! The combinational checker against original netlist pairs.
//!
//! Every verdict is cross-checked by an evaluator of this file that shares
//! nothing with the checker: it reads the parsed netlist and the library
//! directly and retries each statement until no bit changes, with no graph
//! and no solver. A witness is replayed on it, and a pair reported equal is
//! sampled on it.

// The helpers wrap `certify`, whose `Err` is the whole report by value.
#![allow(clippy::result_large_err)]

use std::collections::{BTreeMap, BTreeSet};

use formal_lec::frontend::liberty::{Cell, Expr, Library, Reference, Sequential};
use formal_lec::frontend::verilog::{
    BitExpr, Connection, Design, Gate, Module, PinConnection, Signal,
};
use formal_lec::lec::{
    certify, check, check_with, Basis, Certificate, Constraints, Diagnostic, DiagnosticKind,
    Endpoint, EndpointKind, GateEndpoint, Held, Limits, MatchedBy, Miter, Netlist, Options,
    RegisterPair, Registers, Report, Side, Witness,
};
use formal_lec::rup::{self, Rejection};
use formal_lec::sat::{Cnf, Proof, ProofStep};

/// The report of state elements paired with those of the same names.
fn same_named(names: &[&str]) -> Box<Registers> {
    Box::new(Registers {
        total: names.len(),
        pairs: names
            .iter()
            .map(|name| RegisterPair {
                gold: (*name).to_owned(),
                gate: (*name).to_owned(),
                matched_by: MatchedBy::InstanceName,
                net: None,
                complemented: false,
            })
            .collect(),
        ..Registers::default()
    })
}

const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const ADDER8_GOLD: &str = include_str!("../fixtures/lec/adder8_gold.v");
const ADDER8_GATE: &str = include_str!("../fixtures/lec/adder8_gate.v");
const ADDER8_BUG: &str = include_str!("../fixtures/lec/adder8_bug.v");
const ADDER16_GOLD: &str = include_str!("../fixtures/lec/adder16_gold.v");
const ADDER16_GATE: &str = include_str!("../fixtures/lec/adder16_gate.v");
const ROTATOR_GOLD: &str = include_str!("../fixtures/lec/rotator_gold.v");
const ROTATOR_GATE: &str = include_str!("../fixtures/lec/rotator_gate.v");
const SELECT4_GOLD: &str = include_str!("../fixtures/lec/select4_gold.v");
const SELECT4_GATE: &str = include_str!("../fixtures/lec/select4_gate.v");
const COUNTER_GOLD: &str = include_str!("../fixtures/lec/counter_gold.v");
const COUNTER_GATE: &str = include_str!("../fixtures/lec/counter_gate.v");
const COUNTER_BUG: &str = include_str!("../fixtures/lec/counter_bug.v");
const SHIFT_HIER: &str = include_str!("../fixtures/lec/shift_hier.v");
const SHIFT_HIER_BUG: &str = include_str!("../fixtures/lec/shift_hier_bug.v");
/// `SHIFT_HIER` as Yosys 0.67+post writes it after `flatten`, unedited.
const SHIFT_FLAT: &str = include_str!("../fixtures/lec/shift_flat.v");
/// `SHIFT_HIER_BUG`, flattened the same way.
const SHIFT_FLAT_BUG: &str = include_str!("../fixtures/lec/shift_flat_bug.v");

/// Named values as a report writes them: sized binary constants.
type Values = BTreeMap<String, String>;

/// A reference netlist and a netlist under test, each with its library.
struct Case {
    gold: Design,
    gold_cells: Library,
    gate: Design,
    gate_cells: Library,
}

impl Case {
    fn new(gold: &str, gold_cells: &str, gate: &str, gate_cells: &str) -> Self {
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gold_cells: Library::parse(gold_cells).expect("the gold library parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gate_cells: Library::parse(gate_cells).expect("the gate library parses"),
        }
    }

    /// Both netlists in cells of the gold library.
    fn gold_cells(gold: &str, gate: &str) -> Self {
        Self::new(gold, GOLD_CELLS, gate, GOLD_CELLS)
    }

    fn check_tops(&self, gold: Option<&str>, gate: Option<&str>, limits: &Limits) -> Report {
        let gold = Netlist {
            design: &self.gold,
            library: &self.gold_cells,
            top: gold,
        };
        let gate = Netlist {
            design: &self.gate,
            library: &self.gate_cells,
            top: gate,
        };
        check(&gold, &gate, limits)
    }

    fn check_with(&self, limits: &Limits) -> Report {
        self.check_tops(None, None, limits)
    }

    fn check(&self) -> Report {
        self.check_with(&Limits::default())
    }

    /// The report under `sweep`: the simulation seed of the sweeping pass,
    /// or `None` for the graph as it was lowered.
    fn check_sweeping(&self, sweep: Option<u64>) -> Report {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        let options = Options {
            sweep,
            ..Options::default()
        };
        check_with(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &options,
        )
    }

    /// The certificate of the pair under the default options, or the report
    /// that says there is none.
    fn certify(&self) -> Result<Certificate, Report> {
        self.certify_sweeping(Options::default().sweep)
    }

    /// The certificate of the pair under `sweep`, as [`Case::check_sweeping`]
    /// takes it.
    fn certify_sweeping(&self, sweep: Option<u64>) -> Result<Certificate, Report> {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        certify(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &Options {
                sweep,
                ..Options::default()
            },
        )
    }

    /// The witnesses of a report that must say the two netlists differ at
    /// `endpoints` endpoints, each replayed.
    fn differing(&self, endpoints: &[(EndpointKind, &str)]) -> Vec<Witness> {
        let Report::NonEquivalent {
            differing,
            truncated,
            witnesses,
            ..
        } = self.check()
        else {
            panic!("the netlists differ");
        };
        let reported: Vec<(EndpointKind, &str)> = witnesses
            .iter()
            .map(|witness| (witness.endpoint.kind, witness.endpoint.name.as_str()))
            .collect();
        assert_eq!(reported, endpoints);
        assert_eq!((differing, truncated), (endpoints.len(), false));
        for witness in &witnesses {
            self.replay(witness);
        }
        witnesses
    }

    /// Evaluates both netlists under the assignment of `witness` and
    /// confirms the values it reports, and that they differ. The outputs of
    /// the black boxes are what the witness gives them.
    fn replay(&self, witness: &Witness) {
        let value = |design: &Design, cells: &Library| {
            let module = &design.modules()[0];
            let bits = settle(
                module,
                cells,
                &witness.inputs,
                &witness.state,
                &witness.black_boxes,
            );
            endpoint_value(module, cells, &bits, &witness.state, &witness.endpoint)
        };
        let gold = value(&self.gold, &self.gold_cells);
        let gate = value(&self.gate, &self.gate_cells);
        assert_eq!((&gold, &gate), (&witness.gold, &witness.gate));
        assert_ne!(gold, gate, "{:?} does not differ", witness.endpoint);
    }

    /// Evaluates both netlists under `samples` pseudorandom assignments and
    /// confirms that every endpoint agrees on each.
    fn agrees_on_samples(&self, samples: usize) {
        let (gold, gate) = (&self.gold.modules()[0], &self.gate.modules()[0]);
        let mut endpoints = endpoints_of(gold, &self.gold_cells);
        endpoints.extend(endpoints_of(gate, &self.gate_cells));
        let mut seed = 0x5eed_u64;
        let mut draw = |width: usize| {
            let bits: Vec<bool> = (0..width)
                .map(|_| {
                    seed = seed
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1_442_695_040_888_963_407);
                    seed >> 40 & 1 == 1
                })
                .collect();
            sized(&bits)
        };
        for _ in 0..samples {
            let inputs: Values = gold
                .inputs()
                .map(|net| (net.name().to_owned(), draw(net.width())))
                .collect();
            let state: Values = state_names(gold, &self.gold_cells)
                .into_iter()
                .map(|name| (name, draw(1)))
                .collect();
            let gold_bits = settle(gold, &self.gold_cells, &inputs, &state, &BTreeMap::new());
            let gate_bits = settle(gate, &self.gate_cells, &inputs, &state, &BTreeMap::new());
            for endpoint in &endpoints {
                assert_eq!(
                    endpoint_value(gold, &self.gold_cells, &gold_bits, &state, endpoint),
                    endpoint_value(gate, &self.gate_cells, &gate_bits, &state, endpoint),
                    "{endpoint:?} under {inputs:?} and {state:?}"
                );
            }
        }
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
fn digits(value: &str, width: usize) -> Vec<bool> {
    let (size, digits) = value.split_once("'b").expect("a sized binary constant");
    assert_eq!(size.parse(), Ok(width), "the size of {value}");
    assert_eq!(digits.len(), width, "the digits of {value}");
    digits
        .chars()
        .map(|digit| match digit {
            '0' => false,
            '1' => true,
            _ => panic!("{value} holds a digit that is not binary"),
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
    let read = |name: &str| match cell.resolve(name)? {
        Reference::State(element) => {
            let held = digits(&state[instance], 1)[0];
            Some(held == (element.symbols()[0] == name))
        }
        Reference::Pin(pin) => match pin.function() {
            Some(function) => cell_expr_value(bits, cell, instance, pins, state, function),
            None => {
                let connection = pins.iter().find(|connection| connection.pin == name)?;
                signal_value(bits, *connection.bits.first()?)
            }
        },
    };
    let known = expr.supports().into_iter().all(|name| read(name).is_some());
    known.then(|| expr.evaluate(|name| read(name).expect("every support is known")))
}

/// The value of every bit of `module` under an assignment: each statement
/// is retried until no further bit becomes known. `inputs` must name
/// exactly the input ports, and `state` every state element that is read.
/// `black_boxes` gives the value of each output pin of each black box
/// instance, by `instance.pin`; a pin it names drives its net from it,
/// whatever its cell's function says.
fn settle(
    module: &Module,
    cells: &Library,
    inputs: &Values,
    state: &Values,
    black_boxes: &Values,
) -> Vec<Option<bool>> {
    let ports: BTreeSet<&str> = module.inputs().map(|net| net.name()).collect();
    let named: BTreeSet<&str> = inputs.keys().map(String::as_str).collect();
    assert_eq!(named, ports, "an assignment names every input port");
    let mut bits = vec![None; module.bit_count() as usize];
    for net in module.inputs() {
        for (bit, value) in net.bits().zip(digits(&inputs[net.name()], net.width())) {
            bits[bit.index() as usize] = Some(value);
        }
    }
    loop {
        let known = bits.iter().flatten().count();
        for connection in module.connections() {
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
                    for connection in pins {
                        // A black box output: the value the witness gives it.
                        if let Some(value) = black_boxes.get(&format!("{name}.{}", connection.pin))
                        {
                            for (signal, value) in connection
                                .bits
                                .iter()
                                .zip(digits(value, connection.bits.len()))
                            {
                                let Signal::Net(target) = signal else {
                                    continue;
                                };
                                bits[target.index() as usize] = Some(value);
                            }
                        }
                    }
                    let Some(cell) = cells.cell(cell) else {
                        continue;
                    };
                    for connection in pins {
                        let pin = cell.pin(&connection.pin).expect("a fixture pin exists");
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
                Connection::Positional { .. } => {
                    unreachable!("a fixture connects a cell by name")
                }
            }
        }
        if bits.iter().flatten().count() == known {
            return bits;
        }
    }
}

/// The instances of `module` that hold one state element, by name.
fn state_elements<'a>(
    module: &'a Module,
    cells: &'a Library,
) -> BTreeMap<&'a str, (&'a Cell, &'a [PinConnection], &'a Sequential)> {
    let mut elements = BTreeMap::new();
    for connection in module.connections() {
        if let Connection::Instance { name, cell, pins } = connection {
            let cell = cells.cell(cell).expect("a fixture cell is in its library");
            if let [element] = cell.sequential() {
                elements.insert(name.as_str(), (cell, pins.as_slice(), element));
            }
        }
    }
    elements
}

fn state_names(module: &Module, cells: &Library) -> Vec<String> {
    state_elements(module, cells)
        .into_keys()
        .map(str::to_owned)
        .collect()
}

/// The expression of a state element that an endpoint kind compares.
fn control(element: &Sequential, kind: EndpointKind) -> Option<&Expr> {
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

/// Every endpoint a module offers: its outputs, and each expression that
/// each of its state elements gives.
fn endpoints_of(module: &Module, cells: &Library) -> BTreeSet<Endpoint> {
    let mut endpoints: BTreeSet<Endpoint> = module
        .outputs()
        .map(|net| Endpoint {
            kind: EndpointKind::Output,
            name: net.name().to_owned(),
        })
        .collect();
    for (name, (_, _, element)) in state_elements(module, cells) {
        for kind in [
            EndpointKind::NextState,
            EndpointKind::ClockedOn,
            EndpointKind::DataIn,
            EndpointKind::Enable,
            EndpointKind::Clear,
            EndpointKind::Preset,
        ] {
            if control(element, kind).is_some() {
                endpoints.insert(Endpoint {
                    kind,
                    name: name.to_owned(),
                });
            }
        }
    }
    endpoints
}

/// The value of one endpoint in a settled module. An expression the cell
/// does not give is the constant 0.
fn endpoint_value(
    module: &Module,
    cells: &Library,
    bits: &[Option<bool>],
    state: &Values,
    endpoint: &Endpoint,
) -> String {
    if endpoint.kind == EndpointKind::Output {
        let net = module.net(&endpoint.name).expect("the output exists");
        let word: Vec<bool> = net
            .bits()
            .map(|bit| bits[bit.index() as usize].expect("every output bit settles"))
            .collect();
        return sized(&word);
    }
    if endpoint.kind == EndpointKind::BlackBoxInput {
        // The bits the instance ties to the pin, most significant first.
        let (instance, pin) = endpoint
            .name
            .rsplit_once('.')
            .expect("an instance and a pin");
        let connection = module
            .connections()
            .iter()
            .find_map(|connection| match connection {
                Connection::Instance { name, pins, .. } if name == instance => {
                    pins.iter().find(|connection| connection.pin == pin)
                }
                _ => None,
            })
            .expect("the black box instance connects the pin");
        let word: Vec<bool> = connection
            .bits
            .iter()
            .map(|&signal| signal_value(bits, signal).expect("every pin bit settles"))
            .collect();
        return sized(&word);
    }
    let elements = state_elements(module, cells);
    let (cell, pins, element) = elements[endpoint.name.as_str()];
    let value = control(element, endpoint.kind).is_some_and(|expr| {
        cell_expr_value(bits, cell, &endpoint.name, pins, state, expr)
            .expect("every bit a state element reads settles")
    });
    sized(&[value])
}

fn diagnostic(kind: DiagnosticKind, side: Option<Side>, name: &str, detail: &str) -> Diagnostic {
    Diagnostic {
        kind,
        side,
        name: name.to_owned(),
        detail: detail.to_owned(),
    }
}

/// The diagnostics of a report that must give no verdict and list all of
/// them.
fn diagnostics(report: Report) -> Vec<Diagnostic> {
    let Report::Unknown {
        total,
        truncated,
        diagnostics,
        limit: None,
        ..
    } = report
    else {
        panic!("{report:?} gives a verdict");
    };
    assert_eq!((total, truncated), (diagnostics.len(), false));
    diagnostics
}

#[test]
fn proves_refactored_adders_of_8_and_16_bits_equivalent() {
    for (gold, gate) in [(ADDER8_GOLD, ADDER8_GATE), (ADDER16_GOLD, ADDER16_GATE)] {
        let case = Case::new(gold, GOLD_CELLS, gate, GATE_CELLS);
        assert_eq!(
            case.check(),
            Report::Equivalent {
                registers: Default::default(),
                endpoints: 2,
                constraints: Constraints::default()
            }
        );
        case.agrees_on_samples(48);
    }
}

#[test]
fn proves_a_barrel_rotator_with_refactored_control_equivalent() {
    let case = Case::gold_cells(ROTATOR_GOLD, ROTATOR_GATE);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 2,
            constraints: Constraints::default()
        }
    );
    case.agrees_on_samples(96);
}

#[test]
fn proves_netlists_in_cells_of_different_libraries_equivalent() {
    let case = Case::new(SELECT4_GOLD, GOLD_CELLS, SELECT4_GATE, GATE_CELLS);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 3,
            constraints: Constraints::default()
        }
    );
    case.agrees_on_samples(96);

    // The verdict rests on the functions of the cells, not on their names:
    // with the selector NAND read as a NOR, the same two netlists differ.
    let swapped = GATE_CELLS.replace(r#"function : "(A1 A2)'""#, r#"function : "(A1 + A2)'""#);
    let case = Case::new(SELECT4_GOLD, GOLD_CELLS, SELECT4_GATE, &swapped);
    case.differing(&[
        (EndpointKind::Output, "y"),
        (EndpointKind::Output, "par"),
        (EndpointKind::Output, "any"),
    ]);
}

#[test]
fn proves_a_counter_equivalent_at_its_outputs_and_state_elements() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    // Two outputs, and the next state, clock and clear of four flip-flops.
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: same_named(&["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"]),
            endpoints: 14,
            constraints: Constraints::default()
        }
    );
    case.agrees_on_samples(128);
}

#[test]
fn finds_and_replays_a_fault_at_primary_outputs() {
    let case = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_BUG, GATE_CELLS);
    let witnesses = case.differing(&[
        (EndpointKind::Output, "sum"),
        (EndpointKind::Output, "cout"),
    ]);
    for witness in &witnesses {
        let names: Vec<&str> = witness.inputs.keys().map(String::as_str).collect();
        assert_eq!(names, ["a", "b", "cin"]);
        assert!(witness.state.is_empty());
    }
}

#[test]
fn finds_and_replays_every_single_cell_fault_of_the_mapped_adder() {
    // Each NAND of the mapped adder in turn becomes a NOR.
    let cells: Vec<usize> = ADDER8_GATE
        .match_indices("nd2 ")
        .map(|(at, _)| at)
        .collect();
    assert_eq!(cells.len(), 24);
    for at in cells {
        let mut faulty = ADDER8_GATE.to_owned();
        faulty.replace_range(at..at + 3, "nr2");
        let case = Case::new(ADDER8_GOLD, GOLD_CELLS, &faulty, GATE_CELLS);
        let Report::NonEquivalent {
            differing,
            witnesses,
            ..
        } = case.check()
        else {
            panic!("the fault at byte {at} changes the sum");
        };
        assert_eq!(differing, witnesses.len());
        for witness in &witnesses {
            case.replay(witness);
        }
    }
}

#[test]
fn finds_and_replays_faults_in_next_state_expressions() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let witnesses = case.differing(&[
        (EndpointKind::Output, "wrap"),
        (EndpointKind::NextState, "count_reg_2"),
        (EndpointKind::NextState, "count_reg_3"),
    ]);
    for witness in &witnesses {
        let inputs: Vec<&str> = witness.inputs.keys().map(String::as_str).collect();
        let state: Vec<&str> = witness.state.keys().map(String::as_str).collect();
        assert_eq!(inputs, ["clk", "en", "rst_n"]);
        assert_eq!(
            state,
            ["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"]
        );
    }

    // A fault that no primary output shows: bit 0 holds when it should
    // toggle.
    let swapped = COUNTER_GATE.replace(".I0(count[0]), .I1(qn[0])", ".I0(qn[0]), .I1(count[0])");
    assert_ne!(swapped, COUNTER_GATE);
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, &swapped, GATE_CELLS);
    case.differing(&[(EndpointKind::NextState, "count_reg_0")]);
}

#[test]
fn compares_the_clock_and_the_clear_of_a_state_element() {
    let clock = COUNTER_GATE.replace(
        "count_reg_1 (.D(nxt[1]), .CP(clk)",
        "count_reg_1 (.D(nxt[1]), .CP(en)",
    );
    assert_ne!(clock, COUNTER_GATE);
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, &clock, GATE_CELLS);
    case.differing(&[(EndpointKind::ClockedOn, "count_reg_1")]);

    let clear = COUNTER_GATE.replace(
        "count_reg_3 (.D(nxt[3]), .CP(clk), .CDN(rst_n)",
        "count_reg_3 (.D(nxt[3]), .CP(clk), .CDN(1'b1)",
    );
    assert_ne!(clear, COUNTER_GATE);
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, &clear, GATE_CELLS);
    let witnesses = case.differing(&[(EndpointKind::Clear, "count_reg_3")]);
    assert_eq!(witnesses[0].inputs["rst_n"], "1'b0");
    assert_eq!(
        (witnesses[0].gold.as_str(), witnesses[0].gate.as_str()),
        ("1'b1", "1'b0")
    );
}

#[test]
fn reads_a_clear_that_one_side_lacks_as_tied_off() {
    let gold = "module m (input d, input clk, input rst_n, output q);
        DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    endmodule";
    let tied = gold.replace(".RN(rst_n)", ".RN(1'b1)");
    let gate = "module m (input d, input clk, input rst_n, output q);
        dfq r (.D(d), .CP(clk), .Q(q));
    endmodule";

    // The output, and the next state, clock and clear of the flip-flop.
    let case = Case::new(&tied, GOLD_CELLS, gate, GATE_CELLS);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: same_named(&["r"]),
            endpoints: 4,
            constraints: Constraints::default()
        }
    );

    let case = Case::new(gold, GOLD_CELLS, gate, GATE_CELLS);
    let witnesses = case.differing(&[(EndpointKind::Clear, "r")]);
    assert_eq!(witnesses[0].inputs["rst_n"], "1'b0");
}

#[test]
fn compares_the_data_and_the_enable_of_a_latch() {
    let gold = "module m (input d, input g, input h, output q);
        wire both;
        AND2 u (.A(g), .B(h), .Y(both));
        LATCH l (.D(d), .G(both), .Q(q));
    endmodule";
    let gate = "module m (input d, input g, input h, output q);
        wire some, none;
        nd2 u (.A1(h), .A2(g), .ZN(none));
        inv1 v (.I(none), .ZN(some));
        latq l (.D(d), .E(some), .Q(q));
    endmodule";
    let case = Case::new(gold, GOLD_CELLS, gate, GATE_CELLS);
    // The output, and the data and the enable of the latch.
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: same_named(&["l"]),
            endpoints: 3,
            constraints: Constraints::default()
        }
    );
    case.agrees_on_samples(16);

    let faulty = gate.replace(".E(some)", ".E(none)");
    let case = Case::new(gold, GOLD_CELLS, &faulty, GATE_CELLS);
    case.differing(&[(EndpointKind::Enable, "l")]);

    let faulty = gate.replace(".D(d)", ".D(q)");
    let case = Case::new(gold, GOLD_CELLS, &faulty, GATE_CELLS);
    let witnesses = case.differing(&[(EndpointKind::DataIn, "l")]);
    // The data of the faulty latch is its own state, so the two differ
    // where the input and the state do.
    assert_ne!(witnesses[0].inputs["d"], witnesses[0].state["l"]);
}

#[test]
fn reports_ports_of_differing_width_by_name() {
    let case = Case::gold_cells(
        "module m (input [3:0] a, input b, output [3:0] y, output z);
            assign y = a;
            assign z = b;
        endmodule",
        "module m (input [2:0] a, input b, output [4:0] y, output z);
            assign y[2:0] = a;
            assign y[4:3] = 2'b00;
            assign z = b;
        endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [
            diagnostic(
                DiagnosticKind::PortWidth,
                None,
                "a",
                "gold is 4 bits wide and gate is 3"
            ),
            diagnostic(
                DiagnosticKind::PortWidth,
                None,
                "y",
                "gold is 4 bits wide and gate is 5"
            ),
        ]
    );
}

#[test]
fn matches_buses_of_equal_width_from_the_most_significant_end() {
    let case = Case::gold_cells(
        "module m (input [3:0] a, output [3:0] y); assign y = a; endmodule",
        "module m (input [0:3] a, output [4:1] y); assign y = a; endmodule",
    );
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn reports_unmatched_ports_of_either_side_by_name() {
    let case = Case::gold_cells(
        "module m (input a, input only_gold, output y, output spare);
            assign y = a & only_gold;
            assign spare = a;
        endmodule",
        "module m (input a, input only_gate, output y, output extra);
            assign y = a & only_gate;
            assign extra = a;
        endmodule",
    );
    let no_gate = "the gate netlist has no such port";
    let no_gold = "the gold netlist has no such port";
    assert_eq!(
        diagnostics(case.check()),
        [
            diagnostic(
                DiagnosticKind::UnmatchedInput,
                Some(Side::Gold),
                "only_gold",
                no_gate
            ),
            diagnostic(
                DiagnosticKind::UnmatchedInput,
                Some(Side::Gate),
                "only_gate",
                no_gold
            ),
            diagnostic(
                DiagnosticKind::UnmatchedOutput,
                Some(Side::Gold),
                "spare",
                no_gate
            ),
            diagnostic(
                DiagnosticKind::UnmatchedOutput,
                Some(Side::Gate),
                "extra",
                no_gold
            ),
        ]
    );
}

#[test]
fn reports_unmatched_and_mismatched_state_elements_by_name() {
    let case = Case::gold_cells(
        "module m (input d, input clk, output [2:0] q);
            DFF kept (.D(d), .CK(clk), .Q(q[0]));
            DFF dropped (.D(d), .CK(clk), .Q(q[1]));
            LATCH held (.D(d), .G(clk), .Q(q[2]));
        endmodule",
        "module m (input d, input clk, output [2:0] q);
            DFF kept (.D(d), .CK(clk), .Q(q[0]));
            DFF added (.D(d), .CK(clk), .Q(q[1]));
            DFF held (.D(d), .CK(clk), .Q(q[2]));
        endmodule",
    );
    assert_eq!(
        diagnostics(case.by_name()),
        [
            diagnostic(
                DiagnosticKind::UnmatchedState,
                Some(Side::Gold),
                "dropped",
                "the gate netlist has no such state element"
            ),
            diagnostic(
                DiagnosticKind::UnmatchedState,
                Some(Side::Gate),
                "added",
                "the gold netlist has no such state element"
            ),
            diagnostic(
                DiagnosticKind::StateKind,
                None,
                "held",
                "gold is a latch and gate is a flip-flop"
            ),
        ]
    );
    // `dropped` and `added` drive one net, so by net they are one pair.
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::StateKind,
            None,
            "held",
            "gold is a latch and gate is a flip-flop"
        )]
    );
}

#[test]
fn reports_unresolved_cells_by_instance() {
    let gold = "module m (input a, input b, output y); assign y = a & b; endmodule";
    let gate = "module m (input a, input b, output y);
        wire n, k;
        MYSTERY u7 (.A(a), .Y(n));
        AND2 u5 (.A(n), .B(k), .Y(y));
        MYSTERY u3 (.A(b), .Y(k));
    endmodule";
    let unresolved = |name: &str, detail: &str| {
        diagnostic(
            DiagnosticKind::UnresolvedCell,
            Some(Side::Gate),
            name,
            detail,
        )
    };
    let missing = "`MYSTERY` is not a cell of library `lec_gold_cells`";
    let expected = [unresolved("u3", missing), unresolved("u7", missing)];
    let case = Case::gold_cells(gold, gate);
    assert_eq!(diagnostics(case.check()), expected);

    // Whichever side holds the instances, the report names that side.
    let case = Case::gold_cells(gate, gold);
    let flipped: Vec<Diagnostic> = expected
        .into_iter()
        .map(|found| Diagnostic {
            side: Some(Side::Gold),
            ..found
        })
        .collect();
    assert_eq!(diagnostics(case.check()), flipped);
}

#[test]
fn reports_cells_that_the_library_cannot_give_a_function() {
    let gold = "module m (input [1:0] a, output [1:0] y, output z, output w);
        assign y = a;
        assign z = a[0];
        assign w = a[1];
    endmodule";
    let gate = "module m (input [1:0] a, output [1:0] y, output z, output w);
        BUF wide (.A(a), .Y(y));
        BUF named (.I(a[0]), .Y(z));
        AND2 open (.A(a[1]), .Y(w));
    endmodule";
    let unsupported = |name: &str, detail: &str| {
        diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(Side::Gate),
            name,
            detail,
        )
    };
    let undriven = |name: &str| {
        diagnostic(
            DiagnosticKind::UndrivenNet,
            Some(Side::Gate),
            name,
            "a compared cone reads this bit and nothing drives it",
        )
    };
    assert_eq!(
        diagnostics(Case::gold_cells(gold, gate).check()),
        [
            unsupported("named", "cell `BUF` has no pin `I`"),
            unsupported(
                "wide",
                "pin `A` of cell `BUF` is one bit and is connected to 2"
            ),
            unsupported(
                "wide",
                "pin `Y` of cell `BUF` is one bit and is connected to 2"
            ),
        ]
    );

    // A pin that a cone reads and nothing is tied to surfaces once the
    // structure is sound, with the nets that are left without a driver.
    let gate = gate.replace(".A(a), .Y(y)", ".A(a[1]), .Y(y[1])");
    let gate = gate.replace(".I(a[0])", ".A(a[0])");
    assert_eq!(
        diagnostics(Case::gold_cells(gold, &gate).check()),
        [
            unsupported("open", "input pin `B` of cell `AND2` is not connected"),
            undriven("y[0]"),
        ]
    );
}

#[test]
fn reports_nets_with_several_drivers_none_or_a_loop() {
    let gold =
        "module m (input a, input b, output y, output z); assign y = a; assign z = b; endmodule";
    let gate = "module m (input a, input b, output y, output z);
        wire twice, floating, ring, back;
        BUF u0 (.A(a), .Y(twice));
        BUF u1 (.A(b), .Y(twice));
        AND2 u2 (.A(twice), .B(floating), .Y(y));
        AND2 u3 (.A(b), .B(back), .Y(ring));
        OR2 u4 (.A(ring), .B(a), .Y(back));
        BUF u5 (.A(back), .Y(z));
    endmodule";
    let several = diagnostic(
        DiagnosticKind::MultipleDrivers,
        Some(Side::Gate),
        "twice",
        "more than one gate, assignment, cell output or input port drives this bit",
    );
    assert_eq!(diagnostics(Case::gold_cells(gold, gate).check()), [several]);

    let gate = gate.replace("BUF u1 (.A(b), .Y(twice));", "");
    assert_eq!(
        diagnostics(Case::gold_cells(gold, &gate).check()),
        [
            diagnostic(
                DiagnosticKind::UndrivenNet,
                Some(Side::Gate),
                "floating",
                "a compared cone reads this bit and nothing drives it",
            ),
            diagnostic(
                DiagnosticKind::CombinationalLoop,
                Some(Side::Gate),
                "back",
                "the bit depends on itself through no state element",
            ),
        ]
    );
}

#[test]
fn a_state_element_cuts_a_loop() {
    // The flip-flop feeds its own data through an inverter.
    let gold = "module m (input clk, output q);
        wire n;
        INV u (.A(q), .Y(n));
        DFF r (.D(n), .CK(clk), .Q(q));
    endmodule";
    let gate = "module m (input clk, output q);
        wire n;
        dfqr r (.D(n), .CP(clk), .CDN(1'b1), .Q(q), .QN(n));
    endmodule";
    let case = Case::new(gold, GOLD_CELLS, gate, GATE_CELLS);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: same_named(&["r"]),
            endpoints: 4,
            constraints: Constraints::default()
        }
    );
    case.agrees_on_samples(8);
}

#[test]
fn selects_the_compared_module() {
    let two = "module left (input a, output y); assign y = a; endmodule
        module right (input a, output y); assign y = ~a; endmodule";
    let one = "module only (input a, output y); assign y = ~a; endmodule";
    let case = Case::gold_cells(two, one);
    let candidate = |name: &str| {
        diagnostic(
            DiagnosticKind::TopModule,
            Some(Side::Gold),
            name,
            "one of 2 modules that no other module instantiates; name the module to compare",
        )
    };
    assert_eq!(
        diagnostics(case.check()),
        [candidate("left"), candidate("right")]
    );
    assert_eq!(
        diagnostics(case.check_tops(Some("middle"), Some("only"), &Limits::default())),
        [diagnostic(
            DiagnosticKind::TopModule,
            Some(Side::Gold),
            "middle",
            "the design has no module of this name"
        )]
    );
    let limits = Limits::default();
    assert_eq!(
        case.check_tops(Some("right"), None, &limits),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
    assert!(matches!(
        case.check_tops(Some("left"), None, &limits),
        Report::NonEquivalent { differing: 1, .. }
    ));
}

#[test]
fn serializes_each_verdict_as_deterministic_json() {
    let gold = "module m (input a, input clk, output y);
        wire n;
        AND2 u (.A(a), .B(y), .Y(n));
        DFF r (.D(n), .CK(clk), .Q(y));
    endmodule";
    let equal = Case::gold_cells(gold, gold).check();
    assert_eq!(
        equal.to_json(),
        r#"{"verdict":"equivalent","endpoints":3,"registers":{"total":1,"by_net_name":0,"complemented":0,"truncated":false,"pairs":[{"gold":"r","gate":"r","matched_by":"instance_name","complemented":false}]}}"#
    );

    // The next state is 1 on one assignment alone, so the witness is fixed.
    let gate = gold.replace(".D(n)", ".D(1'b0)");
    let case = Case::gold_cells(gold, &gate);
    let differing = case.check();
    assert_eq!(
        differing.to_json(),
        concat!(
            r#"{"verdict":"non_equivalent","endpoints":3,"differing":1,"truncated":false,"#,
            r#""witnesses":[{"endpoint":{"kind":"next_state","name":"r"},"#,
            r#""inputs":{"a":"1'b1","clk":"1'b0"},"state":{"r":"1'b1"},"#,
            r#""gold":"1'b1","gate":"1'b0"}],"registers":{"total":1,"by_net_name":0,"#,
            r#""complemented":0,"truncated":false,"pairs":[{"gold":"r","gate":"r","#,
            r#""matched_by":"instance_name","complemented":false}]}}"#
        )
    );
    case.differing(&[(EndpointKind::NextState, "r")]);

    let gate = gold
        .replace("output y", "output z")
        .replace(".Q(y)", ".Q(z)");
    let unknown = Case::gold_cells(gold, &gate.replace(".B(y)", ".B(z)")).check();
    assert_eq!(
        unknown.to_json(),
        concat!(
            r#"{"verdict":"unknown","total":2,"truncated":false,"diagnostics":["#,
            r#"{"kind":"unmatched_output","side":"gold","name":"y","#,
            r#""detail":"the gate netlist has no such port"},"#,
            r#"{"kind":"unmatched_output","side":"gate","name":"z","#,
            r#""detail":"the gold netlist has no such port"}]}"#
        )
    );

    for report in [equal, differing, unknown] {
        let json = report.to_json();
        assert_eq!(serde_json::from_str::<Report>(&json).unwrap(), report);
    }
    let width = Case::gold_cells(
        "module m (input a, output y); assign y = a; endmodule",
        "module m (input [1:0] a, output y); assign y = a[0]; endmodule",
    );
    assert_eq!(
        width.check().to_json(),
        concat!(
            r#"{"verdict":"unknown","total":1,"truncated":false,"diagnostics":["#,
            r#"{"kind":"port_width","side":null,"name":"a","#,
            r#""detail":"gold is 1 bits wide and gate is 2"}]}"#
        )
    );
}

#[test]
fn a_witness_carries_every_input_and_state_value_at_full_width() {
    let case = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_BUG, GATE_CELLS);
    let json = case.check().to_json();
    let report: serde_json::Value = serde_json::from_str(&json).unwrap();
    let witnesses = report["witnesses"].as_array().unwrap();
    assert_eq!(witnesses.len(), 2);
    for witness in witnesses {
        let inputs = witness["inputs"].as_object().unwrap();
        let widths: Vec<(&str, usize)> = inputs
            .iter()
            .map(|(name, value)| {
                let value = value.as_str().unwrap();
                let (size, digits) = value.split_once("'b").unwrap();
                assert_eq!(size.parse(), Ok(digits.len()));
                assert!(digits.bytes().all(|digit| matches!(digit, b'0' | b'1')));
                (name.as_str(), digits.len())
            })
            .collect();
        assert_eq!(widths, [("a", 8), ("b", 8), ("cin", 1)]);
        assert_eq!(witness["state"], serde_json::json!({}));
        let width = if witness["endpoint"]["name"] == "sum" {
            8
        } else {
            1
        };
        for side in ["gold", "gate"] {
            digits(witness[side].as_str().unwrap(), width);
        }
        assert_eq!(witness["endpoint"]["kind"], "output");
    }

    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let Report::NonEquivalent { witnesses, .. } = case.check() else {
        panic!("the faulty counter differs");
    };
    for witness in &witnesses {
        for name in ["clk", "en", "rst_n"] {
            digits(&witness.inputs[name], 1);
        }
        for name in ["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"] {
            digits(&witness.state[name], 1);
        }
        assert_eq!((witness.inputs.len(), witness.state.len()), (3, 4));
    }
}

#[test]
fn cuts_witnesses_at_the_limit_and_says_so() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let Report::NonEquivalent {
        witnesses: all,
        differing: 3,
        truncated: false,
        ..
    } = case.check()
    else {
        panic!("the faulty counter differs at three endpoints");
    };
    for limit in 0..5 {
        let limits = Limits {
            witnesses: limit,
            ..Limits::default()
        };
        let kept = limit.min(3);
        assert_eq!(
            case.check_with(&limits),
            Report::NonEquivalent {
                registers: same_named(&[
                    "count_reg_0",
                    "count_reg_1",
                    "count_reg_2",
                    "count_reg_3"
                ]),
                endpoints: 14,
                differing: 3,
                truncated: limit < 3,
                witnesses: all[..kept].to_vec(),
                constraints: Constraints::default(),
            }
        );
    }
    let limits = Limits {
        witnesses: 1,
        ..Limits::default()
    };
    let json: serde_json::Value =
        serde_json::from_str(&case.check_with(&limits).to_json()).unwrap();
    assert_eq!(json["truncated"], true);
    assert_eq!(json["differing"], 3);
    assert_eq!(json["witnesses"].as_array().unwrap().len(), 1);
}

#[test]
fn cuts_diagnostics_at_the_limit_and_says_so() {
    let gold = "module m (input a, output y); assign y = a; endmodule";
    let gate = "module m (input a, output y);
        wire [4:0] n;
        GONE u4 (.A(a), .Y(n[4]));
        GONE u0 (.A(a), .Y(n[0]));
        GONE u3 (.A(a), .Y(n[3]));
        GONE u1 (.A(a), .Y(n[1]));
        GONE u2 (.A(a), .Y(n[2]));
        assign y = n[0];
    endmodule";
    let case = Case::gold_cells(gold, gate);
    let all = diagnostics(case.check());
    let names: Vec<&str> = all.iter().map(|found| found.name.as_str()).collect();
    assert_eq!(names, ["u0", "u1", "u2", "u3", "u4"]);
    for limit in 0..7 {
        let limits = Limits {
            diagnostics: limit,
            ..Limits::default()
        };
        let kept = limit.min(5);
        assert_eq!(
            case.check_with(&limits),
            Report::Unknown {
                total: 5,
                truncated: limit < 5,
                diagnostics: all[..kept].to_vec(),
                limit: None,
                constraints: Default::default(),
            }
        );
    }
}

#[test]
fn gives_the_same_report_every_time() {
    for (gold, gate) in [
        (ADDER8_GOLD, ADDER8_BUG),
        (COUNTER_GOLD, COUNTER_BUG),
        (COUNTER_GOLD, COUNTER_GATE),
    ] {
        let case = Case::new(gold, GOLD_CELLS, gate, GATE_CELLS);
        let again = Case::new(gold, GOLD_CELLS, gate, GATE_CELLS);
        assert_eq!(case.check().to_json(), again.check().to_json());
    }
}

#[test]
fn lowers_every_gate_primitive_at_any_number_of_terminals() {
    let gold = "module m (input a, input b, input c, output [8:0] y);
        and  (y[0], a, b, c);
        nand (y[1], a, b, c);
        or   (y[2], a, b, c);
        nor  (y[3], a, b, c);
        xor  (y[4], a, b, c);
        xnor (y[5], a, b, c);
        not  (y[6], y[7], a);
        buf  (y[8], b);
    endmodule";
    // Each bit of the inverter pair is written out: `~a` assigned to two
    // bits would extend `a` with a zero first and drive a one into the
    // upper bit.
    let gate = "module m (input a, input b, input c, output [8:0] y);
        assign y[0] = a & b & c;
        assign y[1] = ~(a & b & c);
        assign y[2] = a | b | c;
        assign y[3] = ~(a | b | c);
        assign y[4] = a ^ b ^ c;
        assign y[5] = a ^~ b ^ c;
        assign y[7] = ~a;
        assign y[6] = ~a;
        assign y[8] = b;
    endmodule";
    let case = Case::gold_cells(gold, gate);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
    case.agrees_on_samples(32);

    // The one output is one endpoint, however many of its bits differ.
    let faulty = gate
        .replace("y[1] = ~(a & b & c)", "y[1] = a & b & c")
        .replace("y[5] = a ^~ b ^ c", "y[5] = a ^ b ^ c");
    let case = Case::gold_cells(gold, &faulty);
    let witnesses = case.differing(&[(EndpointKind::Output, "y")]);
    digits(&witnesses[0].gold, 9);

    // The width rule the note above describes, seen from the checker.
    let extended = gate.replace(
        "assign y[7] = ~a;\n        assign y[6] = ~a;",
        "assign y[7:6] = ~a;",
    );
    assert_ne!(extended, gate);
    let case = Case::gold_cells(gold, &extended);
    let witnesses = case.differing(&[(EndpointKind::Output, "y")]);
    assert_eq!(witnesses[0].inputs["a"], "1'b1");
}

#[test]
fn separates_outputs_that_are_constants() {
    let case = Case::gold_cells(
        "module m (input a, output y); assign y = a | ~a; endmodule",
        "module m (input a, output y); assign y = a & ~a; endmodule",
    );
    let witnesses = case.differing(&[(EndpointKind::Output, "y")]);
    assert_eq!(
        (witnesses[0].gold.as_str(), witnesses[0].gate.as_str()),
        ("1'b1", "1'b0")
    );
}

/// What a report says whichever model the solver returned: the verdict, its
/// counts, and the endpoints of its witnesses, without their values.
fn outline(report: &Report) -> Report {
    let mut outline = report.clone();
    if let Report::NonEquivalent { witnesses, .. } = &mut outline {
        for witness in witnesses {
            witness.inputs.clear();
            witness.state.clear();
            witness.gold.clear();
            witness.gate.clear();
        }
    }
    outline
}

#[test]
fn sweeping_preserves_every_verdict_of_the_arithmetic_and_control_fixtures() {
    // Each pair with the number of endpoints that differ.
    let pairs = [
        (ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS, 0),
        (ADDER16_GOLD, GOLD_CELLS, ADDER16_GATE, GATE_CELLS, 0),
        (ROTATOR_GOLD, GOLD_CELLS, ROTATOR_GATE, GOLD_CELLS, 0),
        (SELECT4_GOLD, GOLD_CELLS, SELECT4_GATE, GATE_CELLS, 0),
        (COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS, 0),
        (ADDER8_GOLD, GOLD_CELLS, ADDER8_BUG, GATE_CELLS, 2),
        (COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS, 3),
    ];
    for (gold, gold_cells, gate, gate_cells, differing) in pairs {
        let case = Case::new(gold, gold_cells, gate, gate_cells);
        let unswept = case.check_sweeping(None);
        match &unswept {
            Report::Equivalent { .. } => assert_eq!(differing, 0),
            Report::NonEquivalent {
                differing: found,
                witnesses,
                ..
            } => {
                assert_eq!((*found, witnesses.len()), (differing, differing));
                witnesses.iter().for_each(|witness| case.replay(witness));
            }
            Report::Unknown { .. } => panic!("{unswept:?} gives no verdict"),
        }

        // The checker sweeps under its default options.
        let swept = case.check();
        assert_eq!(swept, case.check_sweeping(Options::default().sweep));
        assert_eq!(outline(&swept), outline(&unswept));
        if let Report::NonEquivalent { witnesses, .. } = &swept {
            witnesses.iter().for_each(|witness| case.replay(witness));
        }
        // Whatever simulation proposes, the swept graph is the same, and
        // the report with it, down to the values of each witness.
        for seed in 1..8 {
            assert_eq!(case.check_sweeping(Some(seed)), swept, "under seed {seed}");
        }
    }
}

#[test]
fn sweeping_preserves_the_verdict_on_every_single_cell_fault_of_the_mapped_adder() {
    // Each NAND of the mapped adder in turn becomes a NOR, as above. The
    // faulty cell sits among nodes that the pass merges across the sides.
    let cells: Vec<usize> = ADDER8_GATE
        .match_indices("nd2 ")
        .map(|(at, _)| at)
        .collect();
    for at in cells {
        let mut faulty = ADDER8_GATE.to_owned();
        faulty.replace_range(at..at + 3, "nr2");
        let case = Case::new(ADDER8_GOLD, GOLD_CELLS, &faulty, GATE_CELLS);
        let unswept = case.check_sweeping(None);
        assert!(matches!(unswept, Report::NonEquivalent { .. }));
        let swept = case.check();
        assert_eq!(outline(&swept), outline(&unswept), "the fault at byte {at}");
        let Report::NonEquivalent { witnesses, .. } = &swept else {
            unreachable!("the outline is that of a difference");
        };
        witnesses.iter().for_each(|witness| case.replay(witness));
        for seed in 1..4 {
            assert_eq!(case.check_sweeping(Some(seed)), swept, "under seed {seed}");
        }
    }
}

#[test]
fn sweeping_keeps_a_conjunction_apart_from_the_constant_that_simulation_takes_it_for() {
    // The output is 1 on one assignment in 128. The 64 samples of seed 1
    // miss it, so that simulation proposes the output for a merge into the
    // constant 0: a unit test of the checker shows the proposal on the
    // graph of this pair. Here the verdict and the witness are the same
    // with that proposal, with others and with none.
    let gold = "module m (input [6:0] a, output y);
        and (y, a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
    endmodule";
    let zero = "module m (input [6:0] a, output y); assign y = 1'b0; endmodule";
    // The same conjunction from cells of the other library.
    let mapped = "module m (input [6:0] a, output y);
        wire [2:0] n;
        wire lo, hi, six;
        nd2 u0 (.A1(a[0]), .A2(a[1]), .ZN(n[0]));
        nd2 u1 (.A1(a[2]), .A2(a[3]), .ZN(n[1]));
        nd2 u2 (.A1(a[4]), .A2(a[5]), .ZN(n[2]));
        nr2 u3 (.A1(n[0]), .A2(n[1]), .ZN(lo));
        inv1 u4 (.I(n[2]), .ZN(hi));
        an2 u5 (.A1(lo), .A2(hi), .Z(six));
        an2 u6 (.A1(six), .A2(a[6]), .Z(y));
    endmodule";
    for sweep in [None, Some(0), Some(1), Some(2), Some(5)] {
        let case = Case::new(gold, GOLD_CELLS, zero, GATE_CELLS);
        let report = case.check_sweeping(sweep);
        let Report::NonEquivalent { witnesses, .. } = &report else {
            panic!("{report:?} under {sweep:?} merges the conjunction into the constant");
        };
        let [witness] = &witnesses[..] else {
            panic!("the one output differs");
        };
        case.replay(witness);
        assert_eq!(witness.inputs["a"], "7'b1111111");
        assert_eq!(
            (witness.gold.as_str(), witness.gate.as_str()),
            ("1'b1", "1'b0")
        );

        let case = Case::new(gold, GOLD_CELLS, mapped, GATE_CELLS);
        assert_eq!(
            case.check_sweeping(sweep),
            Report::Equivalent {
                registers: Default::default(),
                endpoints: 1,
                constraints: Constraints::default()
            }
        );
    }
    Case::new(gold, GOLD_CELLS, mapped, GATE_CELLS).agrees_on_samples(256);
}

/// A library whose cells exercise the corners of name resolution: a pin
/// function that reads another pin function, one that reads itself, an
/// output without a function, and a cell that holds two state elements.
const CORNER_CELLS: &str = r#"library ( corners ) {
  cell ( HALF ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( S ) { direction : output; function : "A ^ B"; }
    pin ( CO ) { direction : output; function : "A & B"; }
    pin ( ANY ) { direction : output; function : "S | CO"; }
  }
  cell ( KNOT ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : "A & Y"; }
  }
  cell ( MACRO ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; }
  }
  cell ( PAIR ) {
    ff ( IQ0, IQN0 ) { next_state : "D0"; clocked_on : "CK"; }
    ff ( IQ1, IQN1 ) { next_state : "D1 & IQ0"; clocked_on : "CK"; }
    pin ( D0 ) { direction : input; }
    pin ( D1 ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( Q0 ) { direction : output; function : "IQ0"; }
    pin ( Q1 ) { direction : output; function : "IQ1"; }
    pin ( QN1 ) { direction : output; function : "IQN1"; }
  }
}"#;

#[test]
fn follows_a_pin_function_that_reads_another_pin() {
    let gold = "module m (input a, input b, output y); assign y = a | b; endmodule";
    let gate = "module m (input a, input b, output y);
        HALF u (.A(a), .B(b), .ANY(y));
    endmodule";
    let case = Case::new(gold, GOLD_CELLS, gate, CORNER_CELLS);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn reports_cell_functions_that_cannot_be_lowered() {
    let gold = "module m (input a, output y, output z); assign y = a; assign z = a; endmodule";
    let gate = "module m (input a, output y, output z);
        KNOT u0 (.A(a), .Y(y));
        MACRO u1 (.A(a), .Y(z));
        BUF u2 (.A(a), .Y(1'b0));
    endmodule";
    let unsupported = |name: &str, detail: &str| {
        diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(Side::Gate),
            name,
            detail,
        )
    };
    let cells = format!("{CORNER_CELLS}\n").replace(
        "  cell ( KNOT )",
        "  cell ( BUF ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : \"A\"; }
  }
  cell ( KNOT )",
    );
    let case = Case::new(gold, GOLD_CELLS, gate, &cells);
    assert_eq!(
        diagnostics(case.check()),
        [unsupported("u2", "pin `Y` of cell `BUF` drives a constant")]
    );

    let gate = gate.replace("BUF u2 (.A(a), .Y(1'b0));", "");
    let case = Case::new(gold, GOLD_CELLS, &gate, &cells);
    assert_eq!(
        diagnostics(case.check()),
        [
            unsupported("u0", "the function of pin `Y` of cell `KNOT` reads itself"),
            unsupported("u1", "pin `Y` of cell `MACRO` has no function"),
        ]
    );
}

/// A buffer with an enable that its `function` ignores, and a cell whose
/// second output repeats the first through a pin reference.
const DRIVER_CELLS: &str = r#"library ( lec_driver_cells ) {
  cell ( TBUF ) {
    pin ( A ) { direction : input; }
    pin ( E ) { direction : input; }
    pin ( Y ) { direction : output; function : "A"; }
  }
  cell ( TPAIR ) {
    pin ( A ) { direction : input; }
    pin ( E ) { direction : input; }
    pin ( Y ) { direction : output; function : "A"; }
    pin ( W ) { direction : output; function : "Y"; }
  }
}"#;

#[test]
fn reports_a_three_state_output_that_a_cone_reads() {
    check_pin_condition(
        "three_state",
        "a `three_state` condition, and high impedance is not modelled",
    );
}

#[test]
fn reports_an_x_function_only_when_a_cone_reads_the_pin() {
    check_pin_condition(
        "x_function",
        "an `x_function` condition, and an unknown value is not modelled",
    );
}

fn check_pin_condition(attribute: &str, reason: &str) {
    let netlist = "module m (input a, input e, output y);
        TBUF u0 (.A(a), .E(e), .Y(y));
    endmodule";
    let qualified = DRIVER_CELLS.replace(
        r#"function : "A";"#,
        &format!(r#"function : "A"; {attribute} : "!E";"#),
    );
    let unsupported = |side: Side, name: &str, pin: &str, cell: &str| {
        diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(side),
            name,
            &format!("pin `{pin}` of cell `{cell}` has {reason}"),
        )
    };

    let case = Case::new(netlist, DRIVER_CELLS, netlist, DRIVER_CELLS);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );

    let case = Case::new(netlist, DRIVER_CELLS, netlist, &qualified);
    assert_eq!(
        diagnostics(case.check()),
        [unsupported(Side::Gate, "u0", "Y", "TBUF")]
    );
    let case = Case::new(netlist, &qualified, netlist, DRIVER_CELLS);
    assert_eq!(
        diagnostics(case.check()),
        [unsupported(Side::Gold, "u0", "Y", "TBUF")]
    );

    let case = Case::new(netlist, &qualified, netlist, &qualified);
    assert_eq!(
        diagnostics(case.check()),
        [
            unsupported(Side::Gold, "u0", "Y", "TBUF"),
            unsupported(Side::Gate, "u0", "Y", "TBUF"),
        ]
    );

    // W reads the qualified pin Y, even though only W is connected.
    let through = "module m (input a, input e, output y);
        TPAIR u1 (.A(a), .E(e), .W(y));
    endmodule";
    let case = Case::new(through, DRIVER_CELLS, through, &qualified);
    assert_eq!(
        diagnostics(case.check()),
        [unsupported(Side::Gate, "u1", "Y", "TPAIR")]
    );

    // The output of this instance lies outside the compared cone.
    let beside = "module m (input a, input e, output y);
        wire spare;
        TBUF u0 (.A(a), .E(e), .Y(spare));
        assign y = a;
    endmodule";
    let case = Case::new(beside, DRIVER_CELLS, beside, &qualified);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn reports_flip_flops_with_clocked_on_also() {
    let cells = r#"library (L) { cell (DFF) {
        ff (IQ, IQN) { next_state : "D"; clocked_on : "CK"; }
        pin (D) { direction : input; }
        pin (CK) { direction : input; }
        pin (S) { direction : input; }
        pin (Q) { direction : output; function : "IQ"; }
    } }"#;
    let dual_clock = cells.replace(
        r#"clocked_on : "CK";"#,
        r#"clocked_on : "CK"; clocked_on_also : "S";"#,
    );
    let netlist = "module m (input d, input ck, input s, output q);
        DFF u0 (.D(d), .CK(ck), .S(s), .Q(q));
    endmodule";
    let rewired = netlist.replace(".S(s)", ".S(d)");
    let unsupported = |side| {
        diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(side),
            "u0",
            "cell `DFF` uses `clocked_on_also`, and slave clocks are not modelled",
        )
    };

    assert_eq!(
        Case::new(netlist, cells, &rewired, cells).check(),
        Report::Equivalent {
            registers: same_named(&["u0"]),
            endpoints: 3,
            constraints: Constraints::default()
        }
    );
    assert_eq!(
        diagnostics(Case::new(netlist, &dual_clock, netlist, cells).check()),
        [unsupported(Side::Gold)]
    );
    assert_eq!(
        diagnostics(Case::new(netlist, cells, netlist, &dual_clock).check()),
        [unsupported(Side::Gate)]
    );
    assert_eq!(
        diagnostics(Case::new(netlist, &dual_clock, &rewired, &dual_clock).check()),
        [unsupported(Side::Gold), unsupported(Side::Gate)]
    );
}

#[test]
fn never_binds_an_instance_of_a_design_module_to_a_library_cell() {
    let gold = "module m (input a, output y); assign y = a; endmodule";
    let inverted = "module m (input a, output y); assign y = ~a; endmodule";
    // The design says `BUF1` inverts. The library has a cell of that name
    // that does not. The instance is the module, whatever the cell computes.
    let instance = "module m (input a, output y);
        BUF1 u0 (.A(a), .Y(y));
    endmodule";
    let gate = format!("{instance}\nmodule BUF1 (input A, output Y); assign Y = ~A; endmodule");
    let cells = r#"library ( lec_shadow_cells ) {
  cell ( BUF1 ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : "A"; }
  }
}"#;
    // Under the cell the instance would be a wire, and equal to the gold.
    // The module is expanded, and the pair differs. The evaluator of this
    // file reads no hierarchy, so the witness is not replayed here.
    let case = Case::new(gold, cells, &gate, cells);
    let Report::NonEquivalent {
        endpoints,
        differing,
        witnesses,
        ..
    } = case.check()
    else {
        panic!("the module inverts, and the gold does not");
    };
    assert_eq!((endpoints, differing), (1, 1));
    let [witness] = &witnesses[..] else {
        panic!("one endpoint differs");
    };
    assert_eq!(witness.endpoint.name, "y");
    assert_ne!(witness.gold, witness.gate);
    // Equal to a gold that inverts: the instance is the module and not the
    // cell. Named explicitly, the compared module is still the top one.
    let case = Case::new(inverted, cells, &gate, cells);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
    assert_eq!(
        case.check_tops(Some("m"), Some("m"), &Limits::default()),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
    // With no module of that name in the design, the instance is the cell.
    let case = Case::new(gold, cells, instance, cells);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn names_each_state_element_of_a_cell_that_holds_several() {
    let gold = "module m (input a, input b, input clk, output q, output r);
        PAIR p (.D0(a), .D1(b), .CK(clk), .Q0(q), .Q1(r));
    endmodule";
    let same = Case::new(gold, CORNER_CELLS, gold, CORNER_CELLS);
    // Two outputs, and the next state and clock of two flip-flops.
    assert_eq!(
        same.check(),
        Report::Equivalent {
            registers: same_named(&["p.IQ0", "p.IQ1"]),
            endpoints: 6,
            constraints: Constraints::default()
        }
    );

    let gate = gold.replace(".D1(b)", ".D1(a)");
    let case = Case::new(gold, CORNER_CELLS, &gate, CORNER_CELLS);
    let Report::NonEquivalent {
        differing: 1,
        witnesses,
        ..
    } = case.check()
    else {
        panic!("the second flip-flop reads another input");
    };
    let [witness] = &witnesses[..] else {
        panic!("one endpoint differs");
    };
    assert_eq!(
        witness.endpoint,
        Endpoint {
            kind: EndpointKind::NextState,
            name: "p.IQ1".to_owned(),
        }
    );
    // Its data is gated by the state of the first flip-flop of the cell.
    let state: Vec<(&str, &str)> = witness
        .state
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    assert_eq!(state, [("p.IQ0", "1'b1"), ("p.IQ1", "1'b0")]);
    assert_ne!(witness.inputs["a"], witness.inputs["b"]);
    assert_ne!(witness.gold, witness.gate);
}

/// The equivalent pairs of the fixtures, each with its `gate` side in the
/// given library: the endpoints compared, and what the certificate rests on.
/// The reference side is in cells of the gold library.
const EQUIVALENT: [(&str, &str, &str, usize, Basis); 5] = [
    (ADDER8_GOLD, ADDER8_GATE, GATE_CELLS, 2, Basis::Solver),
    (ADDER16_GOLD, ADDER16_GATE, GATE_CELLS, 2, Basis::Solver),
    (ROTATOR_GOLD, ROTATOR_GATE, GOLD_CELLS, 2, Basis::Solver),
    (
        SELECT4_GOLD,
        SELECT4_GATE,
        GATE_CELLS,
        3,
        Basis::StructuralHashing,
    ),
    (COUNTER_GOLD, COUNTER_GATE, GATE_CELLS, 14, Basis::Solver),
];

/// The endpoints in the order the checker compares them, each with the
/// number of bits it compares: the outputs in port order, then, for each
/// state element in name order, every control that either side has.
fn compared(case: &Case) -> Vec<(Endpoint, usize)> {
    let (gold, gate) = (&case.gold.modules()[0], &case.gate.modules()[0]);
    let mut compared: Vec<(Endpoint, usize)> = gold
        .outputs()
        .map(|net| {
            (
                Endpoint {
                    kind: EndpointKind::Output,
                    name: net.name().to_owned(),
                },
                net.width(),
            )
        })
        .collect();
    let (gold_states, gate_states) = (
        state_elements(gold, &case.gold_cells),
        state_elements(gate, &case.gate_cells),
    );
    for name in state_names(gold, &case.gold_cells) {
        let (gold_element, gate_element) =
            (gold_states[name.as_str()].2, gate_states[name.as_str()].2);
        let kinds = match gold_element {
            Sequential::FlipFlop { .. } => [
                EndpointKind::NextState,
                EndpointKind::ClockedOn,
                EndpointKind::Clear,
                EndpointKind::Preset,
            ],
            Sequential::Latch { .. } => [
                EndpointKind::DataIn,
                EndpointKind::Enable,
                EndpointKind::Clear,
                EndpointKind::Preset,
            ],
        };
        for kind in kinds {
            if control(gold_element, kind).is_some() || control(gate_element, kind).is_some() {
                compared.push((
                    Endpoint {
                        kind,
                        name: name.clone(),
                    },
                    1,
                ));
            }
        }
    }
    compared
}

/// The JSON map of a certificate.
fn certificate_map(certificate: &Certificate) -> serde_json::Value {
    serde_json::from_str(&certificate.to_json()).expect("the map is JSON")
}

/// The literals of the miter, the last clause of the formula, as the map
/// lists them: each compared bit that has two sides, once.
fn miter_literals(certificate: &Certificate) -> Vec<formal_lec::sat::Lit> {
    let mut literals = Vec::new();
    for endpoint in certificate_map(certificate)["compared"].as_array().unwrap() {
        for bit in endpoint["differs"].as_array().unwrap() {
            literals.push(dimacs(bit["literal"].as_i64().unwrap() as i32));
        }
    }
    literals.sort_unstable_by_key(|lit| lit.to_dimacs());
    literals.dedup_by_key(|lit| lit.to_dimacs());
    literals
}

fn dimacs(signed: i32) -> formal_lec::sat::Lit {
    formal_lec::sat::Lit::from_dimacs(signed).unwrap()
}

/// Whether `values`, as [`propagate`] returns it, makes `lit` true.
fn holds(values: &[Option<bool>], lit: formal_lec::sat::Lit) -> bool {
    let signed = lit.to_dimacs();
    values[signed.unsigned_abs() as usize] == Some(signed > 0)
}

/// The value of every variable of a formula of `variables` variables under
/// `assigned`, by unit propagation over `clauses` alone: the one extension
/// of a Tseitin formula. `Err` when a clause is falsified.
fn propagate(
    clauses: &[Vec<formal_lec::sat::Lit>],
    variables: usize,
    assigned: &BTreeMap<usize, bool>,
) -> Result<Vec<Option<bool>>, &'static str> {
    let mut values: Vec<Option<bool>> = vec![None; variables + 1];
    for (&variable, &value) in assigned {
        values[variable] = Some(value);
    }
    loop {
        let mut changed = false;
        for clause in clauses {
            if clause.iter().any(|&lit| holds(&values, lit)) {
                continue;
            }
            let open: Vec<_> = clause
                .iter()
                .copied()
                .filter(|lit| values[lit.to_dimacs().unsigned_abs() as usize].is_none())
                .collect();
            match open[..] {
                [] => return Err("a clause is falsified"),
                [lit] => {
                    let signed = lit.to_dimacs();
                    values[signed.unsigned_abs() as usize] = Some(signed > 0);
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return Ok(values);
        }
    }
}

#[test]
fn every_equivalent_fixture_pair_gives_a_certificate_that_the_checker_accepts() {
    for (gold, gate, gate_cells, endpoints, basis) in EQUIVALENT {
        let case = Case::new(gold, GOLD_CELLS, gate, gate_cells);
        let certificate = case
            .certify()
            .unwrap_or_else(|report| panic!("no certificate: {report:?}"));
        let (cnf, proof) = (certificate.cnf(), certificate.proof());
        assert_eq!(
            (certificate.basis(), certificate.endpoints()),
            (basis, endpoints)
        );
        assert_eq!(rup::check(cnf, proof), Ok(()));

        // The formula and the refutation read back as what the certificate
        // holds.
        assert_eq!(&Cnf::parse_dimacs(&certificate.dimacs()).unwrap(), cnf);
        assert_eq!(&Proof::parse_drat(&certificate.drat()).unwrap(), proof);
        // The refutation ends with the empty clause, and has one.
        let empties: Vec<usize> = proof
            .steps()
            .iter()
            .enumerate()
            .filter(|(_, step)| matches!(step, ProofStep::Add(lemma) if lemma.is_empty()))
            .map(|(index, _)| index)
            .collect();
        assert_eq!(empties, [proof.steps().len() - 1]);

        match basis {
            Basis::Solver => {
                // The last clause of the formula is the miter: at least one
                // compared bit differs.
                let miter = cnf.clauses().last().unwrap();
                assert!(!miter.is_empty());
                let mut sorted = miter.clone();
                sorted.sort_unstable_by_key(|lit| lit.to_dimacs());
                sorted.dedup_by_key(|lit| lit.to_dimacs());
                assert_eq!(sorted, miter_literals(&certificate));
            }
            Basis::StructuralHashing => {
                // The constant is false, and some compared bit differs: that
                // same constant.
                assert_eq!(certificate.dimacs(), "p cnf 1 2\n-1 0\n1 0\n");
                assert_eq!(certificate.drat(), "-1 0\n0\n");
            }
        }
    }
}

#[test]
fn a_certificate_names_its_variables_after_the_ports_and_state_elements() {
    for (gold, gate, gate_cells, endpoints, basis) in EQUIVALENT {
        let case = Case::new(gold, GOLD_CELLS, gate, gate_cells);
        let certificate = case.certify().unwrap();
        let map = certificate_map(&certificate);
        let cnf = certificate.cnf();
        assert_eq!(map["verdict"], "equivalent");
        assert_eq!(map["basis"], serde_json::to_value(basis).unwrap());
        assert_eq!(map["endpoints"], endpoints);
        assert_eq!(map["variables"], cnf.num_vars());
        assert_eq!(map["clauses"], cnf.clauses().len());
        assert_eq!(map["steps"], certificate.proof().steps().len());

        // Every input port, in port order, with one entry per bit, most
        // significant first.
        let module = &case.gold.modules()[0];
        let ports = map["inputs"].as_array().unwrap();
        assert_eq!(ports.len(), module.inputs().count());
        let mut input_variables = Vec::new();
        for (entry, port) in ports.iter().zip(module.inputs()) {
            assert_eq!(entry["name"], port.name());
            let variables = entry["variables"].as_array().unwrap();
            assert_eq!(variables.len(), port.width());
            for variable in variables {
                match variable.as_u64() {
                    Some(variable) => {
                        assert!(
                            (1..=cnf.num_vars() as u64).contains(&variable),
                            "{variable}"
                        );
                        input_variables.push(variable as usize);
                    }
                    None => assert!(variable.is_null(), "{variable}"),
                }
            }
        }
        // No two bits of an input share a variable.
        let distinct: BTreeSet<usize> = input_variables.iter().copied().collect();
        assert_eq!(distinct.len(), input_variables.len());

        // Every state element, by name.
        let states = map["states"].as_array().unwrap();
        let names: Vec<&str> = states
            .iter()
            .map(|state| state["name"].as_str().unwrap())
            .collect();
        assert_eq!(names, state_names(module, &case.gold_cells));

        // Every endpoint, in the order compared, with the bits it compares
        // and a literal for each bit that has two sides.
        let endpoints = map["compared"].as_array().unwrap();
        let expected = compared(&case);
        assert_eq!(endpoints.len(), expected.len());
        let mut differs_literals = Vec::new();
        for (entry, (endpoint, bits)) in endpoints.iter().zip(&expected) {
            assert_eq!(
                (entry["kind"].clone(), entry["name"].clone()),
                (
                    serde_json::to_value(endpoint.kind).unwrap(),
                    serde_json::json!(endpoint.name)
                )
            );
            assert_eq!(entry["bits"], *bits);
            let differs = entry["differs"].as_array().unwrap();
            let positions: Vec<u64> = differs
                .iter()
                .map(|bit| bit["bit"].as_u64().unwrap())
                .collect();
            assert!(positions.windows(2).all(|pair| pair[0] < pair[1]));
            assert!(positions.iter().all(|&bit| bit < *bits as u64));
            for bit in differs {
                let literal = bit["literal"].as_i64().unwrap();
                assert_ne!(literal, 0);
                assert!(literal.unsigned_abs() <= cnf.num_vars() as u64);
                differs_literals.push(dimacs(literal as i32));
            }
        }
        differs_literals.sort_unstable_by_key(|lit| lit.to_dimacs());
        differs_literals.dedup_by_key(|lit| lit.to_dimacs());
        assert_eq!(differs_literals, miter_literals(&certificate));
        if basis == Basis::StructuralHashing {
            // Structural hashing gave every bit one literal: the formula
            // holds no variable of a port, a state or a compared bit.
            assert!(input_variables.is_empty());
            assert!(states.iter().all(|state| state["variable"].is_null()));
            assert!(endpoints
                .iter()
                .all(|entry| entry["differs"].as_array().unwrap().is_empty()));
            continue;
        }

        // The variables the map names are the free variables of the formula:
        // under sampled values for them, unit propagation over the defining
        // clauses alone fixes every other variable, and no compared bit
        // differs, so the clause of them all is false.
        let definitions = &cnf.clauses()[..cnf.clauses().len() - 1];
        let mut seed = 0xc277_u64;
        let mut draw = || {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            seed >> 40 & 1 == 1
        };
        for _ in 0..16 {
            let mut assigned: BTreeMap<usize, bool> = BTreeMap::new();
            for variable in &input_variables {
                assigned.insert(*variable, draw());
            }
            for state in states {
                if let Some(variable) = state["variable"].as_u64() {
                    assigned.insert(variable as usize, draw());
                }
            }
            let values = propagate(definitions, cnf.num_vars(), &assigned)
                .expect("the defining clauses extend the named variables");
            assert!(values[1..].iter().all(Option::is_some));
            for entry in endpoints {
                for bit in entry["differs"].as_array().unwrap() {
                    let literal = dimacs(bit["literal"].as_i64().unwrap() as i32);
                    assert!(!holds(&values, literal), "{literal:?} differs");
                }
            }
        }
    }
}

#[test]
fn a_dropped_lemma_and_a_changed_literal_are_each_rejected() {
    let case = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS);
    let certificate = case.certify().unwrap();
    let (cnf, proof) = (certificate.cnf(), certificate.proof());
    let steps = proof.steps();

    // Dropping a lemma that a later one needs: the checker refuses the proof
    // without it.
    let dropped = (0..steps.len() - 1).find_map(|drop| {
        let mut without = Proof::new();
        for (index, step) in steps.iter().enumerate() {
            if index != drop {
                match step {
                    ProofStep::Add(lemma) => without.add(lemma),
                    ProofStep::Delete(clause) => without.delete(clause),
                }
            }
        }
        rup::check(cnf, &without)
            .err()
            .map(|rejection| (drop, rejection))
    });
    let (drop, rejection) = dropped.expect("some lemma of the proof is needed");
    assert!(
        matches!(rejection, Rejection::NotImplied { step } if step >= drop)
            || matches!(rejection, Rejection::NoRefutation),
        "dropping step {drop}: {rejection:?}"
    );

    // Changing one literal: the lemma that a compared bit does not differ
    // becomes the claim that it does.
    let map = certificate_map(&certificate);
    let literal = map["compared"][0]["differs"][0]["literal"]
        .as_i64()
        .unwrap() as i32;
    let (negated, asserted) = (dimacs(-literal), dimacs(literal));
    let step = steps
        .iter()
        .position(|step| matches!(step, ProofStep::Add(lemma) if lemma == &vec![negated]))
        .expect("the lemma that the bit does not differ");
    let mut changed = Proof::new();
    for (index, other) in steps.iter().enumerate() {
        match (index == step, other) {
            (true, _) => changed.add(&[asserted]),
            (false, ProofStep::Add(lemma)) => changed.add(lemma),
            (false, ProofStep::Delete(clause)) => changed.delete(clause),
        }
    }
    assert_eq!(
        rup::check(cnf, &changed),
        Err(Rejection::NotImplied { step })
    );
}

#[test]
fn a_pair_that_structural_hashing_makes_equal_gets_a_certificate_that_says_so() {
    let sources = [
        ADDER8_GOLD,
        "module m (input a, input b, output y); assign y = a & b; endmodule",
    ];
    for source in sources {
        let case = Case::gold_cells(source, source);
        let certificate = case.certify().unwrap();
        assert_eq!(certificate.basis(), Basis::StructuralHashing);
        assert_eq!(
            certificate.endpoints(),
            match case.check() {
                Report::Equivalent { endpoints, .. } => endpoints,
                _ => panic!("the pair is equivalent"),
            }
        );
        assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
        assert_eq!(certificate.dimacs(), "p cnf 1 2\n-1 0\n1 0\n");
        assert_eq!(certificate.drat(), "-1 0\n0\n");
        // The map names no variable: the formula holds only the constant.
        let map = certificate_map(&certificate);
        assert!(map["inputs"].as_array().unwrap().iter().all(|port| {
            port["variables"]
                .as_array()
                .unwrap()
                .iter()
                .all(|variable| variable.is_null())
        }));
        assert!(map["states"]
            .as_array()
            .unwrap()
            .iter()
            .all(|state| state["variable"].is_null()));
        assert!(map["compared"]
            .as_array()
            .unwrap()
            .iter()
            .all(|endpoint| { endpoint["differs"].as_array().unwrap().is_empty() }));
    }
}

#[test]
fn a_pair_that_differs_gets_no_certificate_and_the_report_of_the_checker() {
    // Each faulty netlist against its reference.
    let pairs = [(ADDER8_GOLD, ADDER8_BUG), (COUNTER_GOLD, COUNTER_BUG)];
    let mut cases: Vec<Case> = pairs
        .iter()
        .map(|&(gold, gate)| Case::new(gold, GOLD_CELLS, gate, GATE_CELLS))
        .collect();
    // With the selector NAND read as a NOR, `select4` differs at every output.
    let swapped = GATE_CELLS.replace(r#"function : "(A1 A2)'""#, r#"function : "(A1 + A2)'""#);
    cases.push(Case::new(SELECT4_GOLD, GOLD_CELLS, SELECT4_GATE, &swapped));
    // Each NAND of the mapped adder in turn becomes a NOR.
    for at in ADDER8_GATE.match_indices("nd2 ") {
        let mut faulty = ADDER8_GATE.to_owned();
        faulty.replace_range(at.0..at.0 + 3, "nr2");
        cases.push(Case::new(ADDER8_GOLD, GOLD_CELLS, &faulty, GATE_CELLS));
    }
    assert!(cases.len() > 10);

    for case in &cases {
        let report = case.check();
        let Report::NonEquivalent { witnesses, .. } = &report else {
            panic!("the netlists differ");
        };
        let Err(returned) = case.certify() else {
            panic!("a difference has a certificate");
        };
        // The same report as the checker gives, down to the values of the witnesses.
        assert_eq!(returned.to_json(), report.to_json());
        let Report::NonEquivalent {
            witnesses: again, ..
        } = &returned
        else {
            unreachable!("the report is that of a difference");
        };
        assert_eq!(again, witnesses);
        witnesses.iter().for_each(|witness| case.replay(witness));
    }
}

#[test]
fn a_pair_that_cannot_be_compared_gets_no_certificate_and_the_report_of_the_checker() {
    let gold = "module m (input a, output y); assign y = a; endmodule";
    let gate = "module m (input a, input b, output y); assign y = a; endmodule";
    let case = Case::gold_cells(gold, gate);
    let Err(returned) = case.certify() else {
        panic!("an unmatched port has a certificate");
    };
    assert_eq!(returned.to_json(), case.check().to_json());
    assert!(matches!(returned, Report::Unknown { .. }));
}

#[test]
fn equal_netlists_give_byte_identical_certificate_files() {
    // Two parses of the same netlists, and the certificate written to files
    // as a checker reads it.
    let written = |case: &Case, directory: &std::path::Path| {
        let certificate = case.certify().unwrap();
        std::fs::create_dir_all(directory).unwrap();
        let files = [
            ("miter.cnf", certificate.dimacs()),
            ("proof.drat", certificate.drat()),
            ("certificate.json", certificate.to_json()),
        ];
        for (name, text) in &files {
            std::fs::write(directory.join(name), text).unwrap();
        }
        files
            .iter()
            .map(|(name, _)| std::fs::read(directory.join(name)).unwrap())
            .collect::<Vec<_>>()
    };
    let root = std::env::temp_dir().join(format!("formal-lec-certificate-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for (gold, gate, gate_cells, _, _) in EQUIVALENT {
        let (first, second) = (root.join("first"), root.join("second"));
        let a = written(&Case::new(gold, GOLD_CELLS, gate, gate_cells), &first);
        let b = written(&Case::new(gold, GOLD_CELLS, gate, gate_cells), &second);
        assert_eq!(a, b, "{gate}");
        assert!(a.iter().all(|bytes| !bytes.is_empty()));

        // The certificate does not depend on the sweep.
        let case = Case::new(gold, GOLD_CELLS, gate, gate_cells);
        let certificate = case.certify().unwrap();
        for sweep in [None, Some(0), Some(1), Some(7)] {
            assert_eq!(
                case.certify_sweeping(sweep),
                Ok(certificate.clone()),
                "under {sweep:?}"
            );
        }
    }
    std::fs::remove_dir_all(&root).unwrap();
}

// The hierarchy: a design of more than one module is expanded into the
// compared module, and matched with its flattened form by the path of each
// register.

/// The endpoints of the two-bit shift register: the two outputs, and the
/// next state, the clock and the clear of its two flip-flops.
const SHIFT_ENDPOINTS: usize = 8;

#[test]
fn matches_a_hierarchy_with_its_flattened_form_and_names_each_register_by_its_path() {
    // The register kept as `shift`, `stage` and `bit_cell`, against the
    // register as Yosys flattens it: the registers `\u0.c.r ` and
    // `\u1.c.r ` are the instances `c` of the instances `u0` and `u1`,
    // named by their path.
    let case = Case::gold_cells(SHIFT_HIER, SHIFT_FLAT);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: same_named(&["u0.c.r", "u1.c.r"]),
            endpoints: SHIFT_ENDPOINTS,
            constraints: Constraints::default()
        }
    );
    let same = Case::gold_cells(SHIFT_FLAT, SHIFT_FLAT);
    assert_eq!(
        same.check(),
        Report::Equivalent {
            registers: same_named(&["u0.c.r", "u1.c.r"]),
            endpoints: SHIFT_ENDPOINTS,
            constraints: Constraints::default()
        }
    );
    // The flattened form only adds wires that stand for others, so both
    // sides lower to one graph and the certificate rests on that alone.
    let certificate = case.certify().unwrap();
    assert_eq!(certificate.basis(), Basis::StructuralHashing);
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    // The key points: the ports by name, and the flip-flops by path.
    let gold = Netlist {
        design: &case.gold,
        library: &case.gold_cells,
        top: None,
    };
    let gate = Netlist {
        design: &case.gate,
        library: &case.gate_cells,
        top: None,
    };
    let miter = Miter::build(&gold, &gate).unwrap();
    let inputs: Vec<(&str, usize)> = miter
        .inputs()
        .iter()
        .map(|(name, word)| (*name, word.len()))
        .collect();
    assert_eq!(inputs, [("clk", 1), ("rst_n", 1), ("en", 1), ("d", 1)]);
    let registers: Vec<&str> = miter
        .states()
        .iter()
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(registers, ["u0.c.r", "u1.c.r"]);
    let compared: Vec<(&str, usize)> = miter
        .probes()
        .iter()
        .map(|probe| (probe.endpoint.name.as_str(), probe.gold.len()))
        .collect();
    assert_eq!(
        compared,
        [
            ("q", 2),
            ("both", 1),
            ("u0.c.r", 1),
            ("u0.c.r", 1),
            ("u0.c.r", 1),
            ("u1.c.r", 1),
            ("u1.c.r", 1),
            ("u1.c.r", 1),
        ]
    );
}

#[test]
fn finds_a_fault_two_levels_down_with_a_witness_that_replays_on_the_flattened_forms() {
    // In `bit_cell` the register loads whatever the enable. The instance
    // is two levels below the compared module, and the flattened form is
    // the reference.
    let case = Case::gold_cells(SHIFT_HIER_BUG, SHIFT_FLAT);
    let Report::NonEquivalent {
        endpoints,
        differing,
        truncated,
        witnesses,
        ..
    } = case.check()
    else {
        panic!("the registers differ in their next state");
    };
    assert_eq!((endpoints, truncated), (SHIFT_ENDPOINTS, false));
    assert_eq!(differing, 2, "the next state of each register");
    let reported: Vec<(EndpointKind, &str)> = witnesses
        .iter()
        .map(|witness| (witness.endpoint.kind, witness.endpoint.name.as_str()))
        .collect();
    assert_eq!(
        reported,
        [
            (EndpointKind::NextState, "u0.c.r"),
            (EndpointKind::NextState, "u1.c.r")
        ]
    );
    // The witness names each register by its path, and replays on the
    // flattened forms in the evaluator of this file, which reads no
    // hierarchy: the one Yosys flattened from the faulty design for gold,
    // and the reference for gate. The evaluator reads no hierarchy, so
    // the witness is not replayed on the hierarchical netlist itself.
    let flat = Case::gold_cells(SHIFT_FLAT_BUG, SHIFT_FLAT);
    for witness in &witnesses {
        let registers: Vec<&str> = witness.state.keys().map(String::as_str).collect();
        assert_eq!(registers, ["u0.c.r", "u1.c.r"]);
        flat.replay(witness);
    }
    assert_eq!(
        flat.differing(&[
            (EndpointKind::NextState, "u0.c.r"),
            (EndpointKind::NextState, "u1.c.r")
        ])
        .len(),
        2
    );
}

#[test]
fn flattens_with_yosys_as_an_external_program_and_reads_what_it_writes() {
    // Yosys flattens the hierarchy, run as an external program, and the
    // checker reads what it writes with no edit to the names. Without
    // Yosys, the fixture that it wrote stands for this test.
    let Ok(version) = std::process::Command::new("yosys").arg("-V").output() else {
        eprintln!("yosys is not installed: the committed fixture stands");
        return;
    };
    assert!(version.status.success());
    let root = std::env::temp_dir().join(format!("formal-lec-flatten-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("shift_hier.v"), SHIFT_HIER).unwrap();
    let script = "read_verilog shift_hier.v; hierarchy -top shift; flatten; opt_clean; \
                  write_verilog -noattr flat.v";
    let output = std::process::Command::new("yosys")
        .args(["-q", "-p", script])
        .current_dir(&root)
        .output()
        .unwrap();
    let written = std::fs::read_to_string(root.join("flat.v"));
    std::fs::remove_dir_all(&root).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let flat = Design::parse(&written.unwrap()).expect("the output of Yosys parses");
    let cells = Library::parse(GOLD_CELLS).unwrap();
    let side = |design| Netlist {
        design,
        library: &cells,
        top: None,
    };
    let hier = Design::parse(SHIFT_HIER).unwrap();
    assert_eq!(
        check(&side(&hier), &side(&flat), &Limits::default()),
        Report::Equivalent {
            registers: same_named(&["u0.c.r", "u1.c.r"]),
            endpoints: SHIFT_ENDPOINTS,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn joins_each_port_of_an_expanded_module_as_the_instance_connects_it() {
    // `pair` is instantiated by position, in the order of its port list,
    // with a part select, a constant, an empty term and an output; and by
    // name, with a part select, a constant on an input, a pin written with
    // empty brackets and a pin left out.
    let hier = "module top (input [3:0] a, input en, output [1:0] y, output [1:0] s, output z);
        pair u (a[1:0], en, 1'b1, , y);
        pair v (.p(a[3:2]), .e(1'b0), .c(en), .r(), .q(s));
        assign z = a[0];
    endmodule
    module pair (input [1:0] p, input e, input c, output [1:0] r, output [1:0] q);
        assign q[0] = p[0] & e;
        assign q[1] = p[1] | c;
        assign r = p;
    endmodule";
    let flat = "module top (input [3:0] a, input en, output [1:0] y, output [1:0] s, output z);
        assign y[0] = a[0] & en;
        assign y[1] = 1'b1;
        assign s[0] = 1'b0;
        assign s[1] = a[3] | en;
        assign z = a[0];
    endmodule";
    let case = Case::gold_cells(flat, hier);
    assert_eq!(
        case.check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 3,
            constraints: Constraints::default()
        }
    );
    // The constants fold, and the two sides lower to one graph.
    let certificate = case.certify().unwrap();
    assert_eq!(certificate.basis(), Basis::StructuralHashing);
}

#[test]
fn an_input_left_unconnected_reads_as_undriven() {
    // Nothing drives `b` of the expanded module, so the cone of `y` reads
    // a bit that nothing drives, named by its path.
    let case = Case::gold_cells(
        "module m (input a, output y); assign y = a; endmodule",
        "module m (input a, output y); child u (.a(a), .b(), .y(y)); endmodule
         module child (input a, input b, output y); assign y = a | b; endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::UndrivenNet,
            Some(Side::Gate),
            "u.b",
            "a compared cone reads this bit and nothing drives it"
        )]
    );
    // A pin left out is the same, and so is a positional term left empty.
    let case = Case::gold_cells(
        "module m (input a, output y); assign y = a; endmodule",
        "module m (input a, output y); child u (.a(a), .y(y)); endmodule
         module child (input a, input b, output y); assign y = a | b; endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::UndrivenNet,
            Some(Side::Gate),
            "u.b",
            "a compared cone reads this bit and nothing drives it"
        )]
    );
}

#[test]
fn a_library_cell_with_positional_connections_is_reported() {
    // Only a module of the design has its ports in a known order.
    let case = Case::gold_cells(
        "module m (input a, output y); assign y = a; endmodule",
        "module m (input a, output y); BUF u (y, a); endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(Side::Gate),
            "u",
            "`BUF` is not a module of the design, and a cell instance needs named pin connections"
        )]
    );
}

#[test]
fn a_library_cell_may_leave_pins_unconnected() {
    // An instance with empty brackets connects nothing, and a pin with
    // empty brackets is unconnected: each is a diagnostic once a compared
    // function reads it, and not before.
    let whole = "module m (input a, input b, output y); AND2 u (); assign y = a; endmodule";
    assert_eq!(
        Case::gold_cells(
            "module m (input a, input b, output y); assign y = a; endmodule",
            whole
        )
        .check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
    let read = "module m (input a, input b, output y); AND2 u (.A(), .B(b), .Y(y)); endmodule";
    assert_eq!(
        diagnostics(
            Case::gold_cells(
                "module m (input a, input b, output y); assign y = a & b; endmodule",
                read
            )
            .check()
        ),
        [diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(Side::Gate),
            "u",
            "input pin `A` of cell `AND2` is not connected"
        )]
    );
}

#[test]
fn reports_a_module_instantiated_within_itself() {
    // Directly: `m` holds an instance of `m`.
    let direct = "module top (input a, output y); m u (.a(a), .y(y)); endmodule
        module m (input a, output y); m v (.a(a), .y(y)); endmodule";
    assert_eq!(
        diagnostics(
            Case::gold_cells(
                "module m (input a, output y); assign y = a; endmodule",
                direct
            )
            .check()
        ),
        [diagnostic(
            DiagnosticKind::RecursiveModule,
            Some(Side::Gate),
            "u.v",
            "module `m` is instantiated within itself"
        )]
    );
    // Indirectly: `m` holds `n`, and `n` holds `m`.
    let indirect = "module top (input a, output y); m u (.a(a), .y(y)); endmodule
        module m (input a, output y); n v (.a(a), .y(y)); endmodule
        module n (input a, output y); m v (.a(a), .y(y)); endmodule";
    assert_eq!(
        diagnostics(
            Case::gold_cells(
                indirect,
                "module m (input a, output y); assign y = a; endmodule"
            )
            .check()
        ),
        [diagnostic(
            DiagnosticKind::RecursiveModule,
            Some(Side::Gold),
            "u.v.v",
            "module `m` is instantiated within itself"
        )]
    );
}

#[test]
fn reports_a_connection_to_a_port_the_module_lacks() {
    let gold = "module m (input a, output y); assign y = a; endmodule";
    let named = "module m (input a, output y); child u (.a(a), .w(a), .y(y)); endmodule
        module child (input a, output y); assign y = a; endmodule";
    assert_eq!(
        diagnostics(Case::gold_cells(gold, named).check()),
        [diagnostic(
            DiagnosticKind::UnknownPort,
            Some(Side::Gate),
            "u",
            "module `child` has no port `w`"
        )]
    );
    // A net of the module that is not a port is not a port.
    let wire = "module m (input a, output y); child u (.a(a), .n(a), .y(y)); endmodule
        module child (input a, output y); wire n; assign y = a; endmodule";
    assert_eq!(
        diagnostics(Case::gold_cells(gold, wire).check()),
        [diagnostic(
            DiagnosticKind::UnknownPort,
            Some(Side::Gate),
            "u",
            "module `child` has no port `n`"
        )]
    );
    // More connections by position than the module has ports.
    let positional = "module m (input a, output y); child u (a, y, a); endmodule
        module child (input a, output y); assign y = a; endmodule";
    assert_eq!(
        diagnostics(Case::gold_cells(gold, positional).check()),
        [diagnostic(
            DiagnosticKind::UnknownPort,
            Some(Side::Gate),
            "u",
            "module `child` has 2 ports and the instance has 3 connections by position"
        )]
    );
}

#[test]
fn reports_a_connection_wider_or_narrower_than_the_port() {
    let case = Case::gold_cells(
        "module m (input [1:0] a, output y); assign y = a[0]; endmodule",
        "module m (input [1:0] a, output y); child u (.a(a), .y(y)); endmodule
         module child (input a, output y); assign y = a; endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::ConnectionWidth,
            Some(Side::Gate),
            "u",
            "port `a` of module `child` is 1 bits wide and its connection holds 2"
        )]
    );
    let case = Case::gold_cells(
        "module m (input [1:0] a, output y); assign y = a[0]; endmodule",
        "module m (input [1:0] a, output y); child u (a[0], y); endmodule
         module child (input [1:0] a, output y); assign y = a[0]; endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::ConnectionWidth,
            Some(Side::Gate),
            "u",
            "port `a` of module `child` is 2 bits wide and its connection holds 1"
        )]
    );
}

#[test]
fn reports_an_output_port_connected_to_a_constant() {
    let case = Case::gold_cells(
        "module m (input a); endmodule",
        "module m (input a); child u (.a(a), .y(1'b0)); endmodule
         module child (input a, output y); assign y = a; endmodule",
    );
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(Side::Gate),
            "u",
            "the output port `y` of module `child` is connected to a constant, and a constant cannot be driven"
        )]
    );
}

#[test]
fn reports_two_nets_or_instances_with_one_name_once_expanded() {
    // An escaped instance `\u.v ` beside an instance `v` in an instance
    // `u`: both are `u.v` once the hierarchy is expanded, and a register
    // under either could not be told from the other.
    let instances = "module top (input i, output y, output z);
        m u (.i(i), .o(y));
        n \\u.v  (.i(i), .o(z));
    endmodule
    module m (input i, output o); n v (.i(i), .o(o)); endmodule
    module n (input i, output o); assign o = i; endmodule";
    assert_eq!(
        diagnostics(Case::gold_cells("module m (input i, output y); assign y = i; endmodule", instances).check()),
        [diagnostic(
            DiagnosticKind::AmbiguousName,
            Some(Side::Gate),
            "u.v",
            "the instance `u.v` of module `n` and the instance `u.v` are both named `u.v` once expanded"
        )]
    );
    // An escaped net beside a net of an instance.
    let nets = "module top (input i, output y);
        wire \\u.n ;
        m u (.i(i), .o(y));
        assign \\u.n  = i;
    endmodule
    module m (input i, output o); wire n; assign n = i; assign o = n; endmodule";
    assert_eq!(
        diagnostics(
            Case::gold_cells(
                "module m (input i, output y); assign y = i; endmodule",
                nets
            )
            .check()
        ),
        [diagnostic(
            DiagnosticKind::AmbiguousName,
            Some(Side::Gate),
            "u.n",
            "the net `u.n` of instance `u` and the net `u.n` are both named `u.n` once expanded"
        )]
    );
    // Apart from each other, the same escaped names are read.
    let apart = "module top (input i, output y, output z);
        m u (.i(i), .o(y));
        n \\v.w  (.i(i), .o(z));
    endmodule
    module m (input i, output o); n v (.i(i), .o(o)); endmodule
    module n (input i, output o); assign o = i; endmodule";
    assert_eq!(
        Case::gold_cells(
            "module top (input i, output y, output z); assign y = i; assign z = i; endmodule",
            apart
        )
        .check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 2,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn stops_expanding_at_a_stated_size() {
    // Each `leaf` declares 2^20 bits, the widest bus. Four of them are
    // 2^22 bits, the bound; the fifth takes the flattened module past it.
    let wide = "module leaf (); wire [1048575:0] w; endmodule";
    let mid = "module mid (); leaf a (); leaf b (); endmodule";
    let four = format!("module top (); mid a (); mid b (); endmodule\n{mid}\n{wide}");
    let five = format!("module top (); mid a (); mid b (); leaf c (); endmodule\n{mid}\n{wide}");
    let cells = Library::parse(GOLD_CELLS).unwrap();
    let side = |design| Netlist {
        design,
        library: &cells,
        top: None,
    };
    let (four, five) = (Design::parse(&four).unwrap(), Design::parse(&five).unwrap());
    assert_eq!(
        check(&side(&four), &side(&four), &Limits::default()),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 0,
            constraints: Constraints::default()
        }
    );
    assert_eq!(
        check(&side(&four), &side(&five), &Limits::default()),
        Report::Unknown {
            total: 1,
            truncated: false,
            diagnostics: vec![diagnostic(
                DiagnosticKind::HierarchyBound,
                Some(Side::Gate),
                "c",
                "expanding it takes the flattened module past 4194304 bits"
            )],
            limit: None,
            constraints: Default::default(),
        }
    );
}

#[test]
fn reports_a_connected_port_and_a_cell_with_one_path_once_expanded() {
    // The joined port `p` of an instance `\s.t ` beside a flip-flop `\t.p `
    // in an instance `s`: the port adds no net, and both are `s.t.p`.
    let source = r"module top (input d, input clk, output y, output z);
        leaf \s.t  (.p(d), .o(y));
        stage s (.d(d), .clk(clk), .q(z));
    endmodule
    module leaf (input p, output o); assign o = p; endmodule
    module stage (input d, input clk, output q); DFF \t.p  (.D(d), .CK(clk), .Q(q)); endmodule";
    assert_eq!(
        diagnostics(Case::gold_cells(source, source).check()),
        [Side::Gold, Side::Gate].map(|side| diagnostic(
            DiagnosticKind::AmbiguousName,
            Some(side),
            "s.t.p",
            "the instance `s.t.p` of cell `DFF` and the port `s.t.p` of instance `s.t` are both named `s.t.p` once expanded"
        ))
    );
}

#[test]
fn reports_two_cells_with_one_path_once_expanded() {
    // A flip-flop `r` in an instance `u` beside an escaped one `\u.r `: as
    // one register name, their witness values could not be told apart.
    let source = "module top (input d, input e, input clk, output y);
        wire a, b;
        stage u (.d(d), .clk(clk), .q(a));
        DFF \\u.r  (.D(e), .CK(clk), .Q(b));
        XOR2 x (.A(a), .B(b), .Y(y));
    endmodule
    module stage (input d, input clk, output q); DFF r (.D(d), .CK(clk), .Q(q)); endmodule";
    let report = Case::gold_cells(source, source).check();
    assert_eq!(
        diagnostics(report),
        [Side::Gold, Side::Gate].map(|side| diagnostic(
            DiagnosticKind::AmbiguousName,
            Some(side),
            "u.r",
            "the instance `u.r` of cell `DFF` and the instance `u.r` are both named `u.r` once expanded"
        ))
    );
}

#[test]
fn reads_an_escaped_name_spelled_as_an_operator_or_punctuation() {
    // As `write_verilog -noattr` of Yosys writes a wire named `~`, `(`
    // or `;`.
    let gate = "module m (input a, output y);
        wire \\~ ;
        wire \\( ;
        wire \\; ;
        assign \\~  = a;
        assign \\(  = \\~ ;
        assign \\;  = ~ \\( ;
        assign y = ~ \\; ;
    endmodule";
    assert_eq!(
        Case::gold_cells(
            "module m (input a, output y); assign y = a; endmodule",
            gate
        )
        .check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
}

#[test]
fn reads_an_escaped_name_as_the_type_of_an_instance() {
    // As Yosys writes an instance of a module or cell named `logic.inv`.
    let gate = "module m (input a, output y);
        \\logic.inv  u (.A(a), .Y(y));
    endmodule
    module \\logic.inv  (input A, output Y); assign Y = ~A; endmodule";
    assert_eq!(
        Case::gold_cells(
            "module m (input a, output y); assign y = ~a; endmodule",
            gate
        )
        .check(),
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints::default()
        }
    );
}

const REGBANK_GOLD: &str = include_str!("../fixtures/lec/regbank_gold.v");
const REGBANK_SCAN: &str = include_str!("../fixtures/lec/regbank_scan.v");
const REGBANK_SCAN_BUG: &str = include_str!("../fixtures/lec/regbank_scan_bug.v");

/// The scan pins of the scan-inserted bank held off, and its scan output
/// left out: what a functional comparison of the bank asks for.
fn scan_off() -> (Vec<Held<&'static str>>, Vec<&'static str>) {
    (
        vec![
            Held {
                input: "scan_en",
                bit: None,
                value: "1'b0",
            },
            Held {
                input: "scan_in",
                bit: None,
                value: "1'b0",
            },
        ],
        vec!["scan_out"],
    )
}

impl Case {
    /// The report of the pair under `held` and `ignored`.
    fn constrained(&self, held: &[Held<&str>], ignored: &[&str]) -> Report {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        check_with(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &Options {
                held,
                ignored,
                ..Options::default()
            },
        )
    }

    /// The certificate of the pair under `held` and `ignored`, or the
    /// report that says there is none.
    fn certify_constrained(
        &self,
        held: &[Held<&str>],
        ignored: &[&str],
    ) -> Result<Certificate, Report> {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        certify(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &Options {
                held,
                ignored,
                ..Options::default()
            },
        )
    }

    /// Evaluates both netlists under the assignment of `witness` and
    /// confirms the values it reports, and that they differ. A port one
    /// netlist has alone is named `gold.x` or `gate.x`: each side reads its
    /// own under `x`.
    fn replay_constrained(&self, witness: &Witness) {
        let value = |design: &Design, cells: &Library, side: &str, other: &str| {
            let module = &design.modules()[0];
            let prefix = format!("{side}.");
            let inputs: Values = witness
                .inputs
                .iter()
                .filter(|(name, _)| !name.starts_with(other))
                .map(|(name, value)| {
                    let name = name.strip_prefix(&prefix).unwrap_or(name);
                    (name.to_owned(), value.clone())
                })
                .collect();
            let bits = settle(module, cells, &inputs, &witness.state, &witness.black_boxes);
            endpoint_value(module, cells, &bits, &witness.state, &witness.endpoint)
        };
        let gold = value(&self.gold, &self.gold_cells, "gold", "gate.");
        let gate = value(&self.gate, &self.gate_cells, "gate", "gold.");
        assert_eq!((&gold, &gate), (&witness.gold, &witness.gate));
        assert_ne!(gold, gate, "{:?} does not differ", witness.endpoint);
    }
}

#[test]
fn a_scan_inserted_bank_is_uncomparable_until_its_scan_pins_are_held_and_its_scan_output_ignored() {
    let case = Case::new(REGBANK_GOLD, GOLD_CELLS, REGBANK_SCAN, GATE_CELLS);
    let diagnostics = diagnostics(case.check());
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostic| (diagnostic.kind, diagnostic.name.as_str()))
            .collect::<Vec<_>>(),
        [
            (DiagnosticKind::UnmatchedInput, "scan_en"),
            (DiagnosticKind::UnmatchedInput, "scan_in"),
            (DiagnosticKind::UnmatchedOutput, "scan_out"),
        ]
    );
    // With the scan enable and the scan input held off, and the scan output
    // left out, the bank equals its reference at every endpoint, and the
    // report says what it was compared under.
    let (held, ignored) = scan_off();
    let report = case.constrained(&held, &ignored);
    assert_eq!(
        report,
        Report::Equivalent {
            registers: same_named(&["r0", "r1", "r2", "r3"]),
            endpoints: 13,
            constraints: Constraints {
                held: held
                    .iter()
                    .map(|held| Held {
                        input: held.input.to_owned(),
                        bit: held.bit,
                        value: held.value.to_owned(),
                    })
                    .collect(),
                ignored: ignored.iter().map(|name| name.to_string()).collect(),
                black_boxes: Vec::new(),
            },
        }
    );
    assert_eq!(
        report.to_json(),
        concat!(
            r#"{"verdict":"equivalent","endpoints":13,"registers":{"total":4,"by_net_name":0,"#,
            r#""complemented":0,"truncated":false,"pairs":["#,
            r#"{"gold":"r0","gate":"r0","matched_by":"instance_name","complemented":false},"#,
            r#"{"gold":"r1","gate":"r1","matched_by":"instance_name","complemented":false},"#,
            r#"{"gold":"r2","gate":"r2","matched_by":"instance_name","complemented":false},"#,
            r#"{"gold":"r3","gate":"r3","matched_by":"instance_name","complemented":false}]},"#,
            r#""constraints":{"held":[{"input":"scan_en","value":"1'b0"},"#,
            r#"{"input":"scan_in","value":"1'b0"}],"ignored":["scan_out"]}}"#
        )
    );
    // A report made without a hold or an ignore does not mention them.
    let plain = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS).check();
    assert_eq!(plain.to_json(), r#"{"verdict":"equivalent","endpoints":2}"#);
}

#[test]
fn a_certificate_states_the_constraints_it_was_made_under() {
    let case = Case::new(REGBANK_GOLD, GOLD_CELLS, REGBANK_SCAN, GATE_CELLS);
    let (held, ignored) = scan_off();
    let certificate = case.certify_constrained(&held, &ignored).unwrap();
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    assert_eq!(
        certificate.constraints(),
        &Constraints {
            held: held
                .iter()
                .map(|held| Held {
                    input: held.input.to_owned(),
                    bit: held.bit,
                    value: held.value.to_owned(),
                })
                .collect(),
            ignored: ignored.iter().map(|name| name.to_string()).collect(),
            black_boxes: Vec::new(),
        }
    );
    // The held inputs are constants: the formula holds no variable for
    // them, and they are named by their side.
    let map = certificate_map(&certificate);
    assert_eq!(
        map["inputs"],
        serde_json::json!([
            {"name": "clk", "variables": [null]},
            {"name": "rst_n", "variables": [null]},
            {"name": "en", "variables": [null]},
            {"name": "d", "variables": [null, null, null, null]},
            {"name": "gate.scan_en", "variables": [null]},
            {"name": "gate.scan_in", "variables": [null]},
        ])
    );
    assert_eq!(
        map["constraints"]["ignored"],
        serde_json::json!(["scan_out"])
    );
    assert_eq!(
        map["constraints"]["held"],
        serde_json::json!([
            {"input": "scan_en", "value": "1'b0"},
            {"input": "scan_in", "value": "1'b0"}
        ])
    );
    // The same pair without constraints has no certificate, and a
    // certificate of an unconstrained pair names none.
    let adder = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS)
        .certify()
        .unwrap();
    assert!(adder.to_json().contains("\"inputs\":[{\"name\":\"a\""));
    assert!(!adder.to_json().contains("constraints"));
}

#[test]
fn a_wrong_scan_polarity_differs_with_the_scan_enable_held_off_and_its_witness_shows_the_hold() {
    let case = Case::new(REGBANK_GOLD, GOLD_CELLS, REGBANK_SCAN_BUG, GATE_CELLS);
    let (held, ignored) = scan_off();
    let Report::NonEquivalent {
        endpoints,
        differing,
        truncated,
        witnesses,
        constraints,
        ..
    } = case.constrained(&held, &ignored)
    else {
        panic!("the scan multiplexers have the wrong polarity");
    };
    assert_eq!((endpoints, differing, truncated), (13, 4, false));
    let reported: Vec<(EndpointKind, &str)> = witnesses
        .iter()
        .map(|witness| (witness.endpoint.kind, witness.endpoint.name.as_str()))
        .collect();
    assert_eq!(
        reported,
        [
            (EndpointKind::NextState, "r0"),
            (EndpointKind::NextState, "r1"),
            (EndpointKind::NextState, "r2"),
            (EndpointKind::NextState, "r3"),
        ]
    );
    for witness in &witnesses {
        // The held inputs are at their constants, under the name of their
        // side, and the ignored output is nowhere.
        assert_eq!(witness.inputs["gate.scan_en"], "1'b0");
        assert_eq!(witness.inputs["gate.scan_in"], "1'b0");
        assert!(!witness.inputs.contains_key("scan_out"));
        assert_eq!(witness.inputs.len(), 6);
        case.replay_constrained(witness);
    }
    assert_eq!(constraints.held.len(), 2);
    // The faulty bank equals its reference with the scan enable held high:
    // that is the level its multiplexers take as functional.
    let high = [Held {
        input: "scan_en",
        bit: None,
        value: "1'b1",
    }];
    assert!(matches!(
        case.constrained(&high, &["scan_in", "scan_out"]),
        Report::Equivalent { .. }
    ));
}

#[test]
fn an_ignored_input_is_free_on_each_side_and_an_ignored_output_is_not_compared() {
    // `mode` is read by neither output, and `bypass` mirrors it on the
    // netlist under test alone.
    let gold = "module m (input a, input mode, output y); assign y = a; endmodule";
    let gate = "module m (input a, input mode, output y, output bypass);
        assign y = a;
        assign bypass = mode;
    endmodule";
    let case = Case::gold_cells(gold, gate);
    let report = case.constrained(&[], &["bypass", "mode"]);
    assert_eq!(
        report,
        Report::Equivalent {
            registers: Default::default(),
            endpoints: 1,
            constraints: Constraints {
                held: Vec::new(),
                ignored: vec!["bypass".to_owned(), "mode".to_owned()],
                black_boxes: Vec::new(),
            },
        }
    );
    // The certificate names the port of each side apart.
    let certificate = case.certify_constrained(&[], &["bypass", "mode"]).unwrap();
    let map = certificate_map(&certificate);
    let names: Vec<&str> = map["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|port| port["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["a", "gold.mode", "gate.mode"]);
    // An ignored input is matched by nothing, so two sides that read it to
    // different effects differ, and the witness shows a value per side.
    let gold = "module m (input mode, output y); assign y = mode; endmodule";
    let gate = "module m (input mode, output y); assign y = ~mode; endmodule";
    let case = Case::gold_cells(gold, gate);
    let Report::NonEquivalent { witnesses, .. } = case.constrained(&[], &[]) else {
        panic!("a matched input makes the two agree");
    };
    assert_eq!(witnesses[0].inputs.len(), 1);
    let Report::NonEquivalent { witnesses, .. } = case.constrained(&[], &["mode"]) else {
        panic!("an ignored input is free on each side");
    };
    assert_eq!(witnesses[0].inputs.len(), 2);
    assert_eq!(
        witnesses[0].inputs["gold.mode"],
        witnesses[0].inputs["gate.mode"]
    );
    case.replay_constrained(&witnesses[0]);
    // A held input may exist on one side alone, and is a constant there.
    let gate =
        "module m (input a, input test_mode, output y); assign y = a & (~test_mode); endmodule";
    let case = Case::gold_cells(
        "module m (input a, output y); assign y = a; endmodule",
        gate,
    );
    let held = [Held {
        input: "test_mode",
        bit: None,
        value: "1'b0",
    }];
    assert!(case.certify_constrained(&held, &[]).is_ok());
    // Held the other way, the two differ, and the witness shows the hold.
    let held = [Held {
        input: "test_mode",
        bit: None,
        value: "1'b1",
    }];
    let Report::NonEquivalent { witnesses, .. } = case.constrained(&held, &[]) else {
        panic!("the test mode gates the output");
    };
    assert_eq!(witnesses[0].inputs["gate.test_mode"], "1'b1");
    assert_eq!(
        (&witnesses[0].gold, &witnesses[0].gate),
        (&"1'b1".to_owned(), &"1'b0".to_owned())
    );
    case.replay_constrained(&witnesses[0]);
    // An input one side has alone that is neither held nor ignored stays a
    // diagnostic, as does one held at some of its bits only.
    let found = diagnostics(case.constrained(&[], &[]));
    assert_eq!(
        found
            .iter()
            .map(|diagnostic| (diagnostic.kind, diagnostic.side, diagnostic.name.as_str()))
            .collect::<Vec<_>>(),
        [(
            DiagnosticKind::UnmatchedInput,
            Some(Side::Gate),
            "test_mode"
        )]
    );
    let partial = [Held {
        input: "d",
        bit: Some(1),
        value: "1'b0",
    }];
    let case = Case::new(REGBANK_GOLD, GOLD_CELLS, REGBANK_SCAN, GATE_CELLS);
    let found = diagnostics(case.constrained(&partial, &["scan_out"]));
    assert_eq!(
        found
            .iter()
            .map(|diagnostic| (diagnostic.kind, diagnostic.name.as_str()))
            .collect::<Vec<_>>(),
        [
            (DiagnosticKind::UnmatchedInput, "scan_en"),
            (DiagnosticKind::UnmatchedInput, "scan_in"),
        ]
    );
}

#[test]
fn holding_an_input_keeps_an_unmatched_output_of_the_same_name() {
    let input = "module m (input a, input mode, output y); assign y = a & ~mode; endmodule";
    let output =
        "module m (input a, output mode, output y); assign mode = a; assign y = a; endmodule";
    let held = [Held {
        input: "mode",
        bit: None,
        value: "1'b0",
    }];

    for (gold, gate, output_side) in [(input, output, Side::Gate), (output, input, Side::Gold)] {
        let case = Case::gold_cells(gold, gate);
        let found = diagnostics(case.constrained(&held, &[]));
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].kind, DiagnosticKind::UnmatchedOutput);
        assert_eq!(found[0].side, Some(output_side));
        assert_eq!(found[0].name, "mode");
    }
}

#[test]
fn a_bit_is_held_by_its_declared_index_and_a_whole_input_by_its_width() {
    // The second bit of `y` is the constant 1 on the netlist under test:
    // the two agree exactly when the second bit of `d` is set.
    let gold = "module m (input [3:0] d, output [3:0] y); assign y = d; endmodule";
    let gate = "module m (input [3:0] d, output [3:0] y);
        assign y[3] = d[3];
        assign y[2] = d[2] | (~d[2]);
        assign y[1] = d[1];
        assign y[0] = d[0];
    endmodule";
    let case = Case::gold_cells(gold, gate);
    let bit = |bit: i32, value: &'static str| {
        vec![Held {
            input: "d",
            bit: Some(bit),
            value,
        }]
    };
    let whole = |value: &'static str| {
        vec![Held {
            input: "d",
            bit: None,
            value,
        }]
    };
    assert!(matches!(
        case.constrained(&bit(2, "1'b1"), &[]),
        Report::Equivalent { .. }
    ));
    let Report::NonEquivalent { witnesses, .. } = case.constrained(&bit(2, "1'b0"), &[]) else {
        panic!("the second bit is 0 on one side and 1 on the other");
    };
    // The witness holds the bit, the second from the left bound, and the
    // other bits are free.
    assert!(!digits(&witnesses[0].inputs["d"], 4)[1]);
    assert!(!digits(&witnesses[0].gold, 4)[1]);
    assert!(digits(&witnesses[0].gate, 4)[1]);
    // Another bit held leaves the difference, whichever level it is held at.
    for value in ["1'b0", "1'b1"] {
        assert!(matches!(
            case.constrained(&bit(1, value), &[]),
            Report::NonEquivalent { .. }
        ));
    }
    // A whole input is held at a value as wide as the port: at the one
    // that sets the bit the two agree, at any other they do not.
    assert!(matches!(
        case.constrained(&whole("4'b0100"), &[]),
        Report::Equivalent { .. }
    ));
    for value in ["4'b0000", "4'b1011"] {
        let Report::NonEquivalent { witnesses, .. } = case.constrained(&whole(value), &[]) else {
            panic!("{value} does not set the bit the two agree on");
        };
        assert_eq!(witnesses[0].inputs["d"], value);
    }
    // A left bound that is not the highest index: the bit is still named
    // by its declared index, from the left bound.
    let gold = "module m (input [1:4] d, output y); assign y = d[2]; endmodule";
    let gate = "module m (input [1:4] d, output y); assign y = d[2] | (~d[2]); endmodule";
    let case = Case::gold_cells(gold, gate);
    assert!(matches!(
        case.constrained(&bit(2, "1'b1"), &[]),
        Report::Equivalent { .. }
    ));
    assert!(matches!(
        case.constrained(&bit(3, "1'b1"), &[]),
        Report::NonEquivalent { .. }
    ));
    let Report::NonEquivalent { witnesses, .. } = case.constrained(&bit(2, "1'b0"), &[]) else {
        panic!("the bit is 0 on one side and 1 on the other");
    };
    // `d` is [1:4]: its left bound is 1, and the held bit is the second
    // from it.
    assert!(!digits(&witnesses[0].inputs["d"], 4)[1]);
    assert!(digits(&witnesses[0].gate, 1)[0]);
}

/// One hold or ignore that cannot be applied: what was given, and the
/// diagnostic it must give.
type HoldCase = (Vec<Held<&'static str>>, Vec<&'static str>, Vec<Diagnostic>);

#[test]
fn a_hold_or_an_ignore_that_cannot_be_applied_is_a_diagnostic_that_names_it() {
    let case = Case::new(REGBANK_GOLD, GOLD_CELLS, REGBANK_SCAN, GATE_CELLS);
    let hold =
        |input: &'static str, bit: Option<i32>, value: &'static str| Held { input, bit, value };
    let one = |held: Held<&'static str>, ignored: &[&'static str], expected: Diagnostic| {
        (vec![held], ignored.to_vec(), vec![expected])
    };
    let both = |first: Held<&'static str>, second: Held<&'static str>, expected: Diagnostic| {
        (vec![first, second], Vec::new(), vec![expected])
    };
    let cases: Vec<HoldCase> = vec![
        // No netlist has the input, and an output is no input.
        one(
            hold("nope", None, "1'b0"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "nope",
                "no netlist has an input port of this name",
            ),
        ),
        one(
            hold("scan_out", None, "1'b0"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "scan_out",
                "no netlist has an input port of this name",
            ),
        ),
        // Values that do not fit a scalar, a whole bus, or a selected bit.
        one(
            hold("scan_en", None, "2'b00"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                Some(Side::Gate),
                "scan_en",
                "`scan_en` is 1 bit wide and the value has 2",
            ),
        ),
        one(
            hold("d", None, "1'b0"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d",
                "`d` is 4 bits wide and the value has 1",
            ),
        ),
        one(
            hold("d", Some(2), "4'b0100"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d[2]",
                "`d[2]` is 1 bit wide and the value has 4",
            ),
        ),
        // Not a sized binary constant.
        one(
            hold("scan_en", None, "0"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                Some(Side::Gate),
                "scan_en",
                "`0` is not a sized binary constant such as 1'b0",
            ),
        ),
        // A bit outside the bus takes precedence over a width mismatch.
        one(
            hold("d", Some(4), "4'b0000"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d[4]",
                "`d` is [3:0], and it has no bit 4",
            ),
        ),
        // A scalar has no declared bit index.
        one(
            hold("scan_en", Some(0), "1'b0"),
            &[],
            diagnostic(
                DiagnosticKind::HeldInput,
                Some(Side::Gate),
                "scan_en[0]",
                "`scan_en` is one bit wide, and it has no bit 0",
            ),
        ),
        // A bit held twice, and a bit given again through its whole input,
        // whichever way round.
        both(
            hold("d", Some(2), "1'b0"),
            hold("d", Some(2), "1'b1"),
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d[2]",
                "the bit is held twice",
            ),
        ),
        both(
            hold("d", None, "4'b0000"),
            hold("d", Some(2), "1'b1"),
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d[2]",
                "the bit is held twice",
            ),
        ),
        both(
            hold("d", Some(2), "1'b1"),
            hold("d", None, "4'b0000"),
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d",
                "a bit of the port is held twice",
            ),
        ),
        // A whole input given twice, at the same value or another.
        both(
            hold("d", None, "4'b0000"),
            hold("d", None, "4'b0000"),
            diagnostic(
                DiagnosticKind::HeldInput,
                None,
                "d",
                "a bit of the port is held twice",
            ),
        ),
        // A port both held and ignored, an ignored port no netlist has, and
        // one ignored twice.
        one(
            hold("scan_en", None, "1'b0"),
            &["scan_en"],
            diagnostic(
                DiagnosticKind::IgnoredPort,
                None,
                "scan_en",
                "the port is ignored, and an ignored port cannot be held",
            ),
        ),
        (
            Vec::new(),
            vec!["nope"],
            vec![diagnostic(
                DiagnosticKind::IgnoredPort,
                None,
                "nope",
                "no netlist has a port of this name",
            )],
        ),
        (
            Vec::new(),
            vec!["scan_out", "scan_out"],
            vec![diagnostic(
                DiagnosticKind::IgnoredPort,
                None,
                "scan_out",
                "the port is ignored twice",
            )],
        ),
    ];
    for (held, ignored, expected) in cases {
        let report = case.constrained(&held, &ignored);
        assert!(
            matches!(report, Report::Unknown { .. }),
            "{held:?} {ignored:?}"
        );
        // The diagnostic is there; what else the pair reports about its
        // unmatched ports is not this test's concern.
        let found = diagnostics(report);
        for expected in expected {
            assert!(
                found.contains(&expected),
                "{held:?} {ignored:?}: {expected:?} is not among {found:?}"
            );
        }
    }
}

// Registers paired by the nets they drive.

const REG_CELLS: &str = r#"library ( registers ) {
    cell ( INV ) {
        pin ( A ) { direction : input; }
        pin ( Y ) { direction : output; function : "!A"; }
    }
    cell ( BUF ) {
        pin ( A ) { direction : input; }
        pin ( Y ) { direction : output; function : "A"; }
    }
    cell ( DFF ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; }
        pin ( D ) { direction : input; }
        pin ( CK ) { direction : input; }
        pin ( Q ) { direction : output; function : "IQ"; }
        pin ( QN ) { direction : output; function : "IQN"; }
    }
    cell ( DFFR ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN"; }
        pin ( D ) { direction : input; }
        pin ( CK ) { direction : input; }
        pin ( RN ) { direction : input; }
        pin ( Q ) { direction : output; function : "IQ"; }
        pin ( QN ) { direction : output; function : "!IQ"; }
    }
    cell ( DFFS ) {
        ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; preset : "!SN"; }
        pin ( D ) { direction : input; }
        pin ( CK ) { direction : input; }
        pin ( SN ) { direction : input; }
        pin ( Q ) { direction : output; function : "IQ"; }
        pin ( QN ) { direction : output; function : "IQN"; }
    }
}"#;

impl Case {
    fn registers_of(gold: &str, gate: &str) -> Self {
        Self::new(gold, REG_CELLS, gate, REG_CELLS)
    }

    /// The report with registers paired by instance name alone.
    fn by_name(&self) -> Report {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        check_with(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &Options {
                match_nets: false,
                ..Options::default()
            },
        )
    }

    /// Replays a witness on a pair whose registers are paired under other
    /// names or polarities: the gate side is read at the endpoint and state
    /// the witness itself names.
    fn replay_paired(&self, witness: &Witness) {
        let value = |design: &Design, cells: &Library, state: &Values, endpoint: &Endpoint| {
            let module = &design.modules()[0];
            let bits = settle(module, cells, &witness.inputs, state, &witness.black_boxes);
            endpoint_value(module, cells, &bits, state, endpoint)
        };
        let gold = value(
            &self.gold,
            &self.gold_cells,
            &witness.state,
            &witness.endpoint,
        );
        let (endpoint, complemented) = witness.revised_endpoint();
        let mut gate = value(
            &self.gate,
            &self.gate_cells,
            witness.revised_state(),
            &endpoint,
        );
        if complemented {
            gate = match gate.as_str() {
                "1'b0" => "1'b1".to_owned(),
                _ => "1'b0".to_owned(),
            };
        }
        assert_eq!(
            (&gold, &gate),
            (&witness.gold, &witness.gate),
            "{witness:?}"
        );
        assert_ne!(gold, gate);
    }

    /// Every witness of a difference, replayed, and the endpoints it is at.
    fn differing_paired(&self) -> Vec<(EndpointKind, String)> {
        let report = self.check();
        let Report::NonEquivalent { witnesses, .. } = report else {
            panic!("not a difference: {report:?}");
        };
        witnesses
            .iter()
            .map(|witness| {
                self.replay_paired(witness);
                (witness.endpoint.kind, witness.endpoint.name.clone())
            })
            .collect()
    }
}

fn pairing(report: &Report) -> Vec<(&str, &str, MatchedBy, bool)> {
    let Report::Equivalent { registers, .. } = report else {
        panic!("not equivalent: {report:?}");
    };
    registers
        .pairs
        .iter()
        .map(|pair| {
            (
                pair.gold.as_str(),
                pair.gate.as_str(),
                pair.matched_by,
                pair.complemented,
            )
        })
        .collect()
}

/// Two registers that load different inputs, under the instance names
/// `first` and `second`.
fn two_registers(first: &str, second: &str) -> String {
    format!(
        "module m (input a, input b, input clk, output y, output z);
            wire s, t;
            DFF {first} (.D(a), .CK(clk), .Q(s));
            DFF {second} (.D(b), .CK(clk), .Q(t));
            BUF u (.A(s), .Y(y));
            INV v (.A(t), .Y(z));
        endmodule"
    )
}

#[test]
fn coinciding_automatic_instance_names_do_not_override_the_net_names() {
    let case = Case::registers_of(&two_registers("_1_", "_2_"), &two_registers("_2_", "_1_"));
    assert_eq!(
        pairing(&case.check()),
        [
            ("_1_", "_2_", MatchedBy::NetName, false),
            ("_2_", "_1_", MatchedBy::NetName, false),
        ]
    );
    let certificate = case.certify().unwrap();
    assert_eq!(certificate.registers().by_net_name, 2);
    assert_eq!(
        certificate_map(&certificate)["states"][0],
        serde_json::json!({
            "name": "_1_", "variable": null, "gate": "_2_",
            "matched_by": "net_name", "net": "s", "complemented": false
        })
    );
    // Paired by name alone, the two swap their data.
    assert!(matches!(case.by_name(), Report::NonEquivalent { .. }));
}

#[test]
fn automatic_names_that_do_not_coincide_pair_by_net() {
    let case = Case::registers_of(
        &two_registers("_10_", "_11_"),
        &two_registers("_20_", "_21_"),
    );
    assert_eq!(pairing(&case.check()).len(), 2);
    assert_eq!(diagnostics(case.by_name()).len(), 4);
}

#[test]
fn swapped_register_names_are_equivalent_only_when_the_circuits_are() {
    // Instance names that are not automatic are trusted over the nets.
    let gold = two_registers("first", "second");
    let swapped = two_registers("second", "first");
    let case = Case::registers_of(&gold, &swapped);
    let differing = case.differing_paired();
    assert!(differing.contains(&(EndpointKind::NextState, "first".to_owned())));
    // Outputs that read the two registers alike cannot tell them apart:
    // with one data input, the swapped pairing is as good as the straight
    // one, and with two it is not.
    let symmetric = |netlist: &str| {
        netlist
            .replace("BUF u (.A(s), .Y(y));", "assign y = s & t;")
            .replace("INV v (.A(t), .Y(z));", "assign z = s | t;")
    };
    let one_input = |netlist: String| symmetric(&netlist.replace(".D(b)", ".D(a)"));
    let case = Case::registers_of(&one_input(gold.clone()), &one_input(swapped.clone()));
    assert_eq!(
        pairing(&case.check()),
        [
            ("first", "first", MatchedBy::InstanceName, false),
            ("second", "second", MatchedBy::InstanceName, false),
        ]
    );
    let case = Case::registers_of(&symmetric(&gold), &symmetric(&swapped));
    assert!(!case.differing_paired().is_empty());
    // Swapped nets on automatic names: each net pairs a register that
    // loads the other input.
    let case = Case::registers_of(
        &two_registers("_1_", "_2_"),
        &two_registers("_1_", "_2_")
            .replace(".D(a)", ".D(x)")
            .replace(".D(b)", ".D(a)")
            .replace(".D(x)", ".D(b)"),
    );
    assert_eq!(case.differing_paired().len(), 2);
}

#[test]
fn a_complemented_pair_compares_the_data_inverted_and_clear_with_preset() {
    let gold = "module m (input d, input clk, input rst_n, output y);
        wire s;
        DFFR _1_ (.D(d), .CK(clk), .RN(rst_n), .Q(s));
        BUF u (.A(s), .Y(y));
    endmodule";
    // The net `s` is on the inverted output, and the true output is on an
    // automatic net.
    let gate = "module m (input d, input clk, input rst_n, output y);
        wire s, n, _9_;
        INV i (.A(d), .Y(n));
        DFFS _7_ (.D(n), .CK(clk), .SN(rst_n), .Q(_9_), .QN(s));
        BUF u (.A(s), .Y(y));
    endmodule";
    let case = Case::registers_of(gold, gate);
    assert_eq!(
        pairing(&case.check()),
        [("_1_", "_7_", MatchedBy::NetName, true)]
    );
    assert_eq!(case.certify().unwrap().registers().complemented, 1);
    // The same the other way round.
    let back = Case::registers_of(gate, gold);
    assert_eq!(
        pairing(&back.check()),
        [("_7_", "_1_", MatchedBy::NetName, true)]
    );

    // Data that is not inverted.
    let case = Case::registers_of(gold, &gate.replace(".D(n)", ".D(d)"));
    assert_eq!(
        case.differing_paired(),
        [(EndpointKind::NextState, "_1_".to_owned())]
    );
    // A clear where the preset has to be: the complement is set to 0 when
    // the reference is, and so does not stay its complement.
    let cleared = gate
        .replace("DFFS", "DFFR")
        .replace(".SN(rst_n)", ".RN(rst_n)");
    let case = Case::registers_of(gold, &cleared);
    assert_eq!(
        case.differing_paired(),
        [
            (EndpointKind::Clear, "_1_".to_owned()),
            (EndpointKind::Preset, "_1_".to_owned()),
        ]
    );
}

#[test]
fn ambiguous_candidates_stay_unmatched_and_are_listed_up_to_a_bound() {
    // One register of the reference drives ten nets, each the net of one
    // register of the netlist under test.
    let pins: String = (0..10)
        .map(|i| format!("pin ( Q{i} ) {{ direction : output; function : \"IQ\"; }}\n"))
        .collect();
    let cells = REG_CELLS.replacen(
        "cell ( INV )",
        &format!(
            "cell ( WIDE ) {{
                ff ( IQ, IQN ) {{ next_state : \"D\"; clocked_on : \"CK\"; }}
                pin ( D ) {{ direction : input; }}
                pin ( CK ) {{ direction : input; }}
                {pins}
            }}
            cell ( INV )"
        ),
        1,
    );
    let connections: String = (0..10).map(|i| format!(", .Q{i}(n{i})")).collect();
    let registers: String = (0..10)
        .map(|i| format!("DFF r{i} (.D(d), .CK(clk), .Q(n{i}));\n"))
        .collect();
    let wires: Vec<String> = (0..10).map(|i| format!("n{i}")).collect();
    let wires = wires.join(", ");
    let module = |body: &str| {
        format!("module m (input d, input clk, output y); wire {wires}; assign y = n0; {body} endmodule")
    };
    let case = Case::new(
        &module(&format!("WIDE _1_ (.D(d), .CK(clk){connections});")),
        &cells,
        &module(&registers),
        &cells,
    );
    let found = diagnostics(case.check());
    assert_eq!(found.len(), 11);
    assert!(found
        .iter()
        .all(|diagnostic| diagnostic.kind == DiagnosticKind::AmbiguousMatch));
    assert_eq!(
        (found[0].side, found[0].name.as_str()),
        (Some(Side::Gold), "_1_")
    );
    assert!(found[0].detail.ends_with("`r7` (net `n7`), 2 more"));
    assert!(found[1].detail.ends_with("`_1_` (net `n0`)"));
}

#[test]
fn an_automatic_instance_name_pairs_only_where_the_nets_say_nothing() {
    let gold = "module m (input d, input clk, output y);
        wire _5_;
        DFF _1_ (.D(d), .CK(clk), .Q(_5_));
        BUF u (.A(_5_), .Y(y));
    endmodule";
    let case = Case::registers_of(gold, gold);
    assert_eq!(
        pairing(&case.check()),
        [("_1_", "_1_", MatchedBy::InstanceName, false)]
    );
    // One side names its net, the other does not.
    let named = gold.replace("_5_", "s");
    assert_eq!(
        pairing(&Case::registers_of(gold, &named).check()),
        [("_1_", "_1_", MatchedBy::InstanceName, false)]
    );
    // Both name their nets, and differently.
    let other = gold.replace("_5_", "t");
    let found = diagnostics(Case::registers_of(&named, &other).check());
    assert_eq!(found.len(), 2);
    assert!(found
        .iter()
        .all(|diagnostic| diagnostic.kind == DiagnosticKind::UnmatchedState));
}

#[test]
fn the_listed_pairs_are_bounded_and_the_certificate_holds_all() {
    let netlist = two_registers("_1_", "_2_");
    let case = Case::registers_of(&netlist, &netlist);
    let Report::Equivalent { registers, .. } = case.check_with(&Limits {
        registers: 1,
        ..Limits::default()
    }) else {
        panic!("a netlist equals itself");
    };
    assert_eq!(
        (registers.total, registers.pairs.len(), registers.truncated),
        (2, 1, true)
    );
    let map = certificate_map(&case.certify().unwrap());
    assert_eq!(map["states"].as_array().unwrap().len(), 2);
}

#[test]
fn a_witness_names_its_gate_endpoint_beyond_the_listed_pairs() {
    let case = Case::registers_of(
        "module m (input d, input clk, output q);
            DFF _1_ (.D(d), .CK(clk), .Q(q));
        endmodule",
        "module m (input d, input clk, output q);
            DFF _7_ (.D(1'b0), .CK(clk), .Q(q));
        endmodule",
    );
    let Report::NonEquivalent {
        witnesses,
        registers,
        ..
    } = case.check_with(&Limits {
        registers: 0,
        ..Limits::default()
    })
    else {
        panic!("the next states differ");
    };
    assert!(registers.pairs.is_empty());
    assert_eq!(
        witnesses[0].gate_endpoint,
        Some(GateEndpoint {
            kind: EndpointKind::NextState,
            name: "_7_".to_owned(),
            complemented: false,
        })
    );
    case.replay_paired(&witnesses[0]);
}

#[test]
fn an_inverted_output_defined_through_another_pin_still_pairs() {
    let cells = REG_CELLS.replacen(r#"function : "IQN";"#, r#"function : "!Q";"#, 1);
    let gold = "module m (input d, input clk, output q);
        DFF _1_ (.D(d), .CK(clk), .Q(q));
    endmodule";
    let gate = |data: &str| {
        format!(
            "module m (input d, input clk, output q);
                wire n; INV i (.A(d), .Y(n));
                DFF _7_ (.D({data}), .CK(clk), .QN(q));
            endmodule"
        )
    };
    let case = Case::new(gold, REG_CELLS, &gate("n"), &cells);
    assert_eq!(
        pairing(&case.check()),
        [("_1_", "_7_", MatchedBy::NetName, true)]
    );
    let faulty = Case::new(gold, REG_CELLS, &gate("d"), &cells);
    assert_eq!(
        faulty.differing_paired(),
        [(EndpointKind::NextState, "_1_".to_owned())]
    );
}

// Registers named through `assign` aliases of their outputs.

/// Two registers of the reference, under the names `first` and `second`,
/// each driving a bit of the output `y` directly.
fn aliased_gold(first: &str, second: &str) -> String {
    format!(
        "module m (input clk, input [1:0] a, output [1:0] y);
            DFF {first} (.CK(clk), .D(a[0]), .Q(y[0]));
            DFF {second} (.CK(clk), .D(a[1]), .Q(y[1]));
        endmodule"
    )
}

/// The two registers under automatic names, each driving an automatic net
/// that `assign` carries onto `y` through the wire `mid`.
fn aliased_gate(through: &str) -> String {
    format!(
        "module m (input clk, input [1:0] a, output [1:0] y);
            wire _7_, _8_; wire [1:0] mid;
            DFF _1_ (.CK(clk), .D(a[0]), .Q(_7_)); DFF _2_ (.CK(clk), .D(a[1]), .Q(_8_));
            assign mid = {{_8_, _7_}};
            {through}
        endmodule"
    )
}

#[test]
fn an_assign_alias_of_an_output_net_names_the_register() {
    // A concatenation onto a wire, then a part select and a bit select of it.
    let case = Case::registers_of(
        &aliased_gold("r0", "r1"),
        &aliased_gate("assign y[1] = mid[1]; assign y[0] = mid[0];"),
    );
    assert_eq!(
        pairing(&case.check()),
        [
            ("r0", "_1_", MatchedBy::NetName, false),
            ("r1", "_2_", MatchedBy::NetName, false),
        ]
    );
    let certificate = case.certify().unwrap();
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    assert_eq!(
        certificate_map(&certificate)["states"][1],
        serde_json::json!({
            "name": "r1", "variable": null, "gate": "_2_",
            "matched_by": "net_name", "net": "y[1]", "complemented": false
        })
    );
    // The whole wire at once, and a chain through a second wire.
    for through in [
        "assign y = mid;",
        "wire [1:0] out; assign out = mid; assign y = out;",
    ] {
        let case = Case::registers_of(&aliased_gold("r0", "r1"), &aliased_gate(through));
        assert_eq!(
            pairing(&case.check()),
            [
                ("r0", "_1_", MatchedBy::NetName, false),
                ("r1", "_2_", MatchedBy::NetName, false),
            ]
        );
        assert_eq!(case.check_sweeping(None), case.check());
    }
    // A fault in one data cone is found under the alias pairing.
    let faulty = aliased_gate("assign y = mid;").replace(".D(a[1]), .Q(_8_)", ".D(a[0]), .Q(_8_)");
    let case = Case::registers_of(&aliased_gold("r0", "r1"), &faulty);
    assert_eq!(
        case.differing_paired(),
        [(EndpointKind::NextState, "r1".to_owned())]
    );
    // Paired by instance name alone, the registers do not match at all.
    assert!(matches!(case.by_name(), Report::Unknown { .. }));
}

#[test]
fn an_inverted_alias_chain_pairs_complemented() {
    // The netlists under test hold the complement of each register, and
    // invert it back onto the output: the alias is reached with the other
    // parity than the reference reaches `y`.
    let gold = aliased_gold("r0", "r1");
    let complemented =
        aliased_gate("wire n0, n1; assign n0 = ~mid[0]; assign n1 = ~mid[1]; assign y = {n1, n0};")
            .replace(
                "DFF _1_ (.CK(clk), .D(a[0]), .Q(_7_)); DFF _2_ (.CK(clk), .D(a[1]), .Q(_8_));",
                "wire _9_, _10_; INV i0 (.A(a[0]), .Y(_9_)); INV i1 (.A(a[1]), .Y(_10_));\n\
             DFF _1_ (.CK(clk), .D(_9_), .Q(_7_)); DFF _2_ (.CK(clk), .D(_10_), .Q(_8_));",
            );
    let case = Case::registers_of(&gold, &complemented);
    assert_eq!(
        pairing(&case.check()),
        [
            ("r0", "_1_", MatchedBy::NetName, true),
            ("r1", "_2_", MatchedBy::NetName, true),
        ]
    );
    let certificate = case.certify().unwrap();
    assert_eq!(certificate.registers().complemented, 2);
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    // The same netlists with the reference on the other side.
    let back = Case::registers_of(&complemented, &gold);
    assert_eq!(
        pairing(&back.check()),
        [
            ("_1_", "r0", MatchedBy::NetName, true),
            ("_2_", "r1", MatchedBy::NetName, true),
        ]
    );
    // One data cone that is not inverted.
    let faulty = complemented.replace(".D(_10_), .Q(_8_)", ".D(a[1]), .Q(_8_)");
    let case = Case::registers_of(&gold, &faulty);
    assert_eq!(
        case.differing_paired(),
        [(EndpointKind::NextState, "r1".to_owned())]
    );
    // One alias inverted twice along its chain reaches `y` as the state
    // itself, so that pair is taken as plain, and the inverted data refutes
    // the pairing at the next state.
    let twice = complemented.replace(
        "assign n1 = ~mid[1];",
        "wire m1; assign m1 = ~mid[1]; assign n1 = ~m1;",
    );
    let case = Case::registers_of(&gold, &twice);
    let Report::NonEquivalent { registers, .. } = case.check() else {
        panic!("the inverted data differs");
    };
    assert_eq!(
        registers
            .pairs
            .iter()
            .map(|pair| (
                pair.gold.as_str(),
                pair.gate.as_str(),
                pair.matched_by,
                pair.complemented
            ))
            .collect::<Vec<_>>(),
        [
            ("r0", "_1_", MatchedBy::NetName, true),
            ("r1", "_2_", MatchedBy::NetName, false),
        ]
    );
    assert_eq!(
        case.differing_paired(),
        [(EndpointKind::NextState, "r1".to_owned())]
    );
}

#[test]
fn an_alias_that_is_not_an_identity_does_not_name_the_register() {
    let gold = aliased_gold("r0", "r1");
    // A function of the register and an input is no alias.
    let case = Case::registers_of(&gold, &aliased_gate("assign y = mid & a;"));
    let found = diagnostics(case.check());
    assert_eq!(found.len(), 4);
    assert!(found
        .iter()
        .all(|diagnostic| diagnostic.kind == DiagnosticKind::UnmatchedState));
    // An alias onto an automatic net leads nowhere.
    let case = Case::registers_of(&gold, &aliased_gate("wire _9_; assign _9_ = mid[0];"));
    assert_eq!(diagnostics(case.check()).len(), 4);
}

#[test]
fn aliases_with_several_candidates_are_ambiguous() {
    // One register of the reference reaches two nets, each the net of one
    // register of the netlist under test.
    let gold = "module m (input d, input clk, output y);
        wire s, t;
        DFF _1_ (.D(d), .CK(clk), .Q(s));
        assign t = s;
        assign y = t;
    endmodule";
    let gate = "module m (input d, input clk, output y);
        wire s, t;
        DFF _7_ (.D(d), .CK(clk), .Q(s)); DFF _8_ (.D(d), .CK(clk), .Q(t));
        assign y = s & t;
    endmodule";
    let found = diagnostics(Case::registers_of(gold, gate).check());
    assert_eq!(found.len(), 3);
    assert!(found
        .iter()
        .all(|diagnostic| diagnostic.kind == DiagnosticKind::AmbiguousMatch));
    assert_eq!(
        (found[0].side, found[0].name.as_str()),
        (Some(Side::Gold), "_1_")
    );
    assert!(found[0]
        .detail
        .ends_with("`_7_` (net `s`), `_8_` (net `t`)"));
    assert!(found[1].detail.ends_with("`_1_` (net `s`)"));
    assert!(found[2].detail.ends_with("`_1_` (net `t`)"));
}

#[test]
fn a_cycle_of_assignments_ends_in_a_diagnostic() {
    // The alias of the register inverts back onto its own output net, which
    // then has two drivers.
    let gold = "module m (input d, input clk, output y);
        wire q;
        DFF r (.D(d), .CK(clk), .Q(q));
        assign y = q;
    endmodule";
    let gate = "module m (input d, input clk, output y);
        wire a, b;
        DFF _1_ (.D(d), .CK(clk), .Q(a));
        assign b = ~a;
        assign a = b;
        assign y = a;
    endmodule";
    let case = Case::registers_of(gold, gate);
    // The walk of the aliases of `_1_` ends at the net it started from,
    // and the report is the cycle's own diagnostic.
    assert_eq!(
        diagnostics(case.check()),
        [diagnostic(
            DiagnosticKind::MultipleDrivers,
            Some(Side::Gate),
            "a",
            "more than one gate, assignment, cell output or input port drives this bit"
        )]
    );
}

/// A module over expressions in concatenations, replications and
/// conditionals, and the same function one bitwise operator at a time.
const STRUCTURAL: &str = "module m (input s, input [1:0] b, input [2:0] v, input a,\n  \
    output [3:0] y, output [3:0] z, output [3:0] w);\n  \
    assign y = v ? ~a : b;\n  \
    assign z = {2{s ^ a, b[0] ~^ b[1]}};\n  \
    assign w = {a & s, ~b, s ? a : b[1]};\nendmodule\n";

const BITWISE: &str = "module m (input s, input [1:0] b, input [2:0] v, input a,\n  \
    output [3:0] y, output [3:0] z, output [3:0] w);\n  \
    wire t, p, q;\n  \
    assign t = v[2] | v[1] | v[0];\n  \
    assign y[3] = t;\n  assign y[2] = t;\n  \
    assign y[1] = t | b[1];\n  assign y[0] = t & ~a | ~t & b[0];\n  \
    assign p = s & ~a | ~s & a;\n  assign q = b[0] & b[1] | ~b[0] & ~b[1];\n  \
    assign z[3] = p;\n  assign z[2] = q;\n  assign z[1] = p;\n  assign z[0] = q;\n  \
    assign w[3] = a & s;\n  assign w[2] = ~b[1];\n  assign w[1] = ~b[0];\n  \
    assign w[0] = s & a | ~s & b[1];\nendmodule\n";

#[test]
fn proves_concatenations_replications_and_conditionals_with_a_certificate() {
    let case = Case::gold_cells(STRUCTURAL, BITWISE);
    assert!(matches!(case.check(), Report::Equivalent { .. }));
    case.agrees_on_samples(256);
    let certificate = case.certify().unwrap();
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
}

#[test]
fn replays_a_single_bit_mutant_of_a_conditional() {
    let mutant = BITWISE.replace("y[1] = t | b[1];", "y[1] = t | b[0];");
    assert_ne!(mutant, BITWISE);
    let case = Case::gold_cells(STRUCTURAL, &mutant);
    case.differing(&[(EndpointKind::Output, "y")]);
}

#[test]
fn keeps_an_expression_through_a_hierarchy() {
    let hierarchy = "module m (input s, input a, output [1:0] y);\n  \
        sub u (.p({2{a}}), .s(s), .y(y));\nendmodule\n\
        module sub (input [1:0] p, input s, output [1:0] y);\n  \
        assign y = s ? ~p : {p[0], 1'b0};\nendmodule\n";
    let flat = "module m (input s, input a, output [1:0] y);\n  \
        assign y[1] = s & ~a | ~s & a;\n  assign y[0] = s & ~a;\nendmodule\n";
    let case = Case::gold_cells(hierarchy, flat);
    assert!(matches!(case.check(), Report::Equivalent { .. }));
}

#[test]
fn reports_a_replication_on_an_output_pin_of_a_library_cell() {
    let gold = "module m (input a, output y); BUF u (.A(a), .Y(y)); endmodule";
    let library = "library (l) { cell (BUF) { pin (A) { direction : input; } \
                   pin (Y) { direction : output; function : \"A\"; } } }";
    let check = |gate: &str| Case::new(gold, library, gate, library).check();
    // A replication at an input pin is a connection like any other.
    let input = gold.replace(".A(a)", ".A({1{a}})");
    assert!(matches!(check(&input), Report::Equivalent { .. }));
    let output = gold.replace(".Y(y)", ".Y({1{y}})");
    let found = diagnostics(check(&output));
    assert!(
        found.iter().any(|diagnostic| {
            diagnostic.kind == DiagnosticKind::UnsupportedCell
                && diagnostic.detail.contains("connected to a replication")
        }),
        "{found:?}"
    );
}

#[test]
fn an_assertion_holding_a_parenthesis_in_a_string_hides_no_flip_flop() {
    let netlist = |data: &str| {
        format!(
            "module top (input clk, input d, output y);
                 wire q;
                 assign y = d;
                 assert property (@(posedge clk) $test$plusargs(\"mode(\"));
                 dfq r (.D({data}), .CP(clk), .Q(q));
                 assert property (@(posedge clk) $test$plusargs(\"mode)\"));
             endmodule"
        )
    };
    let case = Case::new(&netlist("1'b0"), GATE_CELLS, &netlist("1'b1"), GATE_CELLS);
    case.differing(&[(EndpointKind::NextState, "r")]);
}

// Black boxes: cells and modules whose instances are compared by their pins.

/// Cells beside the inverter and the exclusive OR: a `RAM` whose output has
/// no function, and a `ROM` of the same two pins.
const BB_CELLS: &str = r#"library ( bb_cells ) {
    cell ( INV ) {
        pin ( A ) { direction : input; }
        pin ( Y ) { direction : output; function : "!A"; }
    }
    cell ( XOR2 ) {
        pin ( A ) { direction : input; }
        pin ( B ) { direction : input; }
        pin ( Y ) { direction : output; function : "A ^ B"; }
    }
    cell ( RAM ) {
        pin ( A ) { direction : input; }
        pin ( Q ) { direction : output; }
    }
    cell ( ROM ) {
        pin ( A ) { direction : input; }
        pin ( Q ) { direction : output; }
    }
}"#;

/// A read port whose address is `a`: the output of the black box `RAM u`
/// is ANDed with `b`.
const BB_GOLD: &str = "module m (input a, input b, output y);
    wire r;
    RAM u (.A(a), .Q(r));
    assign y = r & b;
endmodule";

/// The same, with the address inverted by an XOR with `b`.
const BB_FAULT: &str = "module m (input a, input b, output y);
    wire r, n;
    XOR2 x (.A(a), .B(b), .Y(n));
    RAM u (.A(n), .Q(r));
    assign y = r & b;
endmodule";

/// A Verilog stub of a memory, with buses and a clock pin, and a top that
/// reads it. The stub computes a constant, which a black box ignores.
const STUB: &str = "module RAM (input CLK, input [3:0] A, input [7:0] D, input WE, output [7:0] Q);
    assign Q = 8'hff;
endmodule";
const STUB_GOLD: &str =
    "module m (input clk, input [3:0] addr, input [7:0] data, input we, output [7:0] q);
    wire [7:0] r;
    RAM u (.CLK(clk), .A(addr), .D(data), .WE(we), .Q(r));
    assign q = r;
endmodule";

impl Case {
    /// Both netlists in [`BB_CELLS`].
    fn black_box_cells(gold: &str, gate: &str) -> Self {
        Self::new(gold, BB_CELLS, gate, BB_CELLS)
    }

    /// The report under `black_boxes`, as [`Options::black_boxes`] takes them.
    fn check_black_boxes(&self, black_boxes: &[&str]) -> Report {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        check_with(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &Options {
                black_boxes,
                ..Options::default()
            },
        )
    }

    /// The certificate under `black_boxes`, or the report that says there
    /// is none.
    fn certify_black_boxes(&self, black_boxes: &[&str]) -> Result<Certificate, Report> {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        certify(
            &side(&self.gold, &self.gold_cells),
            &side(&self.gate, &self.gate_cells),
            &Options {
                black_boxes,
                ..Options::default()
            },
        )
    }
}

#[test]
fn a_black_box_cell_is_compared_by_its_pins() {
    let case = Case::black_box_cells(BB_GOLD, BB_GOLD);
    assert_eq!(
        case.check_black_boxes(&["RAM"]),
        Report::Equivalent {
            endpoints: 2,
            registers: Default::default(),
            constraints: Constraints {
                black_boxes: vec!["RAM".to_owned()],
                ..Constraints::default()
            },
        }
    );
    assert_eq!(
        case.check_black_boxes(&["RAM"]).to_json(),
        r#"{"verdict":"equivalent","endpoints":2,"constraints":{"black_boxes":["RAM"]}}"#
    );
    let certificate = case.certify_black_boxes(&["RAM"]).unwrap();
    assert_eq!(certificate.basis(), Basis::StructuralHashing);
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    // Nothing is encoded: every compared bit is one literal on both sides.
    assert_eq!(
        certificate_map(&certificate)["black_boxes"],
        serde_json::json!([{"name":"u","cell":"RAM","outputs":[{"pin":"Q","variables":[null]}]}])
    );
    assert_eq!(
        certificate_map(&certificate)["compared"],
        serde_json::json!([
            {"kind":"black_box_input","name":"u.A","bits":1,"differs":[]},
            {"kind":"output","name":"y","bits":1,"differs":[]}
        ])
    );
    assert!(certificate
        .to_json()
        .ends_with(r#","constraints":{"black_boxes":["RAM"]}}"#));

    // The same function built differently, so the solver decides and the
    // formula holds the black box's variable.
    let distributed = BB_GOLD.replace("assign y = r & b;", "assign y = (r & b) | (r & a);");
    let factored = BB_GOLD.replace("assign y = r & b;", "assign y = r & (b | a);");
    let case = Case::black_box_cells(&distributed, &factored);
    assert!(matches!(
        case.check_black_boxes(&["RAM"]),
        Report::Equivalent { endpoints: 2, .. }
    ));
    let certificate = case.certify_black_boxes(&["RAM"]).unwrap();
    assert_eq!(certificate.basis(), Basis::Solver);
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    let map = certificate_map(&certificate);
    // The variables follow the primary inputs: `a`, `b`, then the output
    // of the black box.
    assert_eq!(
        map["black_boxes"],
        serde_json::json!([{"name":"u","cell":"RAM","outputs":[{"pin":"Q","variables":[3]}]}])
    );
    assert_eq!(
        map["inputs"],
        serde_json::json!([{"name":"a","variables":[1]},{"name":"b","variables":[2]}])
    );
    // The variable is a free input of the formula: the clause count is that
    // of the gates under `y` on both sides, and the certificate's refutation
    // was checked above.
    assert!(certificate.dimacs().starts_with("p cnf "));
}

#[test]
fn a_difference_in_the_input_cone_of_a_black_box_is_found_and_replayed() {
    let case = Case::black_box_cells(BB_GOLD, BB_FAULT);
    let report = case.check_black_boxes(&["RAM"]);
    let Report::NonEquivalent {
        differing,
        witnesses,
        constraints,
        ..
    } = &report
    else {
        panic!("{report:?}");
    };
    assert_eq!(*differing, 1);
    assert_eq!(constraints.black_boxes, ["RAM"]);
    assert_eq!(witnesses.len(), 1);
    assert_eq!(
        witnesses[0].endpoint,
        Endpoint {
            kind: EndpointKind::BlackBoxInput,
            name: "u.A".to_owned()
        }
    );
    assert_eq!(witnesses[0].inputs["a"], "1'b0");
    assert_eq!(witnesses[0].inputs["b"], "1'b1");
    assert_eq!(
        (&witnesses[0].gold, &witnesses[0].gate),
        (&"1'b0".to_owned(), &"1'b1".to_owned())
    );
    // The witness gives the black box's output, which replaying needs.
    assert_eq!(witnesses[0].black_boxes.keys().collect::<Vec<_>>(), ["u.Q"]);
    case.replay(&witnesses[0]);
    // Without the declaration the cell has no function, and the pair is
    // not compared at all.
    let found = diagnostics(case.check());
    assert_eq!(found.len(), 2);
    assert!(found
        .iter()
        .all(|found| found.kind == DiagnosticKind::UnsupportedCell && found.name == "u"));
    assert!(case.certify_black_boxes(&["RAM"]).is_err());
}

#[test]
fn a_verilog_stub_module_is_a_black_box_that_is_never_expanded() {
    // The stub is read by its pins; its body, a constant, is not compared.
    let gold = format!("{STUB_GOLD}\n{STUB}");
    let positional = format!(
        "module m (input clk, input [3:0] addr, input [7:0] data, input we, output [7:0] q);
            wire [7:0] r;
            RAM u (clk, addr, data, we, r);
            assign q = r;
        endmodule
        {STUB}"
    );
    let case = Case::gold_cells(&gold, &positional);
    let Report::Equivalent {
        endpoints,
        constraints,
        ..
    } = case.check_black_boxes(&["RAM"])
    else {
        panic!("the stub is a black box");
    };
    assert_eq!(endpoints, 5);
    assert_eq!(constraints.black_boxes, ["RAM"]);
    let certificate = case.certify_black_boxes(&["RAM"]).unwrap();
    assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
    assert_eq!(
        certificate_map(&certificate)["black_boxes"][0]["outputs"],
        serde_json::json!([{"pin":"Q","variables":[null,null,null,null,null,null,null,null]}])
    );
    // Expanded, the stub's constant output drives `q`, and the pins are
    // nothing to compare: the report has no black box and one endpoint.
    let Report::Equivalent {
        endpoints,
        constraints,
        ..
    } = case.check()
    else {
        panic!("the stub equals itself");
    };
    assert_eq!((endpoints, constraints.black_boxes.len()), (1, 0));

    // A fault in the address cone of the gate netlist, under a Verilog
    // stub on one side and a cell of the library on the other.
    let faulty = format!(
        "module m (input clk, input [3:0] addr, input [7:0] data, input we, output [7:0] q);
            wire [7:0] r; wire [3:0] n;
            assign n = addr ^ 4'h1;
            RAM u (.CLK(clk), .A(n), .D(data), .WE(we), .Q(r));
            assign q = r;
        endmodule
        {STUB}"
    );
    let case = Case::gold_cells(&gold, &faulty);
    let Report::NonEquivalent { witnesses, .. } = case.check_black_boxes(&["RAM"]) else {
        panic!("the address differs");
    };
    assert_eq!(witnesses[0].endpoint.name, "u.A");
    assert_eq!(witnesses[0].endpoint.kind, EndpointKind::BlackBoxInput);
    assert_eq!(
        (&witnesses[0].gold, &witnesses[0].gate),
        (&"4'b0000".to_owned(), &"4'b0001".to_owned())
    );
    assert_eq!(witnesses[0].black_boxes.len(), 1);
    assert!(witnesses[0].black_boxes["u.Q"].starts_with("8'b"));
    case.replay(&witnesses[0]);
}

#[test]
fn a_black_box_that_cannot_be_matched_is_a_diagnostic() {
    // The other netlist has no such instance.
    let case = Case::black_box_cells(
        BB_GOLD,
        "module m (input a, input b, output y); assign y = a & b; endmodule",
    );
    assert_eq!(
        diagnostics(case.check_black_boxes(&["RAM"])),
        [diagnostic(
            DiagnosticKind::BlackBox,
            Some(Side::Gold),
            "u",
            "the gate netlist has no black box instance of this name"
        )]
    );
    // Another cell under the same instance name.
    let other = BB_FAULT.replace("RAM u", "ROM u");
    let case = Case::black_box_cells(BB_GOLD, &other);
    assert_eq!(
        diagnostics(case.check_black_boxes(&["RAM", "ROM"])),
        [diagnostic(
            DiagnosticKind::BlackBox,
            None,
            "u",
            "gold instantiates `RAM` and gate `ROM`"
        )]
    );
    // The same name, a module on one side and a cell of the library on the
    // other, with pins that differ.
    let three_pins = BB_CELLS.replacen(
        "    cell ( RAM ) {\n        pin ( A ) { direction : input; }\n        pin ( Q ) { direction : output; }\n    }",
        "    cell ( RAM ) {\n        pin ( A ) { direction : input; }\n        pin ( WE ) { direction : input; }\n        pin ( Q ) { direction : output; }\n    }",
        1,
    );
    assert!(three_pins.contains("pin ( WE )"));
    let as_module = |top: &str| format!("{top}\nmodule RAM (input A, output Q); endmodule");
    let wide = "module m (input a, input b, output y);
        wire r;
        RAM u (.A(a), .WE(b), .Q(r));
        assign y = r & b;
    endmodule";
    let case = Case::new(&as_module(BB_GOLD), BB_CELLS, wide, &three_pins);
    assert_eq!(
        diagnostics(case.check_black_boxes(&["RAM"])),
        [diagnostic(
            DiagnosticKind::BlackBox,
            None,
            "u",
            "the black box `RAM` declares pins `A` (input), `Q` (output) in gold and `A` (input), `Q` (output), `WE` (input) in gate"
        )]
    );
    // A declared name no netlist instantiates, and one declared twice.
    let case = Case::black_box_cells(BB_GOLD, BB_GOLD);
    assert_eq!(
        diagnostics(case.check_black_boxes(&["RAM", "ROM"])),
        [diagnostic(
            DiagnosticKind::BlackBox,
            None,
            "ROM",
            "no netlist has an instance of this cell or module"
        )]
    );
    assert_eq!(
        diagnostics(case.check_black_boxes(&["RAM", "RAM"])),
        [diagnostic(
            DiagnosticKind::BlackBox,
            None,
            "RAM",
            "the cell or module is declared a black box twice"
        )]
    );
    // An input pin left unconnected, and an output tied to a constant.
    let unconnected = "module m (input a, input b, output y);
        assign y = b;
        RAM u (.Q());
    endmodule";
    let case = Case::black_box_cells(BB_GOLD, unconnected);
    let found = diagnostics(case.check_black_boxes(&["RAM"]));
    assert_eq!(found.len(), 1);
    assert!(found.contains(&diagnostic(
        DiagnosticKind::UnsupportedCell,
        Some(Side::Gate),
        "u",
        "input pin `A` of black box `RAM` is not connected"
    )));
    let tied = BB_GOLD.replace(
        ".Q(r));\n    assign y = r & b;",
        ".Q(1'b0));\n    assign y = b;",
    );
    let case = Case::black_box_cells(BB_GOLD, &tied);
    let found = diagnostics(case.check_black_boxes(&["RAM"]));
    assert!(
        found.contains(&diagnostic(
            DiagnosticKind::UnsupportedCell,
            Some(Side::Gate),
            "u",
            "pin `Q` of black box `RAM` drives a constant"
        )),
        "{found:?}"
    );
}
