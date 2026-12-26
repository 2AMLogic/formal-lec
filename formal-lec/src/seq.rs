//! Bounded sequential equivalence checking from reset.
//!
//! [`check`] compares a reference netlist (`gold`) with a netlist under test
//! (`gate`) over time. Each side is lowered to a transition system, by the
//! same reader and cell models as [`crate::lec`]: state variables, one per
//! flip-flop, next-state functions, outputs and an initial state. Only the
//! primary inputs and outputs are matched between the sides, by name. The
//! registers are not: two designs with different registers can be compared.
//! The two systems are then unrolled cycle by cycle into one [`Aig`] and one
//! formula, and at each depth the solver is asked whether any input sequence
//! makes a primary output differ. That is bounded model checking, after Biere,
//! Cimatti, Clarke and Zhu, *Symbolic Model Checking without BDDs* (TACAS
//! 1999), on one incremental solver in the sense of Eén and Sörensson, *An
//! Extensible SAT-solver* (SAT 2003): each cycle adds its clauses, and a
//! depth with no difference leaves a unit clause that keeps every later query
//! to traces that have shown none before.
//!
//! # Cycles
//!
//! A trace is a sequence of cycles, numbered from 0. Cycle `n` has the
//! primary inputs of that cycle and the values its registers show in it, and
//! its outputs are a function of the two. The active clock edge that ends
//! cycle `n` moves the registers to the values of cycle `n + 1`. A check to
//! depth `d` compares the outputs of cycles `0` to `d`, those in which the
//! reset is held included, and a difference is reported at the first cycle
//! in which an output differs. So a pair that first differs at cycle `N` is
//! [`Report::BoundedEquivalent`] at every depth below `N`, and its witness at
//! depth `N` or above holds the inputs of cycles `0` to `N`.
//!
//! # What is compared
//!
//! Every primary output, in every cycle from the first. The clock port is not
//! an input of the trace: it is the time reference, and it toggles once in
//! each cycle by definition.
//!
//! # Reset and the initial state
//!
//! [`Options::reset`] names a one-bit input port, the level on it that
//! asserts the reset, and for how many cycles from the first it is held.
//! After those cycles the port is a free input like any other. A register
//! whose `clear` or `preset` the reset makes active, whatever the inputs and
//! the other registers hold, starts at 0 or 1, the value that control gives
//! it. Every other register starts free: its value in cycle 0 is chosen by
//! the solver, separately on the two sides. A design with such a register
//! that reaches an output therefore differs from a copy of itself, and is
//! reported as such: that is what an unknown initial value means, and the
//! witness shows the two initial values. Without a reset, and with a reset
//! held for no cycle, every register starts free.
//!
//! # Flip-flops
//!
//! The `clear` and `preset` of a cell are asynchronous, and they act within
//! the cycle in which they are active: the value a register shows in that
//! cycle is 0 or 1, whatever it held at its start, and everything that reads
//! the register in that cycle reads that value, the `clear` or `preset` of
//! another register included. At the active edge the register takes that
//! same value when a control is active, and otherwise its `next_state`. This
//! is the model `async2sync` gives Yosys, with which [`check`] is compared
//! in the differential harness. A register whose `clear` or `preset` reads
//! the state of its own cell is a [`DiagnosticKind::UnsupportedCell`]
//! diagnostic, and registers whose controls read one another in a circle are
//! a [`DiagnosticKind::CombinationalLoop`] diagnostic.
//!
//! A cell that gives both `clear` and `preset` leaves the value of the
//! register undefined while both are active. [`check`] asks whether the two
//! can be active together. When they can, the register is a
//! [`DiagnosticKind::ClearAndPreset`] diagnostic and no verdict is given;
//! when they cannot, as with a preset tied inactive, the register is compared
//! like any other.
//!
//! # Supported designs
//!
//! One clock and one active edge: every flip-flop of both sides is clocked
//! by the same primary input port, directly or through an inverter, and on
//! the same edge. A clock that is logic rather than a port is a
//! [`DiagnosticKind::GatedClock`] diagnostic, flip-flops on different ports
//! or edges a [`DiagnosticKind::MultipleClocks`] diagnostic, a `latch` group
//! a [`DiagnosticKind::Latch`] diagnostic, a clock port that a compared
//! function also reads as data a [`DiagnosticKind::ClockAsData`] diagnostic,
//! and a reset port that is missing or wider than one bit a
//! [`DiagnosticKind::ResetPort`] diagnostic. None of these is guessed at.
//! The diagnostics of the combinational checker, for an unresolved cell or
//! a net with two drivers, are reported the same way.
//!
//! # Verdicts
//!
//! [`Report::BoundedEquivalent`] says that the outputs agree in every cycle
//! up to the depth. It is not [`crate::lec::Report::Equivalent`]: a longer
//! trace may still differ, and the JSON says `bounded_equivalent` with the
//! depth. [`Report::NonEquivalent`] carries a witness that replays on both
//! netlists: the inputs of every cycle from the first, the free initial value
//! of each register that has one on either side, and the first cycle and, in
//! the reference netlist's port order, the first output that can differ in it. The witness lists at
//! most [`Limits::cycles`] cycles, from the first, and says when it was cut.
//! [`Report::Unknown`] carries diagnostics, in the shape of [`crate::lec`],
//! and no verdict.
//!
//! # Traces
//!
//! [`trace::vcd`] writes the witness of a `NonEquivalent` report as a VCD
//! file ([`crate::vcd`]): both netlists replayed over the cycles of the
//! witness, every named net and register of each, from the first cycle to
//! the one that differs.
//!
//! # One netlist
//!
//! [`safety`] unrolls a single netlist by the same rules and asks whether a
//! named net can take a forbidden value.
//!
//! # Proof
//!
//! [`induction`] proves the equivalence that [`check`] can only search for,
//! by `k`-induction: the base case is the bounded check from reset, and the
//! step starts from any state. The reset rule, the cycles and the supported
//! designs are the ones above.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::seq::{check, Options, Polarity, Report, Reset};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( DFF ) {
//!             ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; }
//!             pin ( D ) { direction : input; }
//!             pin ( CK ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! let source = "module m (input clk, input rst, input d, output q);
//!     DFF r (.D(d), .CK(clk), .Q(q));
//! endmodule";
//! let side = |design| Netlist { design, library: &library, top: None };
//! let (gold, gate) = (Design::parse(source).unwrap(), Design::parse(source).unwrap());
//! // The register has no clear or preset, so the reset does not set it and
//! // it starts free, separately on the two sides.
//! let options = Options {
//!     depth: 4,
//!     reset: Some(Reset { input: "rst", polarity: Polarity::ActiveHigh, cycles: 1 }),
//!     ..Options::default()
//! };
//! assert!(matches!(check(&side(&gold), &side(&gate), &options), Report::NonEquivalent { cycle: 0, .. }));
//! ```

pub mod induction;
pub mod safety;
pub mod trace;

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::aig::{Aig, Lit};
use crate::frontend::liberty::{Expr, Sequential};
use crate::frontend::verilog::{Bit, Net, Signal};
use crate::lec::{self, Diagnostic, DiagnosticKind, EndpointKind, Lowering, Netlist, Side};
use crate::sat::{self, Cnf, SolveResult, Solver};
use crate::tseitin::Encoder;

/// The level on the reset input that asserts the reset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Polarity {
    ActiveHigh,
    ActiveLow,
}

/// The reset that every compared trace starts with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reset<'a> {
    /// The one-bit input port that carries the reset, on both sides.
    pub input: &'a str,
    /// The level on it that asserts the reset.
    pub polarity: Polarity,
    /// The number of cycles, from the first, in which it is asserted.
    pub cycles: usize,
}

/// How many entries of each bounded list a [`Report`] carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most cycles of input values a witness lists.
    pub cycles: usize,
    /// The most diagnostics a report lists.
    pub diagnostics: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            cycles: 16,
            diagnostics: 32,
        }
    }
}

/// How [`check`] runs a comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The last cycle whose outputs are compared.
    pub depth: usize,
    /// The bounds of the report.
    pub limits: Limits,
    /// The reset. `None` asserts none, so every register starts free.
    pub reset: Option<Reset<'a>>,
}

impl Default for Options<'_> {
    /// The options of [`check`]: depth 0, the default [`Limits`], and no
    /// reset.
    fn default() -> Self {
        Self {
            depth: 0,
            limits: Limits::default(),
            reset: None,
        }
    }
}

/// The registers that start free on one side, by state element name, each
/// with its value in cycle 0 as a sized binary constant such as `1'b0`.
pub type InitialState = BTreeMap<String, String>;

/// The outcome of [`check`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// The outputs agree in every cycle up to the depth. This is no proof:
    /// a longer trace may differ.
    BoundedEquivalent {
        /// The last cycle whose outputs were compared.
        depth: usize,
    },
    /// An output differs, first at `cycle`.
    NonEquivalent {
        /// The first cycle in which an output differs.
        cycle: usize,
        /// The first output, in the reference netlist's port order, that
        /// differs in that cycle.
        output: String,
        /// The value of that output in the reference netlist.
        gold: String,
        /// The value of that output in the netlist under test.
        gate: String,
        /// The registers that start free on the reference netlist and their
        /// values in cycle 0.
        initial_gold: InitialState,
        /// The registers that start free on the netlist under test and their
        /// values in cycle 0.
        initial_gate: InitialState,
        /// The inputs of every cycle from the first to the one that differs,
        /// each a value for every input port but the clock, most significant
        /// bit first. The list is cut at [`Limits::cycles`].
        cycles: Vec<BTreeMap<String, String>>,
        /// Whether `cycles` leaves out some cycles.
        truncated: bool,
    },
    /// The netlists could not be compared.
    Unknown {
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
    },
}

impl Report {
    /// The report as compact JSON. Fields keep their declared order and maps
    /// are sorted by name, so equal reports give equal text.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("a report always serializes")
    }
}

/// Compares `gold` with `gate` over every trace up to the depth of `options`.
pub fn check(gold: &Netlist<'_>, gate: &Netlist<'_>, options: &Options<'_>) -> Report {
    let mut diagnostics = Vec::new();
    match Product::build(gold, gate, options, Start::FromReset, &mut diagnostics) {
        Some(product) => product.search(options),
        None => {
            let total = bound(&mut diagnostics, options.limits.diagnostics);
            Report::Unknown {
                total,
                truncated: total > diagnostics.len(),
                diagnostics,
            }
        }
    }
}

/// Sorts `diagnostics`, drops repeats and cuts the list at `limit`. Returns
/// the number there were before the cut.
fn bound(diagnostics: &mut Vec<Diagnostic>, limit: usize) -> usize {
    diagnostics.sort();
    diagnostics.dedup();
    let total = diagnostics.len();
    diagnostics.truncate(limit);
    total
}

/// A matched port: its net on the reference side and on the side under test.
type Port<'a> = (&'a Net, &'a Net);

/// The clock of one side: the port every flip-flop is clocked by.
struct Clock {
    name: String,
    /// Whether the flip-flops are clocked on the falling edge.
    falling: bool,
}

/// The value a register has in cycle 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Initial {
    /// The reset makes a control of the register active, which gives it this
    /// value.
    Reset(Lit),
    /// The reset does not set it.
    Free,
}

/// One flip-flop of one side.
struct Register {
    /// Its state element, as an index into the state elements of the side.
    state: usize,
    /// Its name: the instance, or `instance.symbol` when the cell holds
    /// several groups. No two share one: the reader rejects a repeated
    /// instance name and an escaped identifier, so no instance is named
    /// with a `.`.
    name: String,
    /// Its value in cycle 0.
    initial: Initial,
}

/// The flip-flop expressions of one register, in one cycle.
#[derive(Clone)]
struct Controls {
    clock: Lit,
    next: Lit,
    clear: Option<Lit>,
    preset: Option<Lit>,
}

/// One side lowered to a transition system.
struct System<'a> {
    lowering: Lowering<'a>,
    registers: Vec<Register>,
    /// The registers with a `clear` or a `preset`, each after every register
    /// whose value its controls read.
    order: Vec<usize>,
    clock: Option<Clock>,
    /// The literal the clock port's bit is given in every cycle. Nothing
    /// reads it: a compared function that does is a diagnostic.
    idle_clock: Lit,
    /// The placeholder the analysis gave each input port bit of its first
    /// cycle, by bit index.
    port_placeholders: Vec<Option<Lit>>,
    /// The outputs and the registers of that cycle, with the literals of the
    /// functions that must not read the clock port.
    roots: Vec<(String, Vec<Lit>)>,
}

/// One cycle of one side, as [`System::lower_cycle`] lowers it.
struct Cycle {
    /// The value each register holds at the start of the cycle, before its
    /// controls act on what it shows.
    state: Vec<Lit>,
    /// The flip-flop expressions of each register, in register order.
    controls: Vec<Controls>,
    /// The output ports asked for, in the order they were asked for.
    outputs: Vec<Vec<Lit>>,
    /// The value each register takes at the active edge.
    next: Vec<Lit>,
}

/// The literals of one cycle.
struct Frame {
    /// The input ports, in port order, and their bits.
    inputs: Vec<Vec<Lit>>,
    /// Per side: the outputs in the order of the matched pairs, so that one
    /// index names the same port on both sides, and the next value of each
    /// register.
    outputs: Vec<Vec<Vec<Lit>>>,
    /// Per side: the value each register holds at the start of the cycle.
    state: Vec<Vec<Lit>>,
    next: Vec<Vec<Lit>>,
}

/// Where the first cycle of an unrolling starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Start {
    /// From the initial state: the reset sets some registers and the others
    /// start free.
    FromReset,
    /// From any state: every register of both sides starts free, and the
    /// reset port is a free input in every cycle.
    AnyState,
}

/// Both sides, their shared inputs and the cycles lowered so far.
struct Product<'a> {
    aig: Aig,
    inputs: Vec<Port<'a>>,
    outputs: Vec<Port<'a>>,
    reset: Option<(usize, Polarity, usize)>,
    systems: [System<'a>; 2],
    /// The free literal of each register of each side, in cycle 0.
    initial: Vec<Vec<Option<Lit>>>,
    start: Start,
    frames: Vec<Frame>,
}

/// One formula under construction, its solver kept from call to call.
struct Formula {
    cnf: Cnf,
    encoder: Encoder,
    solver: Solver,
    /// How many of the formula's variables the solver has been given.
    synced: usize,
}

impl Default for Formula {
    fn default() -> Self {
        Self {
            cnf: Cnf::new(),
            encoder: Encoder::new(),
            solver: Solver::new(),
            synced: 0,
        }
    }
}

impl Formula {
    /// Define every node in the cone of `root` that the formula lacks, give
    /// the solver what was added, and return the literal equal to `root`.
    fn push(&mut self, aig: &Aig, root: Lit) -> sat::Lit {
        let before = self.cnf.clauses().len();
        let lit = self.encoder.encode(aig, root, &mut self.cnf);
        for clause in &self.cnf.clauses()[before..] {
            self.solver.add_clause(clause);
        }
        // An input outside every clause must be known to the solver for its
        // value to be read from a model.
        while self.synced < self.cnf.num_vars() {
            self.solver.new_var();
            self.synced += 1;
        }
        lit
    }

    fn solve(&mut self, assumptions: &[sat::Lit]) -> SolveResult {
        self.solver.solve_with_assumptions(assumptions)
    }

    /// Whether any assignment sets every literal of `lits`.
    fn satisfiable(&mut self, aig: &Aig, lits: &[Lit]) -> bool {
        let assumptions: Vec<sat::Lit> = lits.iter().map(|&lit| self.push(aig, lit)).collect();
        matches!(self.solve(&assumptions), SolveResult::Sat(_))
    }
}

impl<'a> Product<'a> {
    /// Matches the ports of the two sides, lowers each to a transition
    /// system and checks that both can be unrolled from `start`. `None`
    /// leaves at least one diagnostic.
    fn build(
        gold: &Netlist<'a>,
        gate: &Netlist<'a>,
        options: &Options<'_>,
        start: Start,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        // Read both sides before giving up, so that one report names the
        // problems of either.
        let gold = Lowering::new(gold, Side::Gold, diagnostics);
        let gate = Lowering::new(gate, Side::Gate, diagnostics);
        let (gold, gate) = (gold?, gate?);
        let mut inputs = lec::match_ports(
            DiagnosticKind::UnmatchedInput,
            gold.module.inputs(),
            gate.module.inputs(),
            diagnostics,
        );
        let outputs = lec::match_ports(
            DiagnosticKind::UnmatchedOutput,
            gold.module.outputs(),
            gate.module.outputs(),
            diagnostics,
        );
        if !diagnostics.is_empty() {
            return None;
        }

        let reset = options.reset.and_then(|reset| {
            let port = inputs
                .iter()
                .position(|(gold, _)| gold.name() == reset.input)
                .filter(|&index| inputs[index].0.width() == 1 && inputs[index].1.width() == 1);
            match port {
                Some(port) => Some((port, reset.polarity, reset.cycles)),
                None => {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::ResetPort,
                        None,
                        reset.input,
                        "the reset input must be a one-bit input port of both netlists",
                    ));
                    None
                }
            }
        });
        if !diagnostics.is_empty() {
            return None;
        }

        let mut aig = Aig::new();
        // A reset that is never asserted sets no register.
        let held = reset.filter(|(_, _, cycles)| *cycles > 0);
        let reset_of = |side: usize| {
            held.map(|(port, polarity, _)| {
                let net = if side == 0 {
                    inputs[port].0
                } else {
                    inputs[port].1
                };
                (net, polarity)
            })
        };
        let gold = System::analyse(gold, &mut aig, reset_of(0), diagnostics);
        let gate = System::analyse(gate, &mut aig, reset_of(1), diagnostics);
        let systems = [gold?, gate?];
        if let (Some(gold), Some(gate)) = (&systems[0].clock, &systems[1].clock) {
            if gold.name != gate.name || gold.falling != gate.falling {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::MultipleClocks,
                    Some(Side::Gate),
                    &systems[1].registers[0].name,
                    format!(
                        "the gate netlist is clocked by {} and the gold netlist by {}",
                        gate.describe(),
                        gold.describe()
                    ),
                ));
            }
        }
        // The clock port of the product is left out of every trace. A
        // compared function that reads it would read the clock as data.
        if let Some(name) = systems
            .iter()
            .find_map(|system| system.clock.as_ref().map(|clock| clock.name.clone()))
        {
            for (system, side) in systems.iter().zip([Side::Gold, Side::Gate]) {
                system.clock_as_data(&aig, &name, side, &system.roots, diagnostics);
            }
        }
        if !diagnostics.is_empty() {
            return None;
        }
        // The clock port is no input of a trace. It leaves the matched
        // inputs here, and cannot be the reset.
        let reset = match systems
            .iter()
            .find_map(|system| system.clock.as_ref().map(|clock| clock.name.clone()))
        {
            Some(clock) => {
                let index = inputs
                    .iter()
                    .position(|(gold, _)| gold.name() == clock)
                    .expect("a clock port is a matched input");
                let reset = reset.filter(|(port, _, _)| {
                    let is_clock = *port == index;
                    if is_clock {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticKind::ResetPort,
                            None,
                            &clock,
                            "the reset input is the clock port",
                        ));
                    }
                    !is_clock
                });
                inputs.retain(|(gold, _)| gold.name() != clock);
                reset.map(|(port, polarity, cycles)| {
                    (port - usize::from(index < port), polarity, cycles)
                })
            }
            None => reset,
        };
        if !diagnostics.is_empty() {
            return None;
        }
        let initial: Vec<Vec<Option<Lit>>> = systems
            .iter()
            .map(|system| system.free_values(&mut aig))
            .collect();
        // An unrolling from any state gives every register a free value in
        // cycle 0, whether or not the reset would set it.
        let initial = match start {
            Start::FromReset => initial,
            Start::AnyState => systems
                .iter()
                .map(|system| {
                    system
                        .registers
                        .iter()
                        .map(|_| Some(aig.new_input()))
                        .collect()
                })
                .collect(),
        };
        Some(Self {
            aig,
            inputs,
            outputs,
            reset,
            systems,
            initial,
            start,
            frames: Vec::new(),
        })
    }

    /// Lowers the cycle after those in `frames`.
    fn lower_frame(&mut self, diagnostics: &mut Vec<Diagnostic>) {
        let Product {
            aig,
            inputs,
            outputs,
            reset,
            systems,
            initial,
            start,
            frames,
        } = self;
        // From any state the reset port is no special input.
        let reset = match start {
            Start::FromReset => *reset,
            Start::AnyState => None,
        };
        let frame_inputs = cycle_inputs(
            aig,
            inputs.iter().map(|(gold, _)| *gold),
            reset,
            frames.len(),
        );
        let mut frame = Frame {
            inputs: frame_inputs,
            outputs: vec![Vec::new(); 2],
            state: vec![Vec::new(); 2],
            next: vec![Vec::new(); 2],
        };
        for (side, system) in systems.iter_mut().enumerate() {
            system.begin_cycle(
                nets(inputs, side).zip(&frame.inputs),
                frames.last().map(|last| last.next[side].as_slice()),
                &initial[side],
                *start,
            );
            let matched: Vec<&Net> = nets(outputs, side).collect();
            let cycle = system.lower_cycle(aig, diagnostics, &matched);
            frame.outputs[side] = cycle.outputs;
            frame.state[side] = cycle.state;
            frame.next[side] = cycle.next;
        }
        frames.push(frame);
    }

    /// Asks at each depth whether an output differs, and reports the first.
    fn search(mut self, options: &Options<'_>) -> Report {
        let mut formula = Formula::default();
        let mut diagnostics = Vec::new();
        for depth in 0..=options.depth {
            self.lower_frame(&mut diagnostics);
            assert!(
                diagnostics.is_empty(),
                "a cycle repeats no diagnostic: {diagnostics:?}"
            );
            let found = {
                let (differs, any) = self.difference();
                let any = formula.push(&self.aig, any);
                match formula.solve(&[any]) {
                    SolveResult::Sat(model) => {
                        Some(self.first_differing(&mut formula, &differs, model))
                    }
                    // The formula defines every gate, so it implies the
                    // negation of what it cannot satisfy.
                    SolveResult::Unsat => {
                        formula.solver.add_clause(&[!any]);
                        None
                    }
                }
            };
            if let Some((output, model)) = found {
                return self.witness(depth, output, &model, &formula, options.limits);
            }
        }
        Report::BoundedEquivalent {
            depth: options.depth,
        }
    }

    /// For the last cycle lowered: per matched output, the literal that is 1
    /// when that output differs between the sides, and the literal that is 1
    /// when any does.
    fn difference(&mut self) -> (Vec<Lit>, Lit) {
        let frame = self.frames.last().expect("a cycle was lowered");
        let differs: Vec<Lit> = frame.outputs[0]
            .iter()
            .zip(&frame.outputs[1])
            .map(|(gold, gate)| {
                debug_assert_eq!(gold.len(), gate.len(), "matched ports are as wide");
                gold.iter()
                    .zip(gate)
                    .fold(Lit::ZERO, |any, (&gold, &gate)| {
                        let bit = self.aig.xor(gold, gate);
                        self.aig.or(any, bit)
                    })
            })
            .collect();
        let any = differs
            .iter()
            .fold(Lit::ZERO, |any, differs| self.aig.or(any, *differs));
        (differs, any)
    }

    /// The first output, in the gold netlist's port order, that differs under
    /// some model of `differs`, with that model. `differs` is what
    /// [`Product::difference`] returned for the last cycle lowered, whose
    /// disjunction has the model `model`.
    fn first_differing(
        &mut self,
        formula: &mut Formula,
        differs: &[Lit],
        model: sat::Model,
    ) -> (usize, sat::Model) {
        // A single output is the one that did.
        (differs.len() == 1)
            .then_some((0, model))
            .or_else(|| {
                differs.iter().enumerate().find_map(|(index, differs)| {
                    let differs = formula.push(&self.aig, *differs);
                    match formula.solve(&[differs]) {
                        SolveResult::Sat(model) => Some((index, model)),
                        SolveResult::Unsat => None,
                    }
                })
            })
            .expect("a cycle whose outputs differ has an output that differs")
    }

    /// The value each register of `side` holds at the start of cycle `cycle`,
    /// in register order.
    fn state(&self, side: usize, cycle: usize) -> &[Lit] {
        &self.frames[cycle].state[side]
    }

    /// The witness of a difference at `output` in cycle `cycle`, read from
    /// `model`.
    fn witness(
        self,
        cycle: usize,
        output: usize,
        model: &sat::Model,
        formula: &Formula,
        limits: Limits,
    ) -> Report {
        let values = self.aig.evaluate(|input| {
            formula
                .encoder
                .lit(input)
                .is_some_and(|variable| model.value(variable))
        });
        let word = |lits: &[Lit]| lec::constant(lits, &values);
        let initial = |side: usize| {
            self.systems[side]
                .free_registers(&self.initial[side])
                .map(|(name, free)| (name.to_owned(), word(&[free])))
                .collect()
        };
        let span = cycle + 1;
        let cycles: Vec<BTreeMap<String, String>> = self.frames[..span]
            .iter()
            .take(limits.cycles)
            .map(|frame| {
                frame
                    .inputs
                    .iter()
                    .zip(&self.inputs)
                    .map(|(lits, (gold, _))| (gold.name().to_owned(), word(lits)))
                    .collect()
            })
            .collect();
        Report::NonEquivalent {
            cycle,
            output: self.outputs[output].0.name().to_owned(),
            gold: word(&self.frames[cycle].outputs[0][output]),
            gate: word(&self.frames[cycle].outputs[1][output]),
            initial_gold: initial(0),
            initial_gate: initial(1),
            cycles,
            truncated: span > limits.cycles,
        }
    }
}

impl Clock {
    fn describe(&self) -> String {
        if self.falling {
            format!("the falling edge of `{}`", self.name)
        } else {
            format!("`{}`", self.name)
        }
    }
}

/// The literals of the input ports in cycle `cycle`: a new variable for
/// every bit, but the asserting level for the reset port while it is held.
/// `reset` is the reset port as an index into `ports`, its polarity and the
/// number of cycles it is held.
fn cycle_inputs<'a>(
    aig: &mut Aig,
    ports: impl Iterator<Item = &'a Net>,
    reset: Option<(usize, Polarity, usize)>,
    cycle: usize,
) -> Vec<Vec<Lit>> {
    ports
        .enumerate()
        .map(|(port, net)| {
            let held = reset
                .filter(|(index, _, cycles)| *index == port && cycle < *cycles)
                .map(|(_, polarity, _)| lec::literal(polarity == Polarity::ActiveHigh));
            net.bits()
                .map(|_| held.unwrap_or_else(|| aig.new_input()))
                .collect()
        })
        .collect()
}

impl<'a> System<'a> {
    /// A new variable for the value in cycle 0 of each register that starts
    /// free, in register order.
    fn free_values(&self, aig: &mut Aig) -> Vec<Option<Lit>> {
        self.registers
            .iter()
            .map(|register| (register.initial == Initial::Free).then(|| aig.new_input()))
            .collect()
    }

    /// The name and the variable of each register that starts free, `free`
    /// being what [`System::free_values`] returned.
    fn free_registers<'s>(
        &'s self,
        free: &'s [Option<Lit>],
    ) -> impl Iterator<Item = (&'s str, Lit)> + 's {
        self.registers
            .iter()
            .zip(free)
            .filter_map(|(register, free)| Some((register.name.as_str(), (*free)?)))
    }

    /// Restarts the lowering on one cycle. `inputs` gives the literals of the
    /// input ports; the clock port's bit, which nothing reads, is left
    /// the idle literal. Each register holds at its start its value in
    /// `previous`, what the cycle before gave it, or, in the first cycle,
    /// its value in the initial state: with `free` for those that are free
    /// when `start` is [`Start::FromReset`], and with a free value for every
    /// register when it is [`Start::AnyState`].
    fn begin_cycle<'n>(
        &mut self,
        inputs: impl Iterator<Item = (&'n Net, &'n Vec<Lit>)>,
        previous: Option<&[Lit]>,
        free: &[Option<Lit>],
        start: Start,
    ) {
        let mut given = vec![None; self.lowering.module.bit_count() as usize];
        for (net, lits) in inputs {
            for (bit, lit) in net.bits().zip(lits) {
                given[bit.index() as usize] = Some(*lit);
            }
        }
        let idle_clock = self.idle_clock;
        self.lowering
            .restart(|bit| given[bit.index() as usize].unwrap_or(idle_clock));
        let raw: Vec<Lit> = match previous {
            Some(next) => next.to_vec(),
            None if start == Start::AnyState => free
                .iter()
                .map(|free| free.expect("an unrolling from any state frees every register"))
                .collect(),
            None => self
                .registers
                .iter()
                .zip(free)
                .map(|(register, free)| match register.initial {
                    Initial::Reset(value) => value,
                    Initial::Free => free.expect("a free register has a literal"),
                })
                .collect(),
        };
        self.lowering.state_lits = raw;
    }

    /// Reports each function of `roots` that reads the clock port `clock`,
    /// as the analysis lowered it.
    fn clock_as_data(
        &self,
        aig: &Aig,
        clock: &str,
        side: Side,
        roots: &[(String, Vec<Lit>)],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let placeholder = self
            .lowering
            .module
            .inputs()
            .find(|net| net.name() == clock)
            .and_then(|net| net.bits().next())
            .and_then(|bit| self.port_placeholders[bit.index() as usize]);
        let Some(placeholder) = placeholder else {
            return;
        };
        for (root, lits) in roots {
            if lits.iter().any(|lit| reads(aig, *lit, placeholder)) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::ClockAsData,
                    Some(side),
                    root,
                    format!(
                        "its function reads the clock port `{clock}`, and the clock is \
                         not an input of a trace"
                    ),
                ));
            }
        }
    }

    /// Lowers one cycle. The lowering must have been restarted on the inputs
    /// of the cycle, with the value each register holds at its start as its
    /// state literal, as [`Lowering::restart`] and `state_lits` give them.
    /// `outputs` names the output ports of this side to lower, and their
    /// order.
    fn lower_cycle(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        outputs: &[&Net],
    ) -> Cycle {
        // `raw`, `controls` and `next` are indexed by register, `state_lits`
        // by state element. The two agree: only a latch is no register, and
        // it fails the analysis.
        debug_assert!(self
            .registers
            .iter()
            .enumerate()
            .all(|(index, register)| register.state == index));
        let raw: Vec<Lit> = self.lowering.state_lits.clone();
        // A control that reads another register reads the value it shows in
        // this cycle, controls applied: so each controlled register is
        // settled before any register whose control reads it.
        let mut controls: Vec<Controls> = vec![
            Controls {
                clock: Lit::ZERO,
                next: Lit::ZERO,
                clear: None,
                preset: None,
            };
            self.registers.len()
        ];
        let order = std::mem::take(&mut self.order);
        for &index in &order {
            let state = self.registers[index].state;
            let [clear, preset] = self.lowering.asynchronous(aig, diagnostics, state);
            self.lowering.state_lits[state] = mux(aig, clear, preset, raw[index]);
            controls[index] = Controls {
                clock: Lit::ZERO,
                next: Lit::ZERO,
                clear,
                preset,
            };
        }
        self.order = order;
        let outputs = outputs
            .iter()
            .map(|net| self.lowering.lower_net(aig, diagnostics, net))
            .collect();
        let next = raw
            .iter()
            .enumerate()
            .map(|(index, _)| {
                let control = controls_of(
                    &mut self.lowering,
                    aig,
                    diagnostics,
                    self.registers[index].state,
                );
                let next = mux(aig, control.clear, control.preset, control.next);
                controls[index].clock = control.clock;
                controls[index].next = control.next;
                next
            })
            .collect();
        Cycle {
            state: raw,
            controls,
            outputs,
            next,
        }
    }

    /// Lowers the module of `lowering` once, over one placeholder for every
    /// input port bit and every state element, and reads off its registers,
    /// its clock, what each control reads and what the reset sets. `reset`
    /// names the reset port of this side and the level that asserts it.
    /// `None` leaves at least one diagnostic.
    fn analyse(
        mut lowering: Lowering<'a>,
        aig: &mut Aig,
        reset: Option<(&'a Net, Polarity)>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let side = lowering.side();
        let before = diagnostics.len();
        let states = lowering.states.len();
        let state_ph: Vec<Lit> = (0..states).map(|_| aig.new_input()).collect();
        lowering.state_lits.clone_from(&state_ph);
        let port_ph = placeholders(&mut lowering, aig);

        // Every state element, as a register or a diagnostic, and what its
        // controls read before any control has been applied.
        let elements: Vec<(String, usize, &'a Sequential)> = lowering
            .states
            .iter()
            .map(|element| (element.name.clone(), element.instance, element.model))
            .collect();
        let mut registers: Vec<Register> = Vec::new();
        let mut controlled: Vec<bool> = Vec::new();
        let mut clocks: Vec<(usize, Lit)> = Vec::new();
        let mut reads_states: Vec<BTreeSet<usize>> = Vec::new();
        for (state, (name, instance, model)) in elements.iter().enumerate() {
            let (cell_name, instance_name) = {
                let instance = &lowering.instances[*instance];
                (instance.cell_name, instance.name)
            };
            if let Sequential::Latch { .. } = model {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::Latch,
                    Some(side),
                    name,
                    format!("cell `{cell_name}` holds a latch, and latches are not modelled"),
                ));
                continue;
            }
            let control = controls_of(&mut lowering, aig, diagnostics, state);
            registers.push(Register {
                state,
                name: name.clone(),
                initial: Initial::Free,
            });
            controlled.push(control.clear.is_some() || control.preset.is_some());
            reads_states.push(BTreeSet::new());
            let index = registers.len() - 1;
            let Sequential::FlipFlop { clocked_on, .. } = model else {
                unreachable!("a flip-flop is a flip-flop")
            };
            if let Some(expr) = clocked_on {
                let on_port = port_ph
                    .iter()
                    .flatten()
                    .any(|placeholder| placeholder.node_id() == control.clock.node_id());
                if on_port {
                    clocks.push((index, control.clock));
                } else {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::GatedClock,
                        Some(side),
                        name,
                        clock_detail(&lowering, *instance, expr),
                    ));
                }
            }
            for (attribute, lit) in [("clear", control.clear), ("preset", control.preset)]
                .into_iter()
                .filter_map(|(attribute, lit)| lit.map(|lit| (attribute, lit)))
            {
                if reads(aig, lit, state_ph[state]) {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::UnsupportedCell,
                        Some(side),
                        instance_name,
                        format!(
                            "the `{attribute}` of cell `{cell_name}` reads the state of its own cell"
                        ),
                    ));
                }
                for (other, placeholder) in state_ph.iter().enumerate() {
                    if reads(aig, lit, *placeholder) {
                        reads_states[index].insert(other);
                    }
                }
            }
        }
        if let Some(&(first, first_clock)) = clocks.first() {
            for &(other, clock) in &clocks[1..] {
                if clock != first_clock {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::MultipleClocks,
                        Some(side),
                        &registers[other].name,
                        format!(
                            "it is clocked by {} and `{}` by {}",
                            describe(&lowering, &port_ph, clock),
                            registers[first].name,
                            describe(&lowering, &port_ph, first_clock)
                        ),
                    ));
                }
            }
        }
        let clock = clocks.first().map(|&(_, lit)| Clock {
            name: port_name(&lowering, &port_ph, lit).expect("a clock on a port is a port"),
            falling: lit.is_complemented(),
        });
        let dependencies: Vec<Vec<usize>> = reads_states
            .iter()
            .enumerate()
            .map(|(index, reads)| {
                reads
                    .iter()
                    .copied()
                    .filter(|&other| other != index && controlled[other])
                    .collect()
            })
            .collect();
        let order = dependency_order(&controlled, &dependencies, &registers, side, diagnostics);
        if diagnostics.len() > before {
            return None;
        }

        let mut system = Self {
            lowering,
            registers,
            order,
            clock,
            idle_clock: aig.new_input(),
            port_placeholders: Vec::new(),
            roots: Vec::new(),
        };
        // The first cycle as the search lowers it, controls applied, to ask
        // what the reset sets and which functions read the clock port.
        system.lowering.state_lits.clone_from(&state_ph);
        system.port_placeholders = placeholders(&mut system.lowering, aig);
        let ports: Vec<&Net> = system.lowering.module.outputs().collect();
        let cycle = system.lower_cycle(aig, diagnostics, &ports);
        let mut scratch = Formula::default();
        let asserted = reset.map(|(net, polarity)| {
            let bit = net.bits().next().expect("a reset port is one bit");
            let placeholder = system.port_placeholders[bit.index() as usize]
                .expect("a port bit has a placeholder");
            match polarity {
                Polarity::ActiveHigh => placeholder,
                Polarity::ActiveLow => !placeholder,
            }
        });
        for (index, register) in system.registers.iter_mut().enumerate() {
            let control = &cycle.controls[index];
            let cell_name = system.lowering.instances[elements[register.state].1].cell_name;
            let (clear, preset) = (control.clear, control.preset);
            if let (Some(clear), Some(preset)) = (clear, preset) {
                if scratch.satisfiable(aig, &[clear, preset]) {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::ClearAndPreset,
                        Some(side),
                        &register.name,
                        format!(
                            "cell `{cell_name}` gives both a `clear` and a `preset`, and they can \
                             be active together, when the value of the register is undefined"
                        ),
                    ));
                }
            }
            // The reset sets a register whose control it makes active,
            // whatever the inputs and the other registers hold.
            if let Some(asserted) = asserted {
                if clear.is_some_and(|clear| !scratch.satisfiable(aig, &[asserted, !clear])) {
                    register.initial = Initial::Reset(Lit::ZERO);
                } else if preset
                    .is_some_and(|preset| !scratch.satisfiable(aig, &[asserted, !preset]))
                {
                    register.initial = Initial::Reset(Lit::ONE);
                }
            }
        }
        system.roots = ports
            .iter()
            .map(|net| net.name().to_owned())
            .zip(cycle.outputs.iter().cloned())
            .chain(
                system
                    .registers
                    .iter()
                    .zip(&cycle.controls)
                    .map(|(register, control)| (register.name.clone(), control.lits())),
            )
            .collect();
        Some(system)
    }
}

/// Gives every input port bit of `lowering` a fresh placeholder variable,
/// and returns them by bit index.
fn placeholders(lowering: &mut Lowering<'_>, aig: &mut Aig) -> Vec<Option<Lit>> {
    let bits = lowering.module.bit_count() as usize;
    let mut placeholders = vec![None; bits];
    lowering.restart(|bit| {
        let lit = aig.new_input();
        placeholders[bit.index() as usize] = Some(lit);
        lit
    });
    placeholders
}

/// The port a clock literal reads, and the edge: `clk` or `the falling
/// edge of `clk``. A clock that is no port is named as such.
fn describe(lowering: &Lowering<'_>, placeholders: &[Option<Lit>], clock: Lit) -> String {
    match port_name(lowering, placeholders, clock) {
        Some(name) if clock.is_complemented() => format!("the falling edge of `{name}`"),
        Some(name) => format!("`{name}`"),
        None => "logic that is not a clock port".to_owned(),
    }
}

/// The name of the input port whose placeholder has the node of `lit`.
fn port_name(lowering: &Lowering<'_>, placeholders: &[Option<Lit>], lit: Lit) -> Option<String> {
    placeholders
        .iter()
        .position(|placeholder| placeholder.is_some_and(|it| it.node_id() == lit.node_id()))
        .and_then(|index| lowering.module.location(Bit::from_index(index as u32)))
        .map(|(net, _)| net.name().to_owned())
}

impl Controls {
    /// The literals that must not read the clock port.
    fn lits(&self) -> Vec<Lit> {
        [Some(self.next), self.clear, self.preset]
            .into_iter()
            .flatten()
            .collect()
    }
}

/// The flip-flop expressions of the state element `state` in the cycle being
/// lowered. An expression the cell does not give is absent.
fn controls_of(
    lowering: &mut Lowering<'_>,
    aig: &mut Aig,
    diagnostics: &mut Vec<Diagnostic>,
    state: usize,
) -> Controls {
    let mut controls = Controls {
        clock: Lit::ZERO,
        next: Lit::ZERO,
        clear: None,
        preset: None,
    };
    for (kind, lit) in lowering.controls(aig, diagnostics, state) {
        match kind {
            EndpointKind::ClockedOn => controls.clock = lit.unwrap_or(Lit::ZERO),
            EndpointKind::NextState => controls.next = lit.unwrap_or(Lit::ZERO),
            EndpointKind::Clear => controls.clear = lit,
            EndpointKind::Preset => controls.preset = lit,
            EndpointKind::Output | EndpointKind::DataIn | EndpointKind::Enable => {}
        }
    }
    controls
}

/// The registers with a control, each after every register whose shown value
/// its controls read. A circle of such reads is reported for each member
/// that closes one.
fn dependency_order(
    controlled: &[bool],
    dependencies: &[Vec<usize>],
    registers: &[Register],
    side: Side,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<usize> {
    // 0 is unvisited, 1 on the stack and 2 settled.
    let mut color = vec![0; controlled.len()];
    let mut order = Vec::new();
    for start in 0..controlled.len() {
        if !controlled[start] || color[start] != 0 {
            continue;
        }
        color[start] = 1;
        let mut stack = vec![start];
        while let Some(&current) = stack.last() {
            let mut descended = false;
            for &other in &dependencies[current] {
                match color[other] {
                    0 => {
                        color[other] = 1;
                        stack.push(other);
                        descended = true;
                        break;
                    }
                    1 => {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticKind::CombinationalLoop,
                            Some(side),
                            &registers[current].name,
                            format!(
                                "its `clear` or `preset` reads the shown value of `{}`, which \
                                 reads it back through no state element",
                                registers[other].name
                            ),
                        ));
                        color[other] = 2;
                    }
                    _ => {}
                }
            }
            if !descended {
                color[current] = 2;
                order.push(current);
                stack.pop();
            }
        }
    }
    order
}

/// Why the clock of a flip-flop is not a primary input, from the expression
/// and the pin it reads.
fn clock_detail(lowering: &Lowering<'_>, instance: usize, expr: &Expr) -> String {
    let instance = &lowering.instances[instance];
    let cell = instance.cell_name;
    let names: Vec<&str> = expr.supports().into_iter().collect();
    match names[..] {
        [name] => match instance.pins.get(name) {
            Some(Signal::Const(value)) => format!(
                "the clock pin `{name}` of cell `{cell}` is tied to the constant 1'b{}",
                u8::from(*value)
            ),
            Some(Signal::Net(bit)) => match lowering.module.location(*bit) {
                Some((net, Some(index))) => format!(
                    "the clock pin `{name}` of cell `{cell}` reads `{net}[{index}]`, and only a \
                     primary input can clock a flip-flop",
                    net = net.name()
                ),
                Some((net, None)) => format!(
                    "the clock pin `{name}` of cell `{cell}` reads `{}`, and only a primary \
                     input can clock a flip-flop",
                    net.name()
                ),
                None => format!("the clock pin `{name}` of cell `{cell}` reads nothing"),
            },
            None => {
                format!("the clock expression `{expr}` of cell `{cell}` reads no connected pin")
            }
        },
        _ => format!(
            "the clock expression `{expr}` of cell `{cell}` is not a clock pin alone, and a \
             gated clock is not modelled"
        ),
    }
}

/// The nets of `ports` on the side `side`: 0 the reference, 1 under test.
fn nets<'a>(ports: &'a [Port<'a>], side: usize) -> impl Iterator<Item = &'a Net> + 'a {
    ports
        .iter()
        .map(move |&port| if side == 0 { port.0 } else { port.1 })
}

/// Whether the cone of `lit` holds the node of `target`.
fn reads(aig: &Aig, lit: Lit, target: Lit) -> bool {
    aig.cone_of_influence(lit)
        .iter()
        .any(|node| node.node_id() == target.node_id())
}

/// The value a register shows, or takes at the edge, when its controls are
/// `clear` and `preset` and it holds or is given `value`.
fn mux(aig: &mut Aig, clear: Option<Lit>, preset: Option<Lit>, value: Lit) -> Lit {
    let value = clear.map_or(value, |clear| aig.and(value, !clear));
    preset.map_or(value, |preset| aig.or(value, preset))
}
