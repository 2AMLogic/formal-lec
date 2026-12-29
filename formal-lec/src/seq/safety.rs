//! Bounded safety checking of one netlist from reset.
//!
//! [`check`] asks whether a named net of one netlist can take a forbidden
//! value within a number of cycles. It unrolls the netlist by the rules of
//! [`crate::seq`], which states what a cycle is, how the reset sets the
//! registers, which registers start free, how an asynchronous `clear` or
//! `preset` acts, and which designs are supported: a flip-flop behind a
//! clock gate of the recognised pattern is a register with a load enable,
//! and a netlist with any other gate is a diagnostic, as there. The search
//! is bounded model checking on one incremental solver, as there.
//!
//! # Conditions
//!
//! A [`Condition`] is one bit of a net of the top module, an internal net or
//! a port, with a value. The netlist is read as [`crate::lec`] reads it,
//! with every instance of a module expanded, so a net below the compared
//! module is named by its path. [`Options::require`] lists those that must hold in
//! every cycle and [`Options::assume`] those that are taken to hold in every
//! cycle. A condition reads the value the net has within its cycle.
//!
//! The cone of every condition is read under the same rules as an output
//! port's: a net in it that nothing drives, a combinational loop and a read of
//! the clock port are diagnostics, also when the cone reaches no output and
//! no flip-flop.
//!
//! # Verdicts
//!
//! A trace of length `n` is the cycles `0` to `n - 1`. The check goes from
//! cycle 0 to the depth, and at cycle `n`:
//!
//! - when no trace of length `n + 1` meets the assumptions in all its cycles,
//!   the verdict is [`Report::ContradictoryAssumptions`];
//! - otherwise, when in one of those traces a required condition is false in
//!   cycle `n`, the verdict is [`Report::Violated`].
//!
//! So an assumption constrains every cycle up to and including the one in
//! which a violation is reported, and none after it: a violation is reported
//! even when no longer trace meets the assumptions. When the depth is passed
//! with neither, the verdict is [`Report::BoundedPass`]. That is no proof: a
//! longer trace may still violate a condition, or show that the assumptions
//! cannot be met.
//!
//! [`Report::Violated`] carries a witness: the value in cycle 0 of each
//! register that starts free and the inputs of every cycle up to the reported
//! one. Both lists are cut at [`Limits`], and the report says when they were.
//!
//! [`check`] unrolls from reset. The unrolling can also start from any
//! state, for the step of a proof by induction, as
//! [`crate::sva::induction`] builds it; no witness is read from that one.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::seq::safety::{check, Condition, Options, Report};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( INV ) {
//!             pin ( A ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "!A"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! let design = Design::parse(
//!     "module m (input a, output y);
//!         INV i (.A(a), .Y(y));
//!     endmodule",
//! )
//! .unwrap();
//! let netlist = Netlist { design: &design, library: &library, top: None };
//! let low = |net| Condition { net, bit: None, value: false };
//! let options = Options { require: &[low("y")], ..Options::default() };
//! assert!(matches!(check(&netlist, &options), Report::Violated { cycle: 0, .. }));
//! // Assuming the input high rules the violation out.
//! let high = Condition { net: "a", bit: None, value: true };
//! let options = Options { assume: &[high], ..options };
//! assert_eq!(check(&netlist, &options), Report::BoundedPass { depth: 0 });
//! ```

use std::collections::BTreeMap;
use std::rc::Rc;

use serde::{Deserialize, Serialize};

use super::{cycle_inputs, Clock, Formula, InitialState, Polarity, Reset, Start, System};
use crate::aig::{Aig, Lit};
use crate::frontend::verilog::{Bit, Direction, Module, Net};
use crate::lec::Resolved;
use crate::lec::{self, Diagnostic, DiagnosticKind, Lowering, Netlist, Side};
use crate::limit::Budget;
use crate::sat::{self, SolveResult};

/// One bit of a net of the top module and the value it is to have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Condition<'a> {
    /// The name of a net, internal or port.
    pub net: &'a str,
    /// The bit by its declared index. `None` takes the one bit of a net that
    /// is one bit wide.
    pub bit: Option<i32>,
    /// The value of the bit under which the condition holds.
    pub value: bool,
}

/// How many entries of each bounded list a [`Report`] carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most cycles of input values a witness lists.
    pub cycles: usize,
    /// The most free initial values a witness lists.
    pub registers: usize,
    /// The most diagnostics a report lists.
    pub diagnostics: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            cycles: 16,
            registers: 256,
            diagnostics: 32,
        }
    }
}

/// What [`check`] is to check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The last cycle checked.
    pub depth: usize,
    /// The bounds of the report.
    pub limits: Limits,
    /// The reset. `None` asserts none, so every register starts free.
    pub reset: Option<Reset<'a>>,
    /// The conditions that must hold in every cycle.
    pub require: &'a [Condition<'a>],
    /// The conditions assumed to hold in every cycle.
    pub assume: &'a [Condition<'a>],
}

impl Default for Options<'_> {
    /// Depth 0, the default [`Limits`], no reset and no condition.
    fn default() -> Self {
        Self {
            depth: 0,
            limits: Limits::default(),
            reset: None,
            require: &[],
            assume: &[],
        }
    }
}

/// The required condition a witness violates.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Violation {
    /// Its index in [`Options::require`].
    pub index: usize,
    /// The net it names.
    pub net: String,
    /// The bit it names, as it was given.
    pub bit: Option<i32>,
    /// The value it requires. The bit has the other one.
    pub value: bool,
}

/// The outcome of [`check`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// No required condition is false in any cycle up to the depth, in a
    /// trace that meets the assumptions. This is no proof: a longer trace may
    /// violate one.
    BoundedPass {
        /// The last cycle checked.
        depth: usize,
    },
    /// A required condition is false, first at `cycle`.
    Violated {
        /// The first cycle in which a required condition can be false.
        cycle: usize,
        /// The first condition, in the order of [`Options::require`], that
        /// can be false in that cycle. The witness makes it false.
        condition: Violation,
        /// The first registers that start free, by state element name, and
        /// their values in cycle 0.
        initial: InitialState,
        /// Whether `initial` leaves out some registers.
        initial_truncated: bool,
        /// The inputs of every cycle from the first to the one reported, each
        /// a value for every input port but the clock, most significant bit
        /// first. The list is cut at [`Limits::cycles`].
        cycles: Vec<BTreeMap<String, String>>,
        /// Whether `cycles` leaves out some cycles.
        truncated: bool,
    },
    /// No trace that ends in `cycle` meets the assumptions, while a shorter
    /// one does or `cycle` is 0. Nothing is said about the required
    /// conditions from that cycle on.
    ContradictoryAssumptions {
        /// The first cycle that no trace reaches under the assumptions.
        cycle: usize,
    },
    /// The netlist could not be checked.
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

/// Checks the required conditions of `options` on every trace of `netlist` up
/// to the depth that meets the assumed ones.
pub fn check(netlist: &Netlist<'_>, options: &Options<'_>) -> Report {
    let conditions: Vec<&Condition<'_>> = options.require.iter().chain(options.assume).collect();
    let watch: Vec<(&str, Option<i32>)> = conditions
        .iter()
        .map(|condition| (condition.net, condition.bit))
        .collect();
    let mut diagnostics = Vec::new();
    // This check has no limit: its queries always end.
    let budget = Budget::default();
    let Some(mut unrolling) = Unrolling::build(
        netlist,
        options.reset,
        &watch,
        None,
        &budget,
        &mut diagnostics,
    ) else {
        // There is one netlist, so no diagnostic is about a side.
        for diagnostic in &mut diagnostics {
            diagnostic.side = None;
        }
        let total = Diagnostic::bound(&mut diagnostics, options.limits.diagnostics);
        return Report::Unknown {
            total,
            truncated: total > diagnostics.len(),
            diagnostics,
        };
    };
    for cycle in 0..=options.depth {
        let (_, frames) = unrolling.advance();
        let frame = frames.last().expect("the cycle was lowered");
        let mut holds = frame
            .watched
            .iter()
            .zip(&conditions)
            .map(|(&lit, condition)| if condition.value { lit } else { !lit });
        let failures: Vec<_> = holds
            .by_ref()
            .take(options.require.len())
            .map(|lit| !lit)
            .collect();
        let assumed: Vec<_> = holds.collect();
        if !unrolling.assume(&assumed).expect(ENDS) {
            return Report::ContradictoryAssumptions { cycle };
        }
        if let Some((index, model)) = unrolling.first_true(failures.iter().copied()).expect(ENDS) {
            let condition = &options.require[index];
            return unrolling.witness(
                cycle,
                Violation {
                    index,
                    net: condition.net.to_owned(),
                    bit: condition.bit,
                    value: condition.value,
                },
                &model,
                options.limits,
            );
        }
    }
    Report::BoundedPass {
        depth: options.depth,
    }
}

const ENDS: &str = "a query without a limit ends";

/// The literals of one cycle.
pub(crate) struct Frame {
    /// The input ports but the clock, in port order, and their bits.
    pub(crate) inputs: Vec<Vec<Lit>>,
    /// The bits asked for in [`Unrolling::build`], in that order.
    pub(crate) watched: Vec<Lit>,
    /// The value each register shows in the cycle, after its controls act,
    /// in register order.
    pub(crate) state: Vec<Lit>,
    /// Shown registers at the active level on a side with ordinary latches.
    pub(crate) active: Option<Vec<Lit>>,
    /// The enable each clock gate's latch holds at the edge that ends the
    /// cycle, per latch in state element order.
    pub(crate) latches: Vec<Lit>,
    /// The value each register takes at the edge that ends the cycle.
    next: Vec<Lit>,
}

/// One netlist, the bits watched in it, and the cycles lowered so far.
pub(crate) struct Unrolling<'a> {
    aig: Aig,
    system: System<'a>,
    /// The input ports but the clock.
    inputs: Vec<&'a Net>,
    reset: Option<(usize, Polarity, usize)>,
    watched: Vec<Bit>,
    /// The free literal of each register, in cycle 0.
    initial: Vec<Option<Lit>>,
    /// The literals of `initial` from any state, where every register has
    /// one; empty from reset.
    arbitrary: Vec<Lit>,
    frames: Vec<Frame>,
    formula: Formula,
    /// Where the first cycle starts: from the initial state, or from any
    /// state, as [`Unrolling::from_any_state`] builds it.
    start: Start,
}

/// The values of a trace of cycles `0` to `cycle` under one model, as the
/// witnesses of the reports give them.
pub(crate) struct Trace {
    /// The first registers that start free, by state element name, and
    /// their values in cycle 0.
    pub(crate) initial: InitialState,
    /// Whether `initial` leaves out some registers.
    pub(crate) initial_truncated: bool,
    /// The inputs of every cycle from the first to `cycle`, each a value
    /// for every input port but the clock, most significant bit first. The
    /// list is cut at [`Limits::cycles`].
    pub(crate) cycles: Vec<BTreeMap<String, String>>,
    /// Whether `cycles` leaves out some cycles.
    pub(crate) truncated: bool,
}

/// Resolves, against the netlist with its hierarchy expanded, the clock a
/// property check samples on when the netlist has no flip-flop: the name of
/// a one-bit input, or of a clock external to the module, and whether its
/// edge is falling. `None` declares no clock.
pub(crate) type SamplingClock<'a> = &'a dyn Fn(&Module) -> Option<(String, bool)>;

impl<'a> Unrolling<'a> {
    /// Lowers `netlist` to a transition system and checks that it can be
    /// unrolled from reset with the net bits of `watch` read in every
    /// cycle, each given as in a [`Condition`]. A combinational netlist may
    /// be sampled on an input clock or on a clock external to the module:
    /// `sampling_clock` resolves that clock against the expanded netlist, or
    /// is `None` for no declared clock.
    pub(crate) fn build(
        netlist: &Netlist<'a>,
        reset: Option<Reset<'_>>,
        watch: &[(&str, Option<i32>)],
        sampling_clock: Option<SamplingClock<'_>>,
        budget: &Budget,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        Self::build_from(
            netlist,
            reset,
            watch,
            sampling_clock,
            budget,
            Start::FromReset,
            diagnostics,
        )
    }

    /// The same unrolling, with every cycle after the first as
    /// [`Unrolling::build`] lowers it, but starting from any state: every
    /// register starts free, whether or not the reset would set it, and the
    /// reset port is a free input in every cycle. No witness is read from it.
    pub(crate) fn from_any_state(
        netlist: &Netlist<'a>,
        reset: Option<Reset<'_>>,
        watch: &[(&str, Option<i32>)],
        sampling_clock: Option<SamplingClock<'_>>,
        budget: &Budget,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        Self::build_from(
            netlist,
            reset,
            watch,
            sampling_clock,
            budget,
            Start::AnyState,
            diagnostics,
        )
    }

    fn build_from(
        netlist: &Netlist<'a>,
        reset: Option<Reset<'_>>,
        watch: &[(&str, Option<i32>)],
        sampling_clock: Option<SamplingClock<'_>>,
        budget: &Budget,
        start: Start,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let lowering = Lowering::new(netlist, Side::Gold, &[], diagnostics)?;
        // A net below the compared module is watched by its path.
        let watched: Vec<(String, Bit)> = watch
            .iter()
            .filter_map(|&(net, bit)| find_bit(&lowering.flat, net, bit, diagnostics))
            .collect();
        let module: &'a Module = lowering.module;
        let mut inputs: Vec<&'a Net> = module.inputs().collect();
        let reset = reset.and_then(|reset| {
            let port = inputs
                .iter()
                .position(|net| net.name() == reset.input && net.width() == 1);
            if port.is_none() {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::ResetPort,
                    None,
                    reset.input,
                    "the reset input must be a one-bit input port of the netlist",
                ));
            }
            port.map(|port| (port, reset.polarity, reset.cycles))
        });
        if !diagnostics.is_empty() {
            return None;
        }

        let mut aig = Aig::new();
        // A reset that is never asserted sets no register.
        let held = reset
            .filter(|(_, _, cycles)| *cycles > 0)
            .map(|(port, polarity, _)| (inputs[port], polarity));
        let mut system = System::analyse(lowering, &mut aig, held, None, budget, diagnostics)?;
        if let Some((name, falling)) =
            sampling_clock.and_then(|resolve| resolve(&system.lowering.flat))
        {
            // Use the inferred clock on a sequential netlist. Otherwise a
            // declared input or an external event can supply the ticks.
            let port = system
                .clock
                .map(|clock| clock.port)
                .or_else(|| module.net(&name));
            if let Some(port) = port {
                if port.direction() != Some(Direction::Input) || port.width() != 1 {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::PropertyClock,
                        None,
                        port.name(),
                        "a declared sampling clock must be a one-bit primary input",
                    ));
                    return None;
                }
                system.clock = system.clock.or(Some(Clock {
                    port,
                    index: port.range().map(|range| range.msb()),
                    falling,
                }));
            }
        }
        let mut reset = reset;
        if let Some(clock) = system.clock {
            system.clock_as_data(&aig, clock.port, &system.roots, diagnostics);
            // The clock port is no input of a trace, and cannot be the reset.
            let index = inputs
                .iter()
                .position(|net| net.name() == clock.port.name())
                .expect("a clock port is an input");
            if reset.is_some_and(|(port, _, _)| port == index) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::ResetPort,
                    None,
                    clock.port.name(),
                    "the reset input is the clock port",
                ));
            }
            inputs.remove(index);
            reset = reset.map(|(port, polarity, cycles)| {
                (port - usize::from(index < port), polarity, cycles)
            });
        }
        // An unrolling from any state gives every register a free value in
        // cycle 0, whether or not the reset would set it.
        let initial = match start {
            Start::FromReset => system.free_values(&mut aig),
            Start::AnyState => system
                .registers
                .iter()
                .map(|_| Some(aig.new_input()))
                .collect(),
        };
        let arbitrary = match start {
            Start::FromReset => Vec::new(),
            Start::AnyState => initial.iter().copied().flatten().collect(),
        };
        let mut unrolling = Self {
            aig,
            system,
            inputs,
            reset,
            watched: Vec::new(),
            initial,
            arbitrary,
            frames: Vec::new(),
            formula: Formula::on(budget),
            start,
        };
        unrolling.watch(&watched, diagnostics)?;
        diagnostics.is_empty().then_some(unrolling)
    }

    /// The clock input and whether the sampling edge is falling.
    pub(crate) fn clock(&self) -> Option<(&'a str, bool)> {
        self.system
            .clock
            .map(|clock| (clock.port.name(), clock.falling))
    }

    /// The port that clocks the flip-flops and the clocking bit, counted
    /// from the port's left bound, when a port clocks them.
    pub(crate) fn clock_port(&self) -> Option<(&'a str, usize)> {
        let clock = self.system.clock?;
        Some((clock.port.name(), clock.offset()))
    }

    /// The input ports but the clock, in port order.
    /// The netlist with its hierarchy expanded, as the unrolling lowers it.
    pub(crate) fn module(&self) -> Rc<Module> {
        Rc::clone(&self.system.lowering.flat)
    }

    pub(crate) fn inputs(&self) -> &[&'a Net] {
        &self.inputs
    }

    pub(crate) fn gates(&self) -> &[usize] {
        &self.system.gates
    }

    /// The name of each register, in register order.
    pub(crate) fn registers(&self) -> impl Iterator<Item = &str> + '_ {
        self.system
            .registers
            .iter()
            .map(|register| register.name.as_str())
    }

    /// The free literal of each register in cycle 0, in register order, and
    /// `None` for one the reset sets.
    pub(crate) fn initial(&self) -> &[Option<Lit>] {
        &self.initial
    }

    /// Registers a group of watched bits before the first frame. Returns
    /// the first column index if every bit can be read.
    pub(crate) fn watch(
        &mut self,
        bits: &[(String, Bit)],
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<usize> {
        debug_assert!(self.frames.is_empty());
        if bits.is_empty() {
            return Some(self.watched.len());
        }
        let before = diagnostics.len();
        // With the enable in place of a latch, a watched bit would read the
        // enable of the edge to come and not the value the latch shows.
        let gated = !self.system.gates.is_empty();
        if gated {
            self.system.restart_on_latches();
        }
        let roots: Vec<_> = bits
            .iter()
            .map(|(name, bit)| {
                let lit = self
                    .system
                    .lowering
                    .lower_bit(&mut self.aig, diagnostics, *bit);
                (name.clone(), vec![lit])
            })
            .collect();
        if let Some(clock) = self.system.clock {
            if gated {
                self.system
                    .latch_reads(&self.aig, clock.port, &roots, diagnostics);
            }
            self.system
                .clock_as_data(&self.aig, clock.port, &roots, diagnostics);
        }
        if diagnostics.len() > before {
            // A failed cone can leave a placeholder value cached. Discard
            // those values so the next group still diagnoses any shared fault.
            let placeholders = &self.system.port_placeholders;
            self.system.lowering.restart(|bit| {
                placeholders[bit.index() as usize].expect("an input has a placeholder")
            });
            return None;
        }
        let start = self.watched.len();
        self.watched.extend(bits.iter().map(|&(_, bit)| bit));
        Some(start)
    }

    /// Lowers the cycle after those in `frames`.
    pub(crate) fn advance(&mut self) -> (&mut Aig, &[Frame]) {
        // From any state the reset port is no special input.
        let reset = match self.start {
            Start::FromReset => self.reset,
            Start::AnyState => None,
        };
        let inputs = cycle_inputs(
            &mut self.aig,
            self.inputs.iter().copied(),
            reset,
            &Resolved::default(),
            self.frames.len(),
        );
        self.system.begin_cycle(
            self.inputs
                .iter()
                .copied()
                .zip(inputs.iter().map(Vec::as_slice)),
            self.frames.last().map(|last| last.next.as_slice()),
            &self.initial,
            self.start,
        );
        let mut diagnostics = Vec::new();
        let cycle = self
            .system
            .lower_cycle(&mut self.aig, &mut diagnostics, &[]);
        // The lowering now holds the value each register shows in the cycle.
        let watched = self
            .watched
            .iter()
            .map(|&bit| {
                self.system
                    .lowering
                    .lower_bit(&mut self.aig, &mut diagnostics, bit)
            })
            .collect();
        assert!(
            diagnostics.is_empty(),
            "a cycle repeats no diagnostic: {diagnostics:?}"
        );
        self.frames.push(Frame {
            inputs,
            watched,
            state: self.system.shown(),
            active: cycle.active,
            latches: cycle.latches,
            next: cycle.next,
        });
        self.graph_and_frames()
    }

    /// The graph and the cycles already lowered into it.
    pub(crate) fn graph_and_frames(&mut self) -> (&mut Aig, &[Frame]) {
        (&mut self.aig, &self.frames)
    }

    /// The graph the cycles are lowered into.
    pub(crate) fn aig(&self) -> &Aig {
        &self.aig
    }

    /// The graph the cycles are lowered into, to add nodes to.
    pub(crate) fn aig_mut(&mut self) -> &mut Aig {
        &mut self.aig
    }

    /// Defines the literals in the formula and asks whether any assignment
    /// sets them all and `target`. Nothing is kept for later queries.
    pub(crate) fn query(&mut self, assumptions: &[Lit], target: Lit) -> SolveResult {
        self.formula
            .query(&self.aig, assumptions, target)
            .expect(ENDS)
    }

    /// Strengthen a history-free step with the raw register comparisons
    /// needed to rule out repeated states.
    pub(crate) fn distinct_query(
        &mut self,
        apart: &mut super::induction::DistinctStates,
        k: usize,
        assumptions: &mut Vec<Lit>,
        target: Lit,
    ) -> SolveResult {
        apart
            .query(
                &mut self.formula,
                &mut self.aig,
                // What each register holds at the start of the cycle, before
                // its controls act: free in cycle 0, and then what the cycle
                // before gave it.
                |cycle| match cycle.checked_sub(1) {
                    Some(previous) => &self.frames[previous].next,
                    None => &self.arbitrary,
                },
                k,
                assumptions,
                target,
            )
            .expect(ENDS)
    }

    /// Add this cycle's assumptions permanently. Without a new assumption
    /// every trace so far extends by a cycle.
    ///
    /// Whether some trace still meets them all, or `None` when the budget
    /// ran out before that was settled.
    pub(crate) fn assume(&mut self, assumed: &[Lit]) -> Option<bool> {
        for &lit in assumed {
            let lit = self.formula.push(&self.aig, lit);
            self.formula.solver.add_clause(&[lit]);
        }
        if assumed.is_empty() {
            return Some(true);
        }
        let result = self.formula.solve(&[])?;
        Some(matches!(result, SolveResult::Sat(_)))
    }

    /// The first literal that can be 1 under the assumptions, with a model
    /// that makes it 1. A query never constrains later queries.
    pub(crate) fn first_true(
        &mut self,
        lits: impl ExactSizeIterator<Item = Lit> + Clone,
    ) -> Option<Option<(usize, sat::Model)>> {
        // The outer `None` is a budget that ran out, which answers nothing.
        // A single query suffices when no condition can fail. Only a
        // satisfiable disjunction needs a search in item or start order.
        if lits.len() > 1 {
            let any = lits
                .clone()
                .fold(Lit::ZERO, |any, lit| self.aig.or(any, lit));
            if self.solve_for(any)?.is_none() {
                return Some(None);
            }
        }
        for (index, lit) in lits.enumerate() {
            if let Some(model) = self.solve_for(lit)? {
                return Some(Some((index, model)));
            }
        }
        Some(None)
    }

    fn solve_for(&mut self, lit: Lit) -> Option<Option<sat::Model>> {
        if lit == Lit::ZERO {
            return Some(None);
        }
        let lit = self.formula.push(&self.aig, lit);
        match self.formula.solve(&[lit])? {
            SolveResult::Sat(model) => Some(Some(model)),
            SolveResult::Unsat => {
                // Later assumptions can only narrow the set of traces.
                self.formula.solver.add_clause(&[!lit]);
                Some(None)
            }
        }
    }

    /// The witness of a violation in cycle `cycle`, read from `model`.
    fn witness(
        &self,
        cycle: usize,
        condition: Violation,
        model: &sat::Model,
        limits: Limits,
    ) -> Report {
        let Trace {
            initial,
            initial_truncated,
            cycles,
            truncated,
        } = self.trace(cycle, model, limits);
        Report::Violated {
            cycle,
            condition,
            initial_truncated,
            initial,
            cycles,
            truncated,
        }
    }

    /// The cycles `0` to `cycle` of the trace that `model` describes.
    pub(crate) fn trace(&self, cycle: usize, model: &sat::Model, limits: Limits) -> Trace {
        // A saved counterexample can predate later frames and SAT queries.
        // Use the same default for inputs first encoded after this solve as
        // for inputs that were never encoded.
        let values = self.aig.evaluate(|input| {
            self.formula
                .encoder
                .lit(input)
                .and_then(|variable| model.assigned_value(variable))
                .unwrap_or(false)
        });
        let word = |lits: &[Lit]| lec::constant(lits, &values);
        let mut initial: InitialState = self
            .system
            .free_registers(&self.initial)
            .map(|(name, free)| (name.to_owned(), word(&[free])))
            .collect();
        let registers = initial.len();
        initial = initial.into_iter().take(limits.registers).collect();
        let span = cycle + 1;
        let cycles = self.frames[..span]
            .iter()
            .take(limits.cycles)
            .map(|frame| {
                frame
                    .inputs
                    .iter()
                    .zip(&self.inputs)
                    .map(|(lits, net)| (net.name().to_owned(), word(lits)))
                    .collect()
            })
            .collect();
        Trace {
            initial_truncated: registers > initial.len(),
            initial,
            cycles,
            truncated: span > limits.cycles,
        }
    }
}

/// The bit of `module` that `net` and `index` name, with the name a
/// diagnostic about it gives.
fn find_bit(
    module: &Module,
    net: &str,
    index: Option<i32>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<(String, Bit)> {
    let name = match index {
        Some(index) => format!("{net}[{index}]"),
        None => net.to_owned(),
    };
    let found = match (module.net(net), index) {
        (None, _) => Err("the module has no net of this name".to_owned()),
        (Some(net), Some(index)) => net.bit(index).ok_or_else(|| match net.range() {
            Some(_) => "the bit is outside the range of the net".to_owned(),
            None => "the net is a scalar and has no bit index".to_owned(),
        }),
        (Some(net), None) if net.width() == 1 => {
            Ok(net.bits().next().expect("a net of width 1 has a bit"))
        }
        (Some(net), None) => Err(format!(
            "the net is {} bits wide and the condition names no bit",
            net.width()
        )),
    };
    match found {
        Ok(bit) => Some((name, bit)),
        Err(detail) => {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::Condition,
                None,
                name,
                detail,
            ));
            None
        }
    }
}
