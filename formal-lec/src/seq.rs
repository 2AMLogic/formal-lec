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
//! Every primary output, in every cycle from the first, and every input pin
//! of every [black box](#black-boxes) instance. The clock port is not an
//! input of the trace: it is the time reference, and it toggles once in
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
//! # Held inputs and ignored ports
//!
//! A netlist after scan insertion equals the one it came from only while
//! the scan enable is low, and it has ports the other lacks. As for
//! [`crate::lec`], [`Options::held`] holds input bits, or whole inputs, at
//! a constant, and [`Options::ignored`] leaves ports out: a held input is
//! held in every cycle of every trace, a held input may exist on one side
//! alone, an ignored output is not compared, and an ignored input is a free
//! input of each side that has it. A verdict made under a hold or an ignore
//! is a statement about the netlists with it, and every report that gives
//! one states them in its [`Constraints`]; the witness of a difference
//! shows a held input at its constant in every cycle, and a port one netlist
//! has alone as `gold.x` or `gate.x`. The clock port can be neither held
//! nor ignored, and the reset is held by [`Options::reset`] alone: a hold
//! that names either is a [`DiagnosticKind::HeldInput`] diagnostic.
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
//! # Clock gates
//!
//! A flip-flop may be clocked through a clock gate, recognised by the
//! functions of its cells and never by their names, as one library cell or
//! as separate cells. The gate is a latch with neither a `clear` nor a
//! `preset` whose enable is the clock port bit or its complement, and the
//! flip-flop's clock made of that bit and the latch's output:
//!
//! - `clk & lq`, with the latch transparent while `clk` is low: the
//!   rising-edge gate. The latch closes before `clk` rises and holds the
//!   enable `E` by then, so the flip-flop takes an edge exactly when `E`
//!   was true. This is the structure low-power synthesis inserts, after
//!   Benini, Siegel and De Micheli, *Automatic Synthesis of Gated Clocks
//!   for Power Reduction in Sequential Circuits* (IEEE Design & Test of
//!   Computers, 1994).
//! - `!clk & lq`, with the latch transparent while `clk` is high: its
//!   mirror for the falling edge.
//!
//! In the cycle model the latch of a gate is no register: the value it holds
//! at the active edge is the enable of the cycle. The flip-flop is lowered
//! as one with a load enable, `next = E ? D : Q`, and its `clear` and
//! `preset` act as on any other. The latch's output is read by the gate
//! alone, and the gated clock by `clocked_on` alone. Anything else is a
//! diagnostic that names the failed condition: an enable that no latch
//! holds or a gate of another function is a [`DiagnosticKind::GatedClock`]
//! diagnostic of the flip-flop, and a latch with a `clear` or a `preset`,
//! one transparent on the other phase, one whose value is read as data or
//! one through which no flip-flop is clocked is a
//! [`DiagnosticKind::ClockGate`] diagnostic of the latch.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::{Constraints, Netlist};
//! use formal_lec::seq::{check, Options, Polarity, Report, Reset};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( MUX2 ) {
//!             pin ( A ) { direction : input; }
//!             pin ( B ) { direction : input; }
//!             pin ( S ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "(S & B) | (!S & A)"; }
//!         }
//!         cell ( AND2 ) {
//!             pin ( A ) { direction : input; }
//!             pin ( B ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "A & B"; }
//!         }
//!         cell ( INV ) {
//!             pin ( A ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "!A"; }
//!         }
//!         cell ( LAT ) {
//!             latch ( IQ, IQN ) { data_in : "D"; enable : "G"; }
//!             pin ( D ) { direction : input; }
//!             pin ( G ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!         cell ( DFFR ) {
//!             ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN"; }
//!             pin ( D ) { direction : input; }
//!             pin ( CK ) { direction : input; }
//!             pin ( RN ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! // A register with an enable multiplexer, and the same register behind a
//! // clock gate: a latch transparent while the clock is low holds the
//! // enable, and the clock is ANDed with the latch output.
//! let gold = Design::parse("module m (input clk, input rst_n, input en, input d, output q);
//!     wire nq;
//!     MUX2 u (.A(q), .B(d), .S(en), .Y(nq));
//!     DFFR r (.D(nq), .CK(clk), .RN(rst_n), .Q(q));
//! endmodule").unwrap();
//! let gate = Design::parse("module m (input clk, input rst_n, input en, input d, output q);
//!     wire nclk, en_q, gclk;
//!     INV i (.A(clk), .Y(nclk));
//!     LAT gl (.D(en), .G(nclk), .Q(en_q));
//!     AND2 g (.A(clk), .B(en_q), .Y(gclk));
//!     DFFR r (.D(d), .CK(gclk), .RN(rst_n), .Q(q));
//! endmodule").unwrap();
//! let side = |design| Netlist { design, library: &library, top: None };
//! let options = Options {
//!     depth: 8,
//!     reset: Some(Reset { input: "rst_n", polarity: Polarity::ActiveLow, cycles: 1 }),
//!     ..Options::default()
//! };
//! assert_eq!(
//!     check(&side(&gold), &side(&gate), &options),
//!     Report::BoundedEquivalent { depth: 8, constraints: Constraints::default() }
//! );
//! ```
//!
//! # Black boxes
//!
//! [`Options::black_boxes`] names cells or modules whose instances are
//! compared by their pins alone, with the matching, the pins and the
//! diagnostics of [`crate::lec`] ([Black
//! boxes](crate::lec#black-boxes)). Each output bit of an instance is a
//! free variable the two sides share, fresh in every cycle, since nothing
//! says a macro holds its value; each input pin is compared in every
//! cycle like an output, and a difference at one is reported with
//! `output` as `instance.pin`. The witness of such a difference carries,
//! per cycle, the value of every output pin of every instance under
//! `black_boxes`, by `instance.pin`, which replaying it on the netlists
//! needs; the VCD trace of [`trace::vcd`] shows the nets they drive.
//!
//! A black box input may read the clock port, which no output or
//! register control may: a macro has a clock pin. The two sides read the
//! clock port alike there, so a clock pin driven alike compares equal,
//! and one driven by another port or through an inverter differs in the
//! first cycle and never lets the pair be `equivalent`.
//!
//! The proof by [`induction`] takes the input pins of the black boxes
//! into the property with the outputs: it proves that the outputs and
//! those inputs agree in every cycle from reset, assuming in its step
//! only that they agreed in the cycles before, which the base case
//! checks from reset. A pair whose inputs agree in the cycles of reset
//! and part later is found at that cycle by the base case and is never
//! proved.
//!
//! # Supported designs
//!
//! One clock and one active edge: every flip-flop of both sides is clocked
//! by the same primary input bit, directly or through an inverter or
//! through a clock gate on it, and on the same edge. Clock buses match by
//! port name and bit position from the left bound. A clock driven by other
//! logic is a [`DiagnosticKind::GatedClock`] diagnostic, flip-flops on
//! different input bits or edges a [`DiagnosticKind::MultipleClocks`]
//! diagnostic, a latch that no clock gate is made of a
//! [`DiagnosticKind::Latch`] or a [`DiagnosticKind::ClockGate`] diagnostic,
//! a clock port that a compared function also reads as data a
//! [`DiagnosticKind::ClockAsData`] diagnostic, and a reset port that is
//! missing or wider than one bit a [`DiagnosticKind::ResetPort`] diagnostic.
//! None of these is guessed at. The diagnostics of the combinational
//! checker, for an unresolved cell or a net with two drivers, are reported
//! the same way.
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

use crate::aig::{Aig, Lit, Node};
use crate::frontend::liberty::{Expr, Sequential};
use crate::frontend::verilog::{Bit, Direction, Net, Signal};
use crate::lec::{
    self, Constraints, Diagnostic, DiagnosticKind, EndpointKind, Held, Lowering, Netlist, Resolved,
    Side, Solo, StateElement,
};
use crate::limit::{Budget, Limit, Phase, Snapshot};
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
    /// The inputs held at a constant in every cycle of every trace, as
    /// [`Held`] gives them, for the whole comparison.
    pub held: &'a [Held<&'a str>],
    /// The ports left out of the comparison, by name: an output that is not
    /// compared, and an input that each side reads as its own.
    pub ignored: &'a [&'a str],
    /// The cells or modules whose instances are black boxes
    /// ([Black boxes](#black-boxes)), by name, as for [`crate::lec`]. Empty,
    /// the default, gives every instance its library model.
    pub black_boxes: &'a [&'a str],
    /// The conflicts the whole run may spend. `None` for no limit. A budget
    /// is one run's: what it has spent stays spent.
    pub budget: Option<&'a Budget>,
}

impl Default for Options<'_> {
    /// The options of [`check`]: depth 0, the default [`Limits`], no
    /// reset, nothing held, nothing ignored and no black box.
    fn default() -> Self {
        Self {
            depth: 0,
            limits: Limits::default(),
            reset: None,
            held: &[],
            ignored: &[],
            black_boxes: &[],
            budget: None,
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
        /// The inputs held and the ports ignored. Empty, and left out of
        /// the JSON, when there are none.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
    },
    /// An output differs, first at `cycle`.
    NonEquivalent {
        /// The first cycle in which an output differs.
        cycle: usize,
        /// The first output, in the reference netlist's port order, that
        /// differs in that cycle; or, when the outputs agree and a black
        /// box input does not, that input pin, as `instance.pin`.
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
        /// bit first: the matched ports by name, with a held input at its
        /// constant, then a port one netlist has alone as `gold.x` or
        /// `gate.x`. The list is cut at [`Limits::cycles`].
        cycles: Vec<BTreeMap<String, String>>,
        /// For each of those cycles, the value of every output pin of every
        /// black box instance, by `instance.pin`: what the black boxes must
        /// give for the two sides to take the values of the witness. Empty,
        /// and left out of the JSON, without black boxes.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        black_boxes: Vec<BTreeMap<String, String>>,
        /// Whether `cycles` leaves out some cycles.
        truncated: bool,
        /// The inputs held and the ports ignored. Empty, and left out of
        /// the JSON, when there are none.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
    },
    /// The netlists could not be compared.
    Unknown {
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
        /// The limit that stopped the check and how far it got. `None`, and
        /// left out of the JSON, when no limit did.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
        /// The inputs held and the ports ignored, under which the progress
        /// in `limit` was made. Empty, and left out of the JSON, when there
        /// are none or no limit stopped the run.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
    },
}

/// How far a bounded check got when a limit stopped it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stopped {
    /// The limit that was hit.
    pub hit: Limit,
    /// What the check was doing.
    pub phase: Phase,
    /// The depth that was asked for.
    pub depth: usize,
    /// The last cycle up to which the outputs were shown to agree in every
    /// trace: no difference exists in cycles `0` to this one. `None`, `null`
    /// in the JSON, when not even cycle 0 was settled.
    pub equivalent_through: Option<usize>,
}

impl Report {
    /// The `Unknown` report of a check a limit stopped.
    pub fn stopped(limit: Stopped, constraints: Constraints) -> Self {
        Self::Unknown {
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            limit: Some(limit),
            constraints,
        }
    }

    /// The report as compact JSON. Fields keep their declared order and maps
    /// are sorted by name, so equal reports give equal text.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("a report always serializes")
    }
}

/// Compares `gold` with `gate` over every trace up to the depth of `options`.
pub fn check(gold: &Netlist<'_>, gate: &Netlist<'_>, options: &Options<'_>) -> Report {
    let budget = options.budget.cloned().unwrap_or_default();
    let stopped = Stopped {
        hit: Limit::Conflicts,
        phase: Phase::Build,
        depth: options.depth,
        equivalent_through: None,
    };
    let given = Constraints::given(options.held, options.ignored, options.black_boxes);
    budget.publish(Snapshot::Seq(Report::stopped(stopped, given.clone())));
    let mut diagnostics = Vec::new();
    let product = Product::build(
        gold,
        gate,
        options,
        Start::FromReset,
        &budget,
        &mut diagnostics,
    );
    // Lowering asks the solver about controls: what it built on a stopped
    // query is not to be relied on.
    if budget.exhausted() {
        return Report::stopped(stopped, given);
    }
    match product {
        Some(product) => product.search(options, &budget),
        None => {
            let total = Diagnostic::bound(&mut diagnostics, options.limits.diagnostics);
            Report::Unknown {
                total,
                truncated: total > diagnostics.len(),
                diagnostics,
                limit: None,
                constraints: Constraints::default(),
            }
        }
    }
}

/// A matched port: its net on the reference side and on the side under test.
type Port<'a> = (&'a Net, &'a Net);

/// The input bit that clocks one side or supplies a combinational sampling clock.
#[derive(Clone, Copy)]
struct Clock<'a> {
    port: &'a Net,
    /// The declared bit index when the port is a bus.
    index: Option<i32>,
    /// Whether the active edge is falling.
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
    /// Its name: the instance, or `instance.symbol` when the cell holds
    /// several groups. Below the compared module the instance is named by
    /// its path, joined with a dot. No two share one: the reader rejects a
    /// repeated name, and the flattening reports a path that an escaped
    /// identifier of the compared module already spells the same way.
    name: String,
    /// Its state element.
    state: usize,
    /// The state element of the latch of the clock gate it is clocked
    /// through.
    gate: Option<usize>,
    /// Its value in cycle 0.
    initial: Initial,
}

/// The flip-flop expressions of one register, in one cycle.
struct Controls {
    clock: Lit,
    next: Lit,
    clear: Option<Lit>,
    preset: Option<Lit>,
    /// The enable the latch of its clock gate holds, when the register is
    /// clocked through one.
    enable: Option<Lit>,
}

/// One side lowered to a transition system.
struct System<'a> {
    lowering: Lowering<'a>,
    registers: Vec<Register>,
    /// The registers with a `clear` or a `preset`, each after every register
    /// whose value its controls read, by register.
    order: Vec<usize>,
    /// The state element of the latch of each clock gate, in state element
    /// order.
    gates: Vec<usize>,
    clock: Option<Clock<'a>>,
    /// The literal a bit of the clock port takes in a cycle when the cycle
    /// does not give it one: [`crate::seq::safety`], where no black box
    /// reads the clock. A compared function that reads the port is a
    /// diagnostic.
    idle_clock: Lit,
    /// The placeholder the analysis gave each input port bit of its first
    /// cycle, by bit index.
    port_placeholders: Vec<Option<Lit>>,
    /// The placeholder the analysis gave each input port bit, and each state
    /// element, before any latch of a clock gate stood for its enable: what
    /// a function reads of a latch shows on these alone.
    analysed_ports: Vec<Option<Lit>>,
    analysed_states: Vec<Lit>,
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
    /// The enable each clock gate's latch holds at the active edge, one per
    /// latch of [`System::gates`].
    latches: Vec<Lit>,
    /// The input pins of the black boxes, in the order of [`Product::pins`]:
    /// what this side puts on each.
    pins: Vec<Vec<Lit>>,
}

/// The literals of one cycle.
struct Frame {
    /// The input ports, in port order, and their bits.
    inputs: Vec<Vec<Lit>>,
    /// Per side: the ports that side has alone, in the order of
    /// [`Product::solo`] for that side, and their bits.
    solo: [Vec<Vec<Lit>>; 2],
    /// Per side: the outputs in the order of the matched pairs, so that one
    /// index names the same port on both sides, and the next value of each
    /// register.
    outputs: Vec<Vec<Vec<Lit>>>,
    /// Per side: the value each register holds at the start of the cycle.
    state: Vec<Vec<Lit>>,
    next: Vec<Vec<Lit>>,
    /// Per side: the enable each clock gate's latch holds at the edge that
    /// ends the cycle.
    latches: Vec<Vec<Lit>>,
    /// Per black box, in the order of [`Product::black_boxes`]: the free
    /// variables of its output bits, which the two sides share.
    black_boxes: Vec<Vec<Lit>>,
    /// Per side: what the side puts on each black box input pin, in the
    /// order of [`Product::pins`].
    pins: [Vec<Vec<Lit>>; 2],
}

/// A black box instance of both sides, matched by name
/// ([Black boxes](#black-boxes)): what the cycles read of it.
struct BlackBox<'a> {
    /// The instance, by its path.
    name: String,
    /// The output pins, in name order, each with its width: their bits, in
    /// this order, are free variables the two sides share.
    outputs: Vec<(&'a str, usize)>,
    /// The input pins, in name order, each with its width: compared in
    /// every cycle, after the matched outputs.
    inputs: Vec<(&'a str, usize)>,
}

/// Where the first cycle of an unrolling starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Start {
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
    /// The input ports that are matched by nothing: held by one side
    /// alone, or ignored and read by each side that has it.
    solo: Vec<Solo<'a>>,
    outputs: Vec<Port<'a>>,
    reset: Option<(usize, Polarity, usize)>,
    clock: Option<Clock<'a>>,
    /// The literal of each bit of the clock port in every cycle, shared by
    /// the two sides: no compared function reads it as data, but a black
    /// box input may, and then the two sides read one clock. Empty without
    /// a black box, when each side keeps its own idle literal.
    idle: Vec<Lit>,
    systems: [System<'a>; 2],
    /// The free literal of each register of each side, in cycle 0.
    initial: Vec<Vec<Option<Lit>>>,
    start: Start,
    /// The inputs held and the ports ignored, as resolved against the
    /// modules.
    constraints: Resolved<'a>,
    /// The black boxes, by instance in name order.
    black_boxes: Vec<BlackBox<'a>>,
    frames: Vec<Frame>,
}

/// One formula under construction, its solver kept from call to call.
struct Formula {
    cnf: Cnf,
    encoder: Encoder,
    solver: Solver,
    /// How many of the formula's variables the solver has been given.
    synced: usize,
    /// What every query of this formula draws on.
    budget: Budget,
}

impl Default for Formula {
    fn default() -> Self {
        Self {
            cnf: Cnf::new(),
            encoder: Encoder::new(),
            solver: Solver::new(),
            synced: 0,
            budget: Budget::default(),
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

    fn on(budget: &Budget) -> Self {
        Self {
            budget: budget.clone(),
            ..Self::default()
        }
    }

    /// `None` when the budget ran out, which answers nothing.
    fn solve(&mut self, assumptions: &[sat::Lit]) -> Option<SolveResult> {
        self.solver.solve_limited(assumptions, &self.budget, |_| {})
    }

    /// Whether any assignment sets every literal of `lits`, or `None` when
    /// the budget ran out.
    fn satisfiable(&mut self, aig: &Aig, lits: &[Lit]) -> Option<bool> {
        let assumptions: Vec<sat::Lit> = lits.iter().map(|&lit| self.push(aig, lit)).collect();
        let result = self.solve(&assumptions)?;
        Some(matches!(result, SolveResult::Sat(_)))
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
        budget: &Budget,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        // Read both sides before giving up, so that one report names the
        // problems of either.
        let gold = Lowering::new(gold, Side::Gold, options.black_boxes, diagnostics);
        let gate = Lowering::new(gate, Side::Gate, options.black_boxes, diagnostics);
        let (gold, gate) = (gold?, gate?);
        // A hold or an ignore that cannot be applied is the whole report:
        // the ports it names are then not matched, and to report them
        // would hide the reason.
        let constraints = lec::resolve(
            options.held,
            options.ignored,
            options.black_boxes,
            gold.module,
            gate.module,
            options.reset.map(|reset| reset.input),
            diagnostics,
        )?;
        lec::match_black_boxes(options.black_boxes, &gold, &gate, diagnostics)?;
        let mut solo = Vec::new();
        let mut inputs = lec::match_ports(
            DiagnosticKind::UnmatchedInput,
            gold.module.inputs(),
            gate.module.inputs(),
            &constraints,
            diagnostics,
            &mut solo,
        );
        let outputs = lec::match_ports(
            DiagnosticKind::UnmatchedOutput,
            gold.module.outputs(),
            gate.module.outputs(),
            &constraints,
            diagnostics,
            &mut Vec::new(),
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
        let gold = System::analyse(gold, &mut aig, reset_of(0), budget, diagnostics);
        let gate = System::analyse(gate, &mut aig, reset_of(1), budget, diagnostics);
        let systems = [gold?, gate?];
        if let (Some(gold), Some(gate)) = (systems[0].clock, systems[1].clock) {
            if !gold.matches(gate) {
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
        // The clock port is omitted from the witness, so compared functions
        // cannot depend on any bit of that port.
        let clock = systems.iter().find_map(|system| system.clock);
        if let Some(clock) = clock {
            let before = diagnostics.len();
            let port = clock.port.name();
            if constraints.is_ignored(port) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::IgnoredPort,
                    None,
                    port,
                    "the port is the clock port, the time reference of every trace, and cannot be \
                     ignored",
                ));
            }
            if constraints.holds(port) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::HeldInput,
                    None,
                    port,
                    "the port is the clock port, which toggles once in each cycle by definition, \
                     and cannot be held",
                ));
            }
            // The clock port must stay a matched input, which the step
            // below takes for granted: stop before it is looked up.
            if diagnostics.len() > before {
                return None;
            }
        }
        let clock_port = clock.map(|clock| {
            let index = inputs
                .iter()
                .position(|(gold, _)| gold.name() == clock.port.name())
                .expect("a clock port is a matched input");
            let (gold, gate) = inputs[index];
            for (system, port) in systems.iter().zip([gold, gate]) {
                system.clock_as_data(&aig, port, &system.roots, diagnostics);
            }
            index
        });
        if !diagnostics.is_empty() {
            return None;
        }
        let reset = match clock_port {
            Some(index) => {
                let (gold, _) = inputs.remove(index);
                if reset.is_some_and(|(port, _, _)| port == index) {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::ResetPort,
                        None,
                        gold.name(),
                        "the reset input is the clock port",
                    ));
                }
                reset.map(|(port, polarity, cycles)| {
                    (port - usize::from(index < port), polarity, cycles)
                })
            }
            None => reset,
        };
        if !diagnostics.is_empty() {
            return None;
        }
        let idle: Vec<Lit> = if systems[0].lowering.black_boxes.is_empty() {
            Vec::new()
        } else {
            clock
                .into_iter()
                .flat_map(|clock| clock.port.bits())
                .map(|_| aig.new_input())
                .collect()
        };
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
        // The black boxes pair by position, both in name order; the pins
        // are the reference's, which the matching found the same on both.
        let black_boxes = systems[0]
            .lowering
            .black_box_pins()
            .into_iter()
            .zip(&systems[0].lowering.black_boxes)
            .map(|(pins, black_box)| BlackBox {
                name: pins.name,
                outputs: pins.outputs,
                inputs: black_box
                    .pins
                    .iter()
                    .filter(|pin| pin.direction == Direction::Input)
                    .map(|pin| (pin.name, pin.width))
                    .collect(),
            })
            .collect();
        Some(Self {
            aig,
            inputs,
            solo,
            outputs,
            reset,
            clock,
            idle,
            systems,
            initial,
            start,
            constraints,
            black_boxes,
            frames: Vec::new(),
        })
    }

    /// The compared functions of a cycle, in the order [`Product::difference`]
    /// lists them: the matched outputs, then the input pins of the black
    /// boxes, over the black boxes in name order and their input pins in
    /// name order. Each is a name and a width.
    fn compared(&self, index: usize) -> (String, usize) {
        match self.outputs.get(index) {
            Some((net, _)) => (net.name().to_owned(), net.width()),
            None => self
                .black_boxes
                .iter()
                .flat_map(|black_box| {
                    std::iter::repeat_n(black_box.name.as_str(), black_box.inputs.len())
                        .zip(black_box.inputs.iter())
                })
                .nth(index - self.outputs.len())
                .map(|(instance, &(pin, width))| (format!("{instance}.{pin}"), width))
                .expect("a compared function is counted"),
        }
    }

    /// How many compared functions a cycle has.
    fn compared_len(&self) -> usize {
        self.outputs.len()
            + self
                .black_boxes
                .iter()
                .map(|black_box| black_box.inputs.len())
                .sum::<usize>()
    }

    /// The compared function number `index` of `side` in the cycle `cycle`,
    /// as a sized binary constant under `values`.
    fn compared_value(&self, cycle: usize, side: usize, index: usize, values: &[bool]) -> String {
        let frame = &self.frames[cycle];
        match frame.outputs[side].get(index) {
            Some(lits) => lec::constant(lits, values),
            None => lec::constant(&frame.pins[side][index - frame.outputs[side].len()], values),
        }
    }

    /// Lowers the cycle after those in `frames`.
    fn lower_frame(&mut self, diagnostics: &mut Vec<Diagnostic>) {
        let Product {
            aig,
            inputs,
            solo,
            outputs,
            reset,
            clock,
            idle,
            systems,
            initial,
            start,
            constraints,
            black_boxes,
            frames,
            ..
        } = self;
        // From any state the reset port is no special input; a held input
        // is held in every cycle of either unrolling.
        let reset = match start {
            Start::FromReset => *reset,
            Start::AnyState => None,
        };
        let frame_inputs = cycle_inputs(
            aig,
            inputs.iter().map(|(gold, _)| *gold),
            reset,
            constraints,
            frames.len(),
        );
        // A held input one side has alone is its constant in the cycle, and
        // an ignored input a variable of that side's own.
        let mut frame_solo = |side: usize| {
            solos(solo, side)
                .map(|solo| {
                    solo.net
                        .bits()
                        .enumerate()
                        .map(|(position, _)| {
                            if constraints.is_ignored(solo.net.name()) {
                                aig.new_input()
                            } else {
                                lec::literal(constraints.constant(solo.net.name(), position).expect(
                                    "an input one side has alone is held at every bit, or ignored",
                                ))
                            }
                        })
                        .collect()
                })
                .collect()
        };
        let frame_solo = [frame_solo(0), frame_solo(1)];
        // The outputs of each black box are free variables of the cycle,
        // which the two sides share: fresh in every cycle, since nothing
        // says a black box holds its value.
        let mut frame_black_boxes = Vec::with_capacity(black_boxes.len());
        for (index, black_box) in black_boxes.iter().enumerate() {
            let count: usize = black_box.outputs.iter().map(|&(_, width)| width).sum();
            let word: Vec<Lit> = (0..count).map(|_| aig.new_input()).collect();
            for system in systems.iter_mut() {
                system.lowering.black_box_lits[index] = word.clone();
            }
            frame_black_boxes.push(word);
        }
        let mut frame = Frame {
            inputs: frame_inputs,
            solo: frame_solo,
            outputs: vec![Vec::new(); 2],
            state: vec![Vec::new(); 2],
            next: vec![Vec::new(); 2],
            latches: vec![Vec::new(); 2],
            black_boxes: frame_black_boxes,
            pins: [Vec::new(), Vec::new()],
        };
        for (side, system) in systems.iter_mut().enumerate() {
            let alone = solos(solo, side).map(|solo| solo.net);
            // The clock port of this side, at the shared idle literals, when
            // a black box may read the clock.
            let clock = clock.filter(|_| !idle.is_empty()).map(|clock| {
                let port = system
                    .lowering
                    .module
                    .net(clock.port.name())
                    .expect("the clock port is a matched input");
                (port, idle.as_slice())
            });
            system.begin_cycle(
                nets(inputs, side)
                    .zip(frame.inputs.iter().map(Vec::as_slice))
                    .chain(alone.zip(frame.solo[side].iter().map(Vec::as_slice)))
                    .chain(clock),
                frames.last().map(|last| last.next[side].as_slice()),
                &initial[side],
                *start,
            );
            let matched: Vec<&Net> = nets(outputs, side).collect();
            let cycle = system.lower_cycle(aig, diagnostics, &matched);
            frame.outputs[side] = cycle.outputs;
            frame.state[side] = cycle.state;
            frame.next[side] = cycle.next;
            frame.latches[side] = cycle.latches;
            frame.pins[side] = cycle.pins;
        }
        frames.push(frame);
    }

    /// Asks at each depth whether an output differs, and reports the first.
    fn search(mut self, options: &Options<'_>, budget: &Budget) -> Report {
        let mut formula = Formula::on(budget);
        let mut diagnostics = Vec::new();
        for depth in 0..=options.depth {
            let stopped = Report::stopped(
                Stopped {
                    hit: Limit::Conflicts,
                    phase: Phase::Search,
                    depth: options.depth,
                    equivalent_through: depth.checked_sub(1),
                },
                self.constraints.given.clone(),
            );
            budget.publish(Snapshot::Seq(stopped.clone()));
            self.lower_frame(&mut diagnostics);
            assert!(
                diagnostics.is_empty(),
                "a cycle repeats no diagnostic: {diagnostics:?}"
            );
            let found = {
                let (differs, any) = self.difference();
                let any = formula.push(&self.aig, any);
                match formula.solve(&[any]) {
                    Some(SolveResult::Sat(model)) => {
                        let Some(found) = self.first_differing(&mut formula, &differs, model)
                        else {
                            return stopped;
                        };
                        Some(found)
                    }
                    // The formula defines every gate, so it implies the
                    // negation of what it cannot satisfy.
                    Some(SolveResult::Unsat) => {
                        formula.solver.add_clause(&[!any]);
                        None
                    }
                    None => return stopped,
                }
            };
            if let Some((output, model)) = found {
                return self.witness(depth, output, &model, &formula, options.limits);
            }
        }
        Report::BoundedEquivalent {
            depth: options.depth,
            constraints: self.constraints.given.clone(),
        }
    }

    /// For the last cycle lowered: per compared function, the literal that
    /// is 1 when it differs between the sides, and the literal that is 1
    /// when any does. The matched outputs come first, then the input pins
    /// of the black boxes.
    fn difference(&mut self) -> (Vec<Lit>, Lit) {
        let frame = self.frames.last().expect("a cycle was lowered");
        let differs: Vec<Lit> = frame.outputs[0]
            .iter()
            .chain(&frame.pins[0])
            .zip(frame.outputs[1].iter().chain(&frame.pins[1]))
            .map(|(gold, gate)| {
                debug_assert_eq!(gold.len(), gate.len(), "compared pins are as wide");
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
    /// disjunction has the model `model`. `None` when the budget ran out.
    fn first_differing(
        &mut self,
        formula: &mut Formula,
        differs: &[Lit],
        model: sat::Model,
    ) -> Option<(usize, sat::Model)> {
        // A single output is the one that did.
        if differs.len() == 1 {
            return Some((0, model));
        }
        for (index, differs) in differs.iter().enumerate() {
            let differs = formula.push(&self.aig, *differs);
            if let SolveResult::Sat(model) = formula.solve(&[differs])? {
                return Some((index, model));
            }
        }
        unreachable!("a cycle whose outputs differ has an output that differs")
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
        let frames = &self.frames[..span.min(limits.cycles)];
        let values = values.as_slice();
        let black_boxes = if self.black_boxes.is_empty() {
            Vec::new()
        } else {
            frames
                .iter()
                .map(|frame| {
                    frame
                        .black_boxes
                        .iter()
                        .zip(&self.black_boxes)
                        .flat_map(|(word, black_box)| {
                            let mut at = 0;
                            black_box.outputs.iter().map(move |&(pin, width)| {
                                let value = lec::constant(&word[at..at + width], values);
                                at += width;
                                (format!("{}.{pin}", black_box.name), value)
                            })
                        })
                        .collect()
                })
                .collect()
        };
        let cycles = frames
            .iter()
            .map(|frame| {
                frame
                    .inputs
                    .iter()
                    .zip(&self.inputs)
                    .map(|(lits, (gold, _))| (gold.name().to_owned(), word(lits)))
                    .chain((0..2).flat_map(|side| {
                        solos(&self.solo, side)
                            .zip(&frame.solo[side])
                            .map(|(solo, lits)| {
                                (lec::solo_name(solo.side, solo.net.name()), word(lits))
                            })
                    }))
                    .collect()
            })
            .collect();
        Report::NonEquivalent {
            cycle,
            output: self.compared(output).0,
            gold: self.compared_value(cycle, 0, output, values),
            gate: self.compared_value(cycle, 1, output, values),
            initial_gold: initial(0),
            initial_gate: initial(1),
            cycles,
            black_boxes,
            truncated: span > limits.cycles,
            constraints: self.constraints.given.clone(),
        }
    }
}

impl<'a> Clock<'a> {
    /// Finds the input bit whose placeholder is the node of the clock literal.
    fn on_port(lowering: &Lowering<'a>, placeholders: &[Option<Lit>], lit: Lit) -> Option<Self> {
        let bit = placeholders
            .iter()
            .position(|placeholder| placeholder.is_some_and(|it| it.node_id() == lit.node_id()))?;
        let (port, index) = lowering.module.location(Bit::from_index(bit as u32))?;
        Some(Self {
            port,
            index,
            falling: lit.is_complemented(),
        })
    }

    /// The input port bit of index `bit`, on its rising edge.
    fn of_bit(lowering: &Lowering<'a>, bit: usize) -> Option<Self> {
        let (port, index) = lowering.module.location(Bit::from_index(bit as u32))?;
        Some(Self {
            port,
            index,
            falling: false,
        })
    }

    /// The bit position from the left bound, the order used to match ports.
    fn offset(&self) -> usize {
        self.port
            .range()
            .zip(self.index)
            .map_or(0, |(range, index)| range.msb().abs_diff(index) as usize)
    }

    fn matches(&self, other: Clock<'_>) -> bool {
        self.port.name() == other.port.name()
            && self.offset() == other.offset()
            && self.falling == other.falling
    }

    /// Whether both name the same port bit, whatever the edge.
    fn same_bit(&self, other: Clock<'_>) -> bool {
        self.port.name() == other.port.name() && self.offset() == other.offset()
    }

    /// The port bit in backticks: `` `clk` `` or `` `clk[1]` ``.
    fn bit_name(&self) -> String {
        let name = self.port.name();
        self.index
            .map_or_else(|| format!("`{name}`"), |index| format!("`{name}[{index}]`"))
    }

    fn describe(&self) -> String {
        if self.falling {
            format!("the falling edge of {}", self.bit_name())
        } else {
            self.bit_name()
        }
    }
}

/// The literals of the input ports in cycle `cycle`: a new variable for
/// every bit, but the asserting level for the reset port while it is held,
/// and the constant of every bit that `constraints` holds. `reset` is the
/// reset port as an index into `ports`, its polarity and the number of
/// cycles it is held.
fn cycle_inputs<'a>(
    aig: &mut Aig,
    ports: impl Iterator<Item = &'a Net>,
    reset: Option<(usize, Polarity, usize)>,
    constraints: &Resolved<'a>,
    cycle: usize,
) -> Vec<Vec<Lit>> {
    ports
        .enumerate()
        .map(|(port, net)| {
            let held = reset
                .filter(|(index, _, cycles)| *index == port && cycle < *cycles)
                .map(|(_, polarity, _)| lec::literal(polarity == Polarity::ActiveHigh));
            net.bits()
                .enumerate()
                .map(|(position, _)| {
                    held.or_else(|| constraints.constant(net.name(), position).map(lec::literal))
                        .unwrap_or_else(|| aig.new_input())
                })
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
    /// input ports; the clock port's bits are given too when a black box
    /// may read them, at the idle literals the two sides share, and
    /// otherwise are left at `idle_clock`.
    /// Each register holds at its start its value in
    /// `previous`, what the cycle before gave it, or, in the first cycle,
    /// its value in the initial state: with `free` for those that are free
    /// when `start` is [`Start::FromReset`], and with a free value for every
    /// register when it is [`Start::AnyState`]. The latch of a clock gate
    /// holds nothing until [`System::lower_cycle`] gives it its enable.
    fn begin_cycle<'n>(
        &mut self,
        inputs: impl Iterator<Item = (&'n Net, &'n [Lit])>,
        previous: Option<&[Lit]>,
        free: &[Option<Lit>],
        start: Start,
    ) {
        let mut given = vec![None; self.lowering.flat.bit_count() as usize];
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
        let mut shown = vec![Lit::ZERO; self.lowering.states.len()];
        for (register, value) in self.registers.iter().zip(raw) {
            shown[register.state] = value;
        }
        self.lowering.state_lits = shown;
    }

    /// The value each register shows in the cycle being lowered, after its
    /// controls act, in register order.
    fn shown(&self) -> Vec<Lit> {
        self.registers
            .iter()
            .map(|register| self.lowering.state_lits[register.state])
            .collect()
    }

    /// Restarts the lowering as the analysis began it, on a design with a
    /// clock gate: each latch stands for itself and not for its enable, so a
    /// function lowered now shows what it reads of one.
    fn restart_on_latches(&mut self) {
        let ports = &self.analysed_ports;
        self.lowering.state_lits.clone_from(&self.analysed_states);
        self.lowering
            .restart(|bit| ports[bit.index() as usize].expect("a port bit has a placeholder"));
    }

    /// Reports each latch of a clock gate that a function of `roots`, lowered
    /// since [`System::restart_on_latches`], reads. One that reads the clock
    /// port `clock` as well is left to [`System::clock_as_data`].
    fn latch_reads(
        &self,
        aig: &Aig,
        clock: &Net,
        roots: &[(String, Vec<Lit>)],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let clock_bits: BTreeSet<Lit> = clock
            .bits()
            .filter_map(|bit| self.analysed_ports[bit.index() as usize])
            .collect();
        let cones: Vec<_> = roots
            .iter()
            .flat_map(|(name, lits)| {
                lits.iter()
                    .map(move |&lit| (name.as_str(), aig.cone_of_influence(lit)))
            })
            .filter(|(_, cone)| !cone.iter().any(|node| clock_bits.contains(node)))
            .collect();
        for &latch in &self.gates {
            let readers: BTreeSet<&str> = cones
                .iter()
                .filter(|(_, cone)| cone.contains(&self.analysed_states[latch]))
                .map(|&(name, _)| name)
                .collect();
            if !readers.is_empty() {
                diagnostics.push(latch_read(&self.lowering, latch, readers));
            }
        }
    }

    /// Reports each function of `roots` that reads a bit of `port`,
    /// as the analysis lowered it.
    fn clock_as_data(
        &self,
        aig: &Aig,
        port: &Net,
        roots: &[(String, Vec<Lit>)],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let placeholders: BTreeSet<Lit> = port
            .bits()
            .flat_map(|bit| {
                let bit = bit.index() as usize;
                [self.port_placeholders[bit], self.analysed_ports[bit]]
            })
            .flatten()
            .collect();
        for (root, lits) in roots {
            if lits.iter().any(|&lit| {
                aig.cone_of_influence(lit)
                    .iter()
                    .any(|node| placeholders.contains(node))
            }) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::ClockAsData,
                    Some(self.lowering.side()),
                    root,
                    format!(
                        "its function reads the clock port `{}`, and the clock is \
                         not an input of a trace",
                        port.name()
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
        let raw = self.shown();
        // An asynchronous control reads the value its predecessors show
        // this cycle. Only after settling them all can outputs, next-state
        // functions and watched bits share one set of cached values.
        for &controlled in &self.order {
            let state = self.registers[controlled].state;
            let [clear, preset] = self.lowering.asynchronous(aig, diagnostics, state);
            let shown = mux(aig, clear, preset, raw[controlled]);
            self.lowering.settle_state(state, shown);
        }
        // The latch of a clock gate is transparent while the clock is idle
        // before the edge, so the value it holds at the edge is the enable
        // of the cycle: it stands for the latch, and the gate's function
        // lowers onto it.
        let latches: Vec<Lit> = (0..self.gates.len())
            .map(|index| {
                let latch = self.gates[index];
                let enable = self.enable(aig, diagnostics, latch);
                // What was lowered before now may have read the latch.
                self.lowering.settle_state(latch, enable);
                enable
            })
            .collect();
        let outputs = outputs
            .iter()
            .map(|net| self.lowering.lower_net(aig, diagnostics, net))
            .collect();
        let controls: Vec<_> = self
            .registers
            .iter()
            .map(|register| {
                let mut controls =
                    controls_of(&mut self.lowering, aig, diagnostics, register.state);
                controls.enable = register.gate.map(|latch| self.lowering.state_lits[latch]);
                controls
            })
            .collect();
        let next = self
            .registers
            .iter()
            .zip(&controls)
            .map(|(register, control)| {
                // A gated register loads when the latched enable is true, and
                // otherwise holds the value it shows.
                let next = control.enable.map_or(control.next, |enable| {
                    enabled(
                        aig,
                        enable,
                        control.next,
                        self.lowering.state_lits[register.state],
                    )
                });
                mux(aig, control.clear, control.preset, next)
            })
            .collect();
        // What this side puts on each black box input pin, over the black
        // boxes in name order and their input pins in name order.
        let mut pins = Vec::new();
        for black_box in 0..self.lowering.black_boxes.len() {
            for input in 0..self.lowering.black_boxes[black_box].inputs.len() {
                let bits = self.lowering.black_boxes[black_box].inputs[input].1.clone();
                pins.push(
                    bits.into_iter()
                        .map(|signal| self.lowering.lower_signal(aig, diagnostics, signal))
                        .collect(),
                );
            }
        }
        Cycle {
            state: raw,
            controls,
            outputs,
            next,
            latches,
            pins,
        }
    }

    /// The `data_in` of the latch `latch` in the cycle being lowered.
    fn enable(&mut self, aig: &mut Aig, diagnostics: &mut Vec<Diagnostic>, latch: usize) -> Lit {
        self.lowering
            .controls(aig, diagnostics, latch)
            .into_iter()
            .find(|(kind, _)| *kind == EndpointKind::DataIn)
            .and_then(|(_, lit)| lit)
            .expect("a latch of a clock gate holds both `data_in` and `enable`")
    }

    /// Lowers the module of `lowering` once, over one placeholder for every
    /// input port bit and every state element, and reads off its registers,
    /// its clock, its clock gates, what each control reads and what the
    /// reset sets. `reset` names the reset port of this side and the level
    /// that asserts it. `None` leaves at least one diagnostic.
    fn analyse(
        mut lowering: Lowering<'a>,
        aig: &mut Aig,
        reset: Option<(&'a Net, Polarity)>,
        budget: &Budget,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let side = lowering.side();
        let before = diagnostics.len();
        let states = lowering.states.len();
        let state_ph: Vec<Lit> = (0..states).map(|_| aig.new_input()).collect();
        lowering.state_lits.clone_from(&state_ph);
        let port_ph = placeholders(&mut lowering, aig);

        // The latches a clock gate could be made of, those reported for a
        // `clear` or a `preset`, and whether a gate, recognised or not, is
        // made of each.
        let mut faulty = vec![false; states];
        let latches: Vec<Option<Latch<'a>>> = (0..states)
            .map(|state| {
                let (latch, reported) = Latch::of(&mut lowering, aig, &port_ph, state, diagnostics);
                faulty[state] = reported;
                latch
            })
            .collect();
        let mut gated = vec![false; states];
        // Whether a latch has been reported for failing the pattern.
        let mut reported = vec![false; states];
        // The clock gate each flip-flop is clocked through, by state element.
        let mut gates = vec![None; states];

        // The control graph uses state-element indices, including while
        // diagnosing a netlist that contains unsupported latches.
        let controlled: BTreeMap<Lit, usize> = lowering
            .states
            .iter()
            .enumerate()
            .filter(|(_, element)| {
                matches!(element.model, Sequential::FlipFlop { .. })
                    && (element.model.clear().is_some() || element.model.preset().is_some())
            })
            .map(|(state, _)| (state_ph[state], state))
            .collect();
        let mut dependencies = vec![BTreeSet::new(); states];
        let mut clocks = Vec::new();
        // The functions that may read no latch of a clock gate: the outputs,
        // and every expression of a state element but a `clocked_on`. They
        // are read here, while each latch still stands for itself.
        let mut roots: Vec<(String, Lit)> = Vec::new();
        for state in 0..states {
            let model = lowering.states[state].model;
            let instance = lowering.states[state].instance;
            let cell_name = lowering.instances[instance].cell_name;
            let instance_name = lowering.instances[instance].name.clone();
            let name = lowering.states[state].name.clone();
            let Sequential::FlipFlop { clocked_on, .. } = model else {
                // A latch clocks nothing.
                continue;
            };
            let control = controls_of(&mut lowering, aig, diagnostics, state);
            roots.extend(
                [
                    (name.clone(), Some(control.next)),
                    (name.clone(), control.clear),
                    (name, control.preset),
                ]
                .into_iter()
                .filter_map(|(name, lit)| lit.map(|lit| (name, lit))),
            );
            if let Some(expr) = clocked_on {
                if let Some(clock) = Clock::on_port(&lowering, &port_ph, control.clock) {
                    clocks.push((state, clock));
                } else if let Some((pin, net)) = clock_pin(&lowering, instance, expr) {
                    let over = Over {
                        ports: &port_ph,
                        states: &state_ph,
                        latches: &latches,
                    };
                    let found = derive(
                        &lowering,
                        aig,
                        control.clock,
                        &over,
                        Read {
                            flip_flop: &lowering.states[state].name,
                            pin,
                            cell: cell_name,
                            net,
                        },
                    );
                    match found {
                        Derived::Gate { latch, clock } => {
                            gated[latch] = true;
                            gates[state] = Some(latch);
                            clocks.push((state, clock));
                        }
                        Derived::Latch { latch, diagnostic } => {
                            // The latch fails the pattern once, however many
                            // flip-flops its gate clocks.
                            if !reported[latch] {
                                diagnostics.push(diagnostic);
                                reported[latch] = true;
                            }
                            gated[latch] = true;
                        }
                        Derived::Clock { latch, detail } => {
                            if let Some(latch) = latch {
                                gated[latch] = true;
                            }
                            diagnostics.push(Diagnostic::new(
                                DiagnosticKind::GatedClock,
                                Some(side),
                                &lowering.states[state].name,
                                detail,
                            ));
                        }
                    }
                } else {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::GatedClock,
                        Some(side),
                        &lowering.states[state].name,
                        clock_detail(&lowering, instance, expr),
                    ));
                }
            }
            for (attribute, lit) in [("clear", control.clear), ("preset", control.preset)]
                .into_iter()
                .filter_map(|(attribute, lit)| lit.map(|lit| (attribute, lit)))
            {
                for node in aig.cone_of_influence(lit) {
                    if node == state_ph[state] {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticKind::UnsupportedCell,
                            Some(side),
                            instance_name.as_str(),
                            format!(
                                "the `{attribute}` of cell `{cell_name}` reads the state of its own cell"
                            ),
                        ));
                    } else if let Some(&other) = controlled.get(&node) {
                        dependencies[state].insert(other);
                    }
                }
            }
        }
        // The outputs and the latch data are read only for a design with a
        // latch, so that any other is lowered, and diagnosed, as without
        // clock gates. A fault found on the way is left to the lowering of
        // the first cycle, which reads these functions again and reports it.
        if latches.iter().any(Option::is_some) {
            let mut repeated = Vec::new();
            lowering.restart(|bit| {
                port_ph[bit.index() as usize].expect("a port bit has a placeholder")
            });
            let module = lowering.module;
            for net in module.outputs() {
                let lits = lowering.lower_net(aig, &mut repeated, net);
                roots.extend(std::iter::repeat_n(net.name().to_owned(), lits.len()).zip(lits));
            }
            for (state, latch) in latches.iter().enumerate() {
                if latch.is_some() {
                    let lit = lowering
                        .controls(aig, &mut repeated, state)
                        .into_iter()
                        .find(|(kind, _)| *kind == EndpointKind::DataIn)
                        .and_then(|(_, lit)| lit);
                    let name = lowering.states[state].name.clone();
                    roots.extend(lit.map(|lit| (name, lit)));
                }
            }
        }
        // A latch transparent on the port bit the flip-flops are clocked by
        // is there to gate their clock, and must be a gate: one a flip-flop
        // is clocked through, and one its gate alone reads.
        let clock = clocks.first().map(|&(_, clock)| clock);
        // A function that reads a latch and the clock port, as one that reads
        // a gated clock does, is reported as reading the clock as data. It is
        // kept as it reads here: with the enable in place of the latch it may
        // no longer read the clock.
        let mut clocked_reads: Vec<(String, Lit)> = Vec::new();
        let clock_bits: BTreeSet<Lit> = clock
            .map(|clock| {
                clock
                    .port
                    .bits()
                    .filter_map(|bit| port_ph[bit.index() as usize])
                    .collect()
            })
            .unwrap_or_default();
        for (state, latch) in latches.iter().enumerate() {
            let Some(latch) = latch else {
                continue;
            };
            let element = &lowering.states[state];
            let cell = lowering.instances[element.instance].cell_name;
            if faulty[state] {
                continue;
            }
            if !gated[state] && !clock.is_some_and(|clock| latch.enable.same_bit(clock)) {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::Latch,
                    Some(side),
                    &element.name,
                    format!(
                        "cell `{cell}` holds a latch enabled by the input port {}, which no \
                         flip-flop is clocked by, and only the latch of a clock gate is modelled",
                        latch.enable.bit_name()
                    ),
                ));
                continue;
            }
            let mut readers = BTreeSet::new();
            for (name, lit) in &roots {
                let cone = aig.cone_of_influence(*lit);
                if !cone.contains(&state_ph[state]) {
                    continue;
                }
                if cone.iter().any(|node| clock_bits.contains(node)) {
                    clocked_reads.push((name.clone(), *lit));
                } else {
                    readers.insert(name.as_str());
                }
            }
            if !readers.is_empty() {
                diagnostics.push(latch_read(&lowering, state, readers));
            } else if !gated[state] {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::ClockGate,
                    Some(side),
                    &element.name,
                    format!(
                        "latch `{}` of cell `{cell}` is enabled by the clock {}, but no flip-flop \
                         is clocked through a clock gate made of it, and no other latch is modelled",
                        element.name,
                        latch.enable.bit_name()
                    ),
                ));
            }
        }
        if let Some(&(first, first_clock)) = clocks.first() {
            for &(other, clock) in &clocks[1..] {
                if !clock.matches(first_clock) {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::MultipleClocks,
                        Some(side),
                        &lowering.states[other].name,
                        format!(
                            "it is clocked by {} and `{}` by {}",
                            clock.describe(),
                            lowering.states[first].name,
                            first_clock.describe()
                        ),
                    ));
                }
            }
        }
        let order = dependency_order(
            controlled.into_values(),
            &dependencies,
            &lowering.states,
            side,
            diagnostics,
        );
        if diagnostics.len() > before {
            return None;
        }

        // Every state element of an accepted design is a flip-flop or the
        // latch of a clock gate.
        let registers: Vec<Register> = lowering
            .states
            .iter()
            .enumerate()
            .filter(|(_, element)| matches!(element.model, Sequential::FlipFlop { .. }))
            .map(|(state, element)| Register {
                name: element.name.clone(),
                state,
                gate: gates[state],
                initial: Initial::Free,
            })
            .collect();
        let order = order
            .into_iter()
            .map(|state| {
                registers
                    .iter()
                    .position(|register| register.state == state)
                    .expect("a controlled state element is a register")
            })
            .collect();
        let gates: Vec<usize> = (0..states)
            .filter(|&state| latches[state].is_some())
            .collect();
        let mut system = Self {
            lowering,
            registers,
            order,
            gates,
            clock,
            idle_clock: aig.new_input(),
            port_placeholders: Vec::new(),
            analysed_ports: port_ph,
            analysed_states: state_ph.clone(),
            roots: Vec::new(),
        };
        // The first cycle as the search lowers it, controls applied, to ask
        // what the reset sets and which functions read the clock port.
        system.lowering.state_lits.clone_from(&state_ph);
        system.port_placeholders = placeholders(&mut system.lowering, aig);
        let ports: Vec<&Net> = system.lowering.module.outputs().collect();
        let cycle = system.lower_cycle(aig, diagnostics, &ports);
        let mut scratch = Formula::on(budget);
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
            let cell_name = system.lowering.instances
                [system.lowering.states[register.state].instance]
                .cell_name;
            let (clear, preset) = (control.clear, control.preset);
            if let (Some(clear), Some(preset)) = (clear, preset) {
                if scratch.satisfiable(aig, &[clear, preset]) == Some(true) {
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
                if clear.is_some_and(|clear| {
                    scratch.satisfiable(aig, &[asserted, !clear]) == Some(false)
                }) {
                    register.initial = Initial::Reset(Lit::ZERO);
                } else if preset.is_some_and(|preset| {
                    scratch.satisfiable(aig, &[asserted, !preset]) == Some(false)
                }) {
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
        for (name, lit) in clocked_reads {
            match system.roots.iter_mut().find(|(root, _)| *root == name) {
                Some((_, lits)) => lits.push(lit),
                None => system.roots.push((name, vec![lit])),
            }
        }
        Some(system)
    }
}

/// The diagnostic of a latch of a clock gate, the state element `latch`,
/// that the functions named `readers` read.
fn latch_read(lowering: &Lowering<'_>, latch: usize, mut readers: BTreeSet<&str>) -> Diagnostic {
    let element = &lowering.states[latch];
    let cell = lowering.instances[element.instance].cell_name;
    let first = readers.pop_first().expect("a latch read has a reader");
    let others = readers
        .iter()
        .map(|name| format!("`{name}`"))
        .collect::<Vec<_>>();
    let and = match others.len() {
        0 => String::new(),
        1 => format!(" and {}", others[0]),
        _ => format!(" and {}", others.join(", ")),
    };
    Diagnostic::new(
        DiagnosticKind::ClockGate,
        Some(lowering.side()),
        &element.name,
        format!(
            "the value of latch `{}` of cell `{cell}` is read by `{first}`{and}, and the latch of \
             a clock gate is read by its gate alone",
            element.name
        ),
    )
}

/// A latch a clock gate could be made of: one with neither a `clear` nor a
/// `preset`, whose enable is a primary input bit.
struct Latch<'a> {
    /// The bit it is transparent on. `falling` says it is transparent while
    /// the bit is low.
    enable: Clock<'a>,
}

impl<'a> Latch<'a> {
    /// The latch of the state element `state` of `lowering`, or `None` with
    /// a diagnostic that says why it is none, and whether that diagnostic
    /// is a condition of the clock gate pattern.
    fn of(
        lowering: &mut Lowering<'a>,
        aig: &mut Aig,
        port_ph: &[Option<Lit>],
        state: usize,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> (Option<Self>, bool) {
        let element = &lowering.states[state];
        let Sequential::Latch {
            data_in, enable, ..
        } = element.model
        else {
            return (None, false);
        };
        let cell = lowering.instances[element.instance].cell_name;
        let (name, side) = (element.name.clone(), lowering.side());
        let unsupported = |diagnostics: &mut Vec<Diagnostic>, detail: &str| {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::Latch,
                Some(side),
                &name,
                format!(
                    "cell `{cell}` holds a latch {detail}, and only the latch of a clock gate is \
                     modelled"
                ),
            ));
        };
        if data_in.is_none() || enable.is_none() {
            unsupported(diagnostics, "without both `data_in` and `enable`");
            return (None, false);
        }
        let controls = lowering.controls(aig, diagnostics, state);
        let lit = |kind| {
            controls
                .iter()
                .find(|(found, _)| *found == kind)
                .and_then(|(_, lit)| *lit)
        };
        let Some(enable) =
            lit(EndpointKind::Enable).and_then(|lit| Clock::on_port(lowering, port_ph, lit))
        else {
            unsupported(diagnostics, "whose enable is not a primary input bit");
            return (None, false);
        };
        for (attribute, kind) in [
            ("clear", EndpointKind::Clear),
            ("preset", EndpointKind::Preset),
        ] {
            if lit(kind).is_some() {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::ClockGate,
                    Some(side),
                    &name,
                    format!(
                        "cell `{cell}` gives latch `{name}` a `{attribute}`, and the latch of a \
                         clock gate has neither a `clear` nor a `preset`"
                    ),
                ));
                return (None, true);
            }
        }
        (Some(Self { enable }), false)
    }
}

/// How the clock of a flip-flop is derived, when it is no primary input bit.
enum Derived<'a> {
    /// The clock gate of the latch, by state element, on the clock.
    Gate { latch: usize, clock: Clock<'a> },
    /// The latch fails a condition of the pattern, which its diagnostic
    /// names.
    Latch {
        latch: usize,
        diagnostic: Diagnostic,
    },
    /// Any other function. `latch` is the latch it reads, when it reads one.
    Clock {
        latch: Option<usize>,
        detail: String,
    },
}

/// What a clock gate is recognised over: the placeholders of the input
/// port bits and of the state elements, and the latches a gate could be
/// made of, by state element.
struct Over<'a, 'p> {
    ports: &'p [Option<Lit>],
    states: &'p [Lit],
    latches: &'p [Option<Latch<'a>>],
}

/// Where the clock of a flip-flop reads, for its diagnostics.
struct Read<'a> {
    /// The flip-flop, by state element.
    flip_flop: &'a str,
    /// The clock pin of its cell, the cell, and the net the pin reads.
    pin: &'a str,
    cell: &'a str,
    net: &'a str,
}

/// Reads the clock literal `lit` of the flip-flop of `read` over `over`. A
/// clock gate is the AND of a port bit and the output of a latch of
/// `over.latches`, the latch transparent on that bit while the clock is
/// idle before the rising edge of the AND.
fn derive<'a>(
    lowering: &Lowering<'a>,
    aig: &Aig,
    lit: Lit,
    over: &Over<'a, '_>,
    read: Read<'_>,
) -> Derived<'a> {
    let Read {
        flip_flop,
        pin,
        cell,
        net,
    } = read;
    let Over {
        ports: port_ph,
        states: state_ph,
        latches,
    } = *over;
    let inverted = lit.is_complemented();
    let reads = format!("the clock pin `{pin}` of cell `{cell}` reads `{net}`");
    let other = |latch, detail| Derived::Clock { latch, detail };
    let Node::And(x, y) = aig.nodes()[lit.node_id()] else {
        return other(
            None,
            format!("{reads}, and only a primary input or a clock gate can clock a flip-flop"),
        );
    };
    // An operand: the port bit it is, or the latch output it reads, each
    // with whether it is complemented.
    let port = |operand: Lit| {
        port_ph.iter().enumerate().find_map(|(bit, placeholder)| {
            let placeholder = (*placeholder)?;
            (placeholder == operand || placeholder == !operand)
                .then(|| (bit, placeholder != operand))
        })
    };
    let latch = |operand: Lit| {
        latches
            .iter()
            .zip(state_ph)
            .enumerate()
            .find_map(|(state, (latch, placeholder))| {
                latch
                    .is_some()
                    .then_some(placeholder)
                    .and_then(|placeholder| {
                        (*placeholder == operand || *placeholder == !operand)
                            .then(|| (state, *placeholder != operand))
                    })
            })
    };
    // A term as the netlist reads it: its name, and whether complemented.
    let bit_name = |bit: usize| {
        Clock::of_bit(lowering, bit)
            .expect("a port placeholder is a port bit")
            .bit_name()
    };
    let term = |operand: Lit| match (port(operand), latch(operand)) {
        (Some((bit, complemented)), _) => Some((bit_name(bit), complemented)),
        (_, Some((state, complemented))) => {
            Some((format!("`{}`", lowering.states[state].name), complemented))
        }
        _ => None,
    };
    let text = |(name, complemented): (String, bool)| {
        if complemented {
            format!("!{name}")
        } else {
            name
        }
    };
    // What the pin reads: the AND of the two terms, or by De Morgan's law
    // the OR of their complements when the AND is complemented.
    let unnamed = || ("another term".to_owned(), false);
    let render = |a: (String, bool), b: (String, bool)| {
        let (a, b) = if inverted {
            ((a.0, !a.1), (b.0, !b.1))
        } else {
            (a, b)
        };
        let joiner = if inverted { " | " } else { " & " };
        format!("{}{joiner}{}", text(a), text(b))
    };
    let (clock, latch) = match (port(x), port(y), latch(x), latch(y)) {
        // The clock and a latch output: a would-be clock gate.
        (Some(clock), _, _, Some(latch)) | (_, Some(clock), Some(latch), _) => (clock, latch),
        // The clock and another term: an enable that no latch holds.
        (Some(_), _, _, _) | (_, Some(_), _, _) => {
            let (clock_term, enable) = match (term(x), term(y)) {
                (Some(clock), enable) if port(x).is_some() => (clock, enable),
                (_, Some(clock)) => (clock, term(x)),
                _ => unreachable!("the clock is a term"),
            };
            let named = enable.is_some();
            let enable = enable.unwrap_or_else(unnamed);
            let detail = format!(
                "{reads}, {}: a gated clock needs a latch that holds the enable while the \
                 clock is active, and {}",
                render(clock_term, enable),
                if named {
                    "no latch holds this enable"
                } else {
                    "no latch holds the other term"
                }
            );
            return other(None, detail);
        }
        // A latch output without the clock, or neither.
        _ => {
            let latch = latch(x).or_else(|| latch(y)).map(|(state, _)| state);
            let detail = match (term(x), term(y)) {
                (Some(a), Some(b)) if latch.is_some() => format!(
                    "{reads}, {}: a clock gate ANDs the clock with the latch output",
                    render(a, b)
                ),
                _ => format!(
                    "{reads}, and only a primary input or a clock gate can clock a flip-flop"
                ),
            };
            return other(latch, detail);
        }
    };
    let (clock_bit, clock_negated) = clock;
    let clock = Clock::of_bit(lowering, clock_bit).expect("a port placeholder is a port bit");
    let (latch_state, latch_negated) = latch;
    let model = latches[latch_state].as_ref().expect("a latch found is one");
    let latch_name = &lowering.states[latch_state].name;
    let conjunction = |latch_negated: bool| {
        format!(
            "{} & {}",
            text((clock.bit_name(), clock_negated)),
            text((format!("`{latch_name}`"), latch_negated))
        )
    };
    // The AND is on the clock itself for the rising edge, when the latch
    // must be transparent while the clock is low, and on its complement for
    // the falling edge, when it must be transparent while the clock is high.
    let rising = !clock_negated;
    let needed = if rising { "low" } else { "high" };
    let transparent = if model.enable.falling { "low" } else { "high" };
    let at_latch = |detail: String| Derived::Latch {
        latch: latch_state,
        diagnostic: Diagnostic::new(
            DiagnosticKind::ClockGate,
            Some(lowering.side()),
            latch_name,
            detail,
        ),
    };
    if !model.enable.same_bit(clock) {
        return at_latch(format!(
            "it is transparent while {} is {transparent}, and the gate {} that clocks \
             `{flip_flop}` needs a latch transparent while the clock {} is {needed}",
            model.enable.bit_name(),
            conjunction(latch_negated),
            clock.bit_name()
        ));
    }
    let read = render(
        (clock.bit_name(), clock_negated),
        (format!("`{latch_name}`"), latch_negated),
    );
    if inverted {
        // The latch suits the AND on the clock when it is transparent while
        // the clock is low, and the AND on its complement otherwise.
        let suited = |negated: &str| format!("{negated}{} & `{latch_name}`", clock.bit_name());
        let (suited, edge) = if model.enable.falling {
            (suited(""), "rising")
        } else {
            (suited("!"), "falling")
        };
        return other(
            Some(latch_state),
            format!(
                "{reads}, {read}: a flip-flop is clocked by the rising edge of its clock, and the \
                 gate this latch suits is {suited}, which rises on the {edge} edge of {}",
                clock.bit_name()
            ),
        );
    }
    if latch_negated {
        return other(
            Some(latch_state),
            format!(
                "{reads}, {read} with the latch output complemented: the gate is {}",
                conjunction(false)
            ),
        );
    }
    if model.enable.falling != rising {
        return at_latch(format!(
            "it is transparent while the clock is {transparent}, and the gate {} that clocks \
             `{flip_flop}` needs it transparent while the clock is {needed}",
            conjunction(false)
        ));
    }
    Derived::Gate {
        latch: latch_state,
        clock: Clock {
            falling: !rising,
            ..clock
        },
    }
}

/// Gives every input port bit of `lowering` a fresh placeholder variable,
/// and returns them by bit index.
fn placeholders(lowering: &mut Lowering<'_>, aig: &mut Aig) -> Vec<Option<Lit>> {
    let bits = lowering.flat.bit_count() as usize;
    let mut placeholders = vec![None; bits];
    lowering.restart(|bit| {
        let lit = aig.new_input();
        placeholders[bit.index() as usize] = Some(lit);
        lit
    });
    placeholders
}

impl Controls {
    /// The literals that must not read the clock port.
    fn lits(&self) -> Vec<Lit> {
        [Some(self.next), self.clear, self.preset, self.enable]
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
        enable: None,
    };
    for (kind, lit) in lowering.controls(aig, diagnostics, state) {
        match kind {
            EndpointKind::ClockedOn => controls.clock = lit.unwrap_or(Lit::ZERO),
            EndpointKind::NextState => controls.next = lit.unwrap_or(Lit::ZERO),
            EndpointKind::Clear => controls.clear = lit,
            EndpointKind::Preset => controls.preset = lit,
            EndpointKind::Output
            | EndpointKind::DataIn
            | EndpointKind::Enable
            | EndpointKind::BlackBoxInput => {}
        }
    }
    controls
}

/// The registers with a control, each after every register whose shown value
/// its controls read. A circle of such reads is reported for each member
/// that closes one.
fn dependency_order(
    controlled: impl Iterator<Item = usize>,
    dependencies: &[BTreeSet<usize>],
    states: &[StateElement<'_>],
    side: Side,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<usize> {
    // 0 is unvisited, 1 on the stack and 2 settled.
    let mut color = vec![0; states.len()];
    let mut order = Vec::new();
    for start in controlled {
        if color[start] != 0 {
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
                            &states[current].name,
                            format!(
                                "its `clear` or `preset` reads the shown value of `{}`, which \
                                 reads it back through no state element",
                                states[other].name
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

/// The pin the clock expression of a flip-flop reads, and the net it is
/// tied to, when the expression is a pin alone that reads a net.
fn clock_pin<'a, 'b>(
    lowering: &'b Lowering<'a>,
    instance: usize,
    expr: &'b Expr,
) -> Option<(&'b str, &'b str)> {
    let instance = &lowering.instances[instance];
    let names: Vec<&str> = expr.supports().into_iter().collect();
    let [name] = names[..] else {
        return None;
    };
    let Signal::Net(bit) = instance.pins.get(name)? else {
        return None;
    };
    let (net, _) = lowering.flat.location(*bit)?;
    Some((name, net.name()))
}

/// Why the clock of a flip-flop is not a primary input, from the expression
/// and the pin it reads, when the pin reads no net.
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
            Some(Signal::Net(bit)) => match lowering.flat.location(*bit) {
                Some((net, Some(index))) => format!(
                    "the clock pin `{name}` of cell `{cell}` reads `{net}[{index}]`, and only a \
                     primary input or a clock gate can clock a flip-flop",
                    net = net.name()
                ),
                Some((net, None)) => format!(
                    "the clock pin `{name}` of cell `{cell}` reads `{}`, and only a primary \
                     input or a clock gate can clock a flip-flop",
                    net.name()
                ),
                None => format!("the clock pin `{name}` of cell `{cell}` reads nothing"),
            },
            None => {
                format!("the clock expression `{expr}` of cell `{cell}` reads no connected pin")
            }
        },
        _ => format!(
            "the clock expression `{expr}` of cell `{cell}` is not a clock pin alone, and only \
             a primary input or a clock gate can clock a flip-flop"
        ),
    }
}

/// The nets of `ports` on the side `side`: 0 the reference, 1 under test.
fn nets<'a>(ports: &'a [Port<'a>], side: usize) -> impl Iterator<Item = &'a Net> + 'a {
    ports
        .iter()
        .map(move |&port| if side == 0 { port.0 } else { port.1 })
}

/// The input ports that are matched by nothing and that the side `side`
/// has, in the order the product lists them.
fn solos<'a>(solo: &'a [Solo<'a>], side: usize) -> impl Iterator<Item = &'a Solo<'a>> + 'a {
    solo.iter().filter(move |solo| solo.side.index() == side)
}

/// The value a register takes at the edge when it is clocked through a gate
/// that holds `enable`: `load` when the enable is true, and otherwise the
/// `hold` it shows.
fn enabled(aig: &mut Aig, enable: Lit, load: Lit, hold: Lit) -> Lit {
    let load = aig.and(load, enable);
    let hold = aig.and(hold, !enable);
    aig.or(load, hold)
}

/// The value a register shows, or takes at the edge, when its controls are
/// `clear` and `preset` and it holds or is given `value`.
fn mux(aig: &mut Aig, clear: Option<Lit>, preset: Option<Lit>, value: Lit) -> Lit {
    let value = clear.map_or(value, |clear| aig.and(value, !clear));
    preset.map_or(value, |preset| aig.or(value, preset))
}
