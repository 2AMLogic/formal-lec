//! Combinational equivalence checking of two mapped netlists.
//!
//! [`check`] compares a reference netlist (`gold`) with a netlist under test
//! (`gate`). Each side is a structural Verilog [`Design`] and the Liberty
//! [`Library`] that gives its cells their functions, so the two sides may be
//! mapped to different libraries. The comparison is the miter of Brand,
//! *Verification of Large Synthesized Designs* (ICCAD 1993): both sides are
//! lowered into one [`Aig`] over shared inputs, every pair of corresponding
//! bits is joined by an XOR, and the two sides agree exactly when no input
//! assignment sets any of those XORs. The XORs are the disjuncts of the
//! miter. They are encoded into one formula ([`crate::tseitin`]) and each is
//! queried on its own under a unit assumption, the incremental interface of
//! Eén and Sörensson, *An Extensible SAT-solver* (SAT 2003), so that one
//! solver and its learned clauses serve every query. A disjunct proved
//! unsatisfiable is added as a unit clause for the queries that follow.
//! If structural hashing gives both sides the same literals at every
//! endpoint, the checker returns immediately. Otherwise the default checker
//! sweeps the graph before building the miter.
//!
//! # Key points
//!
//! The two sides are matched at three kinds of key point. Ports are matched by
//! name, and state elements by name or by the net they drive ([Matching
//! registers](#matching-registers)):
//!
//! * **Primary inputs** are the `input` ports. A matched input is one shared
//!   variable per bit.
//! * **Primary outputs** are the `output` ports. Each is one endpoint.
//! * **State elements** are the `ff` and `latch` groups of the cell
//!   instances. A state element is named after its instance, or
//!   `instance.symbol` with its first state symbol when the cell holds
//!   several groups. The state is cut: its value is one shared variable, a
//!   pseudo-input, read through the first state symbol and complemented
//!   through the second. The expressions that decide the next value are
//!   pseudo-outputs, one endpoint each: `next_state` and `clocked_on` of a
//!   flip-flop, `data_in` and `enable` of a latch, and `clear` and `preset`
//!   of either.
//!
//! Ports match when their names and widths agree, and their bits correspond
//! from the most significant end, whatever the declared index ranges. State
//! elements are paired one to one, and a pair must be two flip-flops or two
//! latches. An unmatched or mismatched key point on either side is a
//! [`Diagnostic`], and no verdict is given.
//!
//! # Matching registers
//!
//! A synthesis tool may give the flip-flop instances of two mappings of one
//! design automatic names, and the same automatic name to two unrelated
//! registers. A name is taken to be automatic when its last dot-separated
//! part is `_<digits>_`, or when a part begins with `$`, the conventions of
//! Yosys. The state elements are paired in three steps, each over those the
//! steps before left:
//!
//! 1. **By instance name**, for names that are not automatic.
//! 2. **By output net.** The nets on the output pins whose function is the
//!    state symbol, or its complement, name the state element, and so does
//!    every net that a chain of continuous assignments leads to from them
//!    where each assignment is an identity or an inversion of one bit: a
//!    bit select, a bit of a part select or of a concatenation, under `~`
//!    or not. Automatic net names never count. Each name carries the
//!    parity it was reached with: the pin's function, and an odd number of
//!    inversions on the way, make it the complement of the state. Two state
//!    elements are paired when they share a net name and neither shares one
//!    with any other. When the two reach the name they share with
//!    different parities, the pairing is **complemented**. Every state
//!    element that shares a net name and is not paired is an
//!    [`DiagnosticKind::AmbiguousMatch`] that lists its candidates. A
//!    cycle of assignments is walked once and ends there; the cycle is
//!    itself reported, as a net with two drivers or a combinational loop.
//! 3. **By automatic instance name**, for two state elements that share no
//!    net name with any other, unless both have net names of their own that
//!    differ.
//!
//! [`Options::match_nets`] turns steps 2 and 3 off, and every instance name,
//! automatic or not, then pairs.
//!
//! Under a complemented pairing the state of `gate` is the complement of the
//! state of `gold`. Its `next_state` or `data_in` is compared complemented,
//! the `clear` of one side is compared with the `preset` of the other, and
//! the clock or enable is compared as it is. The endpoints carry the names of
//! `gold`, and the two values of a [`Witness`] are both in the polarity of
//! `gold`. [`Witness::gate_endpoint`] says what `gate` was read at, for
//! every witness, however few pairs a report lists.
//!
//! A wrong pairing can cause a false mismatch and never a false
//! `equivalent`. The pairing is a hypothesis that the miter checks: it gives
//! a relation between the states of the two sides (equal, or complemented,
//! pair by pair), and `equivalent` says that whenever the relation holds, the
//! outputs agree, the two sides of each pair are clocked, set and cleared
//! alike, and their next values satisfy the relation again. By induction over
//! the steps of the two circuits, states that correspond at the start under
//! the stated pairing correspond ever after and the outputs never differ.
//! This needs only that the pairing is one to one and leaves no state element
//! out, not that it is the pairing a designer intended. The condition on the
//! initial states is not checked here, and the limit on simultaneous clear and
//! preset below applies under either polarity. The pairing that a verdict
//! depends on is in [`Registers`], and in full in the map of a
//! [`Certificate`].
//!
//! # What a verdict covers
//!
//! [`Report::Equivalent`] says: for every assignment to the primary inputs
//! and to the state elements, the two sides drive every primary output alike
//! and present every matched state element with the same data, the same
//! clock or enable, and the same clear and preset. It is a one-step
//! statement about the combinational logic between key points. It does not
//! unroll time, so two sides that differ only in states no input sequence
//! reaches are reported as different. [`crate::seq`] does unroll time, from
//! a reset, for netlists clocked by one clock.
//!
//! The following choices are the checker's own:
//!
//! * **The compared module.** [`Netlist::top`] names it. Without a name, it
//!   is the one module of the design that no other module instantiates. A
//!   design with none or several such modules is a diagnostic.
//! * **Hierarchy.** An instance of a module of the design is expanded into
//!   the compared module before anything is lowered, on either side alike,
//!   whatever a library cell of the same name computes: the module wins
//!   over the cell. The nets and instances below the compared module are
//!   named by the path to them, joined with a dot, as Yosys names them
//!   after `flatten`, so a state element of an instance `r` in an instance
//!   `a` is `a.r` and matches the register `\a.r ` of a flattened
//!   netlist. A port of an expanded module is joined to the bits the
//!   instance connects, by name or by position: a net, a part select or a
//!   constant. A port left unconnected keeps a net of its own, which
//!   nothing drives. A module instantiated within itself is a
//!   [`DiagnosticKind::RecursiveModule`] diagnostic, a connection to a port
//!   the module lacks or more connections by position than it has ports a
//!   [`DiagnosticKind::UnknownPort`] diagnostic, a connection wider or
//!   narrower than the port a [`DiagnosticKind::ConnectionWidth`] one, two
//!   nets, instances, connected ports or state elements with one name once
//!   expanded (an
//!   escaped instance `\a.b ` beside an instance `b` in an instance `a`) a
//!   [`DiagnosticKind::AmbiguousName`] one, and an expansion past 2^22
//!   bits or 2^22 added objects, more than 2^22 bits in the modules expanded
//!   together, or more than 256 levels deep, a
//!   [`DiagnosticKind::HierarchyBound`] one. A module that needs more is
//!   flattened by another tool first.
//! * **Clock, enable, clear and preset.** They are compared, as endpoints of
//!   their own. A control that one side lacks is the constant 0 there, so a
//!   flip-flop without `clear` matches one whose `clear` is tied off. A
//!   flip-flop needs `next_state` and `clocked_on`, and a latch needs both
//!   or neither of `data_in` and `enable`.
//! * **Not covered.** The value of a state element whose clear and preset
//!   are both active is not compared: the second state symbol is always the
//!   complement of the first. Timing is not modelled. A flip-flop with a
//!   slave clock (`clocked_on_also`) gives a [`DiagnosticKind::UnsupportedCell`]
//!   diagnostic. A pin that can have high impedance (`three_state`) or an
//!   unknown value (`x_function`) gives the same diagnostic when a compared
//!   cone reads it, as does a cell output without a `function` unless its
//!   cell is a [black box](#black-boxes).
//!
//! # Held inputs and ignored ports
//!
//! A netlist after scan insertion equals the one it came from only while
//! the scan enable is low, and it has ports the other lacks: `scan_in`,
//! `scan_out`, a test mode or a bypass pin. [`Options::held`] holds input
//! bits, or whole inputs, at a constant for the whole comparison, and
//! [`Options::ignored`] leaves ports out of it. A held input is a constant on
//! every side that has the port, so it is compared under that value alone: a
//! verdict made with a hold is a statement about the netlists with the hold,
//! and says [`Constraints`] so in its JSON. An ignored output is not
//! compared, and an ignored input is matched by nothing: each side that has
//! it reads a free variable of its own. A held input may exist on one side
//! alone. An unmatched input must be held at every bit or ignored, and an
//! unmatched output must be ignored. Otherwise the checker reports the port.
//!
//! A port that is matched by nothing, a held input one side has alone or an
//! ignored input, is named in a witness and in the JSON of a certificate by
//! its side and its name, `gate.scan_en`, so that the two values of an
//! ignored input on the two sides are told apart. A witness gives a held
//! input its constant.
//!
//! A hold that names no input port of either netlist, a bit or a value that
//! does not fit the port, a bit held twice, a port both held and ignored, or
//! an ignored port that no netlist has, is a [`DiagnosticKind::HeldInput`] or
//! [`DiagnosticKind::IgnoredPort`] diagnostic that names it.
//!
//! ```
//! use formal_lec::lec::{certify, Held, Options};
//! # use formal_lec::frontend::liberty::Library;
//! # use formal_lec::frontend::verilog::Design;
//! # use formal_lec::lec::Netlist;
//! # let library = Library::parse("library ( empty ) { }").unwrap();
//! // The netlist under test has a mode pin the reference lacks, and a
//! // bypass output that mirrors the mode.
//! let gold = Design::parse("module m (input a, output y); assign y = a; endmodule").unwrap();
//! let gate = Design::parse(
//!     "module m (input a, input mode, output y, output bypass);
//!         assign y = a & (~mode);
//!         assign bypass = mode;
//!     endmodule",
//! )
//! .unwrap();
//! # let side = |design| Netlist { design, library: &library, top: None };
//! // With the mode held low, and the bypass output left out, they agree.
//! let options = Options {
//!     held: &[Held { input: "mode", bit: None, value: "1'b0" }],
//!     ignored: &["bypass"],
//!     ..Options::default()
//! };
//! let certificate = certify(&side(&gold), &side(&gate), &options).unwrap();
//! assert_eq!(
//!     certificate.to_json(),
//!     r#"{"verdict":"equivalent","basis":"structural_hashing","endpoints":1,"variables":1,"clauses":2,"steps":2,"inputs":[{"name":"a","variables":[null]},{"name":"gate.mode","variables":[null]}],"states":[],"compared":[{"kind":"output","name":"y","bits":1,"differs":[]}],"constraints":{"held":[{"input":"mode","value":"1'b0"}],"ignored":["bypass"]}}"#
//! );
//! ```
//!
//! # Black boxes
//!
//! A macro whose function the library does not give, a memory or a hard
//! block, is compared by its pins alone when [`Options::black_boxes`] names
//! its cell, or a module of the design that stands in for it. Every
//! instance so named is a black box: what it computes is not read. Each
//! of its output pins is a free variable, one per bit, that the two sides
//! share, like a state element, and each of its input pins is an endpoint
//! of kind [`EndpointKind::BlackBoxInput`], named `instance.pin`: what
//! the two sides put on it is compared like an output, over all inputs,
//! states and black box outputs. A module of the design so named is not
//! expanded, so an empty Verilog stub is taken as the macro and not as a
//! netlist that drives constants, and an instance of a library cell of the
//! same name is taken the same way. The instances of the two sides are
//! paired one to one by hierarchical instance name, and a pair must
//! instantiate the same cell with the same pins, each of the same
//! direction and width; every input pin must be connected on both sides.
//!
//! An `equivalent` verdict under a black box rests on an assumption: that
//! the real macro gives both sides the same output for the same inputs,
//! which a black box cannot check. It says that whatever the macro does,
//! applied alike to both sides, the outputs agree and the inputs of every
//! instance agree in every state, so the macro cannot tell the two
//! netlists apart. A `non_equivalent` verdict is the converse: a
//! difference was found with the black box outputs free, and the
//! [`Witness`] gives the values it took. The real macro may never produce
//! those values from those inputs, so a difference found this way may not
//! be reachable with the real macro; it is a difference of the logic
//! around the macro, under the worst case of what the macro does.
//!
//! A declared name that neither netlist instantiates or that is declared
//! twice, an instance the other netlist lacks, a different cell under the
//! same instance name and pins that differ are
//! [`DiagnosticKind::BlackBox`] diagnostics; an input pin left
//! unconnected and an output tied to a constant are
//! [`DiagnosticKind::UnsupportedCell`] ones. A functionless cell that is
//! not declared a black box is still unsupported. The declared names are
//! in [`Constraints::black_boxes`] of every report, and the certificate's
//! map lists each instance with the variables of its outputs.
//! [`crate::seq`] and [`crate::seq::induction`] take the same
//! [`Options::black_boxes`][crate::seq::Options::black_boxes].
//!
//! ```
//! use formal_lec::lec::{certify, Constraints, EndpointKind, Options, Report};
//! # use formal_lec::frontend::liberty::Library;
//! # use formal_lec::frontend::verilog::Design;
//! # use formal_lec::lec::Netlist;
//! # let library = Library::parse(r#"library ( macros ) {
//! #     cell ( INV ) { pin ( A ) { direction : input; } pin ( Y ) { direction : output; function : "!A"; } }
//! #     cell ( RAM ) { pin ( A ) { direction : input; } pin ( Q ) { direction : output; } }
//! # }"#).unwrap();
//! // A memory read port whose address is inverted on the way in.
//! let gold = Design::parse("module m (input a, output y); wire r; RAM u (.A(a), .Q(r)); assign y = r; endmodule").unwrap();
//! let gate = Design::parse("module m (input a, output y); wire r, n; INV i (.A(a), .Y(n)); RAM u (.A(n), .Q(r)); assign y = r; endmodule").unwrap();
//! # let side = |design| Netlist { design, library: &library, top: None };
//! let options = Options { black_boxes: &["RAM"], ..Options::default() };
//! let Report::NonEquivalent { witnesses, constraints, .. } =
//!     formal_lec::lec::check_with(&side(&gold), &side(&gate), &options)
//! else {
//!     panic!("the addresses differ");
//! };
//! // The memory's address is compared, and the witness gives its output.
//! assert_eq!(witnesses[0].endpoint.kind, EndpointKind::BlackBoxInput);
//! assert_eq!(witnesses[0].endpoint.name, "u.A");
//! assert_eq!(witnesses[0].black_boxes["u.Q"], "1'b0");
//! assert_eq!(constraints, Constraints { black_boxes: vec!["RAM".to_owned()], ..Constraints::default() });
//! ```
//!
//! # Sweeping
//!
//! The two sides of an endpoint may be equal for a reason that shows lower
//! down: a carry or a decoded select that both compute, each from its own
//! gates. The sweeping pass ([`sweep`]) finds such nodes before the
//! miter is built. Simulation proposes internal nodes that may compute one
//! function, as they are or complemented, and the solver is asked about
//! each proposal in node order. A proposal that it proves is merged, and a
//! proposal that it refutes merges nothing. Two cones that differ in
//! structure and agree in function then end in one node, their XOR folds to
//! the constant 0, and that bit needs no query of its own.
//!
//! Only proved merges change the graph, so sweeping changes no verdict. The
//! key points keep their names: each literal held for an input, a state
//! element or an endpoint is exchanged for its image in the swept graph,
//! and no input or state variable is ever merged into another node. A
//! witness is read from the swept graph under those names, and it replays
//! on the netlists as they were given.
//!
//! Two further choices are the checker's own:
//!
//! * **The unswept path is public.** [`check`] enables sweeping by default.
//!   [`check_with`] takes [`Options`], whose `sweep` is the seed of the
//!   simulation, or `None` to query the graph as it was lowered. The tests
//!   of this crate compare the two paths through this interface. The swept
//!   graph does not depend on the seed, so neither does the report. Without
//!   the pass, the verdict, the counts and the endpoints that differ are
//!   the same, and the values of a witness may be others: another formula
//!   may give the solver another model.
//! * **A merge shows on the pass, not in the report.** A [`Report`] says
//!   nothing about sweeping, and its JSON is unchanged.
//!   [`sweep::Stats`] counts what one pass merged and refuted, and
//!   [`sweep::Swept::image`] says where a node went.
//!
//! # Certificates
//!
//! An `Equivalent` report is the solver's word. [`certify`] returns one with
//! a [`Certificate`] that someone else can check, or no such verdict at all.
//! A certificate holds one formula and one refutation of it:
//!
//! * **The formula** is the miter of the two netlists as they were lowered,
//!   before any sweeping. Its clauses define every gate under the compared
//!   bits and any other that the sweeping queries read, and its last clause says that at least one compared bit differs:
//!   one literal per bit whose two sides are not one literal.
//! * **The refutation** is in DRAT. It opens with the queries of the sweeping
//!   pass, asked again in the variables of the formula:
//!   the clauses the solver learns, and the two implications of every pair of
//!   nodes it proves equal. Each of the miter's literals is then queried under
//!   an assumption, the clauses the solver learns are kept, and the query
//!   failing gives the lemma that the literal is false, which follows from
//!   them by unit propagation. The empty clause then follows from the lemmas
//!   and the last clause of the formula.
//! * **The map**, as JSON, names the variables: every input port bit and
//!   state element that the formula holds, and every literal of the last
//!   clause, by endpoint and bit.
//!
//! The conflicts, decisions and propagations of the solver that refuted the
//! formula are read with [`Certificate::stats`].
//!
//! Every certificate is checked with [`rup::check`] before it is returned. One
//! that fails is an error, not an `Equivalent` report: [`certify`] gives a
//! [`Report::Unknown`] with a [`DiagnosticKind::CertificateRejected`]
//! diagnostic instead.
//!
//! The formula is that of the graph before the sweep, so the certificate
//! rests on no merge. The graph the sweep builds is not used, and neither is
//! the verdict of a query: an implication enters the refutation as a lemma,
//! which the checker derives from the clauses before it or rejects. The
//! lemmas matter for the time it takes. A miter of two structures of one
//! arithmetic circuit, a multiplier for one, can be far out of reach of the
//! solver on its own, and easy once the equal nodes below are related. The
//! certificate asks them whatever [`Options::sweep`] says, under a fixed
//! seed, so that it does not depend on that option.
//!
//! [`certify`] still takes the report of a pair that differs, and of a pair
//! it cannot compare, from the checker as it is, sweeping included, so a
//! `NonEquivalent` report is the one [`check_with`] gives, down to the values
//! of its witnesses. Only when that checker says `Equivalent` is the
//! certificate built on the graph before the sweep. The two agree unless the
//! checker is wrong; if they do not, the certificate's miter decides, and the
//! difference it finds is reported with its witness.
//!
//! When structural hashing alone gives both sides one literal at every
//! compared bit, the certificate says so ([`Basis::StructuralHashing`]) and
//! there is no solver proof. Its formula holds two clauses: that the constant
//! is false, and that some compared bit differs, which is that same constant.
//!
//! A certificate covers the miter of the lowered graph and nothing before
//! it. The Verilog and Liberty parsers and the lowering of the netlists into
//! the graph are outside it: the certificate says that the two graphs it was
//! given compute one function at every compared bit, not that they are the
//! netlists they came from.
//!
//! # Reports
//!
//! A [`Report`] serializes to deterministic JSON with [`Report::to_json`].
//! The `verdict` tag and its values `equivalent`, `non_equivalent` and
//! `unknown` are those of the differential harness of this repository, and
//! every value is a sized binary constant such as `8'b00010110`, most
//! significant bit first. A [`Witness`] carries a value for every primary
//! input and every state element, which is what replaying it on either side
//! takes, together with the two values of its endpoint. Witnesses and
//! diagnostics are cut at the [`Limits`], and a report that was cut says so
//! next to the full count.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::{check, Constraints, Limits, Netlist, Report};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( NAND2 ) {
//!             pin ( A ) { direction : input; }
//!             pin ( B ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "!(A & B)"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! let gold = Design::parse("module m (input a, input b, output y); assign y = a & b; endmodule")
//!     .unwrap();
//! let gate = Design::parse(
//!     "module m (input a, input b, output y);
//!         wire n;
//!         NAND2 u0 (.A(a), .B(b), .Y(n));
//!         NAND2 u1 (.A(n), .B(n), .Y(y));
//!     endmodule",
//! )
//! .unwrap();
//! let side = |design| Netlist { design, library: &library, top: None };
//! let report = check(&side(&gold), &side(&gate), &Limits::default());
//! let expected = Report::Equivalent {
//!     endpoints: 1,
//!     registers: Default::default(),
//!     constraints: Constraints::default(),
//! };
//! assert_eq!(report, expected);
//! assert_eq!(report.to_json(), r#"{"verdict":"equivalent","endpoints":1}"#);
//! ```
//!
//! [`certify`] returns that verdict with a certificate. The two conjunctions
//! below differ in structure, so the certificate rests on the solver:
//!
//! ```
//! use formal_lec::lec::{certify, Basis, Options};
//! # use formal_lec::frontend::liberty::Library;
//! # use formal_lec::frontend::verilog::Design;
//! # use formal_lec::lec::Netlist;
//! # use formal_lec::rup;
//! # let library = Library::parse("library ( empty ) { }").unwrap();
//! let gold = Design::parse(
//!     "module m (input a, input b, input c, output y); assign y = (a & b) | (a & c); endmodule",
//! )
//! .unwrap();
//! let gate = Design::parse(
//!     "module m (input a, input b, input c, output y); assign y = a & (b | c); endmodule",
//! )
//! .unwrap();
//! # let side = |design| Netlist { design, library: &library, top: None };
//! let certificate = certify(&side(&gold), &side(&gate), &Options::default()).unwrap();
//! assert_eq!(certificate.basis(), Basis::Solver);
//! assert_eq!(rup::check(certificate.cnf(), certificate.proof()), Ok(()));
//! // The formula defines eight gates, then says that `y` differs.
//! assert_eq!(certificate.dimacs().lines().next(), Some("p cnf 11 25"));
//! assert_eq!(certificate.dimacs().lines().last(), Some("-11 0"));
//! assert_eq!(
//!     certificate.to_json(),
//!     r#"{"verdict":"equivalent","basis":"solver","endpoints":1,"variables":11,"clauses":25,"steps":9,"inputs":[{"name":"a","variables":[1]},{"name":"b","variables":[2]},{"name":"c","variables":[3]}],"states":[],"compared":[{"kind":"output","name":"y","bits":1,"differs":[{"bit":0,"literal":-11}]}]}"#
//! );
//! // A netlist against itself is settled by structural hashing alone.
//! let same = certify(&side(&gold), &side(&gold), &Options::default()).unwrap();
//! assert_eq!(same.basis(), Basis::StructuralHashing);
//! assert_eq!(same.dimacs(), "p cnf 1 2\n-1 0\n1 0\n");
//! assert_eq!(same.drat(), "-1 0\n0\n");
//! ```

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

use serde::{Deserialize, Serialize};

use crate::aig::{Aig, Lit};
use crate::frontend::liberty::{self, Cell, Expr, Library, Reference, Sequential};
use crate::frontend::verilog::{
    Bit, BitExpr, Connection, Design, Direction, FlattenError, FlattenErrorKind, Gate, Module, Net,
    PinConnection, Signal,
};
use crate::limit::{Budget, Limit, Phase, Snapshot};
use crate::rup;
use crate::sat::{self, Cnf, Proof, ProofStep, SolveResult, Solver};
use crate::tseitin::Encoder;

pub mod sweep;

/// One side of a comparison: a design, the library of its cells, and the
/// module to compare.
#[derive(Clone, Copy, Debug)]
pub struct Netlist<'a> {
    pub design: &'a Design,
    /// The library that every cell instance of the compared module resolves
    /// against.
    pub library: &'a Library,
    /// The module to compare. `None` takes the one module that no other
    /// module of the design instantiates.
    pub top: Option<&'a str>,
}

/// How many entries of each bounded list a [`Report`] carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most witnesses a report lists.
    pub witnesses: usize,
    /// The most diagnostics a report lists.
    pub diagnostics: usize,
    /// The most register pairs a report lists.
    pub registers: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            witnesses: 8,
            diagnostics: 32,
            registers: 64,
        }
    }
}

/// How [`check_with`] runs a comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The bounds of the report.
    pub limits: Limits,
    /// The seed of the simulation that proposes merges to the sweeping pass
    /// ([`sweep::sweep`]). `None` leaves the pass out, and the endpoints are
    /// queried on the graph as it was lowered. [`certify`] takes its verdict
    /// under this seed as well. Its certificate does not depend on it.
    pub sweep: Option<u64>,
    /// The inputs held at a constant for the whole comparison, as
    /// [`Held`] gives them. A held input is compared under its value alone.
    pub held: &'a [Held<&'a str>],
    /// The ports left out of the comparison, by name: an output that is not
    /// compared, and an input that each side reads as its own.
    pub ignored: &'a [&'a str],
    /// The conflicts the whole run may spend, over every solver it uses.
    /// `None` for no limit. A budget is one run's: what it has spent stays
    /// spent.
    pub budget: Option<&'a Budget>,
    /// Whether state elements whose instance names do not identify them are
    /// paired by the nets they drive ([Matching
    /// registers](self#matching-registers)). `false` pairs by instance name
    /// alone.
    pub match_nets: bool,
    /// The cells or modules whose instances are black boxes
    /// ([Black boxes](#black-boxes)), by name. Empty, the default, gives
    /// every instance its library model.
    pub black_boxes: &'a [&'a str],
}

impl Default for Options<'_> {
    /// The options of [`check`]: the default [`Limits`], sweeping under
    /// seed 0, nothing held, nothing ignored, no budget, nets matched and
    /// no black box.
    fn default() -> Self {
        Self {
            limits: Limits::default(),
            sweep: Some(0),
            held: &[],
            ignored: &[],
            budget: None,
            match_nets: true,
            black_boxes: &[],
        }
    }
}

/// An input held at a constant for a whole comparison: a whole input port,
/// or one bit of one, with its value as a sized binary constant such as
/// `1'b0`, most significant bit first, as wide as the port or the bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Held<S> {
    /// The input port.
    pub input: S,
    /// The bit by its declared index. `None`, left out of the JSON, holds
    /// every bit of the port.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bit: Option<i32>,
    /// The constant, as a sized binary constant.
    pub value: S,
}

impl<S> Held<S> {
    /// The port, with the bit in brackets: `d` or `d[3]`.
    pub(crate) fn named(&self) -> String
    where
        S: AsRef<str>,
    {
        match self.bit {
            Some(bit) => format!("{}[{bit}]", self.input.as_ref()),
            None => self.input.as_ref().to_owned(),
        }
    }
}

/// What a verdict was made under: the inputs held at a constant, the
/// ports left out of the comparison and the black boxes, as they were
/// given. All three lists are empty for an unconstrained comparison, and
/// then none is in the JSON.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Constraints {
    /// The inputs held, in the order given.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub held: Vec<Held<String>>,
    /// The ports ignored, in the order given.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ignored: Vec<String>,
    /// The cells and modules taken as black boxes, in the order given.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub black_boxes: Vec<String>,
}

impl Constraints {
    /// Whether nothing is held, nothing is ignored and nothing is a black box.
    pub fn is_empty(&self) -> bool {
        self.held.is_empty() && self.ignored.is_empty() && self.black_boxes.is_empty()
    }

    /// The holds, ignores and black boxes as they were given.
    pub(crate) fn given(held: &[Held<&str>], ignored: &[&str], black_boxes: &[&str]) -> Self {
        Self {
            held: held
                .iter()
                .map(|held| Held {
                    input: held.input.to_owned(),
                    bit: held.bit,
                    value: held.value.to_owned(),
                })
                .collect(),
            ignored: ignored.iter().map(|name| (*name).to_owned()).collect(),
            black_boxes: black_boxes.iter().map(|name| (*name).to_owned()).collect(),
        }
    }
}

/// The holds and ignores of a comparison once its two modules are known.
#[derive(Debug, Default)]
pub(crate) struct Resolved<'a> {
    /// The ignored ports, by the name the modules declare, in the order
    /// given.
    pub(crate) ignored: Vec<&'a str>,
    /// The held input ports by name, and for each bit from the most
    /// significant end the constant it is held at, or `None` when it is free.
    held: BTreeMap<&'a str, Vec<Option<bool>>>,
    /// The holds and ignores as they were given.
    pub(crate) given: Constraints,
}

impl<'a> Resolved<'a> {
    /// Whether the port `name` is ignored.
    pub(crate) fn is_ignored(&self, name: &str) -> bool {
        self.ignored.contains(&name)
    }

    /// Whether any bit of the input `name` is held.
    pub(crate) fn holds(&self, name: &str) -> bool {
        self.held.contains_key(name)
    }

    /// The constant of the bit `position` bits from the most significant end
    /// of the input `name`, when it is held.
    pub(crate) fn constant(&self, name: &str, position: usize) -> Option<bool> {
        self.held
            .get(name)
            .and_then(|bits| bits.get(position).copied().flatten())
    }

    /// Whether the port is an input and every bit of it is held.
    fn fully_held(&self, net: &Net) -> bool {
        net.direction() == Some(Direction::Input)
            && self
                .held
                .get(net.name())
                .is_some_and(|bits| bits.iter().all(Option::is_some))
    }
}

/// The name a report gives a port that is matched by nothing, the port
/// `name` of the side `side`: `gold.x` or `gate.x`.
pub(crate) fn solo_name(side: Side, name: &str) -> String {
    format!("{}.{}", side.name(), name)
}

/// The bits of a sized binary constant such as `8'b00010110`, most
/// significant bit first, with its size: `None` unless the text is one.
pub(crate) fn sized(value: &str) -> Option<(usize, Vec<bool>)> {
    let (size, digits) = value.split_once("'b")?;
    let size = size.parse::<usize>().ok()?;
    (digits.len() == size && digits.bytes().all(|byte| byte == b'0' || byte == b'1'))
        .then(|| (size, digits.bytes().map(|byte| byte == b'1').collect()))
}

/// Resolves the holds and ignores of a comparison against the compared
/// module of each netlist, and reports those that cannot be. `reserved`
/// names a port the caller holds itself, the reset of [`crate::seq`], which
/// a hold may not name. `None` leaves at least one diagnostic.
pub(crate) fn resolve<'a>(
    held: &[Held<&str>],
    ignored: &[&str],
    black_boxes: &[&str],
    gold: &'a Module,
    gate: &'a Module,
    reserved: Option<&str>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Resolved<'a>> {
    let before = diagnostics.len();
    let port = |name: &str| {
        [gold, gate]
            .into_iter()
            .find_map(|module| module.ports().find(|net| net.name() == name))
    };
    let mut ignored_ports = Vec::new();
    for name in ignored {
        match port(name) {
            Some(net) => {
                if ignored_ports.contains(&net.name()) {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::IgnoredPort,
                        None,
                        *name,
                        "the port is ignored twice",
                    ));
                } else {
                    ignored_ports.push(net.name());
                }
            }
            None => diagnostics.push(Diagnostic::new(
                DiagnosticKind::IgnoredPort,
                None,
                *name,
                "no netlist has a port of this name",
            )),
        }
    }
    let mut taken: BTreeMap<&'a str, Vec<Option<bool>>> = BTreeMap::new();
    for held in held {
        let name = held.named();
        let ports = [gold, gate].map(|module| module.inputs().find(|net| net.name() == held.input));
        let (side, net) = match ports {
            [Some(net), Some(_)] => (None, net),
            [Some(net), None] => (Some(Side::Gold), net),
            [None, Some(net)] => (Some(Side::Gate), net),
            [None, None] => {
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::HeldInput,
                    None,
                    name,
                    "no netlist has an input port of this name",
                ));
                continue;
            }
        };
        let report = |diagnostics: &mut Vec<Diagnostic>, detail: String| {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::HeldInput,
                side,
                name.as_str(),
                detail,
            ));
        };
        if reserved == Some(held.input) {
            report(
                diagnostics,
                "it is the reset input, which the reset options hold for their cycles".to_owned(),
            );
            continue;
        }
        let Some((size, bits)) = sized(held.value) else {
            report(
                diagnostics,
                format!(
                    "`{}` is not a sized binary constant such as 1'b0",
                    held.value
                ),
            );
            continue;
        };
        let positions = match held.bit {
            None => 0..net.width(),
            Some(index) => {
                let Some(bit) = net.bit(index) else {
                    let detail = match net.range() {
                        Some(range) => format!(
                            "`{}` is [{}:{}], and it has no bit {index}",
                            net.name(),
                            range.msb(),
                            range.lsb()
                        ),
                        None => format!(
                            "`{}` is one bit wide, and it has no bit {index}",
                            net.name()
                        ),
                    };
                    report(diagnostics, detail);
                    continue;
                };
                let first = net.bits().next().map(Bit::index).unwrap_or(0);
                let position = (bit.index() - first) as usize;
                position..position + 1
            }
        };
        let width = positions.len();
        if size != width {
            let unit = if width == 1 { "bit" } else { "bits" };
            report(
                diagnostics,
                format!("`{name}` is {width} {unit} wide and the value has {size}"),
            );
            continue;
        }
        if ignored_ports.contains(&net.name()) {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::IgnoredPort,
                None,
                net.name(),
                "the port is ignored, and an ignored port cannot be held",
            ));
            continue;
        }
        let entry = taken
            .entry(net.name())
            .or_insert_with(|| vec![None; net.width()]);
        for (position, bit) in positions.zip(bits) {
            if entry[position].is_some() {
                report(
                    diagnostics,
                    if held.bit.is_some() {
                        "the bit is held twice".to_owned()
                    } else {
                        "a bit of the port is held twice".to_owned()
                    },
                );
            } else {
                entry[position] = Some(bit);
            }
        }
    }
    (diagnostics.len() == before).then_some(Resolved {
        ignored: ignored_ports,
        held: taken,
        given: Constraints::given(held, ignored, black_boxes),
    })
}

/// Which of the two netlists a diagnostic is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Side {
    Gold,
    Gate,
}

impl Side {
    /// The name of the side as the JSON gives it.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Side::Gold => "gold",
            Side::Gate => "gate",
        }
    }

    /// The side as the index the sequential checker numbers sides by.
    pub(crate) fn index(self) -> usize {
        match self {
            Side::Gold => 0,
            Side::Gate => 1,
        }
    }
}

/// What an endpoint compares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EndpointKind {
    /// A primary output port.
    Output,
    /// The `next_state` of a flip-flop.
    NextState,
    /// The `clocked_on` of a flip-flop.
    ClockedOn,
    /// The `data_in` of a latch.
    DataIn,
    /// The `enable` of a latch.
    Enable,
    /// The `clear` of a flip-flop or a latch.
    Clear,
    /// The `preset` of a flip-flop or a latch.
    Preset,
    /// An input pin of a black box instance. `name` is the instance and
    /// the pin, joined with a dot: `u.A`.
    BlackBoxInput,
}

/// A compared function: a primary output, or one expression of a state
/// element.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Endpoint {
    pub kind: EndpointKind,
    /// The port name of an output, and the state element name otherwise.
    pub name: String,
}

/// An assignment under which the two sides give one endpoint different
/// values. Every value is a sized binary constant, most significant bit
/// first.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Witness {
    pub endpoint: Endpoint,
    /// A value for every primary input, by port name: the held inputs at
    /// their constants, those one netlist has alone included, after the
    /// matched ports.
    pub inputs: BTreeMap<String, String>,
    /// A value for every state element, by state element name in `gold`.
    pub state: BTreeMap<String, String>,
    /// The value of every state element of `gate`, by its name there, when
    /// some pair has two names or is complemented. Empty, and left out of the
    /// JSON, when `state` serves both sides.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub gate_state: BTreeMap<String, String>,
    /// What `gate` is read at, when that is not `endpoint` as it stands: the
    /// paired state element has another name, the clear and preset of a
    /// complemented pair trade places, or the `gate` value is complemented.
    /// Left out of the JSON otherwise. [`Witness::revised_endpoint`] reads
    /// it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gate_endpoint: Option<GateEndpoint>,
    /// A value for every output pin of every black box instance, by
    /// `instance.pin`: what the black boxes must give for the two sides to
    /// take these values. Empty, and left out of the JSON, without black
    /// boxes.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub black_boxes: BTreeMap<String, String>,
    /// The value of the endpoint in the reference netlist.
    pub gold: String,
    /// The value of the endpoint in the netlist under test.
    pub gate: String,
}

/// Why two netlists could not be compared.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DiagnosticKind {
    /// The module to compare is missing, or the design does not single one
    /// out. `name` is the requested or the candidate module.
    TopModule,
    /// An input port that the other side lacks.
    UnmatchedInput,
    /// An output port that the other side lacks.
    UnmatchedOutput,
    /// A port whose two sides differ in width.
    PortWidth,
    /// A state element that the other side lacks.
    UnmatchedState,
    /// A state element that shares an output net name with state elements of
    /// the other side but has no one partner among them. `name` is the state
    /// element, and `detail` lists the candidates. Only [`crate::lec`]
    /// reports it.
    AmbiguousMatch,
    /// A state element that is a flip-flop on one side and a latch on the
    /// other.
    StateKind,
    /// An instance whose cell the library does not hold. `name` is the
    /// instance. An instance of a module of the design is never one: it is
    /// expanded before the cells are bound.
    UnresolvedCell,
    /// A module instantiated within itself, directly or through other
    /// modules. `name` is the instance path at which the module is met
    /// again. Only a design with a hierarchy gives it.
    RecursiveModule,
    /// A bind names a missing checker or a target outside the selected hierarchy.
    BindTarget,
    /// A checker port expression cannot be read in the target scope, or a
    /// checker output would drive the target.
    BindConnection,
    /// A connection to a port that a module of the design lacks, or more
    /// connections by position than the module has ports. `name` is the
    /// instance path.
    UnknownPort,
    /// A connection to a port of a module of the design that is wider or
    /// narrower than the port. `name` is the instance path.
    ConnectionWidth,
    /// Two nets or instances with one name once the hierarchy is expanded:
    /// the path joined with a dot is the name, and an escaped instance
    /// `\a.b ` beside an instance `b` in an instance `a` gives two.
    /// `name` is that name.
    AmbiguousName,
    /// An expansion of the hierarchy past one of its bounds on bits, objects
    /// or depth. `name` is the instance path at which it passed the bound.
    HierarchyBound,
    /// An instance that the library model cannot give a function. `name` is
    /// the instance.
    UnsupportedCell,
    /// A net bit with more than one driver.
    MultipleDrivers,
    /// A net bit that a compared cone reads and nothing drives.
    UndrivenNet,
    /// A net bit on a cycle that no state element cuts.
    CombinationalLoop,
    /// A latch lacks data or enable, or its enable cannot be bound to the
    /// comparison clock. `name` identifies the state element.
    Latch,
    /// A flip-flop whose clock is neither a primary input, directly or
    /// through inverters, nor a recognised clock gate: an enable that no
    /// latch holds, a gate of the wrong function, divided or tied to a
    /// constant. `name` is the state element. Only [`crate::seq`] reports
    /// it.
    GatedClock,
    /// A latch used in a clock gate violates the gate pattern, for example
    /// through asynchronous controls, the wrong transparent level, or an
    /// additional data reader. `name` identifies the latch.
    ClockGate,
    /// Flip-flops clocked by different ports or on different edges. `name` is
    /// a flip-flop whose clock differs from the first. Only [`crate::seq`]
    /// reports it.
    MultipleClocks,
    /// A clock port that the function of an output or of a state element
    /// also reads as data. `name` is that output or state element. Only
    /// [`crate::seq`] reports it.
    ClockAsData,
    /// The reset input is not a one-bit input port of both netlists. `name`
    /// is the port. Only [`crate::seq`] reports it.
    ResetPort,
    /// An input that cannot be held at its constant: no netlist has an
    /// input port of that name, the bit or the value does not fit the port,
    /// a bit is held twice, or it is the reset or the clock port. `name` is
    /// the input, with its bit in brackets. Reported by [`crate::lec`] and
    /// [`crate::seq`].
    HeldInput,
    /// An ignored port that no netlist has, that is ignored twice, or that
    /// is held as well. `name` is the port. Reported by [`crate::lec`] and
    /// [`crate::seq`].
    IgnoredPort,
    /// A black box the comparison cannot make: a declared cell or module no
    /// netlist instantiates, one declared twice, an instance the other
    /// netlist lacks, an instance of another cell under the same name, or
    /// pins that differ in name, direction or width. `name` is the cell,
    /// module or instance. Reported by [`crate::lec`] and [`crate::seq`].
    BlackBox,
    /// A flip-flop whose clear and preset can be active together. `name` is
    /// the state element. Only [`crate::seq`] reports it.
    ClearAndPreset,
    /// A refutation that was to certify an `Equivalent` verdict does not
    /// follow by unit propagation. `name` is empty and `detail` says which
    /// proof fails, and at which step. Only [`certify`] and
    /// [`crate::seq::induction`] report it.
    CertificateRejected,
    /// A condition that names no bit of the module: the net does not exist,
    /// or the bit is outside it or not given for a bus. `name` is the net or
    /// net bit asked for. Only [`crate::seq::safety`] reports it.
    Condition,
    /// A property that cannot be read against the netlist: a name that is
    /// no net of the module, a select on a scalar, outside a net or against
    /// its direction. `name` is the label
    /// of the property, or `line N` at its line. Only
    /// [`crate::sva::bounded`] reports it.
    Property,
    /// A property with a different clock or edge from the netlist, or from
    /// the first item for a combinational netlist. Also covers an unsupported
    /// sampling clock declared on a combinational netlist. `name` is the
    /// clock the property names. Only [`crate::sva::bounded`] reports it.
    PropertyClock,
    /// Matching a property with a range without an upper bound takes more
    /// steps than the check allows. `name` is the property. Only
    /// [`crate::sva::bounded`] reports it.
    OpenRangeLimit,
}

/// One reason, with the name it is about.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Diagnostic {
    pub kind: DiagnosticKind,
    /// The side the name belongs to, or `None` when both sides hold it or
    /// there is only one netlist, as for [`crate::seq::safety`].
    pub side: Option<Side>,
    /// The module, port, state element, instance or net bit.
    pub name: String,
    pub detail: String,
}

impl Diagnostic {
    pub(crate) fn new(
        kind: DiagnosticKind,
        side: Option<Side>,
        name: impl Into<String>,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            kind,
            side,
            name: name.into(),
            detail: detail.into(),
        }
    }

    /// Sorts `diagnostics`, drops repeats and cuts the list at `limit`.
    /// Returns the number there were before the cut.
    pub(crate) fn bound(diagnostics: &mut Vec<Self>, limit: usize) -> usize {
        diagnostics.sort();
        diagnostics.dedup();
        let total = diagnostics.len();
        diagnostics.truncate(limit);
        total
    }
}

/// The endpoint of `gate` behind the `gate` value of a [`Witness`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateEndpoint {
    /// The expression of `gate` that was read.
    pub kind: EndpointKind,
    /// The state element of `gate` that was read, by its name there.
    pub name: String,
    /// Whether the witness's `gate` value is the complement of the value
    /// that expression takes, to put it in the polarity of `gold`.
    pub complemented: bool,
}

impl Witness {
    /// The value of every state element of `gate`, by its name there.
    pub fn revised_state(&self) -> &BTreeMap<String, String> {
        if self.gate_state.is_empty() {
            &self.state
        } else {
            &self.gate_state
        }
    }

    /// The endpoint of `gate` behind the `gate` value, and whether that
    /// value is the complement of what the endpoint takes. It is given for
    /// every witness, whatever [`Limits::registers`] leaves out of the list
    /// of pairs.
    pub fn revised_endpoint(&self) -> (Endpoint, bool) {
        match &self.gate_endpoint {
            None => (self.endpoint.clone(), false),
            Some(gate) => (
                Endpoint {
                    kind: gate.kind,
                    name: gate.name.clone(),
                },
                gate.complemented,
            ),
        }
    }
}

/// How a state element of `gate` was paired with one of `gold`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MatchedBy {
    /// The two have one instance name.
    InstanceName,
    /// The two drive a net of one name.
    NetName,
}

/// One state element of each side, compared as one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegisterPair {
    /// The state element of the reference netlist.
    pub gold: String,
    /// The state element of the netlist under test.
    pub gate: String,
    pub matched_by: MatchedBy,
    /// The net name the two share, for [`MatchedBy::NetName`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub net: Option<String>,
    /// Whether the state of `gate` is the complement of that of `gold`.
    pub complemented: bool,
}

/// The pairing a verdict depends on, listed up to [`Limits::registers`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Registers {
    /// The number of pairs.
    pub total: usize,
    /// The number of pairs matched by net name.
    pub by_net_name: usize,
    /// The number of complemented pairs.
    pub complemented: usize,
    /// Whether `pairs` leaves out some of them.
    pub truncated: bool,
    /// The first pairs in the order of their `gold` names.
    pub pairs: Vec<RegisterPair>,
}

impl Registers {
    /// Whether there is no state element to pair.
    pub fn is_empty(&self) -> bool {
        self.total == 0
    }

    fn bounded(pairs: &[RegisterPair], limit: usize) -> Self {
        Self {
            total: pairs.len(),
            by_net_name: pairs
                .iter()
                .filter(|pair| pair.matched_by == MatchedBy::NetName)
                .count(),
            complemented: pairs.iter().filter(|pair| pair.complemented).count(),
            truncated: pairs.len() > limit,
            pairs: pairs.iter().take(limit).cloned().collect(),
        }
    }
}

/// The outcome of [`check`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// Every endpoint was proved equal, under the constraints the report
    /// names: for every assignment to the inputs not held and to the state
    /// elements.
    Equivalent {
        /// The number of endpoints compared.
        endpoints: usize,
        /// The pairing of the state elements. Left out of the JSON when
        /// there are none.
        #[serde(default, skip_serializing_if = "Registers::is_empty")]
        registers: Box<Registers>,
        /// The inputs held and the ports ignored. Empty, and left out of
        /// the JSON, when there are none.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
    },
    /// At least one endpoint differs, under the constraints the report names.
    NonEquivalent {
        /// The number of endpoints compared.
        endpoints: usize,
        /// The number of endpoints that differ.
        differing: usize,
        /// Whether `witnesses` leaves out some differing endpoints.
        truncated: bool,
        /// One witness for each of the first differing endpoints, outputs
        /// in port order before state elements in name order. A held input
        /// has its constant in every one of them.
        witnesses: Vec<Witness>,
        /// The pairing of the state elements. Left out of the JSON when
        /// there are none.
        #[serde(default, skip_serializing_if = "Registers::is_empty")]
        registers: Box<Registers>,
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
        /// The limit that stopped the comparison and how far it got. `None`,
        /// and left out of the JSON, when no limit did.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
        /// The inputs held and the ports ignored, under which the progress
        /// in `limit` was made. Empty, and left out of the JSON, when there
        /// are none or no limit stopped the run.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
    },
}

/// How far a comparison got when a limit stopped it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stopped {
    /// The limit that was hit.
    pub hit: Limit,
    /// What the comparison was doing.
    pub phase: Phase,
    /// The number of endpoints compared, 0 while they are not known.
    pub endpoints: usize,
    /// How many of them are settled: proved equal, or shown to differ. In
    /// the certificate phase all are, and none is certified.
    pub decided: usize,
    /// How many of the settled endpoints differ.
    pub differing: usize,
}

impl Report {
    /// The `Unknown` report of a comparison a limit stopped.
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

/// Compares `gold` with `gate` at every matched key point using
/// [`check_with`] under `limits` and otherwise the default [`Options`].
pub fn check(gold: &Netlist<'_>, gate: &Netlist<'_>, limits: &Limits) -> Report {
    let options = Options {
        limits: *limits,
        ..Options::default()
    };
    check_with(gold, gate, &options)
}

/// Compares `gold` with `gate` at every matched key point.
pub fn check_with(gold: &Netlist<'_>, gate: &Netlist<'_>, options: &Options) -> Report {
    compare(
        gold,
        gate,
        options,
        &options.budget.cloned().unwrap_or_default(),
    )
}

fn compare(gold: &Netlist<'_>, gate: &Netlist<'_>, options: &Options, budget: &Budget) -> Report {
    let limits = &options.limits;
    let mut diagnostics = Vec::new();
    let given = Constraints::given(options.held, options.ignored, options.black_boxes);
    let publish = |limit| {
        budget.publish(Snapshot::Comb(Report::stopped(limit, given.clone())));
    };
    publish(Stopped {
        hit: Limit::Conflicts,
        phase: Phase::Build,
        endpoints: 0,
        decided: 0,
        differing: 0,
    });
    match Product::build(gold, gate, options, &mut diagnostics) {
        Some(product) if product.probes.iter().all(|probe| probe.gold == probe.gate) => {
            Report::Equivalent {
                endpoints: product.probes.len(),
                registers: Box::new(Registers::bounded(&product.pairs, limits.registers)),
                constraints: product.constraints.given.clone(),
            }
        }
        Some(mut product) => {
            if let Some(seed) = options.sweep {
                // What structural hashing alone settles, before any query.
                let stopped = Stopped {
                    hit: Limit::Conflicts,
                    phase: Phase::Sweep,
                    endpoints: product.probes.len(),
                    decided: product.probes.iter().filter(|p| p.gold == p.gate).count(),
                    differing: 0,
                };
                publish(stopped);
                if !product.sweep(seed, budget) {
                    return Report::stopped(stopped, given);
                }
            }
            match product.decide(limits, None, Phase::Solve, budget) {
                Ok((report, _)) => report,
                Err(stopped) => Report::stopped(stopped, given),
            }
        }
        None => no_verdict(diagnostics, limits),
    }
}

/// The simulation seed of the sweeping queries of a certificate. It is fixed,
/// so that a certificate does not depend on [`Options::sweep`].
const CERTIFICATE_SEED: u64 = 0;

/// Compares `gold` with `gate` as [`check_with`] does under `options`, and
/// returns the [`Certificate`] of an `Equivalent` verdict.
///
/// A pair that differs, or that cannot be compared, gives `Err` with the
/// report [`check_with`] gives, unchanged. Otherwise the miter of the graph
/// as it was lowered, before sweeping, is solved once more with every lemma
/// kept, the sweeping pass's queries first, and the certificate is assembled
/// from that solve. It is checked
/// with [`rup::check`] before it is returned, and one that fails is `Err`
/// with a [`Report::Unknown`] report whose one diagnostic is a
/// [`DiagnosticKind::CertificateRejected`]: an error, not a verdict.
// The report is the caller's, by value, and its `Unknown` variant carries
// the constraints of the run; moving it is the point of the return.
#[allow(clippy::result_large_err)]
pub fn certify(
    gold: &Netlist<'_>,
    gate: &Netlist<'_>,
    options: &Options,
) -> Result<Certificate, Report> {
    let budget = options.budget.cloned().unwrap_or_default();
    let report = compare(gold, gate, options, &budget);
    if !matches!(report, Report::Equivalent { .. }) {
        return Err(report);
    }
    // The product gave a verdict above, so it builds again without one of
    // its own to report.
    let mut diagnostics = Vec::new();
    let product = Product::build(gold, gate, options, &mut diagnostics)
        .expect("a product that gave a verdict builds again");
    let mut proof = Proof::new();
    // The verdict is known and not yet certified.
    let endpoints = product.probes.len();
    let given = Constraints::given(options.held, options.ignored, options.black_boxes);
    budget.publish(Snapshot::Comb(Report::stopped(
        Stopped {
            hit: Limit::Conflicts,
            phase: Phase::Certificate,
            endpoints,
            decided: endpoints,
            differing: 0,
        },
        given.clone(),
    )));
    let (report, miter) = product
        .decide(
            &options.limits,
            Some(&mut proof),
            Phase::Certificate,
            &budget,
        )
        .map_err(|stopped| {
            let limit = Stopped {
                decided: endpoints,
                differing: 0,
                ..stopped
            };
            Report::stopped(limit, given)
        })?;
    let Report::Equivalent { endpoints, .. } = report else {
        return Err(report);
    };
    checked(
        Certificate::solved(miter, proof, endpoints, options.limits.registers),
        &options.limits,
    )
}

/// `certificate` once [`rup::check`] accepts it, and otherwise the report
/// that says the checker rejected it.
#[allow(clippy::result_large_err)]
fn checked(certificate: Certificate, limits: &Limits) -> Result<Certificate, Report> {
    match rup::check(&certificate.cnf, &certificate.proof) {
        Ok(()) => Ok(certificate),
        Err(rejection) => Err(no_verdict(
            vec![Diagnostic::new(
                DiagnosticKind::CertificateRejected,
                None,
                "",
                format!("the proof checker rejected the certificate: {rejection}"),
            )],
            limits,
        )),
    }
}

/// The report of a comparison that could not be made: its diagnostics,
/// sorted, without repeats and cut at the limit.
fn no_verdict(mut diagnostics: Vec<Diagnostic>, limits: &Limits) -> Report {
    let total = Diagnostic::bound(&mut diagnostics, limits.diagnostics);
    Report::Unknown {
        total,
        truncated: total > diagnostics.len(),
        diagnostics,
        limit: None,
        constraints: Constraints::default(),
    }
}

/// What a [`Certificate`] rests on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Basis {
    /// Structural hashing gave both sides one literal at every compared
    /// bit. The formula holds the constant and the clause that says some bit
    /// differs, and the proof has no lemma of the solver.
    StructuralHashing,
    /// The solver refuted the miter. Every lemma of the proof follows by unit
    /// propagation from the formula and the lemmas before it.
    Solver,
}

/// The proof of an `Equivalent` verdict: a formula with no model, and a
/// refutation of it that [`rup::check`] accepted before the certificate was
/// returned.
///
/// The formula is the miter of the two netlists as they were lowered, before
/// any sweeping. Its clauses define every gate under the compared bits, and
/// its last clause says that at least one compared bit differs. The
/// refutation is in DRAT. [`Certificate::to_json`] maps the variables to the
/// ports and state elements they stand for. Equal netlists give equal text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    basis: Basis,
    endpoints: usize,
    cnf: Cnf,
    proof: Proof,
    stats: sat::Stats,
    registers: Registers,
    map: Map,
}

impl Certificate {
    /// What the certificate rests on.
    pub fn basis(&self) -> Basis {
        self.basis
    }

    /// The number of endpoints compared.
    pub fn endpoints(&self) -> usize {
        self.endpoints
    }

    /// The inputs held and the ports ignored, as they were given. Empty
    /// for an unconstrained comparison.
    pub fn constraints(&self) -> &Constraints {
        &self.map.constraints
    }

    /// The pairing of the state elements, as a [`Report`] lists it. The map
    /// of [`Certificate::to_json`] holds every pair.
    pub fn registers(&self) -> &Registers {
        &self.registers
    }

    /// The formula, whose last clause is the miter.
    pub fn cnf(&self) -> &Cnf {
        &self.cnf
    }

    /// The refutation. Its last lemma is empty, and no lemma follows it.
    pub fn proof(&self) -> &Proof {
        &self.proof
    }

    /// The search counts of the solver that refuted the formula: the
    /// conflicts, decisions and propagations of the queries on the miter
    /// before the sweep. All zero for [`Basis::StructuralHashing`], which
    /// asked the solver nothing.
    pub fn stats(&self) -> sat::Stats {
        self.stats
    }

    /// The formula in DIMACS.
    pub fn dimacs(&self) -> String {
        text(|out| self.cnf.write_dimacs(out))
    }

    /// The refutation in text DRAT.
    pub fn drat(&self) -> String {
        text(|out| self.proof.write_drat(out))
    }

    /// The certificate as compact JSON: its verdict, its basis, the sizes of
    /// the formula and the proof, and the map of its variables. `inputs`
    /// lists the input ports in port order, each with the variable of its
    /// bits, most significant first, or `null` for a bit the formula does not
    /// hold: a held bit. A port one netlist has alone, held or ignored, is
    /// listed after the matched ones as `gold.x` or `gate.x`. `states` lists
    /// the state elements by their `gold` name with their variable, the
    /// `gate` element paired with each, how it was matched and whether it is
    /// complemented: every pair the verdict depends on. `compared` lists the
    /// endpoints in the order they were compared, each with the literal of
    /// the last clause that says its bit differs, by bit from the least
    /// significant end; a bit whose two sides are one literal has none.
    /// `black_boxes` lists the black boxes by instance, in name order,
    /// each with the cell it instantiates and, per output pin, the
    /// variables of its bits: free variables that the two sides share, in
    /// the order of the pins and of their bits. `constraints` names the
    /// inputs held, the ports ignored and the black boxes declared, and is
    /// left out when there are none.
    pub fn to_json(&self) -> String {
        serde_json::to_string(&self.map).expect("a certificate always serializes")
    }

    /// The certificate of a miter that [`Product::decide`] found
    /// unsatisfiable, with the proof it recorded.
    fn solved(miter: Formula<'_>, proof: Proof, endpoints: usize, listed: usize) -> Self {
        let disjuncts: Vec<sat::Lit> = miter
            .differs
            .iter()
            .flatten()
            .map(|&(_, disjunct)| disjunct)
            .collect();
        let (basis, cnf, proof) = if disjuncts.is_empty() {
            // No compared bit has two sides. The miter is the constant 0,
            // and the clause that says some bit differs is that constant.
            let mut cnf = Cnf::new();
            let mut encoder = Encoder::new();
            let zero = encoder.encode(&miter.aig, Lit::ZERO, &mut cnf);
            cnf.add_clause(&[zero]);
            let mut proof = Proof::new();
            proof.add(&[!zero]);
            proof.add(&[]);
            (Basis::StructuralHashing, cnf, proof)
        } else {
            let mut cnf = miter.cnf;
            // One clause for the miter, each disjunct once.
            let mut clause = disjuncts.clone();
            let mut seen = HashSet::new();
            clause.retain(|lit| seen.insert(*lit));
            cnf.add_clause(&clause);
            (Basis::Solver, cnf, refutation(&proof))
        };
        let variable = |aig_lit: Lit| {
            miter
                .encoder
                .lit(aig_lit)
                .map(|lit| lit.to_dimacs() as usize)
        };
        let inputs = miter
            .inputs
            .iter()
            .map(|(name, word)| Port {
                name: (*name).to_owned(),
                variables: word.iter().map(|&lit| variable(lit)).collect(),
            })
            .chain(miter.solo.iter().map(|solo| Port {
                name: solo_name(solo.side, solo.net.name()),
                variables: solo.lits.iter().map(|&lit| variable(lit)).collect(),
            }))
            .collect();
        let map = Map {
            verdict: "equivalent",
            basis,
            endpoints,
            variables: cnf.num_vars(),
            clauses: cnf.clauses().len(),
            steps: proof.steps().len(),
            inputs,
            states: miter
                .states
                .iter()
                .zip(&miter.pairs)
                .map(|((name, lit), pair)| Element {
                    name: name.clone(),
                    variable: variable(*lit),
                    gate: pair.gate.clone(),
                    matched_by: pair.matched_by,
                    net: pair.net.clone(),
                    complemented: pair.complemented,
                })
                .collect(),
            compared: miter
                .probes
                .iter()
                .zip(&miter.differs)
                .map(|(probe, differs)| Compared {
                    kind: probe.endpoint.kind,
                    name: probe.endpoint.name.clone(),
                    bits: probe.gold.len(),
                    differs: differs
                        .iter()
                        .map(|&(bit, lit)| DifferingBit {
                            bit,
                            literal: lit.to_dimacs(),
                        })
                        .collect(),
                })
                .collect(),
            black_boxes: miter
                .black_boxes
                .iter()
                .map(|(pins, word)| {
                    let mut word: &[Lit] = word;
                    let outputs = pins
                        .outputs
                        .iter()
                        .map(|&(pin, width)| {
                            let (bits, rest) = word.split_at(width);
                            word = rest;
                            PinMap {
                                pin: pin.to_owned(),
                                variables: bits.iter().map(|&lit| variable(lit)).collect(),
                            }
                        })
                        .collect();
                    BlackBoxMap {
                        name: pins.name.clone(),
                        cell: pins.cell.to_owned(),
                        outputs,
                    }
                })
                .collect(),
            constraints: miter.constraints.given,
        };
        Self {
            basis,
            endpoints,
            cnf,
            proof,
            stats: miter.stats,
            registers: Registers::bounded(&miter.pairs, listed),
            map,
        }
    }
}

/// `proof` up to and including its first empty lemma. Nothing after that
/// lemma is read, and a solver that contradicts itself at level zero emits
/// the empty clause again for every later query.
pub(crate) fn refutation(proof: &Proof) -> Proof {
    let mut refutation = Proof::new();
    for step in proof.steps() {
        match step {
            ProofStep::Add(lemma) => {
                refutation.add(lemma);
                if lemma.is_empty() {
                    break;
                }
            }
            ProofStep::Delete(clause) => refutation.delete(clause),
        }
    }
    refutation
}

pub(crate) fn text(write: impl FnOnce(&mut Vec<u8>) -> std::io::Result<()>) -> String {
    let mut bytes = Vec::new();
    write(&mut bytes).expect("writing into a Vec cannot fail");
    String::from_utf8(bytes).expect("DIMACS and DRAT are ASCII")
}

// The JSON map of a certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Map {
    verdict: &'static str,
    basis: Basis,
    endpoints: usize,
    variables: usize,
    clauses: usize,
    steps: usize,
    inputs: Vec<Port>,
    states: Vec<Element>,
    compared: Vec<Compared>,
    /// The black boxes, left out when there are none.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    black_boxes: Vec<BlackBoxMap>,
    /// The inputs held, the ports ignored and the black boxes declared,
    /// left out when there are none.
    #[serde(skip_serializing_if = "Constraints::is_empty")]
    constraints: Constraints,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Port {
    name: String,
    // Most significant bit first, as the port declares its bits.
    variables: Vec<Option<usize>>,
}

/// A black box of the map: its instance, its cell, and per output pin the
/// variables of its bits, most significant bit first.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct BlackBoxMap {
    name: String,
    cell: String,
    outputs: Vec<PinMap>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct PinMap {
    pin: String,
    variables: Vec<Option<usize>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Element {
    name: String,
    variable: Option<usize>,
    gate: String,
    matched_by: MatchedBy,
    #[serde(skip_serializing_if = "Option::is_none")]
    net: Option<String>,
    complemented: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Compared {
    kind: EndpointKind,
    name: String,
    bits: usize,
    differs: Vec<DifferingBit>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct DifferingBit {
    bit: usize,
    // Signed DIMACS: the literal of the last clause for this bit.
    literal: i32,
}

/// The two sides of one endpoint in the shared graph, most significant bit
/// first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Probe {
    pub endpoint: Endpoint,
    pub gold: Vec<Lit>,
    pub gate: Vec<Lit>,
}

/// Both netlists lowered into one structurally hashed [`Aig`] over shared
/// primary inputs and state key points.
#[derive(Debug)]
pub struct Miter<'a> {
    aig: Aig,
    inputs: Vec<(&'a str, Vec<Lit>)>,
    states: Vec<(String, Lit)>,
    probes: Vec<Probe>,
}

impl<'a> Miter<'a> {
    /// Matches the key points of `gold` and `gate` and lowers every compared
    /// cone into one structurally hashed [`Aig`]. Returns sorted, deduplicated
    /// diagnostics when the two sides cannot be compared.
    pub fn build(gold: &Netlist<'a>, gate: &Netlist<'a>) -> Result<Self, Vec<Diagnostic>> {
        let mut diagnostics = Vec::new();
        match Product::build(gold, gate, &Options::default(), &mut diagnostics) {
            Some(product) => Ok(Self {
                aig: product.aig,
                inputs: product.inputs,
                states: product.states,
                probes: product.probes,
            }),
            None => {
                diagnostics.sort();
                diagnostics.dedup();
                Err(diagnostics)
            }
        }
    }

    /// The lowered, structurally hashed graph shared by both sides.
    pub fn aig(&self) -> &Aig {
        &self.aig
    }

    /// Matched primary input ports and their shared input literals, most
    /// significant bit first.
    pub fn inputs(&self) -> &[(&'a str, Vec<Lit>)] {
        &self.inputs
    }

    /// Matched sequential state key points, by their `gold` names, and their
    /// shared pseudo-input literals, matched as the default [`Options`]
    /// match them.
    pub fn states(&self) -> &[(String, Lit)] {
        &self.states
    }

    /// Every compared primary output and state-element control endpoint.
    pub fn probes(&self) -> &[Probe] {
        &self.probes
    }
}

/// An input port that is matched by nothing: one netlist has it alone and
/// holds it at a constant, or it is ignored and each side that has it reads
/// a variable of its own.
#[derive(Debug)]
pub(crate) struct Solo<'a> {
    /// The side whose netlist has the port.
    pub(crate) side: Side,
    /// The port.
    pub(crate) net: &'a Net,
    /// Its literals: a constant per held bit, or a variable per bit of an
    /// ignored port, most significant bit first.
    pub(crate) lits: Vec<Lit>,
}

/// Both sides in one graph: the shared variables by name, most significant
/// bit first, and the endpoints to compare over them.
struct Product<'a> {
    aig: Aig,
    inputs: Vec<(&'a str, Vec<Lit>)>,
    solo: Vec<Solo<'a>>,
    states: Vec<(String, Lit)>,
    /// The pairing, in the order of `states`.
    pairs: Vec<RegisterPair>,
    probes: Vec<Probe>,
    constraints: Resolved<'a>,
    /// The black boxes, by instance in name order, and the word of shared
    /// output literals of each, over its output pins in name order.
    black_boxes: Vec<(BlackBoxPins<'a>, Vec<Lit>)>,
}

/// The input, state and black box values of one satisfying assignment.
struct Assignment {
    inputs: BTreeMap<String, String>,
    state: BTreeMap<String, String>,
    gate_state: BTreeMap<String, String>,
    black_boxes: BTreeMap<String, String>,
}

/// A difference found at one endpoint.
struct Difference {
    assignment: Rc<Assignment>,
    gold: String,
    gate: String,
}

impl<'a> Product<'a> {
    /// Matches the key points of the two sides and lowers every endpoint,
    /// under the inputs held and the ports ignored of `options`
    /// ([`resolve`]).
    /// `None` leaves at least one diagnostic.
    fn build(
        gold: &Netlist<'a>,
        gate: &Netlist<'a>,
        options: &Options,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let (held, ignored, black_boxes) = (options.held, options.ignored, options.black_boxes);
        // Read both sides before giving up, so that one report names the
        // problems of either.
        let gold = Lowering::new(
            gold,
            Side::Gold,
            Hierarchy::Netlist(black_boxes),
            diagnostics,
        );
        let gate = Lowering::new(
            gate,
            Side::Gate,
            Hierarchy::Netlist(black_boxes),
            diagnostics,
        );
        let (mut gold, mut gate) = (gold?, gate?);
        let (gold_module, gate_module) = (gold.module, gate.module);

        // A hold or an ignore that cannot be applied is the whole report:
        // the ports it names are then not matched, and to report them
        // would hide the reason.
        let constraints = resolve(
            held,
            ignored,
            black_boxes,
            gold_module,
            gate_module,
            None,
            diagnostics,
        )?;
        match_black_boxes(black_boxes, &gold, &gate, diagnostics)?;
        let mut solo = Vec::new();
        let inputs = match_ports(
            DiagnosticKind::UnmatchedInput,
            gold_module.inputs(),
            gate_module.inputs(),
            &constraints,
            diagnostics,
            &mut solo,
        );
        let outputs = match_ports(
            DiagnosticKind::UnmatchedOutput,
            gold_module.outputs(),
            gate_module.outputs(),
            &constraints,
            diagnostics,
            &mut Vec::new(),
        );
        let states = match_states(&gold, &gate, options.match_nets, diagnostics);
        if !diagnostics.is_empty() {
            return None;
        }

        // One variable per matched input bit and per matched state element,
        // and the constant of every held bit.
        let mut aig = Aig::new();
        let mut input_words: Vec<(&'a str, Vec<Lit>)> = Vec::new();
        for (gold_net, gate_net) in &inputs {
            let mut word = Vec::new();
            for (position, (gold_bit, gate_bit)) in gold_net.bits().zip(gate_net.bits()).enumerate()
            {
                let lit = constraints
                    .constant(gold_net.name(), position)
                    .map_or_else(|| aig.new_input(), literal);
                gold.values[gold_bit.index() as usize] = Some(lit);
                gate.values[gate_bit.index() as usize] = Some(lit);
                word.push(lit);
            }
            input_words.push((gold_net.name(), word));
        }
        // A held input one side has alone is a constant there, and an
        // ignored input a variable of that side's own.
        for solo in &mut solo {
            let lowering = match solo.side {
                Side::Gold => &mut gold,
                Side::Gate => &mut gate,
            };
            for (position, bit) in solo.net.bits().enumerate() {
                let lit = if constraints.is_ignored(solo.net.name()) {
                    aig.new_input()
                } else {
                    literal(
                        constraints
                            .constant(solo.net.name(), position)
                            .expect("an input one side has alone is held at every bit, or ignored"),
                    )
                };
                lowering.values[bit.index() as usize] = Some(lit);
                solo.lits.push(lit);
            }
        }
        let mut state_words = Vec::new();
        let mut pairs = Vec::new();
        for matched in &states {
            let lit = aig.new_input();
            gold.state_lits[matched.gold] = lit;
            gate.state_lits[matched.gate] = if matched.complemented { !lit } else { lit };
            let name = &gold.states[matched.gold].name;
            state_words.push((name.clone(), lit));
            pairs.push(RegisterPair {
                gold: name.clone(),
                gate: gate.states[matched.gate].name.clone(),
                matched_by: matched.by,
                net: matched.net.clone(),
                complemented: matched.complemented,
            });
        }

        // One variable per output bit of each black box, shared by the two
        // sides, and one endpoint per input pin: what the two sides put on
        // it is compared like an output.
        let mut black_box_words = Vec::new();
        for (index, gold_box) in gold.black_boxes.iter().enumerate() {
            let word: Vec<Lit> = (0..gold_box.outputs).map(|_| aig.new_input()).collect();
            gold.black_box_lits[index] = word.clone();
            gate.black_box_lits[index] = word.clone();
            black_box_words.push(word);
        }
        let mut probes = Vec::new();
        // The input pins of each black box, with what each side ties them
        // to: the matching found the pins the same on both sides.
        let inputs: Vec<(String, Vec<Signal>, Vec<Signal>)> = gold
            .black_boxes
            .iter()
            .zip(&gate.black_boxes)
            .flat_map(|(gold_box, gate_box)| {
                gold_box.inputs.iter().zip(&gate_box.inputs).map(
                    move |((pin, gold_bits), (_, gate_bits))| {
                        (
                            BlackBoxInstance::endpoint(&gold_box.name, pin),
                            gold_bits.clone(),
                            gate_bits.clone(),
                        )
                    },
                )
            })
            .collect();
        for (name, gold_bits, gate_bits) in inputs {
            probes.push(Probe {
                endpoint: Endpoint {
                    kind: EndpointKind::BlackBoxInput,
                    name,
                },
                gold: gold_bits
                    .into_iter()
                    .map(|signal| gold.lower_signal(&mut aig, diagnostics, signal))
                    .collect(),
                gate: gate_bits
                    .into_iter()
                    .map(|signal| gate.lower_signal(&mut aig, diagnostics, signal))
                    .collect(),
            });
        }
        for (gold_net, gate_net) in &outputs {
            probes.push(Probe {
                endpoint: Endpoint {
                    kind: EndpointKind::Output,
                    name: gold_net.name().to_owned(),
                },
                gold: gold.lower_net(&mut aig, diagnostics, gold_net),
                gate: gate.lower_net(&mut aig, diagnostics, gate_net),
            });
        }
        for matched in &states {
            let gold_state = matched.gold;
            let gold_controls = gold.controls(&mut aig, diagnostics, gold_state);
            let mut gate_controls = gate.controls(&mut aig, diagnostics, matched.gate);
            if matched.complemented {
                // The order is that of `controls`: data, clock or enable,
                // clear, preset.
                let [data, _, clear, preset] = &mut gate_controls;
                data.1 = data.1.map(|lit| !lit);
                std::mem::swap(&mut clear.1, &mut preset.1);
            }
            for ((kind, gold_lit), (_, gate_lit)) in gold_controls.into_iter().zip(gate_controls) {
                // A control that neither side has is no endpoint. One that a
                // single side has is compared with the constant 0.
                if gold_lit.is_some() || gate_lit.is_some() {
                    probes.push(Probe {
                        endpoint: Endpoint {
                            kind,
                            name: gold.states[gold_state].name.clone(),
                        },
                        gold: vec![gold_lit.unwrap_or(Lit::ZERO)],
                        gate: vec![gate_lit.unwrap_or(Lit::ZERO)],
                    });
                }
            }
        }
        let pins = gold.black_box_pins();
        debug_assert_eq!(pins.len(), black_box_words.len());
        diagnostics.is_empty().then_some(Self {
            aig,
            inputs: input_words,
            solo,
            states: state_words,
            pairs,
            probes,
            constraints,
            black_boxes: pins.into_iter().zip(black_box_words).collect(),
        })
    }

    /// Replaces the graph by its sweep under `seed`, and the literals of
    /// every key point by their images. Each name stays with its literals.
    /// `false`, and nothing replaced, when `budget` ran out.
    fn sweep(&mut self, seed: u64, budget: &Budget) -> bool {
        #[cfg(test)]
        tests::SWEEP_CALLS.set(tests::SWEEP_CALLS.get() + 1);
        let Some(swept) = sweep::sweep_within(&self.aig, seed, budget) else {
            return false;
        };
        let probes = self.probes.iter_mut();
        let words = probes.flat_map(|probe| [&mut probe.gold, &mut probe.gate]);
        let words = words.chain(self.inputs.iter_mut().map(|(_, word)| word));
        let words = words.chain(self.solo.iter_mut().map(|solo| &mut solo.lits));
        let states = self.states.iter_mut().map(|(_, lit)| lit);
        for lit in words.flatten().chain(states) {
            *lit = swept.image(*lit);
        }
        self.aig = swept.aig;
        true
    }

    /// Queries the miter and reports what it finds. With `proof`, every
    /// clause the solver learns is added to it as it is learned, each failed
    /// query adds the lemma that its disjunct is false, and a miter with no
    /// model ends with the empty clause. The miter is returned with the
    /// report, as the formula it was decided on and with the search counts
    /// of the solver that decided it. With `proof`, the solver first proves
    /// the merges of the sweeping pass in the variables of the miter
    /// ([`sweep::prove`]), so that the queries of the disjuncts can use them.
    /// `Err` when `budget` ran out, with the progress made in `phase`.
    fn decide(
        self,
        limits: &Limits,
        mut proof: Option<&mut Proof>,
        phase: Phase,
        budget: &Budget,
    ) -> Result<(Report, Formula<'a>), Stopped> {
        let Self {
            mut aig,
            inputs: input_words,
            solo,
            states: state_words,
            pairs,
            probes,
            constraints,
            black_boxes,
        } = self;

        // A certificate proves the merges of the graph as it was lowered,
        // without the XORs of the miter.
        let lowered = proof.is_some().then(|| aig.clone());

        // The miter: one XOR per pair of corresponding bits, taken from the
        // least significant end of each endpoint. A pair that structural
        // hashing or sweeping already merged folds to the constant 0 and
        // needs no query.
        let mut cnf = Cnf::new();
        let mut encoder = Encoder::new();
        let mut differs = Vec::with_capacity(probes.len());
        for probe in &probes {
            let mut disjuncts = Vec::new();
            let bits = probe.gold.iter().zip(&probe.gate).rev().enumerate();
            for (bit, (&gold_lit, &gate_lit)) in bits {
                let difference = aig.xor(gold_lit, gate_lit);
                if difference != Lit::ZERO {
                    disjuncts.push((bit, encoder.encode(&aig, difference, &mut cnf)));
                }
            }
            differs.push(disjuncts);
        }

        let mut record = |lemma: &[sat::Lit]| {
            if let Some(proof) = proof.as_deref_mut() {
                proof.add(lemma);
            }
        };
        let mut solver = Solver::from(&cnf);
        let mut differences: Vec<Option<Difference>> = probes.iter().map(|_| None).collect();
        // The endpoints settled so far: those without a query, those an
        // earlier model separated and those queried. Counted as they are
        // settled, so that reporting progress costs no scan of them.
        let mut decided = differs.iter().filter(|bits| bits.is_empty()).count();
        let mut differing = 0;
        let stopped = |decided, differing| Stopped {
            hit: Limit::Conflicts,
            phase,
            endpoints: probes.len(),
            decided,
            differing,
        };
        let open = differs.iter().any(|disjuncts| !disjuncts.is_empty());
        if let Some(lowered) = lowered.filter(|_| open) {
            sweep::prove(
                &lowered,
                CERTIFICATE_SEED,
                &mut encoder,
                &mut cnf,
                &mut solver,
                &mut record,
                budget,
            )
            .ok_or_else(|| stopped(decided, differing))?;
        }
        if phase == Phase::Solve {
            budget.publish(Snapshot::Comb(Report::stopped(
                stopped(decided, differing),
                constraints.given.clone(),
            )));
        }
        for (index, disjuncts) in differs.iter().enumerate() {
            if phase == Phase::Solve {
                budget.amend(|snapshot| {
                    if let Snapshot::Comb(Report::Unknown {
                        limit: Some(limit), ..
                    }) = snapshot
                    {
                        *limit = stopped(decided, differing);
                    }
                });
            }
            for &(_, disjunct) in disjuncts {
                if differences[index].is_some() {
                    break;
                }
                let Some(result) = solver.solve_limited(&[disjunct], budget, &mut record) else {
                    return Err(stopped(decided, differing));
                };
                let SolveResult::Sat(model) = result else {
                    // The formula only defines gates, so it implies the negation
                    // of a disjunct it cannot satisfy.
                    record(&[!disjunct]);
                    solver.add_clause(&[!disjunct]);
                    continue;
                };
                // An input outside every encoded cone is free: take 0.
                let values = aig.evaluate(|input| {
                    encoder
                        .lit(input)
                        .is_some_and(|variable| model.value(variable))
                });
                let assignment = Rc::new(Assignment {
                    inputs: input_words
                        .iter()
                        .map(|(name, word)| ((*name).to_owned(), constant(word, &values)))
                        .chain(solo.iter().map(|solo| {
                            (
                                solo_name(solo.side, solo.net.name()),
                                constant(&solo.lits, &values),
                            )
                        }))
                        .collect(),
                    state: state_words
                        .iter()
                        .map(|(name, lit)| (name.clone(), constant(&[*lit], &values)))
                        .collect(),
                    gate_state: if pairs
                        .iter()
                        .all(|pair| pair.gold == pair.gate && !pair.complemented)
                    {
                        BTreeMap::new()
                    } else {
                        state_words
                            .iter()
                            .zip(&pairs)
                            .map(|((_, lit), pair)| {
                                let lit = if pair.complemented { !*lit } else { *lit };
                                (pair.gate.clone(), constant(&[lit], &values))
                            })
                            .collect()
                    },
                    black_boxes: black_boxes
                        .iter()
                        .flat_map(|(pins, word)| {
                            black_box_values(&pins.name, &pins.outputs, word, &values)
                        })
                        .collect(),
                });
                // One assignment may separate several endpoints: it is a witness
                // for each of them, and none of those needs a query of its own.
                let pairs = probes.iter().zip(&mut differences);
                for ((probe, difference), bits) in pairs.zip(&differs) {
                    let gold = constant(&probe.gold, &values);
                    let gate = constant(&probe.gate, &values);
                    if difference.is_none() && gold != gate {
                        // Only an endpoint not yet settled can be new here.
                        decided += usize::from(!bits.is_empty());
                        differing += 1;
                        *difference = Some(Difference {
                            assignment: Rc::clone(&assignment),
                            gold,
                            gate,
                        });
                    }
                }
                assert!(
                    differences[index].is_some(),
                    "a model of a miter disjunct separates its endpoint"
                );
            }
            // An endpoint every query left equal is settled now.
            decided += usize::from(!disjuncts.is_empty() && differences[index].is_none());
        }

        let endpoints = probes.len();
        let report = if differing == 0 {
            // Every disjunct is false, so the clause of them all is.
            record(&[]);
            Report::Equivalent {
                endpoints,
                registers: Box::new(Registers::bounded(&pairs, limits.registers)),
                constraints: constraints.given.clone(),
            }
        } else {
            let witnesses: Vec<Witness> = probes
                .iter()
                .zip(differences)
                .filter_map(|(probe, difference)| {
                    let difference = difference?;
                    Some(Witness {
                        endpoint: probe.endpoint.clone(),
                        inputs: difference.assignment.inputs.clone(),
                        state: difference.assignment.state.clone(),
                        gate_state: difference.assignment.gate_state.clone(),
                        black_boxes: difference.assignment.black_boxes.clone(),
                        gate_endpoint: gate_endpoint(&pairs, &probe.endpoint),
                        gold: difference.gold,
                        gate: difference.gate,
                    })
                })
                .take(limits.witnesses)
                .collect();
            Report::NonEquivalent {
                endpoints,
                differing,
                truncated: differing > witnesses.len(),
                witnesses,
                registers: Box::new(Registers::bounded(&pairs, limits.registers)),
                constraints: constraints.given.clone(),
            }
        };
        Ok((
            report,
            Formula {
                aig,
                cnf,
                encoder,
                differs,
                inputs: input_words,
                solo,
                states: state_words,
                pairs,
                probes,
                stats: solver.stats(),
                constraints,
                black_boxes,
            },
        ))
    }
}

/// The miter of a product as one formula: the graph it was built from, the
/// clauses that define its gates, the literal of every compared bit that
/// has two sides, least significant bit first within each endpoint, and
/// the search counts of the solver that decided it.
#[derive(Debug)]
struct Formula<'a> {
    aig: Aig,
    cnf: Cnf,
    encoder: Encoder,
    // Per endpoint, the bit and the literal that is true when it differs.
    differs: Vec<Vec<(usize, sat::Lit)>>,
    inputs: Vec<(&'a str, Vec<Lit>)>,
    solo: Vec<Solo<'a>>,
    states: Vec<(String, Lit)>,
    pairs: Vec<RegisterPair>,
    probes: Vec<Probe>,
    stats: sat::Stats,
    /// The constraints the comparison was made under.
    constraints: Resolved<'a>,
    /// The black boxes and their shared output literals, as the product
    /// holds them.
    black_boxes: Vec<(BlackBoxPins<'a>, Vec<Lit>)>,
}

/// The value of each output pin of the black box instance `name` under
/// `values`, by `instance.pin`. `outputs` is the output pins in name order,
/// each with its width, and `word` is the literal of each of their bits, in
/// that order.
pub(crate) fn black_box_values<'p>(
    name: &'p str,
    outputs: &'p [(&str, usize)],
    word: &'p [Lit],
    values: &'p [bool],
) -> impl Iterator<Item = (String, String)> + 'p {
    let mut at = 0;
    outputs.iter().map(move |&(pin, width)| {
        let value = constant(&word[at..at + width], values);
        at += width;
        (BlackBoxInstance::endpoint(name, pin), value)
    })
}

pub(crate) fn literal(value: bool) -> Lit {
    if value {
        Lit::ONE
    } else {
        Lit::ZERO
    }
}

/// The sized binary constant that `word` holds under `values`.
pub(crate) fn constant(word: &[Lit], values: &[bool]) -> String {
    let digits: String = word
        .iter()
        .map(|lit| if lit.eval(values) { '1' } else { '0' })
        .collect();
    format!("{}'b{digits}", word.len())
}

/// The pin's Boolean function, if it can be read in a two-valued cone.
fn pin_function<'a>(
    pin: &'a liberty::Pin,
    name: &str,
    cell: &str,
) -> Result<Option<&'a Expr>, String> {
    if pin.three_state().is_some() {
        Err(format!(
            "pin `{name}` of cell `{cell}` has a `three_state` condition, and high impedance is not modelled"
        ))
    } else if pin.x_function().is_some() {
        Err(format!(
            "pin `{name}` of cell `{cell}` has an `x_function` condition, and an unknown value is not modelled"
        ))
    } else {
        Ok(pin.function())
    }
}

/// The errors of an expansion of the hierarchy as the diagnostics that
/// say why a netlist cannot be compared or checked.
pub(crate) fn flatten_diagnostics(errors: Vec<FlattenError>, side: Side) -> Vec<Diagnostic> {
    errors
        .into_iter()
        .map(|error| {
            let kind = match error.kind {
                FlattenErrorKind::Recursive => DiagnosticKind::RecursiveModule,
                FlattenErrorKind::UnknownPort => DiagnosticKind::UnknownPort,
                FlattenErrorKind::BindTarget => DiagnosticKind::BindTarget,
                FlattenErrorKind::BindConnection => DiagnosticKind::BindConnection,
                FlattenErrorKind::Width => DiagnosticKind::ConnectionWidth,
                FlattenErrorKind::Ambiguous => DiagnosticKind::AmbiguousName,
                FlattenErrorKind::Bound => DiagnosticKind::HierarchyBound,
                FlattenErrorKind::ConstantOutput => DiagnosticKind::UnsupportedCell,
            };
            Diagnostic::new(kind, Some(side), error.name, error.detail)
        })
        .collect()
}

/// The module `netlist` asks to compare.
pub(crate) fn top_module<'a>(
    netlist: &Netlist<'a>,
    side: Side,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<&'a Module> {
    let mut report = |name: &str, detail: String| {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::TopModule,
            Some(side),
            name,
            detail,
        ));
    };
    let modules = netlist.design.modules();
    if let Some(name) = netlist.top {
        let module = netlist.design.module(name);
        if module.is_none() {
            report(name, "the design has no module of this name".to_owned());
        }
        return module;
    }
    let instantiated = |module: &Module| {
        modules.iter().any(|other| {
            other.connections().iter().any(|connection| {
                matches!(
                    connection,
                    Connection::Instance { cell, .. } | Connection::Positional { cell, .. }
                        if cell == module.name()
                )
            })
        })
    };
    let mut roots: Vec<&Module> = modules
        .iter()
        .filter(|module| !instantiated(module))
        .collect();
    // A unique structural root is already determined, including a module
    // erroneously bound inside itself. Expansion can then report the cycle.
    if roots.len() > 1 {
        roots.retain(|module| !netlist.design.bound_checker(module));
    }
    match roots[..] {
        [module] => Some(module),
        [] => {
            report(
                "",
                "the design has no module that no other module instantiates".to_owned(),
            );
            None
        }
        _ => {
            for module in &roots {
                report(
                    module.name(),
                    format!(
                        "one of {} modules that no other module instantiates; name the module to compare",
                        roots.len()
                    ),
                );
            }
            None
        }
    }
}

/// Pairs the ports of one direction by name, and reports those that have no
/// partner of the same width. An ignored port ([`Resolved::is_ignored`]) is
/// left out on both sides, and added to `solo` for each side that has it. An
/// input that one side has alone is no diagnostic when every bit of it is
/// held ([`Resolved::fully_held`]): it is added to `solo` for that side.
/// Anything else on one side alone is reported.
pub(crate) fn match_ports<'a>(
    unmatched: DiagnosticKind,
    gold: impl Iterator<Item = &'a Net>,
    gate: impl Iterator<Item = &'a Net>,
    constraints: &Resolved<'a>,
    diagnostics: &mut Vec<Diagnostic>,
    solo: &mut Vec<Solo<'a>>,
) -> Vec<(&'a Net, &'a Net)> {
    let mut gate: BTreeMap<&str, &Net> = gate.map(|net| (net.name(), net)).collect();
    // A port one side has alone: a held input goes to `solo` for that side,
    // and anything else is reported.
    fn alone<'a>(
        net: &'a Net,
        side: Side,
        unmatched: DiagnosticKind,
        constraints: &Resolved<'a>,
        diagnostics: &mut Vec<Diagnostic>,
        solo: &mut Vec<Solo<'a>>,
    ) {
        if constraints.fully_held(net) {
            solo.push(Solo {
                side,
                net,
                lits: Vec::new(),
            });
        } else {
            diagnostics.push(Diagnostic::new(
                unmatched,
                Some(side),
                net.name(),
                match side {
                    Side::Gold => "the gate netlist has no such port",
                    Side::Gate => "the gold netlist has no such port",
                },
            ));
        }
    }
    let mut pairs = Vec::new();
    for gold_net in gold {
        if constraints.is_ignored(gold_net.name()) {
            solo.push(Solo {
                side: Side::Gold,
                net: gold_net,
                lits: Vec::new(),
            });
            continue;
        }
        let Some(gate_net) = gate.remove(gold_net.name()) else {
            alone(
                gold_net,
                Side::Gold,
                unmatched,
                constraints,
                diagnostics,
                solo,
            );
            continue;
        };
        if gold_net.width() == gate_net.width() {
            pairs.push((gold_net, gate_net));
        } else {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::PortWidth,
                None,
                gold_net.name(),
                format!(
                    "gold is {} bits wide and gate is {}",
                    gold_net.width(),
                    gate_net.width()
                ),
            ));
        }
    }
    for gate_net in gate.into_values() {
        if constraints.is_ignored(gate_net.name()) {
            solo.push(Solo {
                side: Side::Gate,
                net: gate_net,
                lits: Vec::new(),
            });
        } else {
            alone(
                gate_net,
                Side::Gate,
                unmatched,
                constraints,
                diagnostics,
                solo,
            );
        }
    }
    pairs
}

/// A state element that shares a net name with one of the other side: its
/// index on that side, the first net the two share, in name order, and
/// whether the pair is complemented there.
#[derive(Clone)]
struct Candidate {
    state: usize,
    net: String,
    complemented: bool,
}

/// For each state element of one side that shares a net name with the other,
/// by name: its candidates.
type Candidates<'a> = BTreeMap<&'a str, BTreeMap<&'a str, Candidate>>;

/// The most candidates an [`DiagnosticKind::AmbiguousMatch`] lists.
const CANDIDATES_LISTED: usize = 8;

/// Two state elements to compare, as indices into the states of either side.
struct Matched {
    gold: usize,
    gate: usize,
    complemented: bool,
    by: MatchedBy,
    net: Option<String>,
}

/// Whether a synthesis tool made the name up, as Yosys does: `_12_`,
/// `a._12_` below a flattened instance, or a name with a `$` part.
fn is_automatic(name: &str) -> bool {
    let numbered = |part: &str| {
        part.strip_prefix('_')
            .and_then(|rest| rest.strip_suffix('_'))
            .is_some_and(|digits| {
                !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
            })
    };
    name.split('.').any(|part| part.starts_with('$'))
        || name.rsplit('.').next().is_some_and(numbered)
}

/// The net names that identify a state element, each with whether the net
/// holds the complement of the state element's first state symbol.
#[derive(Default)]
struct OutputNets {
    names: BTreeMap<String, bool>,
}

/// What `gate` is read at for `endpoint`, when it is not `endpoint` itself.
/// `pairs` is in the order of the `gold` names.
fn gate_endpoint(pairs: &[RegisterPair], endpoint: &Endpoint) -> Option<GateEndpoint> {
    if matches!(
        endpoint.kind,
        EndpointKind::Output | EndpointKind::BlackBoxInput
    ) {
        return None;
    }
    let pair = &pairs[pairs
        .binary_search_by(|pair| pair.gold.cmp(&endpoint.name))
        .expect("a state endpoint belongs to a pair")];
    let (kind, complemented) = match (endpoint.kind, pair.complemented) {
        (EndpointKind::NextState | EndpointKind::DataIn, true) => (endpoint.kind, true),
        (EndpointKind::Clear, true) => (EndpointKind::Preset, false),
        (EndpointKind::Preset, true) => (EndpointKind::Clear, false),
        (kind, _) => (kind, false),
    };
    (pair.gate != endpoint.name || kind != endpoint.kind || complemented).then(|| GateEndpoint {
        kind,
        name: pair.gate.clone(),
        complemented,
    })
}

/// Pairs the state elements of the two sides one to one, in the order of the
/// `gold` names ([Matching registers](self#matching-registers)). Those left
/// over are reported.
fn match_states(
    gold: &Lowering<'_>,
    gate: &Lowering<'_>,
    match_nets: bool,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<Matched> {
    let mut gold_left = gold.state_names();
    let mut gate_left = gate.state_names();
    let mut pairs = Vec::new();
    let automatic = |lowering: &Lowering<'_>, state: usize| {
        is_automatic(&lowering.instances[lowering.states[state].instance].name)
    };
    let by_name = |gold_state, gate_state| Matched {
        gold: gold_state,
        gate: gate_state,
        complemented: false,
        by: MatchedBy::InstanceName,
        net: None,
    };

    // Instance names that identify.
    gold_left.retain(|name, &mut gold_state| {
        if match_nets && automatic(gold, gold_state) {
            return true;
        }
        match gate_left.remove(name) {
            Some(gate_state) => {
                pairs.push(by_name(gold_state, gate_state));
                false
            }
            None => true,
        }
    });

    let mut ambiguous = [BTreeSet::new(), BTreeSet::new()];
    if match_nets {
        let gold_nets = gold.output_nets();
        let gate_nets = gate.output_nets();
        let mut gate_by_net: BTreeMap<&str, Vec<(&str, usize, bool)>> = BTreeMap::new();
        for (&name, &state) in &gate_left {
            for (net, &inverted) in &gate_nets[state].names {
                gate_by_net
                    .entry(net.as_str())
                    .or_default()
                    .push((name, state, inverted));
            }
        }
        // The candidates of each side. A net the two share pairs its state
        // elements as complements when one side reads the state symbol on
        // it and the other its complement.
        let mut candidates: [Candidates; 2] = Default::default();
        for (&gold_name, &gold_state) in &gold_left {
            for (net, &gold_inverted) in &gold_nets[gold_state].names {
                for &(gate_name, gate_state, gate_inverted) in
                    gate_by_net.get(net.as_str()).into_iter().flatten()
                {
                    let complemented = gold_inverted != gate_inverted;
                    candidates[0]
                        .entry(gold_name)
                        .or_default()
                        .entry(gate_name)
                        .or_insert(Candidate {
                            state: gate_state,
                            net: net.to_owned(),
                            complemented,
                        });
                    candidates[1]
                        .entry(gate_name)
                        .or_default()
                        .entry(gold_name)
                        .or_insert(Candidate {
                            state: gold_state,
                            net: net.to_owned(),
                            complemented,
                        });
                }
            }
        }
        for (&gold_name, found) in &candidates[0] {
            let (Some((_, candidate)), 1) = (found.first_key_value(), found.len()) else {
                continue;
            };
            let Candidate {
                state: gate_state,
                net,
                complemented,
            } = candidate.clone();
            let gate_name = found.first_key_value().unwrap().0;
            if candidates[1][gate_name].len() != 1 {
                continue;
            }
            let gold_state = gold_left
                .remove(gold_name)
                .expect("a candidate is unpaired");
            gate_left.remove(gate_name);
            pairs.push(Matched {
                gold: gold_state,
                gate: gate_state,
                complemented,
                by: MatchedBy::NetName,
                net: Some(net),
            });
        }
        // Whatever has a candidate and no pair is ambiguous.
        for (side, left, other) in [
            (Side::Gold, &mut gold_left, "gate"),
            (Side::Gate, &mut gate_left, "gold"),
        ] {
            for (&name, found) in &candidates[side.index()] {
                if left.remove(name).is_none() {
                    continue;
                }
                ambiguous[side.index()].insert(name);
                let mut listed: Vec<String> = found
                    .iter()
                    .take(CANDIDATES_LISTED)
                    .map(|(candidate, Candidate { net, .. })| {
                        format!("`{candidate}` (net `{net}`)")
                    })
                    .collect();
                if found.len() > CANDIDATES_LISTED {
                    listed.push(format!("{} more", found.len() - CANDIDATES_LISTED));
                }
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::AmbiguousMatch,
                    Some(side),
                    name,
                    format!(
                        "no one-to-one match by net name; candidates in the {other} netlist: {}",
                        listed.join(", ")
                    ),
                ));
            }
        }
        // Automatic instance names, where the nets say nothing against them.
        gold_left.retain(|name, &mut gold_state| {
            let Some(&gate_state) = gate_left.get(name) else {
                return true;
            };
            if !gold_nets[gold_state].names.is_empty() && !gate_nets[gate_state].names.is_empty() {
                return true;
            }
            gate_left.remove(name);
            pairs.push(by_name(gold_state, gate_state));
            false
        });
    }

    for name in gold_left.into_keys() {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::UnmatchedState,
            Some(Side::Gold),
            name,
            "the gate netlist has no such state element",
        ));
    }
    for name in gate_left.into_keys() {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::UnmatchedState,
            Some(Side::Gate),
            name,
            "the gold netlist has no such state element",
        ));
    }

    pairs.sort_by(|a, b| gold.states[a.gold].name.cmp(&gold.states[b.gold].name));
    let kind = |lowering: &Lowering<'_>, state: usize| match lowering.states[state].model {
        Sequential::FlipFlop { .. } => "a flip-flop",
        Sequential::Latch { .. } => "a latch",
    };
    pairs.retain(|matched| {
        let (gold_kind, gate_kind) = (kind(gold, matched.gold), kind(gate, matched.gate));
        if gold_kind != gate_kind {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::StateKind,
                None,
                gold.states[matched.gold].name.as_str(),
                format!("gold is {gold_kind} and gate is {gate_kind}"),
            ));
        }
        gold_kind == gate_kind
    });
    pairs
}

/// A cell instance bound to its library model.
pub(crate) struct Instance<'a> {
    /// The instance as the flattened module names it: its path, joined
    /// with a dot.
    pub(crate) name: String,
    /// The name of its cell in the library.
    pub(crate) cell_name: &'a str,
    cell: &'a Cell,
    /// The bit tied to each connected pin.
    pub(crate) pins: BTreeMap<&'a str, Signal>,
    /// The state element of the cell's first sequential group. Those of the
    /// further groups follow it.
    first_state: usize,
}

/// One `ff` or `latch` group of one instance.
pub(crate) struct StateElement<'a> {
    pub(crate) name: String,
    pub(crate) instance: usize,
    pub(crate) model: &'a Sequential,
}

/// One pin of a black box: its name, its direction and its width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Pin<'a> {
    pub(crate) name: &'a str,
    pub(crate) direction: Direction,
    pub(crate) width: usize,
}

/// The pins of the black box `cell`: a module of the design of `netlist`
/// whose instance the flattening kept, or else a cell of its library, in
/// name order, with the name the library or the module gives the cell.
/// `Err` with the reason when a pin is neither an input nor an output.
fn black_box_pins<'a>(
    netlist: &Netlist<'a>,
    cell: &str,
) -> Result<(&'a str, Vec<Pin<'a>>), String> {
    if let Some(module) = netlist.design.module(cell) {
        let mut pins: Vec<Pin<'a>> = module
            .ports()
            .map(|port| Pin {
                name: port.name(),
                direction: match port.direction() {
                    Some(Direction::Input) => Direction::Input,
                    Some(Direction::Output) | None => Direction::Output,
                },
                width: port.width(),
            })
            .collect();
        pins.sort_by(|a, b| a.name.cmp(b.name));
        return Ok((module.name(), pins));
    }
    let Some((name, library_cell)) = netlist.library.cell_entry(cell) else {
        return Err(format!(
            "`{cell}` is not a module of the design and not a cell of library `{}`",
            netlist.library.name()
        ));
    };
    let mut pins = Vec::new();
    for (pin_name, pin) in library_cell.pins() {
        let direction = match pin.direction() {
            Some(liberty::Direction::Input) => Direction::Input,
            Some(liberty::Direction::Output) => Direction::Output,
            _ => {
                return Err(format!(
                    "pin `{pin_name}` of cell `{name}`, taken as a black box, is neither an input \
                     nor an output, and a black box has input and output pins alone"
                ))
            }
        };
        pins.push(Pin {
            name: pin_name,
            direction,
            width: 1,
        });
    }
    pins.sort_by(|a, b| a.name.cmp(b.name));
    Ok((name, pins))
}

/// How a diagnostic lists the pins of a black box: `` `A` (input, 8 bits),
/// `Q` (output) ``.
fn describe_pins(pins: &[Pin<'_>]) -> String {
    pins.iter()
        .map(|pin| {
            let direction = match pin.direction {
                Direction::Input => "input",
                Direction::Output => "output",
            };
            if pin.width == 1 {
                format!("`{}` ({direction})", pin.name)
            } else {
                format!("`{}` ({direction}, {} bits)", pin.name, pin.width)
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Checks the black boxes of the two sides against the declared `names`:
/// each name is instantiated by a netlist and declared once, every
/// instance has one of the other side under its name, and the two
/// instantiate the same cell with the same pins. The instances are in name
/// order on both sides, so instance `i` of one pairs with instance `i` of
/// the other. `Some` with their number, and `None` leaving at least one
/// diagnostic.
pub(crate) fn match_black_boxes<'a>(
    names: &[&str],
    gold: &Lowering<'a>,
    gate: &Lowering<'a>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<usize> {
    let before = diagnostics.len();
    let mut declared: Vec<&str> = Vec::new();
    for &name in names {
        if declared.contains(&name) {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::BlackBox,
                None,
                name,
                "the cell or module is declared a black box twice",
            ));
            continue;
        }
        declared.push(name);
        let instantiated =
            |lowering: &Lowering<'_>| lowering.black_boxes.iter().any(|bb| bb.cell_name == name);
        if !instantiated(gold) && !instantiated(gate) {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::BlackBox,
                None,
                name,
                "no netlist has an instance of this cell or module",
            ));
        }
    }
    fn alone(diagnostics: &mut Vec<Diagnostic>, side: Side, name: &str) {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::BlackBox,
            Some(side),
            name,
            match side {
                Side::Gold => "the gate netlist has no black box instance of this name",
                Side::Gate => "the gold netlist has no black box instance of this name",
            },
        ));
    }
    let (mut gold_at, mut gate_at) = (0, 0);
    loop {
        let compared = match (gold.black_boxes.get(gold_at), gate.black_boxes.get(gate_at)) {
            (None, None) => break,
            (Some(gold_box), None) => {
                alone(diagnostics, Side::Gold, &gold_box.name);
                break;
            }
            (None, Some(gate_box)) => {
                alone(diagnostics, Side::Gate, &gate_box.name);
                break;
            }
            (Some(gold_box), Some(gate_box)) => (gold_box, gate_box),
        };
        let (gold_box, gate_box) = compared;
        match gold_box.name.cmp(&gate_box.name) {
            Ordering::Less => {
                alone(diagnostics, Side::Gold, &gold_box.name);
                gold_at += 1;
            }
            Ordering::Greater => {
                alone(diagnostics, Side::Gate, &gate_box.name);
                gate_at += 1;
            }
            Ordering::Equal => {
                if gold_box.cell_name != gate_box.cell_name {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::BlackBox,
                        None,
                        &gold_box.name,
                        format!(
                            "gold instantiates `{}` and gate `{}`",
                            gold_box.cell_name, gate_box.cell_name
                        ),
                    ));
                } else if gold_box.pins != gate_box.pins {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticKind::BlackBox,
                        None,
                        &gold_box.name,
                        format!(
                            "the black box `{}` declares pins {} in gold and {} in gate",
                            gold_box.cell_name,
                            describe_pins(&gold_box.pins),
                            describe_pins(&gate_box.pins)
                        ),
                    ));
                }
                gold_at += 1;
                gate_at += 1;
            }
        }
    }
    (diagnostics.len() == before).then_some(gold.black_boxes.len())
}

/// An instance of a black box of the flattened module: a cell or module
/// that [`Options::black_boxes`] names, of which the comparison reads the
/// pins alone.
#[derive(Clone)]
pub(crate) struct BlackBoxInstance<'a> {
    /// The instance as the flattened module names it: its path, joined
    /// with a dot. The instances of the two sides are paired by it.
    pub(crate) name: String,
    /// The cell or module it instantiates.
    pub(crate) cell_name: &'a str,
    /// Every pin it declares, in name order.
    pub(crate) pins: Vec<Pin<'a>>,
    /// The input pins that are connected, in name order, each with the bits
    /// it reads, most significant first.
    pub(crate) inputs: Vec<(&'a str, Vec<Signal>)>,
    /// The number of bits its output pins declare, over the pins in name
    /// order: what the two sides share as free variables.
    pub(crate) outputs: usize,
}

impl<'a> BlackBoxInstance<'a> {
    /// The name of the endpoint that compares the input pin `pin`: the
    /// instance and the pin, joined with a dot.
    pub(crate) fn endpoint(name: &str, pin: &str) -> String {
        format!("{name}.{pin}")
    }
}

/// What a comparison reads of the black boxes of a lowering, kept once the
/// lowering is gone: by instance, in name order.
#[derive(Clone, Debug)]
pub(crate) struct BlackBoxPins<'a> {
    /// The instance, by its path.
    pub(crate) name: String,
    /// The cell or module it instantiates.
    pub(crate) cell: &'a str,
    /// The output pins, in name order, each with its width. The bits of
    /// these pins, in this order, are the variables the two sides share.
    pub(crate) outputs: Vec<(&'a str, usize)>,
}

/// What binds the instances of a flattened module to their cells, on the
/// way into a [`Lowering`]: what drives each bit, the instances and their
/// state elements. The flattened module is borrowed apart from them, so
/// that an instance is read from it while another is bound.
struct Bound<'a, 'm> {
    /// The flattened module, whose nets name the bits in diagnostics.
    flat: &'m Module,
    /// The side the diagnostics belong to.
    side: Side,
    drivers: Vec<Option<Driver<'a>>>,
    instances: Vec<Instance<'a>>,
    states: Vec<StateElement<'a>>,
    black_boxes: Vec<BlackBoxInstance<'a>>,
}

impl<'a, 'm> Bound<'a, 'm> {
    fn new(flat: &'m Module, side: Side) -> Self {
        Self {
            flat,
            side,
            drivers: vec![None; flat.bit_count() as usize],
            instances: Vec::new(),
            states: Vec::new(),
            black_boxes: Vec::new(),
        }
    }

    /// Binds the instance `name` of the black box `cell_name`, whose pins
    /// `pins` declares, in name order. Every input pin reads the bits it is
    /// connected to, and every output pin drives them with a free variable
    /// of its own, which [`Lowering::black_box_lits`] holds. A pin that
    /// cannot be read or driven is a diagnostic on the instance.
    fn black_box(
        &mut self,
        name: &str,
        cell_name: &'a str,
        pins: &[Pin<'a>],
        connections: &[PinConnection],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let instance = self.black_boxes.len();
        let mut unsupported = |detail: String| {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::UnsupportedCell,
                Some(self.side),
                name,
                detail,
            ));
        };
        let mut inputs = Vec::new();
        let mut outputs = 0;
        let mut driven = Vec::new();
        for pin in pins {
            let connected = connections
                .iter()
                .find(|connection| connection.pin == pin.name)
                .map(|connection| connection.bits.as_slice())
                .filter(|bits| !bits.is_empty());
            if let Some(bits) = connected.filter(|bits| bits.len() != pin.width) {
                unsupported(format!(
                    "pin `{}` of black box `{cell_name}` is {} bits wide and is connected to {}",
                    pin.name,
                    pin.width,
                    bits.len()
                ));
                if pin.direction == Direction::Output {
                    outputs += pin.width;
                }
                continue;
            }
            match pin.direction {
                Direction::Input => match connected {
                    Some(bits) => inputs.push((pin.name, bits.to_vec())),
                    None => unsupported(format!(
                        "input pin `{}` of black box `{cell_name}` is not connected",
                        pin.name
                    )),
                },
                Direction::Output => {
                    for (offset, &signal) in connected.into_iter().flatten().enumerate() {
                        match signal {
                            Signal::Net(bit) => {
                                driven.push((bit, Driver::BlackBox(instance, outputs + offset)))
                            }
                            Signal::Const(_) => unsupported(format!(
                                "pin `{}` of black box `{cell_name}` drives a constant",
                                pin.name
                            )),
                        }
                    }
                    outputs += pin.width;
                }
            }
        }
        for (bit, driver) in driven {
            self.drive(bit, driver, diagnostics);
        }
        self.black_boxes.push(BlackBoxInstance {
            name: name.to_owned(),
            cell_name,
            pins: pins.to_vec(),
            inputs,
            outputs,
        });
    }

    /// Records what drives `bit`, or that a second thing does.
    fn drive(&mut self, bit: Bit, driver: Driver<'a>, diagnostics: &mut Vec<Diagnostic>) {
        let slot = &mut self.drivers[bit.index() as usize];
        if slot.is_some() {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::MultipleDrivers,
                Some(self.side),
                Lowering::bit_name(self.flat, bit),
                "more than one gate, assignment, cell output or input port drives this bit",
            ));
        } else {
            *slot = Some(driver);
        }
    }

    /// Binds the instance `name` of the library cell `cell` and records what
    /// its pins drive. A cell the library lacks is a diagnostic, and the
    /// instance drives nothing.
    fn bind(
        &mut self,
        netlist: &Netlist<'a>,
        side: Side,
        name: &str,
        cell_name: &str,
        connections: &[PinConnection],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        // A module of the design was expanded into the flattened module
        // before this binding, so an instance whose type names one never
        // comes here: a library cell of that name never stands in for it.
        let Some((key, cell)) = netlist.library.cell_entry(cell_name) else {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::UnresolvedCell,
                Some(side),
                name,
                format!(
                    "`{cell_name}` is not a cell of library `{}`",
                    netlist.library.name()
                ),
            ));
            return;
        };
        // The cell's name in the library outlives the lowering.
        let cell_name: &str = key;
        let mut unsupported = |detail: String| {
            diagnostics.push(Diagnostic::new(
                DiagnosticKind::UnsupportedCell,
                Some(side),
                name,
                detail,
            ));
        };
        if cell.sequential().iter().any(|group| {
            matches!(
                group,
                Sequential::FlipFlop {
                    clocked_on_also: Some(_),
                    ..
                }
            )
        }) {
            unsupported(format!(
                "cell `{cell_name}` uses `clocked_on_also`, and slave clocks are not modelled"
            ));
        }
        let instance = self.instances.len();
        let mut pins = BTreeMap::new();
        let mut driven = Vec::new();
        for connection in connections {
            // A pin's name too is the library's, not the flattened module's.
            let Some((pin_name, pin)) = cell.pin_entry(&connection.pin) else {
                unsupported(format!(
                    "cell `{cell_name}` has no pin `{}`",
                    connection.pin
                ));
                continue;
            };
            let [signal] = connection.bits[..] else {
                // A pin left unconnected reads nothing and drives nothing;
                // the function that reads it says so.
                if !connection.bits.is_empty() {
                    unsupported(format!(
                        "pin `{pin_name}` of cell `{cell_name}` is one bit and is connected to {}",
                        connection.bits.len()
                    ));
                }
                continue;
            };
            pins.insert(pin_name, signal);
            // Every pin but a plain input drives the net it is tied to.
            if pin.function().is_some() || pin.direction() != Some(liberty::Direction::Input) {
                match signal {
                    Signal::Net(bit) => driven.push((bit, pin_name)),
                    Signal::Const(_) => unsupported(format!(
                        "pin `{pin_name}` of cell `{cell_name}` drives a constant"
                    )),
                }
            }
        }
        for (bit, pin_name) in driven {
            self.drive(bit, Driver::Pin(instance, pin_name), diagnostics);
        }
        let first_state = self.states.len();
        let groups = cell.sequential();
        for model in groups {
            let state = match groups.len() {
                1 => name.to_owned(),
                _ => format!("{name}.{}", model.symbols()[0]),
            };
            self.states.push(StateElement {
                name: state,
                instance,
                model,
            });
        }
        self.instances.push(Instance {
            name: name.to_owned(),
            cell_name,
            cell,
            pins,
            first_state,
        });
    }
}

/// What drives one bit of a module.
#[derive(Clone, Copy)]
enum Driver<'a> {
    /// An input port.
    Port,
    /// The gate at this position of the module's connections.
    Gate(usize),
    /// One bit of the continuous assignment at this position.
    Assign(usize, usize),
    /// A pin of the instance at this position of [`Lowering::instances`].
    Pin(usize, &'a str),
    /// The output bit `1` of the black box at this position of
    /// [`Lowering::black_boxes`], counted over its output pins in name
    /// order.
    BlackBox(usize, usize),
}

/// One walk over what drives a bit or what an expression reads. A walk that
/// collects `reads` lists the bits the function depends on and builds
/// nothing. A walk without it builds the function from the bits already
/// lowered, and is the one that reports.
struct Pass<'p> {
    aig: &'p mut Aig,
    reads: Option<Vec<Bit>>,
    /// Whether building this function read a state symbol, even if the AIG
    /// simplified away that operand for the current register values.
    reads_state: bool,
    /// Whether building this function reported a diagnostic, or read a bit
    /// that has no sound function, so that it has none either.
    tainted: bool,
    diagnostics: &'p mut Vec<Diagnostic>,
}

impl Pass<'_> {
    fn and(&mut self, lhs: Lit, rhs: Lit) -> Lit {
        if self.reads.is_some() {
            Lit::ZERO
        } else {
            self.aig.and(lhs, rhs)
        }
    }

    fn or(&mut self, lhs: Lit, rhs: Lit) -> Lit {
        !self.and(!lhs, !rhs)
    }

    fn xor(&mut self, lhs: Lit, rhs: Lit) -> Lit {
        let (only_lhs, only_rhs) = (self.and(lhs, !rhs), self.and(!lhs, rhs));
        self.or(only_lhs, only_rhs)
    }

    fn report(&mut self, diagnostic: Diagnostic) {
        if self.reads.is_none() {
            self.tainted = true;
            self.diagnostics.push(diagnostic);
        }
    }
}

/// One side on its way into the shared graph.
pub(crate) struct Lowering<'a> {
    /// The compared module as the design declares it. Its ports are the key
    /// points, and their names are the design's.
    pub(crate) module: &'a Module,
    /// The compared module with every instance of a module of the design
    /// expanded ([`Design::flattened`]): what is lowered. Its own nets come
    /// first with their bits unchanged, so a [`Bit`] of `module` is the
    /// same bit here, and each net and instance below is named by its path.
    /// It is counted, so that a caller may read it while it lowers.
    pub(crate) flat: Rc<Module>,
    /// The cell instances of the flattened module, each bound to its cell.
    pub(crate) instances: Vec<Instance<'a>>,
    /// The `ff` and `latch` groups of those instances, in instance order.
    pub(crate) states: Vec<StateElement<'a>>,
    /// The literal of each state element, as [`Lowering::controls`] and every
    /// pin function read it.
    pub(crate) state_lits: Vec<Lit>,
    /// The black box instances of the flattened module, in name order, so
    /// that the two sides pair by position.
    pub(crate) black_boxes: Vec<BlackBoxInstance<'a>>,
    /// The literal of each output bit of each black box instance, as
    /// [`Lowering::driven`] reads it: one word per instance, over its
    /// output pins in name order.
    pub(crate) black_box_lits: Vec<Vec<Lit>>,
    side: Side,
    /// Indexed by [`Bit::index`], as are `values` and `visiting`.
    drivers: Vec<Option<Driver<'a>>>,
    /// The function of each bit lowered so far.
    values: Vec<Option<Lit>>,
    /// Whether each bit reads a state symbol directly or through another bit.
    reads_state: Vec<bool>,
    /// Cached bits to discard when a state element changes within a cycle.
    cached_state_bits: Vec<Bit>,
    /// Whether each bit's function rests on a stand-in for something that
    /// was diagnosed: a diagnostic is reported once, so a later reader of the
    /// cached function learns of it only here.
    tainted: Vec<bool>,
    /// The bits whose function is being lowered: a bit that reads one of
    /// them closes a loop.
    visiting: Vec<bool>,
}

/// Which instances participate in circuit lowering.
#[derive(Clone, Copy)]
pub(crate) enum Hierarchy<'a> {
    /// Functional netlist, with the named black boxes.
    Netlist(&'a [&'a str]),
    /// Functional netlist with bound checker instances.
    Sva,
}

impl<'a> Lowering<'a> {
    /// Binds every instance of the compared module to its cell and records
    /// what drives each bit. An instance of a cell or module that
    /// `black_boxes` names is bound as a black box.
    pub(crate) fn new(
        netlist: &Netlist<'a>,
        side: Side,
        hierarchy: Hierarchy<'_>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let module = top_module(netlist, side, diagnostics)?;
        // The hierarchy is expanded first, so that an instance of a module
        // of the design is never bound to a library cell of that name. A
        // module declared a black box is kept as an instance.
        let (flat, black_boxes) = match hierarchy {
            Hierarchy::Netlist(boxes) => (netlist.design.flattened(module, boxes), boxes),
            Hierarchy::Sva => (netlist.design.flattened_for_sva(module), &[][..]),
        };
        let flat = match flat {
            Ok(flat) => flat,
            Err(errors) => {
                diagnostics.extend(flatten_diagnostics(errors, side));
                return None;
            }
        };
        let mut bound = Bound::new(&flat, side);
        for net in flat.inputs() {
            for bit in net.bits() {
                bound.drivers[bit.index() as usize] = Some(Driver::Port);
            }
        }
        for (index, connection) in flat.connections().iter().enumerate() {
            match connection {
                Connection::Gate { outputs, .. } => {
                    for &bit in outputs {
                        bound.drive(bit, Driver::Gate(index), diagnostics);
                    }
                }
                Connection::Assign { assignments } => {
                    for (position, assignment) in assignments.iter().enumerate() {
                        let driver = Driver::Assign(index, position);
                        bound.drive(assignment.target, driver, diagnostics);
                    }
                }
                Connection::Instance { name, cell, pins } => {
                    if black_boxes.contains(&cell.as_str()) {
                        match black_box_pins(netlist, cell) {
                            Ok((cell_name, interface)) => bound.black_box(
                                name,
                                cell_name,
                                &interface,
                                pins,
                                diagnostics,
                            ),
                            Err(detail) => diagnostics.push(Diagnostic::new(
                                DiagnosticKind::UnsupportedCell,
                                Some(side),
                                name,
                                detail,
                            )),
                        }
                        continue;
                    }
                    bound.bind(netlist, side, name, cell, pins, diagnostics);
                    for pin in pins.iter().filter(|pin| flat.replicates(name, &pin.pin)) {
                        let drives = netlist
                            .library
                            .cell_entry(cell)
                            .and_then(|(_, cell)| cell.pin_entry(&pin.pin))
                            .is_some_and(|(_, pin)| {
                                pin.function().is_some()
                                    || pin.direction() != Some(liberty::Direction::Input)
                            });
                        if drives {
                            diagnostics.push(Diagnostic::new(
                                DiagnosticKind::UnsupportedCell,
                                Some(side),
                                name,
                                format!(
                                    "pin `{}` of cell `{cell}` is not a plain input and is connected to a replication",
                                    pin.pin
                                ),
                            ));
                        }
                    }
                }
                // A connection by position names a module of the design,
                // which the flattening expanded and resolved. What is left
                // is a library cell, whose pins have no order to resolve
                // it against.
                Connection::Positional { name, cell, .. } => diagnostics.push(Diagnostic::new(
                    DiagnosticKind::UnsupportedCell,
                    Some(side),
                    name,
                    format!(
                        "`{cell}` is not a module of the design, and a cell instance needs named pin connections"
                    ),
                )),
            }
        }
        let bits = flat.bit_count() as usize;
        let Bound {
            mut drivers,
            instances,
            states,
            mut black_boxes,
            ..
        } = bound;
        // The black boxes by name, so that the two sides pair by position;
        // what they drive follows its instance.
        let mut order: Vec<usize> = (0..black_boxes.len()).collect();
        order.sort_by(|&a, &b| black_boxes[a].name.cmp(&black_boxes[b].name));
        if order.iter().enumerate().any(|(at, &from)| at != from) {
            let mut at = vec![0; order.len()];
            for (to, &from) in order.iter().enumerate() {
                at[from] = to;
            }
            for driver in drivers.iter_mut().flatten() {
                if let Driver::BlackBox(instance, _) = driver {
                    *instance = at[*instance];
                }
            }
            black_boxes = order
                .iter()
                .map(|&from| black_boxes[from].clone())
                .collect();
        }
        // A register is matched, and its witness value kept, by its name,
        // so no two may share one: a cell with two state symbols names
        // them `r.IQ` and `r.IQ2`, which another instance or a net can be
        // called. A waveform declares nets and registers in one scope.
        let nets: BTreeSet<&str> = flat.nets().iter().map(|net| net.name()).collect();
        let mut names = BTreeSet::new();
        let mut shared = false;
        for state in &states {
            if !names.insert(state.name.as_str()) {
                shared = true;
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::AmbiguousName,
                    Some(side),
                    state.name.as_str(),
                    format!("two state elements are both named `{}`", state.name),
                ));
            } else if state.name != instances[state.instance].name
                && nets.contains(state.name.as_str())
            {
                shared = true;
                diagnostics.push(Diagnostic::new(
                    DiagnosticKind::AmbiguousName,
                    Some(side),
                    state.name.as_str(),
                    format!("a state element and a net are both named `{}`", state.name),
                ));
            }
        }
        if shared {
            return None;
        }
        let state_lits = vec![Lit::ZERO; states.len()];
        let black_box_lits = black_boxes
            .iter()
            .map(|black_box| vec![Lit::ZERO; black_box.outputs])
            .collect();
        Some(Self {
            side,
            module,
            flat: Rc::new(flat),
            instances,
            states,
            state_lits,
            black_boxes,
            black_box_lits,
            drivers,
            values: vec![None; bits],
            reads_state: vec![false; bits],
            cached_state_bits: Vec::new(),
            tainted: vec![false; bits],
            visiting: vec![false; bits],
        })
    }

    /// The state elements by name, which [`Lowering::new`] holds apart.
    fn state_names(&self) -> BTreeMap<&str, usize> {
        self.states
            .iter()
            .enumerate()
            .map(|(index, state)| (state.name.as_str(), index))
            .collect()
    }

    /// What a comparison reads of the black boxes, by instance in name
    /// order: the output pins whose bits are the shared variables.
    pub(crate) fn black_box_pins(&self) -> Vec<BlackBoxPins<'a>> {
        self.black_boxes
            .iter()
            .map(|black_box| BlackBoxPins {
                name: black_box.name.clone(),
                cell: black_box.cell_name,
                outputs: black_box
                    .pins
                    .iter()
                    .filter(|pin| pin.direction == Direction::Output)
                    .map(|pin| (pin.name, pin.width))
                    .collect(),
            })
            .collect()
    }

    /// The function of what a pin of a black box is tied to.
    pub(crate) fn lower_signal(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        signal: Signal,
    ) -> Lit {
        match signal {
            Signal::Const(value) => literal(value),
            Signal::Net(bit) => self.lower_bit(aig, diagnostics, bit),
        }
    }

    /// For each state element, the nets that identify it: the nets on its
    /// outputs, and every net a chain of continuous assignments that are an
    /// identity or an inversion leads to from them, each with whether it
    /// holds the complement of the state element's first state symbol. A net
    /// with an automatic name identifies nothing.
    fn output_nets(&self) -> Vec<OutputNets> {
        // What each bit is aliased to: the bits an identity or an inversion
        // assignment drives it onto, with whether that assignment inverts.
        // A bit is visited once, so a cycle of assignments ends the walk.
        let mut aliases: Vec<Vec<(Bit, bool)>> = vec![Vec::new(); self.drivers.len()];
        for connection in self.flat.connections() {
            let Connection::Assign { assignments } = connection else {
                continue;
            };
            for assignment in assignments {
                let source = match &assignment.source {
                    BitExpr::Net(source) => Some((*source, false)),
                    BitExpr::Not(operand) => match &**operand {
                        BitExpr::Net(source) => Some((*source, true)),
                        _ => None,
                    },
                    _ => None,
                };
                let Some((source, inverted)) = source else {
                    continue;
                };
                aliases[source.index() as usize].push((assignment.target, inverted));
            }
        }
        let mut seen = vec![false; self.drivers.len()];
        let mut nets: Vec<OutputNets> = self.states.iter().map(|_| Default::default()).collect();
        for (index, instance) in self.instances.iter().enumerate() {
            for (&pin_name, &signal) in &instance.pins {
                let Signal::Net(bit) = signal else { continue };
                // An input pin drives nothing.
                if !matches!(
                    self.drivers[bit.index() as usize],
                    Some(Driver::Pin(driver, pin)) if driver == index && pin == pin_name
                ) {
                    continue;
                }
                let pin = instance
                    .cell
                    .pin(pin_name)
                    .expect("a bound pin belongs to its cell");
                let Ok(Some(mut function)) = pin_function(pin, pin_name, instance.cell_name) else {
                    continue;
                };
                // Follow complements and references to other pins down to
                // the state symbol, as [`Lowering::reference`] does.
                let mut inverted = false;
                let mut depth = 0;
                let found = loop {
                    match function {
                        Expr::Not(operand) => {
                            inverted = !inverted;
                            function = operand;
                        }
                        Expr::Ref(name) => match instance.cell.resolve(name) {
                            Some(Reference::State(model)) => break Some((model, name)),
                            Some(Reference::Pin(pin)) if depth < instance.cell.pins().count() => {
                                let Ok(Some(next)) = pin_function(pin, name, instance.cell_name)
                                else {
                                    break None;
                                };
                                depth += 1;
                                function = next;
                            }
                            _ => break None,
                        },
                        _ => break None,
                    }
                };
                let Some((model, symbol)) = found else {
                    continue;
                };
                let Some(group) = instance
                    .cell
                    .sequential()
                    .iter()
                    .position(|group| std::ptr::eq(group, model))
                else {
                    continue;
                };
                inverted ^= model.symbols()[0] != symbol.as_str();
                let names = &mut nets[instance.first_state + group].names;
                seen.fill(false);
                let mut walk = vec![(bit, inverted)];
                while let Some((bit, inverted)) = walk.pop() {
                    if std::mem::replace(&mut seen[bit.index() as usize], true) {
                        continue;
                    }
                    if let Some(name) = self.named(bit) {
                        names.entry(name).or_insert(inverted);
                    }
                    walk.extend(
                        aliases[bit.index() as usize]
                            .iter()
                            .map(|&(target, flip)| (target, inverted ^ flip)),
                    );
                }
            }
        }
        nets
    }

    /// The name of `bit` when it identifies something: its net is not
    /// automatic. `None` otherwise.
    fn named(&self, bit: Bit) -> Option<String> {
        self.flat
            .location(bit)
            .filter(|(net, _)| !is_automatic(net.name()))
            .map(|_| Self::bit_name(&self.flat, bit))
    }

    /// The name of a bit of the flattened module: its net, and its index
    /// in a bus.
    fn bit_name(module: &Module, bit: Bit) -> String {
        match module.location(bit) {
            Some((net, Some(index))) => format!("{}[{index}]", net.name()),
            Some((net, None)) => net.name().to_owned(),
            None => format!("bit {}", bit.index()),
        }
    }

    fn unsupported(&self, instance: usize, detail: String) -> Diagnostic {
        Diagnostic::new(
            DiagnosticKind::UnsupportedCell,
            Some(self.side),
            self.instances[instance].name.as_str(),
            detail,
        )
    }

    /// The side the lowering belongs to, for its diagnostics.
    pub(crate) fn side(&self) -> Side {
        self.side
    }

    /// Forgets every function lowered so far and gives each input port bit
    /// the literal `input` returns for it.
    pub(crate) fn restart(&mut self, mut input: impl FnMut(Bit) -> Lit) {
        self.values.fill(None);
        self.cached_state_bits.clear();
        self.tainted.fill(false);
        for net in self.flat.inputs() {
            for bit in net.bits() {
                self.values[bit.index() as usize] = Some(input(bit));
            }
        }
    }

    /// Changes the value a register or latch shows within a cycle. Lowering a
    /// control may have visited nets whose dependence on it disappeared
    /// from the simplified control. Their cached values still need refreshing.
    pub(crate) fn settle_state(&mut self, state: usize, shown: Lit) {
        if self.state_lits[state] != shown {
            self.state_lits[state] = shown;
            for bit in self.cached_state_bits.drain(..) {
                self.values[bit.index() as usize] = None;
            }
        }
    }

    /// Give undriven bits a value for tracing nets outside the compared cones.
    pub(crate) fn tie_undriven(&mut self, lit: Lit) {
        for (driver, value) in self.drivers.iter().zip(&mut self.values) {
            if driver.is_none() {
                *value = Some(lit);
            }
        }
    }

    /// The function of every bit of `net`, most significant first.
    pub(crate) fn lower_net(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        net: &Net,
    ) -> Vec<Lit> {
        net.bits()
            .map(|bit| self.lower_bit(aig, diagnostics, bit))
            .collect()
    }

    /// The function of every net of the flattened module, most significant
    /// bit first, in declaration order.
    pub(crate) fn lower_nets(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Vec<Lit>> {
        let bits: Vec<Vec<Bit>> = self
            .flat
            .nets()
            .iter()
            .map(|net| net.bits().collect())
            .collect();
        bits.into_iter()
            .map(|bits| {
                bits.into_iter()
                    .map(|bit| self.lower_bit(aig, diagnostics, bit))
                    .collect()
            })
            .collect()
    }

    /// The function of `root` over the shared inputs. The cone is walked
    /// with an explicit stack, each bit lowered after the bits it reads, so
    /// a deep netlist costs no call depth.
    pub(crate) fn lower_bit(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        root: Bit,
    ) -> Lit {
        let mut stack = vec![root];
        while let Some(&bit) = stack.last() {
            let index = bit.index() as usize;
            if self.values[index].is_some() {
                stack.pop();
                continue;
            }
            if !self.visiting[index] {
                self.visiting[index] = true;
                let mut pass = Pass {
                    aig,
                    reads: Some(Vec::new()),
                    reads_state: false,
                    tainted: false,
                    diagnostics,
                };
                self.driven(&mut pass, bit);
                let mut waits = false;
                for read in pass.reads.unwrap_or_default() {
                    let read_index = read.index() as usize;
                    if self.values[read_index].is_some() {
                        continue;
                    }
                    if self.visiting[read_index] {
                        // The bit stands in as 0, and the diagnostic
                        // withholds the verdict that would depend on it.
                        diagnostics.push(Diagnostic::new(
                            DiagnosticKind::CombinationalLoop,
                            Some(self.side),
                            Self::bit_name(&self.flat, read),
                            "the bit depends on itself through no state element",
                        ));
                    } else {
                        stack.push(read);
                        waits = true;
                    }
                }
                if waits {
                    continue;
                }
            }
            let mut pass = Pass {
                aig,
                reads: None,
                reads_state: false,
                tainted: false,
                diagnostics,
            };
            let lit = self.driven(&mut pass, bit);
            self.values[index] = Some(lit);
            self.reads_state[index] = pass.reads_state;
            self.tainted[index] = pass.tainted;
            if pass.reads_state {
                self.cached_state_bits.push(bit);
            }
            self.visiting[index] = false;
            stack.pop();
        }
        self.values[root.index() as usize].expect("the walk ends with its root lowered")
    }

    /// Whether the function lowered for `bit` rests on something that was
    /// diagnosed, in its own cone or in a cached part of it: an undriven
    /// bit, a loop, or a pin with no function.
    pub(crate) fn tainted(&self, bit: Bit) -> bool {
        self.tainted[bit.index() as usize]
    }

    /// The function of one expression of a cell instance.
    fn lower_expr(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        instance: usize,
        expr: &Expr,
    ) -> Lit {
        let mut pass = Pass {
            aig,
            reads: Some(Vec::new()),
            reads_state: false,
            tainted: false,
            diagnostics,
        };
        self.cell_expr(&mut pass, instance, expr, 0);
        for read in pass.reads.unwrap_or_default() {
            self.lower_bit(aig, diagnostics, read);
        }
        let mut pass = Pass {
            aig,
            reads: None,
            reads_state: false,
            tainted: false,
            diagnostics,
        };
        self.cell_expr(&mut pass, instance, expr, 0)
    }

    /// The `clear` and `preset` of the state element `state`, each `None`
    /// when the cell does not give it.
    pub(crate) fn asynchronous(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        state: usize,
    ) -> [Option<Lit>; 2] {
        let instance = self.states[state].instance;
        [
            self.states[state].model.clear(),
            self.states[state].model.preset(),
        ]
        .map(|expr| expr.map(|expr| self.lower_expr(aig, diagnostics, instance, expr)))
    }

    /// The four expressions that decide the next value of a state element,
    /// each `None` when the cell does not give it.
    pub(crate) fn controls(
        &mut self,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
        state: usize,
    ) -> [(EndpointKind, Option<Lit>); 4] {
        let instance = self.states[state].instance;
        let model: &'a Sequential = self.states[state].model;
        let cell_name = self.instances[instance].cell_name;
        let (kinds, exprs, complete) = match model {
            Sequential::FlipFlop {
                next_state,
                clocked_on,
                clear,
                preset,
                ..
            } => (
                [
                    EndpointKind::NextState,
                    EndpointKind::ClockedOn,
                    EndpointKind::Clear,
                    EndpointKind::Preset,
                ],
                [next_state, clocked_on, clear, preset],
                next_state.is_some() && clocked_on.is_some(),
            ),
            Sequential::Latch {
                data_in,
                enable,
                clear,
                preset,
                ..
            } => (
                [
                    EndpointKind::DataIn,
                    EndpointKind::Enable,
                    EndpointKind::Clear,
                    EndpointKind::Preset,
                ],
                [data_in, enable, clear, preset],
                data_in.is_some() == enable.is_some(),
            ),
        };
        if !complete {
            let detail = match model {
                Sequential::FlipFlop { .. } => {
                    format!(
                        "the flip-flop of cell `{cell_name}` lacks `next_state` or `clocked_on`"
                    )
                }
                Sequential::Latch { .. } => {
                    format!("the latch of cell `{cell_name}` has one of `data_in` and `enable` without the other")
                }
            };
            diagnostics.push(self.unsupported(instance, detail));
        }
        std::array::from_fn(|index| {
            let lit = exprs[index]
                .as_ref()
                .map(|expr| self.lower_expr(aig, diagnostics, instance, expr));
            (kinds[index], lit)
        })
    }

    fn signal(&self, pass: &mut Pass<'_>, signal: Signal) -> Lit {
        let bit = match signal {
            Signal::Const(value) => return literal(value),
            Signal::Net(bit) => bit,
        };
        match &mut pass.reads {
            Some(reads) => {
                reads.push(bit);
                Lit::ZERO
            }
            // A bit on a loop was never lowered. It reads as 0, under the
            // diagnostic that reported the loop.
            None => {
                let index = bit.index() as usize;
                pass.reads_state |= self.reads_state[index];
                pass.tainted |= self.tainted[index] || self.values[index].is_none();
                self.values[index].unwrap_or(Lit::ZERO)
            }
        }
    }

    /// The function that the driver of `bit` gives it.
    fn driven(&self, pass: &mut Pass<'_>, bit: Bit) -> Lit {
        let connections = self.flat.connections();
        match self.drivers[bit.index() as usize] {
            // An input port holds its variable from the start.
            Some(Driver::Port) => self.values[bit.index() as usize].unwrap_or(Lit::ZERO),
            Some(Driver::Gate(index)) => {
                let Connection::Gate { gate, inputs, .. } = &connections[index] else {
                    unreachable!("a gate driver points at a gate");
                };
                self.gate(pass, *gate, inputs)
            }
            Some(Driver::Assign(index, position)) => {
                let Connection::Assign { assignments } = &connections[index] else {
                    unreachable!("an assignment driver points at an assignment");
                };
                self.bit_expr(pass, &assignments[position].source)
            }
            // The output of a black box is a variable of its own, which the
            // two sides share.
            Some(Driver::BlackBox(instance, output)) => self.black_box_lits[instance][output],
            Some(Driver::Pin(instance, pin_name)) => {
                let Instance {
                    cell, cell_name, ..
                } = self.instances[instance];
                let pin = cell.pin(pin_name).expect("a bound pin belongs to its cell");
                let detail = match pin_function(pin, pin_name, cell_name) {
                    Err(detail) => detail,
                    Ok(Some(function)) => return self.cell_expr(pass, instance, function, 0),
                    Ok(None) => format!("pin `{pin_name}` of cell `{cell_name}` has no function"),
                };
                pass.report(self.unsupported(instance, detail));
                Lit::ZERO
            }
            None => {
                pass.report(Diagnostic::new(
                    DiagnosticKind::UndrivenNet,
                    Some(self.side),
                    Self::bit_name(&self.flat, bit),
                    "a compared cone reads this bit and nothing drives it",
                ));
                Lit::ZERO
            }
        }
    }

    fn gate(&self, pass: &mut Pass<'_>, gate: Gate, inputs: &[Signal]) -> Lit {
        let mut lits = inputs.iter().map(|&input| self.signal(pass, input));
        let mut folded = lits.next().unwrap_or(Lit::ZERO);
        // A `not` or a `buf` reads its one input: the loop does not run.
        for lit in lits.collect::<Vec<_>>() {
            folded = match gate {
                Gate::And | Gate::Nand => pass.and(folded, lit),
                Gate::Or | Gate::Nor => pass.or(folded, lit),
                Gate::Xor | Gate::Xnor => pass.xor(folded, lit),
                Gate::Buf | Gate::Not => folded,
            };
        }
        match gate {
            Gate::Nand | Gate::Nor | Gate::Xnor | Gate::Not => !folded,
            Gate::And | Gate::Or | Gate::Xor | Gate::Buf => folded,
        }
    }

    fn bit_expr(&self, pass: &mut Pass<'_>, expr: &BitExpr) -> Lit {
        match expr {
            BitExpr::Const(value) => literal(*value),
            BitExpr::Net(bit) => self.signal(pass, Signal::Net(*bit)),
            BitExpr::Not(operand) => !self.bit_expr(pass, operand),
            BitExpr::And(lhs, rhs) => {
                let (lhs, rhs) = (self.bit_expr(pass, lhs), self.bit_expr(pass, rhs));
                pass.and(lhs, rhs)
            }
            BitExpr::Or(lhs, rhs) => {
                let (lhs, rhs) = (self.bit_expr(pass, lhs), self.bit_expr(pass, rhs));
                pass.or(lhs, rhs)
            }
            BitExpr::Xor(lhs, rhs) => {
                let (lhs, rhs) = (self.bit_expr(pass, lhs), self.bit_expr(pass, rhs));
                pass.xor(lhs, rhs)
            }
            BitExpr::Mux(select, then, otherwise) => {
                let select = self.bit_expr(pass, select);
                let then = self.bit_expr(pass, then);
                let otherwise = self.bit_expr(pass, otherwise);
                let (then, otherwise) = (pass.and(select, then), pass.and(!select, otherwise));
                pass.or(then, otherwise)
            }
        }
    }

    /// A Liberty expression of the cell of `instance`. `depth` counts the
    /// pin functions entered on the way, to stop at a pin that reads itself.
    fn cell_expr(&self, pass: &mut Pass<'_>, instance: usize, expr: &Expr, depth: usize) -> Lit {
        match expr {
            Expr::Const(value) => literal(*value),
            Expr::Ref(name) => self.reference(pass, instance, name, depth),
            Expr::Not(operand) => !self.cell_expr(pass, instance, operand, depth),
            Expr::And(lhs, rhs) => {
                let lhs = self.cell_expr(pass, instance, lhs, depth);
                let rhs = self.cell_expr(pass, instance, rhs, depth);
                pass.and(lhs, rhs)
            }
            Expr::Or(lhs, rhs) => {
                let lhs = self.cell_expr(pass, instance, lhs, depth);
                let rhs = self.cell_expr(pass, instance, rhs, depth);
                pass.or(lhs, rhs)
            }
            Expr::Xor(lhs, rhs) => {
                let lhs = self.cell_expr(pass, instance, lhs, depth);
                let rhs = self.cell_expr(pass, instance, rhs, depth);
                pass.xor(lhs, rhs)
            }
        }
    }

    /// What a name in an expression of the cell of `instance` stands for: a
    /// state variable, the function of another pin, or the bit tied to an
    /// input pin.
    fn reference(&self, pass: &mut Pass<'_>, instance: usize, name: &str, depth: usize) -> Lit {
        let Instance {
            cell,
            cell_name,
            ref pins,
            first_state,
            ..
        } = self.instances[instance];
        let detail = match cell.resolve(name) {
            Some(Reference::State(model)) => {
                pass.reads_state = true;
                let group = cell
                    .sequential()
                    .iter()
                    .position(|group| std::ptr::eq(group, model))
                    .expect("a state symbol resolves to a group of its cell");
                let state = self.state_lits[first_state + group];
                return if model.symbols()[0] == name {
                    state
                } else {
                    !state
                };
            }
            Some(Reference::Pin(pin)) => match pin_function(pin, name, cell_name) {
                Err(detail) => detail,
                Ok(Some(_)) if depth >= cell.pins().count() => {
                    format!("the function of pin `{name}` of cell `{cell_name}` reads itself")
                }
                Ok(Some(function)) => return self.cell_expr(pass, instance, function, depth + 1),
                Ok(None) if pin.direction() != Some(liberty::Direction::Input) => {
                    format!("pin `{name}` of cell `{cell_name}` has no function")
                }
                Ok(None) => match pins.get(name) {
                    Some(&signal) => return self.signal(pass, signal),
                    None => format!("input pin `{name}` of cell `{cell_name}` is not connected"),
                },
            },
            None => format!("cell `{cell_name}` has no pin or state `{name}`"),
        };
        pass.report(self.unsupported(instance, detail));
        Lit::ZERO
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aig::Node;
    use std::cell::Cell;

    thread_local! {
        pub(super) static SWEEP_CALLS: Cell<usize> = const { Cell::new(0) };
    }

    const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
    const GATE_CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
    const ADDER8_GOLD: &str = include_str!("../fixtures/lec/adder8_gold.v");
    const ADDER8_GATE: &str = include_str!("../fixtures/lec/adder8_gate.v");
    const ADDER8_BUG: &str = include_str!("../fixtures/lec/adder8_bug.v");

    /// The product of two netlists that match at every key point.
    fn product<'a>(
        gold: &'a Design,
        gold_cells: &'a Library,
        gate: &'a Design,
        gate_cells: &'a Library,
    ) -> Product<'a> {
        let side = |design, library| Netlist {
            design,
            library,
            top: None,
        };
        let (gold, gate) = (side(gold, gold_cells), side(gate, gate_cells));
        let mut diagnostics = Vec::new();
        let product = Product::build(&gold, &gate, &Options::default(), &mut diagnostics);
        product.unwrap_or_else(|| panic!("{diagnostics:?}"))
    }

    /// The endpoints whose two sides are not one word of literals.
    fn apart<'p>(product: &'p Product<'_>) -> Vec<&'p str> {
        let apart = |probe: &&Probe| probe.gold != probe.gate;
        let name = |probe: &'p Probe| probe.endpoint.name.as_str();
        product.probes.iter().filter(apart).map(name).collect()
    }

    #[test]
    fn settling_registers_reuses_the_input_logic_of_their_shared_clear() {
        let design = Design::parse(
            "module m (input clk, input rst_n, input en, input d, output either);
                wire cdn, q0, q1;
                and (cdn, rst_n, en);
                dfqr r0 (.CP(clk), .D(d), .CDN(cdn), .Q(q0));
                dfqr r1 (.CP(clk), .D(d), .CDN(cdn), .Q(q1));
                or (either, q0, q1);
            endmodule",
        )
        .unwrap();
        let cells = Library::parse(GATE_CELLS).unwrap();
        let netlist = Netlist {
            design: &design,
            library: &cells,
            top: None,
        };
        let mut diagnostics = Vec::new();
        let mut lowering = Lowering::new(
            &netlist,
            Side::Gold,
            Hierarchy::Netlist(&[]),
            &mut diagnostics,
        )
        .unwrap();
        let cdn = lowering.module.net("cdn").unwrap().bits().next().unwrap();
        let either = lowering
            .module
            .net("either")
            .unwrap()
            .bits()
            .next()
            .unwrap();
        let mut aig = Aig::new();
        lowering.restart(|_| aig.new_input());
        lowering.state_lits.fill(Lit::ONE);
        let clear_net = lowering.lower_bit(&mut aig, &mut diagnostics, cdn);
        for state in 0..2 {
            // At least one register still holds one. The OR folds to one
            // until both registers show the value allowed by the clear.
            assert_eq!(
                lowering.lower_bit(&mut aig, &mut diagnostics, either),
                Lit::ONE
            );
            let [clear, preset] = lowering.asynchronous(&mut aig, &mut diagnostics, state);
            assert_eq!((clear, preset), (Some(!clear_net), None));
            lowering.settle_state(state, clear_net);
            assert_eq!(lowering.values[cdn.index() as usize], Some(clear_net));
        }
        assert_eq!(
            lowering.lower_bit(&mut aig, &mut diagnostics, either),
            clear_net
        );
        lowering.restart(|_| Lit::ONE);
        assert_eq!(
            lowering.lower_bit(&mut aig, &mut diagnostics, cdn),
            Lit::ONE
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn checker_skips_sweeping_only_when_every_endpoint_word_matches() {
        let source = "module m (input a, input b, output both, output [1:0] y);
            and (both, a, b);
            assign y[1] = a;
            assign y[0] = b;
        endmodule";
        let library = Library::parse(GOLD_CELLS).unwrap();
        let gold = Design::parse(source).unwrap();
        let identical = Design::parse(source).unwrap();
        let changed = Design::parse(&source.replace("y[0] = b;", "y[0] = both;")).unwrap();
        let side = |design| Netlist {
            design,
            library: &library,
            top: None,
        };
        SWEEP_CALLS.set(0);
        let report = check(&side(&gold), &side(&identical), &Limits::default());
        assert_eq!(
            report,
            Report::Equivalent {
                registers: Default::default(),
                endpoints: 2,
                constraints: Constraints::default()
            }
        );
        assert_eq!(SWEEP_CALLS.get(), 0);

        // Only the low bit of the second endpoint differs.
        let report = check(&side(&gold), &side(&changed), &Limits::default());
        assert!(matches!(
            report,
            Report::NonEquivalent {
                endpoints: 2,
                differing: 1,
                ..
            }
        ));
        assert_eq!(SWEEP_CALLS.get(), 1);
    }

    #[test]
    fn sweeping_merges_the_sides_of_the_endpoints_that_agree_and_keeps_every_name() {
        let gold_cells = Library::parse(GOLD_CELLS).unwrap();
        let gate_cells = Library::parse(GATE_CELLS).unwrap();
        let gold = Design::parse(ADDER8_GOLD).unwrap();
        for (gate, differing) in [(ADDER8_GATE, &[][..]), (ADDER8_BUG, &["sum", "cout"][..])] {
            let gate = Design::parse(gate).unwrap();
            let mut product = product(&gold, &gold_cells, &gate, &gate_cells);
            // The sides build their sums from different cells, and
            // structural hashing alone merges neither endpoint.
            assert_eq!(apart(&product), ["sum", "cout"]);
            let stats = sweep::sweep(&product.aig, 0).stats;
            assert!(stats.merged > 0, "{stats:?}");

            let lowered = product.aig.nodes().len();
            product.sweep(0, &Budget::default());
            assert_eq!(apart(&product), differing);
            assert!(product.aig.nodes().len() < lowered);
            // Every key point is where it was, under its name: the
            // endpoints in their order, and each input bit an input of the
            // swept graph in the order of its allocation.
            let endpoints: Vec<(&str, usize)> = product
                .probes
                .iter()
                .map(|probe| (probe.endpoint.name.as_str(), probe.gold.len()))
                .collect();
            assert_eq!(endpoints, [("sum", 8), ("cout", 1)]);
            let widths: Vec<(&str, usize)> = product
                .inputs
                .iter()
                .map(|(name, word)| (*name, word.len()))
                .collect();
            assert_eq!(widths, [("a", 8), ("b", 8), ("cin", 1)]);
            let bits = product.inputs.iter().flat_map(|(_, word)| word);
            for (position, bit) in bits.enumerate() {
                assert_eq!(product.aig.nodes()[bit.node_id()], Node::Input);
                assert_eq!(
                    (bit.node_id(), bit.is_complemented()),
                    (position + 1, false)
                );
            }
            assert!(product.states.is_empty());
        }
    }

    #[test]
    fn sweeping_refutes_a_candidate_that_simulation_proposes_for_an_endpoint() {
        let cells = Library::parse(GOLD_CELLS).unwrap();
        let gold = Design::parse(
            "module m (input [6:0] a, output y);
                and (y, a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
            endmodule",
        )
        .unwrap();
        let gate = Design::parse("module m (input [6:0] a, output y); assign y = 1'b0; endmodule")
            .unwrap();
        let mut product = product(&gold, &cells, &gate, &cells);
        let [Probe { gold, gate, .. }] = &product.probes[..] else {
            panic!("the pair has one endpoint");
        };
        let (conjunction, zero) = (gold[0], gate[0]);
        assert_eq!(zero, Lit::ZERO);

        // The 64 samples of seed 1 miss the one assignment that sets the
        // conjunction of the seven inputs, so that simulation proposes the
        // gold side of the endpoint for a merge into the gate side. They
        // also fail to separate two gates further down the chain.
        let classes = product.aig.simulation_classes(1);
        assert!(classes.contains(&vec![Lit::ZERO, conjunction]));
        assert_eq!(classes.iter().map(Vec::len).sum::<usize>(), 4);
        let stats = sweep::sweep(&product.aig, 1).stats;
        assert_eq!((stats.merged, stats.refuted), (0, 2));

        // The solver refutes both proposals, and the two sides stay apart.
        product.sweep(1, &Budget::default());
        assert_eq!(apart(&product), ["y"]);
        let [Probe { gold, gate, .. }] = &product.probes[..] else {
            panic!("the pair has one endpoint");
        };
        assert_eq!(gate[0], Lit::ZERO);
        assert!(matches!(
            product.aig.nodes()[gold[0].node_id()],
            Node::And(..)
        ));
    }

    #[test]
    fn a_merge_forced_on_the_sweep_hides_a_difference_from_the_checker_and_not_from_a_certificate()
    {
        let cells = Library::parse(GOLD_CELLS).unwrap();
        let gold =
            Design::parse("module m (input a, input b, output y); assign y = a & b; endmodule")
                .unwrap();
        let gate =
            Design::parse("module m (input a, input b, output y); assign y = a | b; endmodule")
                .unwrap();
        let side = |design| Netlist {
            design,
            library: &cells,
            top: None,
        };
        let (limits, options) = (Limits::default(), Options::default());
        let differs =
            |report: &Report| matches!(report, Report::NonEquivalent { differing: 1, .. });

        // The outputs differ, and the checker and the certifying call both
        // say so.
        assert!(differs(&check(&side(&gold), &side(&gate), &limits)));
        assert!(differs(
            &certify(&side(&gold), &side(&gate), &options).unwrap_err()
        ));

        // One wrong merge. The gate side is the complement of an AND, the
        // gold side an AND: the first is merged, complemented, into the
        // second, so that both sides of the output become one literal.
        let product = product(&gold, &cells, &gate, &cells);
        let [Probe {
            gold: gold_side,
            gate: gate_side,
            ..
        }] = &product.probes[..]
        else {
            panic!("the pair has one endpoint");
        };
        sweep::force_merge(!gate_side[0], !gold_side[0]);

        // The sweep folds the output's XOR to the constant 0, and the word of
        // the checker is now that the pair is equivalent.
        assert_eq!(
            check(&side(&gold), &side(&gate), &limits),
            Report::Equivalent {
                registers: Default::default(),
                endpoints: 1,
                constraints: Constraints::default()
            }
        );
        // The certificate is built on the graph before the sweep. It finds
        // the difference, so the call gives no certificate and no verdict of
        // that kind.
        let outcome = certify(&side(&gold), &side(&gate), &options);
        sweep::release_merges();
        let Err(report) = outcome else {
            panic!("a forced merge gave a certificate for a difference");
        };
        assert!(differs(&report), "{report:?}");
    }

    #[test]
    fn a_certificate_the_checker_rejects_is_an_error_and_not_a_verdict() {
        let cells = Library::parse(GOLD_CELLS).unwrap();
        let gold = Design::parse(
            "module m (input a, input b, input c, output y); assign y = (a & b) | (a & c); endmodule",
        )
        .unwrap();
        let gate = Design::parse(
            "module m (input a, input b, input c, output y); assign y = a & (b | c); endmodule",
        )
        .unwrap();
        let side = |design| Netlist {
            design,
            library: &cells,
            top: None,
        };
        let limits = Limits::default();
        let certificate = certify(&side(&gold), &side(&gate), &Options::default()).unwrap();
        assert_eq!(rup::check(&certificate.cnf, &certificate.proof), Ok(()));

        // The refutation with every lemma dropped claims its contradiction
        // without deriving it.
        let mut broken = certificate.clone();
        broken.proof = Proof::new();
        broken.proof.add(&[]);
        let report = checked(broken.clone(), &limits).unwrap_err();
        assert_eq!(
            report,
            Report::Unknown {
                total: 1,
                truncated: false,
                diagnostics: vec![Diagnostic {
                    kind: DiagnosticKind::CertificateRejected,
                    side: None,
                    name: String::new(),
                    detail: "the proof checker rejected the certificate: proof step 0: lemma lacks the RUP property"
                        .to_owned(),
                }],
                limit: None,
                constraints: Constraints::default(),
            }
        );
        // The report cuts that diagnostic at the limit like any other.
        let Report::Unknown { truncated, .. } = checked(
            broken,
            &Limits {
                diagnostics: 0,
                ..limits
            },
        )
        .unwrap_err() else {
            panic!("a rejected certificate gives no verdict");
        };
        assert!(truncated);
    }

    #[test]
    fn a_multiplier_certificate_uses_the_equalities_of_the_nodes_below_its_outputs() {
        // One 7x7 multiplier from two sets of gates. Its miter alone takes the
        // solver over 13,000 conflicts and as many proof steps, which the
        // checker needs seconds for in a release build and far longer here.
        let cells = Library::parse(GOLD_CELLS).unwrap();
        let gold = Design::parse(include_str!("../fixtures/lec/multiplier7_gold.v")).unwrap();
        let gate = Design::parse(include_str!("../fixtures/lec/multiplier7_gate.v")).unwrap();
        let side = |design| Netlist {
            design,
            library: &cells,
            top: None,
        };
        let certificate = certify(&side(&gold), &side(&gate), &Options::default()).unwrap();
        assert_eq!(certificate.basis(), Basis::Solver);
        assert_eq!(rup::check(&certificate.cnf, &certificate.proof), Ok(()));
        let (conflicts, steps) = (
            certificate.stats().conflicts,
            certificate.proof.steps().len(),
        );
        assert!(conflicts < 2_000, "{conflicts} conflicts");
        assert!(steps < 2_000, "{steps} proof steps");
    }

    #[test]
    fn a_certificate_carries_the_search_counts_of_the_solver_that_refuted_it() {
        let cells = Library::parse(GOLD_CELLS).unwrap();
        let gold = Design::parse(
            "module m (input a, input b, input c, output y); assign y = (a & b) | (a & c); endmodule",
        )
        .unwrap();
        let gate = Design::parse(
            "module m (input a, input b, input c, output y); assign y = a & (b | c); endmodule",
        )
        .unwrap();
        let side = |design| Netlist {
            design,
            library: &cells,
            top: None,
        };
        let options = Options::default();

        // The solver refuted this miter, so its counts are on the certificate.
        let certificate = certify(&side(&gold), &side(&gate), &options).unwrap();
        assert_eq!(certificate.basis(), Basis::Solver);
        assert_eq!(
            certificate.stats(),
            sat::Stats {
                conflicts: 5,
                decisions: 3,
                propagations: 46,
            }
        );

        // A netlist against itself is settled without a query, so no search.
        let same = certify(&side(&gold), &side(&gold), &options).unwrap();
        assert_eq!(same.basis(), Basis::StructuralHashing);
        assert_eq!(same.stats(), sat::Stats::default());
    }
}
