//! Sequential equivalence by `k`-induction.
//!
//! [`check`] proves, or refutes, that two netlists agree on every primary
//! output in every cycle of every trace from reset. It lowers the netlists
//! by the rules of [`crate::seq`]: the same cycles, reset, flip-flop model
//! and supported designs as the bounded check, [`crate::seq::check`]. A
//! difference is reported only with a witness that replays from reset, as
//! there.
//!
//! # The proof
//!
//! The method is temporal induction, after Sheeran, Singh and Stålmarck,
//! *Checking Safety Properties Using Induction and a SAT-Solver* (FMCAD
//! 2000), on the property that the outputs agree in a cycle. For a depth
//! `k` it has two halves:
//!
//! - **Base case.** From reset, the outputs agree in cycles `0` to `b - 1`
//!   on every input sequence. This is the bounded check at depth `b - 1`.
//!   Here `b` is `k`, or `k + r` when the step is strengthened and the reset
//!   is held for `r` cycles (see Strengthening below).
//! - **Step.** Starting from any state of the two netlists, reachable or
//!   not, if the outputs agree in cycles `0` to `k - 1`, they agree in
//!   cycle `k`.
//!
//! A run from reset that first differs at cycle `n >= k` ends with `k + 1`
//! cycles in which the outputs agree in the first `k` and differ in the
//! last. The step therefore rules out a first difference at cycle `b` or
//! later, and the base case every one before. [`check`] tries `k = 1, 2, ...` up to
//! [`Options::max_k`] and reports the first `k` at which both halves hold.
//!
//! # Reset after release
//!
//! As for the bounded check, the reset port is a free input once the cycles
//! in which it is held are over. The step leaves it free in every cycle,
//! and the simulation of the candidate equalities holds it as given, so a
//! proof covers a reset asserted at any time.
//!
//! # Held inputs and ignored ports
//!
//! [`Options::held`] and [`Options::ignored`] are those of
//! [`crate::seq::check`], and the hold is kept wherever the check asks the
//! solver: in every cycle of the base case, in every cycle of the step,
//! which starts from any state and leaves the reset free but keeps the
//! hold, and in the simulation that proposes the register equalities, which
//! evaluates the unrolling from reset on inputs that are held where given.
//! A proof is therefore a statement about the netlists with the hold, and
//! the report and its [`Certificate`] state them in their
//! [`Constraints`].
//!
//! # Strengthening
//!
//! Plain induction fails when a state that no trace reaches lets the
//! outputs agree for `k` cycles and differ in the next. Such a failed step
//! is no difference, but it leaves the check with [`Report::Unknown`] once
//! `k` reaches its limit. With [`Options::strengthen`], the default, the
//! step also assumes two things that every run from reset satisfies:
//!
//! - **Distinct states.** The `k + 1` states of the step are all different.
//!   The state of a cycle is the value every register of both sides holds
//!   at its start, the two sides taken together: a cycle differs from
//!   another when any register of either side differs. The reset is a
//!   condition on the inputs of the first `r` cycles, not on a state, so a
//!   repeated state can be cut out of a run only from cycle `r` on: if cycles
//!   `i < j` share a state and `i >= r`, dropping cycles `i` to `j - 1`
//!   leaves a run from reset that differs earlier. Before cycle `r` the cut
//!   could move a free reset value into a cycle that must hold the reset. A
//!   shortest run to a difference therefore repeats no state from cycle `r`
//!   on. If it differs at `n >= k + r`, its last `k + 1` states are all
//!   different and it refutes the step; if earlier, the base case of
//!   `k + r` cycles finds it. The assumption may be unsatisfiable, when
//!   there are fewer than `k + 1` states: then no shortest run reaches cycle
//!   `k + r`, and the base case alone is the proof.
//!
//!   The solver is not given all `k (k + 1) / 2` pairs at once. A step is
//!   first solved without any. When its model repeats a state, the pairs of
//!   cycles that repeat in that model are assumed distinct and the step is
//!   solved again, until it has no model or one whose states are all
//!   different. A pair once assumed stays assumed in the later steps. Each
//!   answer is the one the full set of pairs would give, since a model with
//!   distinct states satisfies all of them and a formula with no model has
//!   none with more assumed.
//! - **Equalities.** A register of the reference netlist and a register of
//!   the netlist under test that hold the same value, or complementary
//!   values, in every cycle of every trace from reset, or such a register
//!   and a named net of the other side: a net that no register of its own
//!   side is, as a retimed netlist needs. Between two registers the value
//!   is the one each holds at the start of the cycle; beside a net it is
//!   the one the register shows in the cycle, once its controls have
//!   acted, which is what the net reads. Simulation proposes them: the
//!   unrolling from reset is evaluated on 64 pseudorandom input traces over
//!   its first 16 cycles, and every pair that agrees in each of those
//!   cycles is a candidate. A candidate is assumed only once it is proved
//!   (the argument above, applied to the outputs and the equalities
//!   together, covers them too). At each `k` the candidates that hold from
//!   reset in the base cycles are kept while their own step holds under the
//!   assumptions of the whole set, until the set stops changing; only what
//!   remains is assumed and reported. A candidate that a trace from reset
//!   refutes, or that the step does not prove at the final `k`, is dropped,
//!   and the report counts the drops. No verdict rests on simulation.
//!
//! # Retimed netlists
//!
//! Retiming moves a register across combinational logic, after Leiserson
//! and Saxe, *Retiming Synchronous Circuitry* (Journal of Algorithms, 1991):
//! forward, a register before a gate becomes one after it, and two that
//! feed a gate may become one; backward, one after a gate becomes one
//! before each of its inputs. The outputs of the two netlists agree in
//! every cycle, and no register of one holds what a register of the other
//! does, so register equalities alone leave the step unproved. What does
//! hold is a register against a net: `ra & rb` against a register that
//! holds the same, as its complement, or the other way round. The method
//! is that of van Eijk, *Sequential Equivalence Checking without State
//! Space Traversal* (DATE 1998), where correspondences are assumed of one
//! another and proved together, with the correspondences taken from
//! simulation and among nets as well as registers. The nets are the named
//! nets of each side but its input ports, in declaration order and a bit of
//! a bus at a time. Candidate cones are checked with distinct clock-port
//! bits and clock-gate latch state before unrolling. Nets that depend on either, or
//! have an undriven bit, a loop or a pin with no function, are excluded.
//! So are constants, nets that stay at one value on every simulated trace,
//! and nets that carry the value a register of their side shows, directly
//! or complemented. The last case names that register, which the
//! register equalities already pair. A net that is an earlier net or its
//! complement is left out the same way.
//!
//! The fixtures are `retime_fwd_gold.v` against `retime_fwd_gate.v`, where
//! two enabled registers and the AND after them face one register holding
//! the AND, and `retime_bwd_gold.v` against `retime_bwd_gate.v`, where a
//! register holding `s1 & y` faces two registers and the AND after them.
//! Each is proved at `k = 1` by one equality of a register with a net, and
//! plain induction proves neither at any small depth. The copies
//! `retime_fwd_bug.v` and `retime_bwd_bug.v` lost the enable of a register
//! the retiming created, and part with a witness that replays.
//!
//! # Verdicts
//!
//! [`Report::Equivalent`] names `k` and lists the proved equalities, cut
//! at [`Limits::equalities`]. [`Report::NonEquivalent`] carries the witness
//! of the bounded check: the first cycle and output that differ, and the
//! inputs of every cycle from the first. [`Report::Unknown`] names the
//! limit `k` reached when the step failed at every `k` up to it, or `k = 0`
//! when no `k` was tried: with diagnostics when the netlists could not be
//! compared, and without any when [`Options::max_k`] is 0. When the step
//! failed, the outputs agree from reset in every cycle before
//! `base_cycles`, and `unproved` lists the registers of either side that no
//! equality was proved for at that `k`, cut at [`Limits::unproved`]. The
//! equalities behind this list are proved without assuming that the outputs
//! agree, since the step did not show that they do. A register leaves the
//! list when a proved equality names it as a register. An equality with a
//! net names the one register it pairs and none behind the net: while
//! `ra & rb == rp` is proved, `rp` leaves the list and `ra` and `rb` stay
//! in it, since nothing was proved of them on their own.
//!
//! # Candidates
//!
//! A register of each side with one name lead the list, where simulation
//! does not tell them apart: a limit must not cut the pairs a comparison by
//! name would make, and there is at most one for each register. When the
//! limit cut the list, each `k` first tries these pairs alone, and takes
//! them when the outputs follow; otherwise it goes on with the whole list.
//! Of the rest, simulation proposes the register equalities first, then a register of
//! the reference netlist against a net of the netlist under test, then the
//! other way round, each side in register order and then in the order of
//! its nets, equal before complemented. A net that is the same function of
//! the inputs and state elements as a register or an earlier net of its
//! side, or its complement, is left out. At most [`Limits::candidates`] are
//! kept, the first in that order; `dropped` counts the candidates kept that
//! the proof did not, and `candidates_cut` says whether the limit left
//! some out, of a witness as of a proof or an inconclusive report.
//!
//! # Sweeping
//!
//! Two netlists of one design differ in structure, and a query over their
//! unrollings can be hard only because the solver has to find the equal
//! nodes inside them. Each formula is therefore swept
//! ([`crate::lec::sweep`]) as it grows: simulation proposes pairs of nodes,
//! the solver proves them, and what it proves stays for the queries and the
//! cycles that follow. A step sweeps under what it assumes, and is built
//! again when the set it assumes shrinks. The lemmas of a sweep open the
//! refutations of the certificate, which takes from them those each part
//! rests on. A sweep changes no verdict.
//!
//! # Certificate
//!
//! An `Equivalent` report carries a [`Certificate`]: for the outputs and
//! for each reported equality, the base formula and the step formula, each
//! a CNF whose last clause is the negation of what it shows, with a DRAT
//! refutation that [`rup::check`] accepted before the report was returned.
//! The step of every part assumes the same things: no difference and every
//! reported equality in the cycles before the last, and distinct states for
//! the pairs of cycles the search assumed distinct
//! ([`Certificate::state_pairs`]), which may be none. So
//! each equality the proof assumes is itself proved from reset and by its
//! own step. A refutation that the checker rejects is an error and not a
//! verdict: [`Report::Unknown`] with a [`DiagnosticKind::CertificateRejected`]
//! diagnostic.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::rup;
//! use formal_lec::seq::induction::{self, Report};
//! use formal_lec::seq::{Polarity, Reset};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( INV ) {
//!             pin ( A ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "!A"; }
//!         }
//!         cell ( DFFR ) {
//!             ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "!RN"; }
//!             pin ( D ) { direction : input; }
//!             pin ( CK ) { direction : input; }
//!             pin ( RN ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!         cell ( DFFS ) {
//!             ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; preset : "!SN"; }
//!             pin ( D ) { direction : input; }
//!             pin ( CK ) { direction : input; }
//!             pin ( SN ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! // A register, and the same register held complemented.
//! let gold = "module m (input clk, input rst_n, input d, output q);
//!     DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
//! endmodule";
//! let gate = "module m (input clk, input rst_n, input d, output q);
//!     wire n, qn;
//!     INV i0 (.A(d), .Y(n));
//!     DFFS r (.D(n), .CK(clk), .SN(rst_n), .Q(qn));
//!     INV i1 (.A(qn), .Y(q));
//! endmodule";
//! let (gold, gate) = (Design::parse(gold).unwrap(), Design::parse(gate).unwrap());
//! let side = |design| Netlist { design, library: &library, top: None };
//! let options = induction::Options {
//!     reset: Some(Reset { input: "rst_n", polarity: Polarity::ActiveLow, cycles: 1 }),
//!     ..induction::Options::default()
//! };
//! let report = induction::check(&side(&gold), &side(&gate), &options);
//! let Report::Equivalent { k, equalities, certificate, .. } = &report else {
//!     panic!("{report:?}")
//! };
//! // One cycle of the base case and a one-step induction prove it, with
//! // the two registers equal as complements.
//! assert_eq!(*k, 1);
//! assert_eq!(equalities.iter().map(|e| (e.gold.as_str(), e.gate.as_str(), e.complemented)).collect::<Vec<_>>(), [("r", "r", true)]);
//! assert_eq!(rup::check(certificate.step().cnf(), certificate.step().proof()), Ok(()));
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use serde::{Deserialize, Serialize};

use super::{placeholders, Formula, InitialState, Product, Reset, Start};
use crate::aig::{Aig, Lit, Node};
use crate::frontend::verilog::{Bit, Direction};
use crate::lec::sweep::Incremental;
use crate::lec::{self, Constraints, Diagnostic, DiagnosticKind, Held, Netlist, Side};
use crate::limit::{Budget, Limit, Phase, Snapshot};
use crate::rup::{self, Rejection};
use crate::sat::{self, Cnf, Proof, SolveResult};
use crate::trim::Trace;

/// How many cycles from reset the simulation of the candidate equalities
/// evaluates.
const SIMULATED_CYCLES: usize = 16;

/// The seed of that simulation. Fixed, so the candidates do not depend on
/// the run.
const SIMULATION_SEED: u64 = 0x5eed;

/// How many entries of each bounded list a [`Report`] carries, and how many
/// candidate equalities simulation proposes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most cycles of input values a witness lists.
    pub cycles: usize,
    /// The most equalities a report lists.
    pub equalities: usize,
    /// The most unproved registers a report lists.
    pub unproved: usize,
    /// The most candidate equalities simulation proposes. The first in the
    /// order of the module documentation are kept, and the report says
    /// when some were left out.
    pub candidates: usize,
    /// The most diagnostics a report lists.
    pub diagnostics: usize,
}

impl Default for Limits {
    /// Witness cycles 16, equalities 64, unproved registers 64,
    /// candidates 1024 and diagnostics 32.
    fn default() -> Self {
        Self {
            cycles: 16,
            equalities: 64,
            unproved: 64,
            candidates: 1024,
            diagnostics: 32,
        }
    }
}

/// How [`check`] runs a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The reset that every compared trace starts with, as for
    /// [`crate::seq::check`]. `None` asserts none, so every register starts
    /// free.
    pub reset: Option<Reset<'a>>,
    /// The largest `k` tried. The default is 16. A limit of 0 tries no `k`.
    pub max_k: usize,
    /// Whether the step assumes distinct states and the equalities it
    /// proves. Without it the check is plain induction, and no equality
    /// is sought or reported.
    pub strengthen: bool,
    /// The bounds of the report, and of the candidate equalities.
    pub limits: Limits,
    /// The inputs held at a constant in every cycle, as for
    /// [`crate::seq::check`]: in the base case, in the step and in the
    /// simulation that proposes the equalities.
    pub held: &'a [Held<&'a str>],
    /// The ports left out of the comparison, by name, as for
    /// [`crate::seq::check`].
    pub ignored: &'a [&'a str],
    /// The cells or modules whose instances are black boxes, by name, as
    /// for [`crate::seq::check`]. Empty, the default.
    pub black_boxes: &'a [&'a str],
    /// The conflicts the whole run may spend. `None` for no limit. A budget
    /// is one run's: what it has spent stays spent.
    pub budget: Option<&'a Budget>,
}

impl Default for Options<'_> {
    /// The options of [`check`]: no reset, `k` up to 16, strengthening on,
    /// the default [`Limits`], nothing held, nothing ignored and no black
    /// box.
    fn default() -> Self {
        Self {
            reset: None,
            max_k: 16,
            strengthen: true,
            limits: Limits::default(),
            held: &[],
            ignored: &[],
            black_boxes: &[],
            budget: None,
        }
    }
}

/// What an [`Equality`] names on one side.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// A register, by state element name.
    #[default]
    Register,
    /// A named net of the netlist that is no input port, by its declared
    /// name, a bit of a bus with its declared index beside it.
    Net,
}

/// A register or a named net of each side that hold the same value in
/// every cycle of every trace from reset.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Equality {
    /// The register or net of the reference netlist, by state element name
    /// or by declared net name.
    pub gold: String,
    /// The register or net of the netlist under test.
    pub gate: String,
    /// The declared index of the bit, when `gold` names a net declared with
    /// a range. It is apart from the name, since an escaped identifier may
    /// hold brackets: the net `\\a[0] ` is not bit 0 of the bus `a`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gold_bit: Option<i32>,
    /// The same for `gate`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gate_bit: Option<i32>,
    /// Whether they are equal as complements: the gold term holds the
    /// complement of the gate term.
    pub complemented: bool,
    /// Whether `gold` names a register or a net. A report without it, from
    /// before nets were compared, names a register.
    #[serde(default)]
    pub gold_kind: Kind,
    /// Whether `gate` names a register or a net.
    #[serde(default)]
    pub gate_kind: Kind,
}

/// A difference from reset: the witness of [`crate::seq::check`] for the
/// first cycle in which an output differs, in the shape of its report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Witness {
    /// The first cycle in which an output differs.
    pub cycle: usize,
    /// The first output, in the reference netlist's port order, that
    /// differs in that cycle.
    pub output: String,
    /// The value of that output in the reference netlist.
    pub gold: String,
    /// The value of that output in the netlist under test.
    pub gate: String,
    /// The registers that start free on the reference netlist and their
    /// values in cycle 0.
    pub initial_gold: InitialState,
    /// The registers that start free on the netlist under test and their
    /// values in cycle 0.
    pub initial_gate: InitialState,
    /// The inputs of every cycle from the first to the one that differs.
    /// The list is cut at [`Limits::cycles`].
    pub cycles: Vec<BTreeMap<String, String>>,
    /// For each of those cycles, the value of every output pin of every
    /// black box instance, by `instance.pin`, as the bounded check reports
    /// it. Empty, and left out of the JSON, without black boxes.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub black_boxes: Vec<BTreeMap<String, String>>,
    /// Whether `cycles` leaves out some cycles.
    pub truncated: bool,
    /// The inputs held, the ports ignored and the black boxes. Empty, and
    /// left out of the JSON, when there are none.
    #[serde(default, skip_serializing_if = "Constraints::is_empty")]
    pub constraints: Constraints,
    /// Whether [`Limits::candidates`] left candidates out of the search.
    /// Left out of the JSON when it did not.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub candidates_cut: bool,
}

impl Witness {
    /// The witness as the `NonEquivalent` report of the bounded check that
    /// found it.
    pub fn report(&self) -> super::Report {
        super::Report::NonEquivalent {
            cycle: self.cycle,
            output: self.output.clone(),
            gold: self.gold.clone(),
            gate: self.gate.clone(),
            initial_gold: self.initial_gold.clone(),
            initial_gate: self.initial_gate.clone(),
            cycles: self.cycles.clone(),
            black_boxes: self.black_boxes.clone(),
            truncated: self.truncated,
            constraints: self.constraints.clone(),
        }
    }
}

/// A register of one side that no proved equality names: the step assumed
/// nothing about it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Unproved {
    /// The side the register is on.
    pub side: Side,
    /// The register, by state element name.
    pub name: String,
}

/// The outcome of [`check`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// The outputs agree in every cycle of every trace from reset, proved
    /// with a step of `k` transitions and the base case it needs
    /// ([`Certificate::base_cycles`]).
    Equivalent {
        /// The depth of the proof.
        k: usize,
        /// The equalities the proof assumes and proves, in the order
        /// simulation proposed them, cut at [`Limits::equalities`].
        equalities: Vec<Equality>,
        /// Whether `equalities` leaves some out.
        truncated: bool,
        /// How many candidate equalities simulation proposed and the proof
        /// did not keep.
        dropped: usize,
        /// Whether [`Limits::candidates`] left candidates out before the
        /// proof saw them. A report without it, from before the limit,
        /// says no.
        #[serde(default)]
        candidates_cut: bool,
        /// The proofs, one per part. Left out of the JSON, so a report read
        /// back from JSON has none.
        #[serde(skip)]
        certificate: Certificate,
        /// The inputs held and the ports ignored. Empty, and left out of
        /// the JSON, when there are none.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
    },
    /// An output differs, first at `cycle`, from reset. The witness states
    /// the constraints it was found under.
    NonEquivalent(Witness),
    /// No proof and no difference: the step failed at every `k` up to
    /// `k = max_k`, or the netlists could not be compared. Where the base
    /// case holds, it holds under the constraints the report states.
    Unknown {
        /// The largest `k` tried, which is 0 when the netlists could not be
        /// compared at all, or when [`Options::max_k`] is 0.
        k: usize,
        /// How many cycles from reset the base case covered: the outputs
        /// agree in cycles `0` to `base_cycles - 1`. It is 0 when no `k`
        /// was tried, and in a report read from JSON that lacks it.
        #[serde(default)]
        base_cycles: usize,
        /// The registers of either side that no equality was proved for at
        /// `k` without assuming that the outputs agree, in side order then
        /// by name: every register when no `k` was tried, and none when the
        /// netlists could not be compared. A register behind the net of an
        /// equality is in the list. It is cut at [`Limits::unproved`].
        #[serde(default)]
        unproved: Vec<Unproved>,
        /// Whether `unproved` leaves out some registers. It is true in a
        /// report read from JSON that lacks it: the empty list then does not
        /// say that every register was proved.
        #[serde(default = "omitted")]
        unproved_truncated: bool,
        /// Whether [`Limits::candidates`] left candidates out before the
        /// proof saw them. A report without it, from before the limit,
        /// says no.
        #[serde(default)]
        candidates_cut: bool,
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
        /// The inputs held and the ports ignored. Empty, and left out of
        /// the JSON, when there are none.
        #[serde(default, skip_serializing_if = "Constraints::is_empty")]
        constraints: Constraints,
        /// The limit that stopped the proof. `None`, and left out of the
        /// JSON, when no limit did. With it, `k` is the depth the proof had
        /// reached, `base_cycles` the cycles from reset in which the outputs
        /// were shown to agree, and `unproved` is not worked out.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
    },
}

/// Which limit stopped a proof, and in which part of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stopped {
    /// The limit that was hit.
    pub hit: Limit,
    /// What the proof was doing.
    pub phase: Phase,
}

/// The `unproved_truncated` of JSON that has no list of unproved registers.
fn omitted() -> bool {
    true
}

impl Report {
    /// The report as compact JSON. Fields keep their declared order and maps
    /// are sorted by name, so equal reports give equal text.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("a report always serializes")
    }
}

/// One formula with no model, and a refutation of it: a CNF whose clauses
/// define every gate under its units and its last clause, and a DRAT proof
/// that [`rup::check`] accepted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Refutation {
    cnf: Cnf,
    proof: Proof,
}

impl Refutation {
    /// The formula. Its unit clauses are what the proof assumes, and its
    /// last clause is the negation of what the proof shows.
    pub fn cnf(&self) -> &Cnf {
        &self.cnf
    }

    /// The refutation. Its last lemma is empty, and no lemma follows it.
    pub fn proof(&self) -> &Proof {
        &self.proof
    }

    /// The formula in DIMACS.
    pub fn dimacs(&self) -> String {
        lec::text(|out| self.cnf.write_dimacs(out))
    }

    /// The refutation in text DRAT.
    pub fn drat(&self) -> String {
        lec::text(|out| self.proof.write_drat(out))
    }
}

/// A register equality that the proof assumes, with the two refutations
/// that show it holds on every trace from reset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proved {
    /// The equality.
    pub equality: Equality,
    /// From reset, it holds in every cycle of the base case.
    pub base: Refutation,
    /// From any state, under what the step assumes, it holds in cycle `k`.
    pub step: Refutation,
}

/// The proof of an `Equivalent` verdict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    k: usize,
    base_cycles: usize,
    base: Refutation,
    step: Refutation,
    equalities: Vec<Proved>,
    state_pairs: Vec<(usize, usize)>,
    constraints: Constraints,
}

impl Default for Certificate {
    /// No proof, under no constraint: the certificate of a report read back
    /// from JSON.
    fn default() -> Self {
        Self {
            k: 0,
            base_cycles: 0,
            base: Refutation::default(),
            step: Refutation::default(),
            equalities: Vec::new(),
            state_pairs: Vec::new(),
            constraints: Constraints::default(),
        }
    }
}

impl Certificate {
    /// The depth of the proof.
    pub fn k(&self) -> usize {
        self.k
    }

    /// The number of cycles from reset the base case covers: `k`, plus the
    /// cycles the reset is held when the step is strengthened.
    pub fn base_cycles(&self) -> usize {
        self.base_cycles
    }

    /// From reset, the outputs agree in every cycle up to
    /// [`Certificate::base_cycles`] `- 1`. The
    /// formula has no unit clauses, and its last clause says some output
    /// differs in one of those cycles.
    pub fn base(&self) -> &Refutation {
        &self.base
    }

    /// From any state, under what the step assumes, the outputs agree in
    /// cycle `k`.
    pub fn step(&self) -> &Refutation {
        &self.step
    }

    /// Each reported equality with its own base and step, in the order of
    /// the report. Every one of them is assumed by [`Certificate::step`].
    pub fn equalities(&self) -> &[Proved] {
        &self.equalities
    }

    /// The pairs of cycles `(earlier, later)` whose states every step
    /// formula assumes distinct, ordered by `later`, then `earlier`. These
    /// are the pairs that a model of some step repeated during the search, at
    /// most `k (k + 1) / 2` of them. Empty without strengthening.
    pub fn state_pairs(&self) -> &[(usize, usize)] {
        &self.state_pairs
    }

    /// The inputs held and the ports ignored, as they were given. Every
    /// refutation of the certificate is made under them. Empty for an
    /// unconstrained proof.
    pub fn constraints(&self) -> &Constraints {
        &self.constraints
    }

    /// The certificate as compact JSON: the depth, the base cycles, and for each refutation
    /// the variables and clauses of its formula and the lemmas of its
    /// proof, in a fixed order. `constraints` names the inputs held and the
    /// ports ignored, and is left out when there are none.
    pub fn to_json(&self) -> String {
        let count = |proof: &Refutation| Count {
            variables: proof.cnf.num_vars(),
            clauses: proof.cnf.clauses().len(),
            steps: proof.proof.steps().len(),
        };
        let map = CertificateMap {
            verdict: "equivalent",
            k: self.k,
            base_cycles: self.base_cycles,
            base: count(&self.base),
            step: count(&self.step),
            equalities: self
                .equalities
                .iter()
                .map(|proved| ProvedMap {
                    equality: proved.equality.clone(),
                    base: count(&proved.base),
                    step: count(&proved.step),
                })
                .collect(),
            constraints: self.constraints.clone(),
        };
        serde_json::to_string(&map).expect("a certificate always serializes")
    }
}

#[derive(Serialize)]
struct CertificateMap {
    verdict: &'static str,
    k: usize,
    base_cycles: usize,
    base: Count,
    step: Count,
    equalities: Vec<ProvedMap>,
    /// The inputs held and the ports ignored, left out when there are none.
    #[serde(skip_serializing_if = "Constraints::is_empty")]
    constraints: Constraints,
}

#[derive(Serialize)]
struct Count {
    variables: usize,
    clauses: usize,
    steps: usize,
}

#[derive(Serialize)]
struct ProvedMap {
    equality: Equality,
    base: Count,
    step: Count,
}

/// Proves or refutes that `gold` and `gate` agree on every output in every
/// cycle of every trace from reset.
pub fn check(gold: &Netlist<'_>, gate: &Netlist<'_>, options: &Options<'_>) -> Report {
    let bounded = super::Options {
        depth: 0,
        limits: super::Limits::default(),
        reset: options.reset,
        held: options.held,
        ignored: options.ignored,
        black_boxes: options.black_boxes,
        budget: options.budget,
    };
    let budget = options.budget.cloned().unwrap_or_default();
    // What a stopped proof reports: how far it got, and nothing it did not
    // work out.
    let stopped = |phase, k, base_cycles, candidates_cut| Report::Unknown {
        k,
        base_cycles,
        unproved: Vec::new(),
        unproved_truncated: true,
        candidates_cut,
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        constraints: Constraints::given(options.held, options.ignored, options.black_boxes),
        limit: Some(Stopped {
            hit: Limit::Conflicts,
            phase,
        }),
    };
    let publish = |report| budget.publish(Snapshot::Induction(report));
    publish(stopped(Phase::Build, 0, 0, false));
    let mut diagnostics = Vec::new();
    let from_reset = Product::build(
        gold,
        gate,
        &bounded,
        Start::FromReset,
        &budget,
        &mut diagnostics,
    );
    if budget.exhausted() {
        return stopped(Phase::Build, 0, 0, false);
    }
    let Some(mut from_reset) = from_reset else {
        let total = Diagnostic::bound(&mut diagnostics, options.limits.diagnostics);
        return Report::Unknown {
            k: 0,
            base_cycles: 0,
            unproved: Vec::new(),
            unproved_truncated: false,
            candidates_cut: false,
            total,
            truncated: total > diagnostics.len(),
            diagnostics,
            constraints: Constraints::given(options.held, options.ignored, options.black_boxes),
            limit: None,
        };
    };
    let from_any = Product::build(
        gold,
        gate,
        &bounded,
        Start::AnyState,
        &budget,
        &mut diagnostics,
    );
    if budget.exhausted() {
        return stopped(Phase::Build, 0, 0, false);
    }
    let from_any = from_any.expect("a pair that unrolls from reset unrolls from any state");

    let nets = if options.strengthen {
        candidate_nets(&mut from_reset)
    } else {
        [Vec::new(), Vec::new()]
    };
    let mut base = Unrolling::new(from_reset, nets.clone(), &budget);
    let (candidates, named, candidates_cut) = if options.strengthen {
        base.candidates(options.limits.candidates)
    } else {
        (Vec::new(), 0, false)
    };
    base.watch(&candidates);
    let mut step = Unrolling::new(from_any, nets, &budget);
    step.distinct = options.strengthen;
    step.watch(&candidates);
    // The candidates no trace from reset has refuted.
    let mut kept: Vec<usize> = (0..candidates.len()).collect();
    // The candidates the step at the last `k` tried proves, under the set.
    let mut proved: Vec<usize> = Vec::new();
    // The base cycles asked about so far. The simulation may have lowered
    // more cycles than these.
    let mut checked = 0;
    // The cycles the base case needs beyond `k`. Distinct states are assumed
    // soundly only after the reset hold.
    let held = match options.reset {
        Some(reset) if options.strengthen => reset.cycles,
        _ => 0,
    };

    // The cycles from reset in which the outputs are shown to agree.
    let mut agreed = 0;
    for k in 1..=options.max_k {
        publish(stopped(Phase::Base, k, agreed, candidates_cut));
        // The base case: cycles 0 to k + held - 1 from reset.
        while checked < k.saturating_add(held) {
            let cycle = checked;
            checked += 1;
            while base.cycles() <= cycle {
                base.lower();
            }
            let any = base.any[cycle];
            let mut roots = vec![any];
            roots.extend(kept.iter().map(|&index| base.holds[index][cycle]));
            if base.sweep(&roots).is_none() {
                return stopped(Phase::Base, k, agreed, candidates_cut);
            }
            match base.query(&[], any) {
                Some(SolveResult::Sat(model)) => {
                    return difference(base, cycle, model, options.limits, candidates_cut)
                        .unwrap_or_else(|| stopped(Phase::Base, k, agreed, candidates_cut))
                }
                Some(SolveResult::Unsat) => base.assume(!any),
                None => return stopped(Phase::Base, k, agreed, candidates_cut),
            }
            agreed = checked;
            publish(stopped(Phase::Base, k, agreed, candidates_cut));
            if base.drop_refuted(&mut kept, cycle).is_none() {
                return stopped(Phase::Base, k, agreed, candidates_cut);
            }
        }
        // The step: cycles 0 to k from any state.
        while step.cycles() < k + 1 {
            step.lower();
        }
        publish(stopped(Phase::Step, k, agreed, candidates_cut));
        // Where the limit cut the candidates, the registers matched by name
        // are tried first as the whole set: the outputs may follow from
        // them alone, at a fraction of the certificate.
        let matched: Vec<usize> = kept
            .iter()
            .copied()
            .filter(|&index| index < named)
            .collect();
        let mut sets = vec![&kept];
        if candidates_cut && !matched.is_empty() && matched.len() < kept.len() {
            sets.insert(0, &matched);
        }
        let mut proof_found = false;
        for set in sets {
            // What the set proves together with the outputs.
            let Some(set) = step.inductive(k, set, true) else {
                return stopped(Phase::Step, k, agreed, candidates_cut);
            };
            proved = set;
            let assumptions = step.assumptions(k, &proved);
            let Some(result) = step.step_query(k, &assumptions, step.any[k]) else {
                return stopped(Phase::Step, k, agreed, candidates_cut);
            };
            proof_found = matches!(result, SolveResult::Unsat);
            if proof_found {
                break;
            }
        }
        if proof_found {
            publish(stopped(Phase::Certificate, k, agreed, candidates_cut));
            return equivalent(
                (k, checked),
                &proved,
                base,
                step,
                options.limits,
                candidates_cut,
            )
            .unwrap_or_else(|| stopped(Phase::Certificate, k, agreed, candidates_cut));
        }
    }
    // The set above assumed that the outputs agree, which the failed step
    // did not show: the diagnostic names only what holds without it.
    if options.max_k > 0 {
        publish(stopped(
            Phase::Unproved,
            options.max_k,
            agreed,
            candidates_cut,
        ));
        let Some(set) = step.inductive(options.max_k, &kept, false) else {
            return stopped(Phase::Unproved, options.max_k, agreed, candidates_cut);
        };
        proved = set;
    }
    let (unproved, unproved_truncated) = unproved(&step, &proved, options.limits.unproved);
    Report::Unknown {
        k: options.max_k,
        base_cycles: checked,
        unproved,
        unproved_truncated,
        candidates_cut,
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        constraints: step.product.constraints.given.clone(),
        limit: None,
    }
}

/// The registers of either side that no equality of `proved` names, in
/// side order then by name, and whether the list cut at `limit` leaves
/// some out.
fn unproved(step: &Unrolling<'_>, proved: &[usize], limit: usize) -> (Vec<Unproved>, bool) {
    let mut unproved = Vec::new();
    for (side, side_name) in [(0, Side::Gold), (1, Side::Gate)] {
        let registers = &step.product.systems[side].registers;
        let mut named = vec![false; registers.len()];
        for &candidate in proved {
            let candidate = step.candidates[candidate];
            // A net names no register.
            let term = match side_name {
                Side::Gold => candidate.gold,
                Side::Gate => candidate.gate,
            };
            if let Some(index) = term.register() {
                named[index] = true;
            }
        }
        unproved.extend(
            registers
                .iter()
                .zip(named)
                .filter(|(_, named)| !*named)
                .map(|(register, _)| Unproved {
                    side: side_name,
                    name: register.name.clone(),
                }),
        );
    }
    unproved.sort();
    let total = unproved.len();
    unproved.truncate(limit);
    (unproved, total > limit)
}

/// The witness of a difference at `cycle`, read from `model`.
fn difference(
    mut base: Unrolling<'_>,
    cycle: usize,
    model: sat::Model,
    limits: Limits,
    candidates_cut: bool,
) -> Option<Report> {
    let differs = std::mem::take(&mut base.differs[cycle]);
    let (output, model) = base
        .product
        .first_differing(&mut base.formula, &differs, model)?;
    let super::Report::NonEquivalent {
        cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
        black_boxes,
        truncated,
        constraints,
    } = base.product.witness(
        cycle,
        output,
        &model,
        &base.formula,
        super::Limits {
            cycles: limits.cycles,
            ..super::Limits::default()
        },
    )
    else {
        unreachable!("a witness is a NonEquivalent report")
    };
    Some(Report::NonEquivalent(Witness {
        cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
        black_boxes,
        truncated,
        constraints,
        candidates_cut,
    }))
}

/// The `Equivalent` report of a proof at `k`, with whether the limit on
/// candidates left some out. The certificate is built and checked first,
/// and a refutation the checker rejects is no verdict.
fn equivalent(
    (k, base_cycles): (usize, usize),
    proved: &[usize],
    mut base: Unrolling<'_>,
    mut step: Unrolling<'_>,
    limits: Limits,
    candidates_cut: bool,
) -> Option<Report> {
    let certificate = match certificate((k, base_cycles), proved, &mut base, &mut step) {
        Ok(certificate) => certificate,
        Err(Uncertified::Stopped) => return None,
        Err(Uncertified::Rejected(what, rejection)) => {
            let diagnostics = vec![Diagnostic::new(
                DiagnosticKind::CertificateRejected,
                None,
                "",
                format!("the proof checker rejected {what}: {rejection}"),
            )];
            let (unproved, unproved_truncated) = unproved(&step, proved, limits.unproved);
            return Some(Report::Unknown {
                k,
                base_cycles,
                unproved,
                unproved_truncated,
                candidates_cut,
                total: diagnostics.len(),
                truncated: false,
                diagnostics,
                constraints: step.product.constraints.given.clone(),
                limit: None,
            });
        }
    };
    let total = proved.len();
    let equalities: Vec<Equality> = certificate
        .equalities
        .iter()
        .map(|proved| proved.equality.clone())
        .take(limits.equalities)
        .collect();
    let truncated = total > equalities.len();
    Some(Report::Equivalent {
        k,
        equalities,
        truncated,
        dropped: step.candidates.len() - total,
        candidates_cut,
        certificate,
        constraints: step.product.constraints.given.clone(),
    })
}

/// Why a proof has no certificate.
enum Uncertified {
    /// The budget ran out while it was built.
    Stopped,
    /// The checker rejected the refutation of the named part.
    Rejected(String, Rejection),
}

/// The certificate of a proof at `k`: for the outputs and for each equality
/// of `proved`, a base refutation and a step refutation. Every step assumes
/// the same things. `Err` names the part whose refutation was rejected.
fn certificate(
    (k, base_cycles): (usize, usize),
    proved: &[usize],
    base: &mut Unrolling<'_>,
    step: &mut Unrolling<'_>,
) -> Result<Certificate, Uncertified> {
    let budget = base.formula.budget.clone();
    let mut assumptions = step.assumptions(k, proved);
    // The search refuted every part under these pairs or some of them.
    let state_pairs: Vec<(usize, usize)> = step
        .distinct_states
        .apart
        .keys()
        .map(|&(later, earlier)| (earlier, later))
        .collect();
    assumptions.extend(step.distinct_states.apart.values().copied());
    let constraints = step.product.constraints.given.clone();
    // What a base refutation rules out, over the cycles of the base case.
    let disjunction = |unrolling: &mut Unrolling<'_>, lits: &[Lit]| {
        lits.iter().fold(Lit::ZERO, |claim, &lit| {
            unrolling.product.aig.or(claim, lit)
        })
    };
    let names: Vec<String> = proved
        .iter()
        .map(|&index| {
            let equality = step.equality_name(index);
            match equality.gold_bit {
                Some(bit) => format!("bit {bit} of `{}`", equality.gold),
                None => format!("`{}`", equality.gold),
            }
        })
        .collect();
    let mut base_claims: Vec<Lit> = proved
        .iter()
        .map(|&index| {
            let violated: Vec<Lit> = (0..base_cycles)
                .map(|cycle| !base.holds[index][cycle])
                .collect();
            disjunction(base, &violated)
        })
        .collect();
    let any = base.any[..base_cycles].to_vec();
    base_claims.push(disjunction(base, &any));
    let mut step_claims: Vec<Lit> = proved.iter().map(|&index| !step.holds[index][k]).collect();
    step_claims.push(step.any[k]);
    let step_alias = step.aliases(proved);

    let mut base_prover = Refuter::new(
        &base.product.aig,
        &[],
        &base_claims,
        &BTreeMap::new(),
        &budget,
    )?;
    let mut step_prover = Refuter::new(
        &step.product.aig,
        &assumptions,
        &step_claims,
        &step_alias,
        &budget,
    )?;
    let mut parts = Vec::with_capacity(proved.len());
    for (part, &index) in proved.iter().enumerate() {
        let base_proof = base_prover.refute(base_claims[part], || {
            format!("the base case for {}", names[part])
        })?;
        let step_proof = step_prover.refute(step_claims[part], || {
            format!("the step for {}", names[part])
        })?;
        parts.push(Proved {
            equality: step.equality_name(index),
            base: base_proof,
            step: step_proof,
        });
    }
    let base_proof = base_prover.refute(base_claims[proved.len()], || {
        "the base case for the outputs".to_owned()
    })?;
    let step_proof = step_prover.refute(step_claims[proved.len()], || {
        "the step for the outputs".to_owned()
    })?;
    Ok(Certificate {
        k,
        base_cycles,
        base: base_proof,
        step: step_proof,
        equalities: parts,
        state_pairs,
        constraints,
    })
}

/// The refutations of several claims over one graph under one set of
/// assumptions. The formula is swept once ([`Incremental`]) and each claim
/// takes from the lemmas learnt those its own refutation rests on.
struct Refuter<'a> {
    aig: &'a Aig,
    formula: Formula,
    /// The assumptions, as literals of the formula.
    units: Vec<sat::Lit>,
    /// Per variable: the clauses of the formula that define it, each of
    /// which names it first.
    definitions: Vec<Vec<usize>>,
    /// Every clause of the formula and every lemma, with what each rests on.
    trace: Trace,
    /// How many clauses of the formula `trace` holds.
    traced: usize,
}

impl<'a> Refuter<'a> {
    /// A fresh formula over `aig` with `assumptions` as unit clauses, swept
    /// over their cones and those of `claims`.
    fn new(
        aig: &'a Aig,
        assumptions: &[Lit],
        claims: &[Lit],
        alias: &BTreeMap<usize, Lit>,
        budget: &Budget,
    ) -> Result<Self, Uncertified> {
        let mut formula = Formula::on(budget);
        // Every definition is in the formula before the first lemma, and
        // apart from the assumptions, which the formula of the sweep holds
        // in the solver alone.
        let units: Vec<sat::Lit> = assumptions
            .iter()
            .map(|&lit| formula.push(aig, lit))
            .collect();
        let roots: Vec<Lit> = assumptions.iter().chain(claims).copied().collect();
        for &root in &roots {
            formula.push(aig, root);
        }
        let mut trace = Trace::default();
        for clause in formula.cnf.clauses() {
            trace.clause(clause);
        }
        for &unit in &units {
            formula.solver.add_clause(&[unit]);
            trace.clause(&[unit]);
        }
        let traced = formula.cnf.clauses().len();
        let mut lemmas = Vec::new();
        formula
            .sweep(
                &mut Incremental::default(),
                aig,
                &roots,
                alias,
                &mut |lemma| lemmas.push(lemma.to_vec()),
            )
            .ok_or(Uncertified::Stopped)?;
        for lemma in lemmas {
            trace.lemma(&lemma);
        }
        Ok(Self {
            aig,
            formula,
            units,
            definitions: Vec::new(),
            trace,
            traced,
        })
    }

    /// The definitions of every variable under `roots`, the assumptions, and
    /// after them the assumptions and `claim`.
    fn part(&mut self, claim: sat::Lit, lemmas: &[&[sat::Lit]]) -> Cnf {
        let variable = |lit: sat::Lit| lit.to_dimacs().unsigned_abs() as usize - 1;
        let clauses = self.formula.cnf.clauses();
        self.definitions
            .resize(self.formula.cnf.num_vars(), Vec::new());
        // Index the clauses added since the last part.
        let indexed = self
            .definitions
            .iter()
            .filter_map(|ids| ids.last())
            .max()
            .map_or(0, |&id| id + 1);
        for (id, clause) in clauses.iter().enumerate().skip(indexed) {
            self.definitions[variable(clause[0])].push(id);
        }
        let mut seen = vec![false; self.definitions.len()];
        let mut pending: Vec<usize> = lemmas
            .iter()
            .flat_map(|lemma| lemma.iter())
            .chain(&self.units)
            .chain([&claim])
            .map(|&lit| variable(lit))
            .collect();
        let mut needed = BTreeSet::new();
        while let Some(var) = pending.pop() {
            if std::mem::replace(&mut seen[var], true) {
                continue;
            }
            for &id in &self.definitions[var] {
                needed.insert(id);
                pending.extend(clauses[id].iter().map(|&lit| variable(lit)));
            }
        }
        let mut cnf = Cnf::new();
        for id in needed {
            cnf.add_clause(&clauses[id]);
        }
        for &unit in &self.units {
            cnf.add_clause(&[unit]);
        }
        cnf.add_clause(&[claim]);
        cnf
    }

    /// The formula with `claim` as its last clause, and the refutation of it,
    /// returned only if [`rup::check`] accepts it.
    fn refute(&mut self, claim: Lit, what: impl Fn() -> String) -> Result<Refutation, Uncertified> {
        let lit = self.formula.push(self.aig, claim);
        for clause in &self.formula.cnf.clauses()[self.traced..] {
            self.trace.clause(clause);
        }
        self.traced = self.formula.cnf.clauses().len();
        let mut lemmas = Vec::new();
        let result = self
            .formula
            .solver
            .solve_limited(&[lit], &self.formula.budget, |lemma| {
                lemmas.push(lemma.to_vec())
            })
            .ok_or(Uncertified::Stopped)?;
        for lemma in lemmas {
            self.trace.lemma(&lemma);
        }
        if let SolveResult::Sat(_) = result {
            // The search found no model of the claim; the certificate must not.
            return Err(Uncertified::Rejected(what(), Rejection::NoRefutation));
        }
        let lemmas: Vec<Vec<sat::Lit>> = self
            .trace
            .cone(&[!lit])
            .into_iter()
            .map(<[sat::Lit]>::to_vec)
            .collect();
        let borrowed: Vec<&[sat::Lit]> = lemmas.iter().map(Vec::as_slice).collect();
        let cnf = self.part(lit, &borrowed);
        let mut proof = Proof::new();
        for lemma in borrowed {
            proof.add(lemma);
        }
        proof.add(&[!lit]);
        proof.add(&[]);
        rup::check(&cnf, &proof).map_err(|rejection| Uncertified::Rejected(what(), rejection))?;
        Ok(Refutation { cnf, proof })
    }
}

/// A register or a named net of one side that an equality can name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Term {
    /// A register of the side, by index.
    Register(usize),
    /// A net of the side, by its place in the unrolling's list of them.
    Net(usize),
}

impl Term {
    /// The register, when the term is one.
    fn register(self) -> Option<usize> {
        match self {
            Term::Register(index) => Some(index),
            Term::Net(_) => None,
        }
    }

    fn is_net(self) -> bool {
        matches!(self, Term::Net(_))
    }

    /// What the term names in a report.
    fn kind(self) -> Kind {
        match self {
            Term::Register(_) => Kind::Register,
            Term::Net(_) => Kind::Net,
        }
    }
}

/// A candidate equality: a term of the reference netlist and a term of the
/// netlist under test, equal as complements or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Candidate {
    gold: Term,
    gate: Term,
    complemented: bool,
}

/// [`Refuter::refute`] for a caller that sets no limit on the search.
pub(crate) fn refute_unlimited(
    aig: &Aig,
    assumptions: &[Lit],
    claim: Lit,
) -> Result<Refutation, Rejection> {
    Refuter::new(
        aig,
        assumptions,
        &[claim],
        &BTreeMap::new(),
        &Budget::default(),
    )
    .and_then(|mut refuter| refuter.refute(claim, String::new))
    .map_err(|error| match error {
        Uncertified::Rejected(_, rejection) => rejection,
        Uncertified::Stopped => unreachable!("a search without a limit ends"),
    })
}

/// Comparisons learned from repeated states, shared across strengthened
/// queries on one unrolling in increasing order of depth.
#[derive(Default)]
pub(crate) struct DistinctStates {
    /// The pairs of cycles the step assumes distinct, keyed by the later
    /// cycle, then the earlier: the literal that is 1 when their states
    /// differ.
    apart: BTreeMap<(usize, usize), Lit>,
    /// Per cycle, as far as a step has asked: the variables of the formula
    /// that hold its state.
    state_vars: Vec<Vec<sat::Lit>>,
}

impl DistinctStates {
    /// Add only pairs repeated by a model. Leave the final assumptions in
    /// place so the caller can refute exactly the strengthened query.
    pub(super) fn query<'s>(
        &mut self,
        formula: &mut Formula,
        aig: &mut Aig,
        state: impl Fn(usize) -> &'s [Lit],
        k: usize,
        assumptions: &mut Vec<Lit>,
        target: Lit,
    ) -> Option<SolveResult> {
        while self.state_vars.len() <= k {
            let vars = state(self.state_vars.len())
                .iter()
                .map(|&lit| formula.push(aig, lit))
                .collect();
            self.state_vars.push(vars);
        }
        let original = assumptions.len();
        loop {
            assumptions.truncate(original);
            assumptions.extend(self.apart.values().copied());
            match formula.query(aig, assumptions, target) {
                Some(SolveResult::Sat(model)) if self.separate(aig, &state, k, &model) => {}
                result => return result,
            }
        }
    }

    /// The literal that is 1 when the states of cycles `earlier` and
    /// `later` differ. With no register on either side it is the constant
    /// 0, and no two cycles have distinct states.
    fn differ<'s>(
        aig: &mut Aig,
        state: impl Fn(usize) -> &'s [Lit],
        earlier: usize,
        later: usize,
    ) -> Lit {
        state(earlier)
            .iter()
            .zip(state(later))
            .fold(Lit::ZERO, |any, (&a, &b)| {
                let differs = aig.xor(a, b);
                aig.or(any, differs)
            })
    }

    /// Assumes distinct every pair of cycles up to `k` whose states `model`
    /// gives the same value, and says whether there was such a pair. The
    /// state variables of those cycles must be in `state_vars`.
    fn separate<'s>(
        &mut self,
        aig: &mut Aig,
        state: impl Fn(usize) -> &'s [Lit],
        k: usize,
        model: &sat::Model,
    ) -> bool {
        let mut seen: BTreeMap<Vec<bool>, Vec<usize>> = BTreeMap::new();
        let mut repeated = BTreeSet::new();
        for (later, state) in self.state_vars[..=k].iter().enumerate() {
            let value = state.iter().map(|&var| model.value(var)).collect();
            let cycles = seen.entry(value).or_default();
            repeated.extend(cycles.iter().map(|&earlier| (later, earlier)));
            cycles.push(later);
        }
        for &(later, earlier) in &repeated {
            let lit = Self::differ(aig, &state, earlier, later);
            let known = self.apart.insert((later, earlier), lit);
            // A model of the formula keeps every pair it assumes, so each
            // retry adds a pair and the retries end.
            assert!(known.is_none(), "a model repeats a pair assumed distinct");
        }
        !repeated.is_empty()
    }
}

/// A named net of one side that each cycle lowers, for the candidates.
#[derive(Clone, Debug)]
struct Net {
    bit: Bit,
    name: String,
    /// The declared index of the bit, of a net declared with a range.
    index: Option<i32>,
}

/// The named bits that can be read in both the base and step, in declaration
/// order and most significant bit first.
fn candidate_nets(product: &mut Product<'_>) -> [Vec<Net>; 2] {
    let clock = product.clock;
    std::array::from_fn(|side| {
        let system = &mut product.systems[side];
        let lowering = &mut system.lowering;
        let flat = Rc::clone(&lowering.flat);
        // Give each input bit and state element its own placeholder. Cycle
        // lowering aliases the omitted clock-port bits and replaces a clock
        // gate latch with the enable it holds at the upcoming edge.
        let mut aig = Aig::new();
        let ports = placeholders(lowering, &mut aig);
        lowering.state_lits = (0..lowering.states.len())
            .map(|_| aig.new_input())
            .collect();
        for word in &mut lowering.black_box_lits {
            for lit in word.iter_mut() {
                *lit = aig.new_input();
            }
        }
        let mut diagnostics = Vec::new();
        let mut lowered = Vec::new();
        for net in flat
            .nets()
            .iter()
            .filter(|net| net.direction() != Some(Direction::Input))
        {
            for bit in net.bits() {
                let lit = lowering.lower_bit(&mut aig, &mut diagnostics, bit);
                // Shared invalid cones may have been diagnosed at an earlier net.
                if !lowering.tainted(bit) {
                    lowered.push((net, bit, lit));
                }
                diagnostics.clear();
            }
        }

        let clock_bits = clock
            .map(|clock| {
                flat.net(clock.port.name())
                    .expect("a clock port is matched")
            })
            .into_iter()
            .flat_map(|port| port.bits())
            .map(|bit| ports[bit.index() as usize].expect("a port bit has a placeholder"));
        let latches = system.gates.iter().map(|&state| lowering.state_lits[state]);
        let mut depends_on_excluded = vec![false; aig.nodes().len()];
        for lit in clock_bits.chain(latches) {
            depends_on_excluded[lit.node_id()] = true;
        }
        for (id, node) in aig.nodes().iter().enumerate() {
            if let Node::And(lhs, rhs) = node {
                depends_on_excluded[id] =
                    depends_on_excluded[lhs.node_id()] || depends_on_excluded[rhs.node_id()];
            }
        }
        // A net that is the same function of the inputs and state elements
        // as a register or an earlier net, or its complement, adds nothing.
        // Nets that only agree in the simulated cycles are all kept: the
        // step may prove the equality of one and refute that of another.
        let mut seen: BTreeSet<usize> = system
            .registers
            .iter()
            .map(|register| lowering.state_lits[register.state].node_id())
            .collect();
        lowered
            .into_iter()
            .filter(|(_, _, lit)| !depends_on_excluded[lit.node_id()] && seen.insert(lit.node_id()))
            .map(|(net, bit, _)| Net {
                bit,
                name: net.name().to_owned(),
                index: flat.location(bit).and_then(|(_, index)| index),
            })
            .collect()
    })
}

/// The value of a term in each of the simulated cycles, one word of 64
/// traces per cycle.
type Signature = [u64; SIMULATED_CYCLES];

/// One unrolling of the pair, cycle by cycle, with the formula that defines
/// it and the literals each cycle adds.
struct Unrolling<'a> {
    product: Product<'a>,
    formula: Formula,
    candidates: Vec<Candidate>,
    /// Per side: the named nets the candidates may pair.
    nets: [Vec<Net>; 2],
    /// Per side, per net, per cycle: the literal that is 1 when the net is high.
    net_lits: [Vec<Vec<Lit>>; 2],
    /// Whether the step assumes distinct states.
    distinct: bool,
    /// Per cycle: per matched output, the literal that is 1 when it differs.
    differs: Vec<Vec<Lit>>,
    /// Per cycle: the literal that is 1 when any output differs.
    any: Vec<Lit>,
    /// Per cycle: the value each register of both sides holds at its start,
    /// the reference netlist's registers first. The distinct states of the
    /// step and the equalities between two registers read it.
    states: Vec<Vec<Lit>>,
    /// Per cycle: the value each register of both sides shows in the cycle,
    /// once its controls have acted, the reference netlist's registers
    /// first. This is what a register's output net carries, and what an
    /// equality with a net names.
    shown: Vec<Vec<Lit>>,
    /// Per candidate, per cycle: the literal that is 1 when it holds.
    holds: Vec<Vec<Lit>>,
    distinct_states: DistinctStates,
    /// What the formula has swept.
    sweeper: Incremental,
    /// The free state inputs that the facts of the formula hold equal, for
    /// the simulation of the sweep ([`Aig::aliased_classes`]).
    alias: BTreeMap<usize, Lit>,
}

impl<'a> Unrolling<'a> {
    fn new(product: Product<'a>, nets: [Vec<Net>; 2], budget: &Budget) -> Self {
        let net_lits = std::array::from_fn(|side| vec![Vec::new(); nets[side].len()]);
        Self {
            product,
            formula: Formula::on(budget),
            candidates: Vec::new(),
            nets,
            net_lits,
            distinct: false,
            differs: Vec::new(),
            any: Vec::new(),
            states: Vec::new(),
            shown: Vec::new(),
            holds: Vec::new(),
            distinct_states: DistinctStates::default(),
            sweeper: Incremental::default(),
            alias: BTreeMap::new(),
        }
    }

    /// The cycles lowered so far.
    fn cycles(&self) -> usize {
        self.states.len()
    }

    /// Lowers the cycle after those lowered so far.
    fn lower(&mut self) {
        let mut diagnostics = Vec::new();
        self.product.lower_frame(&mut diagnostics);
        assert!(
            diagnostics.is_empty(),
            "a cycle repeats no diagnostic: {diagnostics:?}"
        );
        let (differs, any) = self.product.difference();
        self.differs.push(differs);
        self.any.push(any);
        let state: Vec<Lit> = (0..2)
            .flat_map(|side| self.product.state(side, self.cycles()).iter().copied())
            .collect();
        self.states.push(state);
        let shown: Vec<Lit> = (0..2)
            .flat_map(|side| self.product.systems[side].shown())
            .collect();
        self.shown.push(shown);
        // Read the validated nets as the outputs read them in this cycle.
        let Product { aig, systems, .. } = &mut self.product;
        for (side, system) in systems.iter_mut().enumerate() {
            for (net, lits) in self.nets[side].iter().zip(&mut self.net_lits[side]) {
                lits.push(system.lowering.lower_bit(aig, &mut diagnostics, net.bit));
            }
        }
        debug_assert!(
            diagnostics.is_empty(),
            "validated nets lower: {diagnostics:?}"
        );
        let cycle = self.cycles() - 1;
        let candidates = self.candidates.clone();
        let holds: Vec<Lit> = candidates
            .iter()
            .map(|candidate| self.equality(candidate, cycle))
            .collect();
        for (holds, lit) in self.holds.iter_mut().zip(holds) {
            holds.push(lit);
        }
    }

    /// The value `term` of `side` in `cycle`: of a register, what it shows
    /// once its controls have acted with `output`, and otherwise what it
    /// holds at the start.
    fn literal(&self, side: usize, term: Term, cycle: usize, output: bool) -> Lit {
        match term {
            Term::Register(index) => {
                let offset = if side == 0 {
                    0
                } else {
                    self.product.systems[0].registers.len()
                };
                let values = if output {
                    &self.shown[cycle]
                } else {
                    &self.states[cycle]
                };
                values[offset + index]
            }
            Term::Net(index) => self.net_lits[side][index][cycle],
        }
    }

    /// The literal that is 1 when `candidate` holds in `cycle`. A register
    /// is read by what it shows when a net is involved, since a net reads
    /// that, and otherwise by what it holds at the start of the cycle.
    fn equality(&mut self, candidate: &Candidate, cycle: usize) -> Lit {
        let output = candidate.gold.is_net() || candidate.gate.is_net();
        let gold = self.literal(0, candidate.gold, cycle, output);
        let gate = self.literal(1, candidate.gate, cycle, output);
        let gate = if candidate.complemented { !gate } else { gate };
        !self.product.aig.xor(gold, gate)
    }

    /// The name of `term` of `side` and, of a bit of a bus, its index, as a
    /// report gives them.
    fn term_name(&self, side: usize, term: Term) -> (String, Option<i32>) {
        match term {
            Term::Register(index) => (
                self.product.systems[side].registers[index].name.clone(),
                None,
            ),
            Term::Net(index) => {
                let net = &self.nets[side][index];
                (net.name.clone(), net.index)
            }
        }
    }

    /// The [`Equality`] that `candidate` is, by name.
    fn equality_name(&self, index: usize) -> Equality {
        let candidate = self.candidates[index];
        let (gold, gold_bit) = self.term_name(0, candidate.gold);
        let (gate, gate_bit) = self.term_name(1, candidate.gate);
        Equality {
            gold,
            gold_bit,
            gate,
            gate_bit,
            complemented: candidate.complemented,
            gold_kind: candidate.gold.kind(),
            gate_kind: candidate.gate.kind(),
        }
    }

    /// Gives the unrolling the candidates whose equalities it is to carry,
    /// over the cycles lowered so far and those to come.
    fn watch(&mut self, candidates: &[Candidate]) {
        assert!(
            self.holds.is_empty() && self.candidates.is_empty(),
            "candidates are watched once"
        );
        self.candidates = candidates.to_vec();
        for candidate in candidates {
            let mut holds = Vec::with_capacity(self.cycles());
            for cycle in 0..self.cycles() {
                holds.push(self.equality(candidate, cycle));
            }
            self.holds.push(holds);
        }
    }

    /// The terms of `side` that the candidates pair: its registers, then
    /// its validated nets in declaration order. Skip nets that are constant
    /// in the simulated cycles or stay at one value on every simulated
    /// trace. `word` gives the value of a literal on the simulated traces.
    fn terms(&self, side: usize, word: &impl Fn(Lit) -> u64) -> Vec<Term> {
        let registers = (0..self.product.systems[side].registers.len()).map(Term::Register);
        let nets = (0..self.nets[side].len()).map(Term::Net).filter(|&term| {
            let lowered: [Lit; SIMULATED_CYCLES] =
                std::array::from_fn(|cycle| self.literal(side, term, cycle, true));
            if lowered.iter().all(|lit| lit.node_id() == 0) {
                return false;
            }
            // A net at one value on every simulated trace would pair with
            // every register as quiet as it.
            let values = lowered.map(word);
            !(values.iter().all(|&value| value == 0) || values.iter().all(|&value| value == !0))
        });
        registers.chain(nets).collect()
    }

    /// The candidates that simulation from reset proposes, and whether the
    /// limit left some out: the unrolling of its first [`SIMULATED_CYCLES`]
    /// cycles is evaluated on 64 pseudorandom input traces, and two terms
    /// that agree in every one of those cycles, as complements or not, are
    /// a candidate. The order is that of the module documentation.
    ///
    /// The number between the list and the flag is how many of the list are
    /// pairs of registers of one name, which lead it.
    fn candidates(&mut self, limit: usize) -> (Vec<Candidate>, usize, bool) {
        while self.cycles() < SIMULATED_CYCLES {
            self.lower();
        }
        let words = self.product.aig.simulation_words(SIMULATION_SEED);
        let word = |lit: Lit| {
            let word = words[lit.node_id()];
            if lit.is_complemented() {
                !word
            } else {
                word
            }
        };
        let terms: [Vec<Term>; 2] = std::array::from_fn(|side| self.terms(side, &word));
        let signature = |side, term, output| {
            let words: Signature =
                std::array::from_fn(|cycle| word(self.literal(side, term, cycle, output)));
            // Orient every signature so its first bit is 0. A term and its
            // complement use the same key, with opposite polarities.
            if words[0] & 1 == 0 {
                (words, false)
            } else {
                (words.map(|word| !word), true)
            }
        };
        let mut candidates = Vec::new();
        let mut cut = false;
        // Registers of one name come first: they are what the limit must
        // not cut, and there is at most one for each register.
        let names: BTreeMap<&str, usize> = self.product.systems[1]
            .registers
            .iter()
            .enumerate()
            .map(|(index, register)| (register.name.as_str(), index))
            .collect();
        let mut named = BTreeSet::new();
        for (index, register) in self.product.systems[0].registers.iter().enumerate() {
            let Some(&other) = names.get(register.name.as_str()) else {
                continue;
            };
            let (gold, inverted) = signature(0, Term::Register(index), false);
            let (gate, gate_inverted) = signature(1, Term::Register(other), false);
            if gold != gate {
                continue;
            }
            if candidates.len() == limit {
                cut = true;
                break;
            }
            named.insert((index, other));
            candidates.push(Candidate {
                gold: Term::Register(index),
                gate: Term::Register(other),
                complemented: inverted ^ gate_inverted,
            });
        }
        let matched = candidates.len();
        'search: for (gold_nets, gate_nets) in [(false, false), (false, true), (true, false)] {
            // The registers are read by what they hold at the start of a
            // cycle between themselves, and by what they show beside a net.
            let output = gold_nets || gate_nets;
            let mut gate_terms: BTreeMap<Signature, Vec<(Term, bool)>> = BTreeMap::new();
            for &gate in terms[1].iter().filter(|term| term.is_net() == gate_nets) {
                let (key, inverted) = signature(1, gate, output);
                gate_terms.entry(key).or_default().push((gate, inverted));
            }
            for &gold in terms[0].iter().filter(|term| term.is_net() == gold_nets) {
                let (key, inverted) = signature(0, gold, output);
                for &(gate, gate_inverted) in gate_terms.get(&key).into_iter().flatten() {
                    if let (Term::Register(gold), Term::Register(gate)) = (gold, gate) {
                        if named.contains(&(gold, gate)) {
                            continue;
                        }
                    }
                    if candidates.len() == limit {
                        cut = true;
                        break 'search;
                    }
                    candidates.push(Candidate {
                        gold,
                        gate,
                        complemented: inverted ^ gate_inverted,
                    });
                }
            }
        }
        (candidates, matched, cut)
    }

    /// Whether the step of depth `k` has a model that sets `assumptions` and
    /// `target` and, when the step is strengthened, has `k + 1` pairwise
    /// distinct states. The pairs are assumed only as models repeat them.
    fn step_query(&mut self, k: usize, assumptions: &[Lit], target: Lit) -> Option<SolveResult> {
        if !self.distinct {
            return self.query(assumptions, target);
        }
        self.distinct_states.query(
            &mut self.formula,
            &mut self.product.aig,
            |cycle| &self.states[cycle],
            k,
            &mut assumptions.to_vec(),
            target,
        )
    }

    /// What every query of the step of depth `k` assumes with the equalities
    /// `kept`: no difference and every kept equality in cycles `0` to
    /// `k - 1`. The distinct states are [`Unrolling::step_query`]'s to add.
    fn assumptions(&self, k: usize, kept: &[usize]) -> Vec<Lit> {
        let mut assumptions: Vec<Lit> = self.any[..k].iter().map(|any| !*any).collect();
        for &index in kept {
            assumptions.extend(self.holds[index][..k].iter().copied());
        }
        assumptions
    }

    /// The largest subset of `candidates` whose step of depth `k` holds
    /// under the assumptions of the whole subset: a candidate goes when its
    /// own step fails, until no step fails. With `outputs`, the step also
    /// assumes that the outputs agree, and the subset is proved only if the
    /// step of the outputs holds too. Without it, the subset is proved on
    /// its own. The formula is left with the assumptions of the subset as
    /// facts, and swept under them. `None` when the budget ran out.
    fn inductive(&mut self, k: usize, candidates: &[usize], outputs: bool) -> Option<Vec<usize>> {
        let mut proved = candidates.to_vec();
        loop {
            let mut assumptions = self.assumptions(k, &proved);
            if !outputs {
                // The first `k` assumptions are the agreement of the outputs.
                assumptions.drain(..k);
            }
            // A new formula, since the facts of the last one may no longer
            // be assumed.
            self.formula = Formula::on(&self.formula.budget);
            self.sweeper = Incremental::default();
            self.distinct_states.state_vars.clear();
            for &lit in &assumptions {
                self.assume(lit);
            }
            self.alias = self.aliases(&proved);
            let mut roots = assumptions;
            roots.push(self.any[k]);
            roots.extend(proved.iter().map(|&index| self.holds[index][k]));
            self.sweep(&roots)?;
            // One model may break many candidates. It was found under more
            // than what remains assumed once they go, so it breaks them
            // still.
            let mut open = proved.clone();
            let mut failing = BTreeSet::new();
            while let Some(&index) = open.first() {
                let lits = self.push_holds(&open, k);
                let broken = !self.holds[index][k];
                match self.step_query(k, &[], broken)? {
                    SolveResult::Sat(model) => {
                        open.retain(|&other| {
                            let holds = model.value(lits[&other]);
                            if !holds {
                                failing.insert(other);
                            }
                            holds
                        });
                        assert!(failing.contains(&index), "a model breaks its target");
                    }
                    SolveResult::Unsat => {
                        open.remove(0);
                    }
                }
            }
            if failing.is_empty() {
                return Some(proved);
            }
            proved.retain(|index| !failing.contains(index));
        }
    }

    /// Removes from `kept` every candidate that some model of the formula
    /// breaks in `cycle`, and assumes the others. `None` when the budget ran
    /// out.
    fn drop_refuted(&mut self, kept: &mut Vec<usize>, cycle: usize) -> Option<()> {
        let mut open = kept.clone();
        let mut refuted = BTreeSet::new();
        while let Some(&index) = open.first() {
            let lits = self.push_holds(&open, cycle);
            let holds = self.holds[index][cycle];
            match self.query(&[], !holds)? {
                // Some trace from reset breaks each equality the model
                // does: they are false, and no proof may assume them.
                SolveResult::Sat(model) => {
                    open.retain(|&other| {
                        let holds = model.value(lits[&other]);
                        if !holds {
                            refuted.insert(other);
                        }
                        holds
                    });
                    assert!(refuted.contains(&index), "a model breaks its target");
                }
                SolveResult::Unsat => {
                    self.assume(holds);
                    open.remove(0);
                }
            }
        }
        kept.retain(|index| !refuted.contains(index));
        Some(())
    }

    /// Defines in the formula that each of `candidates` holds in `cycle`, and
    /// returns the literals.
    fn push_holds(&mut self, candidates: &[usize], cycle: usize) -> BTreeMap<usize, sat::Lit> {
        candidates
            .iter()
            .map(|&index| {
                let lit = self.holds[index][cycle];
                (index, self.formula.push(&self.product.aig, lit))
            })
            .collect()
    }

    /// The state inputs of cycle 0 that the equalities between registers of
    /// `candidates` make one, each with the earlier literal it equals.
    fn aliases(&self, candidates: &[usize]) -> BTreeMap<usize, Lit> {
        let mut alias: BTreeMap<usize, Lit> = BTreeMap::new();
        let root = |alias: &BTreeMap<usize, Lit>, mut lit: Lit| {
            while let Some(&next) = alias.get(&lit.node_id()) {
                lit = if lit.is_complemented() { !next } else { next };
            }
            lit
        };
        for &index in candidates {
            let Candidate {
                gold,
                gate,
                complemented,
            } = self.candidates[index];
            if gold.is_net() || gate.is_net() {
                continue;
            }
            let gold = root(&alias, self.literal(0, gold, 0, false));
            let gate = self.literal(1, gate, 0, false);
            let gate = root(&alias, if complemented { !gate } else { gate });
            if gold.node_id() == gate.node_id() {
                continue;
            }
            let (early, late) = if gold.node_id() < gate.node_id() {
                (gold, gate)
            } else {
                (gate, gold)
            };
            if matches!(self.product.aig.nodes()[late.node_id()], Node::Input) {
                let early = if late.is_complemented() {
                    !early
                } else {
                    early
                };
                alias.insert(late.node_id(), early);
            }
        }
        alias
    }

    /// Sweeps the cones of `roots` into the formula. `None` when the budget
    /// ran out.
    fn sweep(&mut self, roots: &[Lit]) -> Option<()> {
        self.formula.sweep(
            &mut self.sweeper,
            &self.product.aig,
            roots,
            &self.alias,
            &mut |_| {},
        )
    }

    /// Defines the literals in the formula and asks whether any
    /// assignment sets them all and `target`.
    fn query(&mut self, assumptions: &[Lit], target: Lit) -> Option<SolveResult> {
        self.formula.query(&self.product.aig, assumptions, target)
    }

    /// Adds `lit` to the formula as a fact that every later query holds.
    fn assume(&mut self, lit: Lit) {
        let lit = self.formula.push(&self.product.aig, lit);
        self.formula.solver.add_clause(&[lit]);
    }
}
