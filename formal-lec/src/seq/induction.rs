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
//! a bus at a time. A net that lowers in no cycle (its cone reads an
//! undriven bit, a loop or a pin with no function, however much of the
//! cone was lowered before), that is a constant, that
//! reads the clock port, that stays at one value on every simulated trace,
//! or that is the value a register of its side shows, directly or
//! complemented, is no candidate: the last names that register, which the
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
//! Simulation proposes the register equalities first, then a register of
//! the reference netlist against a net of the netlist under test, then the
//! other way round, each side in register order and then in the order of
//! its nets, equal before complemented. At most [`Limits::candidates`] are
//! kept, the first in that order; `dropped` counts the candidates kept that
//! the proof did not, and `candidates_cut` says whether the limit left
//! some out.
//!
//! # Certificate
//!
//! An `Equivalent` report carries a [`Certificate`]: for the outputs and
//! for each reported equality, the base formula and the step formula, each
//! a CNF whose last clause is the negation of what it shows, with a DRAT
//! refutation that [`rup::check`] accepted before the report was returned.
//! The step of every part assumes the same things: no difference and every
//! reported equality in the cycles before the last, and distinct states. So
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

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use super::{Formula, InitialState, Product, Reset, Start};
use crate::aig::{Aig, Lit, Node};
use crate::frontend::verilog::{Bit, Direction};
use crate::lec::{self, Diagnostic, DiagnosticKind, Netlist, Side};
use crate::rup::{self, Rejection};
use crate::sat::{self, Cnf, Proof, SolveResult, Solver};
use crate::tseitin::Encoder;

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
}

impl Default for Options<'_> {
    /// The options of [`check`]: no reset, `k` up to 16, strengthening on,
    /// and the default [`Limits`].
    fn default() -> Self {
        Self {
            reset: None,
            max_k: 16,
            strengthen: true,
            limits: Limits::default(),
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
    /// Whether `cycles` leaves out some cycles.
    pub truncated: bool,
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
            truncated: self.truncated,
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
    },
    /// An output differs, first at `cycle`, from reset.
    NonEquivalent(Witness),
    /// No proof and no difference: the step failed at every `k` up to
    /// `k = max_k`, or the netlists could not be compared.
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
    },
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
}

impl Default for Certificate {
    /// No proof: the certificate of a report read back from JSON.
    fn default() -> Self {
        Self {
            k: 0,
            base_cycles: 0,
            base: Refutation::default(),
            step: Refutation::default(),
            equalities: Vec::new(),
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

    /// The certificate as compact JSON: the depth, the base cycles, and for each refutation
    /// the variables and clauses of its formula and the lemmas of its
    /// proof, in a fixed order.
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
    };
    let mut diagnostics = Vec::new();
    let Some(from_reset) = Product::build(gold, gate, &bounded, Start::FromReset, &mut diagnostics)
    else {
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
        };
    };
    let from_any = Product::build(gold, gate, &bounded, Start::AnyState, &mut diagnostics)
        .expect("a pair that unrolls from reset unrolls from any state");

    let mut base = Unrolling::new(from_reset);
    base.nets_wanted = options.strengthen;
    let (candidates, candidates_cut) = if options.strengthen {
        base.candidates(options.limits.candidates)
    } else {
        (Vec::new(), false)
    };
    base.watch(&candidates);
    let mut step = Unrolling::new(from_any);
    step.nets_wanted = options.strengthen;
    step.distinct = options.strengthen;
    // Both unrollings lower the same nets of each side in the same order.
    debug_assert_eq!(base.net_names(), step.net_names());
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

    for k in 1..=options.max_k {
        // The base case: cycles 0 to k + held - 1 from reset.
        while checked < k.saturating_add(held) {
            let cycle = checked;
            checked += 1;
            while base.cycles() <= cycle {
                base.lower();
            }
            let any = base.any[cycle];
            match base.query(&[], any) {
                SolveResult::Sat(model) => return difference(base, cycle, model, options.limits),
                SolveResult::Unsat => base.assume(!any),
            }
            let mut refuted = Vec::new();
            for index in kept.iter().copied() {
                let holds = base.holds[index][cycle];
                match base.query(&[], !holds) {
                    // Some trace from reset breaks the equality: it is
                    // false, and no proof may assume it.
                    SolveResult::Sat(_) => refuted.push(index),
                    SolveResult::Unsat => base.assume(holds),
                }
            }
            kept.retain(|index| !refuted.contains(index));
        }
        // The step: cycles 0 to k from any state.
        while step.cycles() < k + 1 {
            step.lower();
        }
        // What the whole set proves together with the outputs.
        proved = step.inductive(k, &kept, true);
        let assumptions = step.assumptions(k, &proved);
        if let SolveResult::Unsat = step.query(&assumptions, step.any[k]) {
            return equivalent(
                (k, checked),
                &proved,
                base,
                step,
                options.limits,
                candidates_cut,
            );
        }
    }
    // The set above assumed that the outputs agree, which the failed step
    // did not show: the diagnostic names only what holds without it.
    if options.max_k > 0 {
        proved = step.inductive(options.max_k, &kept, false);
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
fn difference(mut base: Unrolling<'_>, cycle: usize, model: sat::Model, limits: Limits) -> Report {
    let differs = std::mem::take(&mut base.differs[cycle]);
    let (output, model) = base
        .product
        .first_differing(&mut base.formula, &differs, model);
    let super::Report::NonEquivalent {
        cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
        truncated,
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
    Report::NonEquivalent(Witness {
        cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
        truncated,
    })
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
) -> Report {
    let certificate = match certificate((k, base_cycles), proved, &mut base, &mut step) {
        Ok(certificate) => certificate,
        Err((what, rejection)) => {
            let diagnostics = vec![Diagnostic::new(
                DiagnosticKind::CertificateRejected,
                None,
                "",
                format!("the proof checker rejected {what}: {rejection}"),
            )];
            let (unproved, unproved_truncated) = unproved(&step, proved, limits.unproved);
            return Report::Unknown {
                k,
                base_cycles,
                unproved,
                unproved_truncated,
                candidates_cut,
                total: diagnostics.len(),
                truncated: false,
                diagnostics,
            };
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
    Report::Equivalent {
        k,
        equalities,
        truncated,
        dropped: step.candidates.len() - total,
        candidates_cut,
        certificate,
    }
}

/// The certificate of a proof at `k`: for the outputs and for each equality
/// of `proved`, a base refutation and a step refutation. Every step assumes
/// the same things. `Err` names the part whose refutation was rejected.
fn certificate(
    (k, base_cycles): (usize, usize),
    proved: &[usize],
    base: &mut Unrolling<'_>,
    step: &mut Unrolling<'_>,
) -> Result<Certificate, (String, Rejection)> {
    let assumptions = step.assumptions(k, proved);
    // What a base refutation rules out, over the cycles of the base case.
    let disjunction = |unrolling: &mut Unrolling<'_>, lits: &[Lit]| {
        lits.iter().fold(Lit::ZERO, |claim, &lit| {
            unrolling.product.aig.or(claim, lit)
        })
    };
    let mut parts = Vec::with_capacity(proved.len());
    for &index in proved {
        let equality = step.equality_name(index);
        let named = match equality.gold_bit {
            Some(bit) => format!("bit {bit} of `{}`", equality.gold),
            None => format!("`{}`", equality.gold),
        };
        let violated: Vec<Lit> = (0..base_cycles)
            .map(|cycle| !base.holds[index][cycle])
            .collect();
        let claim = disjunction(base, &violated);
        let base_proof = refute(&base.product.aig, &[], claim)
            .map_err(|rejection| (format!("the base case for {named}"), rejection))?;
        let step_proof = refute(&step.product.aig, &assumptions, !step.holds[index][k])
            .map_err(|rejection| (format!("the step for {named}"), rejection))?;
        parts.push(Proved {
            equality,
            base: base_proof,
            step: step_proof,
        });
    }
    let any = base.any[..base_cycles].to_vec();
    let claim = disjunction(base, &any);
    let base_proof = refute(&base.product.aig, &[], claim)
        .map_err(|rejection| ("the base case for the outputs".to_owned(), rejection))?;
    let step_proof = refute(&step.product.aig, &assumptions, step.any[k])
        .map_err(|rejection| ("the step for the outputs".to_owned(), rejection))?;
    Ok(Certificate {
        k,
        base_cycles,
        base: base_proof,
        step: step_proof,
        equalities: parts,
    })
}

/// A fresh formula over `aig`: the clauses that define the gates under
/// `assumptions` and `claim`, `assumptions` as unit clauses, and `claim` as
/// the last clause. It is solved once with every lemma kept, and the proof
/// is returned only if [`rup::check`] accepts it as a refutation.
fn refute(aig: &Aig, assumptions: &[Lit], claim: Lit) -> Result<Refutation, Rejection> {
    let mut cnf = Cnf::new();
    let mut encoder = Encoder::new();
    let mut encode = |root: Lit, cnf: &mut Cnf| encoder.encode(aig, root, cnf);
    for &lit in assumptions {
        let lit = encode(lit, &mut cnf);
        cnf.add_clause(&[lit]);
    }
    let lit = encode(claim, &mut cnf);
    cnf.add_clause(&[lit]);
    let mut solver = Solver::from(&cnf);
    let mut proof = Proof::new();
    if let SolveResult::Sat(_) = solver.solve_with_sink(&[], |lemma| proof.add(lemma)) {
        // The search found no model of the claim; the certificate must not.
        return Err(Rejection::NoRefutation);
    }
    let proof = lec::refutation(&proof);
    rup::check(&cnf, &proof)?;
    Ok(Refutation { cnf, proof })
}

/// A register or a named net of one side that an equality can name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

/// A named net of one side that each cycle lowers, for the candidates.
#[derive(Clone, Debug)]
struct Net {
    bit: Bit,
    name: String,
    /// The declared index of the bit, of a net declared with a range.
    index: Option<i32>,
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
    /// Per side, per net, per cycle: the literal that is 1 when the net is
    /// high, when it lowered in that cycle.
    net_lits: [Vec<Vec<Option<Lit>>>; 2],
    /// Whether each cycle lowers the nets, which only the candidates read:
    /// plain induction seeks none and lowers none.
    nets_wanted: bool,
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
    /// Per cycle, per earlier cycle: the literal that is 1 when the states
    /// of the two cycles differ.
    apart: Vec<Vec<Option<Lit>>>,
}

impl<'a> Unrolling<'a> {
    fn new(product: Product<'a>) -> Self {
        // The named nets of each side but its input ports, in declaration
        // order and most significant bit first, as the flattened module
        // names them.
        let nets: [Vec<Net>; 2] = std::array::from_fn(|side| {
            let flat = &product.systems[side].lowering.flat;
            flat.nets()
                .iter()
                .filter(|net| net.direction() != Some(Direction::Input))
                .flat_map(|net| {
                    net.bits().map(move |bit| Net {
                        bit,
                        name: net.name().to_owned(),
                        index: flat.location(bit).and_then(|(_, index)| index),
                    })
                })
                .collect()
        });
        let net_lits = std::array::from_fn(|side| vec![Vec::new(); nets[side].len()]);
        Self {
            product,
            formula: Formula::default(),
            candidates: Vec::new(),
            nets,
            net_lits,
            nets_wanted: false,
            distinct: false,
            differs: Vec::new(),
            any: Vec::new(),
            states: Vec::new(),
            shown: Vec::new(),
            holds: Vec::new(),
            apart: Vec::new(),
        }
    }

    /// The cycles lowered so far.
    fn cycles(&self) -> usize {
        self.states.len()
    }

    /// The names of the nets of each side.
    fn net_names(&self) -> [Vec<(&str, Option<i32>)>; 2] {
        std::array::from_fn(|side| {
            self.nets[side]
                .iter()
                .map(|net| (net.name.as_str(), net.index))
                .collect()
        })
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
        if self.nets_wanted {
            // The named nets of the cycle, read as the outputs read them. A
            // net whose cone does not lower is no candidate and withholds
            // no verdict: nothing compared reads it.
            let Self {
                product,
                nets,
                net_lits,
                ..
            } = self;
            let Product { aig, systems, .. } = &mut *product;
            for side in 0..2 {
                let lowering = &mut systems[side].lowering;
                for (net, lits) in nets[side].iter().zip(&mut net_lits[side]) {
                    // Not the diagnostics of this call: a cone already
                    // cached reports nothing a second time.
                    let lit = lowering.lower_bit(aig, &mut diagnostics, net.bit);
                    lits.push((!lowering.tainted(net.bit)).then_some(lit));
                }
            }
        }
        let cycle = self.cycles() - 1;
        let candidates = self.candidates.clone();
        let holds: Vec<Lit> = candidates
            .iter()
            .map(|candidate| self.equality(candidate, cycle))
            .collect();
        for (holds, lit) in self.holds.iter_mut().zip(holds) {
            holds.push(lit);
        }
        self.apart.push(vec![None; self.cycles()]);
    }

    /// The value `term` of `side` in `cycle`: of a register, what it shows
    /// once its controls have acted with `output`, and otherwise what it
    /// holds at the start. A net that did not lower in the cycle has none.
    fn literal(&self, side: usize, term: Term, cycle: usize, output: bool) -> Option<Lit> {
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
                Some(values[offset + index])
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
        let (gold, gate) = (
            gold.expect("a register shows a value"),
            gate.expect("a candidate's net lowered in every cycle"),
        );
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

    /// Per side: whether each node of the graph reads the bit the model
    /// gives the clock port of that side, which is no input of a trace.
    fn reads_clock(&self) -> [Vec<bool>; 2] {
        let aig = &self.product.aig;
        let mut reads: [Vec<bool>; 2] = std::array::from_fn(|side| {
            let clock = self.product.systems[side].idle_clock.node_id();
            (0..aig.nodes().len()).map(|id| id == clock).collect()
        });
        for (id, node) in aig.nodes().iter().enumerate() {
            if let Node::And(lhs, rhs) = node {
                for reads in &mut reads {
                    reads[id] = reads[lhs.node_id()] || reads[rhs.node_id()];
                }
            }
        }
        reads
    }

    /// The terms of `side` that the candidates pair: its registers, then
    /// its named nets in declaration order, less a net that lowered in no
    /// simulated cycle, is a constant, reads the clock port, is at one
    /// value on every simulated trace, or is what a register or an earlier
    /// net of the side shows in every simulated cycle, directly or
    /// complemented. Such a net names that term, which the candidates pair
    /// already. `word` gives the value of a literal on the simulated
    /// traces.
    fn terms(&self, side: usize, reads_clock: &[bool], word: &impl Fn(Lit) -> u64) -> Vec<Term> {
        let registers = self.product.systems[side].registers.len();
        // The terms so far by the node each cycle shows, with the polarity
        // of the first of them.
        let mut seen: BTreeMap<[usize; SIMULATED_CYCLES], [bool; SIMULATED_CYCLES]> =
            BTreeMap::new();
        let mut terms = Vec::with_capacity(registers + self.nets[side].len());
        for index in 0..registers + self.nets[side].len() {
            let term = if index < registers {
                Term::Register(index)
            } else {
                Term::Net(index - registers)
            };
            let lowered: Option<Vec<Lit>> = (0..SIMULATED_CYCLES)
                .map(|cycle| self.literal(side, term, cycle, true))
                .collect();
            let Some(lowered) = lowered else {
                continue;
            };
            if term.is_net() {
                if lowered.iter().all(|lit| lit.node_id() == 0) {
                    continue;
                }
                if lowered.iter().any(|lit| reads_clock[lit.node_id()]) {
                    continue;
                }
                // A net at one value on every simulated trace would pair
                // with every register as quiet as it.
                let values: Vec<u64> = lowered.iter().map(|&lit| word(lit)).collect();
                if values.iter().all(|&value| value == 0) || values.iter().all(|&value| value == !0)
                {
                    continue;
                }
            }
            let nodes: [usize; SIMULATED_CYCLES] =
                std::array::from_fn(|cycle| lowered[cycle].node_id());
            let polarity: [bool; SIMULATED_CYCLES] =
                std::array::from_fn(|cycle| lowered[cycle].is_complemented());
            if let Some(first) = seen.get(&nodes) {
                let same = polarity == *first;
                let opposite = polarity.iter().zip(first).all(|(a, b)| a != b);
                if term.is_net() && (same || opposite) {
                    continue;
                }
            }
            seen.insert(nodes, polarity);
            terms.push(term);
        }
        terms
    }

    /// The candidates that simulation from reset proposes, and whether the
    /// limit left some out: the unrolling of its first [`SIMULATED_CYCLES`]
    /// cycles is evaluated on 64 pseudorandom input traces, and two terms
    /// that agree in every one of those cycles, as complements or not, are
    /// a candidate. The order is that of the module documentation.
    fn candidates(&mut self, limit: usize) -> (Vec<Candidate>, bool) {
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
        let clocks = self.reads_clock();
        let terms: [Vec<Term>; 2] =
            std::array::from_fn(|side| self.terms(side, &clocks[side], &word));
        let signature = |side: usize, term: Term, output: bool| -> Signature {
            std::array::from_fn(|cycle| {
                word(
                    self.literal(side, term, cycle, output)
                        .expect("a term lowered in every cycle"),
                )
            })
        };
        let mut candidates = Vec::new();
        let mut cut = false;
        'search: for (gold_nets, gate_nets) in [(false, false), (false, true), (true, false)] {
            // The registers are read by what they hold at the start of a
            // cycle between themselves, and by what they show beside a net.
            let output = gold_nets || gate_nets;
            let mut gate: BTreeMap<u64, Vec<(Term, Signature)>> = BTreeMap::new();
            for term in terms[1].iter().filter(|term| term.is_net() == gate_nets) {
                let signature = signature(1, *term, output);
                gate.entry(signature[0])
                    .or_default()
                    .push((*term, signature));
            }
            for &gold in terms[0].iter().filter(|term| term.is_net() == gold_nets) {
                let mine = signature(0, gold, output);
                let mut matches = Vec::new();
                for complemented in [false, true] {
                    let wanted: Signature =
                        std::array::from_fn(|c| if complemented { !mine[c] } else { mine[c] });
                    for (term, theirs) in gate.get(&wanted[0]).into_iter().flatten() {
                        if *theirs == wanted {
                            matches.push((*term, complemented));
                        }
                    }
                }
                matches.sort();
                for (gate, complemented) in matches {
                    if candidates.len() == limit {
                        cut = true;
                        break 'search;
                    }
                    candidates.push(Candidate {
                        gold,
                        gate,
                        complemented,
                    });
                }
            }
        }
        (candidates, cut)
    }

    /// The literal that is 1 when the states of cycles `earlier` and
    /// `later` differ. With no register on either side it is the constant
    /// 0, and no two cycles have distinct states.
    fn apart(&mut self, earlier: usize, later: usize) -> Lit {
        if let Some(lit) = self.apart[later][earlier] {
            return lit;
        }
        let lit = self.states[earlier].iter().zip(&self.states[later]).fold(
            Lit::ZERO,
            |any, (&a, &b)| {
                let differs = self.product.aig.xor(a, b);
                self.product.aig.or(any, differs)
            },
        );
        self.apart[later][earlier] = Some(lit);
        lit
    }

    /// What the step of depth `k` assumes with the equalities `kept`: no
    /// difference and every kept equality in cycles `0` to `k - 1` and,
    /// when the step is strengthened, `k + 1` pairwise distinct states.
    fn assumptions(&mut self, k: usize, kept: &[usize]) -> Vec<Lit> {
        let mut assumptions: Vec<Lit> = self.any[..k].iter().map(|any| !*any).collect();
        for &index in kept {
            assumptions.extend(self.holds[index][..k].iter().copied());
        }
        if !self.distinct {
            return assumptions;
        }
        for later in 1..=k {
            for earlier in 0..later {
                assumptions.push(self.apart(earlier, later));
            }
        }
        assumptions
    }

    /// The largest subset of `candidates` whose step of depth `k` holds
    /// under the assumptions of the whole subset: a candidate goes when its
    /// own step fails, until no step fails. With `outputs`, the step also
    /// assumes that the outputs agree, and the subset is proved only if the
    /// step of the outputs holds too. Without it, the subset is proved on
    /// its own.
    fn inductive(&mut self, k: usize, candidates: &[usize], outputs: bool) -> Vec<usize> {
        let mut proved = candidates.to_vec();
        loop {
            let mut assumptions = self.assumptions(k, &proved);
            if !outputs {
                // The first `k` assumptions are the agreement of the outputs.
                assumptions.drain(..k);
            }
            let mut failing = Vec::new();
            for &index in &proved {
                if let SolveResult::Sat(_) = self.query(&assumptions, !self.holds[index][k]) {
                    failing.push(index);
                }
            }
            if failing.is_empty() {
                return proved;
            }
            proved.retain(|index| !failing.contains(index));
        }
    }

    /// Defines the literals in the formula and asks whether any
    /// assignment sets them all and `target`.
    fn query(&mut self, assumptions: &[Lit], target: Lit) -> SolveResult {
        let mut lits: Vec<sat::Lit> = assumptions
            .iter()
            .map(|&lit| self.formula.push(&self.product.aig, lit))
            .collect();
        lits.push(self.formula.push(&self.product.aig, target));
        self.formula.solve(&lits)
    }

    /// Adds `lit` to the formula as a fact that every later query holds.
    fn assume(&mut self, lit: Lit) {
        let lit = self.formula.push(&self.product.aig, lit);
        self.formula.solver.add_clause(&[lit]);
    }
}
