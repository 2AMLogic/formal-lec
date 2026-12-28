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
//! - **Register equalities.** A register of the reference netlist and a
//!   register of the netlist under test that hold the same value, or
//!   complementary values, in every cycle of every trace from reset.
//!   Simulation proposes them: the unrolling from reset is evaluated on 64
//!   pseudorandom input traces over its first 16 cycles, and every pair
//!   that agrees in each of those cycles is a candidate. A candidate is
//!   assumed only once it is proved (the argument above, applied to the
//!   outputs and the equalities together, covers them too). At each `k` the
//!   candidates that hold from reset in the base cycles are kept while their own step holds
//!   under the assumptions of the whole set, until the set stops changing;
//!   only what remains is assumed and reported. A candidate that a trace
//!   from reset refutes, or that the step does not prove at the final `k`,
//!   is dropped, and the report counts the drops. No verdict rests on
//!   simulation.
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
//! agree, since the step did not show that they do.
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

use serde::{Deserialize, Serialize};

use super::{Formula, InitialState, Product, Reset, Start};
use crate::aig::{Aig, Lit};
use crate::lec::{self, Constraints, Diagnostic, DiagnosticKind, Held, Netlist, Side};
use crate::rup::{self, Rejection};
use crate::sat::{self, Cnf, Proof, SolveResult, Solver};
use crate::tseitin::Encoder;

/// How many cycles from reset the simulation of the candidate equalities
/// evaluates.
const SIMULATED_CYCLES: usize = 16;

/// The seed of that simulation. Fixed, so the candidates do not depend on
/// the run.
const SIMULATION_SEED: u64 = 0x5eed;

/// How many entries of each bounded list a [`Report`] carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most cycles of input values a witness lists.
    pub cycles: usize,
    /// The most equalities a report lists.
    pub equalities: usize,
    /// The most unproved registers a report lists.
    pub unproved: usize,
    /// The most diagnostics a report lists.
    pub diagnostics: usize,
}

impl Default for Limits {
    /// Witness cycles 16, equalities 64, unproved registers 64 and
    /// diagnostics 32.
    fn default() -> Self {
        Self {
            cycles: 16,
            equalities: 64,
            unproved: 64,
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
    /// Whether the step assumes distinct states and the register equalities
    /// it proves. Without it the check is plain induction, and no equality
    /// is sought or reported.
    pub strengthen: bool,
    /// The bounds of the report.
    pub limits: Limits,
    /// The inputs held at a constant in every cycle, as for
    /// [`crate::seq::check`]: in the base case, in the step and in the
    /// simulation that proposes the equalities.
    pub held: &'a [Held<&'a str>],
    /// The ports left out of the comparison, by name, as for
    /// [`crate::seq::check`].
    pub ignored: &'a [&'a str],
}

impl Default for Options<'_> {
    /// The options of [`check`]: no reset, `k` up to 16, strengthening on,
    /// the default [`Limits`], nothing held and nothing ignored.
    fn default() -> Self {
        Self {
            reset: None,
            max_k: 16,
            strengthen: true,
            limits: Limits::default(),
            held: &[],
            ignored: &[],
        }
    }
}

/// A register of each side that hold the same value in every cycle of every
/// trace from reset.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Equality {
    /// The register of the reference netlist, by state element name.
    pub gold: String,
    /// The register of the netlist under test, by state element name.
    pub gate: String,
    /// Whether they are equal as complements: the gold register holds the
    /// complement of the gate register.
    pub complemented: bool,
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
    /// The inputs held and the ports ignored. Empty, and left out of
    /// the JSON, when there are none.
    #[serde(default, skip_serializing_if = "Constraints::is_empty")]
    pub constraints: Constraints,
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
        /// The register equalities the proof assumes and proves, in the
        /// order simulation proposed them, cut at [`Limits::equalities`].
        equalities: Vec<Equality>,
        /// Whether `equalities` leaves some out.
        truncated: bool,
        /// How many candidate equalities simulation proposed and the proof
        /// did not keep.
        dropped: usize,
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
        /// netlists could not be compared. The list is cut at
        /// [`Limits::unproved`].
        #[serde(default)]
        unproved: Vec<Unproved>,
        /// Whether `unproved` leaves out some registers. It is true in a
        /// report read from JSON that lacks it: the empty list then does not
        /// say that every register was proved.
        #[serde(default = "omitted")]
        unproved_truncated: bool,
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
            total,
            truncated: total > diagnostics.len(),
            diagnostics,
            constraints: Constraints::given(options.held, options.ignored),
        };
    };
    let from_any = Product::build(gold, gate, &bounded, Start::AnyState, &mut diagnostics)
        .expect("a pair that unrolls from reset unrolls from any state");

    let mut base = Unrolling::new(from_reset);
    let candidates = if options.strengthen {
        base.candidates()
    } else {
        Vec::new()
    };
    base.watch(&candidates);
    let mut step = Unrolling::new(from_any);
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
        if let SolveResult::Unsat = step.step_query(k, &assumptions, step.any[k]) {
            return equivalent((k, checked), &proved, base, step, options.limits);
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
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        constraints: step.product.constraints.given.clone(),
    }
}

/// The registers of either side that no equality of `proved` names, in
/// side order then by name, and whether the list cut at `limit` leaves
/// some out.
fn unproved(step: &Unrolling<'_>, proved: &[usize], limit: usize) -> (Vec<Unproved>, bool) {
    let mut unproved = Vec::new();
    for (index, side) in [(0, Side::Gold), (1, Side::Gate)] {
        let registers = &step.product.systems[index].registers;
        let mut named = vec![false; registers.len()];
        for &candidate in proved {
            let candidate = step.candidates[candidate];
            named[match side {
                Side::Gold => candidate.gold,
                Side::Gate => candidate.gate,
            }] = true;
        }
        unproved.extend(
            registers
                .iter()
                .zip(named)
                .filter(|(_, named)| !*named)
                .map(|(register, _)| Unproved {
                    side,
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
    Report::NonEquivalent(Witness {
        cycle,
        output,
        gold,
        gate,
        initial_gold,
        initial_gate,
        cycles,
        truncated,
        constraints,
    })
}

/// The `Equivalent` report of a proof at `k`. The certificate is built and
/// checked first, and a refutation the checker rejects is no verdict.
fn equivalent(
    (k, base_cycles): (usize, usize),
    proved: &[usize],
    mut base: Unrolling<'_>,
    mut step: Unrolling<'_>,
    limits: Limits,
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
                total: diagnostics.len(),
                truncated: false,
                diagnostics,
                constraints: step.product.constraints.given.clone(),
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
        certificate,
        constraints: step.product.constraints.given.clone(),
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
    let mut assumptions = step.assumptions(k, proved);
    // The search refuted every part under these pairs or some of them.
    let state_pairs: Vec<(usize, usize)> = step
        .apart
        .keys()
        .map(|&(later, earlier)| (earlier, later))
        .collect();
    assumptions.extend(step.apart.values().copied());
    let constraints = step.product.constraints.given.clone();
    // What a base refutation rules out, over the cycles of the base case.
    let disjunction = |unrolling: &mut Unrolling<'_>, lits: &[Lit]| {
        lits.iter().fold(Lit::ZERO, |claim, &lit| {
            unrolling.product.aig.or(claim, lit)
        })
    };
    let mut parts = Vec::with_capacity(proved.len());
    for &index in proved {
        let equality = step.equality_name(index);
        let violated: Vec<Lit> = (0..base_cycles)
            .map(|cycle| !base.holds[index][cycle])
            .collect();
        let claim = disjunction(base, &violated);
        let base_proof = refute(&base.product.aig, &[], claim)
            .map_err(|rejection| (format!("the base case for `{}`", equality.gold), rejection))?;
        let step_proof = refute(&step.product.aig, &assumptions, !step.holds[index][k])
            .map_err(|rejection| (format!("the step for `{}`", equality.gold), rejection))?;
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
        state_pairs,
        constraints,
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

/// A candidate register equality: the `gold` register of the reference
/// netlist and the `gate` register of the netlist under test, by index,
/// equal as complements or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Candidate {
    gold: usize,
    gate: usize,
    complemented: bool,
}

/// One unrolling of the pair, cycle by cycle, with the formula that defines
/// it and the literals each cycle adds.
struct Unrolling<'a> {
    product: Product<'a>,
    formula: Formula,
    candidates: Vec<Candidate>,
    /// Whether the step assumes distinct states.
    distinct: bool,
    /// Per cycle: per matched output, the literal that is 1 when it differs.
    differs: Vec<Vec<Lit>>,
    /// Per cycle: the literal that is 1 when any output differs.
    any: Vec<Lit>,
    /// Per cycle: the value each register of both sides holds at its start,
    /// the reference netlist's registers first.
    states: Vec<Vec<Lit>>,
    /// Per candidate, per cycle: the literal that is 1 when it holds.
    holds: Vec<Vec<Lit>>,
    /// The pairs of cycles the step assumes distinct, keyed by the later
    /// cycle, then the earlier: the literal that is 1 when their states
    /// differ.
    apart: BTreeMap<(usize, usize), Lit>,
    /// Per cycle, as far as a step has asked: the variables of the formula
    /// that hold its state.
    state_vars: Vec<Vec<sat::Lit>>,
}

impl<'a> Unrolling<'a> {
    fn new(product: Product<'a>) -> Self {
        Self {
            product,
            formula: Formula::default(),
            candidates: Vec::new(),
            distinct: false,
            differs: Vec::new(),
            any: Vec::new(),
            states: Vec::new(),
            holds: Vec::new(),
            apart: BTreeMap::new(),
            state_vars: Vec::new(),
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

    /// The literal that is 1 when `candidate` holds in `cycle`.
    fn equality(&mut self, candidate: &Candidate, cycle: usize) -> Lit {
        let gate = self.product.state(0, cycle).len() + candidate.gate;
        let gold = self.states[cycle][candidate.gold];
        let gate = self.states[cycle][gate];
        let gate = if candidate.complemented { !gate } else { gate };
        !self.product.aig.xor(gold, gate)
    }

    /// The [`Equality`] that `candidate` is, by register names.
    fn equality_name(&self, index: usize) -> Equality {
        let candidate = self.candidates[index];
        Equality {
            gold: self.product.systems[0].registers[candidate.gold]
                .name
                .clone(),
            gate: self.product.systems[1].registers[candidate.gate]
                .name
                .clone(),
            complemented: candidate.complemented,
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

    /// The candidates that simulation from reset proposes: the unrolling
    /// of its first [`SIMULATED_CYCLES`] cycles is evaluated on 64
    /// pseudorandom input traces, and a register of each side that agree in
    /// every one of those cycles, as complements or not, is a candidate.
    fn candidates(&mut self) -> Vec<Candidate> {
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
        let (gold, gate) = (
            self.product.state(0, 0).len(),
            self.product.state(1, 0).len(),
        );
        let mut candidates = Vec::new();
        for g in 0..gold {
            for t in 0..gate {
                for complemented in [false, true] {
                    let agrees = (0..SIMULATED_CYCLES).all(|cycle| {
                        let (a, b) = (
                            word(self.states[cycle][g]),
                            word(self.states[cycle][gold + t]),
                        );
                        a == (if complemented { !b } else { b })
                    });
                    if agrees {
                        candidates.push(Candidate {
                            gold: g,
                            gate: t,
                            complemented,
                        });
                    }
                }
            }
        }
        candidates
    }

    /// The literal that is 1 when the states of cycles `earlier` and
    /// `later` differ. With no register on either side it is the constant
    /// 0, and no two cycles have distinct states.
    fn differ(&mut self, earlier: usize, later: usize) -> Lit {
        self.states[earlier]
            .iter()
            .zip(&self.states[later])
            .fold(Lit::ZERO, |any, (&a, &b)| {
                let differs = self.product.aig.xor(a, b);
                self.product.aig.or(any, differs)
            })
    }

    /// Assumes distinct every pair of cycles up to `k` whose states `model`
    /// gives the same value, and says whether there was such a pair. The
    /// state variables of those cycles must be in `state_vars`.
    fn separate(&mut self, k: usize, model: &sat::Model) -> bool {
        let mut seen: BTreeMap<Vec<bool>, Vec<usize>> = BTreeMap::new();
        let mut repeated = BTreeSet::new();
        for (later, state) in self.state_vars[..=k].iter().enumerate() {
            let value = state.iter().map(|&var| model.value(var)).collect();
            let cycles = seen.entry(value).or_default();
            repeated.extend(cycles.iter().map(|&earlier| (later, earlier)));
            cycles.push(later);
        }
        for &(later, earlier) in &repeated {
            let lit = self.differ(earlier, later);
            let known = self.apart.insert((later, earlier), lit);
            // A model of the formula keeps every pair it assumes, so each
            // retry adds a pair and the retries end.
            assert!(known.is_none(), "a model repeats a pair assumed distinct");
        }
        !repeated.is_empty()
    }

    /// Whether the step of depth `k` has a model that sets `assumptions` and
    /// `target` and, when the step is strengthened, has `k + 1` pairwise
    /// distinct states. The pairs are assumed only as models repeat them.
    fn step_query(&mut self, k: usize, assumptions: &[Lit], target: Lit) -> SolveResult {
        if !self.distinct {
            return self.query(assumptions, target);
        }
        while self.state_vars.len() <= k {
            let cycle = self.state_vars.len();
            let vars = self.states[cycle]
                .iter()
                .map(|&lit| self.formula.push(&self.product.aig, lit))
                .collect();
            self.state_vars.push(vars);
        }
        loop {
            let mut assumed = assumptions.to_vec();
            assumed.extend(self.apart.values().copied());
            match self.query(&assumed, target) {
                SolveResult::Sat(model) if self.separate(k, &model) => {}
                result => return result,
            }
        }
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
                let broken = !self.holds[index][k];
                if let SolveResult::Sat(_) = self.step_query(k, &assumptions, broken) {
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
