//! Proof of the accepted properties for all time by `k`-induction.
//!
//! [`check`] takes the items that [`super::parse`] reads and one netlist,
//! and asks, for each `assert` property, whether an attempt of it can fail
//! in any cycle of any trace from reset that meets the `assume` properties.
//! The netlist is unrolled by the rules of [`crate::seq::safety`]: the same
//! cycles, reset, free registers, flip-flop model and supported designs as
//! the bounded check, [`super::bounded`], whose compiler gives the meaning
//! of every attempt here too. Each assertion is proved on its own, under
//! every assumption of the file. A violation is reported only with a
//! witness from reset, as there.
//!
//! # Items of the netlist
//!
//! An item read from a module of the netlist ([`super::inline`]) binds
//! through its instance, by the rules of the bounded check, both from reset
//! and in the step. Its result carries `inline`, the path of that instance
//! and its line.
//!
//! # The proof
//!
//! The method is temporal induction, after Sheeran, Singh and Stålmarck,
//! *Checking Safety Properties Using Induction and a SAT-Solver* (FMCAD
//! 2000), as [`crate::seq::induction`] applies it to equivalence. An
//! assertion fails in a cycle when some attempt of it fails there. For a
//! depth `k` the proof of one assertion has two halves:
//!
//! - **Base case.** From reset, no attempt of the assertion fails in cycles
//!   `0` to `b - 1` on any input sequence that meets the assumptions through
//!   each of those cycles. This is the bounded check at depth `b - 1`.
//! - **Step.** Starting from any state, reachable or not, in a window of
//!   `h + k + 1` cycles: if no attempt of the assertion fails in the cycles
//!   from its history to `h + k - 1`, and every assumption holds from its
//!   history to `h + k`, then no attempt fails in cycle `h + k`.
//!
//! A trace from reset that first fails at cycle `n >= b` ends with such a
//! window, cycles `n - h - k` to `n`, in which the premise holds. So the
//! step rules out a first failure at cycle `b` or later, and the base case
//! every one before. [`check`] tries `k = 1, 2, ...` up to
//! [`Options::max_k`] and reports the first `k` at which both halves hold.
//!
//! # History
//!
//! The step starts from any state, so it cannot read the cycles before its
//! window, and an assertion is not a function of the register state alone:
//! `$past`, `$rose` and `$fell` read earlier cycles, an attempt that started
//! earlier may still be pending, and `disable iff` is judged from the start
//! of the attempt. Each item therefore has a history: the span of its
//! attempts added to the furthest cycle its sampled-value functions read
//! back. The window holds `h` cycles before its last `k + 1`, with `h` the
//! greatest history of the assertion and of every assumption. Every attempt
//! of an item that can fail in a cycle from its history on started within
//! the window and reads no cycle before it, so the compiler judges it
//! exactly as it does from reset, and the step constrains each item from
//! its history on. An attempt that starts earlier, or reads a cycle before
//! the window, can fail only before the history of its item, where nothing
//! is constrained. The base case covers the cycles `0` to `b - 1` with
//! `b = h + k`, since no window ends before cycle `h + k`. An item with no
//! delay, no `|=>` and no sampled-value function has a history of 0.
//!
//! # Distinct states
//!
//! Such an assertion with such assumptions is a condition on the values of
//! one cycle, as the outputs of [`crate::seq::induction`] are a condition on
//! the state. The step then also assumes that its `k + 1` states are all
//! different, by the argument there: a shortest trace from reset to a
//! failure repeats no state after the reset hold, so the base case covers
//! `k + r` cycles for a reset held for `r`. With a delay or a sampled value
//! the same register state can carry a different pending obligation or a
//! different history, and cutting a repeated state out of a trace would
//! change what fails later; there, and with [`Options::distinct`] off, the
//! step assumes nothing of the kind and the base case covers `h + k`
//! cycles.
//!
//! As in sequential induction, the search starts without comparisons and
//! adds only pairs of cycles whose states coincide in a step model. The
//! step certificate includes the comparisons assumed at the final query.
//!
//! # Reset after release
//!
//! As for the bounded check, the reset port is a free input once the cycles
//! in which it is held are over. The step leaves it free in every cycle, so
//! a proof covers a reset asserted at any time.
//!
//! # Verdicts
//!
//! Each assertion gets its own result in item order, under the result limit
//! of the bounded check. [`Assertion::Proved`] names `k` and the cycles of
//! its base case. [`Assertion::Violated`] is the result of the bounded
//! check: the first cycle in which an attempt fails from reset, the start of
//! that attempt, and a witness that replays. A step that holds at no `k` up
//! to the limit is no violation: the result is [`Assertion::Unknown`] with
//! the limit and the cycles its base case covers. An assertion that cannot
//! be bound has an `Unknown` result with its diagnostics. If the assumptions
//! become contradictory in the base case, the report is
//! [`Report::ContradictoryAssumptions`] as for the bounded check, and no
//! assertion is proved from there on. With only assumptions and a positive
//! limit, the base covers their greatest known history plus the limit.
//! Every bound assertion and assumption participates in this initialized
//! search, even if its plan has no fixed span for the step. Such a plan
//! adds no history to the requested base length. Its assertion, or every
//! assertion if it is an assumption, cannot advance to the step. Covers
//! receive a diagnostic and do not constrain the search. On a combinational
//! netlist the first assertion or assumption supplies the sampling clock for
//! both proof and replay. A window whose length cannot be represented gives
//! a shared diagnostic.
//!
//! # Ranges without an upper bound
//!
//! A property with such a range has no fixed window, so it is only searched
//! in the base case, under the step limit of
//! [`Options::open_range_steps`]. An assertion that runs out of its steps is
//! unknown from that cycle on, and an assumption that does leaves every
//! pending assertion unknown, with the diagnostic of the bounded check.
//!
//! # Certificate
//!
//! Every proof carries a [`Certificate`]: a base formula, whose last clause
//! says that the assertion fails in some cycle of the base case on a trace
//! that meets the assumptions through that cycle, and a step formula, whose
//! unit clauses are what the step assumes and whose last clause says that
//! the assertion fails in the last cycle of the window. Each has a DRAT
//! refutation that [`crate::rup`] checked before the result was returned. A
//! refutation that the checker rejects is no proof: the result is
//! [`Assertion::Unknown`] with a [`DiagnosticKind::CertificateRejected`]
//! diagnostic.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::rup;
//! use formal_lec::seq::{Polarity, Reset};
//! use formal_lec::sva::induction::{self, Assertion, Options, Report};
//! use formal_lec::sva::parse;
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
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
//! // A register the reset clears, which otherwise loads a 1.
//! let design = Design::parse(
//!     "module m (input clk, input rst_n, output q);
//!     DFFR r (.D(1'b1), .CK(clk), .RN(rst_n), .Q(q));
//! endmodule",
//! )
//! .unwrap();
//! let netlist = Netlist { design: &design, library: &library, top: None };
//! let items = parse("assert property (@(posedge clk) !rst_n |-> !q);").unwrap();
//! let options = induction::Options {
//!     reset: Some(Reset { input: "rst_n", polarity: Polarity::ActiveLow, cycles: 1 }),
//!     ..Options::default()
//! };
//! let summary = induction::check_with_summary(&netlist, &items, &options, false);
//! let Report::Checked { results, .. } = &summary.report else {
//!     panic!("{:?}", summary.report)
//! };
//! // One transition proves it: the clear acts within the cycle. The base
//! // case covers that cycle and the one the reset is held in.
//! assert_eq!(
//!     results[0],
//!     Assertion::Proved { property: 0, label: None, property_name: None, inline: None, k: 1, base_cycles: 2 }
//! );
//! let certificate = &summary.proofs[0].certificate;
//! assert_eq!(rup::check(certificate.base().cnf(), certificate.base().proof()), Ok(()));
//! assert_eq!(rup::check(certificate.step().cnf(), certificate.step().proof()), Ok(()));
//! ```

use std::collections::BTreeMap;
use std::rc::Rc;

use serde::{Deserialize, Serialize};

use super::bounded::{
    bind, bound_diagnostics, declared_clock, expressions, identified, lookback, over_limit,
    shared_clock, unbound, Compiler, Disjunctions, Plan, Sample, MAX_OPEN_RANGE_STEPS,
};
use super::{Directive, Expr, Inline, Item, Property};
use crate::aig::{Aig, Lit};
use crate::frontend::verilog::{Bit, Module};
use crate::lec::{Diagnostic, DiagnosticKind, Netlist};
use crate::limit::Budget;
use crate::rup::Rejection;
use crate::sat::{self, SolveResult};
use crate::seq::induction::{refute_unlimited, DistinctStates, Refutation};
use crate::seq::safety::{Trace, Unrolling};
use crate::seq::{InitialState, Reset};

pub use crate::seq::safety::Limits;

/// How [`check`] runs a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The reset that every trace starts with, as for
    /// [`super::bounded::check`]. `None` asserts none, so every register
    /// starts free.
    pub reset: Option<Reset<'a>>,
    /// The largest `k` tried, for each assertion. The default is 16. A
    /// limit of 0 tries no `k`.
    pub max_k: usize,
    /// Whether the step assumes distinct states where that is sound: for
    /// an assertion and assumptions each decided within one cycle. Without
    /// it the step is plain induction.
    pub distinct: bool,
    /// The most assertion results to include, in item order. Defaults to 100.
    pub max_results: usize,
    /// The bounds of the report.
    pub limits: Limits,
    /// The most matching steps of a property with a range without an upper
    /// bound, as [`super::bounded::Options::open_range_steps`]. Such a
    /// property has no step, so these are spent in the base case.
    pub open_range_steps: usize,
}

impl Default for Options<'_> {
    /// The options of [`check`]: no reset, `k` up to 16, distinct states
    /// where sound, and the result limit and bounds of
    /// [`super::bounded::Options`].
    fn default() -> Self {
        Self {
            reset: None,
            max_k: 16,
            distinct: true,
            max_results: 100,
            limits: Limits::default(),
            open_range_steps: MAX_OPEN_RANGE_STEPS,
        }
    }
}

/// The proof behind a [`Assertion::Proved`] result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    k: usize,
    base_cycles: usize,
    base: Refutation,
    step: Refutation,
}

impl Certificate {
    /// The depth of the proof: the `k` at which the step held.
    pub fn k(&self) -> usize {
        self.k
    }

    /// The cycles from reset the base case covers: cycles `0` to
    /// `base_cycles - 1`.
    pub fn base_cycles(&self) -> usize {
        self.base_cycles
    }

    /// From reset, no attempt of the assertion fails in any cycle of the
    /// base case on a trace that meets the assumptions through it. The
    /// formula has no unit clauses, and its last clause says otherwise.
    pub fn base(&self) -> &Refutation {
        &self.base
    }

    /// From any state, under what the step assumes, no attempt of the
    /// assertion fails in the last cycle of the window. The unit clauses of
    /// the formula are what the step assumes, and its last clause says
    /// otherwise.
    pub fn step(&self) -> &Refutation {
        &self.step
    }
}

/// A proved assertion and the certificate of its proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The index of the assertion in the input items.
    pub property: usize,
    /// The proof.
    pub certificate: Certificate,
}

/// The outcome for one assertion, identified by its index in the input
/// items.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Assertion {
    /// Binding failed, the step was unsupported, certification failed, or
    /// the step held at no `k` up to the limit. The report lists diagnostics
    /// about assumptions shared by all assertions.
    Unknown {
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The named property it uses, when it uses one.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        property_name: Option<String>,
        /// Where the item was read from the netlist, and `None` for an
        /// item of a properties file.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        inline: Option<Inline>,
        /// The largest `k` tried for this assertion: 0 when the assertion
        /// could not be bound or no `k` was tried.
        k: usize,
        /// How many cycles from reset the base case covered for it, even
        /// when an unsupported step left `k` at zero.
        base_cycles: usize,
        /// The number of diagnostics found for this assertion.
        total: usize,
        /// Whether the diagnostic limit omitted any diagnostics.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
    },
    /// No earlier attempt failed, and no trace reaches `cycle` under the
    /// assumptions.
    ContradictoryAssumptions {
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The named property it uses, when it uses one.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        property_name: Option<String>,
        /// Where the item was read from the netlist, and `None` for an
        /// item of a properties file.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        inline: Option<Inline>,
        /// The first cycle the assumptions prevent reaching.
        cycle: usize,
    },
    /// The assertion holds in every cycle of every trace from reset that
    /// meets the assumptions, proved with a step of `k` cycles and the base
    /// case it needs.
    Proved {
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The named property it uses, when it uses one.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        property_name: Option<String>,
        /// Where the item was read from the netlist, and `None` for an
        /// item of a properties file.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        inline: Option<Inline>,
        /// The depth of the proof.
        k: usize,
        /// The cycles from reset the base case covers.
        base_cycles: usize,
    },
    /// An attempt of the assertion fails, first at `cycle`, from reset.
    Violated {
        /// The first cycle in which an attempt can fail.
        cycle: usize,
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The named property it uses, when it uses one.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        property_name: Option<String>,
        /// Where the item was read from the netlist, and `None` for an
        /// item of a properties file.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        inline: Option<Inline>,
        /// The cycle the failing attempt starts at: the first start whose
        /// attempt can fail at `cycle`.
        start: usize,
        /// The first registers that start free, by state element name, and
        /// their values in cycle 0.
        initial: InitialState,
        /// Whether `initial` leaves out some registers.
        initial_truncated: bool,
        /// The inputs of every cycle from the first to the one reported.
        /// Each input is most significant bit first. The sampling clock
        /// port is omitted. The list is cut at [`Limits::cycles`].
        cycles: Vec<BTreeMap<String, String>>,
        /// Whether `cycles` leaves out some cycles.
        truncated: bool,
    },
}

impl Assertion {
    fn unknown(
        property: usize,
        item: &Item,
        k: usize,
        base_cycles: usize,
        mut diagnostics: Vec<Diagnostic>,
        limits: Limits,
    ) -> Self {
        let total = bound_diagnostics(&mut diagnostics, limits);
        Self::Unknown {
            property,
            label: item.label.clone(),
            property_name: item.property_name.clone(),
            inline: item.inline.clone(),
            k,
            base_cycles,
            total,
            truncated: total > diagnostics.len(),
            diagnostics,
        }
    }

    /// The index of the assertion in the input items.
    fn property(&self) -> usize {
        match self {
            Assertion::Unknown { property, .. }
            | Assertion::ContradictoryAssumptions { property, .. }
            | Assertion::Proved { property, .. }
            | Assertion::Violated { property, .. } => *property,
        }
    }
}

/// The outcome of [`check`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// The assumptions are consistent through the base case, and every
    /// assertion has a result.
    Checked {
        /// The total number of assertions.
        total: usize,
        /// The number of violated assertions, including omitted results.
        violated: usize,
        /// The number of assertions that were not proved, including omitted
        /// results.
        unknown: usize,
        /// Whether the result limit omitted any assertions.
        truncated: bool,
        /// The first results in item order, skipping assumptions.
        results: Vec<Assertion>,
        /// Covers and assumptions outside the subset supported by the step.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unsupported: Option<Unsupported>,
    },
    /// No trace that ends in `cycle` meets the assumptions, while a shorter
    /// one does or `cycle` is 0. Nothing is said about the `assert`
    /// properties from that cycle on.
    ContradictoryAssumptions {
        /// The first cycle that no trace reaches under the assumptions.
        cycle: usize,
        /// The total number of assertions.
        total: usize,
        /// The number of assertions violated before `cycle`, including omitted results.
        violated: usize,
        /// The number of assertions that were not proved, including omitted
        /// results.
        unknown: usize,
        /// Whether the result limit omitted any assertions.
        truncated: bool,
        /// The first results in item order. Assertions that could be bound
        /// and had no earlier violation report the contradiction.
        results: Vec<Assertion>,
        /// Covers and assumptions outside the subset supported by the step.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unsupported: Option<Unsupported>,
    },
    /// A shared input could not be bound, the requested induction window
    /// exceeds the supported cycle range, or only shared diagnostics remain.
    Unknown {
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
    },
}

/// Shared diagnostics that can accompany results from the initialized prefix.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unsupported {
    /// The number of distinct diagnostics before applying the limit.
    pub total: usize,
    /// Whether the diagnostic limit omitted any diagnostics.
    pub truncated: bool,
    /// The first diagnostics in sorted order.
    pub diagnostics: Vec<Diagnostic>,
}

impl Report {
    /// The report as compact JSON. Fields keep their declared order and maps
    /// are sorted by name, so equal reports give equal text.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("a report always serializes")
    }
}

/// The [`Report`] of one proof with the certificates and the witness of the
/// same run.
pub struct Summary {
    /// The report, subject to the same limits as [`check`].
    pub report: Report,
    /// Every proved assertion with its certificate, in item order, whether
    /// or not the report lists the result.
    pub proofs: Vec<Proof>,
    /// Complete witness of the first violated assertion in item order,
    /// when requested and a violation was found.
    pub first_violation: Option<Assertion>,
    /// The cycles the base case lowered.
    #[cfg(test)]
    base_frames: usize,
}

/// Proves or refutes, for each `assert` property of `items`, that it holds
/// in every cycle of every trace of `netlist` from reset that meets the
/// `assume` properties, trying `k` up to the limit of `options`.
pub fn check(netlist: &Netlist<'_>, items: &[Item], options: &Options<'_>) -> Report {
    check_with_summary(netlist, items, options, false).report
}

/// The same proof as [`check`], also returning every certificate. With
/// `include_witness`, keeps a full witness for the first violated
/// assertion. The printed result and witness limits still apply to the
/// returned [`Report`].
pub fn check_with_summary(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &Options<'_>,
    include_witness: bool,
) -> Summary {
    run(
        netlist,
        items,
        options,
        include_witness,
        &mut |_, aig, assumptions, claim| refute_unlimited(aig, assumptions, claim),
    )
}

/// Which formula of a proof a refutation is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    Base,
    Step,
}

/// Builds the refutation of `claim` over `aig` under `assumptions`, as
/// [`crate::seq::induction`] does, for the part `part` of a certificate.
type Refuter<'r> = &'r mut dyn FnMut(Part, &Aig, &[Lit], Lit) -> Result<Refutation, Rejection>;

/// How one assertion ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    /// Still to be violated or proved.
    Pending,
    Violated,
    Proved,
    /// Not proved: unbound, contradictory assumptions, uncertified or
    /// beyond the limit.
    Unknown,
}

/// The lengths of the base and step windows, checked at the largest requested k.
#[derive(Clone, Copy)]
struct Window {
    base: usize,
    step: usize,
    distinct: bool,
}

impl Window {
    fn new(history: usize, k: usize, distinct: bool, held: usize) -> Option<Self> {
        if k == 0 {
            return Some(Self {
                base: 0,
                step: 0,
                distinct,
            });
        }
        let last = history.checked_add(k)?;
        let base = last.checked_add(if distinct { held } else { 0 })?;
        let step = last.checked_add(1)?;
        // The attempt compiler counts ticks with signed cycle indices.
        i64::try_from(base.max(step)).ok()?;
        Some(Self {
            base,
            step,
            distinct,
        })
    }

    /// Reducing k shortens both windows by exactly the same number of cycles.
    fn shorter_by(self, cycles: usize) -> Self {
        Self {
            base: self.base - cycles,
            step: self.step - cycles,
            ..self
        }
    }
}

/// The run of one proof: what becomes of each assertion.
struct Run {
    /// Per assertion, in item order of the assertions, how it ended.
    outcomes: Vec<Outcome>,
    /// Certificates in discovery order until the report is assembled.
    proofs: Vec<Proof>,
    /// The first violated assertion in item order, when its witness was
    /// asked for.
    first_violation: Option<Assertion>,
    /// The first results in item order of the assertions, up to the limit.
    results: Vec<Option<Assertion>>,
}

impl Run {
    /// Records that the assertion is not judged from `cycle` on, for the
    /// reason [`over_limit`] gives.
    fn leave_unjudged(
        &mut self,
        index: usize,
        property: usize,
        items: &[Item],
        cycle: usize,
        (total, truncated, diagnostics): (usize, bool, Vec<Diagnostic>),
    ) {
        self.outcomes[index] = Outcome::Unknown;
        if let Some(result) = self.results.get_mut(index) {
            *result = Some(Assertion::Unknown {
                property,
                label: items[property].label.clone(),
                property_name: items[property].property_name.clone(),
                inline: items[property].inline.clone(),
                k: 0,
                base_cycles: cycle,
                total,
                truncated,
                diagnostics,
            });
        }
    }
}

/// The first item that participates in induction and can supply its clock.
pub(super) fn clock_item(items: &[Item]) -> Option<&Item> {
    items.iter().find(|item| item.directive != Directive::Cover)
}

/// The proof, with `refuter` building each refutation of a certificate.
fn run(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &Options<'_>,
    include_witness: bool,
    refuter: Refuter<'_>,
) -> Summary {
    let mut diagnostics = Vec::new();
    let items = &*match super::inline::rebind(netlist, items) {
        Ok(items) => items,
        Err(missing) => return unknown(unbound(missing, items), options.limits),
    };
    let first = clock_item(items);
    let resolve = |module: &Module| declared_clock(module, first);
    // Induction takes no limit: its queries always end.
    let budget = Budget::default();
    let Some(unrolling) = Unrolling::build(
        netlist,
        options.reset,
        &[],
        Some(&resolve),
        &budget,
        &mut diagnostics,
    ) else {
        return unknown(diagnostics, options.limits);
    };
    let (clock, clock_bit) = shared_clock(&unrolling, first);
    let clock = clock
        .as_ref()
        .map(|(name, falling)| (name.as_str(), *falling));
    // The item of each assertion, in item order.
    let asserted: Vec<usize> = items
        .iter()
        .enumerate()
        .filter(|(_, item)| item.directive == Directive::Assert)
        .map(|(property, _)| property)
        .collect();
    let total = asserted.len();
    let mut run = Run {
        outcomes: vec![Outcome::Pending; total],
        proofs: Vec::new(),
        first_violation: None,
        results: vec![None; total.min(options.max_results)],
    };
    let mut base = Lowered::new(unrolling, items, options.open_range_steps);
    let mut unsupported = Vec::new();
    for (property, item) in items.iter().enumerate() {
        if item.directive == Directive::Cover {
            unsupported.extend(identified(
                vec![Diagnostic::new(
                    DiagnosticKind::Property,
                    None,
                    item.name(),
                    "use the bounded check for `cover property`",
                )],
                items,
                property,
            ));
            continue;
        }
        let clock = clock.expect("an item supplies the sampling clock");
        if let Err(found) = base.bind(property, item, clock, clock_bit) {
            if item.directive == Directive::Assume {
                diagnostics.extend(identified(found, items, property));
            } else {
                let index = asserted.binary_search(&property).expect("an assertion");
                run.outcomes[index] = Outcome::Unknown;
                if let Some(result) = run.results.get_mut(index) {
                    *result = Some(Assertion::unknown(
                        property,
                        item,
                        0,
                        0,
                        identified(found, items, property),
                        options.limits,
                    ));
                }
            }
        }
    }
    if !diagnostics.is_empty() {
        return unknown(diagnostics, options.limits);
    }

    // What each bound item needs of the cycles before an attempt fails: its
    // span, and the furthest cycle its sampled-value functions read back.
    let history: Vec<Option<usize>> = items
        .iter()
        .zip(&base.plans)
        .map(|(item, plan)| plan.as_ref().and_then(|plan| history(plan, &item.property)))
        .collect();
    let assumptions = base.assumptions.clone();
    let assumptions_can_step = assumptions.iter().all(|&p| history[p].is_some());
    for &property in &assumptions {
        if history[property].is_none() {
            unsupported.extend(identified(
                vec![fixed_window_needed(&items[property])],
                items,
                property,
            ));
        }
    }
    let assumed = assumptions
        .iter()
        .filter_map(|&property| history[property])
        .max()
        .unwrap_or(0);
    let held = options.reset.map_or(0, |reset| reset.cycles);
    let mut windows = Vec::with_capacity(items.len());
    for (property, item) in items.iter().enumerate() {
        if base.plans[property].is_none() {
            windows.push(None);
            continue;
        }
        let h = history[property].unwrap_or(0).max(assumed);
        // Size the initialized prefix from known histories. Adding a plan
        // without a fixed span must still preserve the reset-hold prefix.
        // Only fixed-window items can use this window in the step below.
        let distinct = item.directive == Directive::Assert && options.distinct && h == 0;
        let Some(window) = Window::new(h, options.max_k, distinct, held) else {
            let diagnostic = Diagnostic::new(
                DiagnosticKind::InductionWindow,
                None,
                item.name(),
                format!(
                    "induction window exceeds the supported cycle range (history {h}, k {}, reset hold {held})",
                    options.max_k
                ),
            );
            return unknown(vec![diagnostic], options.limits);
        };
        windows.push(Some(window));
    }

    // The base case: the bounded check from reset, without its vacuity.
    let mut contradiction = None;
    for cycle in 0.. {
        // Only live items need frames, each as far as its own window: a
        // decided assertion needs none. An assumption stays live, as a later
        // cycle of its window may be the first contradiction, and needs a
        // base check even when there are no bound assertions.
        let live = windows
            .iter()
            .zip(&base.plans)
            .any(|(window, plan)| plan.is_some() && window.is_some_and(|w| cycle < w.base));
        if !live {
            break;
        }
        let failures = base.lower();
        // Without all of an assumption, the traces from here on are not
        // those the items speak of: nothing pending is judged any further.
        if let Some(&by) = assumptions.iter().find(|&&p| base.exceeded(p)) {
            let found = over_limit(items, by, cycle, options.open_range_steps, options.limits);
            if total == 0 {
                // No assertion can carry it.
                return unknown_bounded(found);
            }
            for (index, &property) in asserted.iter().enumerate() {
                if run.outcomes[index] == Outcome::Pending {
                    run.leave_unjudged(index, property, items, cycle, found.clone());
                    base.plans[property] = None;
                }
            }
            break;
        }
        let assumed: Vec<_> = assumptions
            .iter()
            .flat_map(|&property| failures[property].iter().map(|(_, fail)| !*fail))
            .collect();
        if !base.unrolling.assume(&assumed).expect(ENDS) {
            contradiction = Some(cycle);
            break;
        }
        for (index, &property) in asserted.iter().enumerate() {
            if run.outcomes[index] != Outcome::Pending {
                continue;
            }
            // What it gave at this cycle is incomplete.
            if base.exceeded(property) {
                let found = over_limit(
                    items,
                    property,
                    cycle,
                    options.open_range_steps,
                    options.limits,
                );
                run.leave_unjudged(index, property, items, cycle, found);
                base.plans[property] = None;
                continue;
            }
            let fails = &failures[property];
            let Some((first, model)) = base
                .unrolling
                .first_true(fails.iter().map(|&(_, fail)| fail))
                .expect(ENDS)
            else {
                continue;
            };
            let failure = Failure {
                cycle,
                property,
                start: fails[first].0,
                model,
            };
            run.outcomes[index] = Outcome::Violated;
            base.plans[property] = None;
            if let Some(result) = run.results.get_mut(index) {
                *result = Some(failure.witness(&base.unrolling, items, options.limits));
            }
            if include_witness
                && run
                    .first_violation
                    .as_ref()
                    .is_none_or(|found| property < found.property())
            {
                run.first_violation = Some(failure.witness(
                    &base.unrolling,
                    items,
                    Limits {
                        cycles: cycle + 1,
                        registers: usize::MAX,
                        ..options.limits
                    },
                ));
            }
        }
    }
    // Only assertions with a fixed window under fixed-window assumptions
    // advance to the arbitrary-state step. Keep every base-case finding.
    for (index, &property) in asserted.iter().enumerate() {
        if run.outcomes[index] != Outcome::Pending {
            continue;
        }
        if contradiction.is_none() && assumptions_can_step && history[property].is_some() {
            continue;
        }
        run.outcomes[index] = Outcome::Unknown;
        base.plans[property] = None;
        if let Some(result) = run.results.get_mut(index) {
            *result = Some(match contradiction {
                Some(cycle) => Assertion::ContradictoryAssumptions {
                    property,
                    label: items[property].label.clone(),
                    property_name: items[property].property_name.clone(),
                    inline: items[property].inline.clone(),
                    cycle,
                },
                None => {
                    let item = &items[property];
                    let diagnostics = if history[property].is_none() {
                        identified(vec![fixed_window_needed(item)], items, property)
                    } else {
                        Vec::new()
                    };
                    Assertion::unknown(property, item, 0, base.len(), diagnostics, options.limits)
                }
            });
        }
    }

    // The step, from any state.
    if options.max_k > 0 && run.outcomes.contains(&Outcome::Pending) {
        let mut diagnostics = Vec::new();
        let Some(unrolling) = Unrolling::from_any_state(
            netlist,
            options.reset,
            &[],
            Some(&resolve),
            &budget,
            &mut diagnostics,
        ) else {
            return unknown(diagnostics, options.limits);
        };
        let mut any = Lowered::new(unrolling, items, options.open_range_steps);
        for ((property, item), plan) in items.iter().enumerate().zip(&base.plans) {
            // Bind only assumptions and assertions still awaiting a proof.
            if plan.is_some() {
                let clock = clock.expect("an item supplies the sampling clock");
                any.bind(property, item, clock, clock_bit)
                    .expect("an item that binds from reset binds from any state");
            }
        }
        let mut apart = DistinctStates::default();
        for k in 1..=options.max_k {
            for (index, &property) in asserted.iter().enumerate() {
                if run.outcomes[index] != Outcome::Pending {
                    continue;
                }
                let window = windows[property]
                    .expect("a bound assertion has a window")
                    .shorter_by(options.max_k - k);
                let last = window.step - 1;
                while any.len() < window.step {
                    any.lower();
                }
                // The assertion fails nowhere from its own history on, and
                // every assumption holds from its own history on: before
                // that, an attempt may read a cycle before the window.
                let fails = &any.fails;
                let mut premises: Vec<Lit> = (history[property].expect("a bound assertion")..last)
                    .map(|cycle| !fails[property][cycle])
                    .collect();
                for &assumed in &assumptions {
                    let from = history[assumed].expect("a bound assumption");
                    premises.extend((from..=last).map(|cycle| !fails[assumed][cycle]));
                }
                let target = any.fails[property][last];
                let result = if window.distinct {
                    any.unrolling
                        .distinct_query(&mut apart, k, &mut premises, target)
                } else {
                    any.unrolling.query(&premises, target)
                };
                if let SolveResult::Sat(_) = result {
                    continue;
                }
                let base_cycles = window.base;
                let item = &items[property];
                let certificate = match certificate(
                    &mut base,
                    property,
                    target,
                    &premises,
                    (k, base_cycles),
                    refuter,
                    any.unrolling.aig(),
                ) {
                    Ok(certificate) => certificate,
                    Err((part, rejection)) => {
                        run.outcomes[index] = Outcome::Unknown;
                        if let Some(result) = run.results.get_mut(index) {
                            let diagnostic = Diagnostic::new(
                                DiagnosticKind::CertificateRejected,
                                None,
                                "",
                                format!(
                                    "the proof checker rejected the {part} for `{}`: {rejection}",
                                    item.name()
                                ),
                            );
                            *result = Some(Assertion::unknown(
                                property,
                                item,
                                k,
                                base_cycles,
                                vec![diagnostic],
                                options.limits,
                            ));
                        }
                        continue;
                    }
                };
                run.outcomes[index] = Outcome::Proved;
                if let Some(result) = run.results.get_mut(index) {
                    *result = Some(Assertion::Proved {
                        property,
                        label: item.label.clone(),
                        property_name: item.property_name.clone(),
                        inline: item.inline.clone(),
                        k,
                        base_cycles,
                    });
                }
                run.proofs.push(Proof {
                    property,
                    certificate,
                });
            }
        }
    }
    for (index, &property) in asserted.iter().enumerate() {
        if run.outcomes[index] == Outcome::Pending {
            run.outcomes[index] = Outcome::Unknown;
            if let Some(result) = run.results.get_mut(index) {
                let window = windows[property].expect("a bound assertion has a window");
                *result = Some(Assertion::unknown(
                    property,
                    &items[property],
                    options.max_k,
                    window.base,
                    Vec::new(),
                    options.limits,
                ));
            }
        }
    }

    let results: Vec<Assertion> = run
        .results
        .into_iter()
        .map(|result| result.expect("each assertion has a result"))
        .collect();
    let count = |outcome| run.outcomes.iter().filter(|o| **o == outcome).count();
    let unsupported = (!unsupported.is_empty()).then(|| {
        let total = bound_diagnostics(&mut unsupported, options.limits);
        Unsupported {
            total,
            truncated: total > unsupported.len(),
            diagnostics: unsupported,
        }
    });
    let report = match (contradiction, unsupported) {
        (Some(cycle), unsupported) => Report::ContradictoryAssumptions {
            cycle,
            total,
            violated: count(Outcome::Violated),
            unknown: count(Outcome::Unknown),
            truncated: results.len() < total,
            results,
            unsupported,
        },
        (None, Some(unsupported)) if total == 0 => Report::Unknown {
            total: unsupported.total,
            truncated: unsupported.truncated,
            diagnostics: unsupported.diagnostics,
        },
        (None, unsupported) => Report::Checked {
            total,
            violated: count(Outcome::Violated),
            unknown: count(Outcome::Unknown),
            truncated: results.len() < total,
            results,
            unsupported,
        },
    };
    run.proofs.sort_unstable_by_key(|proof| proof.property);
    Summary {
        report,
        proofs: run.proofs,
        first_violation: run.first_violation,
        #[cfg(test)]
        base_frames: base.len(),
    }
}

/// The cycles of history an item needs: the span of its attempts, and the
/// furthest cycle its sampled-value functions read back.
fn history(plan: &Plan<'_>, property: &Property) -> Option<usize> {
    let span = plan.span()?;
    let lookback = expressions(property)
        .into_iter()
        .map(lookback)
        .max()
        .unwrap_or(0);
    Some(span.saturating_add(lookback))
}

fn fixed_window_needed(item: &Item) -> Diagnostic {
    Diagnostic::new(
        DiagnosticKind::Property,
        None,
        item.name(),
        "the induction step needs a fixed attempt window for each assertion and assumption",
    )
}

/// One unrolling with the items bound to it, and what survives of their
/// compilation from cycle to cycle.
struct Lowered<'a, 'p> {
    unrolling: Unrolling<'a>,
    module: Rc<Module>,
    /// Where each bit of the module that a property reads is in
    /// [`crate::seq::safety::Frame::watched`].
    watched: Vec<Option<usize>>,
    cache: BTreeMap<(*const Expr, i64), Rc<[Sample]>>,
    /// Disjunctions of each disable condition over windows of lowered ticks.
    disables: BTreeMap<*const Expr, Disjunctions>,
    /// The plan of each item, in item order, once bound.
    plans: Vec<Option<Plan<'p>>>,
    /// The items that are assumptions, in item order.
    assumptions: Vec<usize>,
    /// Per item, per cycle lowered: the literal that is 1 when some attempt
    /// of the item fails in the cycle.
    fails: Vec<Vec<Lit>>,
    /// The cycles lowered so far.
    cycles: usize,
    /// [`Options::open_range_steps`].
    open_range_steps: usize,
}

impl<'a, 'p> Lowered<'a, 'p> {
    fn new(unrolling: Unrolling<'a>, items: &[Item], open_range_steps: usize) -> Self {
        let module = unrolling.module();
        Self {
            unrolling,
            watched: vec![None; module.bit_count() as usize],
            module,
            cache: BTreeMap::new(),
            disables: BTreeMap::new(),
            plans: (0..items.len()).map(|_| None).collect(),
            assumptions: items
                .iter()
                .enumerate()
                .filter(|(_, item)| item.directive == Directive::Assume)
                .map(|(property, _)| property)
                .collect(),
            fails: vec![Vec::new(); items.len()],
            cycles: 0,
            open_range_steps,
        }
    }

    fn bind(
        &mut self,
        property: usize,
        item: &'p Item,
        clock: (&str, bool),
        port: Option<Bit>,
    ) -> Result<(), Vec<Diagnostic>> {
        bind(
            &self.module,
            &mut self.unrolling,
            &mut self.watched,
            item,
            clock,
            port,
        )?;
        self.plans[property] = Some(Plan::new(item, self.open_range_steps));
        Ok(())
    }

    /// Whether the item has run out of its open-range steps.
    fn exceeded(&self, property: usize) -> bool {
        self.plans[property].as_ref().is_some_and(Plan::exceeded)
    }

    /// The cycles lowered so far.
    fn len(&self) -> usize {
        self.cycles
    }

    /// Lowers the cycle after those lowered so far and compiles the items
    /// on it, keeping the disjunction of the failing attempts of each.
    fn lower(&mut self) -> Vec<Vec<(usize, Lit)>> {
        let tick = self.cycles as i64;
        let (aig, frames) = self.unrolling.advance();
        let mut compiler = Compiler {
            cache: &mut self.cache,
            disables: &mut self.disables,
            aig,
            frames,
            module: &self.module,
            scope: None,
            watched: &self.watched,
        };
        let mut failures = Vec::with_capacity(self.plans.len());
        for (item, plan) in self.plans.iter_mut().enumerate() {
            let Some(plan) = plan else {
                failures.push(Vec::new());
                continue;
            };
            compiler.scope = plan.scope;
            let fails = compiler.failures(plan, tick);
            let any = fails
                .iter()
                .fold(Lit::ZERO, |any, &(_, fail)| compiler.aig.or(any, fail));
            self.fails[item].push(any);
            failures.push(fails);
        }
        self.cycles += 1;
        failures
    }
}

/// A model at the first failing start and cycle of one assertion.
struct Failure {
    cycle: usize,
    property: usize,
    start: usize,
    model: sat::Model,
}

impl Failure {
    fn witness(&self, unrolling: &Unrolling<'_>, items: &[Item], limits: Limits) -> Assertion {
        let Trace {
            initial,
            initial_truncated,
            cycles,
            truncated,
        } = unrolling.trace(self.cycle, &self.model, limits);
        Assertion::Violated {
            cycle: self.cycle,
            property: self.property,
            label: items[self.property].label.clone(),
            property_name: items[self.property].property_name.clone(),
            inline: items[self.property].inline.clone(),
            start: self.start,
            initial,
            initial_truncated,
            cycles,
            truncated,
        }
    }
}

const ENDS: &str = "a query without a limit ends";

/// The report of a check that could not be run.
fn unknown(mut diagnostics: Vec<Diagnostic>, limits: Limits) -> Summary {
    let total = bound_diagnostics(&mut diagnostics, limits);
    let truncated = total > diagnostics.len();
    unknown_bounded((total, truncated, diagnostics))
}

/// [`unknown`] for diagnostics the limit has already been applied to.
fn unknown_bounded((total, truncated, diagnostics): (usize, bool, Vec<Diagnostic>)) -> Summary {
    Summary {
        report: Report::Unknown {
            total,
            truncated,
            diagnostics,
        },
        proofs: Vec::new(),
        first_violation: None,
        #[cfg(test)]
        base_frames: 0,
    }
}

impl std::fmt::Display for Part {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Part::Base => write!(f, "base case"),
            Part::Step => write!(f, "step"),
        }
    }
}

/// The certificate of a proof at `k` of the assertion `property`: the base
/// refutation over the cycles of the base case, and the step refutation,
/// under `premises`, of `target`, the failure in the last cycle of the
/// window. `Err` names the part whose refutation was rejected.
fn certificate(
    base: &mut Lowered<'_, '_>,
    property: usize,
    target: Lit,
    premises: &[Lit],
    (k, base_cycles): (usize, usize),
    refuter: Refuter<'_>,
    step: &Aig,
) -> Result<Certificate, (Part, Rejection)> {
    // The assertion fails in some cycle of the base case on a trace that
    // meets every assumption through that cycle.
    let claim = {
        let aig = base.unrolling.aig_mut();
        let mut any = Lit::ZERO;
        let mut holds = Lit::ONE;
        for cycle in 0..base_cycles {
            for &assumption in &base.assumptions {
                holds = aig.and(holds, !base.fails[assumption][cycle]);
            }
            let fails = base.fails[property][cycle];
            if fails != Lit::ZERO {
                let disjunct = aig.and(fails, holds);
                any = aig.or(any, disjunct);
            }
        }
        any
    };
    let base_proof =
        refuter(Part::Base, base.unrolling.aig(), &[], claim).map_err(|r| (Part::Base, r))?;
    let step_proof = refuter(Part::Step, step, premises, target).map_err(|r| (Part::Step, r))?;
    Ok(Certificate {
        k,
        base_cycles,
        base: base_proof,
        step: step_proof,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::liberty::Library;
    use crate::frontend::verilog::Design;
    use crate::lec::Netlist;
    use crate::rup::Rejection;
    use crate::seq::Polarity;
    use crate::sva::parse;

    const CELLS: &str = include_str!("../../fixtures/lec/gate_cells.lib");
    const HOLD: &str = include_str!("../../fixtures/lec/hold_gate.v");

    fn options() -> Options<'static> {
        Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            ..Options::default()
        }
    }

    /// The run on the hold counter with `refuter`, without the witness.
    fn prove(options: &Options<'_>, refuter: Refuter<'_>) -> Summary {
        let design = Design::parse(HOLD).unwrap();
        let library = Library::parse(CELLS).unwrap();
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: None,
        };
        let items = parse("assert property (@(posedge clk) count != 2'b11);").unwrap();
        run(&netlist, &items, options, false, refuter)
    }

    /// A refutation as [`check`] accepts it, or a rejection of `part`.
    fn refuter(
        reject: Option<Part>,
    ) -> impl FnMut(Part, &Aig, &[Lit], Lit) -> Result<Refutation, Rejection> {
        move |part, aig, assumptions, claim| {
            let proof = refute_unlimited(aig, assumptions, claim)?;
            match reject {
                Some(reject) if reject == part => Err(Rejection::NoRefutation),
                _ => Ok(proof),
            }
        }
    }

    /// The verdict of each assertion, with the kinds of its diagnostics.
    fn verdicts(source: &str, open_range_steps: usize) -> Vec<(&'static str, Vec<DiagnosticKind>)> {
        let design = Design::parse(HOLD).unwrap();
        let library = Library::parse(CELLS).unwrap();
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: None,
        };
        let settings = Options {
            open_range_steps,
            ..options()
        };
        let summary = run(
            &netlist,
            &parse(source).unwrap(),
            &settings,
            false,
            &mut refuter(None),
        );
        let Report::Checked { results, .. } = summary.report else {
            panic!("{:?}", summary.report);
        };
        let kinds = |found: &[Diagnostic]| found.iter().map(|d| d.kind).collect();
        results
            .iter()
            .map(|result| match result {
                Assertion::Proved { .. } => ("proved", Vec::new()),
                Assertion::Violated { .. } => ("violated", Vec::new()),
                Assertion::ContradictoryAssumptions { .. } => ("contradictory", Vec::new()),
                Assertion::Unknown { diagnostics, .. } => ("unknown", kinds(diagnostics)),
            })
            .collect()
    }

    #[test]
    fn a_range_without_an_upper_bound_is_searched_but_never_proved() {
        let source = "assert property (@(posedge clk) 1'b1 |-> ##[1:$] 1'b0);
            assert property (@(posedge clk) 1'b0[*1:$]);
            assert property (@(posedge clk) count != 2'b11);";
        assert_eq!(
            verdicts(source, MAX_OPEN_RANGE_STEPS),
            [
                ("unknown", vec![DiagnosticKind::Property]),
                ("violated", Vec::new()),
                ("proved", Vec::new()),
            ]
        );
    }

    #[test]
    fn running_out_of_open_range_steps_is_no_verdict() {
        let asserted = "assert property (@(posedge clk) 1'b0[*1:$]);
            assert property (@(posedge clk) count != 2'b11);";
        assert_eq!(
            verdicts(asserted, 0),
            [
                ("unknown", vec![DiagnosticKind::OpenRangeLimit]),
                ("proved", Vec::new()),
            ]
        );
        // Without all of an assumption, nothing is judged.
        let assumed = "assume property (@(posedge clk) 1'b1 |-> ##[1:$] 1'b1);
            assert property (@(posedge clk) count != 2'b11);";
        assert_eq!(
            verdicts(assumed, 0),
            [("unknown", vec![DiagnosticKind::OpenRangeLimit])]
        );
    }

    #[test]
    fn the_base_case_unrolls_only_the_windows_of_live_items() {
        let design = Design::parse(HOLD).unwrap();
        let library = Library::parse(CELLS).unwrap();
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: None,
        };
        let frames = |source: &str| {
            let items = parse(source).unwrap();
            run(&netlist, &items, &options(), false, &mut refuter(None)).base_frames
        };
        let failing = "assert property (@(posedge clk) 1'b0 ##64 1'b1);";
        assert_eq!(frames(failing), 1);
        // Once the long-window assertion fails, the remaining constant
        // assertion only needs its own base, including the reset hold.
        let holds = "assert property (@(posedge clk) 1'b1);";
        for mixed in [format!("{failing}\n{holds}"), format!("{holds}\n{failing}")] {
            assert_eq!(frames(&mixed), frames(holds));
        }
        // An assumption keeps its own window, not that of a decided assertion:
        // alone it needs what it needs beside the remaining constant one.
        let assume = "assume property (@(posedge clk) 1'b1);";
        for remaining in [String::new(), holds.to_string()] {
            let live = format!("{assume}\n{remaining}");
            let assumed = format!("{failing}\n{live}");
            assert_eq!(frames(&assumed), frames(&live));
        }
        // An assumption may still contradict in a later cycle of its window.
        let later = "assume property (@(posedge clk) 1'b1 ##8 1'b0);";
        assert_eq!(frames(&format!("{holds}\n{later}")), 9);
    }

    #[test]
    fn a_rejected_base_or_step_refutation_is_no_proof() {
        let proved = prove(&options(), &mut refuter(None));
        let Report::Checked { results, .. } = &proved.report else {
            panic!("{:?}", proved.report)
        };
        assert_eq!(
            results[0],
            Assertion::Proved {
                property: 0,
                label: None,
                property_name: None,
                inline: None,
                k: 2,
                base_cycles: 3
            }
        );
        assert_eq!(proved.proofs.len(), 1);
        for part in [Part::Base, Part::Step] {
            let rejected = prove(&options(), &mut refuter(Some(part)));
            let Report::Checked {
                results,
                violated,
                unknown,
                ..
            } = &rejected.report
            else {
                panic!("{:?}", rejected.report)
            };
            assert_eq!((*violated, *unknown, results.len()), (0, 1, 1), "{part}");
            let Assertion::Unknown {
                k,
                base_cycles,
                total,
                diagnostics,
                ..
            } = &results[0]
            else {
                panic!("{part}: {:?}", results[0])
            };
            assert_eq!((*k, *base_cycles, *total), (2, 3, 1), "{part}");
            assert_eq!(diagnostics[0].kind, DiagnosticKind::CertificateRejected);
            assert!(diagnostics[0].detail.contains(&part.to_string()), "{part}");
            assert!(rejected.proofs.is_empty(), "{part}");

            let mut limited = options();
            limited.limits.diagnostics = 0;
            let rejected = prove(&limited, &mut refuter(Some(part)));
            let Report::Checked {
                results,
                unknown: 1,
                ..
            } = rejected.report
            else {
                panic!("{:?}", rejected.report)
            };
            assert!(
                matches!(&results[0], Assertion::Unknown { total: 1, truncated: true, diagnostics, .. } if diagnostics.is_empty())
            );
            assert!(rejected.proofs.is_empty());
        }
    }
}
