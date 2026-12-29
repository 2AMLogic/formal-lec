//! Bounded checking of the accepted properties against one netlist.
//!
//! [`check`] takes the items that [`super::parse`] reads and one netlist,
//! and asks, cycle by cycle to a depth, whether an attempt of an `assert`
//! property can fail. The netlist is unrolled by the rules of
//! [`crate::seq::safety`]: the same cycles, reset, free registers, flip-flop
//! model and supported designs, a flip-flop behind a recognised clock gate
//! included. Each property is compiled into logic over
//! the unrolled cycles, with the meaning that [`super`] states and
//! [`super::Property::evaluate`] judges a trace by.
//!
//! The netlist is read as [`crate::lec`] reads it, with every instance of a
//! module of the design expanded into the compared module. A property of a
//! properties file names nets of the top module, which keep their names and
//! bits: its grammar has no hierarchical name. A property written in a
//! module below the top module ([`super::inline`]) names the nets of that
//! module, and binds through the instance: a port reads the bits, or the
//! constant, the instance joins it to, so `a[3]` of the module may be `w[7]`
//! of the top module, and an internal net its own net under the path of the
//! instance, as `u0.n`. The clock it names must be the port the instance
//! joins to the clock of the netlist. A name the module of the instance
//! lacks binds nothing, whatever a module above holds: it is a diagnostic,
//! never a net of the parent. Every instance of a module gives its own
//! results, once per instance, and [`super::inline::read`] says in which
//! order its items come.
//!
//! # Compilation
//!
//! The attempt that starts at cycle `s` reads each of its terms at a cycle
//! counted from `s`: the `i`th term of a sequence, counted from 0, is read
//! the sum of the delays before it later, which for a range `##[m:n]` is
//! every number of cycles from the sum of the lower bounds to the sum of the
//! upper bounds. A repetition `b[*m:n]` reads its term at each of `m` to
//! `n` cycles in a row from there, and ends at the last of them.
//! `$past`, `$rose`, `$fell`, `$stable` and `$changed` read cycles before
//! that one.
//!
//! A property with a `[*0…]`, `[->…]` or `[=…]` repetition has no such
//! window of cycles: a goto or non-consecutive repetition waits without
//! bound, and an empty match reads nothing. The whole of such a property,
//! its other terms included, is compiled by state machines instead, one per
//! sequence and start cycle, stepped once per cycle: a literal for each
//! delay being waited and each count reached that some trace can be in, so
//! neither number exceeds the cycles stepped, whatever the bounds written.
//! An attempt of a sequence fails at the cycle in which its last state is
//! left without a match ever, and is pending while it has a state. The
//! meaning, the verdicts and vacuity below are the same for both
//! compilations. The bullets that follow describe the other one.
//!
//! - A path through a sequence is one choice of a delay for each of its
//!   ranges and of a count for each of its repetitions. A prefix of a path
//!   holds when each of its terms is true where it is read, a repeated
//!   term at each of its cycles in a row. The compiler fills prefixes in
//!   term order at each tick, visiting only the starts for which that term
//!   can be read. It schedules no consequent before the earliest possible
//!   end of the antecedent, plus one cycle for `|=>`.
//! - An attempt of a sequence fails at cycle `n` when some path reads a term
//!   false at `n` after a holding prefix, and no path can still match: none
//!   has completed, none has a holding prefix whose next term can lie
//!   past `n`, and no repeated term is in progress with every read so far
//!   true. That is the cycle at which its last alternative dies, as the
//!   trace evaluator judges it. The attempt holds once a path is complete.
//!   An attempt that the bound cuts short, because a term it needs lies
//!   past the depth, is pending: it is no violation.
//! - An attempt of `r |-> c` or `r |=> c` fails at `n` when a path through
//!   `r` completes at cycle `e`, and the attempt of `c` that starts at `e`,
//!   one cycle later for `|=>`, fails at `n`. Every match of `r` is an
//!   obligation of its own, and a range repetition matches at each cycle
//!   its count can end at.
//! - A `disable iff (d)` condition adds to every failure that `d` is not
//!   true in any cycle from the start of the attempt through `n`: a disabled
//!   attempt fails nowhere, so a disabled assumption removes no trace, and
//!   an assertion whose every attempt is disabled in every trace passes
//!   vacuously. An attempt that finishes while enabled keeps its verdict
//!   through any later disable. For an implication to finish successfully,
//!   all antecedent alternatives and all the consequents they started must
//!   be decided.
//!
//! A net read before the first cycle is unknown, as it is for the trace
//! evaluator (16.5.1), and the compiled expressions carry that: each bit is
//! a literal that says whether it is known and one that gives its value,
//! combined by the four-state tables (11.4.4, 11.4.5, 11.4.7, 11.4.8).
//! Operands of different widths are zero extended, with the width
//! context-determined (11.6.1, 11.8.2), and a comparison of two signed
//! operands is signed (11.8.1), as [`super`] states. For a one-bit
//! net `a`, at cycle 0 `$past(a)` is unknown, `$rose(a)` is `a` and `$fell(a)`
//! is `!a`. Both `$past(1'b1)` and `!($past(a) && 1'b0)` are true there.
//! `$stable(a)` is false there and `$changed(a)` true, while
//! `$stable($past(a))` is true: two unknown bits are equal, as two `x` are.
//! The bits that are 1 are counted with the unknown ones left out (20.7), so
//! `$countones($past(a))` is 0, `$onehot0($past(a))` is true and
//! `$onehot($past(a))` false.
//!
//! A composed property ([`super::Body::Composed`]: parentheses or a
//! sequence or property operator) is compiled a third way, repetitions of
//! every kind included. Each sequence becomes a regular expression over cycles, by
//! the definitions of 16.9, and an attempt holds a literal for each of its
//! derivatives that some length of match is left to. Per attempt and cycle,
//! `first_match` steps the attempts of its operand beside them, and goes on
//! only while its own start has had no match. The property operators and
//! the implications then combine a literal for "true
//! by now" with one for "false by now", and an assertion fails in the cycle
//! the latter first holds. The number of derivatives of `intersect` and
//! `and` can grow with the product of those of their operands.
//!
//! # Open ranges
//!
//! A property with `##[m:$]`, `[*m:$]`, `[->m:$]`, `[=m:$]` or a shorthand
//! of one is compiled by state machines, or by derivatives when composed.
//! All the delays or counts from the lower bound on are one state.
//!
//! A [`Assertion::BoundedPass`] of such a property has `pending`: whether
//! some enabled attempt can still be undecided at cycle `depth`, on a trace
//! that meets every assumption through it. A `disable iff` that aborts an
//! attempt leaves it decided. The pass applies through `depth` alone: it
//! does not say that what is pending is ever met.
//!
//! The states can still grow with the depth, and with the product of the
//! operands of a composed expression, so each item with an open range may
//! take at most [`Options::open_range_steps`] matching steps
//! ([`MAX_OPEN_RANGE_STEPS`] by default) over the whole check. A step is one
//! delay or count state of one attempt advanced by one cycle; for a
//! composed property, one move of one residual taken or derived. The count
//! depends on the property, the netlist and the depth alone. The pairing of
//! antecedent and consequent attempts, and the solver, are not counted: the
//! conflicts of [`Options::budget`] limit the latter.
//!
//! An item that needs more has a [`DiagnosticKind::OpenRangeLimit`]
//! diagnostic in an [`Assertion::Unknown`] or [`Cover::Unknown`] result,
//! counted as unknown, never a pass or an unreached cover. A violation or a
//! reached cover found at an earlier cycle stands. When the item is an
//! assumption, the traces from that cycle on are not known, so every item
//! still unjudged has that diagnostic, those without an open range too. With
//! no assertion and no cover to carry it, the report is [`Report::Unknown`].
//!
//! # Verdicts
//!
//! An attempt starts at every cycle (16.14). At cycle `n`:
//!
//! - when no trace of `n + 1` cycles meets every `assume` property in all
//!   its cycles, the report is [`Report::ContradictoryAssumptions`]. It keeps
//!   each violation found on a shorter prefix. A trace
//!   meets an assumption in a cycle when none of its attempts fails there:
//!   an attempt still pending or disabled removes no trace.
//! - otherwise, each assertion gets its own result in [`Report::Checked`].
//!   [`Assertion::Violated`] records the earliest failing cycle and the
//!   earliest start that can fail there, with a witness. Only assumptions
//!   through that cycle constrain the witness.
//! - [`Assertion::BoundedPass`] describes an assertion with no such failure.
//!   Its [`Antecedent`] records whether the pass is vacuous: whether every
//!   attempt is disabled, or whether a trace satisfying the assumptions
//!   through the full depth matches the antecedent within that depth, from
//!   an attempt that is not disabled before the match.
//! - For a composed property the [`Antecedent`] follows 16.14.8. One with a
//!   sequence outside its antecedents, as in `not s` or `(a |-> b) and c`,
//!   is nonvacuous in every enabled attempt and reports [`Antecedent::None`].
//!   One whose every evaluation need not be nonvacuous, such as
//!   implications alone, a followed-by, `implies` or an `if` without `else`,
//!   reports [`Antecedent::Matches`] when some attempt can be nonvacuous
//!   (for an implication, when its antecedent can match), and
//!   [`Antecedent::NeverMatches`] when none can.
//!
//! All assertions are checked. The report includes the first
//! [`Options::max_results`] results in item order. The counts of violated and
//! unknown assertions include results beyond that limit. [`check_with_summary`]
//! also counts every vacuous pass and can return the complete witness of the
//! first violated assertion in item order, even if its result was omitted.
//!
//! A bounded pass is no proof: a longer trace may still fail an attempt, or
//! show that the assumptions cannot be met. The witness lists at most
//! [`Limits::cycles`] cycles and [`Limits::registers`] free registers, and
//! the report says when it was cut. The proof for all time is
//! [`super::induction`], which runs this check as its base case and compiles
//! the step with the same plans and compiler.
//!
//! # Covers
//!
//! A `cover` property is searched for in the same unrolling, and its results
//! are in the [`Covers`] of the report, apart from those of the assertions.
//! An attempt *reaches* it at cycle `n` when [`super::Property::evaluate`]
//! gives [`super::Verdict::Holds`] on the trace of the first `n + 1` cycles:
//!
//! - a sequence has a completed match, enabled from the start of the attempt
//!   through `n`;
//! - an implication has a match of its antecedent, every alternative of the
//!   antecedent is decided, and the consequent of every match has matched,
//!   all enabled through `n`. A vacuous attempt reaches nothing, nor does one
//!   with a failed or a pending consequent.
//!
//! [`Cover::Reached`] gives the earliest such cycle in `0..=depth`, the
//! earliest start that reaches it there, and a witness that meets every
//! `assume` property through that cycle, that cycle included. With no such
//! cycle the result is [`Cover::NotReached`] when the assumptions can be met
//! through the depth, and [`Cover::ContradictoryAssumptions`] otherwise: no
//! cover is reached at or after the first contradictory cycle. A cover
//! restricts no trace and changes no assertion result or vacuity.
//!
//! # Traces
//!
//! [`trace::vcd`] writes the witness of a `Violated` result as a VCD file
//! ([`crate::vcd`]): the netlist replayed over the cycles of the witness,
//! every named net and register of it, from the first cycle to the one in
//! which the attempt fails. The replay is judged by
//! [`super::Property::evaluate`] before the file is given.
//! [`trace::cover_vcd`] does the same for a `Reached` cover. A trace needs the
//! whole witness, so a cut one is refused with the limit to raise; the
//! search is the same at any limit, and a second [`check`] with the limit
//! raised gives a full witness.
//!
//! # Clock
//!
//! The clock and the edge a property names must match the one-bit primary
//! input its flip-flops are clocked by and the edge they take.
//! A disagreement is a [`DiagnosticKind::PropertyClock`] diagnostic.
//! A netlist with no flip-flop
//! has no clock of its own. On a combinational netlist, the first item
//! defines the sampling clock and edge for all items. A name absent from
//! the module denotes an external clock. A declared sampling clock must
//! be a one-bit primary input and follows the same clock-as-data and reset
//! rules as a flip-flop clock. Each cycle represents one tick of that clock.
//! For an item below the top module, the clock is judged through the
//! instance: it must be the net the instance joins to that one-bit input,
//! or, absent from its module, the name of the external clock, which no port
//! or net of a parent is; either way on the edge the check samples.
//!
//! A property that names a net the module lacks or selects outside a net is
//! a [`DiagnosticKind::Property`] diagnostic. An assertion with a binding diagnostic has an
//! [`Assertion::Unknown`] result. The other assertions are still checked.
//! A binding diagnostic in an assumption or a defect in the shared netlist,
//! sampling clock or reset gives a [`Report::Unknown`] for the batch.
//!
//! # Where an item was read
//!
//! Each result says, besides the index of its item, whether that item was
//! read from the body of a module of the netlist: its `inline` field holds
//! an [`Inline`], the path of the instance whose module holds the statement,
//! empty in the top module, and the line of the netlist. An item of a
//! properties file has none. A diagnostic names the item it is about by its
//! label, or `line N`, under the path of its instance when it stands below
//! the top module, as `u0.p` and `u0.line 12`.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::sva::bounded::{check, Antecedent, Assertion, Options, Report};
//! use formal_lec::sva::parse;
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
//! let design = Design::parse(
//!     "module m (input clk, input d, output q);
//!     DFF r (.D(d), .CK(clk), .Q(q));
//! endmodule",
//! )
//! .unwrap();
//! let netlist = Netlist { design: &design, library: &library, top: None };
//! let options = Options { depth: 3, ..Options::default() };
//! // The register starts free, so `q` can be the other value than `d` in
//! // cycle 0.
//! let items = parse("assert property (@(posedge clk) d |-> q);").unwrap();
//! let Report::Checked { results, .. } = check(&netlist, &items, &options) else {
//!     panic!("expected results");
//! };
//! assert!(matches!(results[0], Assertion::Violated { cycle: 0, property: 0, start: 0, .. }));
//! // From cycle 1 on, `q` is what `d` was one cycle before. At cycle 0 the
//! // antecedent is unknown, so that attempt is vacuous.
//! let items = parse("assert property (@(posedge clk) $past(d) |-> q);").unwrap();
//! let Report::Checked { results, .. } = check(&netlist, &items, &options) else {
//!     panic!("expected results");
//! };
//! assert!(matches!(results[0], Assertion::BoundedPass {
//!     depth: 3, antecedent: Antecedent::Matches, ..
//! }));
//! ```

mod automaton;
mod composed;
pub mod trace;

use std::collections::BTreeMap;
use std::rc::Rc;

use serde::{Deserialize, Serialize};

use super::composed::body_exprs;
use super::{
    BinaryOp, Body, Delay, Directive, Edge, Expr, ExprKind, Inline, Item, Property, Repetition,
    Select, Sequence, INT_BITS,
};
use crate::aig::{Aig, Lit};
use crate::frontend::verilog::{Bit, Expansion, Module, Net, Signal};
use crate::lec::{self, Diagnostic, DiagnosticKind, Netlist};
use crate::limit::{Budget, Limit, Snapshot};
use crate::seq::safety::{Frame, Trace, Unrolling};
use crate::seq::{InitialState, Reset};

pub use crate::seq::safety::Limits;
use crate::seq::safety::SamplingClock;

/// How [`check`] runs a check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The last cycle in which a failing attempt is looked for.
    pub depth: usize,
    /// The most assertion results, and apart from them the most cover
    /// results, to include, in item order. Defaults to 100.
    pub max_results: usize,
    /// The bounds of the report.
    pub limits: Limits,
    /// The reset. `None` asserts none, so every register starts free.
    pub reset: Option<Reset<'a>>,
    /// The conflicts the whole run may spend. `None` for no limit. A budget
    /// is one run's: what it has spent stays spent.
    pub budget: Option<&'a Budget>,
    /// The most matching steps one item with a range without an upper bound
    /// (`##[m:$]`, `[*m:$]`, `[->m:$]`, `[=m:$]` and their shorthands) may
    /// take over all the cycles of the check, as the module documentation
    /// counts them under "Open ranges". Other items are not limited by it.
    pub open_range_steps: usize,
}

impl Default for Options<'_> {
    /// The options of [`check`]: depth 0, the default [`Limits`], and no
    /// reset.
    fn default() -> Self {
        Self {
            depth: 0,
            max_results: 100,
            limits: Limits::default(),
            reset: None,
            budget: None,
            open_range_steps: MAX_OPEN_RANGE_STEPS,
        }
    }
}

/// The default of [`Options::open_range_steps`].
pub const MAX_OPEN_RANGE_STEPS: usize = 1 << 20;

/// The matching steps one item may still take. Only an item with a range
/// without an upper bound is limited.
#[derive(Clone, Copy, Debug)]
struct Work {
    left: usize,
    exceeded: bool,
}

impl Default for Work {
    fn default() -> Self {
        Self::new(usize::MAX)
    }
}

impl Work {
    fn new(left: usize) -> Self {
        Self {
            left,
            exceeded: false,
        }
    }

    /// Takes `steps`, and says whether the limit still holds. Once it has
    /// not, it never does again.
    fn charge(&mut self, steps: usize) -> bool {
        match self.left.checked_sub(steps) {
            Some(left) if !self.exceeded => self.left = left,
            _ => self.exceeded = true,
        }
        !self.exceeded
    }
}

/// Whether the antecedent of an `assert` property can match within the
/// depth of a bounded pass, or whether every attempt is disabled instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Antecedent {
    /// The property is a sequence, and has no antecedent: each attempt is
    /// judged on its body, unless it is disabled, which some attempt is not.
    None,
    /// Every attempt within the depth is disabled by the `disable iff`
    /// condition, in every trace that meets the assumptions. No attempt is
    /// judged on its body, and the pass is vacuous.
    Disabled,
    /// No trace that meets the assumptions matches the antecedent from an
    /// attempt within the depth that is not disabled before the match. The
    /// pass is vacuous.
    NeverMatches,
    /// Some trace that meets the assumptions matches it from such an
    /// attempt.
    Matches,
}

/// The outcome of [`check`].
///
/// A [`Report::Checked`] that a limit stopped is written with the verdict
/// `unknown`, with all of its fields, and read back as `Checked`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// The assumptions are consistent through the requested depth, or through
    /// the cycles checked before a limit.
    Checked {
        /// The total number of assertions.
        total: usize,
        /// The number of violated assertions, including omitted results.
        violated: usize,
        /// The number of assertions that could not be bound, including omitted results.
        unknown: usize,
        /// Whether the result limit omitted any assertions.
        truncated: bool,
        /// The first results in item order, skipping assumptions and covers.
        results: Vec<Assertion>,
        /// The results of the `cover` properties. `None`, and left out of the
        /// JSON, when the items hold none.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        covers: Option<Covers>,
        /// The limit that stopped the check, when one did. What it had not
        /// judged by then is `unknown`, and counted as such. `None`, and left
        /// out of the JSON, when no limit did.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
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
        /// The number of assertions that could not be bound, including omitted results.
        unknown: usize,
        /// Whether the result limit omitted any assertions.
        truncated: bool,
        /// The first results in item order. Assertions that could be bound
        /// and had no earlier violation report the contradiction.
        results: Vec<Assertion>,
        /// The results of the `cover` properties, as in [`Report::Checked`].
        #[serde(default, skip_serializing_if = "Option::is_none")]
        covers: Option<Covers>,
    },
    /// A shared input to the check, such as the netlist or an assumption,
    /// could not be bound.
    Unknown {
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
        /// The limit that stopped the check before it judged this, and how
        /// far it got. `None`, and left out of the JSON, when no limit did.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
    },
}

impl Serialize for Report {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        /// A stopped check, its fields in the order of [`Report::Checked`].
        #[derive(Serialize)]
        struct Undecided<'a> {
            verdict: &'static str,
            total: usize,
            violated: usize,
            unknown: usize,
            truncated: bool,
            results: &'a [Assertion],
            #[serde(skip_serializing_if = "Option::is_none")]
            covers: Option<&'a Covers>,
            limit: Stopped,
        }
        match self {
            Self::Checked {
                total,
                violated,
                unknown,
                truncated,
                results,
                covers,
                limit: Some(limit),
            } => Undecided {
                verdict: "unknown",
                total: *total,
                violated: *violated,
                unknown: *unknown,
                truncated: *truncated,
                results,
                covers: covers.as_ref(),
                limit: *limit,
            }
            .serialize(serializer),
            // The derived form, the inherent function of `remote`.
            _ => Report::serialize(self, serializer),
        }
    }
}

impl<'de> Deserialize<'de> for Report {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let mut value = serde_json::Value::deserialize(deserializer)?;
        // Only a stopped check has results under `unknown`.
        if value["verdict"] == "unknown" && value.get("results").is_some() {
            value["verdict"] = "checked".into();
        }
        // The derived form, the inherent function of `remote`.
        Report::deserialize(value).map_err(serde::de::Error::custom)
    }
}

/// How far a property check got when a limit stopped it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stopped {
    /// The limit that was hit.
    pub hit: Limit,
    /// The last cycle up to which every attempt still unjudged was shown not
    /// to fail, or for a cover not to succeed. `None`, `null` in the JSON,
    /// when not even cycle 0 was settled.
    pub checked_through: Option<usize>,
}

/// The outcome for one assertion, identified by its index in the input items.
/// An item read from a module of the netlist also carries `inline`: the path
/// of its instance, empty in the top module, and its line of the netlist. One
/// of a properties file carries none.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Assertion {
    /// This assertion could not be bound to the shared netlist and clock.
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
        /// The number of diagnostics found for this assertion.
        total: usize,
        /// Whether the diagnostic limit omitted any diagnostics.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
        /// The limit that stopped the check before it judged this, and how
        /// far it got. `None`, and left out of the JSON, when no limit did.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
    },
    /// No earlier attempt failed, and no trace reaches `cycle` under the assumptions.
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
    /// No attempt fails through the depth.
    BoundedPass {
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
        /// The last cycle checked.
        depth: usize,
        /// Whether the antecedent could match under the full assumptions
        /// from an attempt that is not disabled, or every attempt is.
        antecedent: Antecedent,
        /// For a property with a range without an upper bound, whether
        /// some enabled attempt can still be undecided at cycle `depth` on
        /// a trace that meets the assumptions through it. The pass says
        /// nothing past `depth` about such an attempt. `None`, and left
        /// out of the JSON, for every other property.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pending: Option<bool>,
    },
    /// An attempt of an `assert` property fails, first at `cycle`.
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

/// The results of the `cover` properties of one check.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Covers {
    /// The total number of covers.
    pub total: usize,
    /// The number of covers reached, including omitted results.
    pub reached: usize,
    /// The number of covers that could not be bound, including omitted results.
    pub unknown: usize,
    /// Whether [`Options::max_results`] omitted any covers.
    pub truncated: bool,
    /// The first results in item order.
    pub results: Vec<Cover>,
}

/// The outcome for one cover, identified by its index in the input items.
/// `inline` is as in [`Assertion`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Cover {
    /// This cover could not be bound to the shared netlist and clock.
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
        /// The number of diagnostics found for this cover.
        total: usize,
        /// Whether the diagnostic limit omitted any diagnostics.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
        /// The limit that stopped the check before it judged this, and how
        /// far it got. `None`, and left out of the JSON, when no limit did.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        limit: Option<Stopped>,
    },
    /// No earlier attempt reaches it, and no trace reaches `cycle` under the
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
    /// No attempt reaches it through the depth. A longer trace may.
    NotReached {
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
        /// The last cycle searched.
        depth: usize,
    },
    /// An attempt reaches it, first at `cycle`.
    Reached {
        /// The first cycle in which an attempt can complete successfully.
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
        /// The first start whose attempt can complete at `cycle`.
        start: usize,
        /// The first registers that start free, as in
        /// [`Assertion::Violated`].
        initial: InitialState,
        /// Whether `initial` leaves out some registers.
        initial_truncated: bool,
        /// The inputs of every cycle from the first to the one reported, as
        /// in [`Assertion::Violated`].
        cycles: Vec<BTreeMap<String, String>>,
        /// Whether `cycles` leaves out some cycles.
        truncated: bool,
    },
}

impl Report {
    /// The report as compact JSON. Fields keep their declared order and maps
    /// are sorted by name, so equal reports give equal text.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("a report always serializes")
    }
}

/// Checks the `assert` properties of `items` on `netlist`, and searches for
/// its `cover` properties, under its `assume` properties, up to the depth of
/// `options`.
pub fn check(netlist: &Netlist<'_>, items: &[Item], options: &Options<'_>) -> Report {
    run(netlist, items, options, Detail::Results).report
}

/// The [`Report`] and the item-order summaries from a single bounded check.
pub struct Summary {
    /// The report, subject to the same limits as [`check`].
    pub report: Report,
    /// Vacuous passes across all assertions.
    pub vacuity: Vacuity,
    /// Complete witness of the first violated assertion in item order,
    /// when requested and a violation was found.
    pub first_violation: Option<Assertion>,
    /// Complete witness of the first reached cover in item order, when
    /// requested and a cover was reached.
    pub first_reached: Option<Cover>,
}

/// Vacuous passes through the requested depth.
#[derive(Clone, Default)]
pub struct Vacuity {
    /// Number of passes whose antecedent never matched or whose attempts were all disabled.
    pub total: usize,
    /// Item index and reason for the first [`Options::max_results`] such passes.
    pub passes: Vec<(usize, Antecedent)>,
}

impl Vacuity {
    fn record(&mut self, property: usize, antecedent: Antecedent, limit: usize) {
        if matches!(antecedent, Antecedent::NeverMatches | Antecedent::Disabled) {
            self.total += 1;
            if self.passes.len() < limit {
                self.passes.push((property, antecedent));
            }
        }
    }
}

/// Aggregate outcome over all items through the requested depth. A cover
/// that is reached or not changes nothing here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// At least one assertion failed on a reachable prefix.
    Violated,
    /// The batch, an assertion or a cover is unknown, or the assumptions are
    /// contradictory.
    Undecided,
    /// Every assertion passed and at least one pass is vacuous.
    Vacuous,
    /// Every assertion passed and every pass is nonvacuous.
    BoundedPass,
}

impl Summary {
    /// Classifies the whole batch, independent of the number of details requested.
    pub fn outcome(&self) -> Outcome {
        match &self.report {
            Report::Checked { violated: 1.., .. }
            | Report::ContradictoryAssumptions { violated: 1.., .. } => Outcome::Violated,
            Report::Checked { limit: Some(_), .. } => Outcome::Undecided,
            Report::Checked {
                covers: Some(Covers { unknown: 1.., .. }),
                ..
            } => Outcome::Undecided,
            Report::Checked { unknown: 0, .. } if self.vacuity.total > 0 => Outcome::Vacuous,
            Report::Checked { unknown: 0, .. } => Outcome::BoundedPass,
            _ => Outcome::Undecided,
        }
    }
}

/// Checks the same properties as [`check`], also summarizing vacuous passes
/// across all items. With `include_witness`, keeps a full witness for the
/// first violated assertion and for the first reached cover. The printed result and witness limits still
/// apply to the returned [`Report`].
pub fn check_with_summary(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &Options<'_>,
    include_witness: bool,
) -> Summary {
    let detail = if include_witness {
        Detail::SummaryAndWitness
    } else {
        Detail::Summary
    };
    run(netlist, items, options, detail)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Detail {
    Results,
    Summary,
    SummaryAndWitness,
}

fn run(netlist: &Netlist<'_>, items: &[Item], options: &Options<'_>, detail: Detail) -> Summary {
    let budget = options.budget.cloned().unwrap_or_default();
    let mut diagnostics = Vec::new();
    let items = &*match super::inline::rebind(netlist, items) {
        Ok(items) => items,
        Err(missing) => return unknown(unbound(missing, items), options.limits),
    };
    let resolve = |module: &Module| declared_clock(module, items);
    let sampling: Option<SamplingClock<'_>> = items
        .first()
        .map(|_| &resolve as &dyn Fn(&Module) -> Option<(String, bool)>);
    // What a check stopped before it judged any item reports.
    let unbuilt = || Report::Unknown {
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        limit: Some(Stopped {
            hit: Limit::Conflicts,
            checked_through: None,
        }),
    };
    budget.publish(Snapshot::Sva(unbuilt(), Vacuity::default()));
    let unrolling = Unrolling::build(
        netlist,
        options.reset,
        &[],
        sampling,
        &budget,
        &mut diagnostics,
    );
    // Lowering asks the solver about controls: what it built on a stopped
    // query is not to be relied on.
    if budget.exhausted() {
        return Summary {
            report: unbuilt(),
            vacuity: Vacuity::default(),
            first_violation: None,
            first_reached: None,
        };
    }
    let Some(mut unrolling) = unrolling else {
        return unknown(diagnostics, options.limits);
    };
    // The netlist with its hierarchy expanded. A property of the top module
    // names its nets, which keep their names and bits; one of an instance
    // below names the nets of that instance's module, and binds through
    // the expansion of the instance.
    let module = unrolling.module();
    let module: &Module = &module;
    let (clock, clock_bit) = shared_clock(&unrolling, items);
    let clock = clock
        .as_ref()
        .map(|(name, falling)| (name.as_str(), *falling));
    let total = items
        .iter()
        .filter(|item| item.directive == Directive::Assert)
        .count();
    let mut results = vec![None; total.min(options.max_results)];
    let cover_total = items
        .iter()
        .filter(|item| item.directive == Directive::Cover)
        .count();
    let mut cover_results = vec![None; cover_total.min(options.max_results)];
    let mut covers = Vec::new();
    let mut cover_index = 0;
    let mut watched = vec![None; module.bit_count() as usize];
    let mut assumptions = Vec::new();
    let mut assumption_items = Vec::new();
    let mut assertions = Vec::new();
    let mut index = 0;
    for (property, item) in items.iter().enumerate() {
        let clock = clock.expect("an item supplies the sampling clock");
        let plan = bind(module, &mut unrolling, &mut watched, item, clock, clock_bit)
            .map(|()| Plan::new(item, options.open_range_steps));
        let inline = item.inline.clone();
        match (item.directive, plan) {
            (Directive::Assume, Ok(plan)) => {
                assumptions.push(plan);
                assumption_items.push(property);
            }
            (Directive::Assume, Err(found)) => {
                diagnostics.extend(identified(found, items, property));
            }
            (Directive::Assert, Ok(plan)) => assertions.push(Pending {
                index,
                property,
                plan,
                matched: Lit::ZERO,
                not_disabled: None,
                open: None,
                failures: Vec::new(),
            }),
            (Directive::Assert, Err(mut diagnostics)) => {
                if let Some(result) = results.get_mut(index) {
                    let total = bound_diagnostics(&mut diagnostics, options.limits);
                    *result = Some(Assertion::Unknown {
                        property,
                        label: item.label.clone(),
                        property_name: item.property_name.clone(),
                        inline,
                        total,
                        truncated: total > diagnostics.len(),
                        diagnostics,
                        limit: None,
                    });
                }
            }
            (Directive::Cover, Ok(plan)) => covers.push(PendingCover {
                index: cover_index,
                property,
                plan,
                hits: Vec::new(),
            }),
            (Directive::Cover, Err(mut diagnostics)) => {
                if let Some(result) = cover_results.get_mut(cover_index) {
                    let total = bound_diagnostics(&mut diagnostics, options.limits);
                    *result = Some(Cover::Unknown {
                        property,
                        label: item.label.clone(),
                        property_name: item.property_name.clone(),
                        inline,
                        total,
                        truncated: total > diagnostics.len(),
                        diagnostics,
                        limit: None,
                    });
                }
            }
        }
        index += usize::from(item.directive == Directive::Assert);
        cover_index += usize::from(item.directive == Directive::Cover);
    }
    if !diagnostics.is_empty() {
        return unknown(diagnostics, options.limits);
    }

    let bound_assertions = assertions.len();
    let unknown = total - bound_assertions;
    let bound_covers = covers.len();
    let mut cache = BTreeMap::new();
    let mut disables = BTreeMap::new();
    let mut contradiction = None;
    // Failures arrive in cycle order. Keep the model for the lowest item
    // index seen, then expand only the final selection into a full witness.
    let mut first_violation: Option<Found> = None;
    let mut first_reached: Option<Found> = None;
    // The report of a check stopped now: everything not yet judged is
    // unknown. It is amended as items are judged.
    let mut stopped = None;
    budget.publish(Snapshot::Sva(
        {
            let limit = Stopped {
                hit: Limit::Conflicts,
                checked_through: None,
            };
            let mut results = results.clone();
            let asserts = items
                .iter()
                .enumerate()
                .filter(|(_, item)| item.directive == Directive::Assert);
            for (result, (property, _)) in results.iter_mut().zip(asserts) {
                result.get_or_insert_with(|| stopped_assertion(items, property, limit));
            }
            let mut cover_results = cover_results.clone();
            let cover_items = items
                .iter()
                .enumerate()
                .filter(|(_, item)| item.directive == Directive::Cover);
            for (result, (property, _)) in cover_results.iter_mut().zip(cover_items) {
                result.get_or_insert_with(|| stopped_cover(items, property, limit));
            }
            Report::Checked {
                total,
                violated: 0,
                unknown: total,
                truncated: results.len() < total,
                results: results.into_iter().flatten().collect(),
                covers: (cover_total > 0).then(|| Covers {
                    total: cover_total,
                    reached: 0,
                    unknown: cover_total,
                    truncated: cover_results.len() < cover_total,
                    results: cover_results.into_iter().flatten().collect(),
                }),
                limit: Some(limit),
            }
        },
        Vacuity::default(),
    ));
    // The items that ran out of their open-range steps.
    let (mut limited, mut limited_covers) = (0, 0);
    for cycle in 0..=options.depth {
        let tick = i64::try_from(cycle).expect("a cycle number fits in an i64");
        let (aig, frames) = unrolling.advance();
        let mut compiler = Compiler {
            aig,
            frames,
            module,
            scope: None,
            watched: &watched,
            cache: &mut cache,
            disables: &mut disables,
        };
        let mut assumed = Vec::new();
        // The first assumption to run out of its steps: without all of it,
        // the traces are not those the items speak of.
        let mut exceeded = None;
        for (plan, &property) in assumptions.iter_mut().zip(&assumption_items) {
            compiler.scope = plan.scope;
            assumed.extend(
                compiler
                    .failures(plan, tick)
                    .into_iter()
                    .map(|(_, fail)| !fail),
            );
            if plan.form.exceeded() {
                exceeded = Some(property);
                break;
            }
        }
        if let Some(by) = exceeded {
            let found = over_limit(items, by, cycle, options.open_range_steps, options.limits);
            // With no assertion or cover, no result can carry it.
            if total + cover_total == 0 {
                return unknown_bounded(found);
            }
            limited += assertions.len();
            limited_covers += covers.len();
            let assertions = assertions.drain(..).filter_map(|assertion| {
                let result = results.get_mut(assertion.index)?;
                let unjudged = limited_assertion(items, assertion.property, found.clone());
                *result = Some(unjudged.clone());
                Some((assertion.index, unjudged))
            });
            let assertions: Vec<_> = assertions.collect();
            let covers = covers.drain(..).filter_map(|cover| {
                let result = cover_results.get_mut(cover.index)?;
                let unsearched = limited_cover(items, cover.property, found.clone());
                *result = Some(unsearched.clone());
                Some((cover.index, unsearched))
            });
            let covers: Vec<_> = covers.collect();
            budget.amend(|snapshot| {
                if let Snapshot::Sva(
                    Report::Checked {
                        results,
                        covers: cover_report,
                        ..
                    },
                    _,
                ) = snapshot
                {
                    for (index, result) in assertions {
                        results[index] = result;
                    }
                    if let Some(report) = cover_report {
                        for (index, result) in covers {
                            report.results[index] = result;
                        }
                    }
                }
            });
            break;
        }
        for assertion in &mut assertions {
            let plan = &mut assertion.plan;
            compiler.scope = plan.scope;
            assertion.failures = compiler.failures(plan, tick);
            if cycle == options.depth
                && (detail != Detail::Results || assertion.index < results.len())
                && !plan.form.exceeded()
            {
                (assertion.matched, assertion.not_disabled) = compiler.vacuity(plan, tick);
                assertion.open = compiler.pending(plan, tick);
            }
        }
        for cover in &mut covers {
            compiler.scope = cover.plan.scope;
            cover.hits = compiler.hits(&mut cover.plan, tick);
        }
        let halted = Stopped {
            hit: Limit::Conflicts,
            checked_through: cycle.checked_sub(1),
        };
        match unrolling.assume(&assumed) {
            Some(true) => {}
            Some(false) => {
                contradiction = Some(cycle);
                break;
            }
            None => {
                stopped = Some(halted);
                break;
            }
        }
        assertions.retain(|assertion| {
            // What it gave at this cycle is incomplete.
            if assertion.plan.form.exceeded() {
                limited += 1;
                if let Some(result) = results.get_mut(assertion.index) {
                    let found = over_limit(
                        items,
                        assertion.property,
                        cycle,
                        options.open_range_steps,
                        options.limits,
                    );
                    let unjudged = limited_assertion(items, assertion.property, found);
                    *result = Some(unjudged.clone());
                    budget.amend(|snapshot| {
                        if let Snapshot::Sva(Report::Checked { results, .. }, _) = snapshot {
                            results[assertion.index] = unjudged;
                        }
                    });
                }
                return false;
            }
            let failures = &assertion.failures;
            let Some(Some((first, model))) =
                unrolling.first_true(failures.iter().map(|&(_, fail)| fail))
            else {
                return true;
            };
            let property = assertion.property;
            let failure = Found {
                cycle,
                property,
                start: failures[first].0,
                model,
            };
            let slot = results.get_mut(assertion.index);
            let violation = slot.map(|result| {
                let violation = failure.violation(&unrolling, items, options.limits);
                result.insert(violation).clone()
            });
            budget.amend(|snapshot| {
                if let Snapshot::Sva(
                    Report::Checked {
                        violated,
                        unknown,
                        results,
                        ..
                    },
                    _,
                ) = snapshot
                {
                    *violated += 1;
                    *unknown -= 1;
                    if let Some(violation) = violation {
                        results[assertion.index] = violation;
                    }
                }
            });
            if detail == Detail::SummaryAndWitness
                && first_violation
                    .as_ref()
                    .is_none_or(|found| property < found.property)
            {
                first_violation = Some(failure);
            }
            false
        });
        // The assumptions through this cycle are asserted by now.
        covers.retain(|cover| {
            if cover.plan.form.exceeded() {
                limited_covers += 1;
                if let Some(result) = cover_results.get_mut(cover.index) {
                    let found = over_limit(
                        items,
                        cover.property,
                        cycle,
                        options.open_range_steps,
                        options.limits,
                    );
                    let unsearched = limited_cover(items, cover.property, found);
                    *result = Some(unsearched.clone());
                    budget.amend(|snapshot| {
                        if let Snapshot::Sva(
                            Report::Checked {
                                covers: Some(covers),
                                ..
                            },
                            _,
                        ) = snapshot
                        {
                            covers.results[cover.index] = unsearched;
                        }
                    });
                }
                return false;
            }
            let hits = &cover.hits;
            let Some(Some((first, model))) = unrolling.first_true(hits.iter().map(|&(_, hit)| hit))
            else {
                return true;
            };
            let property = cover.property;
            let found = Found {
                cycle,
                property,
                start: hits[first].0,
                model,
            };
            let slot = cover_results.get_mut(cover.index);
            let hit = slot.map(|result| {
                let hit = found.reached(&unrolling, items, options.limits);
                result.insert(hit).clone()
            });
            budget.amend(|snapshot| {
                if let Snapshot::Sva(
                    Report::Checked {
                        covers: Some(covers),
                        ..
                    },
                    _,
                ) = snapshot
                {
                    covers.reached += 1;
                    covers.unknown -= 1;
                    if let Some(hit) = hit {
                        covers.results[cover.index] = hit;
                    }
                }
            });
            if detail == Detail::SummaryAndWitness
                && first_reached
                    .as_ref()
                    .is_none_or(|first| property < first.property)
            {
                first_reached = Some(found);
            }
            false
        });
        if budget.exhausted() {
            stopped = Some(halted);
            break;
        }
        budget.amend(|snapshot| checked_through(snapshot, cycle));
    }

    // A limit that stopped the cycles leaves the covers still pending
    // unsearched; one that stops the judging below does not.
    let unsearched = stopped;
    // The assertions that hold so far and are not judged.
    let mut unjudged = 0;
    let mut vacuity = Vacuity::default();
    let violated = bound_assertions - assertions.len() - limited;
    for assertion in assertions {
        let result = results.get_mut(assertion.index);
        let property = assertion.property;
        let inline = items[property].inline.clone();
        if let Some(cycle) = contradiction {
            if let Some(result) = result {
                *result = Some(Assertion::ContradictoryAssumptions {
                    property,
                    label: items[property].label.clone(),
                    property_name: items[property].property_name.clone(),
                    inline,
                    cycle,
                });
            }
        } else if let Some(limit) = unsearched {
            unjudged += 1;
            if let Some(result) = result {
                *result = Some(stopped_assertion(items, property, limit));
            }
        } else if detail != Detail::Results || result.is_some() {
            let Some(antecedent) = assertion.antecedent(&mut unrolling) else {
                let limit = *stopped.get_or_insert(Stopped {
                    hit: Limit::Conflicts,
                    checked_through: Some(options.depth),
                });
                unjudged += 1;
                if let Some(result) = result {
                    *result = Some(stopped_assertion(items, property, limit));
                }
                continue;
            };
            let pending = match &assertion.open {
                None => None,
                Some(open) => match unrolling.first_true(open.iter().copied()) {
                    Some(found) => Some(found.is_some()),
                    None => {
                        let limit = *stopped.get_or_insert(Stopped {
                            hit: Limit::Conflicts,
                            checked_through: Some(options.depth),
                        });
                        unjudged += 1;
                        if let Some(result) = result {
                            *result = Some(stopped_assertion(items, property, limit));
                        }
                        continue;
                    }
                },
            };
            let mut judged = None;
            if detail != Detail::Results {
                vacuity.record(property, antecedent, options.max_results);
            }
            if let Some(result) = result {
                judged = Some(
                    result
                        .insert(Assertion::BoundedPass {
                            property,
                            label: items[property].label.clone(),
                            property_name: items[property].property_name.clone(),
                            inline,
                            depth: options.depth,
                            antecedent,
                            pending,
                        })
                        .clone(),
                );
            }
            budget.amend(|snapshot| {
                if let Snapshot::Sva(
                    Report::Checked {
                        unknown, results, ..
                    },
                    vacuous,
                ) = snapshot
                {
                    *unknown -= 1;
                    if let Some(judged) = judged {
                        results[assertion.index] = judged;
                    }
                    vacuous.clone_from(&vacuity);
                }
            });
        }
    }
    let reached = bound_covers - covers.len() - limited_covers;
    let unsearched_covers = unsearched.map_or(0, |_| covers.len());
    for cover in covers {
        if let Some(result) = cover_results.get_mut(cover.index) {
            let property = cover.property;
            let label = items[property].label.clone();
            let property_name = items[property].property_name.clone();
            let inline = items[property].inline.clone();
            *result = Some(match (contradiction, unsearched) {
                (Some(cycle), _) => Cover::ContradictoryAssumptions {
                    property,
                    label,
                    property_name,
                    inline,
                    cycle,
                },
                (None, Some(limit)) => stopped_cover(items, property, limit),
                (None, None) => Cover::NotReached {
                    property,
                    label,
                    property_name,
                    inline,
                    depth: options.depth,
                },
            });
        }
    }
    let covers = (cover_total > 0).then(|| Covers {
        total: cover_total,
        reached,
        unknown: cover_total - bound_covers + unsearched_covers + limited_covers,
        truncated: cover_results.len() < cover_total,
        results: cover_results
            .into_iter()
            .map(|result| result.expect("each cover has a result"))
            .collect(),
    });
    // Every cycle and register, whatever the printed limits.
    let full = |found: &Found| Limits {
        cycles: found.cycle + 1,
        registers: usize::MAX,
        ..options.limits
    };
    let first_violation =
        first_violation.map(|found| found.violation(&unrolling, items, full(&found)));
    let first_reached = first_reached.map(|found| found.reached(&unrolling, items, full(&found)));
    let truncated = results.len() < total;
    let results = results
        .into_iter()
        .map(|result| result.expect("each assertion has a result"))
        .collect();
    let report = match contradiction {
        Some(cycle) => Report::ContradictoryAssumptions {
            cycle,
            total,
            violated,
            unknown: unknown + limited,
            truncated,
            results,
            covers,
        },
        None => Report::Checked {
            total,
            violated,
            unknown: unknown + limited + unjudged,
            truncated,
            results,
            covers,
            limit: stopped,
        },
    };
    Summary {
        report,
        vacuity,
        first_violation,
        first_reached,
    }
}

/// The result of an assertion a limit stopped the check of.
fn stopped_assertion(items: &[Item], property: usize, limit: Stopped) -> Assertion {
    Assertion::Unknown {
        property,
        label: items[property].label.clone(),
        property_name: items[property].property_name.clone(),
        inline: items[property].inline.clone(),
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        limit: Some(limit),
    }
}

/// The result of a cover a limit stopped the search for.
fn stopped_cover(items: &[Item], property: usize, limit: Stopped) -> Cover {
    Cover::Unknown {
        property,
        label: items[property].label.clone(),
        property_name: items[property].property_name.clone(),
        inline: items[property].inline.clone(),
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        limit: Some(limit),
    }
}

/// Records in the report of a stopped check that `cycle` is settled for
/// everything still unjudged.
fn checked_through(snapshot: &mut Snapshot, cycle: usize) {
    let Snapshot::Sva(
        Report::Checked {
            results,
            covers,
            limit,
            ..
        },
        _,
    ) = snapshot
    else {
        return;
    };
    let assertions = results.iter_mut().filter_map(|result| match result {
        Assertion::Unknown { limit, .. } => Some(limit),
        _ => None,
    });
    let covers = covers.iter_mut().flat_map(|covers| &mut covers.results);
    let covers = covers.filter_map(|result| match result {
        Cover::Unknown { limit, .. } => Some(limit),
        _ => None,
    });
    for limit in std::iter::once(limit)
        .chain(assertions)
        .chain(covers)
        .flatten()
    {
        limit.checked_through = Some(cycle);
    }
}

/// A model at the first cycle and start at which one assertion fails or one
/// cover is reached.
struct Found {
    cycle: usize,
    property: usize,
    start: usize,
    model: crate::sat::Model,
}

impl Found {
    fn violation(&self, unrolling: &Unrolling<'_>, items: &[Item], limits: Limits) -> Assertion {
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

    fn reached(&self, unrolling: &Unrolling<'_>, items: &[Item], limits: Limits) -> Cover {
        let Trace {
            initial,
            initial_truncated,
            cycles,
            truncated,
        } = unrolling.trace(self.cycle, &self.model, limits);
        Cover::Reached {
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

/// A cover still under search.
struct PendingCover<'p> {
    index: usize,
    property: usize,
    plan: Plan<'p>,
    /// Per start, whether its attempt has succeeded in the current cycle.
    hits: Vec<(usize, Lit)>,
}

/// An assertion still under search. Its match literal is the disjunction
/// of all enabled antecedent matches, queried under the full-depth assumptions.
struct Pending<'p> {
    index: usize,
    property: usize,
    plan: Plan<'p>,
    matched: Lit,
    /// For a property with a disable condition: a literal that is 1 when
    /// some attempt survives until its decision or the end of the trace.
    not_disabled: Option<Lit>,
    /// For a property with a range without an upper bound, at the bound:
    /// per attempt that may still be undecided, whether it is.
    open: Option<Vec<Lit>>,
    failures: Vec<(usize, Lit)>,
}

impl Pending<'_> {
    /// Judge vacuity under all assumptions through the bound. `None` when
    /// the budget ran out.
    fn antecedent(&self, unrolling: &mut Unrolling<'_>) -> Option<Antecedent> {
        let disabled = match self.not_disabled {
            Some(any) => unrolling.first_true(std::iter::once(any))?.is_none(),
            None => false,
        };
        Some(if disabled {
            // Every attempt is disabled in every trace: vacuous,
            // whatever the antecedent does.
            Antecedent::Disabled
        } else if !self.plan.form.has_antecedent() {
            Antecedent::None
        } else if unrolling
            .first_true(std::iter::once(self.matched))?
            .is_some()
        {
            Antecedent::Matches
        } else {
            Antecedent::NeverMatches
        })
    }
}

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
            limit: None,
        },
        vacuity: Vacuity::default(),
        first_violation: None,
        first_reached: None,
    }
}

pub(super) fn bound_diagnostics(diagnostics: &mut Vec<Diagnostic>, limits: Limits) -> usize {
    // There is one netlist, so no diagnostic is about a side.
    for diagnostic in diagnostics.iter_mut() {
        diagnostic.side = None;
    }
    Diagnostic::bound(diagnostics, limits.diagnostics)
}

/// The result fields of an item that ran out of [`Options::open_range_steps`]
/// at `cycle`: its own, or those of the assumption `by`.
pub(super) fn over_limit(
    items: &[Item],
    by: usize,
    cycle: usize,
    steps: usize,
    limits: Limits,
) -> (usize, bool, Vec<Diagnostic>) {
    let detail = format!(
        "open-range matching takes more than {steps} steps at cycle {cycle}, so what depends on it \
         is not judged from that cycle on: check to a smaller depth"
    );
    let found = vec![Diagnostic::new(
        DiagnosticKind::OpenRangeLimit,
        None,
        items[by].name(),
        detail,
    )];
    let mut diagnostics = identified(found, items, by);
    let total = bound_diagnostics(&mut diagnostics, limits);
    (total, total > diagnostics.len(), diagnostics)
}

/// The result of an assertion that [`over_limit`] leaves unjudged.
fn limited_assertion(
    items: &[Item],
    property: usize,
    (total, truncated, diagnostics): (usize, bool, Vec<Diagnostic>),
) -> Assertion {
    Assertion::Unknown {
        property,
        label: items[property].label.clone(),
        property_name: items[property].property_name.clone(),
        inline: items[property].inline.clone(),
        total,
        truncated,
        diagnostics,
        limit: None,
    }
}

/// The result of a cover that [`over_limit`] leaves unsearched.
fn limited_cover(
    items: &[Item],
    property: usize,
    (total, truncated, diagnostics): (usize, bool, Vec<Diagnostic>),
) -> Cover {
    Cover::Unknown {
        property,
        label: items[property].label.clone(),
        property_name: items[property].property_name.clone(),
        inline: items[property].inline.clone(),
        total,
        truncated,
        diagnostics,
        limit: None,
    }
}

/// A property laid out for the compiler.
pub(super) struct Plan<'p> {
    /// How the names of the item find their bits below the top module, and
    /// `None` for the nets of the flattened module itself.
    pub(super) scope: Option<&'p Expansion>,
    /// Whether a range of the property has no upper bound.
    open: bool,
    form: Form<'p>,
}

impl<'p> Plan<'p> {
    pub(super) fn new(item: &'p Item, open_range_steps: usize) -> Self {
        Self {
            scope: item.expansion(),
            open: item.property.body.has_open_range(),
            form: Form::new(&item.property, open_range_steps),
        }
    }

    /// Whether the property has run out of its open-range steps.
    pub(super) fn exceeded(&self) -> bool {
        self.form.exceeded()
    }

    /// The span of the attempts, when the property has a fixed window.
    pub(super) fn span(&self) -> Option<usize> {
        self.form.span()
    }
}

/// Composition uses sequence derivatives. For an uncomposed body, columns of
/// prefixes handle nonempty consecutive repetitions, and state machines
/// handle empty matches, unbounded waits and ranges without an upper bound.
enum Form<'p> {
    Columns(Columns<'p>),
    Automata(automaton::Automata<'p>),
    Composed(composed::Composed<'p>),
}

impl<'p> Form<'p> {
    fn new(property: &'p Property, open_range_steps: usize) -> Self {
        let work = if property.body.has_open_range() {
            Work::new(open_range_steps)
        } else {
            Work::default()
        };
        let finite = !property.body.has_open_range();
        let plain = match &property.body {
            Body::Composed(body) => {
                return Self::Composed(composed::Composed::new(property, body, work));
            }
            Body::Sequence(sequence) => {
                sequence.terms.iter().all(|term| term.repetition.is_plain())
            }
            Body::Implication {
                antecedent,
                consequent,
                ..
            } => antecedent
                .terms
                .iter()
                .chain(&consequent.terms)
                .all(|term| term.repetition.is_plain()),
        };
        if plain && finite {
            Self::Columns(Columns::new(property))
        } else {
            Self::Automata(automaton::Automata::new(property, work))
        }
    }

    /// Whether the property has run out of its open-range steps.
    fn exceeded(&self) -> bool {
        match self {
            Self::Columns(_) => false,
            Self::Automata(plan) => plan.work.exceeded,
            Self::Composed(plan) => plan.exceeded(),
        }
    }

    /// The latest cycle, counted from the start of an attempt, at which the
    /// attempt can fail, or `None` for a property compiled by state
    /// machines or derivatives, for which no fixed window is computed.
    pub(super) fn span(&self) -> Option<usize> {
        match self {
            Self::Columns(plan) => Some(plan.span()),
            Self::Automata(_) | Self::Composed(_) => None,
        }
    }

    fn has_antecedent(&self) -> bool {
        match self {
            Self::Columns(plan) => plan.antecedent.is_some(),
            Self::Automata(plan) => plan.has_antecedent(),
            Self::Composed(plan) => plan.has_antecedent(),
        }
    }
}

/// Its disable condition, and its sequences with the cycles their terms can
/// be read at.
pub(super) struct Columns<'p> {
    /// The condition of `disable iff`.
    pub(super) disable: Option<&'p Expr>,
    /// The antecedent and whether its match starts the consequent in the same tick.
    pub(super) antecedent: Option<(Seq<'p>, bool)>,
    /// The consequent, or the whole of a sequence property.
    pub(super) consequent: Seq<'p>,
}

impl<'p> Columns<'p> {
    fn new(property: &'p Property) -> Self {
        match &property.body {
            Body::Composed(_) => unreachable!("compiled by derivatives"),
            Body::Sequence(sequence) => Self {
                disable: property.disable.as_ref(),
                antecedent: None,
                consequent: Seq::new(sequence, 0),
            },
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => {
                // An empty consequent reads no sample, even for `|=>`.
                // Its obligation is discharged as soon as the antecedent matches.
                let overlapping = *overlapping || consequent.terms.is_empty();
                let antecedent = Seq::new(antecedent, 0);
                let first_start = antecedent
                    .last_term()
                    .first
                    .saturating_add(i64::from(!overlapping));
                Self {
                    disable: property.disable.as_ref(),
                    antecedent: Some((antecedent, overlapping)),
                    consequent: Seq::new(consequent, first_start),
                }
            }
        }
    }
}

impl Columns<'_> {
    /// The latest cycle, counted from the start of an attempt, at which the
    /// attempt can fail: the longest match of the antecedent, one cycle for
    /// `|=>`, and the longest match of the consequent. An attempt that fails
    /// does so by then, and one that is undecided there never fails.
    fn span(&self) -> usize {
        let (antecedent, overlapping) = self
            .antecedent
            .as_ref()
            .map_or((0, true), |(seq, over)| (seq.last_term().last, *over));
        let consequent = self.consequent.last_term().last;
        // A saturated span cannot fit a positive induction window.
        let span = antecedent
            .saturating_add(i64::from(!overlapping))
            .saturating_add(consequent);
        usize::try_from(span).unwrap_or(usize::MAX)
    }
}

/// The furthest cycle before the one an expression is read at that a
/// sampled-value function of it can read: `$past(e, n)` reads `n` cycles
/// back, `$rose` and `$fell` one, through every nesting.
pub(super) fn lookback(expr: &Expr) -> usize {
    match expr.kind() {
        ExprKind::Net { .. } | ExprKind::Const(_) => 0,
        ExprKind::LogicalNot(a) | ExprKind::BitNot(a) => lookback(a),
        ExprKind::Past(a, back) => lookback(a)
            .saturating_add(usize::try_from(back.unwrap_or(1)).expect("a delay is below 2^32")),
        ExprKind::Rose(a) | ExprKind::Fell(a) | ExprKind::Stable(a) | ExprKind::Changed(a) => {
            lookback(a).saturating_add(1)
        }
        ExprKind::OneHot(a) | ExprKind::OneHot0(a) | ExprKind::CountOnes(a) => lookback(a),
        ExprKind::Binary(_, a, b) => lookback(a).max(lookback(b)),
    }
}

/// The upper bound of a range in the columns, which hold only finite ones.
fn finite(max: Option<u32>) -> i64 {
    i64::from(max.expect("an open range is compiled by state machines"))
}

/// The term columns in dependency order.
pub(super) struct Seq<'p> {
    terms: Vec<TermColumn<'p>>,
}

impl<'p> Seq<'p> {
    fn new(sequence: &'p Sequence, first_start: i64) -> Self {
        let (mut first, mut last) = (0i64, 0i64);
        let mut column = |delay: Delay, repetition: Repetition, expr| {
            first = first.saturating_add(i64::from(delay.min) + i64::from(repetition.min) - 1);
            last = last.saturating_add(finite(delay.max) + finite(repetition.max) - 1);
            let prefixes = if first == last {
                Prefixes::Fixed(Vec::new())
            } else {
                Prefixes::Ranged(Vec::new())
            };
            TermColumn {
                delay,
                repetition,
                expr,
                first_start,
                first,
                last,
                prefixes,
                streaks: Vec::new(),
                runs: Vec::new(),
                runs_filled: -1,
            }
        };
        let terms = match sequence.terms.as_slice() {
            // The empty prefix is already a complete match at the start tick.
            [] => vec![column(Delay::fixed(0), Repetition::ONCE, None)],
            terms => terms
                .iter()
                .map(|term| column(term.delay, term.repetition, Some(&term.expr)))
                .collect(),
        };
        Self { terms }
    }

    pub(super) fn last_term(&self) -> &TermColumn<'p> {
        self.terms
            .last()
            .expect("every compiled sequence has a column")
    }

    /// Whether a term of the sequence reads more than one cycle in a row.
    fn repeats(&self) -> bool {
        self.terms.iter().any(TermColumn::repeated)
    }
}

pub(super) struct TermColumn<'p> {
    delay: Delay,
    repetition: Repetition,
    /// An empty sequence has a single unconditional column.
    expr: Option<&'p Expr>,
    /// Earliest possible sequence start, also the origin of the prefix rows.
    first_start: i64,
    /// Inclusive offsets from the start at which this term can end: the
    /// delays and counts before it, each with its own.
    first: i64,
    pub(super) last: i64,
    prefixes: Prefixes,
    /// For a repeated term, per start: a path that read the term at the last
    /// tick it was due and held, after a holding prefix.
    streaks: Vec<Lit>,
    /// For a repeated term, per count `k` and indexed by the first tick `t`
    /// of its `k` ticks: the term held at each tick from `t` through
    /// `t + k - 1`. One table for every start.
    runs: Vec<Vec<Lit>>,
    /// The last tick whose runs are filled, or one before the first.
    runs_filled: i64,
}

/// Indexed by attempt start. A fixed offset has just one possible prefix
/// endpoint per start. A ranged column also supports disjunctions of endpoints.
enum Prefixes {
    Fixed(Vec<Lit>),
    Ranged(Vec<Disjunctions>),
}

impl TermColumn<'_> {
    /// The most ticks from the end of the term before, or from the start,
    /// to the end of this term: its longest delay, then one a read.
    fn span(&self) -> i64 {
        finite(self.delay.max) + finite(self.repetition.max) - 1
    }

    fn repeated(&self) -> bool {
        finite(self.repetition.max) > 1
    }

    /// Attempt starts whose term can end at this tick.
    fn due_starts(&self, tick: i64) -> std::ops::RangeInclusive<i64> {
        (tick - self.last).max(self.first_start)..=tick - self.first
    }

    /// Attempt starts whose term can be read at this tick: a first read
    /// `delay.min` to `delay.max` after the end of the term before, then
    /// one a tick for `repetition.max` reads.
    fn read_starts(&self, tick: i64) -> std::ops::RangeInclusive<i64> {
        (tick - self.last).max(self.first_start)..=tick - i64::from(self.delay.min)
    }

    /// The term held at each of the `count` ticks ending at `tick`. The
    /// runs of the ticks not filled yet are filled, each from those of the
    /// tick before it. The runs of `count` ticks are indexed by the first
    /// of them.
    fn run(&mut self, compiler: &mut Compiler<'_>, count: i64, tick: i64) -> Lit {
        let expr = self.expr.expect("a repeated term reads an expression");
        while self.runs_filled < tick {
            self.runs_filled += 1;
            let t = self.runs_filled;
            let holds = compiler.holds_at(expr, t);
            // No count is longer than the ticks read so far.
            for count in 1..=finite(self.repetition.max).min(t + 1) {
                let first = (t - count + 1) as usize;
                if self.runs.len() < count as usize {
                    self.runs.push(Vec::new());
                }
                let before = if count == 1 {
                    Lit::ONE
                } else {
                    self.runs[count as usize - 2][first]
                };
                let run = compiler.aig.and(before, holds);
                self.runs[count as usize - 1].push(run);
            }
        }
        self.runs[count as usize - 1][(tick - count + 1) as usize]
    }

    /// For a repeated term, whether a path of this start read the term at
    /// the tick before the one being compiled and held, after a holding
    /// prefix.
    fn streak(&self, start: i64) -> Lit {
        self.streaks
            .get((start - self.first_start) as usize)
            .copied()
            .unwrap_or(Lit::ZERO)
    }

    fn set_streak(&mut self, start: i64, lit: Lit) {
        let row = (start - self.first_start) as usize;
        if row == self.streaks.len() {
            self.streaks.push(lit);
        } else {
            debug_assert!(row < self.streaks.len());
            self.streaks[row] = lit;
        }
    }

    fn push(&mut self, aig: &mut Aig, start: i64, lit: Lit) {
        let start = (start - self.first_start) as usize;
        match &mut self.prefixes {
            Prefixes::Fixed(prefixes) => {
                debug_assert_eq!(start, prefixes.len());
                prefixes.push(lit);
            }
            Prefixes::Ranged(rows) => {
                if start == rows.len() {
                    rows.push(Disjunctions::default());
                }
                rows[start].push(aig, lit);
            }
        }
    }

    /// Whether a path of the attempt from `start` can read this term for
    /// the first time at `first_read`: the term before ended `delay.min`
    /// to `delay.max` ticks earlier, or, for a first term, the attempt
    /// started then.
    fn due(
        &self,
        aig: &mut Aig,
        previous: Option<&TermColumn<'_>>,
        start: i64,
        first_read: i64,
    ) -> Lit {
        previous.map_or(
            if (start.saturating_add(i64::from(self.delay.min))
                ..=start.saturating_add(finite(self.delay.max)))
                .contains(&first_read)
            {
                Lit::ONE
            } else {
                Lit::ZERO
            },
            |prev| {
                prev.any_prefix(
                    aig,
                    start,
                    first_read - finite(self.delay.max),
                    first_read - i64::from(self.delay.min),
                )
            },
        )
    }

    /// Whether any prefix of this attempt ends at this term within the window.
    fn any_prefix(&self, aig: &mut Aig, start: i64, from: i64, to: i64) -> Lit {
        let first = start.saturating_add(self.first);
        let from = from.max(first);
        let to = to.min(start.saturating_add(self.last));
        if start < self.first_start || from > to {
            return Lit::ZERO;
        }
        let row = (start - self.first_start) as usize;
        match &self.prefixes {
            Prefixes::Fixed(prefixes) => prefixes[row],
            Prefixes::Ranged(rows) => {
                rows[row].range(aig, (from - first) as usize, (to - first) as usize)
            }
        }
    }
}

/// The disable condition and the terms of the sequences of a property.
pub(super) fn expressions(property: &Property) -> Vec<&Expr> {
    property
        .disable
        .iter()
        .chain(body_exprs(&property.body))
        .collect()
}

/// Checks the clock, names and selects of one item and registers
/// the bits it reads. Each bit has one column shared by all valid items. An
/// item below the top module binds through `scope`: the net it names is one
/// of the nets of its module, and reads the signal the flattened module
/// holds for its bits. `clock` is the clock every item must sample on, as a
/// name of the flattened module, and `port` the bit of that clock port, when
/// the netlist has one.
pub(super) fn bind(
    module: &Module,
    unrolling: &mut Unrolling<'_>,
    watched: &mut [Option<usize>],
    item: &Item,
    clock: (&str, bool),
    port: Option<Bit>,
) -> Result<(), Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let scope = item.expansion();
    check_clock(module, item, scope, clock, port, &mut diagnostics);
    let mut report = |detail: String| {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::Property,
            None,
            item.name(),
            detail,
        ))
    };
    if let Err(error) = item.property.body.validate_terms() {
        report(error.to_string());
        return Err(diagnostics);
    }
    let mut bits = Vec::new();
    for expr in expressions(&item.property) {
        visit(expr, &mut |expr| {
            if let ExprKind::Net { name, select } = expr.kind() {
                match signals(scope, module, name, *select) {
                    Ok(found) => bits.extend(found.into_iter().filter_map(|signal| match signal {
                        Signal::Net(bit) => Some(bit),
                        Signal::Const(_) => None,
                    })),
                    Err(detail) => report(detail),
                }
            }
        });
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    bits.sort_unstable();
    bits.dedup();
    let new: Vec<_> = bits
        .into_iter()
        .filter(|bit| watched[bit.index() as usize].is_none())
        .map(|bit| {
            let (net, position) = module
                .location(bit)
                .expect("a bit of the module lies in a net");
            let name = match position {
                Some(index) => format!("{}[{index}]", net.name()),
                None => net.name().to_owned(),
            };
            (name, bit)
        })
        .collect();
    let Some(start) = unrolling.watch(&new, &mut diagnostics) else {
        return Err(diagnostics);
    };
    for (index, (_, bit)) in new.into_iter().enumerate() {
        watched[bit.index() as usize] = Some(start + index);
    }
    Ok(())
}

/// Calls `f` on every node of `expr`, the root first.
fn visit<'e>(expr: &'e Expr, f: &mut impl FnMut(&'e Expr)) {
    f(expr);
    match expr.kind() {
        ExprKind::Net { .. } | ExprKind::Const(_) => {}
        ExprKind::LogicalNot(a)
        | ExprKind::BitNot(a)
        | ExprKind::Past(a, _)
        | ExprKind::Rose(a)
        | ExprKind::Fell(a)
        | ExprKind::Stable(a)
        | ExprKind::Changed(a)
        | ExprKind::OneHot(a)
        | ExprKind::OneHot0(a)
        | ExprKind::CountOnes(a) => visit(a, f),
        ExprKind::Binary(_, a, b) => {
            visit(a, f);
            visit(b, f);
        }
    }
}

/// The clock and the edge the item names, as it writes them.
fn sampling_clock(item: &Item) -> (&str, bool) {
    (&item.property.clock, item.property.edge == Edge::Negedge)
}

/// The clock an item samples on, as the flattened module sees it.
struct ItemClock {
    name: String,
    falling: bool,
    /// Whether `name` may be a net of the flattened module. `false` for an
    /// item below the top module whose clock is no net the instance joins:
    /// its name must not bind to a net of a parent that happens to share it.
    local: bool,
}

/// The clock the item samples on: the one it writes, or for an item below
/// the top module whose clock is a net of its module, the net of the
/// flattened module the instance joins that net to. A name the module of
/// the item lacks stays as written, as an external clock.
fn sampling_clock_of(module: &Module, item: &Item) -> ItemClock {
    let (name, falling) = sampling_clock(item);
    let Some(expansion) = item.expansion() else {
        return ItemClock {
            name: name.to_owned(),
            falling,
            local: true,
        };
    };
    let joined =
        signals(Some(expansion), module, name, None)
            .ok()
            .and_then(|signals| match signals.as_slice() {
                [Signal::Net(bit)] => module.location(*bit).map(|(net, _)| net.name().to_owned()),
                _ => None,
            });
    ItemClock {
        local: joined.is_some(),
        name: joined.unwrap_or_else(|| name.to_owned()),
        falling,
    }
}

/// The clock the first item declares to a netlist, as a net of the flattened
/// `module` or a name it lacks. `None` for an empty batch, and for an
/// external clock of an item below the top module.
pub(super) fn declared_clock(module: &Module, items: &[Item]) -> Option<(String, bool)> {
    let clock = sampling_clock_of(module, items.first()?);
    clock.local.then_some((clock.name, clock.falling))
}

/// The clock every item of a batch must sample on, as a name of the flattened
/// module, and the bit of the clock port, when the netlist has one. A
/// sequential netlist gives its own clock; on a combinational one the first
/// item supplies it. `None` as a clock for an empty batch, which binds
/// nothing.
pub(super) fn shared_clock(
    unrolling: &Unrolling<'_>,
    items: &[Item],
) -> (Option<(String, bool)>, Option<Bit>) {
    let module = unrolling.module();
    let clock = unrolling
        .clock()
        .map(|(name, falling)| (name.to_owned(), falling))
        .or_else(|| {
            let first = sampling_clock_of(&module, items.first()?);
            Some((first.name, first.falling))
        });
    let port = unrolling
        .clock_port()
        .and_then(|(name, offset)| module.net(name).and_then(|net| net.bits().nth(offset)));
    (clock, port)
}

/// The diagnostics of a batch whose items below the top module cannot be
/// bound to the netlist, as [`super::inline::rebind`] says.
pub(super) fn unbound(missing: Vec<super::inline::Unbound>, items: &[Item]) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for (property, detail) in missing {
        let name = property.map_or_else(String::new, |index| items[index].name());
        let found = vec![Diagnostic::new(
            DiagnosticKind::Property,
            None,
            name,
            detail,
        )];
        match property {
            Some(index) => diagnostics.extend(identified(found, items, index)),
            None => diagnostics.extend(found),
        }
    }
    diagnostics
}

/// Says in each diagnostic returned while binding an item which item of the
/// batch that is, and where it stands, so that those of two items never merge
/// into one in its list, whatever they are about. The one item of a batch
/// needs no telling apart, unless it stands somewhere in the netlist.
pub(super) fn identified(
    mut diagnostics: Vec<Diagnostic>,
    items: &[Item],
    property: usize,
) -> Vec<Diagnostic> {
    if items.len() == 1 && items[property].inline.is_none() {
        return diagnostics;
    }
    let source = match &items[property].inline {
        Some(inline) if !inline.instance.is_empty() => {
            format!("instance `{}`", inline.instance)
        }
        Some(_) => "the top module".to_owned(),
        None => "the properties file".to_owned(),
    };
    let line = items[property].line;
    for diagnostic in &mut diagnostics {
        diagnostic.detail = format!(
            "{} (property {property} of {source}, line {line})",
            diagnostic.detail
        );
    }
    diagnostics
}

/// Reports a clock the item does not share with the check: on a sequential
/// netlist the clock port of the flip-flops and its edge, and on a
/// combinational one the clock of the first item, which may be external and
/// then has no `port`. An item below the top module names a net of its
/// module, and that net must be joined to the clock port and named on its
/// edge; a net its module lacks is an external clock, which is never a port,
/// and must be named as the first item names it, on the same edge. Nor is a
/// net of the top module an external clock of that name.
fn check_clock(
    module: &Module,
    item: &Item,
    scope: Option<&Expansion>,
    clock: (&str, bool),
    port: Option<Bit>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let (name, expected_falling) = clock;
    let (actual, falling) = sampling_clock(item);
    let edge = |falling: bool| if falling { "negedge" } else { "posedge" };
    let mut report = |detail: String| {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::PropertyClock,
            None,
            actual,
            detail,
        ))
    };
    if let Some(expansion) = scope {
        if let Some(net) = expansion.net(actual) {
            let joined: Vec<Signal> = selected(net, None)
                .expect("a whole net selects its bits")
                .into_iter()
                .map(|bit| expansion.bits[bit.index() as usize])
                .collect();
            if falling != expected_falling || port.is_none_or(|port| joined != [Signal::Net(port)])
            {
                let instance = item
                    .inline
                    .as_ref()
                    .map_or("", |inline| inline.instance.as_str());
                // With a clock port, the net must be joined to it; without
                // one, the first item names an external clock, which no net
                // of the instance is.
                let detail = if port.is_some() {
                    format!(
                        "property at line {} of instance `{instance}` samples the {} of `{actual}`, \
                         which is not the {} of `{name}` the netlist is clocked by",
                        item.line,
                        edge(falling),
                        edge(expected_falling)
                    )
                } else {
                    format!(
                        "property at line {} of instance `{instance}` samples the {} of `{actual}`, \
                         a net of its module, and not the external {} of `{name}`",
                        item.line,
                        edge(falling),
                        edge(expected_falling)
                    )
                };
                report(detail);
            }
            return;
        }
        // A name the module of the instance lacks is an external clock,
        // judged by its name.
    }
    if (actual, falling) != (name, expected_falling) {
        report(format!(
            "property at line {} samples the {} of `{actual}`, expected the {} of `{name}`",
            item.line,
            edge(falling),
            edge(expected_falling)
        ));
    } else if scope.is_some() && port.is_some() {
        report(format!(
            "property at line {} of instance `{}` samples the {} of `{actual}`, a name its \
             module lacks, and not the port `{name}` the netlist is clocked by",
            item.line,
            item.inline
                .as_ref()
                .map_or("", |inline| inline.instance.as_str()),
            edge(falling)
        ));
    } else if scope.is_none() && port.is_none() && module.net(actual).is_some() {
        report(format!(
            "property at line {} samples the {} of the net `{actual}`, not the external clock \
             of that name an instance names",
            item.line,
            edge(falling)
        ));
    }
}

/// The bits of `net` that `select` reads, most significant first, or why it
/// cannot, as in the trace evaluator.
fn selected(net: &Net, select: Option<Select>) -> Result<Vec<Bit>, String> {
    let name = net.name();
    let Some(select) = select else {
        return Ok(net.bits().collect());
    };
    let Some(range) = net.range() else {
        return Err(format!("`{name}` is a scalar and has no bits"));
    };
    let (left, right) = (i64::from(range.msb()), i64::from(range.lsb()));
    let (high, low) = match select {
        Select::Bit(index) => (index, index),
        Select::Part(high, low) => (high, low),
    };
    let (high, low) = (i64::from(high), i64::from(low));
    let within = |index: i64| left.min(right) <= index && index <= left.max(right);
    if !within(high) || !within(low) {
        return Err(format!("a select of `{name}` is outside [{left}:{right}]"));
    }
    if high != low && (high > low) != (left > right) {
        return Err(format!(
            "a part select of `{name}` runs against [{left}:{right}]"
        ));
    }
    // The positions counted from the left bound, as `Net::bits` orders them.
    let (from, to) = ((left - high).abs(), (left - low).abs());
    Ok(net
        .bits()
        .skip(from as usize)
        .take((to - from + 1) as usize)
        .collect())
}

/// The bits of the net `name` of the flattened module that `select` reads,
/// most significant first, or why it cannot.
fn select_bits(module: &Module, name: &str, select: Option<Select>) -> Result<Vec<Bit>, String> {
    let Some(found) = module.net(name) else {
        return Err(format!("`{name}` is not a net of the module"));
    };
    selected(found, select)
}

/// The signals `select` reads of the net `name` as the item binds it: the
/// bits of the flattened module, or for an item below the top module what
/// the instance joins the bits of that net of its module to, a bit of
/// another net or a constant. A name the module lacks binds nothing.
fn signals(
    scope: Option<&Expansion>,
    module: &Module,
    name: &str,
    select: Option<Select>,
) -> Result<Vec<Signal>, String> {
    let Some(expansion) = scope else {
        return select_bits(module, name, select)
            .map(|bits| bits.into_iter().map(Signal::Net).collect());
    };
    let net = expansion
        .net(name)
        .ok_or_else(|| format!("`{name}` is not a net of the module"))?;
    Ok(selected(net, select)?
        .into_iter()
        .map(|bit| expansion.bits[bit.index() as usize])
        .collect())
}

/// A row of literals that grows one entry per cycle, with a sparse table
/// of their disjunctions: entry `t` of level `k` is the disjunction of the
/// `2^k` entries from `t`, of those so far.
#[derive(Default)]
pub(super) struct Disjunctions {
    levels: Vec<Vec<Lit>>,
}

impl Disjunctions {
    fn len(&self) -> usize {
        self.levels.first().map_or(0, Vec::len)
    }

    fn push(&mut self, aig: &mut Aig, lit: Lit) {
        if self.levels.is_empty() {
            self.levels.push(Vec::new());
        }
        self.levels[0].push(lit);
        let len = self.levels[0].len();
        // The window of `2^k` entries that ends at the new entry is the
        // disjunction of the two of half its size that end at it and at
        // the entry before it starts. The windows beyond are not read.
        let mut k = 1;
        while (1usize << k) <= len {
            if self.levels.len() <= k {
                self.levels.push(Vec::new());
            }
            let (a, b) = (
                self.levels[k - 1][len - (1 << k)],
                self.levels[k - 1][len - (1 << (k - 1))],
            );
            self.levels[k].push(aig.or(a, b));
            k += 1;
        }
    }

    /// The disjunction of the entries from `from` through `to`, which are
    /// all read.
    fn range(&self, aig: &mut Aig, from: usize, to: usize) -> Lit {
        let k = usize::try_from((to - from + 1).ilog2()).expect("a level fits in a usize");
        let a = self.levels[k][from];
        let b = self.levels[k][to + 1 - (1 << k)];
        aig.or(a, b)
    }
}

/// Compiles the terms of the properties over the cycles lowered so far.
pub(super) struct Compiler<'a> {
    pub(super) cache: &'a mut BTreeMap<(*const Expr, i64), Rc<[Sample]>>,
    /// Disjunctions of each disable condition over windows of lowered ticks.
    pub(super) disables: &'a mut BTreeMap<*const Expr, Disjunctions>,
    pub(super) aig: &'a mut Aig,
    pub(super) frames: &'a [Frame],
    pub(super) module: &'a Module,
    /// How the names of the property being compiled find their bits below
    /// the top module; `None` for one that names the nets of the flattened
    /// module itself. Set before the expressions of an item are compiled.
    pub(super) scope: Option<&'a Expansion>,
    /// Where each bit of the module that a property reads is in
    /// [`Frame::watched`]: the `index` of [`Watched`].
    pub(super) watched: &'a [Option<usize>],
}

impl Compiler<'_> {
    /// Fill only the prefixes whose terms can be read at this tick.
    /// Previous terms, including those at zero delay, are ready when read.
    /// For a consequent, also collect the starts whose paths can die here.
    fn advance(
        &mut self,
        seq: &mut Seq<'_>,
        tick: i64,
        collect_deaths: bool,
    ) -> BTreeMap<i64, Lit> {
        let mut deaths = BTreeMap::new();
        let mut previous: Option<&TermColumn<'_>> = None;
        for column in &mut seq.terms {
            let starts = column.read_starts(tick);
            if starts.is_empty() {
                break; // later terms have at least this lower bound
            }
            let holds = column
                .expr
                .map_or(Lit::ONE, |expr| self.holds_at(expr, tick));
            let repeated = column.repeated();
            for start in starts {
                let due = column.due(self.aig, previous, start, tick);
                // A path waiting to read at this tick: one whose first read
                // is due, or, for a repeated term, one that read at the tick
                // before and held. The latter includes a path that has since
                // completed, which `alive` recognises.
                let waiting = if repeated && collect_deaths {
                    let waiting = self.aig.or(due, column.streak(start));
                    let held = self.aig.and(waiting, holds);
                    column.set_streak(start, held);
                    waiting
                } else {
                    due
                };
                if collect_deaths {
                    let died = self.aig.and(waiting, !holds);
                    if died != Lit::ZERO {
                        let entry = deaths.entry(start).or_insert(Lit::ZERO);
                        *entry = self.aig.or(*entry, died);
                    }
                }
                // The term can end at this tick for this start.
                if start + column.first <= tick {
                    let prefix = if repeated {
                        self.matched(column, previous, start, tick)
                    } else {
                        self.aig.and(due, holds)
                    };
                    column.push(self.aig, start, prefix);
                }
            }
            previous = Some(column);
        }
        deaths
    }

    /// A path through a repeated term that ends at `tick`: the term before
    /// ended in time for a first read, and the term held at each tick from
    /// there to `tick`, for a count in range.
    fn matched(
        &mut self,
        column: &mut TermColumn<'_>,
        previous: Option<&TermColumn<'_>>,
        start: i64,
        tick: i64,
    ) -> Lit {
        let least = i64::from(column.repetition.min);
        // The first read of the `count`th alternative lies `count - 1`
        // ticks before `tick`, and not before the earliest a delay can
        // put it.
        let most = finite(column.repetition.max).min(tick - start - column.first + least);
        let mut any = Lit::ZERO;
        for count in least..=most {
            let first_read = tick - count + 1;
            let due = column.due(self.aig, previous, start, first_read);
            if due == Lit::ZERO {
                continue;
            }
            let run = column.run(self, count, tick);
            let path = self.aig.and(due, run);
            any = self.aig.or(any, path);
        }
        any
    }

    /// The failing attempts due at this tick, in start order.
    pub(super) fn failures(&mut self, plan: &mut Plan<'_>, tick: i64) -> Vec<(usize, Lit)> {
        match &mut plan.form {
            Form::Columns(plan) => self.column_failures(plan, tick),
            Form::Automata(plan) => plan.failures(self, tick),
            Form::Composed(plan) => plan.failures(self, tick),
        }
    }

    fn column_failures(&mut self, plan: &mut Columns<'_>, tick: i64) -> Vec<(usize, Lit)> {
        if let Some((antecedent, _)) = &mut plan.antecedent {
            self.advance(antecedent, tick, false);
        }
        let deaths = self.advance(&mut plan.consequent, tick, true);
        let mut failures = BTreeMap::new();
        // A sequence whose every path reads each term at one tick has only
        // one path, and its death decides the failure immediately. With a
        // range or a repetition, every path must be dead.
        let at_once = {
            let last = plan.consequent.last_term();
            last.first == last.last && !plan.consequent.repeats()
        };
        for (from, mut fails) in deaths {
            if !at_once {
                let alive = self.alive(&mut plan.consequent, from, tick);
                fails = self.aig.and(fails, !alive);
                if fails == Lit::ZERO {
                    continue;
                }
            }
            if let Some((antecedent, overlapping)) = &plan.antecedent {
                let end = from - i64::from(!*overlapping);
                let last = antecedent.last_term();
                for start in last.due_starts(end) {
                    let matched = last.any_prefix(self.aig, start, end, end);
                    let failure = self.aig.and(matched, fails);
                    if failure != Lit::ZERO {
                        let entry = failures.entry(start).or_insert(Lit::ZERO);
                        *entry = self.aig.or(*entry, failure);
                    }
                }
            } else {
                failures.insert(from, fails);
            }
        }
        failures
            .into_iter()
            .filter_map(|(start, fails)| {
                let fails = match plan.disable {
                    Some(expr) => {
                        let free = self.not_disabled(expr, start, tick);
                        self.aig.and(fails, free)
                    }
                    None => fails,
                };
                (fails != Lit::ZERO).then_some((start as usize, fails))
            })
            .collect()
    }

    /// At the bound, whether some enabled attempt has matched the
    /// antecedent, and for a property with a disable condition whether some
    /// attempt escapes it.
    fn vacuity(&mut self, plan: &mut Plan<'_>, depth: i64) -> (Lit, Option<Lit>) {
        match &mut plan.form {
            Form::Columns(plan) => {
                let mut matched = Lit::ZERO;
                if let Some((antecedent, _)) = &plan.antecedent {
                    for lit in self.matches_by_start(antecedent, plan.disable, depth) {
                        matched = self.aig.or(matched, lit);
                    }
                }
                let free = plan
                    .disable
                    .map(|expr| self.some_enabled(plan, expr, depth));
                (matched, free)
            }
            Form::Automata(plan) => plan.vacuity(self, depth),
            Form::Composed(plan) => plan.vacuity(self, depth),
        }
    }

    /// At the bound, for a property with a range without an upper bound,
    /// whether each attempt that may still be undecided is.
    fn pending(&mut self, plan: &mut Plan<'_>, depth: i64) -> Option<Vec<Lit>> {
        match &plan.form {
            Form::Columns(_) => None,
            Form::Automata(form) => plan.open.then(|| form.pending(self, depth)),
            Form::Composed(form) => plan.open.then(|| form.pending(self, depth)),
        }
    }

    /// For a cover, per start whose attempt can first succeed at this tick:
    /// whether it has, enabled through the tick. An attempt that succeeded
    /// earlier may be among them; the search has ruled it out by then.
    fn hits(&mut self, plan: &mut Plan<'_>, tick: i64) -> Vec<(usize, Lit)> {
        match &mut plan.form {
            Form::Columns(plan) => self.column_hits(plan, tick),
            Form::Automata(plan) => plan.hits(self, tick),
            Form::Composed(plan) => plan.hits(self, tick),
        }
    }

    fn column_hits(&mut self, plan: &mut Columns<'_>, tick: i64) -> Vec<(usize, Lit)> {
        if let Some((antecedent, _)) = &mut plan.antecedent {
            self.advance(antecedent, tick, false);
        }
        self.advance(&mut plan.consequent, tick, false);
        let consequent = plan.consequent.last_term();
        let starts = match &plan.antecedent {
            None => consequent.due_starts(tick),
            Some((antecedent, overlapping)) => {
                // The last event of a success is a term of the antecedent
                // dying or ending, or the first match of a consequent.
                let antecedent = antecedent.last_term();
                let before = tick - i64::from(!*overlapping);
                before
                    .saturating_sub(antecedent.last)
                    .saturating_sub(consequent.last)
                    .max(0)
                    ..=before
                        .saturating_sub(antecedent.first)
                        .saturating_sub(consequent.first)
            }
        };
        let mut hits = Vec::new();
        for start in starts {
            let mut hit = match &mut plan.antecedent {
                None => plan
                    .consequent
                    .last_term()
                    .any_prefix(self.aig, start, tick, tick),
                Some((antecedent, overlapping)) => self.succeeded(
                    antecedent,
                    &plan.consequent,
                    i64::from(!*overlapping),
                    start,
                    tick,
                ),
            };
            if hit == Lit::ZERO {
                continue;
            }
            if let Some(expr) = plan.disable {
                let free = self.not_disabled(expr, start, tick);
                hit = self.aig.and(hit, free);
            }
            if hit != Lit::ZERO {
                hits.push((start as usize, hit));
            }
        }
        hits
    }

    /// Whether the implication attempt from `start` has succeeded by `tick`,
    /// its disable condition aside: the antecedent has matched, no
    /// alternative of it is undecided, and the consequent of each match,
    /// which starts `gap` ticks after it, has matched.
    fn succeeded(
        &mut self,
        antecedent: &mut Seq<'_>,
        consequent: &Seq<'_>,
        gap: i64,
        start: i64,
        tick: i64,
    ) -> Lit {
        let last = antecedent.last_term();
        let mut holds = last.any_prefix(self.aig, start, start, tick);
        for end in (start + last.first)..=tick.min(start.saturating_add(last.last)) {
            let matched = last.any_prefix(self.aig, start, end, end);
            let from = end + gap;
            let done = consequent
                .last_term()
                .any_prefix(self.aig, from, from, tick);
            let satisfied = self.aig.or(!matched, done);
            holds = self.aig.and(holds, satisfied);
        }
        if holds == Lit::ZERO {
            return holds;
        }
        let settled = self.settled_from(&mut antecedent.terms[0], start, tick);
        holds = self.aig.and(holds, settled);
        for index in 1..antecedent.terms.len() {
            let (before, at) = antecedent.terms.split_at_mut(index);
            let (previous, column) = (&before[index - 1], &mut at[0]);
            // A term is decided `span` ticks after the term before ended.
            let from = (tick - column.span() + 1).max(start.saturating_add(previous.first));
            for end in from..=tick.min(start.saturating_add(previous.last)) {
                let prefix = previous.any_prefix(self.aig, start, end, end);
                if prefix == Lit::ZERO {
                    continue;
                }
                let settled = self.settled_from(column, end, tick);
                let satisfied = self.aig.or(!prefix, settled);
                holds = self.aig.and(holds, satisfied);
            }
        }
        holds
    }

    /// A completed path, or one that can still match: a term that has not
    /// been read yet and can be, or a repeated one in progress.
    fn alive(&mut self, seq: &mut Seq<'_>, start: i64, tick: i64) -> Lit {
        if tick - start < finite(seq.terms[0].delay.max) {
            return Lit::ONE; // the first term can still wait for a longer delay
        }
        let mut alive = seq.last_term().any_prefix(self.aig, start, start, tick);
        for pair in seq.terms.windows(2) {
            let from = tick - finite(pair[1].delay.max) + 1;
            let waiting = pair[0].any_prefix(self.aig, start, from, tick);
            alive = self.aig.or(alive, waiting);
        }
        for index in 0..seq.terms.len() {
            let progress = self.in_progress(seq, index, start, tick);
            alive = self.aig.or(alive, progress);
        }
        alive
    }

    /// A path of the repeated term `index` in progress: it read at `tick`
    /// and held, for `count` ticks in a row with `count` below
    /// `repetition.max`, after the term before ended in time for the first
    /// of them.
    fn in_progress(&mut self, seq: &mut Seq<'_>, index: usize, start: i64, tick: i64) -> Lit {
        if !seq.terms[index].repeated() {
            return Lit::ZERO;
        }
        let (before, at) = seq.terms.split_at_mut(index);
        let column = &mut at[0];
        let previous = before.last();
        let least = i64::from(column.repetition.min);
        let most = (finite(column.repetition.max) - 1).min(tick - start - column.first + least);
        let mut progress = Lit::ZERO;
        for count in 1..=most {
            let first_read = tick - count + 1;
            let due = column.due(self.aig, previous, start, first_read);
            if due == Lit::ZERO {
                continue;
            }
            let run = column.run(self, count, tick);
            let path = self.aig.and(due, run);
            progress = self.aig.or(progress, path);
        }
        progress
    }

    /// Whether every alternative of the term `index` that continues from a
    /// match of the term before at `end` is decided by `tick`, matched or
    /// dead: none waits for a longer delay, and no repeated one is in
    /// progress.
    fn settled_from(&mut self, column: &mut TermColumn<'_>, end: i64, tick: i64) -> Lit {
        if tick - end < finite(column.delay.max) {
            return Lit::ZERO;
        }
        // A path in progress at `tick` made its first read `count - 1`
        // ticks before it, `delay.min` to `delay.max` after `end`, and has
        // fewer than `repetition.max` reads so far.
        let least = (tick - end - finite(column.delay.max) + 1).max(1);
        let most =
            (finite(column.repetition.max) - 1).min(tick - end - i64::from(column.delay.min) + 1);
        let mut progress = Lit::ZERO;
        for count in least..=most {
            let run = column.run(self, count, tick);
            progress = self.aig.or(progress, run);
        }
        !progress
    }

    /// Every alternative of the term `index` that continues from `end` is
    /// decided at some tick up to its latest end, which lies in the trace,
    /// and the attempt stays enabled from `end` through that tick. For a
    /// first term, `end` is the start of the attempt.
    fn settled_while_enabled(
        &mut self,
        seq: &mut Seq<'_>,
        index: usize,
        end: i64,
        disable: &Expr,
        depth: i64,
    ) -> Lit {
        let first_tick = end.saturating_add(finite(seq.terms[index].delay.max));
        let last_tick = end.saturating_add(seq.terms[index].span()).min(depth);
        let mut any = Lit::ZERO;
        for tick in first_tick..=last_tick {
            let settled = self.settled_from(&mut seq.terms[index], end, tick);
            if settled == Lit::ZERO {
                continue;
            }
            let free = self.not_disabled(disable, end, tick);
            let settled = self.aig.and(settled, free);
            any = self.aig.or(any, settled);
        }
        any
    }

    /// One literal per start: some final prefix matched before disable.
    fn matches_by_start(&mut self, seq: &Seq<'_>, disable: Option<&Expr>, depth: i64) -> Vec<Lit> {
        let last = seq.last_term();
        (0..=depth)
            .map(|start| {
                if start < last.first_start {
                    return Lit::ZERO;
                }
                let Some(expr) = disable else {
                    return last.any_prefix(self.aig, start, start, depth);
                };
                let first = start.saturating_add(last.first);
                let end = start.saturating_add(last.last).min(depth);
                let mut any = Lit::ZERO;
                for tick in first..=end {
                    let matched = last.any_prefix(self.aig, start, tick, tick);
                    if matched != Lit::ZERO {
                        let free = self.not_disabled(expr, start, tick);
                        let enabled = self.aig.and(matched, free);
                        any = self.aig.or(any, enabled);
                    }
                }
                any
            })
            .collect()
    }

    /// On a passing trace an attempt escapes disable if it completes while
    /// enabled, or is still enabled at the bound. In the latter case the
    /// attempt starting at the bound is itself enabled. Keep this evidence
    /// symbolic until the assumptions for the whole trace have been applied.
    fn some_enabled(&mut self, plan: &mut Columns<'_>, disable: &Expr, depth: i64) -> Lit {
        let at_bound = !self.holds_at(disable, depth);
        if at_bound == Lit::ONE {
            return at_bound;
        }
        // A sequence completes on its first enabled match.
        let consequents = self.matches_by_start(&plan.consequent, Some(disable), depth);
        let finished = match &mut plan.antecedent {
            None => consequents,
            Some((antecedent, overlapping)) => {
                // The empty prefix always reaches the first term. Every term
                // must get settled, with each of its alternatives matched or
                // dead, at some tick up to its latest end, before disable or
                // the bound. A complete prefix must instead reach a
                // successful consequent.
                let mut finished: Vec<Lit> = (0..=depth)
                    .map(|start| self.settled_while_enabled(antecedent, 0, start, disable, depth))
                    .collect();
                for j in 0..antecedent.terms.len() {
                    for end in antecedent.terms[j].first..=depth {
                        let required = if j + 1 < antecedent.terms.len() {
                            self.settled_while_enabled(antecedent, j + 1, end, disable, depth)
                        } else {
                            consequents
                                .get(end as usize + usize::from(!*overlapping))
                                .copied()
                                .unwrap_or(Lit::ZERO)
                        };
                        if required == Lit::ONE {
                            continue;
                        }
                        let column = &antecedent.terms[j];
                        for start in column.due_starts(end) {
                            let prefix = column.any_prefix(self.aig, start, end, end);
                            let satisfied = self.aig.or(!prefix, required);
                            let entry = &mut finished[start as usize];
                            *entry = self.aig.and(*entry, satisfied);
                        }
                    }
                }
                finished
            }
        };
        finished
            .into_iter()
            .fold(at_bound, |any, lit| self.aig.or(any, lit))
    }

    /// A literal that is 1 when the disable condition is never true from
    /// `start` through `tick`, inclusive.
    fn not_disabled(&mut self, expr: &Expr, start: i64, tick: i64) -> Lit {
        let key = expr as *const Expr;
        let len = self.disables.get(&key).map_or(0, Disjunctions::len);
        for t in len..=tick as usize {
            let disabled = self.holds_at(expr, t as i64);
            self.disables
                .entry(key)
                .or_default()
                .push(self.aig, disabled);
        }
        !self.disables[&key].range(self.aig, start as usize, tick as usize)
    }

    /// A literal that is 1 when `expr` is true at `tick`: a value that is
    /// unknown is not true, as in an `if` (16.6).
    fn holds_at(&mut self, expr: &Expr, tick: i64) -> Lit {
        self.sample_at(expr, tick).0
    }

    /// Whether `expr` is true at `tick`, and whether it is false there. An
    /// unknown one is neither.
    fn sample_at(&mut self, expr: &Expr, tick: i64) -> (Lit, Lit) {
        let value = self.value(expr, tick);
        let truth = self.truth(&value);
        (
            self.aig.and(truth.known, truth.value),
            self.aig.and(truth.known, !truth.value),
        )
    }

    /// The truth of a value used as a condition: true when a bit is 1,
    /// unknown when none is and one is unknown.
    fn truth(&mut self, bits: &[Sample]) -> Sample {
        let (mut one, mut unknown) = (Lit::ZERO, Lit::ZERO);
        for bit in bits {
            let is_one = self.aig.and(bit.known, bit.value);
            one = self.aig.or(one, is_one);
            unknown = self.aig.or(unknown, !bit.known);
        }
        Sample {
            known: self.aig.or(one, !unknown),
            value: one,
        }
    }

    /// The bits of `expr` at `tick`, most significant first. Every net read
    /// before the first cycle is unknown.
    fn value(&mut self, expr: &Expr, tick: i64) -> Rc<[Sample]> {
        // The input trees stay in place for the whole check. All negative
        // ticks share the same default sampled value.
        let key = (expr as *const Expr, tick.max(-1));
        if let Some(value) = self.cache.get(&key) {
            return Rc::clone(value);
        }
        let value: Rc<[Sample]> = self.compile(expr, key.1).into();
        self.cache.insert(key, Rc::clone(&value));
        value
    }

    fn compile(&mut self, expr: &Expr, tick: i64) -> Vec<Sample> {
        match expr.kind() {
            ExprKind::Net { name, select } => self.net(name, *select, tick),
            ExprKind::Const(bits) => bits.iter().map(|&bit| Sample::constant(bit)).collect(),
            ExprKind::LogicalNot(a) => {
                let value = self.value(a, tick);
                vec![self.truth(&value).flips()]
            }
            ExprKind::BitNot(a) => self
                .value(a, tick)
                .iter()
                .copied()
                .map(Sample::flips)
                .collect(),
            ExprKind::Binary(op, left, right) => {
                let (a, b) = (self.value(left, tick), self.value(right, tick));
                let signed = left.signed && right.signed;
                // The operands of `&&` and `||` are self-determined, and
                // those of every other operator are extended to the wider
                // (11.6.1).
                let logical = matches!(op, BinaryOp::LogicalAnd | BinaryOp::LogicalOr);
                let width = a.len().max(b.len());
                let extend = |value: Rc<[Sample]>, fill: bool| -> Rc<[Sample]> {
                    if logical || value.len() == width {
                        return value;
                    }
                    let mut extended = vec![Sample::constant(fill); width - value.len()];
                    extended.extend_from_slice(&value);
                    extended.into()
                };
                let (a, b) = (extend(a, left.extension), extend(b, right.extension));
                let zip =
                    |this: &mut Self, f: fn(&mut Aig, Sample, Sample) -> Sample| -> Vec<Sample> {
                        a.iter()
                            .zip(b.iter())
                            .map(|(&a, &b)| f(this.aig, a, b))
                            .collect()
                    };
                match op {
                    BinaryOp::And => zip(self, both),
                    BinaryOp::Or => zip(self, either),
                    BinaryOp::Xor => zip(self, differs),
                    BinaryOp::Less => vec![less(self.aig, &a, &b, signed)],
                    BinaryOp::LessEqual => vec![less(self.aig, &b, &a, signed).flips()],
                    BinaryOp::Greater => vec![less(self.aig, &b, &a, signed)],
                    BinaryOp::GreaterEqual => vec![less(self.aig, &a, &b, signed).flips()],
                    BinaryOp::Equal => {
                        let differences = zip(self, differs);
                        vec![self.truth(&differences).flips()]
                    }
                    BinaryOp::NotEqual => {
                        let differences = zip(self, differs);
                        vec![self.truth(&differences)]
                    }
                    BinaryOp::LogicalAnd | BinaryOp::LogicalOr => {
                        let (ta, tb) = (self.truth(&a), self.truth(&b));
                        vec![if *op == BinaryOp::LogicalAnd {
                            both(self.aig, ta, tb)
                        } else {
                            either(self.aig, ta, tb)
                        }]
                    }
                }
            }
            ExprKind::Past(a, back) => self.value(a, tick - i64::from(back.unwrap_or(1))).to_vec(),
            ExprKind::Rose(a) => self.changed(a, tick, true),
            ExprKind::Fell(a) => self.changed(a, tick, false),
            ExprKind::Stable(a) => vec![self.stable(a, tick)],
            ExprKind::Changed(a) => vec![self.stable(a, tick).flips()],
            ExprKind::OneHot(a) => vec![self.one_hot(a, tick, true)],
            ExprKind::OneHot0(a) => vec![self.one_hot(a, tick, false)],
            ExprKind::CountOnes(a) => self.count_ones(a, tick),
        }
    }

    /// The least significant bit of `a` went to `to` at `tick`, and was not
    /// `to` the cycle before. Nothing changes before the first cycle.
    fn changed(&mut self, a: &Expr, tick: i64, to: bool) -> Vec<Sample> {
        let now = *self.value(a, tick).last().expect("a value has a bit");
        let was = *self.value(a, tick - 1).last().expect("a value has a bit");
        let is = |this: &mut Self, sample: Sample, to: bool| {
            let value = if to { sample.value } else { !sample.value };
            this.aig.and(sample.known, value)
        };
        let (now, was) = (is(self, now, to), is(self, was, to));
        vec![Sample {
            known: Lit::ONE,
            value: self.aig.and(now, !was),
        }]
    }

    /// Whether the whole value of `a` at `tick` is what it was the cycle
    /// before, bit for bit (16.9.3). Two unknown bits are equal, as an `x`
    /// equals an `x`. The result is a bit, never unknown.
    fn stable(&mut self, a: &Expr, tick: i64) -> Sample {
        let (now, was) = (self.value(a, tick), self.value(a, tick - 1));
        let mut same = Lit::ONE;
        for (&now, &was) in now.iter().zip(was.iter()) {
            // Both unknown, or both known with one value. The value of an
            // unknown bit is read under its `known` only.
            let unknown = self.aig.and(!now.known, !was.known);
            let known = self.aig.and(now.known, was.known);
            let differs = self.aig.xor(now.value, was.value);
            let equal = self.aig.and(known, !differs);
            let either = self.aig.or(unknown, equal);
            same = self.aig.and(same, either);
        }
        Sample {
            known: Lit::ONE,
            value: same,
        }
    }

    /// The bits of `a` at `tick` that are 1: a literal for each, which is 1
    /// when the bit is known to be 1. An unknown bit is not 1 (20.7).
    fn ones(&mut self, a: &Expr, tick: i64) -> Vec<Lit> {
        self.value(a, tick)
            .iter()
            .map(|bit| self.aig.and(bit.known, bit.value))
            .collect()
    }

    /// `$onehot` of `a` at `tick` when `exactly`, and `$onehot0` otherwise:
    /// whether exactly one bit is 1, or at most one is (20.7). The result is
    /// a bit, never unknown.
    fn one_hot(&mut self, a: &Expr, tick: i64, exactly: bool) -> Sample {
        let (mut seen, mut pair) = (Lit::ZERO, Lit::ZERO);
        for one in self.ones(a, tick) {
            let both = self.aig.and(seen, one);
            pair = self.aig.or(pair, both);
            seen = self.aig.or(seen, one);
        }
        let value = if exactly {
            self.aig.and(seen, !pair)
        } else {
            !pair
        };
        Sample {
            known: Lit::ONE,
            value,
        }
    }

    /// `$countones` of `a` at `tick`: its bits that are 1 (20.7), counted
    /// into the bits of an `int`, most significant first.
    fn count_ones(&mut self, a: &Expr, tick: i64) -> Vec<Sample> {
        let mut count = vec![Lit::ZERO; INT_BITS];
        for one in self.ones(a, tick) {
            // Add one from the least significant end. A carry that is a
            // constant adds no node beyond it.
            let mut carry = one;
            for bit in &mut count {
                let next = self.aig.and(*bit, carry);
                *bit = self.aig.xor(*bit, carry);
                carry = next;
            }
        }
        count.reverse();
        count
            .into_iter()
            .map(|value| Sample {
                known: Lit::ONE,
                value,
            })
            .collect()
    }

    /// The bits of `expr` at `tick`, most significant first. Every net read
    /// before the first cycle is unknown, a bit joined to a constant
    /// included, as the trace evaluator reads a net of the module.
    fn net(&mut self, name: &str, select: Option<Select>, tick: i64) -> Vec<Sample> {
        let signals = signals(self.scope, self.module, name, select)
            .expect("every name and select was checked");
        let Ok(tick) = usize::try_from(tick) else {
            return vec![Sample::unknown(); signals.len()];
        };
        assert!(
            tick < self.frames.len(),
            "a term is read in a lowered cycle"
        );
        let frame = &self.frames[tick];
        signals
            .into_iter()
            .map(|signal| match signal {
                Signal::Const(value) => Sample::constant(value),
                Signal::Net(bit) => {
                    let watched =
                        self.watched[bit.index() as usize].expect("a read bit is watched");
                    Sample {
                        known: Lit::ONE,
                        value: frame.watched[watched],
                    }
                }
            })
            .collect()
    }
}

/// One bit of a value as the netlist gives it: whether it is known, and its
/// value when it is. The value of an unknown bit is arbitrary, and nothing
/// may read it without its `known`.
#[derive(Clone, Copy)]
pub(super) struct Sample {
    known: Lit,
    value: Lit,
}

impl Sample {
    fn constant(value: bool) -> Self {
        Self {
            known: Lit::ONE,
            value: lec::literal(value),
        }
    }

    fn unknown() -> Self {
        Self {
            known: Lit::ZERO,
            value: Lit::ZERO,
        }
    }

    /// The same bit, known as before, with the other value.
    fn flips(self) -> Self {
        Self {
            known: self.known,
            value: !self.value,
        }
    }
}

/// `a & b` by the four-state table: known when both are, or when either is 0.
fn both(aig: &mut Aig, a: Sample, b: Sample) -> Sample {
    let both = aig.and(a.known, b.known);
    let (a_zero, b_zero) = (aig.and(a.known, !a.value), aig.and(b.known, !b.value));
    let zero = aig.or(a_zero, b_zero);
    Sample {
        known: aig.or(both, zero),
        value: aig.and(a.value, b.value),
    }
}

/// `a | b` by the four-state table, by De Morgan's law.
fn either(aig: &mut Aig, a: Sample, b: Sample) -> Sample {
    both(aig, a.flips(), b.flips()).flips()
}

/// `a ^ b` by the four-state table: known when both are.
fn differs(aig: &mut Aig, a: Sample, b: Sample) -> Sample {
    Sample {
        known: aig.and(a.known, b.known),
        value: aig.xor(a.value, b.value),
    }
}

/// `a < b` of two values of one width, most significant first, as two's
/// complement numbers when `signed`: known when every bit of both is
/// (11.4.4).
fn less(aig: &mut Aig, a: &[Sample], b: &[Sample], signed: bool) -> Sample {
    let (mut known, mut value) = (Lit::ONE, Lit::ZERO);
    // From the least significant end: a bit that differs decides over all
    // those below it. The sign bit counts the other way round.
    for (index, (&a, &b)) in a.iter().zip(b).enumerate().rev() {
        let both = aig.and(a.known, b.known);
        known = aig.and(known, both);
        let larger = if signed && index == 0 { a } else { b };
        let differs = aig.xor(a.value, b.value);
        let here = aig.and(differs, larger.value);
        let below = aig.and(!differs, value);
        value = aig.or(here, below);
    }
    Sample { known, value }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn consequent_compilation_starts_at_the_earliest_obligation() {
        let design = crate::frontend::verilog::Design::parse(
            "module m(input wire a, output wire q); assign q = a; endmodule",
        )
        .unwrap();
        for (antecedent, arrow, first) in [
            ("##512 1'b1", "|->", 512),
            ("##[512:514] 1'b1", "|=>", 513),
            ("##500 1'b1 ##[12:14] 1'b1", "|->", 512),
        ] {
            let items = crate::sva::parse(&format!(
                "assert property (@(posedge clk) {antecedent} {arrow} 1'b0 == $past(1'b0));"
            ))
            .unwrap();
            let mut plan = Columns::new(&items[0].property);
            let expr = plan.consequent.terms[0].expr.unwrap() as *const Expr;
            let mut compiler = Compiler {
                aig: &mut Aig::new(),
                frames: &[],
                module: &design.modules()[0],
                scope: None,
                watched: &[],
                cache: &mut BTreeMap::new(),
                disables: &mut BTreeMap::new(),
            };
            for tick in 0..=first {
                compiler.column_failures(&mut plan, tick);
                assert_eq!(compiler.cache.contains_key(&(expr, tick)), tick == first);
            }
        }
    }

    #[test]
    fn only_due_terms_schedule_work_across_fixed_delay_gaps() {
        let items = crate::sva::parse(
            "assert property (@(posedge clk) 1'b1 ##[4096:4098] 1'b1 |-> 1'b1 ##4096 1'b1);",
        )
        .unwrap();
        let plan = Columns::new(&items[0].property);
        let antecedent = &plan.antecedent.as_ref().unwrap().0;
        let visits: usize = (0..=2047)
            .flat_map(|tick| {
                antecedent
                    .terms
                    .iter()
                    .chain(&plan.consequent.terms)
                    .map(move |term| term.due_starts(tick).count())
            })
            .sum();
        assert_eq!(visits, 2048);
        assert_eq!(antecedent.last_term().due_starts(4099), 1..=3);
        assert!(plan.consequent.last_term().due_starts(4099).is_empty());
        assert_eq!(plan.consequent.last_term().due_starts(8192), 4096..=4096);
    }

    #[test]
    fn a_repeated_term_is_read_from_its_delay_and_ends_at_its_count() {
        // `##[1:2] a[*2:3] ##1 b`: the first term ends 2 to 4 ticks after
        // the start, and is read from 1 tick after it on, for 3 ticks.
        let items =
            crate::sva::parse("assert property (@(posedge clk) ##[1:2] a[*2:3] ##1 b);").unwrap();
        let plan = Columns::new(&items[0].property);
        let (first, second) = (&plan.consequent.terms[0], &plan.consequent.terms[1]);
        assert_eq!((first.first, first.last), (2, 4));
        assert_eq!((second.first, second.last), (3, 5));
        assert!(first.read_starts(0).is_empty());
        assert_eq!(first.read_starts(1), 0..=0);
        assert_eq!(first.read_starts(2), 0..=1);
        assert_eq!(first.read_starts(5), 1..=4);
        assert_eq!(first.due_starts(3), 0..=1);
        assert_eq!(first.span(), 4);
        // Only a first read one or two ticks after the start is due.
        let mut aig = Aig::new();
        assert_eq!(first.due(&mut aig, None, 0, 1), Lit::ONE);
        assert_eq!(first.due(&mut aig, None, 0, 2), Lit::ONE);
        assert_eq!(first.due(&mut aig, None, 0, 0), Lit::ZERO);
        assert_eq!(first.due(&mut aig, None, 0, 3), Lit::ZERO);
        // A consequent starts at the earliest end of the antecedent, counts
        // included, one tick later for `|=>`.
        for (arrow, start) in [("|->", 3), ("|=>", 4)] {
            let items = crate::sva::parse(&format!(
                "assert property (@(posedge clk) a[*4] {arrow} b);"
            ))
            .unwrap();
            let plan = Columns::new(&items[0].property);
            assert_eq!(plan.consequent.terms[0].first_start, start, "{arrow}");
            assert_eq!(plan.antecedent.as_ref().unwrap().0.last_term().last, 3);
        }
    }
}
