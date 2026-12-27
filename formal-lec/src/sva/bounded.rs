//! Bounded checking of the accepted properties against one netlist.
//!
//! [`check`] takes the items that [`super::parse`] reads and one netlist,
//! and asks, cycle by cycle to a depth, whether an attempt of an `assert`
//! property can fail. The netlist is unrolled by the rules of
//! [`crate::seq::safety`]: the same cycles, reset, free registers, flip-flop
//! model and supported designs. Each property is compiled into logic over
//! the unrolled cycles, with the meaning that [`super`] states and
//! [`super::Property::evaluate`] judges a trace by.
//!
//! # Compilation
//!
//! The attempt that starts at cycle `s` reads each of its terms at a cycle
//! counted from `s`: the `i`th term of a sequence, counted from 0, is read
//! the sum of the delays before it later, which for a range `##[m:n]` is
//! every number of cycles from the sum of the lower bounds to the sum of the
//! upper bounds. `$past`, `$rose` and `$fell` read cycles before that one.
//!
//! - A path through a sequence is one choice of a delay for each of its
//!   ranges. A prefix of a path holds when each of its terms is true where
//!   it is read.
//! - An attempt of a sequence fails at cycle `n` when some path reads a term
//!   false at `n` after a holding prefix, and no path can still match: none
//!   has completed, and none has a holding prefix whose next term can lie
//!   past `n`. That is the cycle at which its last alternative dies, as the
//!   trace evaluator judges it. The attempt holds once a path is complete.
//!   An attempt that the bound cuts short, because a term it needs lies
//!   past the depth, is pending: it is no violation.
//! - An attempt of `r |-> c` or `r |=> c` fails at `n` when a path through
//!   `r` completes at cycle `e`, and the attempt of `c` that starts at `e`,
//!   one cycle later for `|=>`, fails at `n`. Every match of `r` is an
//!   obligation of its own.
//! - A `disable iff (d)` condition adds to every failure that `d` is not
//!   true in any cycle from the start of the attempt through `n`: a disabled
//!   attempt fails nowhere, so a disabled assumption removes no trace, and
//!   an assertion whose every attempt is disabled in every trace passes
//!   vacuously.
//!
//! A net read before the first cycle is unknown, as it is for the trace
//! evaluator (16.5.1), and the compiled expressions carry that: each bit is
//! a literal that says whether it is known and one that gives its value,
//! combined by the four-state tables (11.4.5, 11.4.7, 11.4.8). For a one-bit
//! net `a`, at cycle 0 `$past(a)` is unknown, `$rose(a)` is `a` and `$fell(a)`
//! is `!a`. Both `$past(1'b1)` and `!($past(a) && 1'b0)` are true there.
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
//!
//! All assertions are checked. The report includes the first
//! [`Options::max_results`] results in item order. The counts of violated and
//! unknown assertions include results beyond that limit.
//!
//! A bounded pass is no proof: a longer trace may still fail an attempt, or
//! show that the assumptions cannot be met. The witness lists at most
//! [`Limits::cycles`] cycles and [`Limits::registers`] free registers, and
//! the report says when it was cut.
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
//!
//! A property that names a net the module lacks, selects outside a net or
//! compares operands of different widths is a [`DiagnosticKind::Property`]
//! diagnostic. An assertion with a binding diagnostic has an
//! [`Assertion::Unknown`] result. The other assertions are still checked.
//! A binding diagnostic in an assumption or a defect in the shared netlist,
//! sampling clock or reset gives a [`Report::Unknown`] for the batch.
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

use std::collections::BTreeMap;
use std::rc::Rc;

use serde::{Deserialize, Serialize};

use super::{
    BinaryOp, Body, Directive, Edge, Expr, ExprKind, Item, Property, Select, Sequence, Term,
};
use crate::aig::{Aig, Lit};
use crate::frontend::verilog::{Bit, Module};
use crate::lec::{self, Diagnostic, DiagnosticKind, Netlist, Side};
use crate::seq::safety::{Frame, Trace, Unrolling};
use crate::seq::{bound, InitialState, Reset};

pub use crate::seq::safety::Limits;

/// How [`check`] runs a check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    /// The last cycle in which a failing attempt is looked for.
    pub depth: usize,
    /// The most assertion results to include, in item order. Defaults to 100.
    pub max_results: usize,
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
            max_results: 100,
            limits: Limits::default(),
            reset: None,
        }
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Report {
    /// The assumptions are consistent through the requested depth.
    Checked {
        /// The total number of assertions.
        total: usize,
        /// The number of violated assertions, including omitted results.
        violated: usize,
        /// The number of assertions that could not be bound, including omitted results.
        unknown: usize,
        /// Whether the result limit omitted any assertions.
        truncated: bool,
        /// The first results in item order, skipping assumptions.
        results: Vec<Assertion>,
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
    },
}

/// The outcome for one assertion, identified by its index in the input items.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Assertion {
    /// This assertion could not be bound to the shared netlist and clock.
    Unknown {
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The number of diagnostics found for this assertion.
        total: usize,
        /// Whether the diagnostic limit omitted any diagnostics.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
    },
    /// No earlier attempt failed, and no trace reaches `cycle` under the assumptions.
    ContradictoryAssumptions {
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The first cycle the assumptions prevent reaching.
        cycle: usize,
    },
    /// No attempt fails through the depth.
    BoundedPass {
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
        /// The last cycle checked.
        depth: usize,
        /// Whether the antecedent could match under the full assumptions
        /// from an attempt that is not disabled, or every attempt is.
        antecedent: Antecedent,
    },
    /// An attempt of an `assert` property fails, first at `cycle`.
    Violated {
        /// The first cycle in which an attempt can fail.
        cycle: usize,
        /// The index in the input items.
        property: usize,
        /// The label of that property, when it has one.
        label: Option<String>,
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

impl Report {
    /// The report as compact JSON. Fields keep their declared order and maps
    /// are sorted by name, so equal reports give equal text.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("a report always serializes")
    }
}

/// Checks the `assert` properties of `items` on `netlist`, under its `assume`
/// properties, up to the depth of `options`.
pub fn check(netlist: &Netlist<'_>, items: &[Item], options: &Options<'_>) -> Report {
    let mut diagnostics = Vec::new();
    let Some(module) = lec::top_module(netlist, Side::Gold, &mut diagnostics) else {
        return unknown(diagnostics, options.limits);
    };
    let first_clock = items.first().map(sampling_clock);
    let Some(mut unrolling) =
        Unrolling::build(netlist, options.reset, &[], first_clock, &mut diagnostics)
    else {
        return unknown(diagnostics, options.limits);
    };
    let clock = unrolling.clock().or(first_clock);
    let total = items
        .iter()
        .filter(|item| item.directive == Directive::Assert)
        .count();
    let mut results = vec![None; total.min(options.max_results)];
    let mut watched = vec![None; module.bit_count() as usize];
    let mut assumptions = Vec::new();
    let mut assertions = Vec::new();
    let mut index = 0;
    for (property, item) in items.iter().enumerate() {
        let plan = bind(
            module,
            &mut unrolling,
            &mut watched,
            item,
            clock.expect("each item supplies a sampling clock"),
        );
        match (item.directive, plan) {
            (Directive::Assume, Ok(plan)) => assumptions.push(plan),
            (Directive::Assume, Err(found)) => diagnostics.extend(found),
            (Directive::Assert, Ok(plan)) => assertions.push(Pending {
                index,
                property,
                plan,
                matched: Lit::ZERO,
                not_disabled: None,
                failures: Vec::new(),
            }),
            (Directive::Assert, Err(mut diagnostics)) => {
                if let Some(result) = results.get_mut(index) {
                    let total = bound_diagnostics(&mut diagnostics, options.limits);
                    *result = Some(Assertion::Unknown {
                        property,
                        label: item.label.clone(),
                        total,
                        truncated: total > diagnostics.len(),
                        diagnostics,
                    });
                }
            }
        }
        index += usize::from(item.directive == Directive::Assert);
    }
    if !diagnostics.is_empty() {
        return unknown(diagnostics, options.limits);
    }

    let bound_assertions = assertions.len();
    let unknown = total - bound_assertions;
    let mut cache = BTreeMap::new();
    let mut prefixes = BTreeMap::new();
    let mut rows = BTreeMap::new();
    let mut disables = BTreeMap::new();
    let mut contradiction = None;
    for cycle in 0..=options.depth {
        let tick = i64::try_from(cycle).expect("a cycle number fits in an i64");
        let (aig, frames) = unrolling.advance();
        let mut compiler = Compiler {
            aig,
            frames,
            module,
            watched: &watched,
            cache: &mut cache,
            prefixes: &mut prefixes,
            rows: &mut rows,
            disables: &mut disables,
        };
        let assumed: Vec<_> = assumptions
            .iter()
            .flat_map(|plan| compiler.failures(plan, cycle))
            .map(|(_, fail)| !fail)
            .collect();
        for assertion in &mut assertions {
            let plan = &assertion.plan;
            if let Some((antecedent, _)) = &plan.antecedent {
                // Every match of the antecedent that ends in this cycle,
                // from an attempt that is not disabled by then.
                let last = antecedent.terms().len() - 1;
                for start in (tick - antecedent.last[last]).max(0)..=tick - antecedent.first[0] {
                    let Some(matched) = compiler.prefix(antecedent, start, last, tick) else {
                        continue;
                    };
                    let matched = match plan.disable {
                        Some(expr) => {
                            let free = compiler.not_disabled(expr, start, tick);
                            compiler.aig.and(matched, free)
                        }
                        None => matched,
                    };
                    assertion.matched = compiler.aig.or(assertion.matched, matched);
                }
            }
            assertion.failures = compiler.failures(plan, cycle);
            // Set in the last cycle, and queried only then: whether some
            // attempt within the depth is not disabled through it.
            if cycle == options.depth {
                assertion.not_disabled = plan.disable.map(|expr| {
                    (0..=tick).fold(Lit::ZERO, |any, start| {
                        let free = compiler.not_disabled(expr, start, tick);
                        compiler.aig.or(any, free)
                    })
                });
            }
        }
        if !unrolling.assume(&assumed) {
            contradiction = Some(cycle);
            break;
        }
        assertions.retain(|assertion| {
            let failures = &assertion.failures;
            let Some((first, model)) = unrolling.first_true(failures.iter().map(|&(_, fail)| fail))
            else {
                return true;
            };
            let property = assertion.property;
            if let Some(result) = results.get_mut(assertion.index) {
                let Trace {
                    initial,
                    initial_truncated,
                    cycles,
                    truncated,
                } = unrolling.trace(cycle, &model, options.limits);
                *result = Some(Assertion::Violated {
                    cycle,
                    property,
                    label: items[property].label.clone(),
                    start: failures[first].0,
                    initial,
                    initial_truncated,
                    cycles,
                    truncated,
                });
            }
            false
        });
    }

    let violated = bound_assertions - assertions.len();
    for assertion in assertions {
        let Some(result) = results.get_mut(assertion.index) else {
            continue;
        };
        let property = assertion.property;
        let label = items[property].label.clone();
        *result = Some(match contradiction {
            Some(cycle) => Assertion::ContradictoryAssumptions {
                property,
                label,
                cycle,
            },
            None => Assertion::BoundedPass {
                property,
                label,
                depth: options.depth,
                antecedent: if assertion
                    .not_disabled
                    .is_some_and(|any| unrolling.first_true(std::iter::once(any)).is_none())
                {
                    // Every attempt is disabled in every trace: vacuous,
                    // whatever the antecedent does.
                    Antecedent::Disabled
                } else if assertion.plan.antecedent.is_none() {
                    Antecedent::None
                } else if unrolling
                    .first_true(std::iter::once(assertion.matched))
                    .is_some()
                {
                    Antecedent::Matches
                } else {
                    Antecedent::NeverMatches
                },
            },
        });
    }
    let truncated = results.len() < total;
    let results = results
        .into_iter()
        .map(|result| result.expect("each assertion has a result"))
        .collect();
    match contradiction {
        Some(cycle) => Report::ContradictoryAssumptions {
            cycle,
            total,
            violated,
            unknown,
            truncated,
            results,
        },
        None => Report::Checked {
            total,
            violated,
            unknown,
            truncated,
            results,
        },
    }
}

/// An assertion still under search. Its match literal is the disjunction
/// of all antecedent matches so far that no disable condition has cut off,
/// queried only at the full depth.
struct Pending<'p> {
    index: usize,
    property: usize,
    plan: Plan<'p>,
    matched: Lit,
    /// For a property with a disable condition: a literal that is 1 when
    /// some attempt within the depth is not disabled through it, set in
    /// the last cycle.
    not_disabled: Option<Lit>,
    failures: Vec<(usize, Lit)>,
}

/// The report of a check that could not be run.
fn unknown(mut diagnostics: Vec<Diagnostic>, limits: Limits) -> Report {
    let total = bound_diagnostics(&mut diagnostics, limits);
    Report::Unknown {
        total,
        truncated: total > diagnostics.len(),
        diagnostics,
    }
}

fn bound_diagnostics(diagnostics: &mut Vec<Diagnostic>, limits: Limits) -> usize {
    // There is one netlist, so no diagnostic is about a side.
    for diagnostic in diagnostics.iter_mut() {
        diagnostic.side = None;
    }
    bound(diagnostics, limits.diagnostics)
}

/// A property laid out for the compiler: its disable condition, and its
/// sequences with the cycles their terms can be read at.
struct Plan<'p> {
    /// The condition of `disable iff`.
    disable: Option<&'p Expr>,
    /// The antecedent of an implication, and whether it is `|->`.
    antecedent: Option<(Seq<'p>, bool)>,
    /// The consequent, or the whole of a sequence property.
    consequent: Seq<'p>,
}

impl<'p> Plan<'p> {
    fn new(property: &'p Property) -> Self {
        match &property.body {
            Body::Sequence(sequence) => Self {
                disable: property.disable.as_ref(),
                antecedent: None,
                consequent: Seq::new(sequence),
            },
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => Self {
                disable: property.disable.as_ref(),
                antecedent: Some((Seq::new(antecedent), *overlapping)),
                consequent: Seq::new(consequent),
            },
        }
    }
}

/// A sequence laid out for the compiler: its terms, and the earliest and
/// the latest cycle each of them can be read at, counted from the start of
/// an attempt.
struct Seq<'p> {
    sequence: &'p Sequence,
    first: Vec<i64>,
    last: Vec<i64>,
}

impl<'p> Seq<'p> {
    fn new(sequence: &'p Sequence) -> Self {
        let (mut first, mut last) = (0i64, 0i64);
        let spans: Vec<(i64, i64)> = sequence
            .terms
            .iter()
            .map(|term| {
                first = first.saturating_add(i64::from(term.delay.min));
                last = last.saturating_add(i64::from(term.delay.max));
                (first, last)
            })
            .collect();
        Self {
            sequence,
            first: spans.iter().map(|&(first, _)| first).collect(),
            last: spans.iter().map(|&(_, last)| last).collect(),
        }
    }

    fn terms(&self) -> &'p [Term] {
        &self.sequence.terms
    }

    /// The cycles term `j` is read at by the attempt that starts at `start`.
    fn span(&self, start: i64, j: usize) -> std::ops::RangeInclusive<i64> {
        start.saturating_add(self.first[j])..=start.saturating_add(self.last[j])
    }
}

/// The disable condition and the terms of the sequences of a property.
fn expressions(property: &Property) -> Vec<&Expr> {
    let sequences: Vec<&Sequence> = match &property.body {
        Body::Sequence(sequence) => vec![sequence],
        Body::Implication {
            antecedent,
            consequent,
            ..
        } => vec![antecedent, consequent],
    };
    property
        .disable
        .iter()
        .chain(
            sequences
                .into_iter()
                .flat_map(|sequence| &sequence.terms)
                .map(|term| &term.expr),
        )
        .collect()
}

/// Checks the clock, names, selects and widths of one item and registers
/// the bits it reads. Each bit has one column shared by all valid items.
fn bind<'p>(
    module: &Module,
    unrolling: &mut Unrolling<'_>,
    watched: &mut [Option<usize>],
    item: &'p Item,
    clock: (&str, bool),
) -> Result<Plan<'p>, Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    check_clock(item, clock, &mut diagnostics);
    let mut report = |detail: String| {
        diagnostics.push(Diagnostic::new(
            DiagnosticKind::Property,
            None,
            name_of(item),
            detail,
        ))
    };
    let mut bits = Vec::new();
    for expr in expressions(&item.property) {
        visit(expr, &mut |expr| {
            if let ExprKind::Net { name, select } = expr.kind() {
                match select_bits(module, name, *select) {
                    Ok(found) => bits.extend(found),
                    Err(detail) => report(detail),
                }
            }
        });
        if let Err(detail) = width(module, expr) {
            report(detail);
        }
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
    Ok(Plan::new(&item.property))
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
        | ExprKind::Fell(a) => visit(a, f),
        ExprKind::Binary(_, a, b) => {
            visit(a, f);
            visit(b, f);
        }
    }
}

/// The name a diagnostic about `item` carries: its label, or its line.
fn name_of(item: &Item) -> String {
    item.label
        .clone()
        .unwrap_or_else(|| format!("line {}", item.line))
}

fn sampling_clock(item: &Item) -> (&str, bool) {
    (&item.property.clock, item.property.edge == Edge::Negedge)
}

fn check_clock(item: &Item, clock: (&str, bool), diagnostics: &mut Vec<Diagnostic>) {
    let (name, expected_falling) = clock;
    let (actual, falling) = sampling_clock(item);
    if (actual, falling) == clock {
        return;
    }
    let edge = |falling: bool| if falling { "negedge" } else { "posedge" };
    let detail = format!(
        "property at line {} samples the {} of `{actual}`, expected the {} of `{name}`",
        item.line,
        edge(falling),
        edge(expected_falling)
    );
    diagnostics.push(Diagnostic::new(
        DiagnosticKind::PropertyClock,
        None,
        actual,
        detail,
    ));
}

/// The bits of `net` that `select` reads, most significant first, or why it
/// cannot, as in the trace evaluator.
fn select_bits(module: &Module, net: &str, select: Option<Select>) -> Result<Vec<Bit>, String> {
    let Some(found) = module.net(net) else {
        return Err(format!("`{net}` is not a net of the module"));
    };
    let Some(select) = select else {
        return Ok(found.bits().collect());
    };
    let Some(range) = found.range() else {
        return Err(format!("`{net}` is a scalar and has no bits"));
    };
    let (left, right) = (i64::from(range.msb()), i64::from(range.lsb()));
    let (high, low) = match select {
        Select::Bit(index) => (index, index),
        Select::Part(high, low) => (high, low),
    };
    let (high, low) = (i64::from(high), i64::from(low));
    let within = |index: i64| left.min(right) <= index && index <= left.max(right);
    if !within(high) || !within(low) {
        return Err(format!("a select of `{net}` is outside [{left}:{right}]"));
    }
    if high != low && (high > low) != (left > right) {
        return Err(format!(
            "a part select of `{net}` runs against [{left}:{right}]"
        ));
    }
    // The positions counted from the left bound, as `Net::bits` orders them.
    let (from, to) = ((left - high).abs(), (left - low).abs());
    Ok(found
        .bits()
        .skip(from as usize)
        .take((to - from + 1) as usize)
        .collect())
}

/// The width of `expr` on the module, or why the expression is not well
/// formed, as the trace evaluator judges it: the operands of `==`, `!=`,
/// `&`, `^` and `|` must have one width.
fn width(module: &Module, expr: &Expr) -> Result<usize, String> {
    Ok(match expr.kind() {
        ExprKind::Net { name, select } => select_bits(module, name, *select)?.len(),
        ExprKind::Const(bits) => bits.len(),
        ExprKind::LogicalNot(a) | ExprKind::Rose(a) | ExprKind::Fell(a) => {
            width(module, a)?;
            1
        }
        ExprKind::BitNot(a) | ExprKind::Past(a, _) => width(module, a)?,
        ExprKind::Binary(op, a, b) => {
            let (a, b) = (width(module, a)?, width(module, b)?);
            match op {
                BinaryOp::LogicalAnd | BinaryOp::LogicalOr => 1,
                BinaryOp::Equal | BinaryOp::NotEqual => {
                    one_width(*op, a, b)?;
                    1
                }
                BinaryOp::And | BinaryOp::Xor | BinaryOp::Or => one_width(*op, a, b)?,
            }
        }
    })
}

/// The width two operands of one width share, or why they do not.
fn one_width(op: BinaryOp, a: usize, b: usize) -> Result<usize, String> {
    if a != b {
        return Err(format!(
            "the operands of {} have {a} and {b} bits",
            op.symbol()
        ));
    }
    Ok(a)
}

/// A row of literals that grows one entry per cycle, with a sparse table
/// of their disjunctions: entry `t` of level `k` is the disjunction of the
/// `2^k` entries from `t`, of those so far.
#[derive(Default)]
struct Disjunctions {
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
            self.levels[k].resize(len - (1 << k), Lit::ZERO);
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
    fn range(&mut self, aig: &mut Aig, from: usize, to: usize) -> Lit {
        let k = usize::try_from((to - from + 1).ilog2()).expect("a level fits in a usize");
        let a = self.levels[k][from];
        let b = self.levels[k][to + 1 - (1 << k)];
        aig.or(a, b)
    }
}

/// Compiles the terms of the properties over the cycles lowered so far.
struct Compiler<'a> {
    cache: &'a mut BTreeMap<(*const Expr, i64), Rc<[Sample]>>,
    /// The holding prefixes, by sequence, start, term and tick.
    prefixes: &'a mut BTreeMap<(*const Sequence, i64, usize, i64), Lit>,
    /// For each sequence, start and term, the sparse table of disjunctions
    /// over the row of its holding prefixes.
    rows: &'a mut BTreeMap<(*const Sequence, i64, usize), Disjunctions>,
    /// For each disable condition, its sparse table of windows in which it
    /// is not true: entry `t` of level `k` covers the `2^k` cycles from `t`.
    disables: &'a mut BTreeMap<*const Expr, Vec<Vec<Lit>>>,
    aig: &'a mut Aig,
    frames: &'a [Frame],
    module: &'a Module,
    /// Where each bit of the module that a property reads is in
    /// [`Frame::watched`]: the `index` of [`Watched`].
    watched: &'a [Option<usize>],
}

impl Compiler<'_> {
    /// The failing attempts due at this tick, in start order.
    fn failures(&mut self, plan: &Plan<'_>, tick: usize) -> Vec<(usize, Lit)> {
        let tick = i64::try_from(tick).expect("a cycle number fits in an i64");
        let consequent = &plan.consequent;
        let mut found: Vec<(i64, Lit)> = Vec::new();
        let Some((antecedent, overlapping)) = &plan.antecedent else {
            // A sequence: the attempt that fails here starts early enough
            // to read some term at this tick.
            for start in (tick - consequent.last[consequent.terms().len() - 1]).max(0)
                ..=tick - consequent.first[0]
            {
                found.push((start, self.fails(consequent, start, tick)));
            }
            return self.disabled(plan, found, tick);
        };
        // An implication: a match of the antecedent ends at `end`, and the
        // consequent that starts there, one cycle later for `|=>`, fails
        // here.
        let skip = i64::from(!*overlapping);
        for end in (tick - skip - consequent.last[consequent.terms().len() - 1]).max(0)
            ..=tick - skip - consequent.first[0]
        {
            let fails = self.fails(consequent, end + skip, tick);
            if fails == Lit::ZERO {
                continue;
            }
            let last = antecedent.terms().len() - 1;
            for start in (end - antecedent.last[last]).max(0)..=end - antecedent.first[0] {
                if let Some(matched) = self.prefix(antecedent, start, last, end) {
                    found.push((start, self.aig.and(fails, matched)));
                }
            }
        }
        self.disabled(plan, found, tick)
    }

    /// Merges the failures by start, in start order, and keeps those of the
    /// attempts the disable condition of `plan` has not cut off by `tick`.
    fn disabled(
        &mut self,
        plan: &Plan<'_>,
        mut found: Vec<(i64, Lit)>,
        tick: i64,
    ) -> Vec<(usize, Lit)> {
        found.retain(|(_, fails)| *fails != Lit::ZERO);
        found.sort_by_key(|&(start, _)| start);
        let mut failures: Vec<(i64, Lit)> = Vec::new();
        for (start, fails) in found {
            match failures.last_mut().filter(|entry| entry.0 == start) {
                Some((_, all)) => *all = self.aig.or(*all, fails),
                None => failures.push((start, fails)),
            }
        }
        if let Some(expr) = plan.disable {
            for (start, fails) in &mut failures {
                let free = self.not_disabled(expr, *start, tick);
                *fails = self.aig.and(*fails, free);
            }
        }
        failures
            .into_iter()
            .map(|(start, fails)| (start as usize, fails))
            .collect()
    }

    /// A literal that is 1 when the attempt of `seq` that starts at `start`
    /// fails at `tick`: a path whose terms before `j` hold reads term `j`
    /// false there, for some `j` the attempt reads at `tick`, and no path
    /// can still match.
    fn fails(&mut self, seq: &Seq<'_>, start: i64, tick: i64) -> Lit {
        let mut dies = Lit::ZERO;
        for j in 0..seq.terms().len() {
            if !seq.span(start, j).contains(&tick) {
                continue;
            }
            let due = self.due(seq, start, j, tick);
            if due != Lit::ZERO {
                let false_here = !self.holds_at(&seq.terms()[j].expr, tick);
                let one = self.aig.and(false_here, due);
                dies = self.aig.or(dies, one);
            }
        }
        if dies == Lit::ZERO {
            return Lit::ZERO;
        }
        // The attempt fails only when its last alternative dies: some path
        // still can match otherwise.
        let alive = self.alive(seq, start, tick);
        self.aig.and(dies, !alive)
    }

    /// A literal that is 1 when some path of the attempt of `seq` that
    /// starts at `start` has read no false term through `tick`: it has
    /// matched, or it has a holding prefix whose next term can lie past
    /// `tick`.
    fn alive(&mut self, seq: &Seq<'_>, start: i64, tick: i64) -> Lit {
        // A path that has read nothing yet.
        let mut alive = if tick < start.saturating_add(seq.last[0]) {
            Lit::ONE
        } else {
            Lit::ZERO
        };
        let last = seq.terms().len() - 1;
        for j in 0..=last {
            // The last term completes a match wherever it is read. Another
            // term `j` lets its path wait when it is read less than the
            // greatest delay before term `j + 1` ahead of `tick`.
            let from = if j == last {
                i64::MIN
            } else {
                tick - i64::from(seq.terms()[j + 1].delay.max) + 1
            };
            let (first, last) = (
                start.saturating_add(seq.first[j]),
                start.saturating_add(seq.last[j]),
            );
            let (from, to) = (from.max(first), tick.min(last));
            if from <= to {
                let any = self.any_prefix(seq, start, j, from, to);
                alive = self.aig.or(alive, any);
            }
        }
        alive
    }

    /// A literal that is 1 when some path of the attempt of `seq` that
    /// starts at `start` holds through term `j` and reads it at a cycle
    /// from `from` through `to`, which lie in the span of the term.
    fn any_prefix(&mut self, seq: &Seq<'_>, start: i64, j: usize, from: i64, to: i64) -> Lit {
        if from == to {
            return self.prefix(seq, start, j, from).unwrap_or(Lit::ZERO);
        }
        debug_assert!(from < to, "an empty range is not asked");
        // The row of the term's holding prefixes, read so far, as a sparse
        // table of disjunctions.
        let key = (seq.sequence as *const Sequence, start, j);
        let mut row = self.rows.remove(&key).unwrap_or_default();
        let first = start.saturating_add(seq.first[j]);
        // The cycles lowered so far, within the span of the term.
        let now = (self.frames.len() as i64 - 1).min(start.saturating_add(seq.last[j]));
        while first + row.len() as i64 <= now {
            let tick = first + row.len() as i64;
            let prefix = self.prefix(seq, start, j, tick).unwrap_or(Lit::ZERO);
            row.push(self.aig, prefix);
        }
        debug_assert!(
            to < first + row.len() as i64,
            "the row covers what is asked of it"
        );
        let (from, to) = ((from - first) as usize, (to - first) as usize);
        let any = row.range(self.aig, from, to);
        self.rows.insert(key, row);
        any
    }

    /// A literal that is 1 when the terms before `j` hold along a path of
    /// the attempt of `seq` that starts at `start` and reads term `j` at
    /// `tick`. `None` when the attempt cannot read it there.
    fn due(&mut self, seq: &Seq<'_>, start: i64, j: usize, tick: i64) -> Lit {
        let Some(before) = j.checked_sub(1) else {
            return if seq.span(start, 0).contains(&tick) {
                Lit::ONE
            } else {
                Lit::ZERO
            };
        };
        // The term before ended `delay` ticks earlier: one of its range
        // that leaves it at a cycle it can be read at.
        let (min, max) = (
            (tick - start - seq.last[before]).max(i64::from(seq.terms()[j].delay.min)),
            (tick - start - seq.first[before]).min(i64::from(seq.terms()[j].delay.max)),
        );
        let mut any = Lit::ZERO;
        for delay in min..=max {
            if let Some(prefix) = self.prefix(seq, start, before, tick - delay) {
                any = self.aig.or(any, prefix);
            }
        }
        any
    }

    /// A literal that is 1 when terms `0..=j` of `seq` hold along a path of
    /// the attempt that starts at `start` and reads term `j` at `tick`, or
    /// `None` when the attempt cannot read it there.
    fn prefix(&mut self, seq: &Seq<'_>, start: i64, j: usize, tick: i64) -> Option<Lit> {
        if !seq.span(start, j).contains(&tick) {
            return None;
        }
        let key = (seq.sequence as *const Sequence, start, j, tick);
        if let Some(&prefix) = self.prefixes.get(&key) {
            return Some(prefix);
        }
        let due = self.due(seq, start, j, tick);
        let holds = self.holds_at(&seq.terms()[j].expr, tick);
        let prefix = self.aig.and(holds, due);
        self.prefixes.insert(key, prefix);
        Some(prefix)
    }

    /// A literal that is 1 when the disable condition `expr` is not true in
    /// any cycle from `start` through `tick`.
    fn not_disabled(&mut self, expr: &Expr, start: i64, tick: i64) -> Lit {
        self.extend_disable(expr, tick);
        let length = tick - start + 1;
        // Two windows of the greatest number of cycles that is a power of
        // two and fits cover the whole range.
        let level = (length as u64).ilog2() as usize;
        let half = 1i64 << level;
        let from = if length == half {
            vec![start]
        } else {
            vec![start, tick - half + 1]
        };
        let windows: Vec<Lit> = from
            .iter()
            .map(|&from| self.disables[&(expr as *const Expr)][level][from as usize])
            .collect();
        windows
            .into_iter()
            .reduce(|a, b| self.aig.and(a, b))
            .expect("a range has a window")
    }

    /// Lowers the disable condition `expr` into its table up to `tick`.
    fn extend_disable(&mut self, expr: &Expr, tick: i64) {
        let key = expr as *const Expr;
        let mut table = self.disables.remove(&key).unwrap_or_default();
        while table.first().is_none_or(|level| level.len() as i64 <= tick) {
            if table.is_empty() {
                table.push(Vec::new());
            }
            let t = table[0].len() as i64;
            table[0].push(!self.holds_at(expr, t));
            // The window of `2^level` cycles that ends at `t` is the
            // conjunction of the two of half its size that end at `t` and
            // at the cycle before it starts.
            let mut level = 1;
            while 1i64 << level <= t + 1 {
                if table.len() <= level {
                    table.push(Vec::new());
                }
                let (from, mid) = (t + 1 - (1i64 << level), t + 1 - (1i64 << (level - 1)));
                let (a, b) = (
                    table[level - 1][from as usize],
                    table[level - 1][mid as usize],
                );
                table[level].push(self.aig.and(a, b));
                level += 1;
            }
        }
        self.disables.insert(key, table);
    }

    /// A literal that is 1 when `expr` is true at `tick`: a value that is
    /// unknown is not true, as in an `if` (16.6).
    fn holds_at(&mut self, expr: &Expr, tick: i64) -> Lit {
        let value = self.value(expr, tick);
        let truth = self.truth(&value);
        self.aig.and(truth.known, truth.value)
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
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (self.value(a, tick), self.value(b, tick));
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

    fn net(&mut self, name: &str, select: Option<Select>, tick: i64) -> Vec<Sample> {
        let bits =
            select_bits(self.module, name, select).expect("every name and select was checked");
        let Ok(tick) = usize::try_from(tick) else {
            return vec![Sample::unknown(); bits.len()];
        };
        assert!(
            tick < self.frames.len(),
            "a term is read in a lowered cycle"
        );
        let frame = &self.frames[tick];
        bits.into_iter()
            .map(|bit| {
                let watched = self.watched[bit.index() as usize].expect("a read bit is watched");
                Sample {
                    known: Lit::ONE,
                    value: frame.watched[watched],
                }
            })
            .collect()
    }
}

/// One bit of a value as the netlist gives it: whether it is known, and its
/// value when it is. The value of an unknown bit is arbitrary, and nothing
/// may read it without its `known`.
#[derive(Clone, Copy)]
struct Sample {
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
