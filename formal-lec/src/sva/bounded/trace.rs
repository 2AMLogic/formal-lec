//! The witness of a violated assertion or a reached cover of
//! [`super::check`] as a VCD trace of the netlist.
//!
//! [`cover_vcd`] does for a `Reached` cover what [`vcd`] does for a
//! `Violated` assertion, with the same file layout, up to the cycle of the
//! hit. Its replay check is that the named attempt holds on the cycles of the
//! file, that no attempt of the cover holds on a shorter prefix, and that no
//! assumption fails through the hit.
//!
//! [`vcd`] takes the netlist, the items and the options of the check, and
//! the `Violated` result it gave, replays the witness of that result on the
//! netlist, judges it with [`Property::evaluate`], and returns a VCD file
//! (IEEE Std 1364-2005, clause 18, by [`crate::vcd`]) of the cycles from the
//! first to the one in which the attempt fails.
//!
//! # What is in the file
//!
//! One scope, named as the module. It holds every named net of the module,
//! in declaration order, as a `wire`: the input ports, the clock, the
//! outputs and the internal wires. A netlist with a hierarchy is read as
//! [`crate::lec`] reads it, with every instance of a module expanded, so a
//! net below the compared module is a wire under its path, `u0.c.nxt`.
//! A name the format cannot hold, such as the escaped identifier `$a`, or
//! one that starts with a backslash, is written after a backslash, with `%`
//! and any byte that is not printable ASCII as `%` and two hexadecimal digits.
//!
//! Then every register, as a `reg` named as the reports name it: by its
//! instance, or `instance.symbol` when its cell holds several state groups. A bus keeps its declared range, `[3:0]` or
//! `[0:3]`, and is written most significant bit first, which is its left
//! bound. Each register shows the value it holds in the cycle, after its
//! `clear` or `preset` has acted, as [`crate::seq`] models it.
//!
//! # Time
//!
//! One cycle takes 10 time units ([`CYCLE`]), and cycle `n` starts at time
//! `10 * n` with the active clock level, the new inputs and flip-flop state.
//! At `10 * n + 5` the clock returns to its idle level. The properties
//! sample the settled values at that time, including the values of ordinary
//! latches after both phases. A netlist without a
//! clock port, a combinational one sampled on a clock external to the
//! module, has one time in a cycle.
//!
//! # What is `x`
//!
//! A net bit that nothing drives is `x`, and nets derived from it follow
//! three-valued logic at each timestamp, as in [`crate::seq::trace`]. No
//! property of a witness reads an `x`: [`super::check`] diagnoses a property
//! that reads a bit nothing drives.
//!
//! # The replay is checked
//!
//! The selected assertion and all assumptions are bound to the netlist and
//! sampling clock using the same rules as [`super::check`]. The evaluator
//! checks their sampled nets: for an item written in a module below the top
//! module, the nets of that module as its instance holds them, read from the
//! file under their paths. The selected attempt must fail at the reported
//! cycle, with no earlier failure of the assertion and no assumption failure
//! through that cycle. A discrepancy gives [`Error::Replay`]. Only bits read
//! by these properties must be known. Other bits may appear as `x` in the file.
//!
//! # Errors
//!
//! A result that is not `Violated` is [`Error::NoWitness`]. A witness cut
//! at [`Limits::cycles`] does not reach its cycle, and one cut at
//! [`Limits::registers`] names not every register that starts free: they are
//! [`Error::Truncated`] and [`Error::InitialTruncated`], which name the
//! limit to raise. The search is the same at any limit, so a second
//! [`super::check`] with the limit raised gives a full witness. A witness
//! not shaped as the results of [`super::check`] are, a netlist the options
//! cannot unroll, and a name the witness gives that the netlist lacks are
//! errors too.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::seq::{Polarity, Reset};
//! use formal_lec::sva::bounded::{check, trace, Assertion, Options, Report};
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
//! let design = Design::parse(
//!     "module m (input clk, input rst_n, input d, output q);
//!     DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q));
//! endmodule",
//! )
//! .unwrap();
//! let netlist = Netlist { design: &design, library: &library, top: None };
//! // Held low for one cycle, the reset clears the register in cycle 0, and
//! // the attempt of that cycle is vacuous. In cycle 1 the port is free, and
//! // the register still shows 0: the attempt of cycle 1 can fail there.
//! let items = parse("assert property (@(posedge clk) rst_n |-> q);").unwrap();
//! let options = Options {
//!     depth: 3,
//!     reset: Some(Reset { input: "rst_n", polarity: Polarity::ActiveLow, cycles: 1 }),
//!     ..Options::default()
//! };
//! let report = check(&netlist, &items, &options);
//! let Report::Checked { results, .. } = &report else {
//!     panic!("expected results: {report:?}");
//! };
//! assert!(matches!(
//!     results[0],
//!     Assertion::Violated { cycle: 1, start: 1, .. }
//! ));
//! let file = trace::vcd(&netlist, &items, &options, &results[0]).unwrap();
//! let lines: Vec<&str> = file.lines().collect();
//! // One scope, named as the module: its nets in declaration order, then
//! // its register. Cycle 0 starts at time 0, and its second time, where the
//! // clock is idle, is 5.
//! assert_eq!(
//!     lines[1..8],
//!     [
//!         "$timescale 1 ns $end",
//!         "$scope module m $end",
//!         "$var wire 1 ! clk $end",
//!         "$var wire 1 \" rst_n $end",
//!         "$var wire 1 % d $end",
//!         "$var wire 1 & q $end",
//!         "$var reg 1 ' r $end",
//!     ]
//! );
//! // The trace runs from the first cycle to the failing one: cycle 1
//! // starts at time 10, and each cycle has a second time where the clock
//! // is idle.
//! assert_eq!(
//!     lines
//!         .iter()
//!         .filter(|line| line.starts_with('#'))
//!         .copied()
//!         .collect::<Vec<_>>(),
//!     ["#0", "#5", "#10", "#15"]
//! );
//! // A result that carries no witness is refused: the register is 0 in
//! // every cycle in which the reset is asserted.
//! let items = parse("assert property (@(posedge clk) !rst_n |-> q == 1'b0);").unwrap();
//! let report = check(&netlist, &items, &options);
//! let Report::Checked { results, .. } = &report else {
//!     panic!("expected results: {report:?}");
//! };
//! assert!(matches!(results[0], Assertion::BoundedPass { .. }));
//! assert_eq!(
//!     trace::vcd(&netlist, &items, &options, &results[0]),
//!     Err(trace::Error::NoWitness)
//! );
//! ```

use std::collections::BTreeMap;
use std::fmt;

use super::{bind, declared_clock, identified, shared_clock, Assertion, Cover, Options};
use crate::aig::{Aig, Lit};
use crate::frontend::verilog::{Bit, Expansion, Module, Net, Signal};
use crate::lec::{Diagnostic, Netlist, Side};
use crate::seq::safety::{Frame, Unrolling};
use crate::seq::trace::{bits, value, Nets, Variables, CYCLE};
use crate::seq::{InitialState, Polarity, Reset};
use crate::sva::{induction, Directive, Item, SvaError, Trace, Verdict};
use crate::vcd::{Value, Writer};

/// Why a witness is not written as a trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The result is not a `Violated` or `Reached` one and carries no witness.
    NoWitness,
    /// The witness lists `listed` of the `needed` cycles up to the failure.
    /// It was cut at `limit`, the `cycles` limit of the options, which has
    /// to be `needed` or more for the trace.
    Truncated {
        /// The limit the witness was cut at.
        limit: usize,
        /// How many cycles the witness lists.
        listed: usize,
        /// How many cycles it takes, from the first to the failing one.
        needed: usize,
    },
    /// The witness gives `listed` of the `needed` registers that start
    /// free. It was cut at `limit`, the `registers` limit of the options,
    /// which has to be `needed` or more for the trace.
    InitialTruncated {
        /// The limit the witness was cut at.
        limit: usize,
        /// How many registers the witness gives.
        listed: usize,
        /// How many registers start free.
        needed: usize,
    },
    /// The witness lists `listed` cycles from the first, and a failure at
    /// cycle `cycle` needs `cycle + 1`.
    Cycles {
        /// How many cycles the witness lists.
        listed: usize,
        /// The cycle the result names.
        cycle: usize,
    },
    /// The result names `property`, and that index identifies no assertion,
    /// or no cover for a cover result.
    Item {
        /// The index in the items.
        property: usize,
    },
    /// The witness gives no value for `name`: an input of cycle `cycle`, or,
    /// when `cycle` is `None`, a register that starts free.
    Missing {
        /// The cycle of the input, and `None` for the value in cycle 0 of a
        /// register.
        cycle: Option<usize>,
        /// The input port or the register.
        name: String,
    },
    /// The witness gives `name` the value `value`, which is not a sized
    /// binary constant of the `width` bits of that port or register.
    Value {
        /// The input port or the register.
        name: String,
        /// The value as the witness gives it.
        value: String,
        /// The width of the port or register.
        width: usize,
    },
    /// In cycle `cycle`, one of the cycles the options hold the reset, the
    /// witness gives the reset input `name` its idle level.
    Reset {
        /// The cycle.
        cycle: usize,
        /// The reset input port.
        name: String,
    },
    /// The netlist cannot be unrolled, or the selected assertion or an
    /// assumption cannot be bound, as [`super::check`] would report.
    /// Diagnostics are sorted, deduplicated and subject to the diagnostic limit.
    Unknown {
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
    },
    /// The witness replays, but the properties are not judged on it as the
    /// result says.
    Replay(Replay),
    /// A property cannot be judged on the replayed trace.
    Evaluate(SvaError),
    /// The conflicts of [`Options::budget`] ran out while the netlist was
    /// lowered for the replay.
    Stopped,
    /// The file cannot be written.
    Format(crate::vcd::Error),
}

impl From<crate::vcd::Error> for Error {
    fn from(error: crate::vcd::Error) -> Self {
        Self::Format(error)
    }
}

/// How a replay contradicts its result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Replay {
    /// A bit read by a bound property is unknown in the VCD sample.
    UnknownSample {
        /// Name of the sampled net.
        net: String,
        /// Cycle of the unknown value.
        cycle: usize,
    },
    /// The attempt of the cover that starts at `start` does not succeed
    /// within the witness.
    Unreached {
        /// The start of the attempt the result names.
        start: usize,
        /// The cycle the result names.
        cycle: usize,
    },
    /// The attempt of the cover that starts at `start` already succeeds
    /// before the reported cycle.
    ReachedEarlier {
        /// The start of that attempt.
        start: usize,
        /// The reported cycle.
        cycle: usize,
    },
    /// The attempt that starts at `start` does not fail at `cycle`.
    Attempt {
        /// The start of the attempt the result names.
        start: usize,
        /// The cycle the result names.
        cycle: usize,
    },
    /// The attempt of the assertion that starts at `start` fails at `tick`,
    /// before the reported cycle.
    Earlier {
        /// The start of that attempt.
        start: usize,
        /// The tick at which it fails.
        tick: usize,
    },
    /// The attempt of the assumption at `property` that starts at `start`
    /// fails at `tick`, within the witness.
    Assumption {
        /// The index of the assumption in the items.
        property: usize,
        /// The start of that attempt.
        start: usize,
        /// The tick at which it fails.
        tick: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stopped => write!(f, "the conflict limit stopped the replay"),
            Self::NoWitness => write!(
                f,
                "the result carries no witness: only a `violated` or `reached` result does"
            ),
            Self::Truncated {
                limit,
                listed,
                needed,
            } => write!(
                f,
                "the witness lists {listed} of the {needed} cycles up to the failure in cycle \
                 {}: it was cut at {limit}, the limit of `Limits::cycles`, which has to be \
                 {needed} or more for a trace",
                needed - 1
            ),
            Self::InitialTruncated {
                limit,
                listed,
                needed,
            } => write!(
                f,
                "the witness gives {listed} of the {needed} registers that start free: it was \
                 cut at {limit}, the limit of `Limits::registers`, which has to be {needed} or \
                 more for a trace"
            ),
            Self::Cycles { listed, cycle } => write!(
                f,
                "the witness lists {listed} cycles from the first, and a failure in cycle \
                 {cycle} needs {}",
                *cycle as u128 + 1
            ),
            Self::Item { property } => {
                write!(
                    f,
                    "the result names property {property}, which does not identify an item of \
                     its kind"
                )
            }
            Self::Missing { cycle: None, name } => {
                write!(
                    f,
                    "the witness gives no value for `{name}`, a register that starts free"
                )
            }
            Self::Missing {
                cycle: Some(cycle),
                name,
            } => {
                write!(
                    f,
                    "the witness gives no value for the input `{name}` in cycle {cycle}"
                )
            }
            Self::Value { name, value, width } => write!(
                f,
                "`{value}` is not a sized binary constant of the {width} bits of `{name}`"
            ),
            Self::Reset { cycle, name } => write!(
                f,
                "the options hold the reset in cycle {cycle}, and the witness gives `{name}` its \
                 idle level there"
            ),
            Self::Unknown {
                total, diagnostics, ..
            } => {
                write!(
                    f,
                    "the netlist or properties could not be bound, with {total} \
                     diagnostics"
                )?;
                if let Some(first) = diagnostics.first() {
                    write!(f, "; the first is about `{}`: {}", first.name, first.detail)?;
                }
                Ok(())
            }
            Self::Replay(replay) => {
                write!(f, "the witness does not replay to the result: {replay}")
            }
            Self::Evaluate(error) => {
                write!(f, "a property cannot be judged on the trace: {error}")
            }
            Self::Format(error) => write!(f, "the file cannot be written: {error}"),
        }
    }
}

impl fmt::Display for Replay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownSample { net, cycle } => {
                write!(f, "a sampled bit of `{net}` is unknown in cycle {cycle}")
            }
            Self::Unreached { start, cycle } => write!(
                f,
                "the attempt that starts at cycle {start} does not succeed by cycle {cycle}"
            ),
            Self::ReachedEarlier { start, cycle } => write!(
                f,
                "the attempt that starts at cycle {start} succeeds before cycle {cycle}"
            ),
            Self::Attempt { start, cycle } => write!(
                f,
                "the attempt that starts at cycle {start} does not fail in cycle {cycle}"
            ),
            Self::Earlier { start, tick } => write!(
                f,
                "the attempt that starts at cycle {start} fails in cycle {tick}, before the \
                 reported cycle"
            ),
            Self::Assumption {
                property,
                start,
                tick,
            } => write!(
                f,
                "the attempt of the assumption at index {property} that starts at cycle {start} \
                 fails in cycle {tick}"
            ),
        }
    }
}

impl std::error::Error for Error {}

/// The trace of the witness of `violated`, a `Violated` result of
/// [`super::check`] on `netlist`, `items` and `options`, as a VCD file. See
/// the module documentation for what the file holds.
pub fn vcd(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &Options<'_>,
    violated: &Assertion,
) -> Result<String, Error> {
    let Assertion::Violated {
        cycle,
        property,
        start,
        initial,
        initial_truncated,
        cycles,
        truncated,
        ..
    } = violated
    else {
        return Err(Error::NoWitness);
    };
    let claim = Claim {
        directive: Directive::Assert,
        cycle: *cycle,
        property: *property,
        start: *start,
        initial,
        initial_truncated: *initial_truncated,
        cycles,
        truncated: *truncated,
    };
    replay(netlist, items, options, &claim, <[Item]>::first)
}

/// Replay a violation from [`induction::check`] with the same participating
/// assertions and assumptions that supplied the induction clock.
pub fn induction_vcd(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &induction::Options<'_>,
    violated: &induction::Assertion,
) -> Result<String, Error> {
    let induction::Assertion::Violated {
        cycle,
        property,
        start,
        initial,
        initial_truncated,
        cycles,
        truncated,
        ..
    } = violated
    else {
        return Err(Error::NoWitness);
    };
    let claim = Claim {
        directive: Directive::Assert,
        cycle: *cycle,
        property: *property,
        start: *start,
        initial,
        initial_truncated: *initial_truncated,
        cycles,
        truncated: *truncated,
    };
    let bounded = Options {
        reset: options.reset,
        limits: options.limits,
        depth: *cycle,
        ..Options::default()
    };
    replay(netlist, items, &bounded, &claim, induction::clock_item)
}

/// The trace of the witness of `reached`, a `Reached` result of
/// [`super::check`] on `netlist`, `items` and `options`, as a VCD file up to
/// the cycle of the hit.
pub fn cover_vcd(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &Options<'_>,
    reached: &Cover,
) -> Result<String, Error> {
    let Cover::Reached {
        cycle,
        property,
        start,
        initial,
        initial_truncated,
        cycles,
        truncated,
        ..
    } = reached
    else {
        return Err(Error::NoWitness);
    };
    let claim = Claim {
        directive: Directive::Cover,
        cycle: *cycle,
        property: *property,
        start: *start,
        initial,
        initial_truncated: *initial_truncated,
        cycles,
        truncated: *truncated,
    };
    replay(netlist, items, options, &claim, <[Item]>::first)
}

/// What a result with a witness says.
struct Claim<'a> {
    /// `Assert` for a failure, and `Cover` for a hit.
    directive: Directive,
    cycle: usize,
    property: usize,
    start: usize,
    initial: &'a InitialState,
    initial_truncated: bool,
    cycles: &'a [BTreeMap<String, String>],
    truncated: bool,
}

fn replay(
    netlist: &Netlist<'_>,
    items: &[Item],
    options: &Options<'_>,
    claim: &Claim<'_>,
    clock_item: fn(&[Item]) -> Option<&Item>,
) -> Result<String, Error> {
    let Claim {
        directive,
        cycle,
        ref property,
        start,
        initial,
        ref initial_truncated,
        cycles,
        ref truncated,
    } = *claim;
    // A result read back from JSON names any cycle it likes: one whose
    // length does not exist is refused like one the witness does not reach.
    let Some(needed) = cycle.checked_add(1) else {
        return Err(Error::Cycles {
            listed: cycles.len(),
            cycle,
        });
    };
    if *truncated {
        return Err(Error::Truncated {
            limit: options.limits.cycles,
            listed: cycles.len(),
            needed,
        });
    }
    if cycles.len() != needed {
        return Err(Error::Cycles {
            listed: cycles.len(),
            cycle,
        });
    }

    items
        .get(*property)
        .filter(|item| item.directive == directive)
        .ok_or(Error::Item {
            property: *property,
        })?;
    let mut diagnostics = Vec::new();
    let items = &*match super::super::inline::rebind(netlist, items) {
        Ok(items) => items,
        Err(missing) => {
            return Err(unknown(
                super::unbound(missing, items),
                options.limits.diagnostics,
            ))
        }
    };
    let item = &items[*property];
    let first = clock_item(items);
    let resolve = |module: &Module| declared_clock(module, first);
    // Lowering may ask the solver about controls, on the run's budget.
    let budget = options.budget.cloned().unwrap_or_default();
    let stopped = budget.stopped_queries();
    let unrolling = Unrolling::build(
        netlist,
        options.reset,
        &[],
        Some(&resolve),
        &budget,
        &mut diagnostics,
    );
    if budget.stopped_queries() != stopped {
        return Err(Error::Stopped);
    }
    let Some(mut unrolling) = unrolling else {
        return Err(unknown(diagnostics, options.limits.diagnostics));
    };
    // The netlist with its hierarchy expanded, whose nets the trace names.
    let module = unrolling.module();
    let module: &Module = &module;
    let (clock, port) = shared_clock(&unrolling, first);
    let (name, falling) = clock
        .as_ref()
        .expect("the witness names a participating item");
    let clock = (name.as_str(), *falling);
    let mut watched = vec![None; module.bit_count() as usize];
    for (index, candidate) in items.iter().enumerate() {
        if index == *property || candidate.directive == Directive::Assume {
            if let Err(found) = bind(module, &mut unrolling, &mut watched, candidate, clock, port) {
                diagnostics.extend(identified(found, items, index));
            }
        }
    }
    if !diagnostics.is_empty() {
        return Err(unknown(diagnostics, options.limits.diagnostics));
    }
    let free = unrolling.initial().to_vec();
    if *initial_truncated {
        let registers = free.iter().filter(|lit| lit.is_some()).count();
        return Err(Error::InitialTruncated {
            limit: options.limits.registers,
            listed: initial.len(),
            needed: registers,
        });
    }
    let witness = Witness::read(&unrolling, options.reset, initial, cycles)?;

    let nets = Nets::new(
        netlist,
        Side::Gold,
        unrolling.inputs().iter().copied(),
        unrolling.clock_port(),
        unrolling.gates(),
        &[],
        &mut diagnostics,
    );
    let nets = match (nets, diagnostics.is_empty()) {
        (Some(nets), true) => nets,
        _ => return Err(unknown(diagnostics, options.limits.diagnostics)),
    };

    let mut writer = Writer::new();
    let variables = Variables::declare(&mut writer, module.name(), module, unrolling.registers())?;
    let mut dump = writer.end_definitions()?;

    // The clock port of the netlist, which no property reads as data, at
    // its active level.
    let clock = unrolling.clock().map(|(_, falling)| !falling);
    let mut assignment = Vec::new();
    // The settled pre-edge nets of each cycle, as the properties read them.
    let mut sampled = Vec::with_capacity(needed);
    // The latches of the clock gates at the edge that starts the cycle:
    // those of the cycle before, whose value no witness gives before the
    // first cycle.
    let mut before: Vec<Value> = Vec::new();
    for (at, inputs) in witness.inputs.iter().enumerate() {
        let (aig, frame) = lower(&mut unrolling, at, &free, &witness, &mut assignment);
        let values = aig.evaluate(|lit| assignment[lit.node_id()]);
        let states = frame
            .active
            .as_deref()
            .unwrap_or(&frame.state)
            .iter()
            .map(|lit| lit.eval(&values));
        let sample = nets.evaluate(inputs, clock, states, &before, &[]);
        let begin = CYCLE * at as u64;
        dump.time(begin)?;
        if at == 0 {
            dump.dumpvars()?;
        }
        variables.write(&mut dump, &nets, &sample)?;
        if let Some(active) = clock {
            // Return to the idle level and show the pre-edge sample.
            dump.time(begin + CYCLE / 2)?;
            let states = frame.state.iter().map(|lit| lit.eval(&values));
            // Clock-gate latches show the enable for the upcoming edge.
            let held: Vec<Value> = frame
                .latches
                .iter()
                .map(|lit| Value::from(lit.eval(&values)))
                .collect();
            let idle = nets.evaluate(inputs, Some(!active), states, &held, &[]);
            variables.write(&mut dump, &nets, &idle)?;
            sampled.push(idle);
            before = held;
        } else {
            sampled.push(sample);
        }
    }

    let scope = item.expansion();
    if directive == Directive::Cover {
        let before = sampled_trace(scope, module, &nets, &watched, &sampled[..cycle])?;
        let trace = sampled_trace(scope, module, &nets, &watched, &sampled)?;
        check_cover(item, start, cycle, &trace, &before)?;
    } else {
        let trace = sampled_trace(scope, module, &nets, &watched, &sampled)?;
        check(item, start, cycle, &trace)?;
    }
    // Each assumption on the nets of its own scope, as it names them.
    for (index, assumption) in items
        .iter()
        .enumerate()
        .filter(|(_, item)| item.directive == Directive::Assume)
    {
        let trace = sampled_trace(assumption.expansion(), module, &nets, &watched, &sampled)?;
        let verdicts = assumption
            .property
            .evaluate(&trace)
            .map_err(Error::Evaluate)?;
        if let Some((start, tick)) = first_failure(&verdicts, |tick| tick <= cycle) {
            return Err(Error::Replay(Replay::Assumption {
                property: index,
                start,
                tick,
            }));
        }
    }
    Ok(dump.finish())
}

/// The nets the bound properties of `scope` read, over the cycles of
/// `sampled`: those of the flattened module, or for an item below the top
/// module those of the module of its instance, each reading the signal the
/// flattened module holds for its bits. `lits` gives the literal of each
/// bit of the flattened module in `nets`, and `watched` says which a bound
/// property reads.
fn sampled_trace(
    scope: Option<&Expansion>,
    module: &Module,
    nets: &Nets,
    watched: &[Option<usize>],
    sampled: &[Vec<Value>],
) -> Result<Trace, Error> {
    // The literal of each bit of the flattened module, by bit.
    let mut lits: Vec<Option<Lit>> = vec![None; module.bit_count() as usize];
    for (net, word) in module.nets().iter().zip(&nets.lits) {
        for (bit, &lit) in net.bits().zip(word) {
            lits[bit.index() as usize] = Some(lit);
        }
    }
    let nets: Vec<(&Net, Vec<Signal>)> = match scope {
        None => module
            .nets()
            .iter()
            .map(|net| (net, net.bits().map(Signal::Net).collect()))
            .collect(),
        Some(expansion) => expansion
            .nets
            .iter()
            .map(|net| {
                (
                    net,
                    net.bits()
                        .map(|bit| expansion.bits[bit.index() as usize])
                        .collect(),
                )
            })
            .collect(),
    };
    let read = |bit: Bit| watched[bit.index() as usize].is_some();
    let mut trace = Trace::new(sampled.len());
    for (net, signals) in nets {
        // A net some bound property reads a bit of. A bit joined to a
        // constant has no bit to watch, and is known at every tick.
        if !signals.iter().any(|&signal| match signal {
            Signal::Const(_) => true,
            Signal::Net(bit) => read(bit),
        }) {
            continue;
        }
        let mut column = Vec::with_capacity(sampled.len());
        for (cycle, sample) in sampled.iter().enumerate() {
            let mut word = Vec::with_capacity(signals.len());
            for &signal in &signals {
                word.push(match signal {
                    Signal::Const(value) => value,
                    Signal::Net(bit) => match value(
                        lits[bit.index() as usize]
                            .expect("every net of the flattened module is sampled"),
                        sample,
                    ) {
                        Value::One => true,
                        Value::Zero => false,
                        // Preserve the declared range of a partially read bus.
                        Value::Unknown if !read(bit) => false,
                        Value::Unknown => {
                            return Err(Error::Replay(Replay::UnknownSample {
                                net: net.name().to_owned(),
                                cycle,
                            }))
                        }
                    },
                });
            }
            column.push(word);
        }
        // The reader refuses a net declared twice, so the trace takes each.
        match net.range() {
            Some(range) => trace
                .add_bus_with_signed_bounds(net.name(), (range.msb(), range.lsb()), column)
                .expect("a net is declared once and as wide as it says"),
            None => {
                let bits: Vec<bool> = column.iter().map(|value| value[0]).collect();
                trace
                    .add_bit(net.name(), &bits)
                    .expect("a net is declared once and as wide as it says")
            }
        }
    }
    Ok(trace)
}

/// Whether the attempt of the cover from `start` holds on `trace`, the
/// cycles through `cycle`, and no attempt holds on `before`, those before it.
fn check_cover(
    item: &Item,
    start: usize,
    cycle: usize,
    trace: &Trace,
    before: &Trace,
) -> Result<(), Error> {
    let verdicts = item.property.evaluate(trace).map_err(Error::Evaluate)?;
    if verdicts.get(start) != Some(&Verdict::Holds) {
        return Err(Error::Replay(Replay::Unreached { start, cycle }));
    }
    let earlier = item.property.evaluate(before).map_err(Error::Evaluate)?;
    if let Some(start) = earlier
        .iter()
        .position(|&verdict| verdict == Verdict::Holds)
    {
        return Err(Error::Replay(Replay::ReachedEarlier { start, cycle }));
    }
    Ok(())
}

/// Lowers cycle `at` into the unrolling and gives it the inputs of the
/// witness, and in the first cycle the free initial values. Returns the
/// graph, to evaluate, and the frame.
fn lower<'u>(
    unrolling: &'u mut Unrolling<'_>,
    at: usize,
    free: &[Option<Lit>],
    witness: &Witness,
    assignment: &mut Vec<bool>,
) -> (&'u mut Aig, &'u Frame) {
    let (aig, frames) = unrolling.advance();
    let frame = frames.last().expect("the cycle was lowered");
    assignment.resize(aig.nodes().len(), false);
    if at == 0 {
        for (lit, value) in free.iter().zip(&witness.initial) {
            if let (Some(lit), Some(value)) = (lit, value) {
                assignment[lit.node_id()] = *value;
            }
        }
    }
    for (lits, value) in frame.inputs.iter().zip(&witness.inputs[at]) {
        for (&lit, &bit) in lits.iter().zip(value) {
            // The reset port, while it is held, is a constant.
            if lit.node_id() != 0 {
                assignment[lit.node_id()] = bit != lit.is_complemented();
            }
        }
    }
    (aig, frame)
}

/// Whether the replayed trace is one the result describes: the attempt that
/// starts at `start` of the selected assertion fails at `cycle` and no
/// attempt of it earlier. The assumptions are judged apart, each on the
/// trace of its own scope.
fn check(item: &Item, start: usize, cycle: usize, trace: &Trace) -> Result<(), Error> {
    let verdicts = item.property.evaluate(trace).map_err(Error::Evaluate)?;
    if !matches!(
        verdicts.get(start),
        Some(Verdict::Fails { tick }) if *tick == cycle
    ) {
        return Err(Error::Replay(Replay::Attempt { start, cycle }));
    }
    if let Some((start, tick)) = first_failure(&verdicts, |tick| tick < cycle) {
        return Err(Error::Replay(Replay::Earlier { start, tick }));
    }
    Ok(())
}

/// The first attempt that fails at a tick `within`, with that tick.
fn first_failure(verdicts: &[Verdict], within: impl Fn(usize) -> bool) -> Option<(usize, usize)> {
    verdicts
        .iter()
        .enumerate()
        .find_map(|(start, verdict)| match verdict {
            Verdict::Fails { tick } if within(*tick) => Some((start, *tick)),
            _ => None,
        })
}

/// The witness of the result, as bits.
struct Witness {
    /// Per register: its value in cycle 0 where it starts free.
    initial: Vec<Option<bool>>,
    /// Per cycle, per input port but the clock, its bits, most significant
    /// bit first.
    inputs: Vec<Vec<Vec<bool>>>,
}

impl Witness {
    /// Reads the initial states and the cycles of the witness of a result
    /// that was found on `unrolling`. The reset port has its asserted level
    /// in every cycle the options hold it.
    fn read(
        unrolling: &Unrolling<'_>,
        reset: Option<Reset<'_>>,
        initial: &InitialState,
        cycles: &[BTreeMap<String, String>],
    ) -> Result<Self, Error> {
        let starts = unrolling
            .registers()
            .zip(unrolling.initial())
            .map(|(name, free)| {
                if free.is_none() {
                    return Ok(None);
                }
                let value = initial.get(name).ok_or_else(|| Error::Missing {
                    cycle: None,
                    name: name.to_owned(),
                })?;
                bits(value, 1)
                    .filter(|bits| bits.len() == 1)
                    .map(|bits| bits[0])
                    .ok_or_else(|| Error::Value {
                        name: name.to_owned(),
                        value: value.clone(),
                        width: 1,
                    })
                    .map(Some)
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let ports = unrolling.inputs();
        let inputs = cycles
            .iter()
            .enumerate()
            .map(|(cycle, values)| {
                ports
                    .iter()
                    .map(|net| {
                        let value = values.get(net.name()).ok_or_else(|| Error::Missing {
                            cycle: Some(cycle),
                            name: net.name().to_owned(),
                        })?;
                        bits(value, net.width()).ok_or_else(|| Error::Value {
                            name: net.name().to_owned(),
                            value: value.clone(),
                            width: net.width(),
                        })
                    })
                    .collect::<Result<Vec<_>, Error>>()
            })
            .collect::<Result<Vec<_>, Error>>()?;
        if let Some(reset) = reset.filter(|reset| reset.cycles > 0) {
            if let Some(port) = ports.iter().position(|net| net.name() == reset.input) {
                let asserted = reset.polarity == Polarity::ActiveHigh;
                for (cycle, values) in inputs.iter().enumerate().take(reset.cycles) {
                    if values[port][0] != asserted {
                        return Err(Error::Reset {
                            cycle,
                            name: reset.input.to_owned(),
                        });
                    }
                }
            }
        }
        Ok(Self {
            initial: starts,
            inputs,
        })
    }
}

/// The error of diagnostics the trace found where the result gave none.
fn unknown(mut diagnostics: Vec<Diagnostic>, limit: usize) -> Error {
    // There is one netlist, so no diagnostic is about a side.
    for diagnostic in &mut diagnostics {
        diagnostic.side = None;
    }
    let total = Diagnostic::bound(&mut diagnostics, limit);
    Error::Unknown {
        total,
        truncated: total > diagnostics.len(),
        diagnostics,
    }
}
