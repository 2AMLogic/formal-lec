//! The witness of [`super::check`] as a VCD trace of both netlists.
//!
//! [`vcd`] takes the two netlists, the options of the check and the
//! `NonEquivalent` report it gave, replays the witness of the report on both
//! netlists, and returns a VCD file (IEEE Std 1364-2005, clause 18, by
//! [`crate::vcd`]) of the cycles from the first to the one that differs.
//!
//! # What is in the file
//!
//! One scope per side, `gold` and `gate`. Each holds every named net of its
//! module, in declaration order, as a `wire`: the input ports, the clock, the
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
//! bound. The inputs are the same nets on both sides and carry the same
//! values. The latch of a clock gate is no register and has no `reg`: its
//! output is a net like any other, and shows the enable it holds, as the
//! next section says.
//!
//! # Time
//!
//! One cycle takes 10 time units ([`CYCLE`]), and cycle `n` starts at time
//! `10 * n`. The active clock edge is at the start of the cycle: a register
//! takes there the value it shows in the cycle, and the inputs of the cycle
//! appear there too. The outputs of the cycle are what the file shows from
//! `10 * n` on, so the difference of cycle `c` is at time `10 * c`. At
//! `10 * n + 5` the clock returns to its idle level, and the nets derived from
//! it, the output of a clock inverter for example, take their other value
//! there. For a design clocked on the rising edge the clock is high from
//! `10 * n` to `10 * n + 5` and low until `10 * n + 10`; for one clocked on
//! the falling edge, the other way round. A pair without a clock port has no
//! second time in a cycle. The unit of the time scale names no physical time:
//! the checker models no delay.
//!
//! The latch of a clock gate (§Clock gates of [`super`]) is transparent while
//! the clock is idle, and holds the enable of cycle `n` when the clock is
//! active in cycle `n + 1`. Its output shows the enable of the cycle before
//! at `10 * n`, the enable of the cycle at `10 * n + 5`, and the gated clock
//! is the clock and that value: it rises at `10 * n` exactly when the
//! register loads. No witness says what a latch held before the first cycle,
//! so its output, and the gated clock derived from it, are `x` at time 0.
//!
//! # What is `x`
//!
//! A net bit that nothing drives is `x`. Nets derived from it follow
//! three-valued logic at each timestamp. For example, `x & en` is `0`
//! when `en` is low and `x` when it is high. The checker withholds a
//! verdict if a compared output or register reads an undriven bit.
//! When the clock is a bit of a bus, only that bit carries the clock
//! waveform. The other bits are `x` because the witness omits the clock port.
//! A combinational loop that no compared function cuts is not `x`: the
//! checker reports a loop, and [`Error::Unknown`] carries that diagnostic.
//!
//! # Errors
//!
//! The replay is checked against the report before the file is returned: the
//! outputs agree in every cycle before the reported one, and in it the
//! reported output has the reported values. Otherwise no file is given, but
//! [`Error::Replay`]. A witness cut at [`Limits::cycles`] does not reach its
//! cycle, and is [`Error::Truncated`], which names the limit to raise. A
//! witness not shaped as the reports of [`super::check`] are, a pair the
//! options cannot unroll, and a name the report gives that the netlists lack
//! are errors too.
//!
//! ```
//! use formal_lec::frontend::liberty::Library;
//! use formal_lec::frontend::verilog::Design;
//! use formal_lec::lec::Netlist;
//! use formal_lec::seq::{self, Limits, Options, Report, trace};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( INV ) {
//!             pin ( A ) { direction : input; }
//!             pin ( Y ) { direction : output; function : "!A"; }
//!         }
//!         cell ( DFF ) {
//!             ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; }
//!             pin ( D ) { direction : input; }
//!             pin ( CK ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! // Without a reset both registers start free, and the two sides part at
//! // once: the reference keeps `d`, the netlist under test its complement.
//! let gold = Design::parse("module m (input clk, input d, output q);
//!     DFF r (.D(d), .CK(clk), .Q(q));
//! endmodule")
//! .unwrap();
//! let gate = Design::parse("module m (input clk, input d, output q);
//!     wire n, qn;
//!     INV i (.A(d), .Y(n));
//!     DFF r (.D(n), .CK(clk), .Q(qn));
//!     INV o (.A(qn), .Y(q));
//! endmodule")
//! .unwrap();
//! let side = |design| Netlist { design, library: &library, top: None };
//! let (gold, gate) = (side(&gold), side(&gate));
//! let options = Options { depth: 4, ..Options::default() };
//! let report = seq::check(&gold, &gate, &options);
//! assert!(matches!(&report, Report::NonEquivalent { cycle: 0, output, .. } if output == "q"));
//! let file = trace::vcd(&gold, &gate, &options, &report).unwrap();
//! let lines: Vec<&str> = file.lines().collect();
//! // One scope per side: its nets in declaration order, the clock first,
//! // then its registers. Cycle 0 starts at time 0, and its second time,
//! // where the clock is idle, is 5.
//! assert_eq!(
//!     lines[1..5],
//!     [
//!         "$timescale 1 ns $end",
//!         "$scope module gold $end",
//!         "$var wire 1 ! clk $end",
//!         "$var wire 1 \" d $end",
//!     ]
//! );
//! assert!(lines.contains(&"$var reg 1 & r $end"));
//! assert!(lines.contains(&"$scope module gate $end"));
//! assert_eq!(
//!     lines.iter().filter(|line| line.starts_with('#')).copied().collect::<Vec<_>>(),
//!     ["#0", "#5"]
//! );
//! // A witness cut before the cycle it names is refused, and the error
//! // names the limit to raise.
//! let cut = Options {
//!     limits: Limits { cycles: 0, ..Limits::default() },
//!     ..options
//! };
//! let report = seq::check(&gold, &gate, &cut);
//! assert_eq!(
//!     trace::vcd(&gold, &gate, &cut, &report),
//!     Err(trace::Error::Truncated { limit: 0, listed: 0, needed: 1 })
//! );
//! ```
//!
//! [`Limits::cycles`]: super::Limits::cycles
//! [`super`]: crate::seq

use std::collections::BTreeMap;
use std::fmt;

use super::{InitialState, Options, Polarity, Product, Report, Start};
use crate::aig::{Aig, Lit, Node};
use crate::frontend::liberty::Sequential;
use crate::frontend::verilog::{Bit, Module, Net};
use crate::lec::{self, Diagnostic, Lowering, Netlist, Side};
use crate::vcd::{reference, Dump, Type, Value, Variable, Writer};

/// The time units one cycle of a trace takes. Cycle `n` starts at time
/// `CYCLE * n`, and the clock returns to its idle level at `CYCLE * n +
/// CYCLE / 2`.
pub const CYCLE: u64 = 10;

/// Why a witness is not written as a trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The report is not a `NonEquivalent` one and carries no witness.
    NoWitness,
    /// The netlists cannot be unrolled under the options, as [`super::check`]
    /// would report. The diagnostics are sorted, without repeats and cut at
    /// the diagnostics limit of the options.
    Unknown {
        /// The number of diagnostics found.
        total: usize,
        /// Whether `diagnostics` leaves out some of them.
        truncated: bool,
        /// The first diagnostics in sorted order.
        diagnostics: Vec<Diagnostic>,
    },
    /// The witness lists `listed` of the `needed` cycles up to its
    /// difference. It was cut at `limit`, the `cycles` limit of the options,
    /// which has to be `needed` or more for the trace.
    Truncated {
        /// The limit the witness was cut at.
        limit: usize,
        /// How many cycles the witness lists.
        listed: usize,
        /// How many cycles it takes, from the first to the one that differs.
        needed: usize,
    },
    /// The witness lists `listed` cycles from the first, and a difference at
    /// cycle `cycle` needs `cycle + 1`.
    Cycles {
        /// How many cycles the witness lists.
        listed: usize,
        /// The cycle the report names.
        cycle: usize,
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
    /// binary constant of the `width` bits of that port or register. The
    /// name is an input port, a register that starts free, or the output
    /// that differs.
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
    /// The report names `name` as the output that differs, and it is not an
    /// output port of both netlists.
    Output {
        /// The name as the report gives it.
        name: String,
    },
    /// The witness replays, but not to the difference the report names.
    Replay(Replay),
    /// The conflicts of [`Options::budget`] ran out while the netlists were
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

/// How a replay contradicts its report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Replay {
    /// `output` differs in cycle `cycle`, with these values, and the report
    /// names another cycle, an output after it in port order, or other
    /// values.
    Differs {
        /// The cycle of the difference.
        cycle: usize,
        /// The output port, in the reference netlist.
        output: String,
        /// Its value in the reference netlist.
        gold: String,
        /// Its value in the netlist under test.
        gate: String,
    },
    /// In the reported cycle, the reported output has these values, not the
    /// reported ones.
    Values {
        /// The value in the reference netlist.
        gold: String,
        /// The value in the netlist under test.
        gate: String,
    },
    /// No output differs in any cycle up to the reported one.
    Agrees,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stopped => write!(f, "the conflict limit stopped the replay"),
            Self::NoWitness => {
                write!(
                    f,
                    "the report carries no witness: only a non_equivalent report does"
                )
            }
            Self::Unknown {
                total, diagnostics, ..
            } => {
                write!(f, "the two netlists cannot be unrolled under the options, which leaves {total} diagnostics")?;
                if let Some(first) = diagnostics.first() {
                    write!(f, "; the first is about `{}`: {}", first.name, first.detail)?;
                }
                Ok(())
            }
            Self::Truncated {
                limit,
                listed,
                needed,
            } => write!(
                f,
                "the witness lists {listed} of the {needed} cycles up to the difference in cycle \
                 {}: it was cut at {limit}, the limit of `Limits::cycles`, which has to be \
                 {needed} or more for a trace",
                needed - 1
            ),
            Self::Cycles { listed, cycle } => write!(
                f,
                "the witness lists {listed} cycles from the first, and a difference in cycle \
                 {cycle} needs {}",
                *cycle as u128 + 1
            ),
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
            Self::Output { name } => write!(
                f,
                "`{name}` is not an output port of both netlists, and cannot be the output that \
                 differs"
            ),
            Self::Replay(replay) => write!(
                f,
                "the witness does not replay to the difference of the report: {replay}"
            ),
            Self::Format(error) => write!(f, "the file cannot be written: {error}"),
        }
    }
}

impl fmt::Display for Replay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Differs {
                cycle,
                output,
                gold,
                gate,
            } => write!(
                f,
                "`{output}` differs in cycle {cycle}, as {gold} and {gate}, and not as the \
                 report says"
            ),
            Self::Values { gold, gate } => write!(
                f,
                "in the reported cycle the reported output is {gold} and {gate}, not the reported \
                 values"
            ),
            Self::Agrees => write!(f, "no output differs in any cycle up to the reported one"),
        }
    }
}

impl std::error::Error for Error {}

/// The trace of the witness of `report`, as a VCD file. See the module
/// documentation for what the file holds.
pub fn vcd(
    gold: &Netlist<'_>,
    gate: &Netlist<'_>,
    options: &Options<'_>,
    report: &Report,
) -> Result<String, Error> {
    let Report::NonEquivalent {
        cycle,
        output,
        gold: gold_value,
        gate: gate_value,
        initial_gold,
        initial_gate,
        cycles,
        black_boxes: reported_boxes,
        truncated,
        ..
    } = report
    else {
        return Err(Error::NoWitness);
    };
    let cycle = *cycle;
    // A report read back from JSON names any cycle it likes: one whose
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

    let mut diagnostics = Vec::new();
    // Lowering may ask the solver about controls, on the run's budget.
    let budget = options.budget.cloned().unwrap_or_default();
    let stopped = budget.stopped_queries();
    let product = Product::build(
        gold,
        gate,
        options,
        Start::FromReset,
        &budget,
        &mut diagnostics,
    );
    if budget.stopped_queries() != stopped {
        return Err(Error::Stopped);
    }
    let Some(product) = product else {
        return Err(unknown(diagnostics, options.limits.diagnostics));
    };
    let index = (0..product.compared_len())
        .find(|&index| product.compared(index).0 == *output)
        .ok_or_else(|| Error::Output {
            name: output.to_owned(),
        })?;
    let width = product.compared(index).1;
    for value in [gold_value, gate_value] {
        if bits(value, width).is_none() {
            return Err(Error::Value {
                name: output.to_owned(),
                value: value.to_owned(),
                width,
            });
        }
    }
    let witness = Witness::read(
        &product,
        [initial_gold, initial_gate],
        cycles,
        reported_boxes,
    )?;
    let mut trace = Trace::new(
        product,
        [gold, gate],
        options.black_boxes,
        &witness,
        options.limits.diagnostics,
    )?;
    let expected = Expected {
        cycle,
        index,
        gold: gold_value,
        gate: gate_value,
    };
    for at in 0..needed {
        trace.cycle(at, &witness, &expected)?;
    }
    Ok(trace.dump.finish())
}

/// What the replay must show, from the report.
struct Expected<'a> {
    /// The cycle of the difference.
    cycle: usize,
    /// The reported output, as an index into the matched outputs.
    index: usize,
    /// Its reported value in the reference netlist.
    gold: &'a str,
    /// Its reported value in the netlist under test.
    gate: &'a str,
}

/// The witness of the report, as bits.
struct Witness {
    /// Per side, per register: its value in cycle 0 where it starts free.
    initial: [Vec<Option<bool>>; 2],
    /// Per cycle, per matched input port but the clock, its bits, most
    /// significant first.
    inputs: Vec<Vec<Vec<bool>>>,
    /// Per side, per cycle, per port that side has alone, its bits, most
    /// significant first: the ports the product lists for that side, in
    /// its order.
    solo: [Vec<Vec<Vec<bool>>>; 2],
    /// Per cycle, per black box of the product, in its order: the bits of
    /// its output pins, most significant first over the pins in name order.
    black_boxes: Vec<Vec<Vec<bool>>>,
}

impl Witness {
    /// Reads the initial states and the cycles of the witness of a report
    /// that was found on `product`, with the black box outputs `black_boxes`
    /// gives per cycle. The reset port has its asserted level in every cycle
    /// the options hold it.
    fn read(
        product: &Product<'_>,
        initial: [&InitialState; 2],
        cycles: &[BTreeMap<String, String>],
        black_boxes: &[BTreeMap<String, String>],
    ) -> Result<Self, Error> {
        let mut starts = [Vec::new(), Vec::new()];
        for side in 0..2 {
            for (index, register) in product.systems[side].registers.iter().enumerate() {
                let value = match product.initial[side][index] {
                    None => None,
                    Some(_) => {
                        let value =
                            initial[side]
                                .get(&register.name)
                                .ok_or_else(|| Error::Missing {
                                    cycle: None,
                                    name: register.name.clone(),
                                })?;
                        Some(
                            bits(value, 1).ok_or_else(|| Error::Value {
                                name: register.name.clone(),
                                value: value.clone(),
                                width: 1,
                            })?[0],
                        )
                    }
                };
                starts[side].push(value);
            }
        }
        // The value of the port `net` of cycle `cycle` under `name`.
        let port = |cycle: usize, values: &BTreeMap<String, String>, name: String, net: &Net| {
            let value = values.get(&name).ok_or_else(|| Error::Missing {
                cycle: Some(cycle),
                name: name.clone(),
            })?;
            bits(value, net.width()).ok_or_else(|| Error::Value {
                name,
                value: value.clone(),
                width: net.width(),
            })
        };
        let inputs = cycles
            .iter()
            .enumerate()
            .map(|(cycle, values)| {
                product
                    .inputs
                    .iter()
                    .map(|(net, _)| port(cycle, values, net.name().to_owned(), net))
                    .collect::<Result<Vec<_>, Error>>()
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let solo = std::array::from_fn(|side| {
            cycles
                .iter()
                .enumerate()
                .map(|(cycle, values)| {
                    super::solos(&product.solo, side)
                        .map(|solo| {
                            port(
                                cycle,
                                values,
                                lec::solo_name(solo.side, solo.net.name()),
                                solo.net,
                            )
                        })
                        .collect::<Result<Vec<_>, Error>>()
                })
                .collect::<Result<Vec<_>, Error>>()
        });
        let solo = match solo {
            [gold, gate] => [gold?, gate?],
        };
        let black_boxes = black_boxes
            .iter()
            .take(cycles.len())
            .enumerate()
            .map(|(cycle, values)| {
                product
                    .black_boxes
                    .iter()
                    .map(|black_box| {
                        let mut word = Vec::new();
                        for &(pin, width) in &black_box.outputs {
                            let name = format!("{}.{pin}", black_box.name);
                            let value = values.get(&name).ok_or_else(|| Error::Missing {
                                cycle: Some(cycle),
                                name: name.clone(),
                            })?;
                            word.extend(bits(value, width).ok_or_else(|| Error::Value {
                                name,
                                value: value.clone(),
                                width,
                            })?);
                        }
                        Ok(word)
                    })
                    .collect::<Result<Vec<_>, Error>>()
            })
            .collect::<Result<Vec<_>, Error>>()?;
        if let Some((port, polarity, held)) = product.reset {
            let asserted = polarity == Polarity::ActiveHigh;
            for (cycle, values) in inputs.iter().enumerate().take(held) {
                if values[port][0] != asserted {
                    return Err(Error::Reset {
                        cycle,
                        name: product.inputs[port].0.name().to_owned(),
                    });
                }
            }
        }
        Ok(Self {
            initial: starts,
            inputs,
            solo,
            black_boxes,
        })
    }
}

/// The bits of a sized binary constant of exactly `width` bits, most
/// significant first, or `None` when `value` is not one.
pub(crate) fn bits(value: &str, width: usize) -> Option<Vec<bool>> {
    let (size, digits) = value.split_once("'b")?;
    (size.parse::<usize>().ok()? == width
        && digits.len() == width
        && digits.bytes().all(|byte| byte == b'0' || byte == b'1'))
    .then(|| digits.bytes().map(|byte| byte == b'1').collect())
}

/// Both netlists replayed over the witness, written into a VCD file cycle by
/// cycle.
struct Trace<'a> {
    product: Product<'a>,
    /// Per side, the combinational graph for sampling every named net.
    nets: [Nets; 2],
    /// The value of each primary input of the graph, by node, for the cycles
    /// lowered so far.
    assignment: Vec<bool>,
    dump: Dump,
    /// Per side: the variable of each named net of the module, then of each
    /// register.
    variables: [Variables; 2],
}

/// The VCD variables for one module scope.
pub(crate) struct Variables {
    /// One per named net of the module, in declaration order.
    nets: Vec<Variable>,
    /// One per register, in register order.
    registers: Vec<Variable>,
}

impl Variables {
    /// Declares the module's nets in declaration order, then its registers
    /// in the order used by the samples.
    pub(crate) fn declare<'a>(
        writer: &mut Writer,
        scope: &str,
        module: &Module,
        register_names: impl Iterator<Item = &'a str>,
    ) -> Result<Self, crate::vcd::Error> {
        writer.scope(&reference(scope))?;
        let nets = module
            .nets()
            .iter()
            .map(|net| {
                let range = net.range().map(|range| (range.msb(), range.lsb()));
                writer.variable(Type::Wire, &reference(net.name()), range)
            })
            .collect::<Result<_, _>>()?;
        let registers = register_names
            .map(|name| writer.variable(Type::Reg, &reference(name), None))
            .collect::<Result<_, _>>()?;
        writer.upscope()?;
        Ok(Self { nets, registers })
    }

    /// Writes the net and register values from one evaluation of `nets`.
    pub(crate) fn write(
        &self,
        dump: &mut Dump,
        nets: &Nets,
        sample: &[Value],
    ) -> Result<(), crate::vcd::Error> {
        for (variable, lits) in self.nets.iter().zip(&nets.lits) {
            let bits: Vec<Value> = lits.iter().map(|&lit| value(lit, sample)).collect();
            dump.change(*variable, &bits)?;
        }
        for (variable, lit) in self.registers.iter().zip(&nets.registers) {
            dump.change(*variable, &[sample[lit.node_id()]])?;
        }
        Ok(())
    }
}

impl<'a> Trace<'a> {
    /// Prepares the replay of `witness` on both sides and writes the header
    /// of the file.
    fn new(
        product: Product<'a>,
        netlists: [&Netlist<'a>; 2],
        black_boxes: &[&str],
        witness: &Witness,
        diagnostics_limit: usize,
    ) -> Result<Self, Error> {
        let mut diagnostics = Vec::new();
        let mut lower = |index: usize, side| {
            Nets::new(
                netlists[index],
                side,
                super::nets(&product.inputs, index)
                    .chain(super::solos(&product.solo, index).map(|solo| solo.net)),
                product
                    .clock
                    .map(|clock| (clock.port.name(), clock.offset())),
                black_boxes,
                &mut diagnostics,
            )
        };
        let (gold, gate) = (lower(0, Side::Gold), lower(1, Side::Gate));
        let nets = match (gold, gate, diagnostics.is_empty()) {
            (Some(gold), Some(gate), true) => [gold, gate],
            _ => return Err(unknown(diagnostics, diagnostics_limit)),
        };
        let mut assignment = vec![false; product.aig.nodes().len()];
        for side in 0..2 {
            for (index, value) in witness.initial[side].iter().enumerate() {
                if let (Some(lit), Some(value)) = (product.initial[side][index], value) {
                    assignment[lit.node_id()] = *value;
                }
            }
        }

        let mut writer = Writer::new();
        let mut declare = |side: usize, scope| {
            let system = &product.systems[side];
            let names = system
                .registers
                .iter()
                .map(|register| register.name.as_str());
            Variables::declare(&mut writer, scope, &system.lowering.flat, names)
        };
        let variables = [declare(0, "gold")?, declare(1, "gate")?];
        let dump = writer.end_definitions()?;
        Ok(Self {
            product,
            nets,
            assignment,
            dump,
            variables,
        })
    }

    /// Lowers `cycle` into the product, gives it the inputs of the witness,
    /// checks its outputs against `expected`, and writes it: at the active
    /// level of the clock, then at its idle level when there is a clock.
    fn cycle(
        &mut self,
        cycle: usize,
        witness: &Witness,
        expected: &Expected<'_>,
    ) -> Result<(), Error> {
        let mut diagnostics = Vec::new();
        self.product.lower_frame(&mut diagnostics);
        assert!(
            diagnostics.is_empty(),
            "a cycle repeats no diagnostic: {diagnostics:?}"
        );
        self.assignment
            .resize(self.product.aig.nodes().len(), false);
        let frame = self.product.frames.last().expect("the cycle was lowered");
        for (lits, value) in frame.inputs.iter().zip(&witness.inputs[cycle]) {
            for (&lit, &bit) in lits.iter().zip(value) {
                if lit.node_id() != 0 {
                    self.assignment[lit.node_id()] = bit != lit.is_complemented();
                }
            }
        }
        for side in 0..2 {
            for (lits, value) in frame.solo[side].iter().zip(&witness.solo[side][cycle]) {
                for (&lit, &bit) in lits.iter().zip(value) {
                    if lit.node_id() != 0 {
                        self.assignment[lit.node_id()] = bit != lit.is_complemented();
                    }
                }
            }
        }
        // The outputs of the black boxes, as the witness gives them.
        for (word, value) in frame.black_boxes.iter().zip(&witness.black_boxes[cycle]) {
            for (&lit, &bit) in word.iter().zip(value) {
                self.assignment[lit.node_id()] = bit != lit.is_complemented();
            }
        }
        // The clock port of the product, which no function reads as data.
        let clock = self.product.clock.map(|clock| !clock.falling);
        let start = CYCLE * cycle as u64;
        let values = self
            .product
            .aig
            .evaluate(|lit| self.assignment[lit.node_id()]);
        self.check(cycle, &values, expected)
            .map_err(Error::Replay)?;
        let frame = &self.product.frames[cycle];
        let held: [Vec<Lit>; 2] = std::array::from_fn(|side| frame.latches[side].clone());
        let black_boxes: &[Vec<bool>] = &witness.black_boxes[cycle];
        // At the active edge the latch of a clock gate holds the enable of
        // the cycle before, which no witness gives before the first cycle.
        let before: [Vec<Lit>; 2] = match cycle {
            0 => [Vec::new(), Vec::new()],
            _ => std::array::from_fn(|side| self.product.frames[cycle - 1].latches[side].clone()),
        };
        self.dump.time(start)?;
        if cycle == 0 {
            self.dump.dumpvars()?;
        }
        // The ports of each side in the order its graph reads them: the
        // matched ones, then those it has alone.
        let inputs: [Vec<bool>; 2] = std::array::from_fn(|side| {
            witness.inputs[cycle]
                .iter()
                .flatten()
                .chain(witness.solo[side][cycle].iter().flatten())
                .copied()
                .collect()
        });
        self.write(
            [&inputs[0], &inputs[1]],
            clock,
            &values,
            [&before[0], &before[1]],
            black_boxes,
        )?;
        if let Some(active) = clock {
            self.dump.time(start + CYCLE / 2)?;
            // While the clock is idle the latch is transparent and shows
            // the enable of the cycle, which it holds at the next edge.
            self.write(
                [&inputs[0], &inputs[1]],
                Some(!active),
                &values,
                [&held[0], &held[1]],
                black_boxes,
            )?;
        }
        Ok(())
    }

    /// Sample the named nets with this clock level, the register values the
    /// product shows for the cycle, and the latches of the clock gates
    /// showing `held`, per side.
    fn write(
        &mut self,
        inputs: [&[bool]; 2],
        clock: Option<bool>,
        values: &[bool],
        held: [&[Lit]; 2],
        black_boxes: &[Vec<bool>],
    ) -> Result<(), Error> {
        for (side, enables) in held.into_iter().enumerate() {
            let nets = &self.nets[side];
            let variables = &self.variables[side];
            let shown = self.product.systems[side].shown();
            let registers = shown.iter().map(|lit| lit.eval(values));
            let latches: Vec<Value> = enables
                .iter()
                .map(|lit| Value::from(lit.eval(values)))
                .collect();
            let sample = nets.evaluate_slice(
                inputs[side].iter().copied(),
                clock,
                registers,
                &latches,
                black_boxes,
            );
            variables.write(&mut self.dump, nets, &sample)?;
        }
        Ok(())
    }

    /// Whether the outputs of the cycle last lowered agree with `expected`
    /// under `values`.
    fn check(&self, cycle: usize, values: &[bool], expected: &Expected<'_>) -> Result<(), Replay> {
        // Before the reported cycle every compared function is compared; in
        // it, the reported one and those before it in the order of the
        // product: the outputs in port order, then the black box inputs.
        let last = if cycle == expected.cycle {
            expected.index
        } else {
            self.product.compared_len() - 1
        };
        for index in 0..last + 1 {
            let name = self.product.compared(index).0;
            let (gold, gate) = (
                self.product.compared_value(cycle, 0, index, values),
                self.product.compared_value(cycle, 1, index, values),
            );
            if cycle < expected.cycle || index < expected.index {
                if gold != gate {
                    return Err(Replay::Differs {
                        cycle,
                        output: name,
                        gold,
                        gate,
                    });
                }
            } else if gold == gate {
                return Err(Replay::Agrees);
            } else if (gold.as_str(), gate.as_str()) != (expected.gold, expected.gate) {
                return Err(Replay::Values { gold, gate });
            }
        }
        Ok(())
    }
}

/// One combinational graph per side. Its inputs are the witness ports,
/// clock, shown register values, the states of the latches of the clock
/// gates, and an unknown for all undriven bits.
pub(crate) struct Nets {
    aig: Aig,
    /// Matched input ports in witness order, most significant bit first.
    pub(crate) inputs: Vec<Lit>,
    pub(crate) clock: Option<Lit>,
    /// The placeholder of each flip-flop's state, in state element order.
    pub(crate) registers: Vec<Lit>,
    /// The placeholder of each latch's state, in state element order: every
    /// latch of a design that unrolls is the latch of a clock gate.
    pub(crate) latches: Vec<Lit>,
    /// One word per named net in declaration order, most significant bit first.
    pub(crate) lits: Vec<Vec<Lit>>,
    /// Per black box instance, in name order: the placeholder of each of
    /// its output bits, over its output pins in name order.
    pub(crate) black_boxes: Vec<Vec<Lit>>,
}

impl Nets {
    /// Lowers `netlist` over placeholders for the bits of `ports`, in order,
    /// the clock bit `clock` names, a `port` name and the bit's offset from
    /// the port's left bound, each state element and each output bit of the
    /// black boxes `black_boxes` names.
    pub(crate) fn new<'a>(
        netlist: &Netlist<'a>,
        side: Side,
        ports: impl Iterator<Item = &'a Net>,
        clock: Option<(&str, usize)>,
        black_boxes: &[&str],
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let mut lowering = Lowering::new(netlist, side, black_boxes, diagnostics)?;
        let mut aig = Aig::for_ternary_simulation();
        let placeholders = super::placeholders(&mut lowering, &mut aig);
        let port_bit =
            |bit: Bit| placeholders[bit.index() as usize].expect("a port bit has a placeholder");
        let inputs = ports.flat_map(Net::bits).map(port_bit).collect();
        let clock = clock.map(|(name, offset)| {
            let bit = lowering
                .module
                .net(name)
                .and_then(|net| net.bits().nth(offset))
                .expect("the clock bit is in a matched input port");
            port_bit(bit)
        });
        lowering.tie_undriven(aig.new_input());
        for lit in &mut lowering.state_lits {
            *lit = aig.new_input();
        }
        let (mut registers, mut latches) = (Vec::new(), Vec::new());
        for (element, &lit) in lowering.states.iter().zip(&lowering.state_lits) {
            match element.model {
                Sequential::FlipFlop { .. } => registers.push(lit),
                Sequential::Latch { .. } => latches.push(lit),
            }
        }
        let black_boxes = lowering
            .black_box_lits
            .iter_mut()
            .map(|word| {
                word.iter_mut()
                    .map(|lit| {
                        *lit = aig.new_input();
                        *lit
                    })
                    .collect()
            })
            .collect();
        // Every net of the flattened module, those below the compared
        // module included, named by their path.
        let lits = lowering.lower_nets(&mut aig, diagnostics);
        Some(Self {
            aig,
            inputs,
            clock,
            registers,
            latches,
            lits,
            black_boxes,
        })
    }

    /// Evaluate in node order. Undriven inputs keep their initial `x`, and
    /// so does a latch whose state is not given.
    pub(crate) fn evaluate(
        &self,
        inputs: &[Vec<bool>],
        clock: Option<bool>,
        registers: impl Iterator<Item = bool>,
        latches: &[Value],
        black_boxes: &[Vec<bool>],
    ) -> Vec<Value> {
        self.evaluate_slice(
            inputs.iter().flatten().copied(),
            clock,
            registers,
            latches,
            black_boxes,
        )
    }

    /// As [`Nets::evaluate`], over the flat sequence of input bits
    /// `inputs`: those of the witness ports, in order. `black_boxes` gives
    /// the bits of the output pins of each black box, in the order the
    /// placeholders were made.
    pub(crate) fn evaluate_slice(
        &self,
        inputs: impl IntoIterator<Item = bool>,
        clock: Option<bool>,
        registers: impl Iterator<Item = bool>,
        latches: &[Value],
        black_boxes: &[Vec<bool>],
    ) -> Vec<Value> {
        let mut values = vec![Value::Unknown; self.aig.nodes().len()];
        for (lit, bit) in self.inputs.iter().zip(inputs) {
            values[lit.node_id()] = Value::from(bit);
        }
        if let Some((lit, level)) = self.clock.zip(clock) {
            values[lit.node_id()] = Value::from(level);
        }
        for (lit, bit) in self.registers.iter().zip(registers) {
            values[lit.node_id()] = Value::from(bit);
        }
        for (lit, value) in self.latches.iter().zip(latches) {
            values[lit.node_id()] = *value;
        }
        for (word, bits) in self.black_boxes.iter().zip(black_boxes) {
            for (lit, &bit) in word.iter().zip(bits) {
                values[lit.node_id()] = Value::from(bit);
            }
        }
        for (id, &node) in self.aig.nodes().iter().enumerate() {
            values[id] = match node {
                Node::Const0 => Value::Zero,
                Node::Input => continue,
                Node::And(lhs, rhs) => match (value(lhs, &values), value(rhs, &values)) {
                    (Value::Zero, _) | (_, Value::Zero) => Value::Zero,
                    (Value::One, Value::One) => Value::One,
                    _ => Value::Unknown,
                },
            };
        }
        values
    }
}

/// Read a possibly complemented edge of the sampled graph.
pub(crate) fn value(lit: Lit, values: &[Value]) -> Value {
    match (values[lit.node_id()], lit.is_complemented()) {
        (Value::One, true) => Value::Zero,
        (Value::Zero, true) => Value::One,
        (value, _) => value,
    }
}

/// The error of diagnostics the trace found where the report gave none.
fn unknown(mut diagnostics: Vec<Diagnostic>, limit: usize) -> Error {
    let total = Diagnostic::bound(&mut diagnostics, limit);
    Error::Unknown {
        total,
        truncated: total > diagnostics.len(),
        diagnostics,
    }
}
