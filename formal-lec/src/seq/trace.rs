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
//! outputs and the internal wires. Then every register, as a `reg` named as
//! the reports name it: by its instance, or `instance.symbol` when its cell
//! holds several state groups. A bus keeps its declared range, `[3:0]` or
//! `[0:3]`, and is written most significant bit first, which is its left
//! bound. The inputs are the same nets on both sides and carry the same
//! values.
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
//! # What is `x`
//!
//! A net bit that nothing drives is `x`, and so is every net whose value
//! depends on one. The checker reads such a bit as 0 where it withholds a
//! verdict for it, so no output and no register of the file depends on one.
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

use std::collections::BTreeMap;
use std::fmt;

use super::{bound, InitialState, Options, Polarity, Product, Report, Start};
use crate::aig::{Aig, Lit, Node};
use crate::frontend::verilog::Bit;
use crate::lec::{self, Diagnostic, Lowering, Netlist, Side};
use crate::vcd::{Dump, Type, Value, Variable, Writer};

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
                cycle.saturating_add(1)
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
        truncated,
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
    let Some(product) = Product::build(gold, gate, options, Start::FromReset, &mut diagnostics)
    else {
        let total = bound(&mut diagnostics, options.limits.diagnostics);
        return Err(Error::Unknown {
            total,
            truncated: total > diagnostics.len(),
            diagnostics,
        });
    };
    let index = product
        .outputs
        .iter()
        .position(|(net, _)| net.name() == output)
        .ok_or_else(|| Error::Output {
            name: output.to_owned(),
        })?;
    let width = product.outputs[index].0.width();
    for value in [gold_value, gate_value] {
        if bits(value, width).is_none() {
            return Err(Error::Value {
                name: output.to_owned(),
                value: value.to_owned(),
                width,
            });
        }
    }
    let witness = Witness::read(&product, [initial_gold, initial_gate], cycles)?;
    let mut trace = Trace::new(product, [gold, gate], &witness, options.limits.diagnostics)?;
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
}

impl Witness {
    /// Reads the initial states and the cycles of the witness of a report
    /// that was found on `product`. The reset port has its asserted level in
    /// every cycle the options hold it.
    fn read(
        product: &Product<'_>,
        initial: [&InitialState; 2],
        cycles: &[BTreeMap<String, String>],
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
        let inputs = cycles
            .iter()
            .enumerate()
            .map(|(cycle, values)| {
                product
                    .inputs
                    .iter()
                    .map(|(net, _)| {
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
        })
    }
}

/// The bits of a sized binary constant of exactly `width` bits, most
/// significant first, or `None` when `value` is not one.
fn bits(value: &str, width: usize) -> Option<Vec<bool>> {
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
    /// Per side: every named net of the module, lowered over the cycle last
    /// lowered into the product.
    nets: [Nets<'a>; 2],
    /// The value of each primary input of the graph, by node, for the cycles
    /// lowered so far.
    assignment: Vec<bool>,
    dump: Dump,
    /// Per side: the variable of each named net of the module, then of each
    /// register.
    variables: [Variables; 2],
    /// How many diagnostics an error lists.
    diagnostics_limit: usize,
}

/// The variables of one side of the file.
struct Variables {
    /// One per named net of the module, in declaration order.
    nets: Vec<Variable>,
    /// One per register, in register order.
    registers: Vec<Variable>,
}

impl<'a> Trace<'a> {
    /// Prepares the replay of `witness` on both sides and writes the header
    /// of the file.
    fn new(
        mut product: Product<'a>,
        netlists: [&Netlist<'a>; 2],
        witness: &Witness,
        diagnostics_limit: usize,
    ) -> Result<Self, Error> {
        let mut diagnostics = Vec::new();
        let gold = Nets::new(netlists[0], Side::Gold, &mut product.aig, &mut diagnostics);
        let gate = Nets::new(netlists[1], Side::Gate, &mut product.aig, &mut diagnostics);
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
        let sides: [Result<Variables, Error>; 2] = std::array::from_fn(|side| {
            let module = product.systems[side].lowering.module;
            writer.scope(if side == 0 { "gold" } else { "gate" })?;
            let nets = module
                .nets()
                .iter()
                .map(|net| {
                    let range = net.range().map(|range| (range.msb(), range.lsb()));
                    writer.variable(Type::Wire, net.name(), range)
                })
                .collect::<Result<_, _>>()?;
            let registers = product.systems[side]
                .registers
                .iter()
                .map(|register| writer.variable(Type::Reg, &register.name, None))
                .collect::<Result<_, _>>()?;
            writer.upscope();
            Ok(Variables { nets, registers })
        });
        let [gold_side, gate_side] = sides;
        let variables = [gold_side?, gate_side?];
        let dump = writer.end_definitions()?;
        Ok(Self {
            product,
            nets,
            assignment,
            dump,
            variables,
            diagnostics_limit,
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
            let Trace { product, nets, .. } = self;
            let Product {
                aig,
                inputs,
                systems,
                frames,
                ..
            } = product;
            let (system, frame) = (
                &systems[side],
                frames.last().expect("the cycle was lowered"),
            );
            let bits = system.lowering.module.bit_count() as usize;
            let mut given = vec![None; bits];
            for (port, lits) in inputs.iter().zip(&frame.inputs) {
                let net = if side == 0 { port.0 } else { port.1 };
                for (bit, &lit) in net.bits().zip(lits) {
                    given[bit.index() as usize] = Some(lit);
                }
            }
            nets[side].lower(
                aig,
                &given,
                system.idle_clock,
                &system.lowering.state_lits,
                &mut diagnostics,
            );
        }
        if !diagnostics.is_empty() {
            return Err(unknown(diagnostics, self.diagnostics_limit));
        }

        // The clock port of the product, which no function reads as data.
        let clock = self
            .product
            .systems
            .iter()
            .find_map(|system| system.clock.as_ref())
            .map(|clock| !clock.falling);
        let start = CYCLE * cycle as u64;
        let values = self.evaluate(clock);
        self.check(cycle, &values, expected)
            .map_err(Error::Replay)?;
        self.dump.time(start)?;
        if cycle == 0 {
            self.dump.dumpvars();
        }
        self.write(&values)?;
        if let Some(active) = clock {
            let values = self.evaluate(Some(!active));
            self.dump.time(start + CYCLE / 2)?;
            self.write(&values)?;
        }
        Ok(())
    }

    /// The value of every node of the graph under the inputs so far, with the
    /// clock port of both sides at `clock`, when there is a clock.
    fn evaluate(&mut self, clock: Option<bool>) -> Vec<bool> {
        for system in &self.product.systems {
            if let Some(clock) = clock {
                self.assignment[system.idle_clock.node_id()] = clock;
            }
        }
        let assignment = &self.assignment;
        self.product
            .aig
            .evaluate(|input| assignment.get(input.node_id()).copied().unwrap_or(false))
    }

    /// The value of `lit`, or `x` when its function reads a bit that nothing
    /// drives on the side `taint` belongs to.
    fn value(lit: Lit, values: &[bool], taint: &[bool]) -> Value {
        if taint.get(lit.node_id()).is_some_and(|&read| read) {
            Value::Unknown
        } else {
            Value::from(lit.eval(values))
        }
    }

    /// Writes the nets and the registers of both sides as they are under
    /// `values`. What has not changed is left out.
    fn write(&mut self, values: &[bool]) -> Result<(), Error> {
        for side in 0..2 {
            let (taint, lits) = (&self.nets[side].taint, &self.nets[side].lits);
            for (variable, lits) in self.variables[side].nets.iter().zip(lits) {
                let value: Vec<Value> = lits
                    .iter()
                    .map(|&lit| Self::value(lit, values, taint))
                    .collect();
                self.dump.change(*variable, &value)?;
            }
            for (variable, &lit) in self.variables[side]
                .registers
                .iter()
                .zip(&self.product.systems[side].lowering.state_lits)
            {
                self.dump
                    .change(*variable, &[Self::value(lit, values, taint)])?;
            }
        }
        Ok(())
    }

    /// Whether the outputs of the cycle last lowered agree with `expected`
    /// under `values`.
    fn check(&self, cycle: usize, values: &[bool], expected: &Expected<'_>) -> Result<(), Replay> {
        let frame = self.product.frames.last().expect("the cycle was lowered");
        let value = |side: usize, index: usize| lec::constant(&frame.outputs[side][index], values);
        // Before the reported cycle every output is compared; in it, the
        // reported output and those before it in port order.
        let last = if cycle == expected.cycle {
            expected.index
        } else {
            frame.outputs[0].len() - 1
        };
        for (index, (net, _)) in self.product.outputs.iter().enumerate().take(last + 1) {
            let (gold, gate) = (value(0, index), value(1, index));
            if cycle < expected.cycle || index < expected.index {
                if gold != gate {
                    return Err(Replay::Differs {
                        cycle,
                        output: net.name().to_owned(),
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

/// Every named net of one side, lowered over the cycle the product lowered
/// last.
struct Nets<'a> {
    lowering: Lowering<'a>,
    /// A variable of the graph for each bit of the module that nothing
    /// drives.
    undriven: Vec<(Bit, Lit)>,
    /// The literal of every bit of every named net, most significant first,
    /// in the order of the declarations of the module.
    lits: Vec<Vec<Lit>>,
    /// Whether the function of each node reads an undriven bit. Empty when
    /// nothing is undriven.
    taint: Vec<bool>,
}

impl<'a> Nets<'a> {
    /// A lowering of the named nets of `netlist`, and a variable for each of
    /// its bits that nothing drives. `None` leaves at least one diagnostic.
    fn new(
        netlist: &Netlist<'a>,
        side: Side,
        aig: &mut Aig,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let lowering = Lowering::new(netlist, side, diagnostics)?;
        let undriven = lowering
            .module
            .nets()
            .iter()
            .flat_map(|net| net.bits())
            .filter(|&bit| !lowering.is_driven(bit))
            .map(|bit| (bit, aig.new_input()))
            .collect();
        Some(Self {
            lowering,
            undriven,
            lits: Vec::new(),
            taint: Vec::new(),
        })
    }

    /// Lowers every named net over the cycle the product lowered last.
    /// `inputs` gives the literal of each input port bit by bit; `clock` is
    /// the literal of the clock port, which the product leaves idle; `shown`
    /// is the value each register shows in the cycle.
    fn lower(
        &mut self,
        aig: &mut Aig,
        inputs: &[Option<Lit>],
        clock: Lit,
        shown: &[Lit],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        self.lowering
            .restart(|bit| inputs[bit.index() as usize].unwrap_or(clock));
        for &(bit, lit) in &self.undriven {
            self.lowering.tie(bit, lit);
        }
        self.lowering.state_lits = shown.to_vec();
        self.lits = self
            .lowering
            .module
            .nets()
            .iter()
            .map(|net| self.lowering.lower_net(aig, diagnostics, net))
            .collect();
        self.taint = if self.undriven.is_empty() {
            Vec::new()
        } else {
            tainted(aig, self.undriven.iter().map(|&(_, lit)| lit))
        };
    }
}

/// Whether the function of each node of `aig` reads one of `sources`, in
/// node order.
fn tainted(aig: &Aig, sources: impl IntoIterator<Item = Lit>) -> Vec<bool> {
    let mut taint = vec![false; aig.nodes().len()];
    for lit in sources {
        taint[lit.node_id()] = true;
    }
    for (id, node) in aig.nodes().iter().enumerate() {
        if let Node::And(lhs, rhs) = node {
            taint[id] = taint[lhs.node_id()] || taint[rhs.node_id()];
        }
    }
    taint
}

/// The error of diagnostics the trace found where the report gave none.
fn unknown(mut diagnostics: Vec<Diagnostic>, limit: usize) -> Error {
    let total = bound(&mut diagnostics, limit);
    Error::Unknown {
        total,
        truncated: total > diagnostics.len(),
        diagnostics,
    }
}
