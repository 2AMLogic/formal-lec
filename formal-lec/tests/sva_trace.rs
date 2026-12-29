//! The VCD trace of a violated assertion.
//!
//! Every file is read by the VCD reader of `common/vcd.rs`, written from the
//! standard, judged by the trace evaluator on the nets the file shows (the
//! attempt the result names fails where it says, no attempt of the assertion
//! fails earlier, and no assumption fails through that cycle), and compared,
//! net by net and cycle by cycle, with the cycle simulator of
//! `common/simulator.rs`, which shares no code with the replay.

#[path = "common/simulator.rs"]
mod simulator;
#[path = "common/vcd.rs"]
mod vcd;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::{Design, Module};
use formal_lec::lec::Netlist;
use formal_lec::seq::trace::CYCLE;
use formal_lec::seq::{Polarity, Reset};
use formal_lec::sva::bounded::{check, trace, Assertion, Cover, Limits, Options, Report};
use formal_lec::sva::{inline, parse, Directive, Item, Verdict};
use simulator::Simulator;
use vcd::Vcd;

const CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const COUNTER: &str = include_str!("../fixtures/lec/counter_gate.v");
const PAIR: &str = include_str!("../fixtures/lec/safety_pair.v");
const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
/// A two-bit enabled shift register kept as a hierarchy of three modules,
/// and the same register as Yosys writes it after `flatten`.
const SHIFT_HIER: &str = include_str!("../fixtures/lec/shift_hier.v");
const SHIFT_FLAT: &str = include_str!("../fixtures/lec/shift_flat.v");
/// A hierarchy with the assertions written in its leaf module.
const INLINE_LEAF: &str = include_str!("../fixtures/lec/inline_leaf.v");

const RESET: Reset<'static> = Reset {
    input: "rst_n",
    polarity: Polarity::ActiveLow,
    cycles: 1,
};

/// One netlist in the gate cells.
struct Case {
    design: Design,
    cells: Library,
}

impl Case {
    fn new(source: &str) -> Self {
        Self {
            design: Design::parse(source).expect("the netlist parses"),
            cells: Library::parse(CELLS).expect("the library parses"),
        }
    }

    /// A netlist in the gold library, which the simulator is not run on.
    fn in_gold_cells(source: &str) -> Self {
        Self {
            design: Design::parse(source).expect("the netlist parses"),
            cells: Library::parse(GOLD_CELLS).expect("the library parses"),
        }
    }

    fn module(&self) -> &Module {
        &self.design.modules()[0]
    }

    fn netlist(&self) -> Netlist<'_> {
        Netlist {
            design: &self.design,
            library: &self.cells,
            top: None,
        }
    }
}

/// The one result of a check of one assertion.
fn single(report: Report) -> Assertion {
    let Report::Checked {
        mut results,
        total: 1,
        ..
    } = report
    else {
        panic!("expected one assertion: {report:?}");
    };
    results.pop().unwrap()
}

/// The items and the violated result of checking `source` on `case`.
fn violated(case: &Case, source: &str, options: Options<'_>) -> (Vec<Item>, Assertion) {
    let items = parse(source).expect("the properties parse");
    let result = single(check(&case.netlist(), &items, &options));
    assert!(matches!(result, Assertion::Violated { .. }), "{result:?}");
    (items, result)
}

/// The digit a bit of the simulator gives: `x` when it does not settle.
fn digit(bit: Option<bool>) -> char {
    match bit {
        Some(true) => '1',
        Some(false) => '0',
        None => 'x',
    }
}

/// The nets of the scope of `module` in `file`, over `ticks` ticks, as the
/// evaluator reads them: the value at the start of each cycle.
fn judged(file: &Vcd, module: &Module, ticks: usize) -> formal_lec::sva::Trace {
    let mut trace = formal_lec::sva::Trace::new(ticks);
    for net in module.nets() {
        let variable = file.find(&format!("{}.{}", module.name(), net.name()));
        let column: Vec<Vec<bool>> = (0..ticks)
            .map(|tick| {
                let value = file.value(variable, CYCLE * tick as u64);
                assert!(!value.contains('x'), "`{}` in cycle {tick}", net.name());
                value.bytes().map(|byte| byte == b'1').collect()
            })
            .collect();
        match net.range() {
            Some(range) => trace
                .add_bus_with_signed_bounds(net.name(), (range.msb(), range.lsb()), column)
                .expect("the trace takes the net"),
            None => {
                let bits: Vec<bool> = column.iter().map(|value| value[0]).collect();
                trace
                    .add_bit(net.name(), &bits)
                    .expect("the trace takes the net")
            }
        }
    }
    trace
}

/// Replays `file` in the evaluator: the attempt the result names fails at
/// its cycle, no attempt of the assertion fails before it, and no assumption
/// fails through that cycle.
fn fails_as_reported(file: &Vcd, module: &Module, items: &[Item], result: &Assertion) {
    let Assertion::Violated {
        cycle,
        property,
        start,
        ..
    } = result
    else {
        panic!("{result:?} carries no witness");
    };
    let trace = judged(file, module, cycle + 1);
    for (index, item) in items.iter().enumerate() {
        for (attempt, verdict) in item.property.evaluate(&trace).unwrap().iter().enumerate() {
            if let Verdict::Fails { tick } = verdict {
                if item.directive == Directive::Assume || index != *property {
                    assert!(
                        tick > cycle,
                        "{item} fails from {attempt} at {tick}, within the witness of {result:?}"
                    );
                } else {
                    assert!(
                        tick >= cycle,
                        "{item} fails from {attempt} at {tick}: {result:?}"
                    );
                }
            }
        }
    }
    assert_eq!(
        items[*property].property.evaluate(&trace).unwrap()[*start],
        Verdict::Fails { tick: *cycle },
        "{result:?}"
    );
}

/// Replays the witness of `result` on the cycle simulator and checks every
/// net and register of the scope of the file against it, in every cycle, at
/// the time the cycle starts and, when there is a clock, at the time the
/// clock returns to its idle level. `clock` gives the port name, the bit
/// position from the left bound, and whether the active edge is falling.
fn agrees_with_simulator(
    case: &Case,
    options: &Options<'_>,
    result: &Assertion,
    file: &Vcd,
    clock: Option<(&str, usize, bool)>,
) {
    let Assertion::Violated {
        initial, cycles, ..
    } = result
    else {
        panic!("{result:?} carries no witness");
    };
    let module = case.module();
    let reset = options
        .reset
        .filter(|reset| reset.cycles > 0)
        .map(|reset| (reset.input, reset.polarity == Polarity::ActiveHigh));
    let mut simulator = Simulator::new(module, &case.cells).started(initial, reset);
    let idle = CYCLE / 2;
    for (cycle, inputs) in cycles.iter().enumerate() {
        let start = CYCLE * cycle as u64;
        let times = match clock {
            Some((_, _, falling)) => vec![(!falling, start), (falling, start + idle)],
            None => vec![(false, start)],
        };
        for (level, time) in times {
            let mut given = inputs.clone();
            if let Some((name, position, _)) = clock {
                let width = module.net(name).unwrap().width();
                let mut word = vec!['x'; width];
                word[position] = digit(Some(level));
                given.insert(
                    name.to_owned(),
                    format!("{width}'b{}", word.iter().collect::<String>()),
                );
            }
            for net in module.nets() {
                let variable = file.find(&format!("{}.{}", module.name(), net.name()));
                let value = file.value(variable, time);
                assert_eq!(value.len(), net.width(), "{} at {time}", net.name());
                let digits: String = net
                    .bits()
                    .map(|bit| module.location(bit).expect("the bit is in the module").1)
                    .map(|index| digit(simulator.net_value(&given, net.name(), index)))
                    .collect();
                assert_eq!(
                    value,
                    digits,
                    "{} in cycle {cycle} at time {time}",
                    net.name()
                );
            }
            let shown = simulator.shows(&given);
            for (name, value) in simulator.registers().iter().zip(&shown) {
                let variable = file.find(&format!("{}.{}", module.name(), name));
                assert_eq!(
                    file.value(variable, time),
                    digit(Some(*value)).to_string(),
                    "{name} in cycle {cycle} at time {time}"
                );
            }
        }
        simulator.step(inputs);
    }
}

#[test]
fn the_trace_runs_to_the_failing_cycle_and_replays_in_the_evaluator() {
    let case = Case::new(COUNTER);
    let options = Options {
        depth: 3,
        reset: Some(RESET),
        ..Options::default()
    };
    let (items, result) = violated(
        &case,
        "p_hold: assert property (@(posedge clk) rst_n |-> count == 4'b0000);",
        options,
    );
    let Assertion::Violated {
        cycle: 2,
        start: 2,
        truncated: false,
        initial_truncated: false,
        cycles,
        ..
    } = &result
    else {
        panic!("{result:?}");
    };
    assert_eq!(cycles.len(), 3);
    let text = trace::vcd(&case.netlist(), &items, &options, &result).unwrap();
    let file = Vcd::parse(&text);
    // One scope, named as the module: every named net in declaration order
    // as a `wire`, then every register as a `reg`. A bus keeps its range.
    let declared: Vec<(&str, &str, &str)> = file
        .variables()
        .iter()
        .map(|variable| {
            (
                variable.scope.as_str(),
                variable.name.as_str(),
                variable.kind.as_str(),
            )
        })
        .collect();
    assert_eq!(
        declared,
        [
            ("counter", "clk", "wire"),
            ("counter", "rst_n", "wire"),
            ("counter", "en", "wire"),
            ("counter", "count", "wire"),
            ("counter", "wrap", "wire"),
            ("counter", "c1n", "wire"),
            ("counter", "t2", "wire"),
            ("counter", "c3n", "wire"),
            ("counter", "qn", "wire"),
            ("counter", "nxt", "wire"),
            ("counter", "count_reg_0", "reg"),
            ("counter", "count_reg_1", "reg"),
            ("counter", "count_reg_2", "reg"),
            ("counter", "count_reg_3", "reg"),
        ]
    );
    assert_eq!(
        file.variables()[file.find("counter.count")].range,
        Some((3, 0))
    );
    let declarations: Vec<&str> = file
        .declarations()
        .iter()
        .filter(|it| !matches!(it.as_str(), "$scope" | "$upscope" | "$var"))
        .map(String::as_str)
        .collect();
    assert_eq!(declarations, ["$version", "$timescale", "$enddefinitions"]);
    // The cycles from the first to the failing one, each with its second
    // time where the clock is idle, and no date in the file.
    assert_eq!(file.times(), [0, 5, 10, 15, 20, 25]);
    assert_eq!(file.date(), None);
    // The failing cycle is the last: the reset is released and the count,
    // which the reset held at 0 for one cycle more, is 1.
    assert_eq!(file.value(file.find("counter.rst_n"), 20), "1");
    assert_eq!(file.value(file.find("counter.count"), 20), "0001");
    assert_eq!(file.value(file.find("counter.count_reg_0"), 20), "1");
    assert_eq!(file.value(file.find("counter.count"), 0), "0000");
    assert_eq!(file.value(file.find("counter.clk"), 0), "1");
    assert_eq!(file.value(file.find("counter.clk"), 5), "0");
    fails_as_reported(&file, case.module(), &items, &result);
    agrees_with_simulator(&case, &options, &result, &file, Some(("clk", 0, false)));
}

#[test]
fn a_failure_past_the_cycles_limit_traces_after_a_rerun_with_the_limit_raised() {
    let case = Case::new(COUNTER);
    // Held for twelve cycles, the reset delays the count of 5 to cycle 17.
    let options = Options {
        depth: 20,
        reset: Some(Reset {
            cycles: 12,
            ..RESET
        }),
        ..Options::default()
    };
    let (items, result) = violated(
        &case,
        "q: assert property (@(posedge clk) count == 4'b0101 |-> wrap);",
        options,
    );
    let Assertion::Violated {
        cycle: 17,
        start: 17,
        truncated: true,
        cycles,
        ..
    } = &result
    else {
        panic!("{result:?}");
    };
    assert_eq!(cycles.len(), 16);
    // The printed witness does not reach the cycle, and the error names the
    // limit to raise.
    assert_eq!(
        trace::vcd(&case.netlist(), &items, &options, &result),
        Err(trace::Error::Truncated {
            limit: 16,
            listed: 16,
            needed: 18,
        })
    );
    // The search is the same at any limit: the same witness, whole, and a
    // trace that reaches the cycle.
    let full = Options {
        limits: Limits {
            cycles: 18,
            ..Limits::default()
        },
        ..options
    };
    let whole = single(check(&case.netlist(), &items, &full));
    let Assertion::Violated {
        cycle: 17,
        start: 17,
        truncated: false,
        cycles: whole_cycles,
        ..
    } = &whole
    else {
        panic!("{whole:?}");
    };
    assert_eq!(whole_cycles[..16], cycles[..]);
    assert_eq!(whole_cycles.len(), 18);
    let file = Vcd::parse(&trace::vcd(&case.netlist(), &items, &full, &whole).unwrap());
    assert_eq!(file.times().len(), 36);
    assert_eq!(file.times().last(), Some(&175));
    assert_eq!(file.value(file.find("counter.rst_n"), 120), "1");
    assert_eq!(file.value(file.find("counter.count"), 110), "0000");
    assert_eq!(file.value(file.find("counter.count"), 170), "0101");
    assert_eq!(file.value(file.find("counter.wrap"), 170), "0");
    fails_as_reported(&file, case.module(), &items, &whole);
    agrees_with_simulator(&case, &full, &whole, &file, Some(("clk", 0, false)));
}

#[test]
fn a_witness_cut_at_the_registers_limit_is_refused_and_names_it() {
    let case = Case::new(PAIR);
    // Both registers start free, and the first holds 1 where the second
    // holds 0 in cycle 0.
    let items = parse("assert property (@(posedge clk) count[0] |-> count[1]);").unwrap();
    let cut = Options {
        depth: 1,
        limits: Limits {
            registers: 1,
            ..Limits::default()
        },
        ..Options::default()
    };
    let result = single(check(&case.netlist(), &items, &cut));
    let Assertion::Violated {
        cycle: 0,
        start: 0,
        initial,
        initial_truncated: true,
        ..
    } = &result
    else {
        panic!("{result:?}");
    };
    assert_eq!(initial.len(), 1);
    assert_eq!(
        trace::vcd(&case.netlist(), &items, &cut, &result),
        Err(trace::Error::InitialTruncated {
            limit: 1,
            listed: 1,
            needed: 2,
        })
    );
    let full = Options {
        limits: Limits {
            registers: 2,
            ..Limits::default()
        },
        ..cut
    };
    let whole = single(check(&case.netlist(), &items, &full));
    let Assertion::Violated {
        initial,
        initial_truncated: false,
        ..
    } = &whole
    else {
        panic!("{whole:?}");
    };
    assert_eq!(initial.len(), 2);
    let file = Vcd::parse(&trace::vcd(&case.netlist(), &items, &full, &whole).unwrap());
    // The free registers as `reg`, the nets that feed no output and no
    // flip-flop as `wire`, and one cycle.
    assert_eq!(file.times(), [0, 5]);
    assert_eq!(file.variables()[file.find("pair.low")].kind, "reg");
    assert_eq!(file.variables()[file.find("pair.high")].kind, "reg");
    assert_eq!(file.value(file.find("pair.low"), 0), "1");
    assert_eq!(file.value(file.find("pair.high"), 0), "0");
    assert_eq!(file.value(file.find("pair.count"), 0), "01");
    assert_eq!(file.value(file.find("pair.full"), 0), "0");
    fails_as_reported(&file, case.module(), &items, &whole);
    agrees_with_simulator(&case, &full, &whole, &file, Some(("clk", 0, false)));
}

#[test]
fn a_combinational_netlist_on_an_external_clock_has_one_time_per_cycle() {
    let case = Case::new("module m (input r, output q); assign q = r; endmodule");
    let items = parse("assert property (@(posedge clk_ext) r |-> ##1 q);").unwrap();
    let options = Options {
        depth: 1,
        ..Options::default()
    };
    let result = single(check(&case.netlist(), &items, &options));
    let Assertion::Violated {
        cycle: 1,
        start: 0,
        cycles,
        ..
    } = &result
    else {
        panic!("{result:?}");
    };
    assert_eq!(cycles.len(), 2);
    assert_eq!(cycles[0].len(), 1);
    let file = Vcd::parse(&trace::vcd(&case.netlist(), &items, &options, &result).unwrap());
    let declared: Vec<(&str, &str, &str)> = file
        .variables()
        .iter()
        .map(|variable| {
            (
                variable.scope.as_str(),
                variable.name.as_str(),
                variable.kind.as_str(),
            )
        })
        .collect();
    assert_eq!(declared, [("m", "r", "wire"), ("m", "q", "wire")]);
    // No clock port: one time per cycle.
    assert_eq!(file.times(), [0, 10]);
    assert_eq!(file.value(file.find("m.r"), 0), "1");
    assert_eq!(file.value(file.find("m.q"), 0), "1");
    assert_eq!(file.value(file.find("m.r"), 10), "0");
    assert_eq!(file.value(file.find("m.q"), 10), "0");
    fails_as_reported(&file, case.module(), &items, &result);
    agrees_with_simulator(&case, &options, &result, &file, None);
}

#[test]
fn a_witness_that_does_not_replay_to_its_result_is_refused() {
    let case = Case::new(COUNTER);
    let options = Options {
        depth: 3,
        reset: Some(RESET),
        ..Options::default()
    };
    let (items, result) = violated(
        &case,
        "p: assert property (@(posedge clk) rst_n |-> count == 4'b0000);",
        options,
    );
    let netlist = case.netlist();
    let trace_of = |items: &[Item], result: &Assertion| {
        trace::vcd(&netlist, items, &options, result).map(|_| ())
    };

    // A result that carries no witness, and items without the one it names.
    let passing = parse("assert property (@(posedge clk) !rst_n |-> count == 4'b0000);").unwrap();
    let pass = single(check(&netlist, &passing, &options));
    assert!(matches!(pass, Assertion::BoundedPass { .. }));
    assert_eq!(trace_of(&passing, &pass), Err(trace::Error::NoWitness));
    assert_eq!(
        trace_of(&[], &result),
        Err(trace::Error::Item { property: 0 })
    );

    // A cycle the witness does not reach.
    let mut tampered = result.clone();
    let Assertion::Violated { cycle, .. } = &mut tampered else {
        unreachable!()
    };
    *cycle = 3;
    assert_eq!(
        trace_of(&items, &tampered),
        Err(trace::Error::Cycles {
            listed: 3,
            cycle: 3,
        })
    );

    // A start whose attempt holds where the result says it fails: the
    // attempt of cycle 0 is vacuous, as the reset is asserted.
    let mut tampered = result.clone();
    let Assertion::Violated { start, .. } = &mut tampered else {
        unreachable!()
    };
    *start = 0;
    assert_eq!(
        trace_of(&items, &tampered),
        Err(trace::Error::Replay(trace::Replay::Attempt {
            start: 0,
            cycle: 2,
        }))
    );

    // A cycle later than the first failure. The witness is lengthened by a
    // copy of its last cycle, in which the attempt of that cycle fails.
    let mut tampered = result.clone();
    let Assertion::Violated {
        cycle,
        start,
        cycles,
        ..
    } = &mut tampered
    else {
        unreachable!()
    };
    *cycle = 3;
    *start = 3;
    let last = cycles.last().unwrap().clone();
    cycles.push(last);
    assert_eq!(
        trace_of(&items, &tampered),
        Err(trace::Error::Replay(trace::Replay::Earlier {
            start: 2,
            tick: 2,
        }))
    );

    // An input the witness does not give, a value of the wrong width, and a
    // reset the options hold that the witness releases.
    let mut tampered = result.clone();
    let Assertion::Violated { cycles, .. } = &mut tampered else {
        unreachable!()
    };
    cycles[0].remove("en");
    assert_eq!(
        trace_of(&items, &tampered),
        Err(trace::Error::Missing {
            cycle: Some(0),
            name: "en".to_owned(),
        })
    );
    let mut tampered = result.clone();
    let Assertion::Violated { cycles, .. } = &mut tampered else {
        unreachable!()
    };
    cycles[1].insert("en".to_owned(), "2'b01".to_owned());
    assert_eq!(
        trace_of(&items, &tampered),
        Err(trace::Error::Value {
            name: "en".to_owned(),
            value: "2'b01".to_owned(),
            width: 1,
        })
    );
    let mut tampered = result.clone();
    let Assertion::Violated { cycles, .. } = &mut tampered else {
        unreachable!()
    };
    cycles[0].insert("rst_n".to_owned(), "1'b1".to_owned());
    assert_eq!(
        trace_of(&items, &tampered),
        Err(trace::Error::Reset {
            cycle: 0,
            name: "rst_n".to_owned(),
        })
    );

    // An assumption the witness does not meet: `en` is 1 in cycle 1.
    let mut assumed = items.clone();
    assumed.push(
        parse("assume property (@(posedge clk) !en);")
            .unwrap()
            .remove(0),
    );
    assert_eq!(
        trace_of(&assumed, &result),
        Err(trace::Error::Replay(trace::Replay::Assumption {
            property: 1,
            start: 1,
            tick: 1,
        }))
    );
    // An assumption the witness meets changes nothing.
    let mut met = items.clone();
    met.push(
        parse("assume property (@(posedge clk) ##1 en |-> rst_n);")
            .unwrap()
            .remove(0),
    );
    assert!(trace_of(&met, &result).is_ok());
}

#[test]
fn replay_binds_the_assertion_and_assumptions_and_allows_unrelated_floating_bits() {
    use formal_lec::lec::DiagnosticKind::{PropertyClock, UndrivenNet};
    let driven = Case::new("module m(input clk, input a, output q); wire [1:0] w; assign w[0] = a; assign q = a; endmodule");
    let floating =
        Case::new("module m(input clk, input a, output q); wire [1:0] w; assign q = a; endmodule");
    let options = Options::default();
    let (items, result) = violated(&driven, "assert property (@(posedge clk) w[0]);", options);
    let file = trace::vcd(&driven.netlist(), &items, &options, &result).unwrap();
    let file = Vcd::parse(&file);
    assert_eq!(file.value(file.find("m.w"), 0), "x0");

    // On a combinational netlist the first item supplies the sampling clock.
    for (case, source, selected_index, expected) in [
        (
            &floating,
            "assert property (@(posedge clk) w[0]);",
            0,
            UndrivenNet,
        ),
        (
            &driven,
            "assert property (@(posedge clk) w[0]); assume property (@(posedge clk) !w[1]);",
            0,
            UndrivenNet,
        ),
        (
            &driven,
            "assert property (@(posedge clk) 1'b1); assert property (@(negedge clk) w[0]);",
            1,
            PropertyClock,
        ),
    ] {
        let items = parse(source).unwrap();
        let mut selected = result.clone();
        let Assertion::Violated { property, .. } = &mut selected else {
            unreachable!()
        };
        *property = selected_index;
        let error = trace::vcd(&case.netlist(), &items, &options, &selected).unwrap_err();
        assert!(matches!(error, trace::Error::Unknown { diagnostics, .. }
            if diagnostics.iter().any(|d| d.kind == expected)));
    }
}

#[test]
fn a_netlist_the_options_cannot_unroll_is_refused() {
    let case = Case::new(COUNTER);
    let options = Options {
        depth: 3,
        reset: Some(RESET),
        ..Options::default()
    };
    let (items, result) = violated(
        &case,
        "p: assert property (@(posedge clk) rst_n |-> count == 4'b0000);",
        options,
    );
    let elsewhere = Options {
        reset: Some(Reset {
            input: "nope",
            ..RESET
        }),
        ..options
    };
    let error = trace::vcd(&case.netlist(), &items, &elsewhere, &result).unwrap_err();
    assert_eq!(
        error,
        trace::Error::Unknown {
            total: 1,
            truncated: false,
            diagnostics: vec![formal_lec::lec::Diagnostic {
                kind: formal_lec::lec::DiagnosticKind::ResetPort,
                side: None,
                name: "nope".to_owned(),
                detail: "the reset input must be a one-bit input port of the netlist".to_owned(),
            }],
        }
    );
    let shown = error.to_string();
    assert!(shown.starts_with("the netlist or properties could not be bound, with 1 diagnostics; the first is about `nope`: the reset input must be a one-bit input port of the netlist"), "{shown}");
}

#[test]
fn two_traces_of_one_result_are_the_same_bytes_with_no_date_and_no_host() {
    let case = Case::new(COUNTER);
    let options = Options {
        depth: 3,
        reset: Some(RESET),
        ..Options::default()
    };
    let (items, result) = violated(
        &case,
        "p: assert property (@(posedge clk) rst_n |-> count == 4'b0000);",
        options,
    );
    let first = trace::vcd(&case.netlist(), &items, &options, &result).unwrap();
    let second = trace::vcd(&case.netlist(), &items, &options, &result).unwrap();
    assert_eq!(first, second);
    assert!(first.starts_with("$version formal-lec "));
    assert!(!first.contains("$date"));
    assert_eq!(Vcd::parse(&first).date(), None);
}

#[test]
fn traces_a_violation_on_a_hierarchical_netlist_and_replays_it_on_the_flattened_form() {
    let (hier, flat) = (
        Case::in_gold_cells(SHIFT_HIER),
        Case::in_gold_cells(SHIFT_FLAT),
    );
    let options = Options {
        depth: 4,
        reset: Some(RESET),
        ..Options::default()
    };
    let (items, result) = violated(
        &hier,
        "p_hold: assert property (@(posedge clk) disable iff (!rst_n) en == 1'b0 |=> q != $past(q));",
        options,
    );
    let text = trace::vcd(&hier.netlist(), &items, &options, &result).unwrap();
    let file = Vcd::parse(&text);
    // One scope, named as the module: every net of the top module in
    // declaration order, then the nets below each instance by their path,
    // then every register by its path.
    let names: Vec<&str> = file.variables().iter().map(|v| v.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "clk", "rst_n", "en", "d", "q", "both", "s", "u0.nq", "u0.nq_i", "u0.c.nq", "u0.c.nxt",
            "u1.nq", "u1.nq_i", "u1.c.nq", "u1.c.nxt", "u0.c.r", "u1.c.r",
        ]
    );
    assert_eq!(file.variables()[file.find("shift.q")].range, Some((1, 0)));
    // The attempt fails in the trace as reported, read over the nets of
    // the top module, which the property names and both forms hold.
    fails_as_reported(&file, hier.module(), &items, &result);
    // Every net the flattened form shares with the trace, and every
    // register, replays in the simulator on the flattened form, which
    // Yosys names as the flattening does.
    let Assertion::Violated {
        initial, cycles, ..
    } = &result
    else {
        panic!("{result:?} carries no witness");
    };
    let module = flat.module();
    let mut simulator = Simulator::new(module, &flat.cells)
        .on_clock("clk", false)
        .started(initial, Some(("rst_n", false)));
    assert_eq!(simulator.registers(), ["u0.c.r", "u1.c.r"]);
    let shared = [
        "clk", "rst_n", "en", "d", "q", "both", "s", "u0.nq", "u0.nq_i", "u0.c.nq", "u0.c.nxt",
        "u1.nq", "u1.nq_i", "u1.c.nq", "u1.c.nxt",
    ];
    for (cycle, inputs) in cycles.iter().enumerate() {
        let start = CYCLE * cycle as u64;
        for (level, time) in [(true, start), (false, start + CYCLE / 2)] {
            let mut given = inputs.clone();
            given.insert("clk".to_owned(), format!("1'b{}", u8::from(level)));
            for name in shared {
                let net = module.net(name).expect("a net of the flattened form");
                let variable = file.find(&format!("shift.{name}"));
                let digits: String = net
                    .bits()
                    .map(|bit| module.location(bit).expect("the bit is in the module").1)
                    .map(|index| digit(simulator.net_value(&given, name, index)))
                    .collect();
                assert_eq!(file.value(variable, time), digits, "{name} at {time}");
            }
            let shown = simulator.shows(&given);
            for (name, value) in simulator.registers().iter().zip(&shown) {
                let variable = file.find(&format!("shift.{name}"));
                assert_eq!(file.value(variable, time), digit(Some(*value)).to_string());
            }
        }
        simulator.step(inputs);
    }
}

#[test]
fn a_name_the_format_cannot_hold_is_spelled_after_a_backslash() {
    let case = Case::in_gold_cells(
        "module \\$m  (input d, input clk, output y);
            stage \\$stage  (.d(d), .clk(clk), .y(y));
        endmodule
        module stage (input d, input clk, output y); DFF r (.D(d), .CK(clk), .Q(y)); endmodule",
    );
    let netlist = Netlist {
        top: Some("$m"),
        ..case.netlist()
    };
    let items = parse("assert property (@(posedge clk) y == 1'b0);").expect("the property parses");
    let options = Options {
        depth: 1,
        ..Options::default()
    };
    let result = single(check(&netlist, &items, &options));
    let text = trace::vcd(&netlist, &items, &options, &result).expect("the trace is written");
    let file = Vcd::parse(&text);
    assert_eq!(file.variables()[file.find("\\$m.\\$stage.r")].kind, "reg");
}

/// The bits of the net `net` of the leaf module in the instance `instance`
/// of the hierarchy, at the start of cycle `at`, as the file shows them
/// under the names of the flattened netlist.
fn leaf_bits(file: &Vcd, instance: &str, net: &str, at: u64) -> Vec<bool> {
    let word = |name: &str| {
        let value = file.value(file.find(&format!("top.{name}")), CYCLE * at);
        assert!(!value.contains('x'), "`{name}` in cycle {at}");
        value
            .bytes()
            .map(|byte| byte == b'1')
            .collect::<Vec<bool>>()
    };
    match (instance, net) {
        (_, "ck") => word("clk"),
        (_, "rst_n") => word("rst_n"),
        (_, "n") => word(&format!("{instance}.n")),
        (_, "d") => word(&format!("{instance}.d")),
        ("u0", "a") => word("x"),
        ("u0", "b") => word("b0"),
        ("u0", "y") => word("y0"),
        // `w[7:6]` of a bus declared `[7:4]`: the first two bits of `w`.
        ("u1", "a") => word("w")[..2].to_vec(),
        ("u1", "b") => word("b1"),
        ("u1", "y") => word("y1"),
        // `{c, 1'b0}`: the concatenation of an input and a constant.
        ("u2", "a") => vec![word("c")[0], false],
        ("u2", "b") => word("b1"),
        ("u2", "y") => word("u2.y"),
        ("m0.inner", "a") => word("x"),
        ("m0.inner", "b") => word("b2"),
        ("m0.inner", "y") => word("y2"),
        // The module `mid` above the leaf has the same ports and no
        // internal nets.
        ("m0", "a") => word("x"),
        ("m0", "b") => word("b2"),
        ("m0", "y") => word("y2"),
        _ => panic!("no net `{net}` in `{instance}`"),
    }
}

/// The nets of the module of the instance `instance` of the file, over
/// `ticks` cycles, as the evaluator reads them: those of the leaf, or of
/// the module `mid` above it, which has the same ports.
fn leaf_trace(file: &Vcd, instance: &str, ticks: usize) -> formal_lec::sva::Trace {
    let mut trace = formal_lec::sva::Trace::new(ticks);
    trace
        .add_bus_with_signed_bounds(
            "a",
            (1, 0),
            (0..ticks)
                .map(|at| leaf_bits(file, instance, "a", at as u64))
                .collect(),
        )
        .unwrap();
    let nets: &[&str] = if instance == "m0" {
        &["ck", "rst_n", "b", "y"]
    } else {
        &["ck", "rst_n", "b", "y", "n", "d"]
    };
    for net in nets {
        let bits: Vec<bool> = (0..ticks)
            .map(|at| leaf_bits(file, instance, net, at as u64)[0])
            .collect();
        trace.add_bit(net, &bits).unwrap();
    }
    trace
}

#[test]
fn an_assertion_of_a_child_module_traces_and_replays_on_the_nets_of_its_instance() {
    let case = Case::new(INLINE_LEAF);
    let items = inline::read(&case.netlist(), &[]).expect("the inline assertions read");
    let options = Options {
        depth: 4,
        reset: Some(RESET),
        limits: Limits {
            cycles: usize::MAX,
            ..Limits::default()
        },
        ..Options::default()
    };
    let report = check(&case.netlist(), &items, &options);
    let Report::Checked {
        results,
        covers: Some(covers),
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    // The file is the same for every instance: the flattened netlist under
    // one scope, with the nets and registers below the top module by path.
    let first = results
        .iter()
        .find(|result| matches!(result, Assertion::Violated { .. }))
        .unwrap();
    let names: Vec<String> = {
        let text = trace::vcd(&case.netlist(), &items, &options, first).unwrap();
        let file = Vcd::parse(&text);
        file.variables().iter().map(|v| v.name.clone()).collect()
    };
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    assert_eq!(
        names,
        [
            "clk",
            "rst_n",
            "x",
            "b0",
            "w",
            "b1",
            "c",
            "b2",
            "y0",
            "y1",
            "y2",
            "u0.n",
            "u0.d",
            "u1.n",
            "u1.d",
            "u2.y",
            "u2.n",
            "u2.d",
            "m0.inner.n",
            "m0.inner.d",
            "u0.r",
            "u1.r",
            "u2.r",
            "m0.inner.r",
        ]
    );
    // Every violated assertion of a child module, and every reached cover of
    // one, judged by the evaluator on the nets of its own instance as the
    // file shows them: the attempt the result names fails where it says, or
    // holds where it says and nowhere earlier.
    let mut judged = 0;
    for result in results {
        let Assertion::Violated {
            property,
            cycle,
            start,
            inline: Some(inline),
            ..
        } = result
        else {
            continue;
        };
        // The top module's own names the nets of the file as they are.
        if inline.instance.is_empty() {
            continue;
        }
        let text = trace::vcd(&case.netlist(), &items, &options, result).unwrap();
        let file = Vcd::parse(&text);
        assert_eq!(file.times().last(), Some(&(10 * *cycle as u64 + 5)));
        let trace = leaf_trace(&file, &inline.instance, cycle + 1);
        let verdicts = items[*property].property.evaluate(&trace).unwrap();
        assert_eq!(
            verdicts[*start],
            Verdict::Fails { tick: *cycle },
            "{result:?}"
        );
        assert!(!verdicts[..*start]
            .iter()
            .any(|verdict| matches!(verdict, Verdict::Fails { tick } if *tick <= *cycle)));
        judged += 1;
    }
    assert_eq!(judged, 8);
    let mut reached = 0;
    for cover in &covers.results {
        let Cover::Reached {
            property,
            cycle,
            start,
            inline: Some(inline),
            ..
        } = cover
        else {
            panic!("{cover:?}")
        };
        let text = trace::cover_vcd(&case.netlist(), &items, &options, cover).unwrap();
        let file = Vcd::parse(&text);
        let trace = leaf_trace(&file, &inline.instance, cycle + 1);
        assert_eq!(
            items[*property].property.evaluate(&trace).unwrap()[*start],
            Verdict::Holds,
            "{cover:?}"
        );
        let before = leaf_trace(&file, &inline.instance, *cycle);
        assert!(!items[*property]
            .property
            .evaluate(&before)
            .unwrap()
            .contains(&Verdict::Holds));
        reached += 1;
    }
    assert_eq!(reached, 4);
}

#[test]
fn counterexamples_and_covers_of_the_unbounded_repetitions_replay() {
    let case = Case::new(COUNTER);
    let options = Options {
        depth: 8,
        reset: Some(RESET),
        ..Options::default()
    };
    for source in [
        "assert property (@(posedge clk) en[->2] |-> 1'b0);",
        "assert property (@(posedge clk) en[=1] |=> !en);",
        "assert property (@(posedge clk) en[*0:2] |=> !en);",
        "assume property (@(posedge clk) en |-> !en[->1] ##1 en);\n\
         assert property (@(posedge clk) en[->3] |-> count != 4'd2);",
    ] {
        let (items, result) = violated(&case, source, options);
        let file = trace::vcd(&case.netlist(), &items, &options, &result)
            .unwrap_or_else(|error| panic!("{source}: {error}"));
        let file = Vcd::parse(&file);
        fails_as_reported(&file, case.module(), &items, &result);
    }
    for source in [
        "cover property (@(posedge clk) en[->3] ##1 !en);",
        "cover property (@(posedge clk) en[=2] |-> ##1 count == 4'd2);",
        "cover property (@(posedge clk) en[*0:2] |=> count == 4'd1);",
    ] {
        let items = parse(source).unwrap();
        let summary =
            formal_lec::sva::bounded::check_with_summary(&case.netlist(), &items, &options, true);
        let reached = summary.first_reached.expect(source);
        // The file is given only for a witness the evaluator accepts.
        trace::cover_vcd(&case.netlist(), &items, &options, &reached)
            .unwrap_or_else(|error| panic!("{source}: {error}"));
    }
}

#[test]
fn a_counterexample_of_a_comparison_across_widths_replays() {
    let case = Case::new(COUNTER);
    let options = Options {
        depth: 8,
        reset: Some(RESET),
        ..Options::default()
    };
    for body in [
        "rst_n |-> count < 3'd2",
        "rst_n |-> ~count[1:0] >= 4'd14",
        "rst_n |-> $countones(count) <= 1'b1",
    ] {
        let (items, result) = violated(
            &case,
            &format!("assert property (@(posedge clk) {body});"),
            options,
        );
        let text = trace::vcd(&case.netlist(), &items, &options, &result).unwrap();
        fails_as_reported(&Vcd::parse(&text), case.module(), &items, &result);
    }
}
