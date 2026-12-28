//! The bounded safety check of one netlist.
//!
//! Every witness is replayed on the cycle simulator of `common/simulator.rs`,
//! which uses neither the AIG nor the solver. On small netlists every verdict
//! is also compared with a search of all input sequences and free initial
//! values on that simulator.

#[path = "common/simulator.rs"]
mod simulator;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{DiagnosticKind, Netlist};
use formal_lec::seq::safety::{check, Condition, Limits, Options, Report};
use formal_lec::seq::{Polarity, Reset};
use simulator::{sized, Simulator, Values};

const CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
const CLOCK_GATE_CELLS: &str = include_str!("../fixtures/lec/clock_gate_cells.lib");
const ENABLE_GOLD: &str = include_str!("../fixtures/lec/enable_gold.v");
const ENABLE_GATE: &str = include_str!("../fixtures/lec/enable_gate.v");
const COUNTER: &str = include_str!("../fixtures/lec/counter_gate.v");
const PIPE: &str = include_str!("../fixtures/lec/safety_pipe.v");
const PAIR: &str = include_str!("../fixtures/lec/safety_pair.v");

const RESET: Reset<'static> = Reset {
    input: "rst_n",
    polarity: Polarity::ActiveLow,
    cycles: 1,
};

fn high(net: &str, bit: Option<i32>) -> Condition<'_> {
    Condition {
        net,
        bit,
        value: true,
    }
}

fn low(net: &str, bit: Option<i32>) -> Condition<'_> {
    Condition {
        net,
        bit,
        value: false,
    }
}

/// One netlist in the gate cells.
struct Case {
    design: Design,
    cells: Library,
    /// Whether the flip-flops are behind clock gates on `clk`, for the
    /// simulator to step them.
    clock_gated: bool,
}

impl Case {
    fn new(source: &str) -> Self {
        Self {
            design: Design::parse(source).expect("the netlist parses"),
            cells: Library::parse(CELLS).expect("the library parses"),
            clock_gated: false,
        }
    }

    /// One netlist clock-gated on the rising edge of `clk`, in the gold,
    /// gate and clock-gate libraries of the fixtures.
    fn clock_gated(source: &str) -> Self {
        let body = |text: &str| {
            text.split_once('{')
                .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
                .expect("a library group")
                .to_owned()
        };
        Self {
            design: Design::parse(source).expect("the netlist parses"),
            cells: Library::parse(&format!(
                "library ( all ) {{{}\n{}\n{}}}",
                body(GOLD_CELLS),
                body(CELLS),
                body(CLOCK_GATE_CELLS)
            ))
            .expect("the merged library parses"),
            clock_gated: true,
        }
    }

    fn check(&self, options: &Options<'_>) -> Report {
        check(
            &Netlist {
                design: &self.design,
                library: &self.cells,
                top: None,
            },
            options,
        )
    }

    /// The report of `require` under `assume` to `depth`, with a witness
    /// replayed.
    fn run(
        &self,
        reset: Option<Reset<'_>>,
        require: &[Condition<'_>],
        assume: &[Condition<'_>],
        depth: usize,
    ) -> Report {
        let options = Options {
            depth,
            reset,
            require,
            assume,
            // Every cycle of a witness is replayed.
            limits: Limits {
                cycles: usize::MAX,
                ..Limits::default()
            },
        };
        let report = self.check(&options);
        if matches!(report, Report::Violated { .. }) {
            self.replay(&report, &options);
        }
        report
    }

    fn simulator(&self) -> Simulator<'_> {
        let simulator = Simulator::new(&self.design.modules()[0], &self.cells);
        if self.clock_gated {
            simulator.on_clock("clk", false)
        } else {
            simulator
        }
    }

    /// The inputs of a cycle as the simulator reads a net in it: behind
    /// clock gates, the clock at its idle level, which no compared net
    /// reads.
    fn given(&self, inputs: &Values) -> Values {
        let mut given = inputs.clone();
        if self.clock_gated {
            given.insert("clk".to_owned(), sized(&[false]));
        }
        given
    }

    /// Replays a witness: every assumption holds in every cycle, every
    /// required condition holds before the reported cycle, and the reported
    /// one is false in it.
    fn replay(&self, report: &Report, options: &Options<'_>) {
        let Report::Violated {
            cycle,
            condition,
            initial,
            initial_truncated,
            cycles,
            truncated,
        } = report
        else {
            panic!("{report:?} carries no witness");
        };
        assert!(!truncated && !initial_truncated, "{report:?}");
        assert_eq!(cycles.len(), cycle + 1, "{report:?}");
        let failed = options.require[condition.index];
        assert_eq!(
            (condition.net.as_str(), condition.bit, condition.value),
            (failed.net, failed.bit, failed.value)
        );
        let reset = options
            .reset
            .map(|reset| (reset.input, reset.polarity == Polarity::ActiveHigh));
        let mut simulator = self.simulator().started(initial, reset);
        for (n, inputs) in cycles.iter().enumerate() {
            if let Some((input, level)) = reset {
                if n < options.reset.expect("a reset").cycles {
                    assert_eq!(inputs[input], sized(&[level]), "reset in cycle {n}");
                }
            }
            let holds = |condition: &Condition<'_>| {
                simulator.net(&self.given(inputs), condition.net, condition.bit) == condition.value
            };
            for assumed in options.assume {
                assert!(holds(assumed), "{assumed:?} in cycle {n}: {report:?}");
            }
            if n < *cycle {
                for required in options.require {
                    assert!(holds(required), "{required:?} in cycle {n}: {report:?}");
                }
            } else {
                assert!(!holds(&failed), "{failed:?} in cycle {n}: {report:?}");
            }
            simulator.step(inputs);
        }
    }

    /// The verdict found by trying every free initial value and every input
    /// sequence, with the reset held as `reset` says.
    fn exhaustive(
        &self,
        reset: Option<Reset<'_>>,
        require: &[Condition<'_>],
        assume: &[Condition<'_>],
        depth: usize,
    ) -> Expected {
        let module = &self.design.modules()[0];
        let level = reset.map(|reset| (reset.input, reset.polarity == Polarity::ActiveHigh));
        let blank = self.simulator();
        let set = level.map(|level| blank.reset_values(level));
        let free: Vec<String> = blank
            .flip_flops()
            .into_iter()
            .filter(|(index, _)| set.as_ref().is_none_or(|set| set[*index].is_none()))
            .map(|(_, name)| name)
            .collect();
        let ports: Vec<(&str, usize)> = module
            .inputs()
            .filter(|net| net.name() != "clk")
            .map(|net| (net.name(), net.width()))
            .collect();
        let assignments = |n: usize| -> Vec<Values> {
            let held = reset.filter(|reset| n < reset.cycles);
            let width: usize = ports.iter().map(|(_, width)| width).sum();
            let mut all: Vec<Values> = (0..1usize << width)
                .map(|assignment| {
                    let mut offset = 0;
                    ports
                        .iter()
                        .map(|&(name, width)| {
                            let bits: Vec<bool> = (0..width)
                                .map(|bit| match held {
                                    Some(reset) if reset.input == name => {
                                        reset.polarity == Polarity::ActiveHigh
                                    }
                                    _ => assignment >> (offset + bit) & 1 == 1,
                                })
                                .collect();
                            offset += width;
                            (name.to_owned(), sized(&bits))
                        })
                        .collect()
                })
                .collect();
            all.sort();
            all.dedup();
            all
        };
        // The states reached by the traces that have met every assumption.
        let mut traces: Vec<Simulator<'_>> = (0..1usize << free.len())
            .map(|values| {
                let initial: Values = free
                    .iter()
                    .enumerate()
                    .map(|(bit, name)| (name.clone(), sized(&[values >> bit & 1 == 1])))
                    .collect();
                self.simulator().started(&initial, level)
            })
            .collect();
        for cycle in 0..=depth {
            let mut extended = Vec::new();
            let mut violated: Option<usize> = None;
            let inputs = assignments(cycle);
            for trace in &traces {
                for inputs in &inputs {
                    let holds = |condition: &Condition<'_>| {
                        trace.net(&self.given(inputs), condition.net, condition.bit)
                            == condition.value
                    };
                    if !assume.iter().all(holds) {
                        continue;
                    }
                    if let Some(index) = require.iter().position(|it| !holds(it)) {
                        violated = Some(violated.map_or(index, |other| other.min(index)));
                    }
                    let mut next = trace.clone();
                    next.step(inputs);
                    extended.push(next);
                }
            }
            if extended.is_empty() {
                return Expected::Contradictory(cycle);
            }
            if let Some(index) = violated {
                return Expected::Violated(cycle, index);
            }
            // Traces that reach the same state have the same futures.
            extended.sort_by_key(Simulator::state);
            extended.dedup_by_key(|trace| trace.state());
            traces = extended;
        }
        Expected::Passed
    }
}

/// A verdict without its witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Expected {
    Passed,
    Violated(usize, usize),
    Contradictory(usize),
}

fn shape(report: &Report) -> Expected {
    match report {
        Report::BoundedPass { .. } => Expected::Passed,
        Report::Violated {
            cycle, condition, ..
        } => Expected::Violated(*cycle, condition.index),
        Report::ContradictoryAssumptions { cycle } => Expected::Contradictory(*cycle),
        report @ Report::Unknown { .. } => panic!("{report:?}"),
    }
}

/// [`COUNTER`] with a net that is 1 in every cycle: a bit of the counter
/// against its complemented output.
fn probed_counter() -> String {
    let probe = "    wire ok;\n    xr2 u_ok (.A1(count[0]), .A2(qn[0]), .Z(ok));\nendmodule";
    COUNTER.replace("endmodule", probe)
}

#[test]
fn a_true_invariant_of_the_counter_passes_to_depth_20() {
    let case = Case::new(&probed_counter());
    assert_eq!(
        case.run(Some(RESET), &[high("ok", None)], &[], 20),
        Report::BoundedPass { depth: 20 }
    );
    // The counter holds still when it is not enabled.
    let case = Case::new(COUNTER);
    let still = [
        low("wrap", None),
        low("count", Some(0)),
        low("count", Some(3)),
    ];
    assert_eq!(
        case.run(Some(RESET), &still, &[low("en", None)], 20),
        Report::BoundedPass { depth: 20 }
    );
}

#[test]
fn the_counter_violates_each_condition_at_its_hand_computed_cycle() {
    // The count is 0 in cycles 0 and 1, so it can first be `n` in cycle
    // `n + 1`: 4 sets bit 2, 8 sets bit 3, and 15 with the enable is `wrap`.
    let case = Case::new(COUNTER);
    for (condition, first) in [
        (low("count", Some(2)), 5),
        (low("count", Some(3)), 9),
        (low("wrap", None), 16),
    ] {
        assert_eq!(
            case.run(Some(RESET), &[condition], &[], first - 1),
            Report::BoundedPass { depth: first - 1 },
            "{condition:?}"
        );
        for depth in [first, 20] {
            let report = case.run(Some(RESET), &[condition], &[], depth);
            assert_eq!(
                shape(&report),
                Expected::Violated(first, 0),
                "{condition:?}"
            );
        }
    }
}

#[test]
fn an_internal_net_and_the_order_of_the_conditions_are_reported() {
    let case = Case::new(COUNTER);
    // `c1n` is 0 when the count is odd and enabled, first in cycle 2.
    let report = case.run(
        Some(RESET),
        &[low("wrap", None), high("c1n", None), low("t2", None)],
        &[],
        20,
    );
    assert_eq!(shape(&report), Expected::Violated(2, 1), "{report:?}");
}

#[test]
fn an_assumption_against_the_only_violating_input_gives_a_pass() {
    let case = Case::new(COUNTER);
    let wrap = [low("wrap", None)];
    assert_eq!(
        shape(&case.run(Some(RESET), &wrap, &[], 20)),
        Expected::Violated(16, 0)
    );
    assert_eq!(
        case.run(Some(RESET), &wrap, &[low("en", None)], 20),
        Report::BoundedPass { depth: 20 }
    );
}

#[test]
fn contradictory_assumptions_are_never_a_pass() {
    let case = Case::new(COUNTER);
    let both = [high("en", None), low("en", None)];
    for require in [&[low("wrap", None)][..], &[]] {
        for depth in 0..4 {
            assert_eq!(
                case.run(Some(RESET), require, &both, depth),
                Report::ContradictoryAssumptions { cycle: 0 }
            );
        }
    }
    // With `d` and `rst_n` held high the second register is 1 from cycle 2,
    // which the last assumption forbids: traces of two cycles exist, none of
    // three.
    let case = Case::new(PIPE);
    let late = [high("d", None), high("rst_n", None), low("r1", None)];
    assert_eq!(
        case.run(None, &[], &late, 1),
        Report::BoundedPass { depth: 1 }
    );
    assert_eq!(
        case.run(None, &[], &late, 4),
        Report::ContradictoryAssumptions { cycle: 2 }
    );
    // A violation in a cycle some trace reaches stands, although no longer
    // trace meets the assumptions.
    assert_eq!(
        shape(&case.run(None, &[high("r0", None)], &late, 4)),
        Expected::Violated(0, 0)
    );
}

#[test]
fn every_verdict_to_depth_4_matches_an_exhaustive_search() {
    let pipe = [
        high("r0", None),
        low("r0", None),
        high("r1", None),
        low("r1", None),
        low("both", None),
        low("differ", None),
        high("d", None),
        high("rst_n", None),
    ];
    let pair = [
        high("en", None),
        low("en", None),
        low("full", None),
        low("step", None),
        low("count", Some(0)),
        low("count", Some(1)),
        high("c1", None),
    ];
    let mut seen = [false; 3];
    for (source, conditions, resets) in [
        (PIPE, &pipe[..], &[Some(RESET), None][..]),
        (PAIR, &pair[..], &[None][..]),
    ] {
        let case = Case::new(source);
        for &reset in resets {
            // Every condition required under no assumption, under each single
            // one and under each pair with it.
            for (index, &first) in conditions.iter().enumerate() {
                let required = [first, conditions[(index + 3) % conditions.len()]];
                let mut assumptions = vec![Vec::new()];
                for (other, &condition) in conditions.iter().enumerate() {
                    assumptions.push(vec![condition]);
                    assumptions.push(vec![condition, conditions[(other + 1) % conditions.len()]]);
                }
                for assume in &assumptions {
                    for depth in 0..=4 {
                        let expected = case.exhaustive(reset, &required, assume, depth);
                        let report = case.run(reset, &required, assume, depth);
                        assert_eq!(
                            shape(&report),
                            expected,
                            "{required:?} under {assume:?} to {depth}, reset {reset:?}"
                        );
                        seen[match expected {
                            Expected::Passed => 0,
                            Expected::Violated(..) => 1,
                            Expected::Contradictory(_) => 2,
                        }] = true;
                    }
                }
            }
        }
    }
    assert_eq!(seen, [true; 3], "every verdict occurs");
}

/// The kinds and names of the diagnostics of a check that gives no verdict.
fn unknown(source: &str, require: &[Condition<'_>]) -> Vec<(DiagnosticKind, String)> {
    unknown_in(&Case::new(source), require)
}

/// [`unknown`] on a netlist already in its cells.
fn unknown_in(case: &Case, require: &[Condition<'_>]) -> Vec<(DiagnosticKind, String)> {
    let report = case.check(&Options {
        depth: 4,
        require,
        ..Options::default()
    });
    let Report::Unknown {
        total,
        truncated,
        diagnostics,
    } = report
    else {
        panic!("{report:?} is a verdict");
    };
    assert_eq!((total, truncated), (diagnostics.len(), false));
    assert!(diagnostics.iter().all(|it| it.side.is_none()));
    diagnostics
        .into_iter()
        .map(|it| (it.kind, it.name))
        .collect()
}

/// A module over `clk`, a second clock `ck2`, `a` and `b` with `body`.
fn module(body: &str) -> String {
    format!(
        "module m (input clk, input ck2, input a, input b, output y);
            wire n;
            wire [1:0] w;
            assign y = a;
            {body}
        endmodule"
    )
}

#[test]
fn a_condition_that_names_no_bit_is_a_diagnostic() {
    let source = module("assign n = a; assign w[0] = a; assign w[1] = b;");
    let condition = |name: &str| (DiagnosticKind::Condition, name.to_owned());
    assert_eq!(unknown(&source, &[high("nn", None)]), [condition("nn")]);
    assert_eq!(unknown(&source, &[high("w", Some(2))]), [condition("w[2]")]);
    assert_eq!(unknown(&source, &[high("w", None)]), [condition("w")]);
    assert_eq!(unknown(&source, &[high("n", Some(0))]), [condition("n[0]")]);
}

#[test]
fn an_unsupported_design_is_a_diagnostic() {
    for (body, kind, name) in [
        ("latq l (.D(a), .E(b), .Q(n));", DiagnosticKind::Latch, "l"),
        (
            "wire g; an2 u (.A1(clk), .A2(b), .Z(g)); dfq r (.D(a), .CP(g), .Q(n));",
            DiagnosticKind::GatedClock,
            "r",
        ),
        (
            "dfq r (.D(a), .CP(clk), .Q(n)); dfq s (.D(b), .CP(ck2), .Q(w[0]));",
            DiagnosticKind::MultipleClocks,
            "s",
        ),
    ] {
        assert_eq!(
            unknown(&module(body), &[high("y", None)]),
            [(kind, name.to_owned())],
            "{body}"
        );
    }
}

#[test]
fn a_faulty_cone_outside_the_outputs_and_registers_is_a_diagnostic() {
    // Neither `n` nor `w` reaches the output or a flip-flop.
    let undriven = module("wire u; an2 g (.A1(a), .A2(u), .Z(n));");
    assert_eq!(
        unknown(&undriven, &[high("n", None)]),
        [(DiagnosticKind::UndrivenNet, "u".to_owned())]
    );
    let looped = module("an2 g (.A1(a), .A2(w[0]), .Z(n)); inv1 i (.I(n), .ZN(w[0]));");
    let diagnostics = unknown(&looped, &[high("n", None)]);
    assert!(
        diagnostics
            .iter()
            .all(|(kind, _)| *kind == DiagnosticKind::CombinationalLoop),
        "{diagnostics:?}"
    );
    assert!(!diagnostics.is_empty());
    // Without a condition on it, the faulty cone is not read.
    let report = Case::new(&looped).run(None, &[high("y", None)], &[high("a", None)], 4);
    assert_eq!(report, Report::BoundedPass { depth: 4 });
}

#[test]
fn a_condition_that_reads_the_clock_is_a_diagnostic() {
    let source = module("dfq r (.D(a), .CP(clk), .Q(w[0])); inv1 i (.I(clk), .ZN(n));");
    for net in ["n", "clk"] {
        assert_eq!(
            unknown(&source, &[high(net, None)]),
            [(DiagnosticKind::ClockAsData, net.to_owned())]
        );
    }
    let bus = source
        .replace("input clk", "input [2:0] clk")
        .replace(".CP(clk)", ".CP(clk[0])")
        .replace(".I(clk)", ".I(clk[1])");
    assert_eq!(
        unknown(&bus, &[high("n", None)]),
        [(DiagnosticKind::ClockAsData, "n".to_owned())]
    );
}

#[test]
fn a_reset_that_is_no_input_or_is_the_clock_is_a_diagnostic() {
    let case = Case::new(COUNTER);
    for input in ["absent", "wrap", "clk"] {
        let report = case.check(&Options {
            reset: Some(Reset { input, ..RESET }),
            ..Options::default()
        });
        let Report::Unknown { diagnostics, .. } = report else {
            panic!("{input}: {report:?}");
        };
        assert_eq!(diagnostics[0].kind, DiagnosticKind::ResetPort, "{input}");
    }
}

#[test]
fn the_json_is_deterministic_and_its_lists_are_cut() {
    let case = Case::new(PAIR);
    let require = [low("full", None)];
    let options = Options {
        depth: 8,
        require: &require,
        assume: &[],
        ..Options::default()
    };
    // Both registers start free, so the counter can be full at once.
    assert_eq!(
        case.check(&options).to_json(),
        case.check(&options).to_json()
    );
    let cut = Options {
        limits: Limits {
            cycles: 0,
            registers: 1,
            diagnostics: 1,
        },
        ..options
    };
    assert_eq!(
        case.check(&cut).to_json(),
        r#"{"verdict":"violated","cycle":0,"condition":{"index":0,"net":"full","bit":null,"value":false},"initial":{"high":"1'b1"},"initial_truncated":true,"cycles":[],"truncated":true}"#
    );
    assert_eq!(
        case.check(&Options {
            require: &[],
            ..options
        })
        .to_json(),
        r#"{"verdict":"bounded_pass","depth":8}"#
    );
    let missing = [high("p", None), high("q", None)];
    let report = case.check(&Options {
        require: &missing,
        ..cut
    });
    assert!(
        matches!(
            &report,
            Report::Unknown { total: 2, truncated: true, diagnostics } if diagnostics.len() == 1
        ),
        "{report:?}"
    );
}

#[test]
fn a_clock_gated_netlist_is_checked_like_its_enable_multiplexers() {
    // The clock-gated `enable_gate.v` and its reference `enable_gold.v`
    // give the same verdict on the same conditions, each witness replays
    // through the latch and the gated clock, and an exhaustive search on
    // the simulator agrees.
    let gated = Case::clock_gated(ENABLE_GATE);
    let reference = Case::clock_gated(ENABLE_GOLD);
    for (require, assume, depth, expected) in [
        // Nothing loads while the enable is low.
        (
            &[low("count", Some(0)), low("held", Some(0))][..],
            &[low("en", None)][..],
            6,
            Expected::Passed,
        ),
        // The counter loads in the second cycle after the reset, and the
        // register, whose enable needs the low bit of the counter, in the
        // fourth.
        (
            &[low("count", Some(0))][..],
            &[][..],
            6,
            Expected::Violated(2, 0),
        ),
        (
            &[low("held", Some(0))][..],
            &[][..],
            6,
            Expected::Violated(3, 0),
        ),
        // An assumption nothing meets: the enable is high and low at once.
        (
            &[low("count", Some(0))][..],
            &[high("en", None), low("en", None)][..],
            6,
            Expected::Contradictory(0),
        ),
    ] {
        for case in [&gated, &reference] {
            let found = case.run(Some(RESET), require, assume, depth);
            assert_eq!(shape(&found), expected, "{require:?} under {assume:?}");
            assert_eq!(
                case.exhaustive(Some(RESET), require, assume, depth),
                expected
            );
        }
    }
}

#[test]
fn a_clock_gate_that_is_not_the_one_pattern_is_a_diagnostic() {
    // A latch transparent on the other phase for the gate it feeds, and a
    // latch output read as data: the diagnostics of the sequential checker,
    // with no side as there is one netlist.
    let wrong_phase = ENABLE_GATE.replace(".E(nclk), .Q(en_q))", ".E(clk), .Q(en_q))");
    let found = unknown_in(&Case::clock_gated(&wrong_phase), &[high("count", Some(0))]);
    assert_eq!(found, [(DiagnosticKind::ClockGate, "u_en".to_owned())]);

    let read = ENABLE_GATE.replace("assign odd = count[3] ^ held[1];", "assign odd = en_q;");
    let found = unknown_in(&Case::clock_gated(&read), &[high("odd", None)]);
    assert_eq!(found, [(DiagnosticKind::ClockGate, "u_en".to_owned())]);

    // The enable that no latch holds.
    let unlatched = r#"module m (input clk, input rst_n, input en, input d, output q);
        wire gclk;
        an2 g (.A1(clk), .A2(en), .Z(gclk));
        dfqr r (.D(d), .CP(gclk), .CDN(rst_n), .Q(q));
    endmodule"#;
    assert_eq!(
        unknown(unlatched, &[high("q", None)]),
        [(DiagnosticKind::GatedClock, "r".to_owned())]
    );
}

#[test]
fn a_watched_latch_of_a_clock_gate_is_a_diagnostic() {
    let case = Case::clock_gated(ENABLE_GATE);
    let found = unknown_in(&case, &[high("en_q", None)]);
    assert_eq!(found, [(DiagnosticKind::ClockGate, "u_en".to_owned())]);
}
