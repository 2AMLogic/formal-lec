//! The induction checker against original netlist pairs.
//!
//! Every certificate is checked with `rup::check`, every witness is replayed
//! on the cycle simulator of `common/simulator.rs`, which shares nothing with
//! the checker, and every `Equivalent` verdict is sampled on it over whole
//! traces from reset.

#[path = "common/pair.rs"]
mod pair;
#[path = "common/simulator.rs"]
mod simulator;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{Constraints, Held, Side};
use formal_lec::rup;
use formal_lec::seq::induction::{
    check, Equality, Kind, Limits, Options, Refutation, Report, Unproved,
};
use formal_lec::seq::{Polarity, Reset};
use pair::{
    on_clock, scan_bank, scan_off, Case, ADDER8_GATE, ADDER8_GOLD, COUNTER_BUG, COUNTER_GATE,
    COUNTER_GOLD, COUNTER_LATE, ENABLE_BUG, ENABLE_FALL_GATE, ENABLE_FALL_GOLD, ENABLE_FALL_ICG,
    ENABLE_GATE, ENABLE_GOLD, ENABLE_ICG, FSM_BINARY, FSM_ONEHOT, GATE_CELLS, GOLD_CELLS,
    REGBANK_SCAN, REGBANK_SCAN_BUG,
};
use simulator::{side_inputs, Simulator, Values};

const TOGGLE_GOLD: &str = include_str!("../fixtures/lec/toggle_gold.v");
const TOGGLE_GATE: &str = include_str!("../fixtures/lec/toggle_gate.v");
const MARK_GOLD: &str = include_str!("../fixtures/lec/mark_gold.v");
const MARK_GATE: &str = include_str!("../fixtures/lec/mark_gate.v");

/// A flip-flop the reset sets, beside the cells of the gold library.
const SET_CELL: &str = r#"  cell ( DFFS ) {
    ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; preset : "!SN"; }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( SN ) { direction : input; }
    pin ( Q ) { direction : output; function : "IQ"; }
  }
"#;

impl Case {
    /// Both netlists in the gold library with [`SET_CELL`] added.
    fn with_set_cell(gold: &str, gate: &str) -> Self {
        let body = GOLD_CELLS
            .trim_end()
            .strip_suffix('}')
            .expect("a library group");
        let library =
            Library::parse(&format!("{body}{SET_CELL}}}")).expect("the merged library parses");
        Self {
            gold: Design::parse(gold).expect("the gold netlist parses"),
            gate: Design::parse(gate).expect("the gate netlist parses"),
            gold_cells: library.clone(),
            gate_cells: library,
            falling: None,
        }
    }

    /// The induction report for a reset on `input`, active high or low, held
    /// for `cycles` cycles, with `max_k` and strengthening as given.
    fn check_with(
        &self,
        input: &str,
        active_high: bool,
        cycles: usize,
        max_k: usize,
        strengthen: bool,
        limits: Limits,
    ) -> Report {
        let (gold, gate) = self.netlists();
        check(
            &gold,
            &gate,
            &Options {
                reset: Some(Reset {
                    input,
                    polarity: if active_high {
                        Polarity::ActiveHigh
                    } else {
                        Polarity::ActiveLow
                    },
                    cycles,
                }),
                max_k,
                strengthen,
                limits,
                ..Options::default()
            },
        )
    }

    /// The fixtures reset: `rst_n` low for one cycle.
    fn prove_with(&self, max_k: usize, strengthen: bool) -> Report {
        self.check_with("rst_n", false, 1, max_k, strengthen, Limits::default())
    }

    fn prove(&self) -> Report {
        self.prove_with(16, true)
    }

    /// The report without a reset.
    fn without_reset(&self) -> Report {
        let (gold, gate) = self.netlists();
        check(&gold, &gate, &Options::default())
    }

    /// Replays the witness of `report` on both netlists after `reset_cycles`
    /// cycles of reset: the outputs agree in every cycle before the one the
    /// witness names, and in that cycle its output has the two values
    /// reported.
    fn replay(&self, report: &Report, reset_cycles: usize) {
        let Report::NonEquivalent(witness) = report else {
            panic!("{report:?} carries no witness");
        };
        assert!(!witness.truncated && witness.cycles.len() == witness.cycle + 1);
        let reset = Some(("rst_n", false));
        let mut both = [
            on_clock(
                Simulator::new(&self.gold.modules()[0], &self.gold_cells),
                self.falling,
            )
            .started(&witness.initial_gold, reset),
            on_clock(
                Simulator::new(&self.gate.modules()[0], &self.gate_cells),
                self.falling,
            )
            .started(&witness.initial_gate, reset),
        ];
        for (n, inputs) in witness.cycles.iter().enumerate() {
            if n < reset_cycles {
                assert_eq!(inputs["rst_n"], "1'b0", "reset is held in cycle {n}");
            }
            let mut values: Vec<Values> = both
                .iter_mut()
                .enumerate()
                .map(|(side, simulator)| simulator.step(&side_inputs(inputs, side)))
                .collect();
            // An output one netlist has alone is compared by nothing.
            let compared: Vec<String> = values[0]
                .keys()
                .filter(|name| values[1].contains_key(*name))
                .cloned()
                .collect();
            values[0].retain(|name, _| compared.contains(name));
            values[1].retain(|name, _| compared.contains(name));
            if n == witness.cycle {
                assert_eq!(values[0][&witness.output], witness.gold);
                assert_eq!(values[1][&witness.output], witness.gate);
                assert_ne!(witness.gold, witness.gate);
            } else {
                assert_eq!(values[0], values[1], "cycle {n} under {inputs:?}");
            }
        }
    }
}

/// The `Equivalent` report, with its parts, and every refutation in it
/// checked by `rup::check`.
fn proved(report: &Report) -> (usize, Vec<Equality>, usize) {
    let Report::Equivalent {
        k,
        equalities,
        truncated,
        dropped,
        candidates_cut,
        certificate,
        ..
    } = report
    else {
        panic!("{report:?} is no proof")
    };
    assert!(!truncated, "{report:?}");
    assert!(!*candidates_cut, "{report:?}");
    assert_eq!(certificate.k(), *k);
    let mut refutations: Vec<&Refutation> = vec![certificate.base(), certificate.step()];
    for proved in certificate.equalities() {
        refutations.push(&proved.base);
        refutations.push(&proved.step);
    }
    for refutation in &refutations {
        assert_eq!(
            rup::check(refutation.cnf(), refutation.proof()),
            Ok(()),
            "a refutation the checker rejects"
        );
        assert_eq!(
            refutation.proof().steps().last(),
            Some(&formal_lec::sat::ProofStep::Add(Vec::new())),
            "a refutation ends with the empty lemma"
        );
        let dimacs = refutation.dimacs();
        let header = dimacs.lines().next().expect("a DIMACS header");
        let clauses: usize = header
            .split_whitespace()
            .nth(3)
            .expect("a clause count")
            .parse()
            .expect("a number");
        assert_eq!(clauses, dimacs.lines().count() - 1, "one line per clause");
    }
    let listed: Vec<Equality> = certificate
        .equalities()
        .iter()
        .map(|proved| proved.equality.clone())
        .collect();
    assert_eq!(
        &listed, equalities,
        "the report lists the proved equalities"
    );
    (*k, equalities.clone(), *dropped)
}

/// `gold = gate`, or `gold = !gate` when `complemented`: two registers.
fn equality(gold: &str, gate: &str, complemented: bool) -> Equality {
    Equality {
        gold: gold.to_owned(),
        gate: gate.to_owned(),
        gold_bit: None,
        gate_bit: None,
        complemented,
        gold_kind: Kind::Register,
        gate_kind: Kind::Register,
    }
}

/// An equality whose terms have the kinds given.
fn terms(gold: &str, gold_kind: Kind, gate: &str, gate_kind: Kind, complemented: bool) -> Equality {
    Equality {
        gold: gold.to_owned(),
        gate: gate.to_owned(),
        gold_bit: None,
        gate_bit: None,
        complemented,
        gold_kind,
        gate_kind,
    }
}

/// The register `name` of `side`, with no proved equality.
fn unproved(side: Side, name: &str) -> Unproved {
    Unproved {
        side,
        name: name.to_owned(),
    }
}

/// The registers `names` of `side`, with no proved equality.
fn unproved_of(side: Side, names: &[&str]) -> Vec<Unproved> {
    names.iter().map(|name| unproved(side, name)).collect()
}

/// Every register of both sides, in the order the reports list them.
fn every_register(names: &[&str]) -> Vec<Unproved> {
    [Side::Gold, Side::Gate]
        .into_iter()
        .flat_map(|side| names.iter().map(move |name| unproved(side, name)))
        .collect()
}

#[test]
fn proves_the_counter_and_reports_k() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let report = case.prove();
    let (k, equalities, dropped) = proved(&report);
    // The base case holds in the reset cycle, and one transition of equal
    // registers gives the next: k is 1.
    assert_eq!(k, 1);
    assert_eq!(
        equalities,
        [
            equality("count_reg_0", "count_reg_0", false),
            equality("count_reg_1", "count_reg_1", false),
            equality("count_reg_2", "count_reg_2", false),
            equality("count_reg_3", "count_reg_3", false),
        ]
    );
    assert_eq!(dropped, 0);
    assert_eq!(
        report.to_json(),
        r#"{"verdict":"equivalent","k":1,"equalities":[{"gold":"count_reg_0","gate":"count_reg_0","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_1","gate":"count_reg_1","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_2","gate":"count_reg_2","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_3","gate":"count_reg_3","complemented":false,"gold_kind":"register","gate_kind":"register"}],"truncated":false,"dropped":0,"candidates_cut":false}"#
    );
    case.agrees_on_traces(24, 16);

    // Plain induction proves it at the same depth, and seeks no equality.
    let plain = case.prove_with(16, false);
    assert_eq!(proved(&plain), (1, Vec::new(), 0));
}

#[test]
fn finds_and_replays_the_counter_fault() {
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    for strengthen in [true, false] {
        let report = case.prove_with(16, strengthen);
        let Report::NonEquivalent(witness) = &report else {
            panic!("{report:?} is not a witness")
        };
        assert_eq!((witness.cycle, witness.output.as_str()), (3, "count"));
        assert_eq!(
            (witness.gold.as_str(), witness.gate.as_str()),
            ("4'b0010", "4'b0110")
        );
        assert!(witness.initial_gold.is_empty() && witness.initial_gate.is_empty());
        assert!(!witness.truncated && witness.cycles.len() == 4);
        assert_eq!(witness.cycles[0]["rst_n"], "1'b0");
        assert_eq!(witness.cycles[1]["rst_n"], "1'b1");
        assert!(!report.to_json().contains("\"clk\""));
        case.replay(&report, 1);
        // The witness is the bounded check's.
        assert!(matches!(
            witness.report(),
            formal_lec::seq::Report::NonEquivalent { cycle: 3, .. }
        ));
    }
}

#[test]
fn proves_a_binary_and_a_one_hot_state_machine() {
    let case = Case::gold_cells(FSM_BINARY, FSM_ONEHOT);
    let report = case.prove();
    let (k, equalities, dropped) = proved(&report);
    // The one-hot encoding holds an unreachable state whose outputs agree
    // with the binary ones for one cycle and differ in the next, so one
    // transition does not do; two do. The net `run` of the binary encoding
    // is `~state[1] & state[0]`, which the one-hot `state_reg_0` equals on
    // every trace, since the state `2'b11` is on none: a register against
    // a net, proved beside the two register equalities.
    assert_eq!(k, 2);
    assert_eq!(
        equalities,
        [
            equality("state_reg_0", "state_reg_0", false),
            equality("state_reg_1", "state_reg_1", false),
            terms("run", Kind::Net, "state_reg_0", Kind::Register, false),
        ]
    );
    assert_eq!(dropped, 0);
    case.agrees_on_traces(16, 16);
    let plain = case.prove_with(16, false);
    assert_eq!(proved(&plain), (2, Vec::new(), 0));
}

#[test]
fn a_pair_that_needs_its_unreachable_states_ruled_out_needs_strengthening() {
    // The limit the fixture states: within it, plain induction fails at
    // every k, since the toggles can agree while the counters run through
    // fifteen distinct states.
    let case = Case::with_set_cell(TOGGLE_GOLD, TOGGLE_GATE);
    let plain = case.prove_with(10, false);
    // Plain induction proves no register either: every one is unproved.
    // Its base case is `k` cycles, with no reset hold added.
    let unproved = every_register(&[
        "phase_reg_0",
        "phase_reg_1",
        "phase_reg_2",
        "phase_reg_3",
        "toggle_reg",
    ]);
    let unknown = Report::Unknown {
        k: 10,
        base_cycles: 10,
        unproved: unproved.clone(),
        unproved_truncated: false,
        candidates_cut: false,
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
        constraints: Constraints::default(),
        limit: None,
    };
    assert_eq!(plain, unknown);
    assert_eq!(
        plain.to_json(),
        r#"{"verdict":"unknown","k":10,"base_cycles":10,"unproved":[{"side":"gold","name":"phase_reg_0"},{"side":"gold","name":"phase_reg_1"},{"side":"gold","name":"phase_reg_2"},{"side":"gold","name":"phase_reg_3"},{"side":"gold","name":"toggle_reg"},{"side":"gate","name":"phase_reg_0"},{"side":"gate","name":"phase_reg_1"},{"side":"gate","name":"phase_reg_2"},{"side":"gate","name":"phase_reg_3"},{"side":"gate","name":"toggle_reg"}],"unproved_truncated":false,"candidates_cut":false,"total":0,"truncated":false,"diagnostics":[]}"#
    );

    // The unproved registers are cut at their limit, which says so.
    let cut = case.check_with(
        "rst_n",
        false,
        1,
        10,
        false,
        Limits {
            unproved: 3,
            ..Limits::default()
        },
    );
    assert_eq!(
        cut,
        Report::Unknown {
            k: 10,
            base_cycles: 10,
            unproved: unproved[..3].to_vec(),
            unproved_truncated: true,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );

    // With strengthening, the complemented toggles are found and proved,
    // and one transition settles it.
    let report = case.prove_with(10, true);
    let (k, equalities, dropped) = proved(&report);
    assert_eq!(k, 1);
    assert_eq!(
        equalities,
        [
            equality("toggle_reg", "toggle_reg", true),
            equality("phase_reg_0", "phase_reg_0", false),
            equality("phase_reg_1", "phase_reg_1", false),
            equality("phase_reg_2", "phase_reg_2", false),
            equality("phase_reg_3", "phase_reg_3", false),
        ]
    );
    assert_eq!(dropped, 0);
    case.agrees_on_traces(24, 16);
    // The default limit gives the same two answers.
    assert_eq!(proved(&case.prove()).0, 1);
    assert!(matches!(
        case.prove_with(16, false),
        Report::Unknown { k: 16, .. }
    ));
}

#[test]
fn drops_a_candidate_that_a_deep_reachable_state_refutes() {
    // The two flags agree from reset for the first sixteen cycles on every
    // trace, so simulation proposes them; the step cannot prove them, and
    // the proof goes through without them.
    let case = Case::gold_cells(MARK_GOLD, MARK_GATE);
    let report = case.prove();
    let (k, equalities, dropped) = proved(&report);
    assert_eq!(k, 1);
    assert_eq!(
        equalities,
        [
            equality("count_reg_0", "count_reg_0", false),
            equality("count_reg_1", "count_reg_1", false),
            equality("count_reg_2", "count_reg_2", false),
            equality("count_reg_3", "count_reg_3", false),
        ]
    );
    assert!(dropped >= 1, "{dropped} candidates dropped");
    assert!(!report.to_json().contains("flag_reg"));
    let Report::Equivalent { certificate, .. } = &report else {
        unreachable!()
    };
    for proved in certificate.equalities() {
        assert_ne!(proved.equality.gold, "flag_reg");
        assert_ne!(proved.equality.gate, "flag_reg");
    }
    case.agrees_on_traces(24, 16);

    // The candidate is false: with the flags as outputs, the pair parts at
    // cycle 17, the first cycle in which a flag can be set from reset, and
    // the base case finds it once it reaches it: at k = 17, one cycle of
    // reset hold included.
    let output = |source: &str| {
        source
            .replace(
                "output wire [3:0] count",
                "output wire [3:0] count, output wire marked",
            )
            .replace("flag, fnext, marked;", "flag, fnext;")
    };
    let case = Case::gold_cells(&output(MARK_GOLD), &output(MARK_GATE));
    // The counters are proved; the flags are not, since they differ at
    // cycle 17 and the base case stops at cycle 16.
    assert_eq!(
        case.check_with("rst_n", false, 1, 16, true, Limits::default()),
        Report::Unknown {
            k: 16,
            base_cycles: 17,
            unproved: [
                unproved(Side::Gold, "flag_reg"),
                unproved(Side::Gate, "flag_reg")
            ]
            .to_vec(),
            unproved_truncated: false,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );
    let report = case.check_with(
        "rst_n",
        false,
        1,
        18,
        true,
        Limits {
            cycles: usize::MAX,
            ..Limits::default()
        },
    );
    let Report::NonEquivalent(witness) = &report else {
        panic!("{report:?} is not a witness")
    };
    assert_eq!((witness.cycle, witness.output.as_str()), (17, "marked"));
    assert_ne!(witness.gold, witness.gate);
    case.replay(&report, 1);
}

#[test]
fn a_difference_beyond_the_base_depth_is_never_proved() {
    let case = Case::gold_cells(COUNTER_GOLD, COUNTER_LATE);
    // The fault shows at cycle 5. While the base case stops short of it the
    // step fails: no proof, and no difference reported before its cycle. The
    // strengthened base case is one cycle (the reset hold) longer, and it
    // leaves the registers the fault reaches unproved; plain induction,
    // whose base case is `k` cycles, proves no register either.
    let counters = ["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"];
    for (strengthen, below) in [(true, 4), (false, 5)] {
        assert_eq!(
            case.prove_with(below, strengthen),
            Report::Unknown {
                k: below,
                base_cycles: below + usize::from(strengthen),
                unproved: if strengthen {
                    [Side::Gold, Side::Gate]
                        .into_iter()
                        .flat_map(|side| {
                            ["count_reg_2", "count_reg_3"].map(|name| unproved(side, name))
                        })
                        .collect()
                } else {
                    every_register(&counters)
                },
                unproved_truncated: false,
                candidates_cut: false,
                total: 0,
                truncated: false,
                diagnostics: Vec::new(),
                constraints: Constraints::default(),
                limit: None,
            }
        );
        let report = case.prove_with(below + 1, strengthen);
        let Report::NonEquivalent(witness) = &report else {
            panic!("{report:?} is not a witness")
        };
        assert_eq!((witness.cycle, witness.output.as_str()), (5, "count"));
        case.replay(&report, 1);
    }
    // The witness is cut at the limit like the bounded check's.
    let report = case.check_with(
        "rst_n",
        false,
        1,
        16,
        true,
        Limits {
            cycles: 2,
            ..Limits::default()
        },
    );
    let Report::NonEquivalent(witness) = &report else {
        panic!("{report:?} is not a witness")
    };
    assert!(witness.truncated && witness.cycles.len() == 2);
}

#[test]
fn proves_a_pair_without_registers_and_cuts_the_equality_list() {
    let case = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS);
    let (k, equalities, dropped) = proved(&case.without_reset());
    assert_eq!((k, equalities.as_slice(), dropped), (1, [].as_slice(), 0));

    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let report = case.check_with(
        "rst_n",
        false,
        1,
        16,
        true,
        Limits {
            equalities: 2,
            ..Limits::default()
        },
    );
    let Report::Equivalent {
        k,
        equalities,
        truncated,
        dropped,
        certificate,
        ..
    } = &report
    else {
        panic!("{report:?} is no proof")
    };
    assert_eq!(*k, 1);
    assert_eq!(equalities.len(), 2);
    assert!(truncated);
    assert_eq!(*dropped, 0);
    assert_eq!(
        certificate.equalities().len(),
        4,
        "the certificate keeps them all"
    );
    assert!(report.to_json().contains(r#""truncated":true"#));
}

#[test]
fn gives_no_verdict_for_a_pair_it_cannot_compare_and_for_no_depth() {
    let case = Case::gold_cells(COUNTER_GOLD, FSM_ONEHOT);
    let Report::Unknown {
        k,
        base_cycles,
        unproved,
        total,
        truncated,
        diagnostics,
        ..
    } = case.prove()
    else {
        panic!("the ports do not match")
    };
    assert_eq!((k, base_cycles, truncated), (0, 0, false));
    assert!(unproved.is_empty(), "no register was reached");
    assert_eq!(total, diagnostics.len());
    assert!(!diagnostics.is_empty());

    // A limit of 0 tries no depth: the base case covers no cycle, and no
    // register has a proved equality.
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    assert_eq!(
        case.prove_with(0, true),
        Report::Unknown {
            k: 0,
            base_cycles: 0,
            unproved: every_register(&["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"]),
            unproved_truncated: false,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );
}

#[test]
fn gives_the_same_report_every_time() {
    let counter = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let toggle = Case::with_set_cell(TOGGLE_GOLD, TOGGLE_GATE);
    let different = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let once = (
        counter.prove().to_json(),
        toggle.prove().to_json(),
        different.prove().to_json(),
    );
    for _ in 0..3 {
        assert_eq!(
            (
                counter.prove().to_json(),
                toggle.prove().to_json(),
                different.prove().to_json()
            ),
            once
        );
    }
}

/// One register per side, the gate's loading the complement: equal while the
/// reset is held, different one cycle after the first released one.
const HELD_GOLD: &str = "module m (input clk, input rst_n, input d, output q);
    wire r;
    DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(r));
    AND2 g (.A(r), .B(rst_n), .Y(q));
endmodule";

const HELD_GATE: &str = "module m (input clk, input rst_n, input d, output q);
    wire r, n;
    INV i (.A(d), .Y(n));
    DFFR r0 (.D(n), .CK(clk), .RN(rst_n), .Q(r));
    AND2 g (.A(r), .B(rst_n), .Y(q));
endmodule";

#[test]
fn a_held_reset_does_not_let_distinct_states_prove_a_difference() {
    let case = Case::gold_cells(HELD_GOLD, HELD_GATE);
    for cycles in 1..=6 {
        for strengthen in [true, false] {
            let report = case.check_with("rst_n", false, cycles, 16, strengthen, Limits::default());
            let Report::NonEquivalent(witness) = &report else {
                panic!("{cycles} {strengthen}: {report:?} is not a witness")
            };
            assert_eq!(witness.cycle, cycles + 1);
            case.replay(&report, cycles);
        }
    }
}

#[test]
fn a_held_reset_is_covered_without_registers() {
    // With no register the distinct states are contradictory at every k, so
    // the base case alone must reach the first released cycle.
    let case = Case::gold_cells(
        "module m (input rst_n, input d, output q);
    AND2 g (.A(d), .B(rst_n), .Y(q));
endmodule",
        "module m (input rst_n, input d, output q);
    AND2 g (.A(rst_n), .B(rst_n), .Y(q));
endmodule",
    );
    let report = case.check_with("rst_n", false, 3, 16, true, Limits::default());
    let Report::NonEquivalent(witness) = &report else {
        panic!("{report:?} is not a witness")
    };
    assert_eq!(witness.cycle, 3);
    case.replay(&report, 3);
}

#[test]
fn the_base_case_of_a_proof_covers_the_reset_hold() {
    let case = Case::gold_cells(HELD_GOLD, HELD_GOLD);
    for (strengthen, held) in [(true, 3), (false, 0)] {
        let report = case.check_with("rst_n", false, 3, 16, strengthen, Limits::default());
        let Report::Equivalent { k, certificate, .. } = &report else {
            panic!("{report:?} is no proof")
        };
        assert_eq!(certificate.base_cycles(), k + held);
        assert_eq!(
            rup::check(certificate.base().cnf(), certificate.base().proof()),
            Ok(())
        );
    }
}

#[test]
fn the_base_case_of_an_unknown_covers_the_reset_hold() {
    // With the flags as outputs the mark pair has no proof at `k = 1`: the
    // flags differ in a state no trace reaches. The base case is still as
    // long as the step needs, reset hold included, and the counters, which
    // the step proves, are not among the unproved registers.
    let output = |source: &str| {
        source
            .replace(
                "output wire [3:0] count",
                "output wire [3:0] count, output wire marked",
            )
            .replace("flag, fnext, marked;", "flag, fnext;")
    };
    let case = Case::gold_cells(&output(MARK_GOLD), &output(MARK_GATE));
    assert_eq!(
        case.check_with("rst_n", false, 3, 1, true, Limits::default()),
        Report::Unknown {
            k: 1,
            base_cycles: 4,
            unproved: [
                unproved(Side::Gold, "flag_reg"),
                unproved(Side::Gate, "flag_reg")
            ]
            .to_vec(),
            unproved_truncated: false,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );
}

#[test]
fn an_unproved_list_does_not_rest_on_the_outputs_that_failed() {
    // `y` is tied low in the reference netlist and driven by a register that
    // loads 1 in the other. The registers `obs` sample `y`, so they differ
    // two cycles after the reset, and agree only while the outputs do. The
    // reset is held for as long as the simulation runs, so simulation
    // proposes them as equal.
    let gold = "module m (input clk, input rst_n, output y, output q);
    assign y = 1'b0;
    DFFR obs (.D(y), .CK(clk), .RN(rst_n), .Q(q));
endmodule
";
    let gate = "module m (input clk, input rst_n, output y, output q);
    DFFR driver (.D(1'b1), .CK(clk), .RN(rst_n), .Q(y));
    DFFR obs (.D(y), .CK(clk), .RN(rst_n), .Q(q));
endmodule
";
    let case = Case::gold_cells(gold, gate);
    let report = case.check_with("rst_n", false, 16, 1, true, Limits::default());
    let Report::Unknown {
        base_cycles,
        unproved: listed,
        unproved_truncated,
        ..
    } = report
    else {
        panic!("{report:?}")
    };
    assert_eq!(base_cycles, 17);
    assert_eq!(
        listed,
        [
            unproved(Side::Gold, "obs"),
            unproved(Side::Gate, "driver"),
            unproved(Side::Gate, "obs"),
        ]
    );
    assert!(!unproved_truncated);
}

#[test]
fn an_unknown_report_without_the_later_fields_still_reads() {
    let old = r#"{"verdict":"unknown","k":1,"total":0,"truncated":false,"diagnostics":[]}"#;
    let report: Report = serde_json::from_str(old).expect("the older report reads");
    // It claims no base cycle, and its empty list of unproved registers is
    // marked as leaving some out.
    assert_eq!(
        report,
        Report::Unknown {
            k: 1,
            base_cycles: 0,
            unproved: Vec::new(),
            unproved_truncated: true,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );
}

#[test]
fn proves_a_clock_gated_netlist_equal_to_its_enable_multiplexers() {
    // The gates as separate cells and as one cell each, on the rising edge.
    // The reset sets every register on both sides, and one transition of
    // equal registers gives the next: the latches are no registers. The net
    // `odd`, `count[3] ^ held[1]`, agrees with the register `h1` on every
    // simulated trace because the counter never reaches 8 in sixteen
    // cycles, so simulation proposes it both ways; the step refutes it,
    // and the two drops are counted.
    let equalities = vec![
        equality("r0", "r0", false),
        equality("r1", "r1", false),
        equality("r2", "r2", false),
        equality("r3", "r3", false),
        equality("h0", "h0", false),
        equality("h1", "h1", false),
    ];
    for gate in [ENABLE_GATE, ENABLE_ICG] {
        let case = Case::clock_gated(ENABLE_GOLD, gate, false);
        let report = case.prove();
        assert_eq!(proved(&report), (1, equalities.clone(), 2));
        assert_eq!(
            report.to_json(),
            r#"{"verdict":"equivalent","k":1,"equalities":[{"gold":"r0","gate":"r0","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"r1","gate":"r1","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"r2","gate":"r2","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"r3","gate":"r3","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"h0","gate":"h0","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"h1","gate":"h1","complemented":false,"gold_kind":"register","gate_kind":"register"}],"truncated":false,"dropped":2,"candidates_cut":false}"#
        );
        case.agrees_on_traces(24, 8);
        // Plain induction proves it at the same depth, and seeks no equality.
        let plain = case.prove_with(16, false);
        assert_eq!(proved(&plain), (1, Vec::new(), 0));
    }
    // The mirror for the falling edge.
    for gate in [ENABLE_FALL_GATE, ENABLE_FALL_ICG] {
        let case = Case::clock_gated(ENABLE_FALL_GOLD, gate, true);
        let report = case.prove();
        assert_eq!(
            proved(&report),
            (
                1,
                vec![
                    equality("r0", "r0", false),
                    equality("r1", "r1", false),
                    equality("h", "h", false),
                ],
                0
            )
        );
        case.agrees_on_traces(24, 8);
    }
    // Either netlist may be the one under test.
    let swapped = Case::clock_gated(ENABLE_ICG, ENABLE_GOLD, false);
    assert_eq!(proved(&swapped.prove()), (1, equalities, 2));
}

#[test]
fn never_proves_a_clock_gated_netlist_with_a_wrong_enable_term() {
    let case = Case::clock_gated(ENABLE_GOLD, ENABLE_BUG, false);
    // The enable is high in the cycle after the reset, with the counter at
    // zero: the reference holds `held` and the gate loads it, so the two
    // part in the next cycle.
    for strengthen in [true, false] {
        let report = case.prove_with(16, strengthen);
        let Report::NonEquivalent(witness) = &report else {
            panic!("{report:?} is not a witness")
        };
        assert_eq!((witness.cycle, witness.output.as_str()), (2, "held"));
        assert_eq!(witness.gold.as_str(), "2'b00");
        assert_ne!(witness.gold, witness.gate);
        assert!(witness.initial_gold.is_empty() && witness.initial_gate.is_empty());
        assert!(!witness.truncated && witness.cycles.len() == 3);
        assert_eq!(witness.cycles[0]["rst_n"], "1'b0");
        assert_eq!(witness.cycles[1]["en"], "1'b1");
        assert!(!report.to_json().contains("\"clk\""));
        // The witness replays on both netlists, the gate through its latch
        // and gated clock.
        case.replay(&report, 1);
    }
}

/// `y` tied low, and the same from two registers. The reset clears both, and
/// they stay clear. In a state no trace reaches, `a` set and `b` clear, the
/// state holds while `x` is low and moves to `b` alone while it is high,
/// where `y` rises.
const LOOP_GOLD: &str = "module m (input clk, input rst_n, input x, output y);
    assign y = 1'b0;
endmodule
";
const LOOP_GATE: &str = "module m (input clk, input rst_n, input x, output y);
    wire a, b, na, nb, nx, here, stay, go;
    INV i0 (.A(a), .Y(na));
    INV i1 (.A(b), .Y(nb));
    INV i2 (.A(x), .Y(nx));
    AND2 g0 (.A(a), .B(nb), .Y(here));
    AND2 g1 (.A(here), .B(nx), .Y(stay));
    AND2 g2 (.A(here), .B(x), .Y(go));
    AND2 g3 (.A(b), .B(na), .Y(y));
    DFFR ra (.D(stay), .CK(clk), .RN(rst_n), .Q(a));
    DFFR rb (.D(go), .CK(clk), .RN(rst_n), .Q(b));
endmodule
";

#[test]
fn assumes_distinct_only_the_pairs_of_cycles_that_a_model_repeated() {
    // The step fails at `k = 1` on two different states. At `k = 2` its only
    // models hold the looping state in cycles 0 and 1: that pair, one of the
    // three, is all that the proof needs.
    let case = Case::gold_cells(LOOP_GOLD, LOOP_GATE);
    let report = case.prove();
    assert_eq!(proved(&report), (2, Vec::new(), 0));
    let Report::Equivalent { certificate, .. } = &report else {
        unreachable!()
    };
    assert_eq!(certificate.state_pairs(), [(0, 1)]);
    // Without the pair the step has a model: the unit that assumes it is
    // part of what the refutation rests on.
    assert!(matches!(
        case.prove_with(2, false),
        Report::Unknown { k: 2, .. }
    ));
    case.agrees_on_traces(24, 8);
    // The same run gives the same report and the same certificate.
    let again = case.prove();
    assert_eq!(again, report);
    assert_eq!(again.to_json(), report.to_json());

    // A proof whose step has no model to begin with assumes no pair.
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let Report::Equivalent { certificate, .. } = case.prove() else {
        panic!("the counters are equal")
    };
    assert!(certificate.state_pairs().is_empty());
}

const RETIME_FWD_GOLD: &str = include_str!("../fixtures/lec/retime_fwd_gold.v");
const RETIME_FWD_GATE: &str = include_str!("../fixtures/lec/retime_fwd_gate.v");
const RETIME_FWD_BUG: &str = include_str!("../fixtures/lec/retime_fwd_bug.v");
const RETIME_BWD_GOLD: &str = include_str!("../fixtures/lec/retime_bwd_gold.v");
const RETIME_BWD_GATE: &str = include_str!("../fixtures/lec/retime_bwd_gate.v");
const RETIME_BWD_BUG: &str = include_str!("../fixtures/lec/retime_bwd_bug.v");

#[test]
fn proves_a_forward_and_a_backward_retimed_pair_by_a_register_against_a_net() {
    // Forward: the reference holds `x` and `y` in two registers and ANDs
    // them after; the netlist under test holds the AND in one register. No
    // register of one side holds what a register of the other does, and
    // plain induction fails at every depth, since the counter keeps the
    // states of the step apart. The net `both` of the reference against
    // the register `rp` is proved after one transition, and with it the
    // toggles.
    let case = Case::gold_cells(RETIME_FWD_GOLD, RETIME_FWD_GATE);
    let report = case.prove();
    let counters = [
        "count_reg_0",
        "count_reg_1",
        "count_reg_2",
        "count_reg_3",
        "count_reg_4",
    ];
    let counters: Vec<Equality> = counters
        .iter()
        .map(|name| equality(name, name, false))
        .collect();
    let mut expected = vec![equality("o_reg", "o_reg", false)];
    expected.extend(counters.clone());
    expected.push(terms("both", Kind::Net, "rp_reg", Kind::Register, false));
    assert_eq!(proved(&report), (1, expected, 2));
    // The two drops pair the top two counter bits, which the random
    // stimulus never sets in sixteen cycles.
    assert_eq!(
        report.to_json(),
        r#"{"verdict":"equivalent","k":1,"equalities":[{"gold":"o_reg","gate":"o_reg","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_0","gate":"count_reg_0","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_1","gate":"count_reg_1","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_2","gate":"count_reg_2","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_3","gate":"count_reg_3","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"count_reg_4","gate":"count_reg_4","complemented":false,"gold_kind":"register","gate_kind":"register"},{"gold":"both","gate":"rp_reg","complemented":false,"gold_kind":"net","gate_kind":"register"}],"truncated":false,"dropped":2,"candidates_cut":false}"#
    );
    // The independent simulator is slow on a netlist of this size, so a
    // few traces stand for the sampling.
    case.agrees_on_traces(11, 4);
    // Plain induction has no equality to assume and fails at every depth
    // tried, with every register of either side unproved.
    let mut every = unproved_of(
        Side::Gold,
        &[
            "count_reg_0",
            "count_reg_1",
            "count_reg_2",
            "count_reg_3",
            "count_reg_4",
            "o_reg",
            "ra_reg",
            "rb_reg",
        ],
    );
    every.extend(unproved_of(
        Side::Gate,
        &[
            "count_reg_0",
            "count_reg_1",
            "count_reg_2",
            "count_reg_3",
            "count_reg_4",
            "o_reg",
            "rp_reg",
        ],
    ));
    assert_eq!(
        case.prove_with(3, false),
        Report::Unknown {
            k: 3,
            base_cycles: 3,
            unproved: every,
            unproved_truncated: false,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );

    // Backward: the reference holds `s1 & y` in a register; the netlist
    // under test holds `s1` and `y` in two registers and ANDs them after.
    // Here the equality is the register `s2` of the reference against the
    // net `both`, and the pipeline register is equal on both sides.
    let case = Case::gold_cells(RETIME_BWD_GOLD, RETIME_BWD_GATE);
    let report = case.prove();
    let mut expected = vec![
        equality("s1_reg", "s1_reg", false),
        equality("o_reg", "o_reg", false),
    ];
    expected.extend(counters);
    expected.push(terms("s2_reg", Kind::Register, "both", Kind::Net, false));
    assert_eq!(proved(&report), (1, expected, 0));
    case.agrees_on_traces(11, 4);
    assert!(matches!(
        case.prove_with(3, false),
        Report::Unknown {
            k: 3,
            candidates_cut: false,
            ..
        }
    ));

    // Either netlist may be the one under test.
    let swapped = Case::gold_cells(RETIME_FWD_GATE, RETIME_FWD_GOLD);
    let (k, equalities, _) = proved(&swapped.prove());
    assert_eq!(k, 1);
    assert_eq!(
        equalities.last(),
        Some(&terms("rp_reg", Kind::Register, "both", Kind::Net, false))
    );
}

#[test]
fn a_fault_a_retiming_can_leave_behind_gives_a_witness_that_replays() {
    // The merged register lost the enable of the two it replaced, and in
    // the other pair one of the two copies did. Both part once `en` is low
    // and an input moves, and `o` parts the cycle after `go` is high.
    for (gold, bug, cycle) in [
        (RETIME_FWD_GOLD, RETIME_FWD_BUG, 3),
        (RETIME_BWD_GOLD, RETIME_BWD_BUG, 5),
    ] {
        let case = Case::gold_cells(gold, bug);
        for strengthen in [true, false] {
            let report = case.prove_with(16, strengthen);
            let Report::NonEquivalent(witness) = &report else {
                panic!("{cycle} {strengthen}: {report:?} is not a witness")
            };
            assert_eq!((witness.cycle, witness.output.as_str()), (cycle, "o"));
            assert_ne!(witness.gold, witness.gate);
            assert!(!witness.truncated && witness.cycles.len() == cycle + 1);
            assert_eq!(witness.cycles[0]["rst_n"], "1'b0");
            case.replay(&report, 1);
        }
    }
}

#[test]
fn the_candidate_limit_cuts_in_order_and_the_report_says_so() {
    // The forward-retimed pair proposes eight register equalities and then
    // the one the proof needs. Kept to eight, that one is left out, the
    // report says so, and the proof fails; kept to nine, it is proved.
    let case = Case::gold_cells(RETIME_FWD_GOLD, RETIME_FWD_GATE);
    let cut = case.check_with(
        "rst_n",
        false,
        1,
        2,
        true,
        Limits {
            candidates: 8,
            ..Limits::default()
        },
    );
    assert_eq!(
        cut,
        Report::Unknown {
            k: 2,
            base_cycles: 3,
            unproved: [
                unproved(Side::Gold, "o_reg"),
                unproved(Side::Gold, "ra_reg"),
                unproved(Side::Gold, "rb_reg"),
                unproved(Side::Gate, "o_reg"),
                unproved(Side::Gate, "rp_reg"),
            ]
            .to_vec(),
            unproved_truncated: false,
            candidates_cut: true,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );
    assert!(cut.to_json().contains(r#""candidates_cut":true"#));
    let report = case.check_with(
        "rst_n",
        false,
        1,
        2,
        true,
        Limits {
            candidates: 9,
            ..Limits::default()
        },
    );
    let Report::Equivalent {
        k,
        equalities,
        dropped,
        candidates_cut,
        ..
    } = report
    else {
        panic!("{report:?} is no proof")
    };
    assert_eq!(
        (k, equalities.len(), dropped, candidates_cut),
        (1, 7, 2, false)
    );

    // A cut changes no verdict that needed none of them: the counter is
    // plain induction at the same depth, and keeps its first equalities.
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_GATE, GATE_CELLS);
    let counters = ["count_reg_0", "count_reg_1", "count_reg_2", "count_reg_3"];
    for kept in [0usize, 3] {
        let report = case.check_with(
            "rst_n",
            false,
            1,
            2,
            true,
            Limits {
                candidates: kept,
                ..Limits::default()
            },
        );
        let Report::Equivalent {
            k,
            equalities,
            candidates_cut,
            ..
        } = report
        else {
            panic!("{kept}: {report:?} is no proof")
        };
        assert_eq!(k, 1);
        assert_eq!(
            equalities,
            counters[..kept]
                .iter()
                .map(|name| equality(name, name, false))
                .collect::<Vec<_>>()
        );
        assert!(candidates_cut, "{kept}");
    }
    // A limit that cuts nothing says so, also when no proof is found: the
    // retimed pair as plain induction seeks no candidate and cuts none.
    let case = Case::gold_cells(RETIME_FWD_GOLD, RETIME_FWD_GATE);
    assert!(matches!(
        case.prove_with(3, false),
        Report::Unknown {
            candidates_cut: false,
            ..
        }
    ));
}

/// The registers of the forward-retimed pair beside a state machine that
/// steps on their AND, in a binary encoding.
const BEHIND_GOLD: &str = "module m (input clk, input rst_n, input en, input go, input x, input y, output busy, output done);
    wire ra, rb, both, next_a, next_b;
    wire [1:0] state, nxt;
    wire idle, run;
    MUX2 u_a (.A(ra), .B(x), .S(en), .Y(next_a));
    MUX2 u_b (.A(rb), .B(y), .S(en), .Y(next_b));
    DFFR ra_reg (.D(next_a), .CK(clk), .RN(rst_n), .Q(ra));
    DFFR rb_reg (.D(next_b), .CK(clk), .RN(rst_n), .Q(rb));
    AND2 u_both (.A(ra), .B(rb), .Y(both));
    assign idle = ~state[1] & ~state[0];
    assign run = ~state[1] & state[0];
    assign nxt[0] = (idle & go) | (run & ~both);
    assign nxt[1] = run & both;
    assign busy = state[0];
    assign done = state[1];
    DFFR state_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(state[0]));
    DFFR state_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(state[1]));
endmodule";

/// The same with the AND in one register and the state one-hot encoded.
const BEHIND_GATE: &str = "module m (input clk, input rst_n, input en, input go, input x, input y, output busy, output done);
    wire rp, both, next_p;
    wire [2:0] state, nxt;
    wire idle, run;
    AND2 u_both (.A(x), .B(y), .Y(both));
    MUX2 u_p (.A(rp), .B(both), .S(en), .Y(next_p));
    DFFR rp_reg (.D(next_p), .CK(clk), .RN(rst_n), .Q(rp));
    assign idle = ~state[2] & ~state[1] & ~state[0];
    assign run = state[0];
    assign nxt[0] = (idle & go) | (run & ~rp);
    assign nxt[1] = run & rp;
    assign nxt[2] = 1'b0;
    assign busy = state[0];
    assign done = state[1];
    DFFR state_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(state[0]));
    DFFR state_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(state[1]));
    DFFR state_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(state[2]));
endmodule";

#[test]
fn an_unproved_register_stays_listed_behind_a_proved_net() {
    // The state needs two transitions, so at `k = 1` there is no proof;
    // the equality of the net `both` with the register `rp` holds after
    // one, also without the outputs agreeing. It names that register alone:
    // `rp` is not among the unproved, while the two registers behind
    // `both` are, since nothing was proved of them on their own.
    let case = Case::gold_cells(BEHIND_GOLD, BEHIND_GATE);
    assert_eq!(
        case.check_with("rst_n", false, 1, 1, true, Limits::default()),
        Report::Unknown {
            k: 1,
            base_cycles: 2,
            unproved: [
                unproved(Side::Gold, "ra_reg"),
                unproved(Side::Gold, "rb_reg"),
                unproved(Side::Gold, "state_reg_0"),
                unproved(Side::Gold, "state_reg_1"),
                unproved(Side::Gate, "state_reg_0"),
                unproved(Side::Gate, "state_reg_1"),
                unproved(Side::Gate, "state_reg_2"),
            ]
            .to_vec(),
            unproved_truncated: false,
            candidates_cut: false,
            total: 0,
            truncated: false,
            diagnostics: Vec::new(),
            constraints: Constraints::default(),
            limit: None,
        }
    );
    // Two transitions prove the states beside that equality, and the net
    // `run` of the binary encoding against the one-hot `state_reg_0`.
    let report = case.check_with("rst_n", false, 1, 2, true, Limits::default());
    assert_eq!(
        proved(&report),
        (
            2,
            vec![
                equality("state_reg_0", "state_reg_0", false),
                equality("state_reg_1", "state_reg_1", false),
                terms("both", Kind::Net, "rp_reg", Kind::Register, false),
                terms("run", Kind::Net, "state_reg_0", Kind::Register, false),
            ],
            0
        )
    );
    case.agrees_on_traces(16, 8);
}

#[test]
fn an_equality_without_its_kinds_names_two_registers() {
    let old = r#"{"gold":"toggle_reg","gate":"toggle_reg","complemented":true}"#;
    let equality: Equality = serde_json::from_str(old).expect("the older equality reads");
    assert_eq!(equality.gold, "toggle_reg");
    assert_eq!(equality.gate, "toggle_reg");
    assert!(equality.complemented);
    assert_eq!(
        (equality.gold_kind, equality.gate_kind),
        (Kind::Register, Kind::Register)
    );
    // A net is named by its name, with its kind beside.
    let net = terms("both", Kind::Net, "rp", Kind::Register, false);
    assert_eq!(
        serde_json::to_string(&net).unwrap(),
        r#"{"gold":"both","gate":"rp","complemented":false,"gold_kind":"net","gate_kind":"register"}"#
    );
    let bus = terms("count[2]", Kind::Register, "any", Kind::Net, true);
    assert_eq!(
        serde_json::to_string(&bus).unwrap(),
        r#"{"gold":"count[2]","gate":"any","complemented":true,"gold_kind":"register","gate_kind":"net"}"#
    );
}

/// A register holding `!(x | y)`, beside a counter.
const COMPLEMENT_GOLD: &str = "module m (input clk, input rst_n, input en, input go, input x, input y, output o, output wire [3:0] count);
    wire rn, next_n, none, load, next_o;
    wire [1:0] carry;
    wire [3:0] nxt;
    NOR2 u_none (.A(x), .B(y), .Y(none));
    MUX2 u_n (.A(rn), .B(none), .S(en), .Y(next_n));
    DFFR rn_reg (.D(next_n), .CK(clk), .RN(rst_n), .Q(rn));
    AND2 u_load (.A(go), .B(rn), .Y(load));
    XOR2 u_o (.A(o), .B(load), .Y(next_o));
    DFFR o_reg (.D(next_o), .CK(clk), .RN(rst_n), .Q(o));
    INV  u_n0 (.A(count[0]), .Y(nxt[0]));
    AND2 u_c0 (.A(count[1]), .B(count[0]), .Y(carry[0]));
    XOR2 u_n1 (.A(count[1]), .B(count[0]), .Y(nxt[1]));
    XOR2 u_n2 (.A(count[2]), .B(carry[0]), .Y(nxt[2]));
    AND2 u_c1 (.A(count[2]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_n3 (.A(count[3]), .B(carry[1]), .Y(nxt[3]));
    DFFR count_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(count[0]));
    DFFR count_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(count[1]));
    DFFR count_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(count[2]));
    DFFR count_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(count[3]));
endmodule";

/// The register moved backward across the NOR: two registers hold `x` and
/// `y`, the second set by the reset so that the OR of the two is high where
/// the reference register is clear, and the NOR is taken after them.
const COMPLEMENT_GATE: &str = "module m (input clk, input rst_n, input en, input go, input x, input y, output o, output wire [3:0] count);
    wire rx, ry, any, none, next_x, next_y, load, next_o;
    wire [1:0] carry;
    wire [3:0] nxt;
    MUX2 u_x (.A(rx), .B(x), .S(en), .Y(next_x));
    MUX2 u_y (.A(ry), .B(y), .S(en), .Y(next_y));
    DFFR rx_reg (.D(next_x), .CK(clk), .RN(rst_n), .Q(rx));
    DFFS ry_reg (.D(next_y), .CK(clk), .SN(rst_n), .Q(ry));
    OR2  u_any (.A(rx), .B(ry), .Y(any));
    INV  u_none (.A(any), .Y(none));
    AND2 u_load (.A(go), .B(none), .Y(load));
    XOR2 u_o (.A(o), .B(load), .Y(next_o));
    DFFR o_reg (.D(next_o), .CK(clk), .RN(rst_n), .Q(o));
    INV  u_n0 (.A(count[0]), .Y(nxt[0]));
    AND2 u_c0 (.A(count[1]), .B(count[0]), .Y(carry[0]));
    XOR2 u_n1 (.A(count[1]), .B(count[0]), .Y(nxt[1]));
    XOR2 u_n2 (.A(count[2]), .B(carry[0]), .Y(nxt[2]));
    AND2 u_c1 (.A(count[2]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_n3 (.A(count[3]), .B(carry[1]), .Y(nxt[3]));
    DFFR count_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(count[0]));
    DFFR count_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(count[1]));
    DFFR count_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(count[2]));
    DFFR count_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(count[3]));
endmodule";

#[test]
fn proves_a_pair_by_the_complement_of_a_net() {
    // The register `rn` of the reference holds the complement of the net
    // `any` of the netlist under test, and that equality, complemented, is
    // what proves the pair. The net `none`, the complement of `any`, names
    // the same node and is left out; the net `none` of the reference is no
    // register's value and pairs with no register.
    let case = Case::with_set_cell(COMPLEMENT_GOLD, COMPLEMENT_GATE);
    let report = case.prove();
    let mut expected: Vec<Equality> = [0, 1, 2, 3]
        .iter()
        .map(|bit| {
            equality(
                &format!("count_reg_{bit}"),
                &format!("count_reg_{bit}"),
                false,
            )
        })
        .collect();
    expected.insert(0, equality("o_reg", "o_reg", false));
    expected.push(terms("rn_reg", Kind::Register, "any", Kind::Net, true));
    assert_eq!(proved(&report), (1, expected, 0));
    assert!(report.to_json().contains(r#"{"gold":"rn_reg","gate":"any","complemented":true,"gold_kind":"register","gate_kind":"net"}"#));
    assert!(matches!(
        case.prove_with(3, false),
        Report::Unknown {
            k: 3,
            candidates_cut: false,
            ..
        }
    ));
    // The same with the sides swapped: the net against the register.
    let swapped = Case::with_set_cell(COMPLEMENT_GATE, COMPLEMENT_GOLD).prove();
    let (_, equalities, _) = proved(&swapped);
    assert_eq!(
        equalities.last(),
        Some(&terms("any", Kind::Net, "rn_reg", Kind::Register, true))
    );
}

/// Every net name of the reference netlist that an equality of `report` has.
fn gold_nets(report: &Report) -> Vec<(String, Option<i32>)> {
    let (_, equalities, _) = proved(report);
    equalities
        .into_iter()
        .filter(|equality| equality.gold_kind == Kind::Net)
        .map(|equality| (equality.gold, equality.gold_bit))
        .collect()
}

fn net_equalities(report: &Report) -> (usize, Vec<Equality>) {
    let (k, mut equalities, _) = proved(report);
    equalities
        .retain(|equality| equality.gold_kind == Kind::Net || equality.gate_kind == Kind::Net);
    (k, equalities)
}

#[test]
fn a_net_that_reads_an_undriven_bit_or_a_loop_is_in_no_equality() {
    // `claimed` is `both` only if the bit it mixes in is taken for 0. That
    // bit is lowered and cached before `claimed` when it is declared first,
    // and its diagnostic is not reported a second time.
    let declared = "wire       ra, rb, both, load, next_o;";
    for (before, after) in [
        ("wire floating, claimed;", ""),
        ("wire claimed, floating;", ""),
        (
            "wire looped, claimed;",
            "assign looped = looped & x; assign claimed = both ^ looped;",
        ),
        (
            "wire claimed, looped;",
            "assign looped = looped & x; assign claimed = both ^ looped;",
        ),
    ] {
        let after = if after.is_empty() {
            "assign claimed = both ^ floating;"
        } else {
            after
        };
        assert!(RETIME_FWD_GOLD.contains(declared));
        let gold = RETIME_FWD_GOLD.replace(declared, &format!("{before}\n{declared}\n{after}"));
        let report = Case::gold_cells(&gold, RETIME_FWD_GATE).prove();
        assert_eq!(
            gold_nets(&report),
            [("both".to_owned(), None)],
            "{before} {after}"
        );
    }
}

#[test]
fn a_net_that_reads_a_clock_gate_latch_is_excluded_even_if_the_latch_is_cached() {
    // The masked term in the latch's data expression visits its output
    // before settling it. The candidate still depends on the latch.
    let declared = "wire       ra, rb, both, load, next_o;";
    let gated = "
        wire claimed, en_q, inv_clk, gated_clk, latch_d, spare;
        wire       ra, rb, both, load, next_o;
        assign claimed = both ^ en_q;
        assign inv_clk = ~clk;
        assign latch_d = en ^ (en_q & 1'b0);
        LATCH le (.D(latch_d), .G(inv_clk), .Q(en_q));
        assign gated_clk = clk & en_q;
        DFFR spare_reg (.D(x), .CK(gated_clk), .RN(rst_n), .Q(spare));
    ";
    assert!(RETIME_FWD_GOLD.contains(declared));
    let gold = RETIME_FWD_GOLD.replace(declared, gated);
    let report = Case::gold_cells(&gold, RETIME_FWD_GATE).prove();
    let nets = gold_nets(&report);
    assert!(nets.contains(&("both".to_owned(), None)), "{nets:?}");
    assert!(!nets.contains(&("claimed".to_owned(), None)), "{nets:?}");
}

#[test]
fn separate_clock_bus_bits_cannot_cancel_in_a_candidate() {
    let declared = "    wire       ra, rb, both, load, next_o;";
    assert!(RETIME_FWD_GOLD.contains(declared));
    let on_bus = |design: &str| {
        design
            .replace("input  wire       clk,", "input  wire [2:0] clk,")
            .replace(".CK(clk)", ".CK(clk[0])")
    };
    let gold = on_bus(RETIME_FWD_GOLD).replace(
        declared,
        "    wire claimed;
         wire       ra, rb, both, load, next_o;
         assign claimed = both ^ (clk[2] ^ clk[1]);",
    );
    let gate = on_bus(RETIME_FWD_GATE);
    for (left, right, expected) in [
        (
            gold.as_str(),
            gate.as_str(),
            terms("both", Kind::Net, "rp_reg", Kind::Register, false),
        ),
        (
            gate.as_str(),
            gold.as_str(),
            terms("rp_reg", Kind::Register, "both", Kind::Net, false),
        ),
    ] {
        let report = Case::gold_cells(left, right).prove_with(1, true);
        assert_eq!(net_equalities(&report), (1, vec![expected]));
    }
}

#[test]
fn a_clock_gate_latch_is_not_a_candidate_for_its_input() {
    let declared = "    wire       ra, rb, both, load, next_o;";
    assert!(RETIME_FWD_GOLD.contains(declared));
    let gold = RETIME_FWD_GOLD.replace(
        declared,
        "    wire claimed, nclk, gclk, spare;
         wire       ra, rb, both, load, next_o;
         assign nclk = ~clk;
         LATCH l (.D(both), .G(nclk), .Q(claimed));
         assign gclk = clk & claimed;
         DFFR spare_reg (.D(x), .CK(gclk), .RN(rst_n), .Q(spare));",
    );
    let report = Case::gold_cells(&gold, RETIME_FWD_GATE).prove_with(1, true);
    assert_eq!(
        net_equalities(&report),
        (
            1,
            vec![terms("both", Kind::Net, "rp_reg", Kind::Register, false)]
        )
    );
}

#[test]
fn a_bit_of_a_bus_and_an_escaped_name_with_brackets_are_told_apart() {
    let gold = r"
        module names (input wire clk, input wire rst_n, input wire go,
                      input wire x, input wire y, output wire p, output wire q);
            wire ra, rb;
            wire [0:0] pair;
            wire \pair[0] ;
            DFFR ra_reg (.D(x), .CK(clk), .RN(rst_n), .Q(ra));
            DFFR rb_reg (.D(y), .CK(clk), .RN(rst_n), .Q(rb));
            AND2 u_and (.A(ra), .B(rb), .Y(pair[0]));
            OR2 u_or (.A(ra), .B(rb), .Y(\pair[0] ));
            AND2 u_p (.A(go), .B(pair[0]), .Y(p));
            AND2 u_q (.A(go), .B(\pair[0] ), .Y(q));
        endmodule
    ";
    let gate = r"
        module names (input wire clk, input wire rst_n, input wire go,
                      input wire x, input wire y, output wire p, output wire q);
            wire both, either, rp, rq;
            AND2 u_and (.A(x), .B(y), .Y(both));
            OR2 u_or (.A(x), .B(y), .Y(either));
            DFFR rp_reg (.D(both), .CK(clk), .RN(rst_n), .Q(rp));
            DFFR rq_reg (.D(either), .CK(clk), .RN(rst_n), .Q(rq));
            AND2 u_p (.A(go), .B(rp), .Y(p));
            AND2 u_q (.A(go), .B(rq), .Y(q));
        endmodule
    ";
    let report = Case::gold_cells(gold, gate).prove();
    assert_eq!(
        gold_nets(&report),
        [("pair".to_owned(), Some(0)), ("pair[0]".to_owned(), None)]
    );
    let json = report.to_json();
    assert!(
        json.contains(r#""gold":"pair","gate":"rp_reg","gold_bit":0,"#),
        "{json}"
    );
    let Report::Equivalent { certificate, .. } = &report else {
        unreachable!("proved above")
    };
    let certificate = certificate.to_json();
    assert!(certificate.contains(r#""gold_bit":0"#), "{certificate}");
    assert!(certificate.contains(r#""gold":"pair[0]""#), "{certificate}");
}

#[test]
fn an_equivalent_report_without_the_later_fields_still_reads() {
    let old = r#"{"verdict":"equivalent","k":1,"equalities":[{"gold":"r0","gate":"r0","complemented":false}],"truncated":false,"dropped":0}"#;
    let report: Report = serde_json::from_str(old).expect("the older report reads");
    let Report::Equivalent {
        equalities,
        candidates_cut,
        ..
    } = report
    else {
        panic!("{report:?} is no proof")
    };
    assert!(!candidates_cut);
    assert_eq!(equalities, [equality("r0", "r0", false)]);
}

/// The options of a proof from the reset, `rst_n` low for one cycle, with
/// `k` up to 16, under `held` and `ignored`.
fn scan_options<'a>(held: &'a [Held<&'a str>], ignored: &'a [&'a str]) -> Options<'a> {
    Options {
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        held,
        ignored,
        ..Options::default()
    }
}

#[test]
fn a_scan_inserted_bank_is_proved_with_the_scan_enable_held_off() {
    let case = scan_bank(REGBANK_SCAN);
    let (gold, gate) = case.netlists();
    let (held, ignored) = scan_off();
    let report = check(&gold, &gate, &scan_options(&held, &ignored));
    let Report::Equivalent {
        k,
        equalities,
        truncated,
        dropped,
        certificate,
        constraints,
        ..
    } = &report
    else {
        panic!("the bank is proved with its scan pins held off: {report:?}");
    };
    assert_eq!(*k, 1);
    // The simulation that proposes the equalities held the scan enable too:
    // with it free, no register of the chain would agree with its
    // reference on 64 traces, and nothing would be proposed.
    assert_eq!(
        equalities
            .iter()
            .map(|equality| (
                equality.gold.as_str(),
                equality.gate.as_str(),
                equality.complemented
            ))
            .collect::<Vec<_>>(),
        [
            ("r0", "r0", false),
            ("r1", "r1", false),
            ("r2", "r2", false),
            ("r3", "r3", false)
        ]
    );
    assert!(!truncated);
    assert_eq!(*dropped, 0);
    // The step that proved the outputs is a refutation of a formula whose
    // inputs are held: with the scan enable free in the step, the chain
    // would shift under any state and the proof would fail at every `k`.
    assert_eq!(
        rup::check(certificate.base().cnf(), certificate.base().proof()),
        Ok(())
    );
    assert_eq!(
        rup::check(certificate.step().cnf(), certificate.step().proof()),
        Ok(())
    );
    assert_eq!(
        constraints,
        &Constraints {
            held: held
                .iter()
                .map(|held| Held {
                    input: held.input.to_owned(),
                    bit: held.bit,
                    value: held.value.to_owned(),
                })
                .collect(),
            ignored: ignored.iter().map(|name| name.to_string()).collect(),
            black_boxes: Vec::new(),
        }
    );
    assert_eq!(certificate.constraints(), constraints);
    let json = certificate.to_json();
    assert!(json.ends_with(
        r#","constraints":{"held":[{"input":"scan_en","value":"1'b0"},{"input":"scan_in","value":"1'b0"}],"ignored":["scan_out"]}}"#
    ), "{json}");
    let report_json = report.to_json();
    assert!(report_json.contains(r#""constraints":{"held":[{"input":"scan_en","value":"1'b0"},{"input":"scan_in","value":"1'b0"}],"ignored":["scan_out"]}"#));
    // Without the hold the pair cannot be compared at all.
    let Report::Unknown { diagnostics, .. } = check(&gold, &gate, &scan_options(&[], &[])) else {
        panic!("the scan pins are unmatched");
    };
    assert_eq!(diagnostics.len(), 3);
}

#[test]
fn a_wrong_scan_polarity_is_refuted_from_reset_with_the_scan_enable_held_off() {
    let case = scan_bank(REGBANK_SCAN_BUG);
    let (gold, gate) = case.netlists();
    let (held, ignored) = scan_off();
    let report = check(&gold, &gate, &scan_options(&held, &ignored));
    let Report::NonEquivalent(witness) = &report else {
        panic!("the scan multiplexers have the wrong polarity: {report:?}");
    };
    assert_eq!(witness.cycle, 2);
    for inputs in &witness.cycles {
        assert_eq!(inputs["gate.scan_en"], "1'b0");
        assert_eq!(inputs["gate.scan_in"], "1'b0");
    }
    assert_eq!(witness.constraints.held.len(), 2);
    assert_eq!(witness.constraints.ignored, ["scan_out"]);
    // The witness is the one of the bounded check, constraints included.
    assert_eq!(witness.report().to_json(), report.to_json());
    case.replay(&report, 1);
}

#[test]
fn an_inconclusive_proof_states_the_constraints_its_base_case_holds_under() {
    let case = scan_bank(REGBANK_SCAN);
    let (gold, gate) = case.netlists();
    let (held, ignored) = scan_off();
    let report = check(
        &gold,
        &gate,
        &Options {
            max_k: 0,
            ..scan_options(&held, &ignored)
        },
    );
    assert!(matches!(
        &report,
        Report::Unknown {
            k: 0,
            constraints,
            ..
        } if constraints.held.len() == 2 && constraints.ignored == ["scan_out"]
    ));
    // A report made without a hold or an ignore does not mention them.
    let adder = Case::new(ADDER8_GOLD, GOLD_CELLS, ADDER8_GATE, GATE_CELLS);
    let (gold, gate) = adder.netlists();
    assert_eq!(
        check(&gold, &gate, &Options::default()).to_json(),
        r#"{"verdict":"equivalent","k":1,"equalities":[],"truncated":false,"dropped":0,"candidates_cut":false}"#
    );
}

#[test]
fn a_held_input_of_both_sides_is_held_in_the_step() {
    // The counters part when the enable is set. Held low on both sides, one
    // transition proves them equal: from any two equal states, with the
    // enable low in the cycle, both keep their count, so the outputs agree
    // in the next cycle. With the enable free in the step, the chain of
    // carries would part them from some equal state at every `k`, and no
    // depth would prove the pair.
    let case = Case::new(COUNTER_GOLD, GOLD_CELLS, COUNTER_BUG, GATE_CELLS);
    let (gold, gate) = case.netlists();
    let held = [Held {
        input: "en",
        bit: None,
        value: "1'b0",
    }];
    let report = check(
        &gold,
        &gate,
        &Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            held: &held,
            ..Options::default()
        },
    );
    let Report::Equivalent {
        k,
        constraints,
        certificate,
        ..
    } = &report
    else {
        panic!("with the enable held low the counters are proved: {report:?}");
    };
    assert_eq!(*k, 1);
    assert_eq!(constraints.held.len(), 1);
    assert_eq!(
        rup::check(certificate.step().cnf(), certificate.step().proof()),
        Ok(())
    );
    // Without the hold the same pair is refuted from reset.
    let Report::NonEquivalent(_) = check(
        &gold,
        &gate,
        &Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            ..Options::default()
        },
    ) else {
        panic!("the counter fault shows with the enable free");
    };
}

#[test]
fn a_net_that_only_agrees_in_the_simulated_cycles_does_not_hide_another() {
    // `watched` is `both` until a one has passed through sixteen registers,
    // later than any simulated cycle. The proof needs `both == rp_reg`,
    // whichever of the two nets is declared first.
    let mut stages = String::from("wire [15:0] ready;\n");
    for stage in 0..16 {
        let input = match stage {
            0 => "1'b1".to_owned(),
            _ => format!("ready[{}]", stage - 1),
        };
        stages.push_str(&format!(
            "DFFR ready_{stage} (.D({input}), .CK(clk), .RN(rst_n), .Q(ready[{stage}]));\n"
        ));
    }
    stages.push_str("assign watched = both ^ ready[15];\n");
    let declared = "    wire       ra, rb, both, load, next_o;";
    assert!(RETIME_FWD_GOLD.contains(declared));
    for (before, after) in [("wire watched;", ""), ("", "wire watched;")] {
        let gold = RETIME_FWD_GOLD.replace(
            declared,
            &format!("{before}\n{declared}\n{after}\n{stages}"),
        );
        let report = Case::gold_cells(&gold, RETIME_FWD_GATE).prove();
        assert_eq!(
            net_equalities(&report),
            (
                1,
                vec![terms("both", Kind::Net, "rp_reg", Kind::Register, false)]
            ),
            "{before}{after}"
        );
    }
}

#[test]
fn a_witness_says_that_the_candidate_limit_cut_the_search() {
    let case = Case::gold_cells(RETIME_FWD_GOLD, RETIME_FWD_BUG);
    for (candidates, cut) in [(1, true), (Limits::default().candidates, false)] {
        let report = case.check_with(
            "rst_n",
            false,
            1,
            16,
            true,
            Limits {
                candidates,
                ..Limits::default()
            },
        );
        let Report::NonEquivalent(witness) = &report else {
            panic!("{report:?} is not a witness")
        };
        assert_eq!(witness.candidates_cut, cut);
        let json = report.to_json();
        assert_eq!(json.contains(r#""candidates_cut":true"#), cut, "{json}");
        let read: Report = serde_json::from_str(&json).expect("the report reads");
        assert_eq!(read, report);
    }
}

// Black boxes: cells whose instances are compared by their pins.

/// The gold cells beside a memory read port with no function.
fn memory_library() -> Library {
    let body = |text: &str| {
        text.split_once('{')
            .and_then(|(_, body)| body.trim_end().strip_suffix('}'))
            .expect("a library group")
            .to_owned()
    };
    let library = format!(
        "library ( with_memory ) {{{}\n{}}}",
        body(GOLD_CELLS),
        r#"  cell ( RAM ) {
    pin ( CLK ) { direction : input; }
    pin ( A ) { direction : input; }
    pin ( Q ) { direction : output; }
  }"#
    );
    Library::parse(&library).expect("the library parses")
}

/// A register the reset clears, feeding the address of the memory.
const MEMORY_GOLD: &str = "module m (input clk, input rst_n, input d, output y);
    wire q, r;
    DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    RAM u (.CLK(clk), .A(q), .Q(r));
    assign y = r;
endmodule";

/// The address is the register delayed by a cycle.
const MEMORY_LATE: &str = "module m (input clk, input rst_n, input d, output y);
    wire q, q1, r;
    DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
    DFFR r1 (.D(q), .CK(clk), .RN(rst_n), .Q(q1));
    RAM u (.CLK(clk), .A(q1), .Q(r));
    assign y = r;
endmodule";

/// The memory clocked by the other clock, or by the complement of the
/// clock the register takes.
fn memory_clocked(clock: &str) -> String {
    let (wires, cells, pin) = match clock {
        "clk" => ("wire q, r;", String::new(), "clk"),
        "clk2" => ("wire q, r;", String::new(), "clk2"),
        _ => (
            "wire q, r, nclk;",
            "INV i (.A(clk), .Y(nclk));".to_owned(),
            "nclk",
        ),
    };
    format!(
        "module m (input clk, input clk2, input rst_n, input d, output y);
            {wires}
            DFFR r0 (.D(d), .CK(clk), .RN(rst_n), .Q(q));
            {cells}
            RAM u (.CLK({pin}), .A(q), .Q(r));
            assign y = r;
        endmodule"
    )
}

/// The proof of two netlists in the memory library, from the reset `rst_n`
/// low for one cycle, with `RAM` a black box.
fn memory_prove(gold: &str, gate: &str, max_k: usize) -> Report {
    let (gold, gate) = (Design::parse(gold).unwrap(), Design::parse(gate).unwrap());
    let cells = memory_library();
    let side = |design| formal_lec::lec::Netlist {
        design,
        library: &cells,
        top: None,
    };
    check(
        &side(&gold),
        &side(&gate),
        &Options {
            reset: Some(Reset {
                input: "rst_n",
                polarity: Polarity::ActiveLow,
                cycles: 1,
            }),
            max_k,
            black_boxes: &["RAM"],
            ..Options::default()
        },
    )
}

#[test]
fn proves_a_pair_with_a_black_box_and_names_it_in_the_certificate() {
    let report = memory_prove(MEMORY_GOLD, MEMORY_GOLD, 4);
    let Report::Equivalent {
        k,
        certificate,
        constraints,
        ..
    } = &report
    else {
        panic!("{report:?}");
    };
    assert_eq!(*k, 1);
    assert_eq!(constraints.black_boxes, ["RAM"]);
    assert_eq!(
        rup::check(certificate.base().cnf(), certificate.base().proof()),
        Ok(())
    );
    assert_eq!(
        rup::check(certificate.step().cnf(), certificate.step().proof()),
        Ok(())
    );
    assert!(certificate
        .to_json()
        .ends_with(r#","constraints":{"black_boxes":["RAM"]}}"#));
    assert!(report
        .to_json()
        .contains(r#""constraints":{"black_boxes":["RAM"]}"#));
}

#[test]
fn never_proves_a_pair_whose_black_box_inputs_part_after_some_cycles() {
    // The address agrees in the cycles of reset; the base case must find
    // the cycle in which it parts, and no step may assume it agrees.
    let report = memory_prove(MEMORY_GOLD, MEMORY_LATE, 8);
    let Report::NonEquivalent(witness) = &report else {
        panic!("proved: {report:?}");
    };
    assert_eq!((witness.cycle, witness.output.as_str()), (2, "u.A"));
    assert_eq!(witness.black_boxes.len(), 3);
    assert_eq!(witness.constraints.black_boxes, ["RAM"]);
    assert_eq!(witness.black_boxes[0].keys().collect::<Vec<_>>(), ["u.Q"]);
}

#[test]
fn never_proves_a_black_box_clocked_differently() {
    for clock in ["clk2", "~clk"] {
        let report = memory_prove(&memory_clocked("clk"), &memory_clocked(clock), 8);
        let Report::NonEquivalent(witness) = &report else {
            panic!("{clock}: {report:?}");
        };
        assert_eq!(
            (witness.cycle, witness.output.as_str()),
            (0, "u.CLK"),
            "{clock}"
        );
    }
    // Clocked alike, the pair is proved.
    let report = memory_prove(&memory_clocked("clk"), &memory_clocked("clk"), 4);
    assert!(
        matches!(report, Report::Equivalent { k: 1, .. }),
        "{report:?}"
    );
}

#[test]
fn proves_the_latch_pairs_and_replays_the_faults() {
    for (reference, implementation, fault, first) in pair::LATCH_PAIRS {
        for (gold, gate) in [(reference, implementation), (implementation, reference)] {
            let case = Case::clock_gated(gold, gate, false);
            proved(&case.prove_with(4, true));
        }
        let case = Case::clock_gated(reference, fault, false);
        let report = case.prove_with(4, true);
        assert!(
            matches!(&report, Report::NonEquivalent(w) if w.cycle == first && w.output == "q"),
            "{report:?}"
        );
        case.replay(&report, 1);
    }
}

#[test]
fn replays_the_latch_only_sides_free_master_in_cycle_zero() {
    let (reference, implementation, _, _) = pair::LATCH_PAIRS[1];
    let unreset = implementation
        .replace("LATCHR", "LATCH")
        .replace(", .RN(rst_n)", "");
    let case = Case::clock_gated(&unreset, reference, false);
    let report = case.prove_with(4, true);
    assert!(
        matches!(&report, Report::NonEquivalent(w) if w.cycle == 0 && w.initial_gold["master"] == "1'b1")
    );
    case.replay(&report, 1);
}

#[test]
fn a_cut_list_keeps_the_registers_of_one_name_and_tries_them_alone() {
    let case = Case::gold_cells(FSM_BINARY, FSM_ONEHOT);
    // Room for the two pairs of one name and no more: the net `run` is cut,
    // and the two pairs prove the outputs at the same depth without it.
    let report = case.check_with(
        "rst_n",
        false,
        1,
        16,
        true,
        Limits {
            candidates: 2,
            ..Limits::default()
        },
    );
    let Report::Equivalent {
        k,
        equalities,
        candidates_cut,
        certificate,
        ..
    } = &report
    else {
        panic!("{report:?} is no proof")
    };
    assert!(*candidates_cut);
    assert_eq!(*k, 2);
    assert_eq!(
        *equalities,
        [
            equality("state_reg_0", "state_reg_0", false),
            equality("state_reg_1", "state_reg_1", false),
        ]
    );
    let parts = certificate
        .equalities()
        .iter()
        .flat_map(|proved| [&proved.base, &proved.step]);
    for refutation in parts.chain([certificate.base(), certificate.step()]) {
        assert_eq!(rup::check(refutation.cnf(), refutation.proof()), Ok(()));
    }
}
