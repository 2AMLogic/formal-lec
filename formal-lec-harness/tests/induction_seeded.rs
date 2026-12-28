//! The induction checker on the fixture pairs and on seeded mutants of them,
//! against a recorded baseline.
//!
//! The baseline, `golden/induction_seeded.txt`, was recorded with the checker
//! that built every state-distinctness constraint of a step before solving it
//! (revision `da50337d`, and unchanged at `757368f8`). It holds what the constraints decide: the verdict,
//! `k`, the ordered equalities and the diagnostics of `Unknown`, and for a
//! difference its cycle and output. Every witness is replayed on the cycle
//! simulator, which shares nothing with the checker.
//!
//! The pairs are the eight of the induction oracle and the mark pair with its
//! flags as outputs; the mutants are those of
//! [`formal_lec_harness::mutant::mutate`] under seeds 0 to 7. Each runs with
//! and without strengthening, with the reset held for 1 and for 3 cycles.
//! `UPDATE_GOLDEN=1` records the file again.

use std::fmt::Write as _;

use formal_lec::frontend::liberty::{Direction, Library};
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::induction::{check, Limits, Options, Report, Witness};
use formal_lec::seq::{Polarity, Reset};
use formal_lec_harness::mutant::{mutate, CellSpec};
use simulator::{Simulator, Values};

#[path = "../../formal-lec/tests/common/simulator.rs"]
mod simulator;

const SEEDS: u64 = 8;
const GOLDEN: &str = include_str!("golden/induction_seeded.txt");

macro_rules! fixture {
    ($name:literal) => {
        include_str!(concat!("../../formal-lec/fixtures/lec/", $name))
    };
}

const GOLD_CELLS: &str = fixture!("gold_cells.lib");
const GATE_CELLS: &str = fixture!("gate_cells.lib");

/// The flip-flop the reset sets, which the toggle pair needs.
const SET_CELL: &str = "cell ( DFFS ) {
    ff ( IQ, IQN ) { next_state : \"D\"; clocked_on : \"CK\"; preset : \"!SN\"; }
    pin ( D ) { direction : input; }
    pin ( CK ) { direction : input; }
    pin ( SN ) { direction : input; }
    pin ( Q ) { direction : output; function : \"IQ\"; }
  }
}";

struct Pair {
    name: &'static str,
    gold: String,
    gate: String,
    gold_cells: String,
    gate_cells: String,
    reset: bool,
    max_k: usize,
}

fn pairs() -> Vec<Pair> {
    let pair = |name, gold: &str, gate: &str, gate_cells: &str| Pair {
        name,
        gold: gold.to_owned(),
        gate: gate.to_owned(),
        gold_cells: GOLD_CELLS.to_owned(),
        gate_cells: gate_cells.to_owned(),
        reset: true,
        max_k: 16,
    };
    let body = GOLD_CELLS
        .trim_end()
        .strip_suffix('}')
        .expect("a library group");
    let set_cells = format!("{body}{SET_CELL}");
    let marked = |source: &str| {
        source
            .replace(
                "output wire [3:0] count",
                "output wire [3:0] count, output wire marked",
            )
            .replace("flag, fnext, marked;", "flag, fnext;")
    };
    let counter = fixture!("counter_gold.v");
    vec![
        pair("counter", counter, fixture!("counter_gate.v"), GATE_CELLS),
        pair(
            "counter_bug",
            counter,
            fixture!("counter_bug.v"),
            GATE_CELLS,
        ),
        pair(
            "counter_late",
            counter,
            fixture!("counter_late.v"),
            GOLD_CELLS,
        ),
        pair(
            "fsm",
            fixture!("fsm_binary.v"),
            fixture!("fsm_onehot.v"),
            GOLD_CELLS,
        ),
        Pair {
            reset: false,
            ..pair(
                "adder8",
                fixture!("adder8_gold.v"),
                fixture!("adder8_gate.v"),
                GATE_CELLS,
            )
        },
        Pair {
            gold_cells: set_cells.clone(),
            max_k: 10,
            ..pair(
                "toggle",
                fixture!("toggle_gold.v"),
                fixture!("toggle_gate.v"),
                &set_cells,
            )
        },
        pair(
            "mark",
            fixture!("mark_gold.v"),
            fixture!("mark_gate.v"),
            GOLD_CELLS,
        ),
        pair(
            "mark_outputs",
            &marked(fixture!("mark_gold.v")),
            &marked(fixture!("mark_gate.v")),
            GOLD_CELLS,
        ),
    ]
}

fn cell_specs(library: &Library) -> Vec<CellSpec> {
    library
        .cells()
        .map(|(name, cell)| CellSpec {
            name: name.to_owned(),
            pins: cell.pins().map(|(pin, _)| pin.to_owned()).collect(),
            inputs: cell
                .pins()
                .filter(|(_, pin)| pin.direction() == Some(Direction::Input))
                .map(|(pin, _)| pin.to_owned())
                .collect(),
        })
        .collect()
}

/// Replays `witness`: the outputs agree before its cycle and differ there.
fn replay(
    witness: &Witness,
    designs: [(&Design, &Library); 2],
    reset: Option<(&str, bool)>,
    held: usize,
) {
    assert!(!witness.truncated && witness.cycles.len() == witness.cycle + 1);
    let initial = [&witness.initial_gold, &witness.initial_gate];
    let mut both: Vec<_> = designs
        .iter()
        .zip(initial)
        .map(|((design, library), initial)| {
            Simulator::new(&design.modules()[0], library).started(initial, reset)
        })
        .collect();
    for (n, inputs) in witness.cycles.iter().enumerate() {
        if reset.is_some() && n < held {
            assert_eq!(inputs["rst_n"], "1'b0", "reset is held in cycle {n}");
        }
        let values: Vec<Values> = both
            .iter_mut()
            .map(|simulator| simulator.step(inputs))
            .collect();
        if n == witness.cycle {
            assert_eq!(values[0][&witness.output], witness.gold);
            assert_eq!(values[1][&witness.output], witness.gate);
            assert_ne!(witness.gold, witness.gate);
        } else {
            assert_eq!(values[0], values[1], "cycle {n} under {inputs:?}");
        }
    }
}

#[test]
fn induction_matches_the_eager_baseline_on_seeded_pairs() {
    let mut record = String::new();
    for pair in pairs() {
        let gold_cells = Library::parse(&pair.gold_cells).expect("the library parses");
        let gate_cells = Library::parse(&pair.gate_cells).expect("the library parses");
        let gold = Design::parse(&pair.gold).expect("the fixture parses");
        let specs = cell_specs(&gate_cells);
        for seed in std::iter::once(None).chain((0..SEEDS).map(Some)) {
            let (source, label) = match seed {
                None => (pair.gate.clone(), "original".to_owned()),
                Some(seed) => {
                    let (source, mutation) =
                        mutate(&pair.gate, &specs, seed).expect("the fixture can be mutated");
                    let label = format!("seed={seed} {} {}", mutation.instance, mutation.detail);
                    (source, label)
                }
            };
            let gate = Design::parse(&source).expect("the netlist parses");
            for strengthen in [true, false] {
                for held in if pair.reset { &[1, 3][..] } else { &[0] } {
                    let report = check(
                        &Netlist {
                            design: &gold,
                            library: &gold_cells,
                            top: None,
                        },
                        &Netlist {
                            design: &gate,
                            library: &gate_cells,
                            top: None,
                        },
                        &Options {
                            reset: pair.reset.then_some(Reset {
                                input: "rst_n",
                                polarity: Polarity::ActiveLow,
                                cycles: *held,
                            }),
                            max_k: pair.max_k,
                            strengthen,
                            limits: Limits {
                                cycles: usize::MAX,
                                ..Limits::default()
                            },
                            ..Options::default()
                        },
                    );
                    let outcome = match &report {
                        Report::NonEquivalent(witness) => {
                            replay(
                                witness,
                                [(&gold, &gold_cells), (&gate, &gate_cells)],
                                pair.reset.then_some(("rst_n", false)),
                                *held,
                            );
                            format!(
                                "non_equivalent cycle={} output={}",
                                witness.cycle, witness.output
                            )
                        }
                        Report::Equivalent { certificate, .. } => format!(
                            "base_cycles={} {}",
                            certificate.base_cycles(),
                            report.to_json()
                        ),
                        Report::Unknown { .. } => report.to_json(),
                    };
                    writeln!(
                        record,
                        "{} {label} strengthen={strengthen} held={held}: {outcome}",
                        pair.name
                    )
                    .unwrap();
                }
            }
        }
    }
    if std::env::var_os("UPDATE_GOLDEN").is_some() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/golden/induction_seeded.txt"
        );
        std::fs::write(path, &record).expect("the golden file is writable");
        return;
    }
    for (line, (got, want)) in record.lines().zip(GOLDEN.lines()).enumerate() {
        assert_eq!(got, want, "line {}", line + 1);
    }
    assert_eq!(record.lines().count(), GOLDEN.lines().count());
}
