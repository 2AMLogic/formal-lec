//! The bounded check of properties against a netlist.
//!
//! Every witness is replayed on the cycle simulator of `common/simulator.rs`,
//! which uses neither the AIG nor the solver, and judged by the trace
//! evaluator: the attempt the report names fails where it says, no
//! assumption fails through that cycle, and that assertion has no earlier failure. On three small
//! netlists the verdict and the first failing cycle of every property are
//! also compared, at each depth up to 4, with an exhaustive search over every
//! free initial value and every input sequence, each trace judged by the
//! evaluator under the rules the module documentation states.

#[path = "common/simulator.rs"]
mod simulator;

use std::collections::BTreeSet;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::{Bit, Design, Module, Net, Signal};
use formal_lec::lec::{DiagnosticKind, Netlist};
use formal_lec::rup;
use formal_lec::seq::{Polarity, Reset};
use formal_lec::sva::bounded::{
    check, trace, Antecedent, Assertion, Cover, Limits, Options, Report,
};
use formal_lec::sva::induction;
use formal_lec::sva::{
    inline, parse, Body, Construct, Delay, Directive, Edge, ErrorKind, Expr, ExprKind, Inline,
    InlineError, Item, PropertyExpr, Repetition, RepetitionKind, Select, SequenceExpr, Trace,
    Verdict,
};
use simulator::{digits, sized, Simulator, Values};

const CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const GOLD_CELLS: &str = include_str!("../fixtures/lec/gold_cells.lib");
const CLOCK_GATE_CELLS: &str = include_str!("../fixtures/lec/clock_gate_cells.lib");
const ENABLE_GOLD: &str = include_str!("../fixtures/lec/enable_gold.v");
const ENABLE_GATE: &str = include_str!("../fixtures/lec/enable_gate.v");
const COUNTER: &str = include_str!("../fixtures/lec/counter_gate.v");
const PIPE: &str = include_str!("../fixtures/lec/safety_pipe.v");
const PAIR: &str = include_str!("../fixtures/lec/safety_pair.v");
/// A two-bit enabled shift register kept as a hierarchy of three modules,
/// and the same register as Yosys writes it after `flatten`.
const SHIFT_HIER: &str = include_str!("../fixtures/lec/shift_hier.v");
const SHIFT_FLAT: &str = include_str!("../fixtures/lec/shift_flat.v");
/// The controller whose state is at most one hot, in the gold cells.
const FSM_ONEHOT: &str = include_str!("../fixtures/lec/fsm_onehot.v");
/// A hierarchy with the assertions written in its leaf module, instantiated
/// four times under the top module.
const INLINE_LEAF: &str = include_str!("../fixtures/lec/inline_leaf.v");

const RESET: Reset<'static> = Reset {
    input: "rst_n",
    polarity: Polarity::ActiveLow,
    cycles: 1,
};

fn initial_reset_level(reset: Option<Reset<'_>>) -> Option<(&str, bool)> {
    reset
        .filter(|reset| reset.cycles > 0)
        .map(|reset| (reset.input, reset.polarity == Polarity::ActiveHigh))
}

/// Every cycle of a witness is replayed.
fn limits() -> Limits {
    Limits {
        cycles: usize::MAX,
        ..Limits::default()
    }
}

fn items(source: &str) -> Vec<Item> {
    parse(source).expect("the properties parse")
}

fn one(body: &str) -> Vec<Item> {
    items(&format!("assert property (@(posedge clk) {body});"))
}

#[test]
fn empty_public_sequences_match_without_reading_a_sample() {
    let case = Case::new("module m (input r, output q); assign q = r; endmodule");
    let options = Options {
        depth: 1,
        ..Options::default()
    };
    let mut trace = Trace::new(2);
    trace.add_bit("r", &[false, true]).unwrap();

    for (body, clear_antecedent, first_verdict, expected) in [
        ("1'b0", false, Verdict::Holds, Antecedent::None),
        ("1'b0 |-> 1'b1", true, Verdict::Holds, Antecedent::Matches),
        ("1'b1 |-> 1'b0", false, Verdict::Holds, Antecedent::Matches),
        ("1'b1 |=> 1'b0", false, Verdict::Holds, Antecedent::Matches),
        (
            "1'b0 |=> 1'b1",
            true,
            Verdict::Vacuous,
            Antecedent::Disabled,
        ),
    ] {
        let mut items = items(&format!(
            "assume property (@(posedge clk) ##1 r);
             assert property (@(posedge clk) disable iff (r) {body});"
        ));
        let property = &mut items[1].property;
        let empty = match &mut property.body {
            Body::Sequence(sequence) => sequence,
            Body::Implication { antecedent, .. } if clear_antecedent => antecedent,
            Body::Implication { consequent, .. } => consequent,
            Body::Composed(_) => unreachable!(),
        };
        empty.terms.clear();
        assert_eq!(
            property.evaluate(&trace).unwrap(),
            [first_verdict, Verdict::Vacuous],
            "{body}"
        );
        let result = single(check(&case.netlist(), &items, &options));
        assert!(
            matches!(result, Assertion::BoundedPass { antecedent, .. } if antecedent == expected),
            "{body}: {result:?}"
        );
    }
}

/// An empty consequent built in Rust is timed as overlapping, which must not
/// drop the empty match that `|=>` starts it on.
#[test]
fn an_empty_match_under_non_overlapping_reaches_an_empty_consequent() {
    let case = Case::new(PAIR);
    let mut items = items("cover property (@(posedge clk) en[*0] |=> en);");
    let Body::Implication { consequent, .. } = &mut items[0].property.body else {
        unreachable!()
    };
    consequent.terms.clear();
    let mut trace = Trace::new(1);
    trace.add_bit("en", &[false]).unwrap();
    assert_eq!(
        items[0].property.evaluate(&trace).unwrap(),
        [Verdict::Holds]
    );
    let options = Options::default();
    let report = check(&case.netlist(), &items, &options);
    let Report::Checked {
        covers: Some(covers),
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert!(
        matches!(covers.results[..], [Cover::Reached { .. }]),
        "{report:?}"
    );
}

#[test]
fn an_empty_antecedent_starts_a_failing_consequent_at_the_implication_offset() {
    let case = Case::new(PAIR);
    for (arrow, cycle) in [("|->", 0), ("|=>", 1)] {
        let mut items = one(&format!("1'b0 {arrow} 1'b0"));
        let Body::Implication { antecedent, .. } = &mut items[0].property.body else {
            unreachable!()
        };
        antecedent.terms.clear();
        let options = Options {
            depth: cycle,
            ..Options::default()
        };
        let result = single(check(&case.netlist(), &items, &options));
        assert!(
            matches!(result, Assertion::Violated { start: 0, cycle: tick, .. } if tick == cycle)
        );
        case.replay(&result, &items, &options);
    }
}

#[test]
fn both_checkers_reject_invalid_delays_and_repetitions_in_public_properties() {
    let case = Case::new(PAIR);
    let options = Options {
        depth: 2,
        ..Options::default()
    };
    for (body, delay, kind) in [
        (
            "1'b0",
            Delay {
                min: 2,
                max: Some(1),
            },
            ErrorKind::Syntax,
        ),
        (
            "1'b0",
            Delay {
                min: 0,
                max: Some(1024),
            },
            ErrorKind::Limit,
        ),
        (
            "##[0:31] 1'b1 |-> 1'b0",
            Delay {
                min: 0,
                max: Some(32),
            },
            ErrorKind::Limit,
        ),
    ] {
        let mut items = one(body);
        let property = &mut items[0].property;
        let sequence = match &mut property.body {
            Body::Sequence(sequence) => sequence,
            Body::Implication { consequent, .. } => consequent,
            Body::Composed(_) => unreachable!(),
        };
        sequence.terms[0].delay = delay;
        checkers_refuse(&case, &mut items, &options, kind);
    }
    // A repetition is checked the same way, with the line of its term.
    for (body, repetition, kind) in [
        (
            "1'b0",
            Repetition {
                kind: RepetitionKind::Goto,
                min: 0,
                max: Some(2),
            },
            ErrorKind::Unsupported(Construct::Repetition),
        ),
        (
            "1'b0",
            Repetition {
                kind: RepetitionKind::Consecutive,
                min: 2,
                max: Some(1),
            },
            ErrorKind::Syntax,
        ),
        (
            "1'b0",
            Repetition {
                kind: RepetitionKind::Consecutive,
                min: 1,
                max: Some(1025),
            },
            ErrorKind::Limit,
        ),
        (
            "##[0:31] 1'b1 |-> 1'b1",
            Repetition {
                kind: RepetitionKind::Consecutive,
                min: 1,
                max: Some(33),
            },
            ErrorKind::Limit,
        ),
        (
            "1'b1[*1:31] |-> 1'b1[*1:33]",
            Repetition {
                kind: RepetitionKind::Consecutive,
                min: 1,
                max: Some(34),
            },
            ErrorKind::Limit,
        ),
    ] {
        let mut items = one(body);
        let property = &mut items[0].property;
        let sequence = match &mut property.body {
            Body::Sequence(sequence) => sequence,
            Body::Implication { consequent, .. } => consequent,
            Body::Composed(_) => unreachable!(),
        };
        sequence.terms[0].repetition = repetition;
        checkers_refuse(&case, &mut items, &options, kind);
    }
}

/// A property built in Rust with an invalid delay or repetition gives the
/// same error in the evaluator, read back from its printed form, and as a
/// diagnostic in both directives.
fn checkers_refuse(case: &Case, items: &mut [Item], options: &Options<'_>, kind: ErrorKind) {
    let error = items[0].property.evaluate(&Trace::new(3)).unwrap_err();
    assert_eq!(error.kind, kind);
    assert_eq!(
        items[0].property.evaluate(&Trace::new(0)).unwrap_err(),
        error
    );
    assert_eq!(parse(&items[0].to_string()).unwrap_err(), error);
    let report = check(&case.netlist(), items, options);
    let Assertion::Unknown { diagnostics, .. } = single(report) else {
        panic!("invalid delay or repetition accepted: {error}");
    };
    assert_eq!(diagnostics[0].kind, DiagnosticKind::Property);
    assert_eq!(diagnostics[0].detail, error.to_string());

    items[0].directive = Directive::Assume;
    let report = check(&case.netlist(), items, options);
    assert!(matches!(report, Report::Unknown { diagnostics, .. }
        if diagnostics[0].detail == error.to_string()));
}

/// A verdict without its witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expected {
    Passed,
    Violated(usize),
    Contradictory(usize),
}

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

fn shape(report: &Assertion) -> Expected {
    match report {
        Assertion::BoundedPass { .. } => Expected::Passed,
        Assertion::Violated { cycle, .. } => Expected::Violated(*cycle),
        Assertion::ContradictoryAssumptions { cycle, .. } => Expected::Contradictory(*cycle),
        Assertion::Unknown { .. } => panic!("unexpected binding error: {report:?}"),
    }
}

/// One netlist in the gate cells.
struct Case {
    design: Design,
    cells: Library,
    /// What [`RESET`] gives each register it sets, found once: the
    /// simulator looks it up by trying every input and state otherwise.
    reset_values: Values,
    /// Whether the flip-flops are behind clock gates on `clk`, for the
    /// simulator to step them.
    clock_gated: bool,
}

impl Case {
    fn new(source: &str) -> Self {
        Self::with_cells(
            source,
            Library::parse(CELLS).expect("the library parses"),
            false,
        )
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
        let cells = Library::parse(&format!(
            "library ( all ) {{{}\n{}\n{}}}",
            body(GOLD_CELLS),
            body(CELLS),
            body(CLOCK_GATE_CELLS)
        ))
        .expect("the merged library parses");
        Self::with_cells(source, cells, true)
    }

    fn with_cells(source: &str, cells: Library, clock_gated: bool) -> Self {
        let design = Design::parse(source).expect("the netlist parses");
        let case = Self {
            design,
            cells,
            reset_values: Values::new(),
            clock_gated,
        };
        let values = case.reset_values_of(Some(("rst_n", false)));
        Self {
            reset_values: values,
            ..case
        }
    }

    /// The value the reset `level` gives each register it sets, by name.
    fn reset_values_of(&self, level: Option<(&str, bool)>) -> Values {
        let Some(level) = level else {
            return Values::new();
        };
        let blank = self.simulator();
        let set = blank.reset_values(level);
        blank
            .flip_flops()
            .into_iter()
            .filter_map(|(index, name)| Some((name, sized(&[set[index]?]))))
            .collect()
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

    fn run(&self, source: &str, reset: Option<Reset<'_>>, depth: usize) -> Assertion {
        single(self.batch(source, reset, depth))
    }

    fn batch(&self, source: &str, reset: Option<Reset<'_>>, depth: usize) -> Report {
        self.batch_items(&items(source), reset, depth)
    }

    /// The same, on items given as read. A violation of an item that names
    /// the nets of the top module is replayed on the simulator; one of an
    /// item below the top module is judged by the trace of
    /// `tests/sva_trace.rs`.
    fn batch_items(&self, items: &[Item], reset: Option<Reset<'_>>, depth: usize) -> Report {
        let options = Options {
            max_results: 100,
            depth,
            reset,
            limits: limits(),
            budget: None,
            ..Options::default()
        };
        let report = check(&self.netlist(), items, &options);
        if let Report::Checked { results, .. } | Report::ContradictoryAssumptions { results, .. } =
            &report
        {
            for result in results {
                if let Assertion::Violated { property, .. } = result {
                    if items[*property].expansion().is_none() {
                        self.replay(result, items, &options);
                    }
                }
            }
        }
        report
    }

    fn simulator(&self) -> Simulator<'_> {
        let simulator = Simulator::new(self.module(), &self.cells);
        if self.clock_gated {
            simulator.on_clock("clk", false)
        } else {
            simulator
        }
    }

    /// The values the items read over the witness.
    fn trace<'i>(
        &self,
        items: impl IntoIterator<Item = &'i Item>,
        initial: &Values,
        reset: Option<(&str, bool)>,
        cycles: &[Values],
    ) -> formal_lec::sva::Trace {
        let mut start = match reset {
            Some(("rst_n", false)) => self.reset_values.clone(),
            Some(level) => self.reset_values_of(Some(level)),
            None => Values::new(),
        };
        start.extend(
            initial
                .iter()
                .map(|(name, value)| (name.clone(), value.clone())),
        );
        let mut simulator = self.simulator().started(&start, reset);
        let mut recorder = Recorder::new(self.module(), items);
        for inputs in cycles {
            recorder.step(&mut simulator, inputs.clone());
        }
        recorder.trace()
    }

    /// Replays a witness on the simulator: the reset is held as given, the
    /// assumptions hold in every cycle up to the reported one, no assertion
    /// fails earlier, and the attempt the report names fails where it says.
    fn replay(&self, report: &Assertion, items: &[Item], options: &Options<'_>) {
        let Assertion::Violated {
            cycle,
            property,
            label,
            inline,
            property_name,
            start,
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
        assert_eq!(label, &items[*property].label, "{report:?}");
        assert_eq!(inline, &items[*property].inline, "{report:?}");
        assert_eq!(property_name, &items[*property].property_name, "{report:?}");
        assert_eq!(items[*property].directive, Directive::Assert, "{report:?}");
        for (n, inputs) in cycles.iter().enumerate() {
            if let Some(reset) = options.reset.filter(|reset| n < reset.cycles) {
                assert_eq!(
                    inputs[reset.input],
                    sized(&[reset.polarity == Polarity::ActiveHigh]),
                    "the reset is held in cycle {n}: {report:?}"
                );
            }
        }
        let assumptions = items
            .iter()
            .filter(|item| item.directive == Directive::Assume);
        let trace = self.trace(
            assumptions
                .clone()
                .chain(std::iter::once(&items[*property])),
            initial,
            initial_reset_level(options.reset),
            cycles,
        );
        for item in assumptions {
            for (attempt, verdict) in item
                .property
                .evaluate(&trace)
                .unwrap()
                .into_iter()
                .enumerate()
            {
                assert!(
                    !matches!(verdict, Verdict::Fails { tick } if tick <= *cycle),
                    "{item} fails from {attempt}: {report:?}"
                );
            }
        }
        for verdict in items[*property].property.evaluate(&trace).unwrap() {
            if let Verdict::Fails { tick } = verdict {
                assert!(tick >= *cycle, "{report:?}");
            }
        }
        assert_eq!(
            items[*property].property.evaluate(&trace).unwrap()[*start],
            Verdict::Fails { tick: *cycle },
            "{report:?}"
        );
    }

    /// Every trace of `length` cycles, judged by the evaluator: for each
    /// item, the cycles in which some attempt of it fails.
    fn judge(&self, items: &[Item], reset: Option<Reset<'_>>, length: usize) -> Vec<Judged> {
        let module = self.module();
        let level = initial_reset_level(reset);
        // Every register, free or set by the reset, so that no trace start
        // looks the reset value up again.
        let set: Values = self.reset_values_of(level);
        let blank = self.simulator();
        let registers: Vec<(String, Option<bool>)> = blank
            .registers()
            .into_iter()
            .map(|name| {
                let value = set.get(&name).map(|value| digits(value, 1)[0]);
                (name, value)
            })
            .collect();
        // These properties share a sampling event. An external clock has no
        // corresponding port, so every primary input then carries data.
        let empty_recorder = Recorder::new(module, items);
        let clock = empty_recorder.clock.map(|(port, _)| port);
        let ports: Vec<(&str, usize)> = module
            .inputs()
            .filter(|net| Some(net.name()) != clock)
            .map(|net| (net.name(), net.width()))
            .collect();
        let width: usize = ports.iter().map(|(_, width)| width).sum();
        let free: Vec<usize> = registers
            .iter()
            .enumerate()
            .filter_map(|(index, (_, set))| set.is_none().then_some(index))
            .collect();
        let mut judged = Vec::new();
        for values in 0..1usize << free.len() {
            let initial: Values = registers
                .iter()
                .enumerate()
                .map(|(index, (name, set))| {
                    let value = set.unwrap_or_else(|| {
                        let bit = free
                            .iter()
                            .position(|&free| free == index)
                            .expect("a free register");
                        values >> bit & 1 == 1
                    });
                    (name.clone(), sized(&[value]))
                })
                .collect();
            for sequence in 0..1usize << (width * length) {
                let mut simulator = self.simulator().started(&initial, level);
                let mut recorder = empty_recorder.clone();
                for n in 0..length {
                    let inputs = assignment(
                        &ports,
                        sequence,
                        n * width,
                        reset.filter(|reset| n < reset.cycles),
                    );
                    recorder.step(&mut simulator, inputs);
                }
                let trace = recorder.trace();
                let fails = items
                    .iter()
                    .map(|item| {
                        let mut fails = vec![false; length];
                        for verdict in item.property.evaluate(&trace).unwrap() {
                            if let Verdict::Fails { tick } = verdict {
                                fails[tick] = true;
                            }
                        }
                        fails
                    })
                    .collect();
                judged.push(Judged { fails });
            }
        }
        judged
    }
}

/// A trace column retains the declared width and order for the evaluator.
#[derive(Clone)]
struct RecordedNet<'a> {
    net: &'a Net,
    /// The offset and simulator bit of each bit read by at least one item.
    selected: Vec<(usize, Bit)>,
    values: Vec<Vec<bool>>,
}

#[derive(Clone)]
struct Recorder<'a> {
    /// A declared sampling input and its level immediately before the edge.
    clock: Option<(&'a str, bool)>,
    columns: Vec<RecordedNet<'a>>,
    ticks: usize,
}

impl<'a> Recorder<'a> {
    fn new<'i>(module: &'a Module, items: impl IntoIterator<Item = &'i Item>) -> Self {
        let mut items = items.into_iter().peekable();
        let clock = items.peek().and_then(|item| {
            let port = module
                .inputs()
                .find(|net| net.name() == item.property.clock)?;
            Some((port.name(), item.property.edge == Edge::Negedge))
        });
        let wanted = bits_read(module, items);
        let columns = module
            .nets()
            .iter()
            .filter_map(|net| {
                let selected: Vec<_> = net
                    .bits()
                    .enumerate()
                    .filter(|(_, bit)| wanted.contains(bit))
                    .collect();
                (!selected.is_empty()).then_some(RecordedNet {
                    net,
                    selected,
                    values: Vec::new(),
                })
            })
            .collect();
        Self {
            clock,
            columns,
            ticks: 0,
        }
    }

    /// Records the cycle under `inputs` and moves through it.
    fn step(&mut self, simulator: &mut Simulator<'_>, mut inputs: Values) {
        if let Some((port, level)) = self.clock {
            inputs.insert(port.to_owned(), sized(&[level]));
        }
        let bits = simulator.sample(&inputs);
        for column in &mut self.columns {
            // Trace takes a full binary word. Padding is outside every select
            // in these items. Every bit the evaluator can read must settle.
            let mut word = vec![false; column.net.width()];
            for &(offset, bit) in &column.selected {
                word[offset] = bits[bit.index() as usize].expect("a selected bit settles");
            }
            column.values.push(word);
        }
        self.ticks += 1;
    }

    /// The trace of the cycles recorded so far, as the evaluator reads it.
    fn trace(self) -> formal_lec::sva::Trace {
        let mut trace = formal_lec::sva::Trace::new(self.ticks);
        for column in self.columns {
            let name = column.net.name();
            match column.net.range() {
                Some(range) => trace
                    .add_bus_with_signed_bounds(name, (range.msb(), range.lsb()), column.values)
                    .expect("the trace takes the net"),
                None => {
                    let bits: Vec<bool> = column.values.iter().map(|value| value[0]).collect();
                    trace.add_bit(name, &bits).expect("the trace takes the net");
                }
            }
        }
        trace
    }
}

/// The cycles in which some attempt of each item fails, on one trace.
struct Judged {
    fails: Vec<Vec<bool>>,
}

/// The inputs of one cycle of `sequence`: a bit per input bit, the reset
/// held at its level while `reset` names it.
fn assignment(
    ports: &[(&str, usize)],
    sequence: usize,
    offset: usize,
    reset: Option<Reset<'_>>,
) -> Values {
    let mut inputs = Values::new();
    let mut offset = offset;
    for &(name, width) in ports {
        let held = reset.filter(|reset| reset.input == name);
        let bits: Vec<bool> = (0..width)
            .map(|bit| match held {
                Some(reset) => reset.polarity == Polarity::ActiveHigh,
                None => sequence >> (offset + bit) & 1 == 1,
            })
            .collect();
        inputs.insert(name.to_owned(), sized(&bits));
        offset += width;
    }
    inputs
}

/// The verdicts the exhaustive search gives at each depth from 0 to `depth`:
/// a trace meets the assumptions up to a cycle when no attempt of one fails
/// there or earlier.
fn expected(judged: &[Judged], assertion: usize, assumes: &[usize], depth: usize) -> Vec<Expected> {
    (0..=depth)
        .map(|depth| {
            for cycle in 0..=depth {
                let meets = |trace: &Judged| {
                    assumes
                        .iter()
                        .all(|&item| trace.fails[item][..=cycle].iter().all(|fails| !fails))
                };
                let traces: Vec<&Judged> = judged.iter().filter(|trace| meets(trace)).collect();
                if traces.is_empty() {
                    return Expected::Contradictory(cycle);
                }
                if traces.iter().any(|trace| trace.fails[assertion][cycle]) {
                    return Expected::Violated(cycle);
                }
            }
            Expected::Passed
        })
        .collect()
}

/// The disable condition and the terms of the sequences of a property.
fn expressions(item: &Item) -> Vec<&Expr> {
    let mut sequences = Vec::new();
    match &item.property.body {
        Body::Sequence(sequence) => sequences.push(sequence),
        Body::Implication {
            antecedent,
            consequent,
            ..
        } => sequences.extend([antecedent, consequent]),
        Body::Composed(property) => property_chains(property, &mut sequences),
    }
    item.property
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

fn property_chains<'a>(property: &'a PropertyExpr, found: &mut Vec<&'a formal_lec::sva::Sequence>) {
    match property {
        PropertyExpr::Sequence(sequence) => sequence_chains(sequence, found),
        PropertyExpr::Implication {
            antecedent,
            consequent,
            ..
        } => {
            sequence_chains(antecedent, found);
            property_chains(consequent, found);
        }
        PropertyExpr::Not(inner) => property_chains(inner, found),
        PropertyExpr::And(of) | PropertyExpr::Or(of) => {
            of.iter().for_each(|part| property_chains(part, found))
        }
        other => panic!("not one of the composed bodies here: {other}"),
    }
}

fn sequence_chains<'a>(sequence: &'a SequenceExpr, found: &mut Vec<&'a formal_lec::sva::Sequence>) {
    match sequence {
        SequenceExpr::Chain(chain) => found.push(chain),
        SequenceExpr::Concat(parts) => parts
            .iter()
            .for_each(|(_, part)| sequence_chains(part, found)),
        SequenceExpr::And(of) | SequenceExpr::Intersect(of) | SequenceExpr::Or(of) => {
            of.iter().for_each(|part| sequence_chains(part, found))
        }
        other => panic!("not one of the composed bodies here: {other}"),
    }
}

/// The union of bit selects, part selects and whole-net reads in the items.
fn bits_read<'a>(module: &Module, items: impl IntoIterator<Item = &'a Item>) -> BTreeSet<Bit> {
    let mut bits = BTreeSet::new();
    for item in items {
        for expr in expressions(item) {
            visit(expr, &mut |expr| {
                let ExprKind::Net { name, select } = expr.kind() else {
                    return;
                };
                let net = module.net(name).expect("a net a property names");
                if let Some(select) = *select {
                    let (a, b) = match select {
                        Select::Bit(i) => (i, i),
                        Select::Part(a, b) => (a, b),
                    };
                    for index in a.min(b)..=a.max(b) {
                        let index = i32::try_from(index).expect("a Verilog index");
                        bits.insert(net.bit(index).expect("the selected bit exists"));
                    }
                } else {
                    bits.extend(net.bits());
                }
            });
        }
    }
    bits
}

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

/// Checks every property of `bodies` alone, as an assertion, at each depth
/// up to `max`, against the exhaustive search.
fn against_exhaustive(case: &Case, reset: Option<Reset<'_>>, bodies: &[&str], max: usize) {
    let all: Vec<Item> = bodies.iter().flat_map(|body| one(body)).collect();
    let judged = case.judge(&all, reset, max + 1);
    for (index, body) in bodies.iter().enumerate() {
        let items = one(body);
        let expected = expected(&judged, index, &[], max);
        for (depth, expected) in expected.into_iter().enumerate() {
            let options = Options {
                max_results: 100,
                depth,
                reset,
                limits: limits(),
                budget: None,
                ..Options::default()
            };
            let report = single(check(&case.netlist(), &items, &options));
            if matches!(report, Assertion::Violated { .. }) {
                case.replay(&report, &items, &options);
            }
            assert_eq!(
                shape(&report),
                expected,
                "{body} at depth {depth}: {report:?}"
            );
        }
    }
}

#[test]
fn every_operator_on_the_counter_matches_an_exhaustive_search() {
    against_exhaustive(
        &Case::new(COUNTER),
        Some(RESET),
        &[
            "en",
            "!en",
            "~count[0]",
            "~count",
            "~(count & 4'b0101)",
            "en && wrap",
            "en || wrap",
            "!en || wrap",
            "count[1] & count[2]",
            "count[1] | count[2]",
            "count[1] ^ count[2]",
            "count[1:0] & 2'b01",
            "count == 4'b0011",
            "count != 4'h3",
            "count == 4'd7",
            "count[3:2] == 2'b01",
            "count[2:1] != 2'o2",
            "count[0]",
            "(en | wrap) & !wrap",
            "1'b1",
            "1'b0",
            "4'b0",
            "1'b0 || en",
            "$past(en)",
            "$past(1'b1)",
            "$past(count, 2) == 4'd0",
            "$past(en) == 1'b0",
            "$rose(en)",
            "$fell(en)",
            "$rose(count)",
            "$fell(count[3])",
            "!$past(en)",
            "$past($past(en))",
            "$rose($past(en))",
            "en ##1 !en",
            "en ##0 wrap",
            "##2 en",
            "##0 en",
            "en ##1 en ##1 !en",
            "##1 en ##1 en",
            "en |-> !wrap",
            "en |=> !en",
            "en ##1 !en |-> count == $past(count)",
            "en |-> ##2 !wrap",
            "wrap |-> ##1 !wrap",
            "$rose(en) |=> $fell(en)",
            "$fell(rst_n) |-> count == 4'd0",
            "$past(en) |-> en",
            "count == 4'd3 |-> ##2 count == 4'd5",
            "count[1:0] == 2'b11 |-> count[3:2] == 2'b00",
            "en & count == 4'd15 |=> count == 4'd0",
            "en |-> $past(en)",
            "$rose(en) |-> 1'b0",
            "$fell(en) |-> 1'b0",
            "$past(en) |-> 1'b0",
            "1'b1 |-> $past(en) == 1'b0",
            "1'b1 |-> !($past(en) && 1'b0)",
            "##4294967295 en",
            "en ##4294967295 en |-> !wrap",
            "$past(en, 4294967295) |-> !wrap",
        ],
        4,
    );
}

#[test]
fn every_operator_on_the_pipe_and_the_pair_matches_an_exhaustive_search() {
    let bodies = [
        "d",
        "!d",
        "d && q",
        "d || r1",
        "r0 & r0n",
        "d ^ r0",
        "differ | both",
        "$past(d)",
        "$past(q, 2)",
        "$rose(r0)",
        "$fell(r1)",
        "$rose(r0n)",
        "##1 q",
        "d ##1 r0 ##1 r1 ##1 q",
        "d |-> r0",
        "d |=> r0",
        "r0 |-> q",
        "r0 |=> q",
        "r0 ##1 r1 |-> q",
        "d |-> ##2 q",
        "$past(r0) |-> r1",
        "$fell(d) |=> r0",
    ];
    against_exhaustive(&Case::new(PIPE), Some(RESET), &bodies, 4);
    against_exhaustive(&Case::new(PIPE), None, &bodies, 4);
    let bodies = [
        "en",
        "keep",
        "count",
        "!count",
        "count == 2'b11",
        "count != 2'b00",
        "count[0] & count[1]",
        "count[0] | en",
        "count ^ 2'b01",
        "full |-> step == keep",
        "step |-> full && keep",
        "$past(count) == 2'b01",
        "$rose(count[1])",
        "$fell(count[0])",
        "en |=> count == $past(count)",
        "!en |=> count == $past(count, 1)",
        "en ##1 !en |=> count == $past(count, 2)",
        "count == 2'b11 |-> ##1 count == 2'b00",
        "keep |-> step",
        "$rose(en) |-> count[0] == $past(count[0])",
    ];
    against_exhaustive(&Case::new(PAIR), None, &bodies, 4);
}

#[test]
fn delay_ranges_match_an_exhaustive_search() {
    against_exhaustive(
        &Case::new(COUNTER),
        Some(RESET),
        &[
            "##[1:2] en",
            "##[0:2] !en",
            "en ##[1:1] !en",
            "en ##[1:3] !en",
            "en ##[1:2] !en ##[1:2] en",
            "en ##[0:1] en ##[0:1] !en",
            "en ##[2:3] wrap ##[0:2] en",
            "en |-> ##[1:3] !en",
            "en |=> ##[0:2] en",
            "en ##[1:3] !en |-> count == $past(count)",
            "en ##[1:2] !en |=> count == $past(count)",
            "count == 4'd3 |-> ##[1:2] count == 4'd5",
            "count == 4'd3 |-> ##[1:2] count == 4'd4",
            "count == 4'd3 |-> ##[2:2] count == 4'd5",
            "count == 4'd2 |-> ##[1:2] count == 4'd4",
            "en ##[1:2] en |-> count == $past(count, 2)",
            "$rose(en) |=> ##[0:1] !en",
            "wrap |-> ##[0:2] !wrap",
            "##[1:2] en ##[0:2] !en |=> count == $past(count)",
            "en |-> ##[1:2] !wrap",
            "en ##[1:2] wrap |-> 1'b0",
            "$past(en) |-> ##[0:1] en",
            "1'b1 ##[0:2] 1'b1 ##[0:2] 1'b0",
            "1'b1 ##[0:5] 1'b1 ##[0:5] 1'b0",
            "1'b1 ##[0:5] 1'b1 ##[0:5] 1'b1",
            "1'b1 ##[0:7] 1'b0",
            "1'b1 ##[1:4] 1'b0",
            "1'b1 ##[2:4] 1'b0",
            "en ##[0:5] !en ##[0:5] !en",
            "##[3:3] 1'b0 ##[0:1] 1'b0",
            "##[0:5] !en ##[0:5] en ##[0:5] 1'b0",
        ],
        4,
    );
    let bodies = [
        "d ##[1:2] r0",
        "d ##[0:1] r0 |-> q",
        "d |-> ##[1:2] q",
        "d |-> ##[2:3] q",
        "d |=> ##[1:2] q",
        "d ##[1:2] d |=> r0",
        "r0 ##[0:2] r1 |-> q",
        "$fell(d) |=> ##[0:1] r0",
    ];
    against_exhaustive(&Case::new(PIPE), Some(RESET), &bodies, 4);
    against_exhaustive(&Case::new(PIPE), None, &bodies, 4);
    against_exhaustive(
        &Case::new(PAIR),
        None,
        &[
            "en ##[1:2] !en",
            "en ##[1:3] !en",
            "count == 2'b11 |-> ##[1:2] count == 2'b01",
            "count == 2'b11 |-> ##[1:2] count == 2'b11",
            "count == 2'b11 |=> ##[1:3] count == 2'b00",
            "en ##[1:2] !en |-> count == $past(count)",
            "en ##[0:2] !en |=> count == $past(count, 2)",
            "full |-> ##[0:1] step",
            "$rose(en) |-> ##[1:2] count[0]",
        ],
        4,
    );
}

#[test]
fn repetitions_match_an_exhaustive_search() {
    against_exhaustive(
        &Case::new(COUNTER),
        Some(RESET),
        &[
            "en[*2]",
            "en[*3]",
            "!en[*2]",
            "!en[*3]",
            "en && wrap[*2]",
            "en[*2:3]",
            "en[*1:3] ##1 !en",
            "en[*2:3] ##1 !en",
            "##[1:2] en[*2]",
            "##[0:1] !en[*2:3]",
            "en ##[1:2] !en[*2]",
            "en ##[1:2] !en[*2:3]",
            "en[*2] |-> !wrap",
            "en[*3] |-> !wrap",
            "en[*2] |=> !wrap",
            "en[*1:2] |-> count == $past(count)",
            "en[*2:3] |-> count == $past(count)",
            "en[*2:3] |=> count == $past(count)",
            "en ##[1:2] !en[*2:3] |-> count == $past(count)",
            "en ##[1:2] !en[*2:3] |=> count == $past(count)",
            "en |-> !en[*2]",
            "en |=> !en[*2]",
            "en |=> !en[*2] ##1 en",
            "en |-> ##[0:1] !en[*2]",
            "en |-> ##[1:2] !en[*2:3] ##1 en",
            "count == 4'd3 |-> ##[1:2] count[*2]",
            "count == 4'd3 ##1 wrap[*1:2] |-> 1'b0",
            "$rose(en)[*2] |-> 1'b0",
            "$rose(en) |-> en[*2]",
            "$fell(en) |=> !en[*2:3]",
            "$past(en)[*2] |-> !wrap",
            "$past(en)[*1:2] |-> !wrap",
            "1'b1[*3] ##1 1'b0",
            "1'b1[*2:3] ##1 1'b0",
            "1'b1[*2:4] ##1 1'b0",
            "1'b1 ##[0:1] 1'b1[*2:4] ##[0:1] 1'b0",
            "1'b1 ##[0:1] 1'b1[*1:2] ##[0:1] 1'b1[*1:2] ##[0:1] 1'b0",
            "##[3:3] 1'b1[*2] ##[0:1] 1'b0",
            "en[*1024]",
            "en[*1:1024] |-> !wrap",
            "en ##[0:31] !en[*1:32]",
            // No count near 2^32 is reached within the depth: the attempt
            // stays pending, in bounded work. A range up to 2^32 is a limit
            // error, as `en[*1:1024]` is the widest range accepted.
            "en[*4294967295]",
            "en[*4294967294:4294967295]",
            "##[1:2] en[*4294967295]",
            "en[*4294967295] |-> !wrap",
            "en |-> !en[*4294967295]",
            "en ##1 en[*4294967295] |=> !wrap",
            "disable iff (en) en[*4294967295] ##1 !en",
        ],
        4,
    );
    let bodies = [
        "d[*2]",
        "d[*3]",
        "d[*2:3]",
        "d[*1:2] ##1 r0",
        "d[*2] |=> r0",
        "d[*2] |-> r0",
        "d[*2] |-> q",
        "d |-> d[*2]",
        "d |-> ##[0:1] r0[*2]",
        "d ##[1:2] d[*2:3] |=> r0",
        "d[*2:3] ##1 r0 |-> q",
        "r0[*2] |-> q",
        "$fell(d)[*2] |=> r0",
        "disable iff (d) d[*2] |=> r0",
        "disable iff (q) r0[*1:2] |-> q",
        "disable iff ($rose(d)) d ##[1:2] r0[*2]",
    ];
    against_exhaustive(&Case::new(PIPE), Some(RESET), &bodies, 4);
    against_exhaustive(&Case::new(PIPE), None, &bodies, 4);
    against_exhaustive(
        &Case::new(PAIR),
        None,
        &[
            "en[*2]",
            "en[*2:3] ##1 !en",
            "en[*2:3] |-> count == $past(count)",
            "en[*2:3] |=> count == $past(count)",
            "en[*2] ##1 !en |-> count == $past(count)",
            "en ##[0:2] !en[*1:3] |=> count == $past(count, 2)",
            "count == 2'b11 |-> ##[0:1] count[*1:2]",
            "count == 2'b11 |-> ##[1:2] count[*2:3]",
            "full |-> step[*1:2]",
            "$rose(en) |-> count[0][*2:3]",
            "disable iff (keep) en[*2] |-> step",
            "disable iff (count == 2'b11) count == 2'b11[*2:3] |=> count == 2'b11",
            "disable iff ($past(en)) en[*1:3] |-> count == $past(count)",
            "disable iff (en) en[*2:3] ##1 !en ##1 !en",
        ],
        4,
    );
}

#[test]
fn zero_goto_and_non_consecutive_repetitions_match_an_exhaustive_search() {
    against_exhaustive(
        &Case::new(COUNTER),
        Some(RESET),
        &[
            "en[->1]",
            "en[->2] ##1 wrap",
            "!en[=1] ##1 en",
            "en[=2] ##0 !en",
            "en[*0:2] ##1 !en",
            "en ##1 !en[*0:2] ##1 en",
            "en ##0 !wrap[*0:1] ##0 en",
            "en ##2 wrap[*0] ##1 !en",
            "##1 en[*0:2] ##2 en",
            "en |-> !en[->1] ##1 en",
            "en |=> en[=1] ##1 !en",
            "en[->1] |-> count == $past(count)",
            "en[->2] |=> !en",
            "en[=1] |-> count == 4'd0",
            "en[=1:2] |=> count != 4'd0",
            "en[*0:2] |-> count == $past(count)",
            "en[*0:2] |=> count == $past(count)",
            "en[*0] |=> !en",
            "en[*0:1] ##2 wrap[*0:1] |-> !en[=1]",
            "$rose(en)[->2] |-> 1'b0",
            "en ##[0:2] !en[->1:2] |=> en[*0:2] ##1 !en",
            // The older forms through the same state machines.
            "1'b1[*0] ##1 en ##[1:2] !en[*2] |-> !wrap",
            "1'b1[*0:1] ##1 en[*2:3] ##1 !en",
            "en[->4000000000]",
            "en[=4000000000] |-> !wrap",
            "##4294967295 en[->1]",
            "en[*0:1023] ##1 !en",
            "disable iff (en) !en[->1] ##1 1'b0",
            "disable iff (en) en[=1] |-> 1'b0",
            "disable iff ($past(en)) en[*0:2] |=> !en[->1]",
            // Unknown at the first cycles: neither counted nor waited through.
            "$past(en)[->1]",
            "$past(en)[=1]",
            "$past(en, 2)[->1:2] ##1 !en",
            "$past(en)[=1:2] |-> wrap",
            "##1 $past(en, 3)[->1] |=> en",
            "en |-> $past(en, 2)[=1]",
        ],
        5,
    );
    let bodies = [
        "d[->1] |-> r0",
        "d[->2] |=> r0",
        "d[=1] |-> q",
        "d[=1:2] ##1 r0 |-> q",
        "d[*0:2] ##1 r0 |=> q",
        "d[*0:2] |=> r0",
        "d |-> r0[->1] ##1 !q",
        "d |=> r0[=1] ##1 q",
        "d ##1 r0[*0:2] ##1 q",
        "disable iff (q) d[=1] |-> r0",
    ];
    against_exhaustive(&Case::new(PIPE), Some(RESET), &bodies, 5);
    against_exhaustive(&Case::new(PIPE), None, &bodies, 5);
    against_exhaustive(
        &Case::new(PAIR),
        None,
        &[
            "en[->2] |-> count == $past(count)",
            "en[=1] |=> count == $past(count)",
            "en ##1 !en[*0:2] |=> count == $past(count, 2)",
            "count == 2'b11 |-> en[->1] ##1 count == 2'b00",
            "disable iff (keep) en[=1] |-> step",
        ],
        5,
    );
}

#[test]
fn a_disable_condition_matches_an_exhaustive_search() {
    against_exhaustive(
        &Case::new(COUNTER),
        Some(RESET),
        &[
            "disable iff (!rst_n) en |-> !wrap",
            "disable iff (rst_n) en |-> !wrap",
            "disable iff (!rst_n) en |=> count == $past(count)",
            "disable iff (en) en |-> 1'b0",
            "disable iff (en) en |=> 1'b0",
            "disable iff (en) !en ##1 en",
            "disable iff (!en) en ##1 !en",
            "disable iff ($past(en)) en |-> !wrap",
            "disable iff ($past(en, 4294967295)) en |-> 1'b0",
            "disable iff ($rose(en)) en ##1 !en",
            "disable iff ($fell(en)) en ##1 !en",
            "disable iff (count == 4'd2) en ##2 !en",
            "disable iff (count == 4'd2) en ##2 !en ##1 en",
            "disable iff (count[1]) 1'b1 ##2 1'b0",
            "disable iff (1'b1) !wrap",
            "disable iff (1'b1) wrap & count == 4'd14 |-> 1'b0",
            "disable iff (1'b0) !wrap",
            "disable iff (1'b0) en |-> 1'b0",
            "disable iff (count == 4'd15) wrap |-> 1'b0",
            "disable iff (count == 4'd15) en |-> 1'b0",
            "disable iff (wrap) en ##[1:2] !wrap",
            "disable iff (en) en |-> ##[1:2] 1'b0",
            "disable iff (!en) en ##[1:3] !en ##[1:3] !en",
            "disable iff (count == 4'd0) count == 4'd0 |-> ##[0:1] 1'b0",
            "disable iff (en) en[*2] ##1 !en",
            "disable iff (!en) en[*3] |-> !wrap",
            "disable iff (wrap) en ##[1:2] !en[*2:3]",
            "disable iff (count[1]) 1'b1[*3] ##1 1'b0",
            "disable iff (count == 4'd2) en[*2:3] ##1 !en ##1 en",
        ],
        4,
    );
    let bodies = [
        "disable iff (d) d |=> r0",
        "disable iff (!rst_n) d |=> r0",
        "disable iff (d) d ##1 d |=> r0",
        "disable iff (q) r0 |-> q",
        "disable iff (1'b1) 1'b0",
        "disable iff ($rose(d)) d ##[1:2] r0",
    ];
    against_exhaustive(&Case::new(PIPE), Some(RESET), &bodies, 4);
    against_exhaustive(&Case::new(PIPE), None, &bodies, 4);
    against_exhaustive(
        &Case::new(PAIR),
        None,
        &[
            "disable iff (en) en |-> count == $past(count)",
            "disable iff (keep) keep |-> step",
            "disable iff (count == 2'b11) count == 2'b11 |=> count == 2'b11",
            "disable iff ($past(en)) en |-> count == $past(count)",
        ],
        4,
    );
}

#[test]
fn assumptions_with_ranges_repetitions_and_a_disable_condition_match_an_exhaustive_search() {
    let case = Case::new(COUNTER);
    let all = items(
        "assume property (@(posedge clk) en ##[1:2] !en);
        assume property (@(posedge clk) en |-> ##[1:2] !en);
        assume property (@(posedge clk) disable iff (!rst_n) en |=> !wrap);
        assume property (@(posedge clk) disable iff (1'b1) 1'b0);
        assume property (@(posedge clk) disable iff (en) 1'b0);
        assume property (@(posedge clk) en[*2] ##1 !en);
        assume property (@(posedge clk) disable iff (en) en[*3] |-> !wrap);
        assume property (@(posedge clk) en |-> !en[->1] ##1 1'b0);
        assume property (@(posedge clk) en[=1] |-> en);
        assume property (@(posedge clk) disable iff (!rst_n) en[*0:1] |=> !en[*0:1] ##1 en);
        assert property (@(posedge clk) en |-> !wrap);
        assert property (@(posedge clk) !wrap);
        assert property (@(posedge clk) en ##2 !en);
        assert property (@(posedge clk) en |-> ##[1:2] !en);
        assert property (@(posedge clk) 1'b0);
        assert property (@(posedge clk) en[*2] |-> !wrap);
        assert property (@(posedge clk) en[*2:3] ##1 !en);
        assert property (@(posedge clk) disable iff (count == 4'd0) en[*3] |-> !wrap);
        assert property (@(posedge clk) en ##[1:2] !en[*2:3] |=> !wrap);
        assert property (@(posedge clk) en[->2] |-> !wrap);
        assert property (@(posedge clk) en |-> !en[->1] ##1 !wrap);
        assert property (@(posedge clk) en[=1] |=> count == $past(count));
        assert property (@(posedge clk) en[*0:2] |=> !wrap);",
    );
    let judged = case.judge(&all, Some(RESET), 5);
    for assumes in [
        &[][..],
        &[0],
        &[1],
        &[2],
        &[3],
        &[4],
        &[0, 2],
        &[1, 3, 4],
        &[2, 4],
        &[5],
        &[6],
        &[1, 5],
        &[2, 5, 6],
        &[7],
        &[8],
        &[9],
        &[1, 7, 9],
        &[5, 8],
    ] {
        let mut chosen: Vec<Item> = assumes.iter().map(|&i| all[i].clone()).collect();
        chosen.extend_from_slice(&all[10..]);
        let verdicts: Vec<_> = (10..all.len())
            .map(|index| expected(&judged, index, assumes, 4))
            .collect();
        for depth in 0..=4 {
            let options = Options {
                depth,
                reset: Some(RESET),
                limits: limits(),
                ..Options::default()
            };
            let report = check(&case.netlist(), &chosen, &options);
            let results = match report {
                Report::Checked { results, .. }
                | Report::ContradictoryAssumptions { results, .. } => results,
                Report::Unknown { .. } => panic!("{report:?}"),
            };
            assert_eq!(results.len(), verdicts.len());
            for (index, (result, expected)) in results.iter().zip(&verdicts).enumerate() {
                if let Assertion::Violated { property, .. } = result {
                    assert_eq!(*property, assumes.len() + index, "{result:?}");
                    case.replay(result, &chosen, &options);
                }
                assert_eq!(
                    shape(result),
                    expected[depth],
                    "assumes {assumes:?}, item {index} at {depth}: {result:?}"
                );
            }
        }
    }
}

#[test]
fn the_counter_violates_and_passes_at_its_hand_computed_cycles() {
    let case = Case::new(COUNTER);
    let pass = |depth, antecedent| Assertion::BoundedPass {
        property: 0,
        label: Some("a".to_owned()),
        inline: None,
        property_name: None,
        depth,
        antecedent,
        pending: None,
    };
    // `wrap` is `en` and a count of 15, which `en` held high first reaches
    // in cycle 16.
    assert_eq!(
        case.run(
            "a: assert property (@(posedge clk) en |-> !wrap);",
            Some(RESET),
            15
        ),
        pass(15, Antecedent::Matches)
    );
    let report = case.run(
        "a: assert property (@(posedge clk) en |-> !wrap);",
        Some(RESET),
        20,
    );
    assert!(
        matches!(&report, Assertion::Violated { cycle: 16, property: 0, label: Some(label), start: 16, .. } if label == "a"),
        "{report:?}"
    );
    // The counter wraps: the attempt that starts in 16 is due in 17.
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) en & count == 4'd15 |=> count == 4'd0);",
            Some(RESET),
            20
        )),
        Expected::Passed
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) en & count == 4'd15 |=> count == 4'd0);",
            Some(RESET),
            20
        ),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 20,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    // With `en` free the count holds still, so the count of 15 can stay.
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) count == 4'd15 |=> count == 4'd0);",
            Some(RESET),
            20
        )),
        Expected::Violated(17)
    );
    let report = case.run(
        "assert property (@(posedge clk) count == 4'd15 |=> count == 4'd0);",
        Some(RESET),
        20,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 17,
                start: 16,
                ..
            }
        ),
        "{report:?}"
    );
    // A bare sequence has no antecedent to match.
    assert_eq!(
        case.run("assert property (@(posedge clk) !wrap);", Some(RESET), 15),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 15,
            antecedent: Antecedent::None,
            pending: None,
        }
    );
    assert_eq!(
        shape(&case.run("assert property (@(posedge clk) !wrap);", Some(RESET), 16)),
        Expected::Violated(16)
    );
    // A leading delay: the attempt that starts in 13 reads `!wrap` in 16,
    // where it is first false.
    let report = case.run(
        "assert property (@(posedge clk) ##3 !wrap);",
        Some(RESET),
        16,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 16,
                start: 13,
                ..
            }
        ),
        "{report:?}"
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) ##3 !wrap);",
            Some(RESET),
            15
        ),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 15,
            antecedent: Antecedent::None,
            pending: None,
        }
    );
}

#[test]
fn a_consequent_due_after_the_bound_is_pending() {
    let case = Case::new(COUNTER);
    let source = "assert property (@(posedge clk) en & count == 4'd14 |=> count == 4'd0);";
    // The count of 14 is first reached in cycle 15; what the counter shows
    // in 16 is 15 or 14, never 0. Up to 15 the attempt is pending.
    assert_eq!(
        case.run(source, Some(RESET), 15),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 15,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    let report = case.run(source, Some(RESET), 16);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 16,
                start: 15,
                ..
            }
        ),
        "{report:?}"
    );
    // The same with a sequence: every attempt fails two cycles after it
    // starts, so the first failure is decided in cycle 2.
    let source = "assert property (@(posedge clk) 1'b1 ##1 1'b1 ##1 1'b0);";
    assert_eq!(
        case.run(source, Some(RESET), 1),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 1,
            antecedent: Antecedent::None,
            pending: None,
        }
    );
    let report = case.run(source, Some(RESET), 2);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 2,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
}

#[test]
fn a_pass_whose_antecedent_never_matches_is_reported_vacuous() {
    let case = Case::new(COUNTER);
    let vacuous = |depth| Assertion::BoundedPass {
        property: 0,
        label: None,
        inline: None,
        property_name: None,
        depth,
        antecedent: Antecedent::NeverMatches,
        pending: None,
    };
    // `wrap` says the count is 15, so `wrap` with a count of 14 never holds.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) wrap & count == 4'd14 |-> 1'b0);",
            Some(RESET),
            20
        ),
        vacuous(20)
    );
    // Negative control: the same assertion with a reachable antecedent
    // fails as soon as the antecedent can match.
    let report = case.run(
        "assert property (@(posedge clk) wrap & count == 4'd15 |-> 1'b0);",
        Some(RESET),
        20,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 16,
                start: 16,
                ..
            }
        ),
        "{report:?}"
    );
    // Within the bound: the count of 15 is first reached in cycle 16.
    let source = "assert property (@(posedge clk) count == 4'd15 |-> 1'b0);";
    assert_eq!(case.run(source, Some(RESET), 15), vacuous(15));
    assert_eq!(
        shape(&case.run(source, Some(RESET), 16)),
        Expected::Violated(16)
    );
    // An antecedent that reads before the first cycle is unknown there, so
    // it never matches from cycle 0.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) $past(en, 4294967295) |-> 1'b0);",
            Some(RESET),
            4
        ),
        vacuous(4)
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) en ##4294967295 en |-> 1'b0);",
            Some(RESET),
            4
        ),
        vacuous(4)
    );
    // Under an assumption that holds `en` low, `en |-> !wrap` is vacuous.
    let source =
        "assume property (@(posedge clk) !en); assert property (@(posedge clk) en |-> !wrap);";
    assert!(matches!(
        case.run(source, Some(RESET), 20),
        Assertion::BoundedPass {
            property: 1,
            antecedent: Antecedent::NeverMatches,
            ..
        }
    ));
}

#[test]
fn a_disabled_assumption_removes_no_trace() {
    let case = Case::new(COUNTER);
    // An assumption whose every attempt is disabled leaves every trace.
    let source = "assume property (@(posedge clk) disable iff (1'b1) 1'b0); assert property (@(posedge clk) 1'b0);";
    assert_eq!(
        shape(&case.run(source, Some(RESET), 4)),
        Expected::Violated(0)
    );
    // Negative control: without the condition it leaves no trace.
    let source = "assume property (@(posedge clk) 1'b0); assert property (@(posedge clk) 1'b0);";
    assert!(matches!(
        case.batch(source, Some(RESET), 4),
        Report::ContradictoryAssumptions { cycle: 0, .. }
    ));
    // The reset is low in cycle 0 and free after. The attempt of cycle 0 is
    // disabled, and the attempt of cycle 1 is too when `rst_n` stays low:
    // `en` may be high in cycle 1, where the assertion fails.
    let source = "assume property (@(posedge clk) disable iff (!rst_n) en |-> 1'b0); assert property (@(posedge clk) ##1 !en);";
    assert_eq!(
        shape(&case.run(source, Some(RESET), 1)),
        Expected::Violated(1)
    );
    // Negative control: without the condition `en` must stay low in cycle
    // 1, and no trace fails the assertion.
    let source =
        "assume property (@(posedge clk) en |-> 1'b0); assert property (@(posedge clk) ##1 !en);";
    assert_eq!(shape(&case.run(source, Some(RESET), 1)), Expected::Passed);
    // Held high in cycle 1, `rst_n` lets the assumption rule `en` high out:
    // nothing is disabled, and the assertion passes again.
    let source = "assume property (@(posedge clk) disable iff (!rst_n) en |-> 1'b0); assume property (@(posedge clk) ##1 rst_n); assert property (@(posedge clk) ##1 !en);";
    assert_eq!(shape(&case.run(source, Some(RESET), 1)), Expected::Passed);
}

#[test]
fn a_pass_whose_every_attempt_is_disabled_is_reported_vacuous() {
    let case = Case::new(COUNTER);
    let pass = |depth, antecedent| Assertion::BoundedPass {
        property: 0,
        label: None,
        inline: None,
        property_name: None,
        depth,
        antecedent,
        pending: None,
    };
    // A sequence and an implication that can only be disabled.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (1'b1) !wrap);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::Disabled)
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (1'b1) wrap & count == 4'd14 |-> 1'b0);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::Disabled)
    );
    // The reset is held in cycle 0 only: the other attempts are judged, and
    // the sequence passes on its body. Under an assumption that holds the
    // reset, every attempt is disabled.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (!rst_n) !wrap);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::None)
    );
    assert!(matches!(
        case.run(
            "assume property (@(posedge clk) !rst_n); assert property (@(posedge clk) disable iff (!rst_n) !wrap);",
            Some(RESET),
            4
        ),
        Assertion::BoundedPass {
            property: 1,
            antecedent: Antecedent::Disabled,
            ..
        }
    ));
    // Not every attempt is disabled, but each one whose antecedent can
    // match is: no attempt is judged, which is vacuous through the
    // antecedent.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (en) en |-> 1'b0);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::NeverMatches)
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (count == 4'd15) wrap |-> 1'b0);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::NeverMatches)
    );
    // Negative controls: the same bodies under a condition that disables
    // nothing are judged, and say so.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (1'b0) !wrap);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::None)
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (1'b0) wrap & count == 4'd14 |-> 1'b0);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::NeverMatches)
    );
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (1'b0) en |-> !wrap);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::Matches)
    );
    // A condition that disables some attempts and not others leaves a match
    // that counts.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) disable iff (count == 4'd15) en |-> !wrap);",
            Some(RESET),
            4
        ),
        pass(4, Antecedent::Matches)
    );
    // The JSON names the vacuous pass.
    let items = one("disable iff (1'b1) en |-> !wrap");
    let options = Options {
        max_results: 100,
        depth: 1,
        reset: Some(RESET),
        limits: limits(),
        budget: None,
        ..Options::default()
    };
    assert_eq!(
        check(&case.netlist(), &items, &options).to_json(),
        r#"{"verdict":"checked","total":1,"violated":0,"unknown":0,"truncated":false,"results":[{"verdict":"bounded_pass","property":0,"label":null,"depth":1,"antecedent":"disabled"}]}"#
    );
}

#[test]
fn a_final_disable_preserves_only_attempts_decided_while_enabled() {
    use Antecedent::{Disabled, Matches, NeverMatches};

    let case = Case::new("module m (input r, output q); assign q = r; endmodule");
    for (body, expected) in [
        ("1'b1", Antecedent::None),
        ("##[0:2] 1'b1", Antecedent::None),
        ("##1 1'b1", Disabled),
        ("1'b1 |-> 1'b1", Matches),
        ("1'b1 |=> 1'b1", Disabled),
        ("##[0:2] 1'b1 |-> 1'b1", Disabled),
        ("1'b0 ##2 1'b1 |=> 1'b0", NeverMatches),
        ("1'b1 |-> ##[0:2] 1'b1", Matches),
        // A repeated antecedent term is pending until its longest count is
        // read, so it is disabled by the condition one tick later.
        ("1'b1[*2] |-> 1'b1", Disabled),
        ("1'b1[*2] |=> 1'b1", Disabled),
        ("1'b1[*1:2] |-> 1'b1", Disabled),
        ("1'b1[*1:1] |-> 1'b1", Matches),
        ("1'b0[*2:3] ##1 1'b1 |=> 1'b0", NeverMatches),
        ("1'b1[*2:2] |-> 1'b1", Disabled),
    ] {
        let source = format!(
            "assume property (@(posedge clk) ##1 r);
             assert property (@(posedge clk) disable iff (r) {body});"
        );
        assert!(
            matches!(
                case.run(&source, None, 1),
                Assertion::BoundedPass { antecedent, .. } if antecedent == expected
            ),
            "{body}: expected {expected:?}"
        );
    }
    // A later assumption also rules out an otherwise possible early completion.
    let source = "assume property (@(posedge clk) ##1 (r && $past(r)));
                  assert property (@(posedge clk) disable iff (r) 1'b1);";
    assert!(matches!(
        case.run(source, None, 1),
        Assertion::BoundedPass {
            antecedent: Disabled,
            ..
        }
    ));
}

/// Classify a pass on one concrete trace. A disable can only abort work
/// that was still pending on the prefix immediately before it.
fn trace_vacuity(item: &Item, prefixes: &[formal_lec::sva::Trace], reset: &[bool]) -> Antecedent {
    let mut body = item.property.clone();
    body.disable = None;
    let enabled = (0..reset.len()).any(|start| match reset[start..].iter().position(|&r| r) {
        None => true,
        Some(0) => false,
        Some(offset) => {
            body.evaluate(&prefixes[start + offset - 1]).unwrap()[start] != Verdict::Pending
        }
    });
    if !enabled {
        return Antecedent::Disabled;
    }
    let formal_lec::sva::Body::Implication {
        antecedent,
        overlapping,
        ..
    } = body.body
    else {
        return Antecedent::None;
    };
    // The antecedent's non-empty matches are those of the sequence that
    // ends in `##0 1'b1`.
    let mut trigger = item.property.clone();
    trigger.body = formal_lec::sva::Body::Sequence(antecedent.clone());
    let mut last = antecedent.terms[0].clone();
    let parsed = one("1'b1").remove(0).property.body;
    let formal_lec::sva::Body::Sequence(parsed) = parsed else {
        unreachable!()
    };
    last.expr = parsed.terms[0].expr.clone();
    last.delay = Delay::fixed(0);
    last.repetition = parsed.terms[0].repetition;
    let mut matched = false;
    // An empty match of a `|=>` antecedent is one for every enabled start.
    if !overlapping {
        let mut empty = item.property.clone();
        empty.body = formal_lec::sva::Body::Implication {
            antecedent: antecedent.clone(),
            overlapping: true,
            consequent: parsed.clone(),
        };
        let only_empty = antecedent
            .terms
            .iter()
            .all(|term| term.repetition.max == Some(0));
        let may_be_empty =
            only_empty || (antecedent.terms.len() == 1 && antecedent.terms[0].repetition.min == 0);
        matched = may_be_empty && reset.iter().any(|&r| !r);
        if only_empty {
            return if matched {
                Antecedent::Matches
            } else {
                Antecedent::NeverMatches
            };
        }
    }
    trigger.body = match trigger.body {
        formal_lec::sva::Body::Sequence(mut sequence) => {
            sequence.terms.push(last);
            formal_lec::sva::Body::Sequence(sequence)
        }
        other => other,
    };
    if matched
        || trigger
            .evaluate(prefixes.last().unwrap())
            .unwrap()
            .contains(&Verdict::Holds)
    {
        Antecedent::Matches
    } else {
        Antecedent::NeverMatches
    }
}

#[test]
fn full_depth_vacuity_agrees_with_the_evaluator_on_every_three_tick_trace() {
    let case = Case::new("module m (input r, input a, output q); assign q = a; endmodule");
    let assertions: Vec<Item> = [
        "##[0:3] a",
        "##2 1'b1",
        "##[0:2] a |-> 1'b1",
        "##[0:1] a ##1 !a |=> ##[0:3] a",
        "a |-> ##[0:3] !a",
        "a ##[0:1] 1'b1 |=> ##1 1'b1",
        "##2 a |-> a",
        "a[*2:3] |-> 1'b1",
        "##[0:1] a[*1:2] |=> ##[0:3] a",
        "a[*2] |-> ##[0:3] !a",
        "a[*1:2] |-> 1'b1",
        "a[*2:3] ##1 !a |=> ##[0:3] a",
        "a ##[0:1] a[*1:2] |=> ##[0:3] !a",
        "a ##1 a[*2] |-> ##[0:3] !a",
        "a[*1:2] ##1 a[*1:2] |-> ##[0:3] !a",
        "##[0:1] a[*2] ##[0:1] a[*2] |=> ##[0:3] !a",
        "a ##1 !a[*2:3] ##1 a[*1:2] |=> ##[0:3] !a",
        "a[->1] |-> 1'b1",
        "a[->2] |=> ##[0:3] !a",
        "a[=1] |-> ##[0:3] !a",
        "a ##1 a[*0] ##1 !a |-> 1'b1",
        "a[*0:2] |-> 1'b1",
        "a[*0] |=> ##[0:3] !a",
        "##2 a[*0:1] ##1 a[->1] |-> 1'b1",
        "a[*0:1] ##1 a[=1] |=> ##[0:3] !a",
    ]
    .iter()
    .flat_map(|body| one(&format!("disable iff (r) {body}")))
    .collect();
    for mask in 0..64 {
        let r = [0, 1, 2].map(|tick| mask & (1 << tick) != 0);
        let a = [3, 4, 5].map(|tick| mask & (1 << tick) != 0);
        let prefixes: Vec<_> = (1..=3)
            .map(|len| {
                let mut trace = formal_lec::sva::Trace::new(len);
                trace.add_bit("r", &r[..len]).unwrap();
                trace.add_bit("a", &a[..len]).unwrap();
                trace
            })
            .collect();
        // Pin exactly this trace with an assumption first due at tick 2.
        // Each body above passes on every earlier prefix.
        let mut conditions = Vec::new();
        for (name, values) in [("r", r), ("a", a)] {
            for (read, value) in [
                format!("$past({name}, 2)"),
                format!("$past({name})"),
                name.to_owned(),
            ]
            .into_iter()
            .zip(values)
            {
                conditions.push(if value { read } else { format!("!{read}") });
            }
        }
        let mut pinned = items(&format!(
            "assume property (@(posedge clk) ##2 ({}));",
            conditions.join(" && ")
        ));
        pinned.extend_from_slice(&assertions);
        let Report::Checked { results, .. } = check(
            &case.netlist(),
            &pinned,
            &Options {
                depth: 2,
                ..Options::default()
            },
        ) else {
            panic!("the pinned trace is reachable");
        };
        assert_eq!(results.len(), assertions.len());
        for (item, result) in assertions.iter().zip(results) {
            let expected = trace_vacuity(item, &prefixes, &r);
            assert!(
                matches!(result, Assertion::BoundedPass { antecedent, .. } if antecedent == expected),
                "{item} on r={r:?}, a={a:?}: expected {expected:?}, got {result:?}"
            );
        }
    }
}

#[test]
fn a_long_flat_antecedent_reports_its_first_violation() {
    let case = Case::new("module m (input a, output q); assign q = a; endmodule");
    let terms = " ##0 a".repeat(12_000);
    let source = format!("assert property (@(posedge clk) a{terms} |-> 1'b0);");
    assert!(matches!(
        case.run(&source, None, 0),
        Assertion::Violated {
            start: 0,
            cycle: 0,
            ..
        }
    ));
}

#[test]
fn a_disable_condition_is_judged_over_the_whole_attempt() {
    let case = Case::new(COUNTER);
    // The attempt from s reads 1'b0 in s + 9, unless `rst_n` is true
    // somewhere from s through there. The reset is low in cycle 0 and free
    // after, so the first attempt can fail in cycle 9, and no earlier.
    let source = "assert property (@(posedge clk) disable iff (rst_n) 1'b1 |=> ##8 1'b0);";
    assert!(matches!(
        case.run(source, Some(RESET), 8),
        Assertion::BoundedPass {
            antecedent: Antecedent::Matches,
            ..
        }
    ));
    let report = case.run(source, Some(RESET), 9);
    let Assertion::Violated {
        cycle,
        start,
        cycles,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!((cycle, start), (&9, &0));
    // The witness keeps the reset low through the cycle of the failure.
    assert!(
        cycles.iter().all(|inputs| inputs["rst_n"] == "1'b0"),
        "{report:?}"
    );
    // A reset held from cycle 1 on disables every attempt within the depth,
    // wherever its condition is read: the pass is vacuous.
    let source = "assume property (@(posedge clk) ##1 rst_n); assert property (@(posedge clk) disable iff (rst_n) 1'b1 |=> ##8 1'b0);";
    assert!(matches!(
        case.run(source, Some(RESET), 20),
        Assertion::BoundedPass {
            property: 1,
            antecedent: Antecedent::Disabled,
            ..
        }
    ));
    // One cycle of reset far after an attempt has failed leaves it failed:
    // the attempt from 0 fails in 9, and a reset pulse in cycle 12 cannot
    // reach it.
    let source = "assume property (@(posedge clk) ##12 rst_n); assert property (@(posedge clk) disable iff (rst_n) 1'b1 |=> ##8 1'b0);";
    assert!(matches!(
        case.run(source, Some(RESET), 12),
        Assertion::Violated {
            cycle: 9,
            start: 0,
            ..
        }
    ));
}

#[test]
fn non_overlapping_is_not_compiled_as_overlapping() {
    // In the pipe the second register takes the first at the edge.
    let case = Case::new(PIPE);
    let source = "assert property (@(posedge clk) r0 |=> q);";
    assert_eq!(
        case.run(source, Some(RESET), 8),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 8,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    // Negative control: the overlapping implication reads `q` in the same
    // cycle, where it is `r0` one cycle before. The reset clears `r0` at the
    // edge that ends cycle 0 too, so `r0` is first 1 in cycle 2.
    let report = case.run("assert property (@(posedge clk) r0 |-> q);", Some(RESET), 8);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 2,
                start: 2,
                ..
            }
        ),
        "{report:?}"
    );
    // And `a |=> b` is `a |-> ##1 b`.
    let case = Case::new(COUNTER);
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) en & count == 4'd15 |-> ##1 count == 4'd0);",
            Some(RESET),
            20
        )),
        Expected::Passed
    );
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) en & count == 4'd15 |-> count == 4'd0);",
            Some(RESET),
            20
        )),
        Expected::Violated(16)
    );
}

#[test]
fn the_first_cycle_rule_of_the_sampled_value_functions_decides_verdicts() {
    let case = Case::new(COUNTER);
    // Before the first cycle `$past(en)` is unknown, so a consequent that
    // reads it is false there: `en` in cycle 0 fails the attempt of cycle 0.
    // Had it read `en` itself, the first failure would be at a fall of `en`.
    let report = case.run(
        "assert property (@(posedge clk) en |-> $past(en));",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // A comparison with an unknown value is not true either.
    let report = case.run(
        "assert property (@(posedge clk) 1'b1 |-> $past(en) == 1'b0);",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // In an antecedent the unknown value is false, so the attempt of cycle 0
    // is vacuous and the first that can fail starts in 1.
    let report = case.run(
        "assert property (@(posedge clk) $past(en) |-> 1'b0);",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 1,
                start: 1,
                ..
            }
        ),
        "{report:?}"
    );
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) $past(en) |-> 1'b0);",
            Some(RESET),
            0
        )),
        Expected::Passed
    );
    // Known operands decide: `x && 0` is 0 whatever `en` is.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) 1'b1 |-> !($past(en) && 1'b0));",
            Some(RESET),
            4
        ),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 4,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    // The unknown value of `en` rising to 1 is a rise, and falling to 0 a
    // fall: with `en` free both are met in cycle 0.
    let report = case.run(
        "assert property (@(posedge clk) $rose(en) |-> 1'b0);",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    let report = case.run(
        "assert property (@(posedge clk) $fell(en) |-> 1'b0);",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // A fall from the unknown to 0 in cycle 0 makes the attempt of cycle 0
    // due in cycle 1: had nothing fallen before cycle 1, the first due
    // attempt would start in 2, at the first fall from 1.
    let report = case.run(
        "assert property (@(posedge clk) $fell(en) |=> 1'b0);",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 1,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // The reset is low in cycle 0, so `$fell(rst_n)` holds there; the count
    // is 0 in cycle 1 because the clear acts at the edge that ends cycle 0.
    assert_eq!(
        case.run(
            "assert property (@(posedge clk) $fell(rst_n) |=> count == 4'd0);",
            Some(RESET),
            4
        ),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 4,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    // Nothing changes before the first cycle: `$rose($past(en))` is false
    // in cycle 0 whatever `en` is, and the attempt there is vacuous. In
    // cycle 1 it reads `en` of cycle 0, a rise from the unknown value.
    let report = case.run(
        "assert property (@(posedge clk) $rose($past(en)) |-> 1'b0);",
        Some(RESET),
        4,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 1,
                start: 1,
                ..
            }
        ),
        "{report:?}"
    );
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) $rose($past(en)) |-> 1'b0);",
            Some(RESET),
            0
        )),
        Expected::Passed
    );
}

#[test]
fn sampled_value_and_bit_vector_functions_match_an_exhaustive_search() {
    // Arguments of one bit (`en`), four (`count` of the counter) and two
    // (`count` of the pair), at every depth from 0, so at cycle 0 too.
    against_exhaustive(
        &Case::new(COUNTER),
        Some(RESET),
        &[
            "$stable(en)",
            "$changed(en)",
            "$onehot(en)",
            "$onehot0(en)",
            "$countones(en) == 32'd1",
            "$stable(count)",
            "$changed(count)",
            "$onehot(count)",
            "$onehot0(count)",
            "$countones(count) == 32'd1",
            "$countones(count) == 32'd2",
            "$countones(count) == 32'd3",
            "$countones(count) != 32'd0",
            "$stable($past(en)) |-> 1'b0",
            "$changed($past(en)) |-> 1'b0",
            "$past($stable(en)) |-> 1'b0",
            "$past($changed(en)) |-> 1'b0",
            "$onehot($past(count)) |-> 1'b0",
            "$onehot0($past(count)) |-> 1'b0",
            "$countones($past(count)) == 32'd0 |-> 1'b0",
            "$onehot(count[3:2]) |-> $onehot0(count[1:0])",
            "$countones(count) == 32'd3 |-> 1'b0",
            "$countones(count) == 32'd2 |-> 1'b0",
            "!en |=> $stable(count)",
            "!en |-> $stable(count)",
            "en |=> $changed(count)",
            "$changed(en) |=> $countones(count) == 32'd1",
        ],
        4,
    );
    against_exhaustive(
        &Case::new(PAIR),
        None,
        &[
            "$stable(count)",
            "$changed(count)",
            "$onehot(count)",
            "$onehot0(count)",
            "$countones(count) == 32'd2",
            "$countones(count) == 32'd1",
            "$onehot(count) |=> $onehot0(count)",
            "$changed(count) |-> $countones(count) == 32'd1",
            "$countones(count) == 32'd2 |-> 1'b0",
            "!en |=> $stable(count)",
            "en |=> $stable(count)",
            "$stable(count) |-> $past(count) == count",
        ],
        4,
    );
}

#[test]
fn the_first_cycle_rule_of_stable_changed_and_the_bit_vector_functions_decides_verdicts() {
    let case = Case::new(COUNTER);
    // The reset clears the count at the edge that ends cycle 0, so the count
    // is 0 in cycles 0 and 1, and `en` is free in every cycle.
    for (body, cycle, start) in [
        // At cycle 0 `en` is known where its past is unknown: changed.
        ("$changed(en) |-> 1'b0", 0, 0),
        ("$changed(count) |-> 1'b0", 0, 0),
        // From cycle 1 on both values are known: `en` is free and can equal
        // its past, and the count is 0 in cycles 0 and 1.
        ("$stable(en) |-> 1'b0", 1, 1),
        ("$stable(count) |-> 1'b0", 1, 1),
        // A constant is stable everywhere.
        ("$stable(1'b1) |-> 1'b0", 0, 0),
        // Two unknown values are equal, so `$past(en)` is stable in cycle 0,
        // and changed in cycle 1, where it is known and its past is not.
        ("$stable($past(en)) |-> 1'b0", 0, 0),
        ("$changed($past(en)) |-> 1'b0", 1, 1),
        // Before cycle 0 nothing changes: that is what `$past` reads there.
        ("$past($stable(en)) |-> 1'b0", 0, 0),
        ("$past($changed(en)) |-> 1'b0", 1, 1),
        // The unknown count has no bit that is 1: at most one, not exactly
        // one. The count is 1 first in cycle 2, so `$onehot(count)` holds
        // there and `$onehot($past(count))` one cycle later.
        ("$onehot0($past(count)) |-> 1'b0", 0, 0),
        ("$countones($past(count)) == 32'd0 |-> 1'b0", 0, 0),
        ("$onehot0(count) |-> 1'b0", 0, 0),
        ("$onehot($past(count)) |-> 1'b0", 3, 3),
        ("$onehot(count) |-> 1'b0", 2, 2),
        // Two bits of the count are 1 first when it is 3, in cycle 4.
        ("$countones(count) == 32'd2 |-> 1'b0", 4, 4),
    ] {
        let report = case.run(
            &format!("assert property (@(posedge clk) {body});"),
            Some(RESET),
            4,
        );
        assert!(
            matches!(
                &report,
                Assertion::Violated {
                    cycle: at,
                    start: from,
                    ..
                } if *at == cycle && *from == start
            ),
            "{body}: {report:?}"
        );
    }
    // Five bits of a four-bit count are never 1.
    assert_eq!(
        shape(&case.run(
            "assert property (@(posedge clk) $countones(count) == 32'd5 |-> 1'b0);",
            Some(RESET),
            4
        )),
        Expected::Passed
    );
}

#[test]
fn onehot0_holds_on_the_one_hot_fsm_and_catches_a_wrong_next_state_gate() {
    let cells = Library::parse(GOLD_CELLS).expect("the library parses");
    let fsm = Case::with_cells(FSM_ONEHOT, cells.clone(), false);
    let invariant = "assert property (@(posedge clk) $onehot0(state));";
    // The reset state is all zeros and the controller reaches only 000, 001
    // and 010, so at most one bit of `state` is 1 in every one of the 13
    // cycles.
    assert_eq!(
        fsm.run(invariant, Some(RESET), 12),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 12,
            antecedent: Antecedent::None,
            pending: None,
        }
    );
    // Exactly one bit is no invariant of this netlist: the idle state sets
    // none, so the attempt of cycle 0 fails there.
    let report = fsm.run(
        "assert property (@(posedge clk) $onehot(state));",
        Some(RESET),
        12,
    );
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // The count says the same as `$onehot0`.
    let count = "assert property (@(posedge clk) $countones(state) == 32'd0 \
                 || $countones(state) == 32'd1);";
    assert_eq!(shape(&fsm.run(count, Some(RESET), 12)), Expected::Passed);
    // One wrong next-state gate: DONE is entered whenever the controller is
    // in RUN. The reset holds it in IDLE through cycle 0; with `go` in
    // cycle 1 it is in RUN in cycle 2, and in 011 in cycle 3. The witness
    // replays.
    let wrong = Case::with_cells(
        &FSM_ONEHOT.replace("assign nxt[1] = run & step;", "assign nxt[1] = run;"),
        cells,
        false,
    );
    let report = wrong.run(invariant, Some(RESET), 12);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 3,
                start: 3,
                ..
            }
        ),
        "{report:?}"
    );
    assert_eq!(
        shape(&wrong.run(count, Some(RESET), 12)),
        Expected::Violated(3)
    );
}

#[test]
fn assumptions_restrict_the_traces_and_keep_their_own_verdict() {
    // The reset clears `r0` at the edge that ends cycle 0, whatever `d` is.
    let case = Case::new(PIPE);
    let report = case.run("assert property (@(posedge clk) d |=> r0);", Some(RESET), 4);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 1,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // After the reset the reset port is a free input: with `d` high in
    // cycles 0 and 1, a reset in cycle 1 clears `r0` in cycle 2.
    let source = "assert property (@(posedge clk) d ##1 d |=> r0);";
    let Assertion::Violated {
        cycle,
        start,
        cycles,
        ..
    } = case.run(source, Some(RESET), 4)
    else {
        panic!("no violation")
    };
    assert_eq!((cycle, start), (2, 0));
    assert_eq!(
        (cycles[1]["d"].as_str(), cycles[1]["rst_n"].as_str()),
        ("1'b1", "1'b0")
    );
    // Assuming the reset stays high from cycle 1 on rules that out.
    let source = "assume property (@(posedge clk) ##1 rst_n); assert property (@(posedge clk) d ##1 d |=> r0);";
    assert_eq!(
        case.run(source, Some(RESET), 4),
        Assertion::BoundedPass {
            property: 1,
            label: None,
            inline: None,
            property_name: None,
            depth: 4,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    // The free register starts at either value, and the witness says which.
    let report = case.run(
        "assert property (@(posedge clk) 1'b1 |-> q == 1'b0);",
        Some(RESET),
        4,
    );
    let Assertion::Violated {
        cycle,
        start,
        initial,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!((cycle, start), (&0, &0));
    assert_eq!(initial.get("second").map(String::as_str), Some("1'b1"));
    // Assuming `q` low in every cycle picks the other value.
    let source = "assume property (@(posedge clk) q == 1'b0); assert property (@(posedge clk) 1'b1 |-> q == 1'b1);";
    let report = case.run(source, Some(RESET), 4);
    let Assertion::Violated { cycle, initial, .. } = &report else {
        panic!("{report:?}")
    };
    assert_eq!(*cycle, 0);
    assert_eq!(initial.get("second").map(String::as_str), Some("1'b0"));

    let case = Case::new(COUNTER);
    // Contradictory assumptions are no pass, whatever the assertion says.
    let both = "assume property (@(posedge clk) en); assume property (@(posedge clk) !en);";
    for assertion in [
        "assert property (@(posedge clk) !wrap);",
        "assert property (@(posedge clk) wrap);",
    ] {
        for depth in 0..4 {
            let source = format!("{assertion} {both}");
            assert!(
                matches!(
                    case.batch(&source, Some(RESET), depth),
                    Report::ContradictoryAssumptions {
                        cycle: 0,
                        violated: 0,
                        ..
                    }
                ),
                "{source} at {depth}"
            );
        }
    }
    // A temporal assumption removes a trace only once one of its attempts
    // has failed: `en` in one cycle and `!wrap` in the next fails in 17 for
    // the trace that holds the count at 15, so the attempt of `en |-> !wrap`
    // that starts in 17 is caught rather than the one in 16.
    let source = "assume property (@(posedge clk) en |=> !wrap); assert property (@(posedge clk) en |-> !wrap);";
    assert_eq!(shape(&case.run(source, Some(RESET), 16)), Expected::Passed);
    assert_eq!(
        shape(&case.run(source, Some(RESET), 20)),
        Expected::Violated(17)
    );
    // An assumption whose attempt fails in every trace in cycle 0 leaves
    // none: `$past(en)` is unknown there.
    let source = "assume property (@(posedge clk) 1'b1 |-> $past(en)); assert property (@(posedge clk) !wrap);";
    assert!(matches!(
        case.batch(source, Some(RESET), 4),
        Report::ContradictoryAssumptions {
            cycle: 0,
            violated: 0,
            ..
        }
    ));
    // The consequent is first due in the unreachable cycle.
    let source = "assume property (@(posedge clk) en ##1 !en); assume property (@(posedge clk) en); assert property (@(posedge clk) en |=> count == $past(count));";
    assert!(matches!(
        case.batch(source, Some(RESET), 4),
        Report::ContradictoryAssumptions {
            cycle: 1,
            violated: 0,
            ..
        }
    ));
}

#[test]
fn assumptions_match_an_exhaustive_search() {
    let case = Case::new(COUNTER);
    let all = items(
        "assume property (@(posedge clk) en);
        assume property (@(posedge clk) !en);
        assume property (@(posedge clk) en |=> !wrap);
        assume property (@(posedge clk) en ##1 !en);
        assume property (@(posedge clk) ##1 !en ##1 !en);
        assume property (@(posedge clk) $rose(en) |-> count == 4'd0);
        assert property (@(posedge clk) en |-> !wrap);
        assert property (@(posedge clk) !wrap);
        assert property (@(posedge clk) en |=> count == $past(count));
        assert property (@(posedge clk) count == 4'd15 |=> count == 4'd0);
        assert property (@(posedge clk) wrap & count == 4'd14 |-> 1'b0);
        assert property (@(posedge clk) en & count == 4'd15 |-> 1'b0);
        assert property (@(posedge clk) 1'b0);",
    );
    let judged = case.judge(&all, Some(RESET), 5);
    for assumes in [&[0][..], &[1], &[2], &[3], &[4], &[5], &[0, 1], &[2, 4]] {
        let mut chosen: Vec<Item> = assumes.iter().map(|&i| all[i].clone()).collect();
        chosen.extend_from_slice(&all[6..]);
        let verdicts: Vec<_> = (6..all.len())
            .map(|index| expected(&judged, index, assumes, 4))
            .collect();
        for depth in 0..=4 {
            let options = Options {
                depth,
                reset: Some(RESET),
                limits: limits(),
                ..Options::default()
            };
            let report = check(&case.netlist(), &chosen, &options);
            let results = match report {
                Report::Checked { results, .. }
                | Report::ContradictoryAssumptions { results, .. } => results,
                Report::Unknown { .. } => panic!("{report:?}"),
            };
            assert_eq!(results.len(), verdicts.len());
            for (index, (result, expected)) in results.iter().zip(&verdicts).enumerate() {
                if let Assertion::Violated { property, .. } = result {
                    assert_eq!(*property, assumes.len() + index, "{result:?}");
                    case.replay(result, &chosen, &options);
                }
                assert_eq!(
                    shape(result),
                    expected[depth],
                    "assumes {assumes:?}, item {index} at {depth}: {result:?}"
                );
            }
        }
    }
}

#[test]
fn assertions_have_independent_results_in_item_order() {
    let case = Case::new(PAIR);
    let source = "late: assert property (@(posedge clk) ##1 1'b0);
        assume property (@(posedge clk) !keep);
        now: assert property (@(posedge clk) en |-> 1'b0);
        assert property (@(posedge clk) 1'b1);
        also: assert property (@(posedge clk) count == 2'b01 |-> 1'b0);";
    let Report::Checked {
        total: 4,
        violated: 3,
        unknown: 0,
        truncated: false,
        results,
        covers: None,
        limit: None,
    } = case.batch(source, None, 1)
    else {
        panic!("expected four results");
    };
    assert!(
        matches!(&results[0], Assertion::Violated { property: 0, cycle: 1, start: 0, label: Some(label), .. } if label == "late")
    );
    assert!(
        matches!(&results[1], Assertion::Violated { property: 2, cycle: 0, start: 0, label: Some(label), .. } if label == "now")
    );
    assert_eq!(
        results[2],
        Assertion::BoundedPass {
            property: 3,
            label: None,
            inline: None,
            property_name: None,
            depth: 1,
            antecedent: Antecedent::None,
            pending: None,
        }
    );
    assert!(matches!(
        results[3],
        Assertion::Violated {
            property: 4,
            cycle: 0,
            start: 0,
            ..
        }
    ));
    let result = case.run("assume property (@(posedge clk) !en); assert property (@(posedge clk) count == 2'b11 |-> 1'b0);", None, 2);
    assert!(matches!(
        result,
        Assertion::Violated {
            property: 1,
            cycle: 0,
            label: None,
            property_name: None,
            start: 0,
            ..
        }
    ));

    let source = "assume property (@(posedge clk) !en);
        assert property (@(posedge clk) en |-> 1'b1);
        assert property (@(posedge clk) count == 2'b11 ##1 count == 2'b11 |-> 1'b1);
        assert property (@(posedge clk) ##1 count == $past(count));
        assert property (@(posedge clk) count == 2'b11 ##2 count == 2'b11 |-> 1'b1);";
    for (depth, last) in [(1, Antecedent::NeverMatches), (2, Antecedent::Matches)] {
        let Report::Checked { results, .. } = case.batch(source, None, depth) else {
            panic!("expected results");
        };
        let expected = [
            Antecedent::NeverMatches,
            Antecedent::Matches,
            Antecedent::None,
            last,
        ];
        for (index, antecedent) in expected.into_iter().enumerate() {
            assert_eq!(
                results[index],
                Assertion::BoundedPass {
                    property: index + 1,
                    label: None,
                    inline: None,
                    property_name: None,
                    depth,
                    antecedent,
                    pending: None,
                }
            );
        }
    }
}

#[test]
fn a_single_combinational_property_supplies_its_clock() {
    let case = Case::new(
        "module m (input a, input b, input clk, output y);
            an2 u (.A1(a), .A2(b), .Z(y));
        endmodule",
    );
    // The cycles are ticks of the clock the single property names.
    assert_eq!(
        case.run("assert property (@(posedge clk) a && b |-> y);", None, 3),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 3,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    assert_eq!(
        case.run(
            "assert property (@(negedge anywhere) a && b |-> y);",
            None,
            3
        ),
        Assertion::BoundedPass {
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 3,
            antecedent: Antecedent::Matches,
            pending: None,
        }
    );
    // The shared netlist uses the proposed sampling clock as data.
    let report = case.batch("assert property (@(posedge a) a |=> y);", None, 3);
    let Report::Unknown { diagnostics, .. } = report else {
        panic!("{report:?}")
    };
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.kind == DiagnosticKind::ClockAsData
                && diagnostic.name == "y")
    );
    let report = case.run("assert property (@(posedge clk) $rose(a) |-> y);", None, 3);
    assert!(
        matches!(
            report,
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ),
        "{report:?}"
    );
    // The witness carries both data inputs in each cycle.
    let Assertion::Violated { cycles, .. } =
        case.run("assert property (@(posedge clk) a |=> y);", None, 1)
    else {
        panic!("no witness")
    };
    assert_eq!(cycles.len(), 2);
    for inputs in &cycles {
        assert_eq!(
            inputs.keys().map(String::as_str).collect::<Vec<_>>(),
            ["a", "b"]
        );
    }
}

#[test]
fn combinational_items_share_one_sampling_clock_and_edge() {
    let case = Case::new("module m (input d, output q); assign q = d; endmodule");
    for clock in ["negedge clk", "posedge other"] {
        let source = format!(
            "assume property (@(posedge clk) d);
            assert property (@({clock}) d);"
        );
        let Assertion::Unknown { diagnostics, .. } = case.run(&source, None, 1) else {
            panic!("mixed sampling clocks: {clock}");
        };
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].kind, DiagnosticKind::PropertyClock);
    }
    let source = "assume property (@(negedge clk) d);
        assert property (@(negedge clk) q);";
    assert_eq!(shape(&case.run(source, None, 1)), Expected::Passed);
}

#[test]
fn replay_and_enumeration_sample_a_declared_clock_at_both_edges() {
    let case = Case::new(
        "module m (input clk, input d, output q);
            wire cancel;
            xor (cancel, clk, clk);
            xor (q, d, cancel);
        endmodule",
    );
    for edge in ["posedge", "negedge"] {
        let source = format!("assert property (@({edge} clk) q);");
        // The clock cancels in the selected output. The concrete simulator
        // still needs its value to compute q from either assignment of d.
        assert_eq!(shape(&case.run(&source, None, 0)), Expected::Violated(0));
        // Probe the clock itself in the simulator to distinguish the
        // pre-edge level from the post-edge level.
        let probes = items(&format!("{source} assert property (@({edge} clk) clk);"));
        let judged = case.judge(&probes, None, 1);
        assert_eq!(judged.len(), 2);
        assert!(judged[0].fails[0][0]);
        assert!(!judged[1].fails[0][0]);
        assert!(judged
            .iter()
            .all(|trace| trace.fails[1][0] == (edge == "posedge")));
    }
}

#[test]
fn exhaustive_search_enumerates_data_inputs_even_when_one_is_named_clk() {
    let case = Case::new("module m (input clk, input sample, output q); assign q = clk; endmodule");
    for (clock, traces) in [("sample", 2), ("external", 4)] {
        let source = format!("assert property (@(negedge {clock}) q);");
        let judged = case.judge(&items(&source), None, 1);
        assert_eq!(judged.len(), traces, "{clock}");
        let failing = judged.iter().filter(|trace| trace.fails[0][0]).count();
        assert_eq!(failing, traces / 2, "{clock}");
        assert_eq!(expected(&judged, 0, &[], 0), [Expected::Violated(0)]);
        assert_eq!(shape(&case.run(&source, None, 0)), Expected::Violated(0));
    }
}

#[test]
fn watched_nets_and_controls_read_settled_registers_in_either_declaration_order() {
    let aux = "dfqr a (.D(d), .CP(clk), .CDN(aux_cdn), .Q(aux));";
    let sampled = "dfqr b (.D(d), .CP(clk), .CDN(rst_n), .Q(q));";
    for (first, second) in [(aux, sampled), (sampled, aux)] {
        // Lowering the constant aux_cdn visits q. A third register reads
        // the same net as a real asynchronous control.
        let case = Case::new(&format!(
            "module m (input clk, input rst_n, input d, output q, output aux, output follow);
                wire aux_cdn;
                or (aux_cdn, q, 1'b1);
                {first}
                {second}
                dfqr c (.D(d), .CP(clk), .CDN(q), .Q(follow));
            endmodule"
        ));
        for (body, expected) in [
            ("(d && rst_n) |=> q", Expected::Violated(1)),
            ("!rst_n |-> !q", Expected::Passed),
            ("!rst_n |-> !follow", Expected::Passed),
        ] {
            let source = format!("assert property (@(posedge clk) {body});");
            // run also replays every violation on the independent simulator.
            assert_eq!(
                shape(&case.run(&source, None, 2)),
                expected,
                "{body}, {first}"
            );
        }
    }
}

#[test]
fn a_latch_in_a_flip_flop_control_is_a_shared_diagnostic() {
    let flop = "dfqr b (.D(d), .CP(clk), .CDN(latch_q), .Q(q));";
    let latch = "latq l (.D(d), .E(en), .Q(latch_q));";
    let cells = Library::parse(CELLS).unwrap();
    for (first, second) in [(flop, latch), (latch, flop)] {
        let design = Design::parse(&format!(
            "module m (input clk, input en, input d, output q);
                wire latch_q;
                {first}
                {second}
            endmodule"
        ))
        .unwrap();
        let netlist = Netlist {
            design: &design,
            library: &cells,
            top: None,
        };
        let report = check(&netlist, &one("q"), &Options::default());
        assert!(
            matches!(&report, Report::Unknown { total: 1, truncated: false, diagnostics, limit: None,
}
            if diagnostics[0].kind == DiagnosticKind::Latch
                && diagnostics[0].name == "l"
                && diagnostics[0].side.is_none()),
            "{report:?}"
        );
    }
}

#[test]
fn a_flip_flop_sampling_clock_must_be_a_one_bit_input() {
    for (port, connection) in [
        ("[1:0] clk", "clk[1]"),
        ("[1:1] clk", "clk[1]"),
        ("clk", "clk"),
    ] {
        let case = Case::new(&format!(
            "module m (input {port}, input d, output q);
                dfq r (.D(d), .CP({connection}), .Q(q));
            endmodule"
        ));
        let report = case.batch("assert property (@(posedge clk) d |=> q);", None, 1);
        if port == "[1:0] clk" {
            assert!(matches!(
                report,
                Report::Unknown { diagnostics, .. }
                    if diagnostics.len() == 1
                        && diagnostics[0].kind == DiagnosticKind::PropertyClock
                        && diagnostics[0].name == "clk"
            ));
        } else {
            assert_eq!(shape(&single(report)), Expected::Passed);
        }
    }
}

#[test]
fn combinational_sampling_requires_an_external_clock_or_a_one_bit_input() {
    let case = Case::new(
        "module m (input clk, input [1:0] d, output q);
            wire stuck, gated;
            assign stuck = 1'b0;
            assign gated = clk & d[0];
            assign q = d[1];
        endmodule",
    );
    for name in ["stuck", "gated", "q", "d"] {
        let source = format!("assert property (@(posedge {name}) ##1 1'b0);");
        let Report::Unknown { diagnostics, .. } = case.batch(&source, None, 1) else {
            panic!("expected a clock diagnostic for {name}");
        };
        assert!(diagnostics.iter().any(|diagnostic| {
            diagnostic.kind == DiagnosticKind::PropertyClock && diagnostic.name == name
        }));
    }
    for name in ["external", "clk"] {
        let source = format!("assert property (@(negedge {name}) ##1 1'b0);");
        assert_eq!(shape(&case.run(&source, None, 1)), Expected::Violated(1));
    }
    let reset = Reset {
        input: "clk",
        ..RESET
    };
    let report = case.batch("assert property (@(posedge clk) q);", Some(reset), 1);
    assert!(
        matches!(report, Report::Unknown { diagnostics, .. } if diagnostics.iter().any(
            |diagnostic| diagnostic.kind == DiagnosticKind::ResetPort && diagnostic.name == "clk"
        ))
    );
}

#[test]
fn replay_preserves_bus_bounds_that_cross_zero() {
    for range in ["[1:-1]", "[-1:1]"] {
        let case = Case::new(&format!(
            "module m (input {range} d, output q); assign q = d[0]; endmodule"
        ));
        // Replay evaluates the whole bus in the assumption and the selected bit
        // in the assertion on the same witness.
        let source = "assume property (@(posedge clk) d == 3'b010);
            assert property (@(posedge clk) d[0] == 1'b0);";
        let Assertion::Violated {
            cycle,
            start,
            cycles,
            ..
        } = case.run(source, None, 0)
        else {
            panic!("expected a violation for d{range}");
        };
        assert_eq!((cycle, start), (0, 0));
        assert_eq!(cycles[0]["d"], "3'b010");
    }
}

#[test]
fn replay_only_requires_selected_bits_of_a_bus_to_settle() {
    for other_bit in ["assign tap[1] = clk;", ""] {
        let case = Case::new(&format!(
            "module m (input clk, input d, output q);
                wire [3:0] tap;
                assign q = d;
                assign tap[0] = d;
                {other_bit}
                assign tap[3] = d;
                assign tap[2] = 1'b0;
            endmodule"
        ));
        for (source, data) in [
            ("assert property (@(posedge clk) tap[0]);", "1'b0"),
            (
                "assume property (@(posedge clk) tap[3:2] == 2'b10);
                 assert property (@(posedge clk) !tap[0]);",
                "1'b1",
            ),
        ] {
            let Assertion::Violated {
                cycle,
                start,
                cycles,
                ..
            } = case.run(source, None, 0)
            else {
                panic!("expected a violation for {source}");
            };
            assert_eq!((cycle, start), (0, 0));
            assert_eq!(cycles[0]["d"], data);
        }
    }
}

#[test]
fn later_assumptions_can_rule_out_earlier_matches_but_preserve_prefix_failures() {
    let case = Case::new(PIPE);
    let source = "assume property (@(posedge clk) ##1 (!d && !$past(d)));
        assert property (@(posedge clk) d |-> 1'b1);
        assert property (@(posedge clk) d |-> 1'b0);";
    for (depth, expected) in [(0, Antecedent::Matches), (1, Antecedent::NeverMatches)] {
        let Report::Checked { results, .. } = case.batch(source, None, depth) else {
            panic!("expected results");
        };
        assert!(
            matches!(results[0], Assertion::BoundedPass { antecedent, .. } if antecedent == expected)
        );
        assert!(matches!(
            results[1],
            Assertion::Violated {
                cycle: 0,
                start: 0,
                ..
            }
        ));
    }
}

#[test]
fn a_contradiction_keeps_earlier_violations_and_their_report_limits() {
    let case = Case::new(PIPE);
    let source = "assume property (@(posedge clk) ##1 1'b0);
        due: assert property (@(posedge clk) ##1 1'b0);
        now: assert property (@(posedge clk) 1'b0);
        other: assert property (@(posedge clk) q);
        unbound: assert property (@(posedge clk) absent);";
    let Report::Checked {
        results: prefix, ..
    } = case.batch(source, None, 0)
    else {
        panic!("cycle zero is reachable");
    };
    for depth in [1, 3] {
        let report = case.batch(source, None, depth);
        let Report::ContradictoryAssumptions {
            cycle: 1,
            total: 4,
            violated: 2,
            unknown: 1,
            truncated: false,
            results,
            covers: None,
        } = report
        else {
            panic!("{report:?}");
        };
        assert_eq!(
            results[0],
            Assertion::ContradictoryAssumptions {
                property: 1,
                label: Some("due".into()),
                inline: None,
                property_name: None,
                cycle: 1,
            }
        );
        assert_eq!(results[1..], prefix[1..]);
        assert!(matches!(results[3], Assertion::Unknown { property: 4, .. }));
    }
    for max_results in 0..=4 {
        let options = Options {
            depth: 2,
            max_results,
            limits: Limits {
                cycles: 0,
                registers: 0,
                ..limits()
            },
            ..Options::default()
        };
        let report = check(&case.netlist(), &items(source), &options);
        let Report::ContradictoryAssumptions {
            cycle: 1,
            total: 4,
            violated: 2,
            unknown: 1,
            truncated,
            results,
            covers: None,
        } = report
        else {
            panic!("{report:?}");
        };
        assert_eq!(results.len(), max_results);
        assert_eq!(truncated, max_results < 4);
        for (index, result) in results.iter().enumerate().take(3).skip(1) {
            assert!(matches!(result, Assertion::Violated {
                property, cycle: 0, start: 0, initial_truncated: true, truncated: true, initial, cycles, ..
            } if *property == index + 1 && initial.is_empty() && cycles.is_empty()));
        }
    }
}

#[test]
fn the_result_limit_counts_violated_and_unknown_assertions_outside_the_report() {
    let case = Case::new(PIPE);
    let mut items = items(&"assert property (@(posedge clk) 1'b1);".repeat(40));
    items.extend(one("##1 1'b0"));
    items.extend(one("absent"));
    for max_results in [0, 1, 41, 42] {
        let options = Options {
            depth: 1,
            max_results,
            limits: Limits {
                cycles: 0,
                registers: 0,
                diagnostics: 0,
            },
            ..Options::default()
        };
        let Report::Checked {
            total,
            violated,
            unknown,
            truncated,
            results,
            covers: None,
            limit: None,
        } = check(&case.netlist(), &items, &options)
        else {
            panic!("expected results");
        };
        assert_eq!(
            (total, violated, unknown, truncated),
            (42, 1, 1, max_results < 42)
        );
        assert_eq!(results.len(), max_results);
        if !results.is_empty() {
            assert!(matches!(
                results[0],
                Assertion::BoundedPass { property: 0, .. }
            ));
        }
    }
}

#[test]
fn nested_sampled_values_at_the_expression_limit_match_the_evaluator() {
    let case = Case::new(PIPE);
    let depth = formal_lec::sva::MAX_DEPTH - 1;
    for op in ["$rose(", "$fell(", "$past("] {
        let body = format!("{}d{}", op.repeat(depth), ")".repeat(depth));
        against_exhaustive(&case, None, &[&body], 2);
    }
}

#[test]
fn invalid_assertion_bindings_have_typed_diagnostics() {
    let case = Case::new(COUNTER);
    for (clock, body, kind, detail) in [
        (
            "negedge clk",
            "en",
            DiagnosticKind::PropertyClock,
            "negedge",
        ),
        (
            "posedge other",
            "en",
            DiagnosticKind::PropertyClock,
            "other",
        ),
        (
            "posedge rst_n",
            "en",
            DiagnosticKind::PropertyClock,
            "rst_n",
        ),
        (
            "posedge clk",
            "nope",
            DiagnosticKind::Property,
            "is not a net",
        ),
        (
            "posedge clk",
            "count[4]",
            DiagnosticKind::Property,
            "outside [3:0]",
        ),
        (
            "posedge clk",
            "en[0]",
            DiagnosticKind::Property,
            "is a scalar",
        ),
        (
            "posedge clk",
            "count[1:2]",
            DiagnosticKind::Property,
            "against [3:0]",
        ),
        (
            "posedge clk",
            "$rose(clk)",
            DiagnosticKind::ClockAsData,
            "reads the clock",
        ),
    ] {
        let source = format!("assert property (@({clock}) {body});");
        let Assertion::Unknown {
            diagnostics,
            total: 1,
            truncated: false,
            ..
        } = case.run(&source, Some(RESET), 4)
        else {
            panic!("expected one diagnostic for {source}");
        };
        assert_eq!(diagnostics.len(), 1, "{source}");
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic.kind, kind, "{source}");
        assert_eq!(diagnostic.side, None, "{source}");
        assert!(diagnostic.detail.contains(detail), "{diagnostic:?}");
    }
}

#[test]
fn invalid_assertions_keep_their_place_alongside_valid_results() {
    let case = Case::new(&PIPE.replace(
        "endmodule",
        "wire floating; wire tap; assign tap = floating; endmodule",
    ));
    let source = "missing: assert property (@(posedge clk) absent && missing_net);
        assume property (@(posedge clk) d);
        assert property (@(posedge clk) tap);
        fails: assert property (@(posedge clk) !d);
        assert property (@(posedge clk) floating);
        assert property (@(posedge clk) d);";
    let Report::Checked {
        total,
        violated,
        unknown,
        truncated,
        results,
        covers: None,
        limit: None,
    } = case.batch(source, None, 0)
    else {
        panic!("expected results");
    };
    assert_eq!((total, violated, unknown, truncated), (5, 1, 3, false));
    assert_eq!(results.len(), 5);
    let Assertion::Unknown {
        property: 0,
        label: Some(label),
        inline: None,
        property_name: None,
        total: 2,
        truncated: false,
        diagnostics,
        limit: None,
    } = &results[0]
    else {
        panic!("expected a diagnostic result: {:?}", results[0]);
    };
    assert_eq!(label, "missing");
    assert_eq!(diagnostics.len(), 2);
    assert!(diagnostics[0].detail.contains("absent"));
    assert!(diagnostics[1].detail.contains("missing_net"));
    for (result, item) in [(&results[1], 2), (&results[3], 4)] {
        assert!(
            matches!(result, Assertion::Unknown { property, diagnostics, .. }
                if *property == item && diagnostics.iter().any(|diagnostic|
                    diagnostic.kind == DiagnosticKind::UndrivenNet
                        && diagnostic.name == "floating"
                        && diagnostic.side.is_none())),
            "{result:?}"
        );
    }
    assert!(matches!(
        &results[2],
        Assertion::Violated { cycle: 0, property: 3, label: Some(label), start: 0, cycles, .. }
            if label == "fails" && cycles[0]["d"] == "1'b1"
    ));
    assert!(matches!(
        results[4],
        Assertion::BoundedPass { property: 5, .. }
    ));

    let report = check(
        &case.netlist(),
        &items(source),
        &Options {
            max_results: 1,
            limits: Limits {
                diagnostics: 1,
                ..Limits::default()
            },
            ..Options::default()
        },
    );
    assert!(matches!(
            report,
            Report::Checked { total: 5, violated: 1, unknown: 3, truncated: true, results, covers: None, limit: None,
    }
                if matches!(results.as_slice(),
                    [Assertion::Unknown { total: 2, truncated: true, diagnostics, .. }]
                        if diagnostics.len() == 1 && diagnostics[0].detail.contains("absent"))
        ));
}

#[test]
fn an_invalid_assumption_withholds_all_assertion_results() {
    let case = Case::new(PIPE);
    let source = "assert property (@(posedge clk) 1'b0);
        broken: assume property (@(posedge clk) absent && missing_net);";
    let report = check(
        &case.netlist(),
        &items(source),
        &Options {
            limits: Limits {
                diagnostics: 1,
                ..Limits::default()
            },
            ..Options::default()
        },
    );
    assert!(matches!(
            report,
            Report::Unknown { total: 2, truncated: true, diagnostics, limit: None,
    }
                if diagnostics.len() == 1
                    && diagnostics[0].kind == DiagnosticKind::Property
                    && diagnostics[0].name == "broken"
                    && diagnostics[0].detail.contains("absent")
        ));
}

#[test]
fn zero_reset_cycles_leave_the_initial_register_free_in_the_oracle_and_witness() {
    let case = Case::new(PIPE);
    let reset = Some(Reset { cycles: 0, ..RESET });
    against_exhaustive(&case, reset, &["!r0"], 0);
    let report = case.run("assert property (@(posedge clk) !r0);", reset, 0);
    assert!(matches!(
        report,
        Assertion::Violated { cycle: 0, start: 0, initial, cycles, .. }
            if initial["first"] == "1'b1" && cycles[0]["rst_n"] == "1'b1"
    ));
    assert_eq!(
        shape(&case.run("assert property (@(posedge clk) !r0);", Some(RESET), 0)),
        Expected::Passed
    );
}

#[test]
fn the_report_is_bounded() {
    let case = Case::new(COUNTER);
    let items = one("en |-> !wrap");
    let report = single(check(
        &case.netlist(),
        &items,
        &Options {
            max_results: 100,
            depth: 16,
            reset: Some(RESET),
            limits: Limits {
                cycles: 3,
                ..Limits::default()
            },
            budget: None,
            ..Options::default()
        },
    ));
    let Assertion::Violated {
        cycle,
        cycles,
        truncated,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!(*cycle, 16);
    assert_eq!(cycles.len(), 3);
    assert!(*truncated);
    // The listed cycles are the first of the witness: they hold the reset.
    assert_eq!(cycles[0]["rst_n"], "1'b0");
    assert_eq!(cycles[1]["en"], "1'b1");
    let case = Case::new(PIPE);
    let items = one("1'b1 |-> q == 1'b0");
    let report = single(check(
        &case.netlist(),
        &items,
        &Options {
            max_results: 100,
            depth: 4,
            reset: Some(RESET),
            limits: Limits {
                registers: 0,
                ..Limits::default()
            },
            budget: None,
            ..Options::default()
        },
    ));
    assert!(
        matches!(report, Assertion::Violated { initial_truncated: true, ref initial, .. } if initial.is_empty()),
        "{report:?}"
    );
    // The default limits cut a witness of 17 cycles at 16.
    let case = Case::new(COUNTER);
    let items = one("en |-> !wrap");
    let report = single(check(
        &case.netlist(),
        &items,
        &Options {
            max_results: 100,
            depth: 20,
            reset: Some(RESET),
            limits: Limits::default(),
            budget: None,
            ..Options::default()
        },
    ));
    assert!(
        matches!(report, Assertion::Violated { truncated: true, initial_truncated: false, ref cycles, .. } if cycles.len() == 16),
        "{report:?}"
    );
}

#[test]
fn the_json_is_deterministic_and_round_trips() {
    let case = Case::new(COUNTER);
    for (source, depth) in [
        ("assert property (@(posedge clk) en |-> !wrap);", 20),
        ("assert property (@(posedge clk) en |-> !wrap);", 15),
        ("assert property (@(posedge clk) en |-> !wrap); assert property (@(posedge clk) wrap & count == 4'd14 |-> 1'b0);", 15),
        ("assert property (@(posedge clk) nope);", 15),
        ("assume property (@(posedge clk) en); assume property (@(posedge clk) !en);", 15),
        ("assume property (@(posedge clk) ##1 1'b0); assert property (@(posedge clk) 1'b0); assert property (@(posedge clk) !wrap);", 1),
        ("assume property (@(posedge clk) disable iff (!rst_n) en ##[1:2] !en); assert property (@(posedge clk) disable iff (en) count == 4'd3 |-> ##[1:2] count == 4'd5); assert property (@(posedge clk) en ##[0:1] !wrap);", 5),
    ] {
        let items = items(source);
        let options = Options {
            max_results: 100,
            depth,
            reset: Some(RESET),
            limits: limits(), budget: None,
            ..Options::default()
};
        let report = check(&case.netlist(), &items, &options);
        let again = check(&case.netlist(), &items, &options);
        assert_eq!(report.to_json(), again.to_json(), "{source}");
        let parsed: Report = serde_json::from_str(&report.to_json()).expect("the JSON reads back");
        assert_eq!(parsed, report, "{source}");
    }
    let asserted = one("en |-> !wrap");
    let options = Options {
        max_results: 100,
        depth: 1,
        reset: Some(RESET),
        limits: limits(),
        budget: None,
        ..Options::default()
    };
    assert_eq!(
        check(&case.netlist(), &asserted, &options).to_json(),
        r#"{"verdict":"checked","total":1,"violated":0,"unknown":0,"truncated":false,"results":[{"verdict":"bounded_pass","property":0,"label":null,"depth":1,"antecedent":"matches"}]}"#
    );
    let assumed =
        items("assume property (@(posedge clk) en); assume property (@(posedge clk) !en);");
    assert_eq!(
        check(&case.netlist(), &assumed, &options).to_json(),
        r#"{"verdict":"contradictory_assumptions","cycle":0,"total":0,"violated":0,"unknown":0,"truncated":false,"results":[]}"#
    );
    let items = items("assert property (@(posedge clk) count == 4'd15 |-> 1'b0); assert property (@(posedge clk) !wrap);");
    assert_eq!(
        check(&case.netlist(), &items, &options).to_json(),
        r#"{"verdict":"checked","total":2,"violated":0,"unknown":0,"truncated":false,"results":[{"verdict":"bounded_pass","property":0,"label":null,"depth":1,"antecedent":"never_matches"},{"verdict":"bounded_pass","property":1,"label":null,"depth":1,"antecedent":"none"}]}"#
    );
    let items = one("en |-> !wrap");
    let options = Options {
        max_results: 100,
        depth: 16,
        reset: Some(RESET),
        limits: limits(),
        budget: None,
        ..Options::default()
    };
    let json = check(&case.netlist(), &items, &options).to_json();
    assert!(json.starts_with(r#"{"verdict":"checked","total":1,"violated":1,"unknown":0,"truncated":false,"results":[{"verdict":"violated","cycle":16,"property":0,"label":null,"start":16,"initial":{},"initial_truncated":false,"cycles":[{"en":"#), "{json}");
}

#[test]
fn the_default_options_check_cycle_zero_without_a_reset() {
    let case = Case::new(PAIR);
    let asserted = one("count == 2'b00 |-> 1'b0");
    let report = single(check(&case.netlist(), &asserted, &Options::default()));
    assert_eq!(
        report,
        case.run(
            "assert property (@(posedge clk) count == 2'b00 |-> 1'b0);",
            None,
            0
        )
    );
    assert_eq!(Options::default().max_results, 100);
    // An empty list has nothing to fail and no antecedent to match.
    let report = check(&case.netlist(), &[], &Options::default());
    assert_eq!(
        report,
        Report::Checked {
            total: 0,
            violated: 0,
            unknown: 0,
            truncated: false,
            results: vec![],
            covers: None,
            limit: None,
        }
    );
    let assumed =
        items("assume property (@(posedge clk) en); assume property (@(posedge clk) !en);");
    assert_eq!(
        check(&case.netlist(), &assumed, &Options::default()),
        Report::ContradictoryAssumptions {
            cycle: 0,
            total: 0,
            violated: 0,
            unknown: 0,
            truncated: false,
            results: vec![],
            covers: None,
        }
    );
}

#[test]
fn a_witness_names_its_cycles_and_the_free_registers() {
    // The count of 3 is first reached in cycle 4, and is 5 two cycles later
    // only when `en` stayed high: the attempt that starts in 4 fails in 6.
    let case = Case::new(COUNTER);
    let asserted = one("count == 4'd3 |-> ##2 count == 4'd5");
    let options = Options {
        max_results: 100,
        depth: 10,
        reset: Some(RESET),
        limits: limits(),
        budget: None,
        ..Options::default()
    };
    let Assertion::Violated {
        cycle,
        start,
        initial,
        cycles,
        truncated,
        initial_truncated,
        ..
    } = single(check(&case.netlist(), &asserted, &options))
    else {
        panic!("no violation")
    };
    assert_eq!((cycle, start), (6, 4));
    assert!(!truncated && !initial_truncated);
    assert!(
        initial.is_empty(),
        "every register of the counter is set by the reset"
    );
    assert_eq!(cycles.len(), 7);
    assert_eq!(cycles[0]["rst_n"], "1'b0");
    // On the simulator, the count is 3 in cycle 4 and not 5 in cycle 6.
    let mut simulator = case.simulator().started(&initial, Some(("rst_n", false)));
    let mut counts = Vec::new();
    for inputs in &cycles {
        let count: u8 = (0..4).fold(0, |count, bit| {
            count | u8::from(simulator.net(inputs, "count", Some(bit))) << bit
        });
        counts.push(count);
        simulator.step(inputs);
    }
    assert_eq!(counts[4], 3);
    assert_ne!(counts[6], 5);
}

#[test]
fn a_clock_gated_netlist_is_judged_like_its_enable_multiplexers() {
    // The clock-gated `enable_gate.v` and its reference `enable_gold.v`
    // give the same verdict on the same properties, and every witness
    // replays through the latch and the gated clock.
    let gated = Case::clock_gated(ENABLE_GATE);
    let reference = Case::clock_gated(ENABLE_GOLD);
    for (body, expected) in [
        // The reset clears the registers.
        ("!rst_n |-> count == 4'd0 && held == 2'd0", Expected::Passed),
        // Nothing loads while the enables are low, unless the reset clears.
        (
            "!en && rst_n |=> (!rst_n || count == $past(count))",
            Expected::Passed,
        ),
        (
            "!(en & count[0]) && rst_n |=> (!rst_n || held == $past(held))",
            Expected::Passed,
        ),
        (
            "en && count == 4'd0 && rst_n |=> (!rst_n || count == 4'd1)",
            Expected::Passed,
        ),
        // The counter loads in the second cycle after the reset, and the
        // register, whose enable needs the low bit of the counter, in the
        // fourth: a change is found there and no earlier.
        ("rst_n |=> count == $past(count)", Expected::Violated(2)),
        ("rst_n |=> held == $past(held)", Expected::Violated(3)),
    ] {
        let source = format!("assert property (@(posedge clk) {body});");
        assert_eq!(
            shape(&gated.run(&source, Some(RESET), 6)),
            expected,
            "{body}"
        );
        assert_eq!(
            shape(&reference.run(&source, Some(RESET), 6)),
            expected,
            "{body}"
        );
    }
}

#[test]
fn a_property_that_reads_a_latch_or_a_gated_clock_of_a_clock_gate_is_a_diagnostic() {
    // The latch output read as data, and the gated clock, which reads the
    // clock port: each is refused for the batch, with no side.
    let read = ENABLE_GATE.replace("assign odd = count[3] ^ held[1];", "assign odd = en_q;");
    let case = Case::clock_gated(&read);
    let report = case.batch("assert property (@(posedge clk) odd |-> 1'b0);", None, 1);
    let Report::Unknown { diagnostics, .. } = &report else {
        panic!("{report:?}")
    };
    assert!(
        matches!(&diagnostics[..], [diagnostic] if diagnostic.kind == DiagnosticKind::ClockGate
        && diagnostic.name == "u_en"
        && diagnostic.side.is_none()),
        "{report:?}"
    );

    // A property that names the latch net: the latch holds the enable of
    // the cycle before when it is sampled, which the model has no value for.
    let case = Case::clock_gated(ENABLE_GATE);
    for source in [
        "assert property (@(posedge clk) en_q == en);",
        "assert property (@(posedge clk) 1'b1 |=> en_q == $past(en));",
    ] {
        let Assertion::Unknown { diagnostics, .. } = case.run(source, None, 4) else {
            panic!("the assertion reads a latch")
        };
        assert!(
            matches!(&diagnostics[..], [diagnostic] if diagnostic.kind == DiagnosticKind::ClockGate
            && diagnostic.name == "u_en"),
            "{diagnostics:?}"
        );
    }

    // The gated clock itself reads the clock port: the assertion is unknown.
    let case = Case::clock_gated(ENABLE_GATE);
    let source = "assert property (@(posedge clk) count_clk |-> 1'b0);";
    let Assertion::Unknown { diagnostics, .. } = case.run(source, None, 1) else {
        panic!("the assertion reads the clock as data")
    };
    assert!(
        matches!(&diagnostics[..], [diagnostic] if diagnostic.kind == DiagnosticKind::ClockAsData
        && diagnostic.name == "count_clk"
        && diagnostic.side.is_none()),
        "{diagnostics:?}"
    );
}

fn in_cells<'a>(design: &'a Design, cells: &'a Library) -> Netlist<'a> {
    Netlist {
        design,
        library: cells,
        top: None,
    }
}

#[test]
fn judges_a_property_on_a_hierarchical_netlist_as_on_its_flattened_form() {
    let cells = Library::parse(GOLD_CELLS).unwrap();
    let side = |design| in_cells(design, &cells);
    let (hier, flat) = (
        Design::parse(SHIFT_HIER).unwrap(),
        Design::parse(SHIFT_FLAT).unwrap(),
    );
    let options = Options {
        depth: 6,
        reset: Some(RESET),
        ..Options::default()
    };
    // The reset is a free input once released, so the properties of the
    // register are disabled while it is asserted.
    for (body, holds) in [
        // The register holds while the enable is low.
        ("disable iff (!rst_n) en == 1'b0 |=> q == $past(q)", true),
        ("disable iff (!rst_n) en == 1'b0 |=> q != $past(q)", false),
        // It takes the input on the cycle the enable is high.
        (
            "disable iff (!rst_n) en == 1'b1 && d == 1'b1 |=> q[0] == 1'b1",
            true,
        ),
        (
            "disable iff (!rst_n) en == 1'b1 && d == 1'b0 |=> q[0] == 1'b1",
            false,
        ),
        ("disable iff (!rst_n) both |-> q == 2'b11", true),
        // The reset is asynchronous, and clears within the cycle.
        ("!rst_n |-> q == 2'b00", true),
        ("!rst_n |-> q == 2'b01", false),
    ] {
        let items = one(body);
        let on_hier = single(check(&side(&hier), &items, &options));
        let on_flat = single(check(&side(&flat), &items, &options));
        assert_eq!(on_hier, on_flat, "{body}");
        assert_eq!(
            matches!(on_hier, Assertion::BoundedPass { .. }),
            holds,
            "{body}: {on_hier:?}"
        );
    }
    // A name that is no net of the top module is still a diagnostic.
    let report = check(&side(&hier), &one("nxt == 1'b1"), &options);
    let Assertion::Unknown { diagnostics, .. } = single(report) else {
        panic!("a net that does not exist is bound");
    };
    assert_eq!(diagnostics[0].kind, DiagnosticKind::Property);
}

/// A netlist in the gate cells with a hierarchy, which the cycle simulator
/// of these tests cannot step: the witnesses of its child modules are
/// judged by the trace of `tests/sva_trace.rs`.
struct Hier {
    design: Design,
    cells: Library,
}

impl Hier {
    fn new(source: &str) -> Self {
        Self {
            design: Design::parse(source).expect("the netlist parses"),
            cells: Library::parse(CELLS).expect("the library parses"),
        }
    }

    /// The top module, the first of the source.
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

    /// A check to `depth`, every result kept.
    fn batch(&self, items: &[Item], reset: Option<Reset<'_>>, depth: usize) -> Report {
        check(
            &self.netlist(),
            items,
            &Options {
                max_results: 100,
                depth,
                reset,
                limits: limits(),
                budget: None,
                ..Options::default()
            },
        )
    }
}

/// The gate counter with `statements` written in its module body, before
/// `endmodule`: the properties file of the README, inline.
fn counter_with(statements: &str) -> String {
    COUNTER.replacen("endmodule", &format!("{statements}\nendmodule"), 1)
}

const COUNTER_STATEMENTS: &str =
    "    p_hold: assert property (@(posedge clk) rst_n |-> count == $past(count));
    assume property (@(posedge clk) ##1 !rst_n |-> count == 4'b0000);
    cover property (@(posedge clk) count == 4'd1);
    h: assert property (@(posedge clk) count == 4'd1 |-> !wrap);
    never: assert property (@(posedge clk) count == 4'd15 |-> wrap);";

/// The leaf fixture with the first `statement` of its text replaced.
fn leaf_with(statement: &str, replacement: &str) -> String {
    assert!(INLINE_LEAF.contains(statement), "{statement}");
    INLINE_LEAF.replacen(statement, replacement, 1)
}

/// The items read from the modules of `source` under its top module, with
/// no properties file.
fn inline_items(source: &str) -> Vec<Item> {
    let hier = Hier::new(source);
    inline::read(&hier.netlist(), &[]).expect("the inline assertions read")
}

/// The JSON of a value without the `inline` field of each result, which is
/// the one difference between a report on inline items and one on the same
/// items of a properties file.
fn json_without_inline(value: &impl serde::Serialize) -> serde_json::Value {
    fn strip(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(map) => {
                map.remove("inline");
                map.values_mut().for_each(strip);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut json = serde_json::to_value(value).expect("the report serializes");
    strip(&mut json);
    json
}

/// The shape of a result: the item, the verdict, and the cycle and start of
/// a violation.
fn shape_of(result: &Assertion) -> (usize, &'static str, Option<usize>, Option<usize>) {
    match result {
        Assertion::Violated {
            property,
            cycle,
            start,
            ..
        } => (*property, "violated", Some(*cycle), Some(*start)),
        Assertion::BoundedPass {
            property,
            antecedent: Antecedent::NeverMatches,
            ..
        } => (*property, "vacuous", None, None),
        Assertion::BoundedPass { property, .. } => (*property, "pass", None, None),
        Assertion::Unknown { property, .. } => (*property, "unknown", None, None),
        result => panic!("{result:?}"),
    }
}

/// The result of assertion `property`.
fn by_property(results: &[Assertion], property: usize) -> &Assertion {
    results
        .iter()
        .find(|result| match result {
            Assertion::BoundedPass { property: p, .. }
            | Assertion::Violated { property: p, .. }
            | Assertion::Unknown { property: p, .. }
            | Assertion::ContradictoryAssumptions { property: p, .. } => *p == property,
        })
        .unwrap_or_else(|| panic!("no result for property {property}: {results:?}"))
}

/// Where each item stands: the directive, the path of its instance, and its
/// line.
fn places(items: &[Item]) -> Vec<(&str, &str, usize)> {
    items
        .iter()
        .map(|item| {
            let directive = match item.directive {
                Directive::Assert => "assert",
                Directive::Assume => "assume",
                Directive::Cover => "cover",
            };
            let instance = item
                .inline
                .as_ref()
                .map_or("<file>", |inline| inline.instance.as_str());
            (directive, instance, item.line)
        })
        .collect()
}

#[test]
fn inline_and_file_properties_of_the_top_module_give_one_report() {
    let case = Case::new(&counter_with(COUNTER_STATEMENTS));
    let file = Case::new(COUNTER);
    let options = Options {
        depth: 3,
        reset: Some(RESET),
        limits: limits(),
        ..Options::default()
    };
    let inline = inline::read(&case.netlist(), &[]).unwrap();
    // The inline items come first, then those of the properties file, each
    // with its own labels.
    let extra = items("extra: assert property (@(posedge clk) en |-> count != 4'd7);");
    let both = inline::read(&case.netlist(), &extra).unwrap();
    assert_eq!(places(&both).len(), 6);
    assert!(both[..5].iter().all(|item| item.inline.is_some()));
    assert!(both[5..].iter().all(|item| item.inline.is_none()));
    let on_inline = case.batch_items(&inline, options.reset, options.depth);
    let on_file = file.batch(COUNTER_STATEMENTS, options.reset, options.depth);
    assert_eq!(
        json_without_inline(&on_inline),
        json_without_inline(&on_file),
        "{on_inline:?}\n{on_file:?}"
    );
    // The witnesses agree cycle by cycle, assertion, cover and vacuous pass
    // alike.
    let Report::Checked {
        results: inline_results,
        covers: Some(inline_covers),
        ..
    } = &on_inline
    else {
        panic!("{on_inline:?}")
    };
    let Report::Checked {
        results: file_results,
        covers: Some(file_covers),
        ..
    } = &on_file
    else {
        panic!("{on_file:?}")
    };
    assert_eq!(inline_results.len(), file_results.len());
    for (inline, file) in inline_results.iter().zip(file_results) {
        assert_eq!(
            json_without_inline(inline),
            json_without_inline(&file),
            "{inline:?}\n{file:?}"
        );
    }
    assert_eq!(
        json_without_inline(inline_covers),
        json_without_inline(file_covers)
    );
    // Each result says where its item stands, and the file's says nothing.
    assert!(inline_results.iter().all(|result| matches!(
        result,
        Assertion::BoundedPass {
            inline: Some(_),
            ..
        } | Assertion::Violated {
            inline: Some(_),
            ..
        }
    )));
    assert!(inline_results.iter().all(|result| match result {
        Assertion::BoundedPass { inline, .. } | Assertion::Violated { inline, .. } => {
            inline
                .as_ref()
                .is_some_and(|inline| inline.instance.is_empty())
        }
        _ => false,
    }));
    let Assertion::Violated {
        property: 0,
        cycle: 2,
        start: 2,
        inline: Some(Inline { instance, line, .. }),
        ..
    } = &inline_results[0]
    else {
        panic!("{:?}", inline_results[0])
    };
    assert_eq!((instance.as_str(), *line), ("", 31));
    assert!(matches!(
        &on_inline,
        Report::Checked {
            total: 3,
            violated: 1,
            ..
        }
    ));
    // The same items in one check: those of the file follow the inline ones.
    let Report::Checked {
        results: both_results,
        total: 4,
        ..
    } = case.batch_items(&both, options.reset, options.depth)
    else {
        panic!()
    };
    assert_eq!(
        both_results.iter().map(shape_of).collect::<Vec<_>>(),
        [
            (0, "violated", Some(2), Some(2)),
            (3, "pass", None, None),
            (4, "vacuous", None, None),
            (5, "pass", None, None)
        ]
    );
    assert!(both_results[..3].iter().all(|result| match result {
        Assertion::BoundedPass { inline, .. } | Assertion::Violated { inline, .. } => {
            inline.is_some()
        }
        _ => false,
    }));
    assert!(matches!(
        &both_results[3],
        Assertion::BoundedPass { inline: None, .. }
    ));
}

#[test]
fn child_items_come_in_the_order_of_the_expansion_and_bind_through_the_instance() {
    let items = inline_items(INLINE_LEAF);
    assert_eq!(
        places(&items),
        [
            ("assert", "", 36),
            ("assert", "u0", 68),
            ("assert", "u0", 69),
            ("assert", "u0", 70),
            ("cover", "u0", 71),
            ("assert", "u1", 68),
            ("assert", "u1", 69),
            ("assert", "u1", 70),
            ("cover", "u1", 71),
            ("assert", "u2", 68),
            ("assert", "u2", 69),
            ("assert", "u2", 70),
            ("cover", "u2", 71),
            ("assert", "m0", 49),
            ("assert", "m0.inner", 68),
            ("assert", "m0.inner", 69),
            ("assert", "m0.inner", 70),
            ("cover", "m0.inner", 71),
        ]
    );
    // The lines are those of the netlist, and each item says the same as
    // its inline identity.
    assert!(items.iter().all(|item| item
        .inline
        .as_ref()
        .is_some_and(|inline| inline.line == item.line)));
    // The expansion of each instance binds the nets of the leaf to what the
    // instance joins them to.
    let hier = Hier::new(INLINE_LEAF);
    let expansion_of = |property: usize| {
        items[property]
            .expansion
            .clone()
            .expect("an item below the top module has an expansion")
    };
    assert!(items[0].expansion().is_none());
    let (u0, u1, u2, inner) = (
        expansion_of(1),
        expansion_of(5),
        expansion_of(9),
        expansion_of(14),
    );
    // The top module, whose bits the flattened netlist keeps.
    let top = hier.module();
    assert_eq!(
        u0.nets.iter().map(|net| net.name()).collect::<Vec<_>>(),
        ["ck", "rst_n", "a", "b", "y", "n", "d"]
    );
    let signal =
        |expansion: &formal_lec::frontend::verilog::Expansion, name: &str, index: Option<i32>| {
            let net = expansion.net(name).unwrap();
            let bit = match index {
                Some(index) => net.bit(index).unwrap(),
                None => net.bits().next().unwrap(),
            };
            expansion.bits[bit.index() as usize]
        };
    let top_bit = |name: &str, index: Option<i32>| {
        let net = top.net(name).unwrap();
        Signal::Net(match index {
            Some(index) => net.bit(index).unwrap(),
            None => net.bits().next().unwrap(),
        })
    };
    // `a[1]` is `x[1]` in `u0`, `w[7]` in `u1` and the input `c` in `u2`;
    // `a[0]` of `u2` is the constant of its concatenation; the internal nets
    // of an instance are its own, so they are no bit of the top module.
    assert_eq!(signal(&u0, "a", Some(1)), top_bit("x", Some(1)));
    assert_eq!(signal(&u0, "a", Some(0)), top_bit("x", Some(0)));
    assert_eq!(signal(&u1, "a", Some(1)), top_bit("w", Some(7)));
    assert_eq!(signal(&u1, "a", Some(0)), top_bit("w", Some(6)));
    assert_eq!(signal(&u2, "a", Some(1)), top_bit("c", None));
    assert_eq!(signal(&u2, "a", Some(0)), Signal::Const(false));
    assert_eq!(signal(&inner, "a", Some(1)), top_bit("x", Some(1)));
    assert_eq!(signal(&inner, "b", None), top_bit("b2", None));
    assert_eq!(signal(&u0, "b", None), top_bit("b0", None));
    assert_eq!(signal(&u1, "b", None), top_bit("b1", None));
    assert_eq!(signal(&u0, "y", None), top_bit("y0", None));
    // The clock of every instance is the clock of the top module, and the
    // reset its reset.
    for expansion in [&u0, &u1, &u2, &inner] {
        assert_eq!(signal(expansion, "ck", None), top_bit("clk", None));
        assert_eq!(signal(expansion, "rst_n", None), top_bit("rst_n", None));
        assert!(!matches!(
            signal(expansion, "n", None),
            Signal::Net(bit) if top.location(bit).is_some()
        ));
    }
    // Every instance gives its own results, by what its ports are joined to.
    let report = hier.batch(&items, Some(RESET), 4);
    let Report::Checked {
        results,
        covers: Some(covers),
        total: 14,
        violated: 9,
        unknown: 0,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!(
        results.iter().map(shape_of).collect::<Vec<_>>(),
        [
            (0, "violated", Some(2), Some(2)),
            // `u0`: `b0 && x == 2'b11 |=> y0` fails in cycle 1 after the reset.
            (1, "pass", None, None),
            (2, "violated", Some(1), Some(0)),
            (3, "violated", Some(2), Some(2)),
            // `u1`, its `a` the part select `w[7:6]` with other bounds.
            (5, "pass", None, None),
            (6, "violated", Some(1), Some(0)),
            (7, "violated", Some(2), Some(2)),
            // `u2`: with `a[0]` a constant 0, `a == 2'b11` never matches.
            (9, "pass", None, None),
            (10, "vacuous", None, None),
            (11, "violated", Some(2), Some(2)),
            // `m0`, then its own leaf, two levels down.
            (13, "violated", Some(2), Some(0)),
            (14, "pass", None, None),
            (15, "violated", Some(1), Some(0)),
            (16, "violated", Some(2), Some(2)),
        ]
    );
    for result in results {
        let (property, inline) = match result {
            Assertion::BoundedPass {
                property, inline, ..
            }
            | Assertion::Violated {
                property, inline, ..
            } => (*property, inline),
            result => panic!("{result:?}"),
        };
        assert_eq!(inline, &items[property].inline, "{result:?}");
    }
    assert_eq!(
        covers
            .results
            .iter()
            .map(|cover| match cover {
                Cover::Reached {
                    property,
                    cycle,
                    start,
                    ..
                } => (*property, "reached", Some(*cycle), Some(*start)),
                cover => panic!("{cover:?}"),
            })
            .collect::<Vec<_>>(),
        [
            (4, "reached", Some(2), Some(2)),
            (8, "reached", Some(2), Some(2)),
            (12, "reached", Some(2), Some(2)),
            (17, "reached", Some(2), Some(2))
        ]
    );
}

#[test]
fn composed_assertions_and_covers_use_each_childs_port_binding() {
    let hier = Hier::new(
        "module top (input clk, input d, output y);
             assign y = d;
             leaf high (.ck(clk), .a(1'b1));
             leaf low  (.ck(clk), .a(1'b0));
         endmodule
         module leaf (input ck, input a);
             p: assert property (@(posedge ck) (a intersect 1'b1) |=> !a);
             c: cover property (@(posedge ck) (a intersect 1'b1) ##1 a);
         endmodule",
    );
    let netlist = hier.netlist();
    let items = inline::read(&netlist, &[]).unwrap();
    let options = Options {
        depth: 1,
        ..Options::default()
    };
    let report = check(&netlist, &items, &options);
    let Report::Checked {
        results,
        covers: Some(covers),
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!(
        results.iter().map(shape_of).collect::<Vec<_>>(),
        [
            (0, "violated", Some(1), Some(0)),
            (2, "vacuous", None, None)
        ]
    );
    assert!(
        matches!(
            covers.results.as_slice(),
            [
                Cover::Reached {
                    start: 0,
                    cycle: 1,
                    ..
                },
                Cover::NotReached { .. }
            ]
        ),
        "{report:?}"
    );
    trace::vcd(&netlist, &items, &options, &results[0]).unwrap();
    trace::cover_vcd(&netlist, &items, &options, &covers.results[0]).unwrap();
}

#[test]
fn an_assumption_of_a_child_module_binds_through_a_constant_and_a_part_select() {
    // `b |-> a[0]` in the leaf: `b0 |-> x[0]` in `u0`, `b1 |-> w[6]` in
    // `u1`, `b1 |-> 1'b0` in `u2`, so `b1` can never be set, and
    // `b2 |-> x[0]` in `m0.inner`.
    let source = leaf_with(
        "    seen: cover property (@(posedge ck) y);",
        "    assume property (@(posedge ck) b |-> a[0]);\n    seen: cover property (@(posedge ck) y);",
    );
    let items = inline_items(&source);
    let hier = Hier::new(&source);
    let report = hier.batch(&items, Some(RESET), 4);
    let Report::Checked {
        results,
        covers: Some(covers),
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!(
        results.iter().map(shape_of).collect::<Vec<_>>(),
        [
            (0, "violated", Some(2), Some(2)),
            (1, "pass", None, None),
            (2, "violated", Some(1), Some(0)),
            (3, "violated", Some(2), Some(2)),
            // `b1` is held low by the assumption of `u2`, so `y1` never
            // leaves 0 and the request of `u1` never comes. The assumption
            // takes an item index in each instance.
            (6, "pass", None, None),
            (7, "vacuous", None, None),
            (8, "pass", None, None),
            // `y` of `u2` is `c & b1`, which stays 0.
            (11, "pass", None, None),
            (12, "vacuous", None, None),
            (13, "pass", None, None),
            (16, "violated", Some(2), Some(0)),
            (17, "pass", None, None),
            (18, "violated", Some(1), Some(0)),
            (19, "violated", Some(2), Some(2)),
        ]
    );
    assert_eq!(
        places(&items)[4].1,
        "u0",
        "the assumption follows the assertions of its instance"
    );
    assert_eq!(
        covers
            .results
            .iter()
            .map(|cover| (cover_property(cover), cover_verdict(cover)))
            .collect::<Vec<_>>(),
        [
            (5, "reached"),
            (10, "not_reached"),
            (15, "not_reached"),
            (21, "reached")
        ]
    );
    // Without the assumption the same items see `b1` free.
    let free = Hier::new(INLINE_LEAF).batch(&inline_items(INLINE_LEAF), Some(RESET), 4);
    let Report::Checked { results, .. } = &free else {
        panic!()
    };
    assert_eq!(
        shape_of(by_property(results, 6)),
        (6, "violated", Some(1), Some(0))
    );
}

fn cover_property(cover: &Cover) -> usize {
    match cover {
        Cover::Reached { property, .. }
        | Cover::NotReached { property, .. }
        | Cover::ContradictoryAssumptions { property, .. }
        | Cover::Unknown { property, .. } => *property,
    }
}

fn cover_verdict(cover: &Cover) -> &'static str {
    match cover {
        Cover::Reached { .. } => "reached",
        Cover::NotReached { .. } => "not_reached",
        Cover::ContradictoryAssumptions { .. } => "contradictory",
        Cover::Unknown { .. } => "unknown",
    }
}

#[test]
fn a_name_a_child_module_lacks_is_unknown_and_never_a_net_of_its_parent() {
    // `x` is a net of the top module and of no leaf: the parent's net must
    // not answer for it.
    let source = leaf_with(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(posedge ck) x |-> n == (a[1] ^ a[0]));",
    );
    let items = inline_items(&source);
    let report = Hier::new(&source).batch(&items, Some(RESET), 4);
    let Report::Checked {
        results,
        violated: 9,
        unknown: 4,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    let unknown: Vec<_> = results
        .iter()
        .filter_map(|result| match result {
            Assertion::Unknown {
                property,
                inline,
                diagnostics,
                ..
            } => Some((*property, inline, diagnostics)),
            _ => None,
        })
        .collect();
    assert_eq!(
        unknown
            .iter()
            .map(|(property, inline, _)| (
                *property,
                inline.as_ref().map(|inline| inline.instance.as_str())
            ))
            .collect::<Vec<_>>(),
        [
            (1, Some("u0")),
            (5, Some("u1")),
            (9, Some("u2")),
            (14, Some("m0.inner"))
        ]
    );
    for (property, _, diagnostics) in &unknown {
        assert_eq!(
            diagnostics
                .iter()
                .map(|diagnostic| (
                    diagnostic.kind,
                    diagnostic.name.as_str(),
                    diagnostic.detail.as_str()
                ))
                .collect::<Vec<_>>(),
            [(
                DiagnosticKind::Property,
                items[*property].name().as_str(),
                "`x` is not a net of the module"
            )],
            "one diagnostic, named under the path of the instance"
        );
    }
    let names: Vec<&str> = unknown
        .iter()
        .map(|(_, _, diagnostics)| diagnostics[0].name.as_str())
        .collect();
    assert_eq!(
        names,
        ["u0.p_xor", "u1.p_xor", "u2.p_xor", "m0.inner.p_xor"]
    );
    // An assumption that cannot be binds nothing: the batch is unknown, and
    // the diagnostic says where the statement stands.
    let source = leaf_with(
        "    seen: cover property (@(posedge ck) y);",
        "    assume property (@(posedge ck) x);\n    seen: cover property (@(posedge ck) y);",
    );
    let items = inline_items(&source);
    let options = Options {
        depth: 2,
        reset: Some(RESET),
        limits: limits(),
        ..Options::default()
    };
    let Report::Unknown {
        total, diagnostics, ..
    } = check(&Hier::new(&source).netlist(), &items, &options)
    else {
        panic!("expected an unknown batch")
    };
    assert_eq!(total, 4);
    // Diagnostics are sorted, so the path of `m0.inner` comes first.
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostic| diagnostic.name.as_str())
            .collect::<Vec<_>>(),
        ["m0.inner.line 71", "u0.line 71", "u1.line 71", "u2.line 71"]
    );
}

#[test]
fn a_child_clock_must_be_the_clock_port_its_instance_is_joined_to() {
    // The leaf samples `b`, which is not the clock the flip-flops take.
    let wrong = leaf_with(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(posedge b) n == (a[1] ^ a[0]));",
    );
    let items = inline_items(&wrong);
    let report = Hier::new(&wrong).batch(&items, Some(RESET), 2);
    let Report::Checked { results, .. } = &report else {
        panic!("{report:?}")
    };
    let clocks: Vec<_> = results
        .iter()
        .filter_map(|result| match result {
            Assertion::Unknown {
                property,
                diagnostics,
                ..
            } => Some((*property, diagnostics)),
            _ => None,
        })
        .collect();
    assert_eq!(
        clocks
            .iter()
            .map(|(property, diagnostics)| (
                *property,
                diagnostics[0].kind,
                diagnostics[0].name.as_str(),
                diagnostics[0].detail.as_str()
            ))
            .collect::<Vec<_>>(),
        [
            (1, DiagnosticKind::PropertyClock, "b", "property at line 68 of instance `u0` samples the posedge of `b`, which is not the posedge of `clk` the netlist is clocked by"),
            (5, DiagnosticKind::PropertyClock, "b", "property at line 68 of instance `u1` samples the posedge of `b`, which is not the posedge of `clk` the netlist is clocked by"),
            (9, DiagnosticKind::PropertyClock, "b", "property at line 68 of instance `u2` samples the posedge of `b`, which is not the posedge of `clk` the netlist is clocked by"),
            (14, DiagnosticKind::PropertyClock, "b", "property at line 68 of instance `m0.inner` samples the posedge of `b`, which is not the posedge of `clk` the netlist is clocked by"),
        ]
    );
    // A clock port of a child that the instance joins to another input is
    // not the clock either, and a name no module holds is an external clock
    // the flip-flops do not take.
    let joined = "module top (input wire clk, input wire rst_n, input wire d, output wire q);
    dfq r (.D(d), .CP(clk), .Q(q));
    gate g (.ck(d), .a(q));
endmodule
module gate (input wire ck, input wire a);
    p: assert property (@(posedge ck) a);
endmodule";
    let items = inline_items(joined);
    let report = Hier::new(joined).batch(&items, Some(RESET), 2);
    let Report::Checked {
        results,
        unknown: 1,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    let Assertion::Unknown {
        property: 0,
        inline,
        diagnostics,
        ..
    } = &results[0]
    else {
        panic!("{results:?}")
    };
    assert_eq!(
        inline.as_ref().map(|inline| inline.instance.as_str()),
        Some("g")
    );
    assert_eq!(
        diagnostics
            .iter()
            .map(|diagnostic| (diagnostic.kind, diagnostic.name.as_str(), diagnostic.detail.as_str()))
            .collect::<Vec<_>>(),
        [(DiagnosticKind::PropertyClock, "ck", "property at line 6 of instance `g` samples the posedge of `ck`, which is not the posedge of `clk` the netlist is clocked by")]
    );
    let external = leaf_with(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(negedge ext) n == (a[1] ^ a[0]));",
    );
    let items = inline_items(&external);
    let report = Hier::new(&external).batch(&items, Some(RESET), 2);
    let Report::Checked { results, .. } = &report else {
        panic!("{report:?}")
    };
    let Assertion::Unknown { diagnostics, .. } = &results[1] else {
        panic!("{results:?}")
    };
    assert_eq!(
        (diagnostics[0].name.as_str(), diagnostics[0].detail.as_str()),
        (
            "ext",
            "property at line 68 samples the negedge of `ext`, expected the posedge of `clk`"
        )
    );
}

#[test]
fn a_child_clock_on_the_wrong_edge_is_unknown() {
    // The net is the one the flip-flop takes; only the edge differs.
    let source = "module top (input wire clk, input wire d, output wire q);
    dfq r (.D(d), .CP(clk), .Q(q));
    leaf g (.ck(clk), .a(q));
endmodule
module leaf (input wire ck, input wire a);
    p: assert property (@(negedge ck) a);
endmodule";
    let items = inline_items(source);
    let report = Hier::new(source).batch(&items, None, 1);
    let Report::Checked {
        results,
        violated: 0,
        unknown: 1,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    let Assertion::Unknown { diagnostics, .. } = &results[0] else {
        panic!("{results:?}")
    };
    assert_eq!(
        (diagnostics[0].kind, diagnostics[0].detail.as_str()),
        (
            DiagnosticKind::PropertyClock,
            "property at line 6 of instance `g` samples the negedge of `ck`, which is not the posedge of `clk` the netlist is clocked by"
        )
    );
}

#[test]
fn children_on_opposite_edges_of_a_combinational_clock_do_not_mix() {
    // The first item fixes the edge for the batch.
    let source = "module top (input wire clk, input wire x, output wire y);
    assign y = x;
    rise r (.ck(clk), .a(y));
    fall f (.ck(clk), .a(y));
endmodule
module rise (input wire ck, input wire a);
    p: assert property (@(posedge ck) a == a);
endmodule
module fall (input wire ck, input wire a);
    p: assert property (@(negedge ck) a == a);
endmodule";
    let items = inline_items(source);
    let report = Hier::new(source).batch(&items, None, 1);
    let Report::Checked {
        results,
        unknown: 1,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert!(
        matches!(&results[0], Assertion::BoundedPass { .. }),
        "{results:?}"
    );
    let Assertion::Unknown { diagnostics, .. } = &results[1] else {
        panic!("{results:?}")
    };
    assert_eq!(diagnostics[0].kind, DiagnosticKind::PropertyClock);
}

#[test]
fn a_combinational_netlist_samples_on_the_clock_a_child_names() {
    let source = "module top (input wire clk, input wire [1:0] x, output wire y);
    leaf c (.ck(clk), .a(x), .b(x[1]), .y(y));
endmodule
module leaf (input wire ck, input wire [1:2] a, input wire b, output wire y);
    assign y = b;
    assert property (@(posedge ck) a[1] |-> !b);
    p: assert property (@(posedge ck) y == b);
endmodule
module alone (input wire a);
    assert property (@(posedge a) a);
endmodule";
    let hier = Hier::new(source);
    // Two modules that nothing instantiates: the top module is named.
    assert!(matches!(
        inline::read(&Netlist { top: None, ..hier.netlist() }, &[]),
        Err(InlineError::Hierarchy(diagnostics)) if diagnostics.iter().all(|d| d.kind == DiagnosticKind::TopModule)
    ));
    // The assertion of `alone`, which the top module does not instantiate,
    // gives no item; the first item is the leaf's under `c`, and its `ck`
    // declares the sampling clock `clk` of the top module.
    let netlist = Netlist {
        top: Some("top"),
        ..hier.netlist()
    };
    let items = inline::read(&netlist, &[]).unwrap();
    assert_eq!(places(&items), [("assert", "c", 6), ("assert", "c", 7)]);
    let options = Options {
        depth: 1,
        limits: limits(),
        ..Options::default()
    };
    let report = check(&netlist, &items, &options);
    let Report::Checked {
        results,
        total: 2,
        violated: 1,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    // `a[1]` is `x[1]`, and so is `b`: the first assertion fails at once.
    assert_eq!(shape_of(&results[0]), (0, "violated", Some(0), Some(0)));
    assert_eq!(shape_of(&results[1]), (1, "pass", None, None));
    let Assertion::Violated {
        inline: Some(inline),
        ..
    } = &results[0]
    else {
        panic!()
    };
    assert_eq!((inline.instance.as_str(), inline.line), ("c", 6));
}

#[test]
fn a_label_the_top_module_shares_with_the_properties_file_is_an_error() {
    let hier = Hier::new(INLINE_LEAF);
    let collision = items("top_hold: assert property (@(posedge clk) a);");
    assert_eq!(
        inline::read(&hier.netlist(), &collision),
        Err(InlineError::Label {
            name: "top_hold".to_owned(),
            first: "line 36 of the netlist".to_owned(),
            second: "line 1 of the properties file".to_owned(),
        })
    );
    // Two statements of one module are read one by one, so a label the top
    // module uses twice is refused here, as a properties file would be.
    let twice = counter_with(concat!(
        "    p: assert property (@(posedge clk) en);\n",
        "    p: assert property (@(posedge clk) !en);"
    ));
    let twice = Hier::new(&twice);
    assert!(matches!(
        inline::read(&twice.netlist(), &[]),
        Err(InlineError::Label { name, first, second })
            if name == "p" && first == "line 31 of the netlist" && second == "line 32 of the netlist"
    ));
    // A label of a child module is under the path of its instance, so the
    // properties file may use it too.
    let shared = items("p_hold: assert property (@(posedge clk) a);");
    let items = inline::read(&hier.netlist(), &shared).unwrap();
    assert_eq!(items.len(), 19);
    assert_eq!(items[18].inline, None);
}

#[test]
fn a_statement_outside_the_subset_is_an_error_at_its_line_of_the_netlist() {
    let source = leaf_with(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(posedge ck) n[->0] ##1 a[0]);",
    );
    let hier = Hier::new(&source);
    assert_eq!(
        inline::read(&hier.netlist(), &[]),
        Err(InlineError::Assertion {
            instance: "u0".to_owned(),
            error: formal_lec::sva::SvaError {
                line: 68,
                kind: ErrorKind::Unsupported(Construct::Repetition),
                message: "a goto or non-consecutive repetition with a zero lower bound is not \
                          supported: found [->0]"
                    .to_owned(),
            },
        })
    );
    // A statement of the top module reports no instance, and the line is
    // the line of the netlist: the first statement outside the subset stops
    // the read.
    let top = Hier::new(&counter_with(
        "    assert property (@(posedge clk) en[->0] |-> wrap);",
    ));
    assert!(matches!(
        inline::read(&top.netlist(), &[]),
        Err(InlineError::Assertion { instance, error })
            if instance.is_empty() && error.line == 31 && error.kind == ErrorKind::Unsupported(Construct::Repetition)
    ));
    // A hierarchy that cannot be expanded is left to the check to report:
    // the reader gives its diagnostics, and says nothing of the assertions.
    let recursive = "module top (input wire clk);
    top u (.clk(clk));
    assert property (@(posedge clk) clk);
endmodule";
    let hier = Hier::new(recursive);
    let Err(InlineError::Hierarchy(diagnostics)) = inline::read(&hier.netlist(), &[]) else {
        panic!("expected the hierarchy to be refused")
    };
    assert!(diagnostics
        .iter()
        .all(|diagnostic| diagnostic.side.is_none()));
    let Report::Unknown {
        diagnostics: checked,
        ..
    } = hier.batch(&[], None, 1)
    else {
        panic!("expected an unknown check")
    };
    assert_eq!(diagnostics, checked);
}

#[test]
fn a_bit_a_constant_joins_is_unknown_before_the_first_cycle_like_a_net() {
    // `!$past(a[0])` fails in cycle 0 for every instance, `u2` included,
    // whose `a[0]` is `1'b0`: the trace evaluator knows no value of a net
    // before the first tick, and the compiler reads the bit the same way.
    let source = leaf_with(
        "    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));",
        "    p_xor: assert property (@(posedge ck) !$past(a[0]));",
    );
    let items = inline_items(&source);
    let hier = Hier::new(&source);
    let options = Options {
        depth: 3,
        reset: Some(RESET),
        limits: limits(),
        ..Options::default()
    };
    let report = hier.batch(&items, options.reset, options.depth);
    let Report::Checked { results, .. } = &report else {
        panic!("{report:?}")
    };
    for property in [1, 5, 9, 14] {
        assert_eq!(
            shape_of(by_property(results, property)),
            (property, "violated", Some(0), Some(0)),
            "{results:?}"
        );
    }
    // The trace of the instance whose bit is a constant replays to the result.
    let violated = by_property(results, 9);
    let text = trace::vcd(&hier.netlist(), &items, &options, violated).unwrap();
    assert!(text.contains(" u2.y $end"), "{text}");
}

/// Every verdict of the compiled comparisons is the evaluator's, on every
/// value of the inputs at cycle 0, and on every pair of values at cycles 0
/// and 1.
#[test]
fn comparisons_of_unequal_widths_match_the_evaluator_on_every_input() {
    let case = Case::new(
        "module m (input a, input [1:0] v, input [0:2] w, output q); assign q = a; endmodule",
    );
    let bodies = [
        "~a == 4'd0",
        "~a < 4'd2",
        "~(!a) == 4'd0",
        "~a",
        "~a && v",
        "a < v",
        "v <= w",
        "w > v",
        "v >= w[1:2]",
        "v[1] != w",
        "w[0:1] == v",
        "(~a & w) < v",
        "(~v ^ w) >= 4'd5",
        "(v | ~w[2]) > w",
        "~(v & w) <= 4'd12",
        "~(a == v) > 2'd2",
        "$countones(w) <= v",
        "$countones(v) == $countones(w)",
        "~$countones(v) < $countones(w)",
        "~$countones(v) > $countones(w)",
        "~$countones(v) >= w",
        "(~$countones(v) | $countones(a)) <= $countones(w)",
        "$past(~$countones(v)) < $countones(w)",
        "$past(v) < w",
        "!($past(v) < w)",
        "$past(v) <= 3'd7",
        "~$past(a) == 4'd0",
        "!(~$past(a) == 4'd0)",
        "($past(w[0:1]) | 3'd4) != v",
        "!(($past(w[0:1]) | 3'd4) == v)",
        "$past(~a) > v",
        "a < v <= w == a",
    ];
    // `bits` holds `a`, then `v` from bit 1, then `w[0:2]` from bit 3.
    let pin = |bits: u32| {
        format!(
            "a == 1'd{} && v == 2'd{} && w == 3'd{}",
            bits & 1,
            bits >> 1 & 3,
            bits >> 3
        )
    };
    let column = |values: &[u32], from: u32, width: u32| -> Vec<Vec<bool>> {
        values
            .iter()
            .map(|bits| {
                (from..from + width)
                    .rev()
                    .map(|i| bits >> i & 1 == 1)
                    .collect()
            })
            .collect()
    };
    let one_tick = (0..64).map(|bits| vec![bits]);
    let two_ticks = (0..64 * 64).map(|pair| vec![pair % 64, pair / 64]);
    for values in one_tick.chain(two_ticks) {
        let depth = values.len() - 1;
        let pins: Vec<String> = values.iter().map(|&bits| pin(bits)).collect();
        let source: String = bodies
            .iter()
            .map(|body| {
                format!(
                    "assert property (@(posedge clk) {} |-> {body});\n",
                    pins.join(" ##1 ")
                )
            })
            .collect();
        let items = items(&source);
        let mut trace = Trace::new(values.len());
        trace
            .add_bit(
                "a",
                &values.iter().map(|bits| bits & 1 == 1).collect::<Vec<_>>(),
            )
            .unwrap();
        trace.add_bus("v", (1, 0), column(&values, 1, 2)).unwrap();
        trace.add_bus("w", (0, 2), column(&values, 3, 3)).unwrap();
        let options = Options {
            depth,
            ..Options::default()
        };
        let Report::Checked { results, .. } = check(&case.netlist(), &items, &options) else {
            panic!("expected results")
        };
        for ((item, result), body) in items.iter().zip(&results).zip(&bodies) {
            // Only the attempt from cycle 0 reads every pinned cycle.
            let expected = match item.property.evaluate(&trace).unwrap()[0] {
                Verdict::Holds => Expected::Passed,
                Verdict::Fails { tick } => Expected::Violated(tick),
                other => panic!("{body} on {values:?}: {other:?}"),
            };
            assert_eq!(shape(result), expected, "{body} on {values:?}");
        }
    }
}

#[test]
fn a_clock_a_child_lacks_is_never_a_port_of_its_parent() {
    let source = "module top (input wire clk, input wire d, output wire q);
    dfq r (.D(d), .CP(clk), .Q(q));
    leaf g (.a(q));
    p: assert property (@(posedge clk) q);
endmodule
module leaf (input wire a);
    allow: assume property (@(posedge clk) a);
endmodule";
    let inline = inline_items(source);
    let report = Hier::new(source).batch(&inline, None, 1);
    let Report::Unknown { diagnostics, .. } = &report else {
        panic!("{report:?}")
    };
    assert_eq!(diagnostics[0].kind, DiagnosticKind::PropertyClock);

    // On a combinational netlist, the external clock of a child that comes
    // first is not the port `clk` a property of the file names.
    let source = "module top (input wire clk, input wire x, output wire y);
    assign y = x;
    leaf g (.a(y));
endmodule
module leaf (input wire a);
    p: assert property (@(posedge clk) a == a);
endmodule";
    let hier = Hier::new(source);
    let file = items("q: assert property (@(posedge clk) y == x);");
    let all = inline::read(&hier.netlist(), &file).unwrap();
    let report = hier.batch(&all, None, 1);
    let Report::Checked {
        results,
        unknown: 1,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert!(matches!(&results[0], Assertion::BoundedPass { .. }));
    assert!(matches!(&results[1], Assertion::Unknown { .. }));
}

#[test]
fn an_empty_batch_needs_no_sampling_clock() {
    let hier = Hier::new("module top (input wire a, output wire y); assign y = a; endmodule");
    let report = hier.batch(&[], None, 0);
    assert!(
        matches!(report, Report::Checked { total: 0, .. }),
        "{report:?}"
    );
}

#[test]
fn like_assumptions_keep_a_diagnostic_each() {
    let source = "module top (input wire clk, input wire d, output wire q);
    dfq r (.D(d), .CP(clk), .Q(q));
    leaf left (.ck(d), .a(q));
    leaf right (.ck(d), .a(q));
    assume property (@(negedge clk) q);
endmodule
module leaf (input wire ck, input wire a);
    assume property (@(posedge ck) a);
endmodule";
    let hier = Hier::new(source);
    let file = items("\nassume property (@(negedge clk) q);");
    let all = inline::read(&hier.netlist(), &file).unwrap();
    let report = hier.batch(&all, None, 0);
    let Report::Unknown {
        total: 4,
        diagnostics,
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!(diagnostics.len(), 4, "{diagnostics:?}");
}

#[test]
fn a_report_on_a_child_item_round_trips() {
    let source = "module top (input wire clk, input wire d, output wire q);
    dfq r (.D(d), .CP(clk), .Q(q));
    leaf g (.ck(clk), .a(q));
endmodule
module leaf (input wire ck, input wire a);
    p: assert property (@(posedge ck) a == a);
endmodule";
    let items = inline_items(source);
    let report = Hier::new(source).batch(&items, None, 0);
    let parsed: Report = serde_json::from_str(&report.to_json()).expect("the JSON reads back");
    assert_eq!(parsed, report);
}

/// Two top modules that join the net of the same leaf instance to different
/// constants.
const TWO_TOPS: &str = "module gold (input clk, input d, output y);
    assign y = d;
    leaf u (.ck(clk), .a(1'b1));
endmodule
module gate (input clk, input d, output y);
    assign y = d;
    leaf u (.ck(clk), .a(1'b0));
endmodule
module other (input clk, input d, output y);
    assign y = d;
    spare u (.ck(clk));
endmodule
module leaf (input ck, input a);
    p: assert property (@(posedge ck) a);
endmodule
module spare (input ck);
endmodule";

#[test]
fn a_child_property_binds_to_the_top_module_the_check_is_given() {
    let hier = Hier::new(TWO_TOPS);
    let top = |name: &'static str| Netlist {
        top: Some(name),
        ..hier.netlist()
    };
    let options = Options {
        limits: limits(),
        ..Options::default()
    };
    let from_gold = inline::read(&top("gold"), &[]).unwrap();
    let from_gate = inline::read(&top("gate"), &[]).unwrap();
    assert_eq!(
        check(&top("gate"), &from_gold, &options),
        check(&top("gate"), &from_gate, &options)
    );
    let Report::Checked { violated: 1, .. } = check(&top("gate"), &from_gold, &options) else {
        panic!("the leaf of `gate` reads `1'b0`")
    };
    // Replay binds the same way.
    let Report::Checked { results, .. } = check(&top("gate"), &from_gold, &options) else {
        unreachable!()
    };
    assert_eq!(
        trace::vcd(&top("gate"), &from_gold, &options, &results[0]).unwrap(),
        trace::vcd(&top("gate"), &from_gate, &options, &results[0]).unwrap()
    );
    assert!(matches!(
        trace::vcd(&top("other"), &from_gold, &options, &results[0]),
        Err(trace::Error::Unknown { .. })
    ));
    let Report::Checked { violated: 0, .. } = check(&top("gold"), &from_gate, &options) else {
        panic!("the leaf of `gold` reads `1'b1`")
    };
    // `other` holds no such statement under `u`: nothing is judged.
    let report = check(&top("other"), &from_gold, &options);
    let Report::Unknown { diagnostics, .. } = &report else {
        panic!("{report:?}")
    };
    assert!(
        matches!(&diagnostics[..], [diagnostic] if diagnostic.name == "u.p"
            && diagnostic.detail.contains("does not hold this statement")),
        "{diagnostics:?}"
    );
}

#[test]
fn a_netlist_diagnostic_of_each_child_assumption_says_where_it_stands() {
    let source = "module top (input clk, input d, output y);
    assign y = d;
    leaf left (.ck(clk));
    leaf right (.ck(clk));
endmodule
module leaf (input ck);
    must: assume property (@(posedge ck) ck);
endmodule";
    let report = Hier::new(source).batch(&inline_items(source), None, 0);
    let Report::Unknown { diagnostics, .. } = &report else {
        panic!("{report:?}")
    };
    let details: Vec<_> = diagnostics
        .iter()
        .map(|diagnostic| {
            assert_eq!(diagnostic.kind, DiagnosticKind::ClockAsData);
            diagnostic.detail.as_str()
        })
        .collect();
    assert_eq!(details.len(), 2, "{details:?}");
    for (property, instance) in ["left", "right"].into_iter().enumerate() {
        let origin = format!("(property {property} of instance `{instance}`, line 7)");
        assert!(
            details.iter().any(|detail| detail.ends_with(&origin)),
            "{details:?}"
        );
    }
}
// The proof by `k`-induction, `formal_lec::sva::induction`, on the same
// simulator and exhaustive search.

const HOLD: &str = include_str!("../fixtures/lec/hold_gate.v");
const REQUEST: &str = include_str!("../fixtures/lec/request_gate.v");
const ISLAND: &str = include_str!("../fixtures/lec/island_gate.v");

/// The options of a proof with `k` up to `max_k`, distinct states as
/// `distinct` says, and the given reset.
fn proving(max_k: usize, distinct: bool, reset: Option<Reset<'_>>) -> induction::Options<'_> {
    induction::Options {
        open_range_steps: formal_lec::sva::bounded::MAX_OPEN_RANGE_STEPS,
        max_k,
        distinct,
        max_results: 100,
        limits: limits(),
        reset,
    }
}

/// The `Violated` result of a proof as the result of the bounded check.
fn bounded(result: &induction::Assertion) -> Assertion {
    let induction::Assertion::Violated {
        cycle,
        property,
        label,
        property_name,
        inline,
        start,
        initial,
        initial_truncated,
        cycles,
        truncated,
    } = result
    else {
        panic!("{result:?} carries no witness");
    };
    Assertion::Violated {
        cycle: *cycle,
        property: *property,
        label: label.clone(),
        property_name: property_name.clone(),
        inline: inline.clone(),
        start: *start,
        initial: initial.clone(),
        initial_truncated: *initial_truncated,
        cycles: cycles.clone(),
        truncated: *truncated,
    }
}

/// Replays the witness of a violated result of a proof on the simulator,
/// with the reset the proof ran with.
fn replay(case: &Case, result: &induction::Assertion, items: &[Item], reset: Option<Reset<'_>>) {
    let induction::Assertion::Violated { cycle, .. } = result else {
        panic!("{result:?} carries no witness");
    };
    let options = Options {
        open_range_steps: formal_lec::sva::bounded::MAX_OPEN_RANGE_STEPS,
        depth: *cycle,
        max_results: 100,
        limits: limits(),
        reset,
        budget: None,
    };
    case.replay(&bounded(result), items, &options);
}

/// The one result of a checked report.
fn the_result(report: &induction::Report) -> induction::Assertion {
    results_of(report).pop().expect("a result")
}

/// The results of a checked report.
fn results_of(report: &induction::Report) -> Vec<induction::Assertion> {
    match report {
        induction::Report::Checked { results, .. }
        | induction::Report::ContradictoryAssumptions { results, .. } => results.clone(),
        induction::Report::Unknown { .. } => panic!("{report:?}"),
    }
}

/// Every refutation of the proofs, checked by `rup::check`, and the
/// properties they certify.
fn checked(summary: &induction::Summary) -> Vec<usize> {
    summary
        .proofs
        .iter()
        .map(|proof| {
            let certificate = &proof.certificate;
            for refutation in [certificate.base(), certificate.step()] {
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
            }
            // The base formula assumes nothing: its one unit clause is its
            // claim, the last clause. The step assumes its premise as unit
            // clauses before its claim.
            let last = |refutation: &formal_lec::seq::induction::Refutation| {
                refutation.cnf().clauses().len() - 1
            };
            let units = |refutation: &formal_lec::seq::induction::Refutation| {
                refutation
                    .cnf()
                    .clauses()
                    .iter()
                    .enumerate()
                    .filter(|(_, clause)| clause.len() == 1)
                    .map(|(at, _)| at)
                    .collect::<Vec<_>>()
            };
            // The constant node, when the formula reaches it, is pinned by
            // the first clause.
            let pinned = usize::from(certificate.base().cnf().clauses()[0].len() == 1);
            assert!(units(certificate.base())
                .iter()
                .all(|&at| at < pinned || at == last(certificate.base())));
            assert!(units(certificate.step()).len() >= 2);
            proof.property
        })
        .collect()
}

/// The `Unknown` result of an assertion the step did not prove at `max_k`.
fn unproved(
    property: usize,
    label: Option<&str>,
    max_k: usize,
    base_cycles: usize,
) -> induction::Assertion {
    induction::Assertion::Unknown {
        property,
        label: label.map(str::to_owned),
        property_name: None,
        inline: None,
        k: max_k,
        base_cycles,
        total: 0,
        truncated: false,
        diagnostics: Vec::new(),
    }
}

#[test]
fn a_proof_by_induction_proves_the_hold_counter_with_a_checked_certificate() {
    let case = Case::new(HOLD);
    let items = one("count != 2'b11");
    // Nothing reaches 2 or 3 from the reset, and the step holds once two
    // transitions are assumed: from 2 the count is 3 one cycle later, but
    // no state reaches 2. The base case covers the two cycles of the step
    // and the one the reset is held in.
    for max_k in [2, 4, 16] {
        let summary = induction::check_with_summary(
            &case.netlist(),
            &items,
            &proving(max_k, true, Some(RESET)),
            false,
        );
        assert_eq!(
            summary.report,
            induction::Report::Checked {
                unsupported: None,
                total: 1,
                violated: 0,
                unknown: 0,
                truncated: false,
                results: vec![induction::Assertion::Proved {
                    property: 0,
                    label: None,
                    property_name: None,
                    inline: None,
                    k: 2,
                    base_cycles: 3
                }]
            }
        );
        assert_eq!(checked(&summary), [0]);
        let certificate = &summary.proofs[0].certificate;
        assert_eq!((certificate.k(), certificate.base_cycles()), (2, 3));
        assert!(summary.first_violation.is_none());
    }
    // Plain induction proves it at the same depth: the step needs no
    // distinct states here, and its base case needs no reset hold.
    let report = induction::check(&case.netlist(), &items, &proving(4, false, Some(RESET)));
    assert_eq!(
        the_result(&report),
        induction::Assertion::Proved {
            property: 0,
            label: None,
            property_name: None,
            inline: None,
            k: 2,
            base_cycles: 2
        }
    );
    // One transition does not do: the limit is named, with the cycles the
    // base case covered.
    let report = induction::check(&case.netlist(), &items, &proving(1, true, Some(RESET)));
    assert_eq!(
        report,
        induction::Report::Checked {
            unsupported: None,
            total: 1,
            violated: 0,
            unknown: 1,
            truncated: false,
            results: vec![unproved(0, None, 1, 2)]
        }
    );
    // Without the reset the registers start free, and the count can be 3 in
    // cycle 0: a violation from the base case, with a witness that replays.
    let summary =
        induction::check_with_summary(&case.netlist(), &items, &proving(4, true, None), true);
    let result = the_result(&summary.report);
    assert!(matches!(
        result,
        induction::Assertion::Violated {
            property: 0,
            label: None,
            property_name: None,
            cycle: 0,
            start: 0,
            ..
        }
    ));
    assert!(summary.proofs.is_empty());
    replay(&case, &result, &items, None);
    replay(
        &case,
        &summary.first_violation.clone().unwrap(),
        &items,
        None,
    );
    // The exhaustive search agrees: no trace from the reset fails within
    // eight cycles, and some trace without the reset fails in cycle 0.
    for trace in case.judge(&items, Some(RESET), 8) {
        assert!(trace.fails[0].iter().all(|&fails| !fails));
    }
    assert!(case
        .judge(&items, None, 1)
        .iter()
        .any(|trace| trace.fails[0][0]));
}

#[test]
fn a_pending_attempt_on_a_repeated_state_is_never_proved() {
    let case = Case::new(REQUEST);
    let body = "req |-> ##3 !req";
    let source = format!("assert property (@(posedge clk) {body});");
    // The register is the same in every cycle, so the states of the window
    // would all be equal: distinct states would refute the step at once,
    // and wrongly. A request in cycle 0 and another in cycle 3 fail the
    // attempt that starts in 0, which the base case of every limit reaches.
    let items = one(body);
    for max_k in 1..=6 {
        let summary = induction::check_with_summary(
            &case.netlist(),
            &items,
            &proving(max_k, true, None),
            true,
        );
        assert!(matches!(
            summary.report,
            induction::Report::Checked {
                unsupported: None,
                total: 1,
                violated: 1,
                unknown: 0,
                truncated: false,
                ..
            }
        ));
        assert!(summary.proofs.is_empty(), "limit {max_k}");
        let result = the_result(&summary.report);
        assert!(matches!(
            result,
            induction::Assertion::Violated {
                property: 0,
                label: None,
                property_name: None,
                cycle: 3,
                start: 0,
                truncated: false,
                initial_truncated: false,
                ..
            }
        ));
        replay(&case, &result, &items, None);
        let full = summary.first_violation.clone().unwrap();
        assert!(matches!(
            full,
            induction::Assertion::Violated {
                property: 0,
                cycle: 3,
                start: 0,
                truncated: false,
                initial_truncated: false,
                ..
            }
        ));
        replay(&case, &full, &items, None);
    }
    // The bounded check passes up to the cycle before the failure, with
    // the attempt pending, and finds the failure at the same cycle.
    assert_eq!(
        case.run(&source, None, 2),
        Assertion::BoundedPass {
            pending: None,
            property: 0,
            label: None,
            inline: None,
            property_name: None,
            depth: 2,
            antecedent: Antecedent::Matches
        }
    );
    let Assertion::Violated { cycle, start, .. } = case.run(&source, None, 3) else {
        unreachable!()
    };
    assert_eq!((cycle, start), (3, 0));
    // The exhaustive search agrees on the first failing cycle.
    let judged = case.judge(&items, None, 4);
    assert!(judged
        .iter()
        .all(|trace| !trace.fails[0][..3].iter().any(|&f| f)));
    assert!(judged.iter().any(|trace| trace.fails[0][3]));
}

#[test]
fn a_pending_request_can_fail_beyond_the_induction_base() {
    let case = Case::new(REQUEST);
    let items = one("req |-> ##3 !req");
    let reset = Some(Reset {
        input: "req",
        polarity: Polarity::ActiveLow,
        cycles: 4,
    });
    let run =
        |k| induction::check_with_summary(&case.netlist(), &items, &proving(k, true, reset), true);

    let short = run(2);
    assert_eq!(the_result(&short.report), unproved(0, None, 2, 5));
    assert!(short.proofs.is_empty());
    assert!(short.first_violation.is_none());

    let long = run(5);
    let result = the_result(&long.report);
    assert!(matches!(
        result,
        induction::Assertion::Violated {
            start: 4,
            cycle: 7,
            ..
        }
    ));
    replay(&case, &result, &items, reset);
}

#[test]
fn induction_checks_shared_inputs_without_assertions() {
    let case = Case::new("module m(input req, output q); assign q = req; endmodule");
    let options = proving(2, true, None);
    let empty_report = induction::Report::Checked {
        unsupported: None,
        total: 0,
        unknown: 0,
        violated: 0,
        truncated: false,
        results: vec![],
    };
    for items in [vec![], items("assume property (@(posedge clk) 1'b1);")] {
        assert_eq!(
            induction::check(&case.netlist(), &items, &options),
            empty_report
        );
    }
    for source in [
        "cover property (@(posedge clk) req);",
        "assume property (@(posedge clk) req or !req);",
    ] {
        let report = induction::check(&case.netlist(), &items(source), &options);
        assert!(matches!(
            report,
            induction::Report::Unknown { total: 1, .. }
        ));
    }
    let contradictory = items("assume property (@(posedge clk) req and !req);");
    let report = induction::check(&case.netlist(), &contradictory, &options);
    assert!(matches!(
        report,
        induction::Report::ContradictoryAssumptions {
            cycle: 0,
            total: 0,
            unsupported: Some(_),
            ..
        }
    ));
    for (body, cycle) in [("1'b0", 0), ("##3 1'b0", 3)] {
        let items = items(&format!("assume property (@(posedge clk) {body});"));
        assert_eq!(
            induction::check(&case.netlist(), &items, &options),
            induction::Report::ContradictoryAssumptions {
                cycle,
                unsupported: None,
                total: 0,
                unknown: 0,
                violated: 0,
                truncated: false,
                results: vec![],
            }
        );
    }
}

#[test]
fn a_temporal_assumption_excludes_a_failure_and_keeps_the_verdict_of_the_next_assertion() {
    let case = Case::new(REQUEST);
    let source = "assume property (@(posedge clk) req |-> ##3 !req);
        held: assert property (@(posedge clk) req |-> ##3 !req);
        soon: assert property (@(posedge clk) req |-> ##1 !req);
        chained: assert property (@(posedge clk) req ##1 req |-> ##2 !req);";
    let items = items(source);
    // The assumption removes the trace the first assertion fails on, and the
    // trace the chained one would fail on: a request two and three cycles
    // back is one three cycles back. The step sees the attempts that start
    // in its history. The assertion that fails on a request one cycle back
    // keeps its own violation.
    let summary =
        induction::check_with_summary(&case.netlist(), &items, &proving(4, true, None), true);
    let results = results_of(&summary.report);
    assert!(matches!(
        summary.report,
        induction::Report::Checked {
            unsupported: None,
            total: 3,
            violated: 1,
            unknown: 0,
            truncated: false,
            ..
        }
    ));
    assert_eq!(
        results[0],
        induction::Assertion::Proved {
            property: 1,
            label: Some("held".into()),
            property_name: None,
            inline: None,
            k: 1,
            base_cycles: 4
        }
    );
    assert!(matches!(
        &results[1],
        induction::Assertion::Violated {
            property: 2,
            label: Some(_),
            property_name: None,
            cycle: 1,
            start: 0,
            ..
        }
    ));
    assert_eq!(
        results[2],
        induction::Assertion::Proved {
            property: 3,
            label: Some("chained".into()),
            property_name: None,
            inline: None,
            k: 1,
            base_cycles: 4
        }
    );
    assert_eq!(checked(&summary), [1, 3]);
    replay(&case, &results[1], &items, None);
    let full = summary.first_violation.clone().unwrap();
    assert!(matches!(
        full,
        induction::Assertion::Violated {
            property: 2,
            cycle: 1,
            start: 0,
            ..
        }
    ));
    replay(&case, &full, &items, None);
    // The bounded check agrees on the violation, and passes the others up
    // to cycle 2: the attempt of `held` is pending and the antecedent of
    // `chained` has matched.
    let report = case.batch(source, None, 2);
    let Report::Checked { results, .. } = &report else {
        panic!("{report:?}")
    };
    assert!(matches!(
        &results[..],
        [
            Assertion::BoundedPass {
                property: 1,
                label: Some(_),
                depth: 2,
                antecedent: Antecedent::Matches,
                ..
            },
            Assertion::Violated {
                property: 2,
                cycle: 1,
                start: 0,
                ..
            },
            Assertion::BoundedPass {
                property: 3,
                depth: 2,
                ..
            }
        ]
    ));
}

#[test]
fn a_shift_chain_needs_no_state_comparisons() {
    let mut source = String::from("module chain(input clk, input rst_n, output [31:0] q);");
    for bit in 0..32 {
        let d = if bit == 0 {
            "1'b0".to_owned()
        } else {
            format!("q[{}]", bit - 1)
        };
        source.push_str(&format!(
            "dfqr f{bit} (.D({d}), .CP(clk), .CDN(rst_n), .Q(q[{bit}]));"
        ));
    }
    source.push_str("endmodule");
    // The replay simulator enumerates every initial state to find the
    // reset values. This proof only needs the netlist.
    let netlist = Netlist {
        design: &Design::parse(&source).unwrap(),
        library: &Library::parse(CELLS).unwrap(),
        top: None,
    };
    let properties = one("!q[31]");
    // A repeated state before the first failure could loop, but after
    // 32 shifts every register is zero, even from an arbitrary state.
    let prove = |distinct| {
        let summary = induction::check_with_summary(
            &netlist,
            &properties,
            &proving(32, distinct, Some(RESET)),
            false,
        );
        assert_eq!(checked(&summary), [0]);
        assert!(matches!(
            the_result(&summary.report),
            induction::Assertion::Proved { k: 32, .. }
        ));
        summary.proofs[0].certificate.step().cnf().clauses().len()
    };
    assert_eq!(prove(true), prove(false));
}

#[test]
fn distinct_states_prove_what_plain_induction_cannot() {
    let case = Case::new(ISLAND);
    let items = one("count != 2'b11");
    // From the reset the count stays 0. The island of states 1 and 2 loops
    // and leads to 3, so a step of any length finds a path that stays out
    // of 3 until its last cycle: plain induction fails at every limit. No
    // such path has more than two distinct states before 3, so three
    // distinct states rule it out, and the base case covers the three
    // cycles and the reset hold.
    let summary = induction::check_with_summary(
        &case.netlist(),
        &items,
        &proving(4, true, Some(RESET)),
        false,
    );
    assert_eq!(
        summary.report,
        induction::Report::Checked {
            unsupported: None,
            total: 1,
            violated: 0,
            unknown: 0,
            truncated: false,
            results: vec![induction::Assertion::Proved {
                property: 0,
                label: None,
                property_name: None,
                inline: None,
                k: 3,
                base_cycles: 4
            }]
        }
    );
    assert_eq!(checked(&summary), [0]);
    // Two transitions do not do.
    let report = induction::check(&case.netlist(), &items, &proving(2, true, Some(RESET)));
    assert_eq!(
        report,
        induction::Report::Checked {
            unsupported: None,
            total: 1,
            violated: 0,
            unknown: 1,
            truncated: false,
            results: vec![unproved(0, None, 2, 3)]
        }
    );
    // Without distinct states, the step fails at the limit, and the base
    // case needs no reset hold.
    let report = induction::check(&case.netlist(), &items, &proving(4, false, Some(RESET)));
    assert_eq!(
        report,
        induction::Report::Checked {
            unsupported: None,
            total: 1,
            violated: 0,
            unknown: 1,
            truncated: false,
            results: vec![unproved(0, None, 4, 4)]
        }
    );
    // The exhaustive search agrees: no trace from the reset fails within
    // eight cycles.
    for trace in case.judge(&items, Some(RESET), 8) {
        assert!(trace.fails[0].iter().all(|&fails| !fails));
    }
}

#[test]
fn temporal_history_and_distinct_states_can_share_a_step_unrolling() {
    let case = Case::new(ISLAND);
    // The temporal item lowers a long window before the next item requests
    // comparisons between its first four states.
    let items = items(
        "assert property (@(posedge clk) ##256 1'b1);
                       assert property (@(posedge clk) count != 2'b11);",
    );
    let summary = induction::check_with_summary(
        &case.netlist(),
        &items,
        &proving(3, true, Some(RESET)),
        false,
    );
    assert_eq!(checked(&summary), [0, 1]);
    assert_eq!(summary.proofs[0].certificate.k(), 1);
    assert_eq!(summary.proofs[1].certificate.k(), 3);
}

#[test]
fn the_sampled_history_of_an_assertion_is_in_the_window_of_its_step() {
    let case = Case::new(PIPE);
    // From cycle 1 on, `q` is `r0` one cycle before, and cycle 0 is
    // vacuous. The step reads `$past(r0)` one cycle into its history.
    let items = one("$past(r0) |-> q == $past(r0)");
    let summary = induction::check_with_summary(
        &case.netlist(),
        &items,
        &proving(4, true, Some(RESET)),
        false,
    );
    assert_eq!(
        summary.report,
        induction::Report::Checked {
            unsupported: None,
            total: 1,
            violated: 0,
            unknown: 0,
            truncated: false,
            results: vec![induction::Assertion::Proved {
                property: 0,
                label: None,
                property_name: None,
                inline: None,
                k: 1,
                base_cycles: 2
            }]
        }
    );
    assert_eq!(checked(&summary), [0]);
    // `q` need not hold its value when `r0` changes: `r0` first leaves 0
    // in cycle 2, so `q` changes in cycle 3, where the attempt that reads
    // `$past(r0)` fails. The base case of every limit reaches cycle 3.
    let items = one("$past(r0) |-> q == $past(q)");
    let summary = induction::check_with_summary(
        &case.netlist(),
        &items,
        &proving(4, true, Some(RESET)),
        true,
    );
    let result = the_result(&summary.report);
    assert!(matches!(
        result,
        induction::Assertion::Violated {
            property: 0,
            label: None,
            property_name: None,
            cycle: 3,
            start: 3,
            ..
        }
    ));
    assert!(summary.proofs.is_empty());
    replay(&case, &result, &items, Some(RESET));
    // A disable condition is read from the start of the attempt on, through
    // the history of the window.
    let items = one("disable iff (rst_n) r0 |-> ##1 q");
    let summary = induction::check_with_summary(
        &case.netlist(),
        &items,
        &proving(4, true, Some(RESET)),
        false,
    );
    assert_eq!(
        summary.report,
        induction::Report::Checked {
            unsupported: None,
            total: 1,
            violated: 0,
            unknown: 0,
            truncated: false,
            results: vec![induction::Assertion::Proved {
                property: 0,
                label: None,
                property_name: None,
                inline: None,
                k: 1,
                base_cycles: 2
            }]
        }
    );
    assert_eq!(checked(&summary), [0]);
    // With a reset the sampled value of `$past(count)` on the hold counter
    // is one of the two states a trace from the reset passes through.
    let case = Case::new(HOLD);
    let items = one("count == 2'b01 |-> $past(count) != 2'b10 && $past(count) != 2'b11");
    let summary = induction::check_with_summary(
        &case.netlist(),
        &items,
        &proving(4, true, Some(RESET)),
        false,
    );
    assert_eq!(
        the_result(&summary.report),
        induction::Assertion::Proved {
            property: 0,
            label: None,
            property_name: None,
            inline: None,
            k: 1,
            base_cycles: 2
        }
    );
    assert_eq!(checked(&summary), [0]);
    // From the island, which can sit in 2 before it reads 1, the step
    // would find a failure: but 2 is on no trace from the reset, and the
    // exhaustive search agrees that none fails within eight cycles.
    for trace in case.judge(&items, Some(RESET), 8) {
        assert!(trace.fails[0].iter().all(|&fails| !fails));
    }
}

#[test]
fn a_proof_with_no_depth_to_try_and_a_cut_result_list_say_so() {
    let case = Case::new(HOLD);
    let source = "a: assert property (@(posedge clk) count != 2'b11);
        b: assert property (@(posedge clk) 1'b1);
        c: assert property (@(posedge clk) count != 2'b11);";
    let all = items(source);
    // A limit of 0 tries no `k`: every assertion is unknown, and nothing
    // is checked.
    let report = induction::check(&case.netlist(), &all, &proving(0, true, Some(RESET)));
    assert_eq!(
        report,
        induction::Report::Checked {
            unsupported: None,
            total: 3,
            violated: 0,
            unknown: 3,
            truncated: false,
            results: vec![
                unproved(0, Some("a"), 0, 0),
                unproved(1, Some("b"), 0, 0),
                unproved(2, Some("c"), 0, 0)
            ]
        }
    );
    // The result limit cuts the list, and the counts and the certificates
    // cover every assertion.
    for max_results in 0..=3 {
        let mut options = proving(4, true, Some(RESET));
        options.max_results = max_results;
        let summary = induction::check_with_summary(&case.netlist(), &all, &options, false);
        let induction::Report::Checked {
            total,
            violated,
            unknown,
            truncated,
            results,
            ..
        } = &summary.report
        else {
            panic!("{:?}", summary.report)
        };
        assert_eq!((total, violated, unknown), (&3, &0, &0));
        assert_eq!(results.len(), max_results);
        assert_eq!(*truncated, max_results < 3);
        assert_eq!(checked(&summary), [0, 1, 2]);
    }
    // A violated assertion and an unproved one count beyond the cut.
    let source = "a: assert property (@(posedge clk) count != 2'b11);
        v: assert property (@(posedge clk) count == 2'b00 |-> ##1 count == 2'b11);
        u: assert property (@(posedge clk) $past(count) == 2'b01 |-> count == 2'b11);";
    let all = items(source);
    let mut options = proving(1, true, Some(RESET));
    options.max_results = 1;
    let report = induction::check(&case.netlist(), &all, &options);
    let induction::Report::Checked {
        violated,
        unknown,
        truncated,
        results,
        ..
    } = report
    else {
        panic!("{report:?}")
    };
    // The first assertion needs two transitions, so it is unknown at 1 too.
    assert_eq!((violated, unknown, truncated), (1, 2, true));
    assert_eq!(results.len(), 1);
    assert!(matches!(
        results[0],
        induction::Assertion::Unknown { k: 1, .. }
    ));
}

#[test]
fn a_contradiction_in_the_base_case_keeps_the_earlier_violations() {
    let case = Case::new(REQUEST);
    let source = "assume property (@(posedge clk) ##1 1'b0);
        due: assert property (@(posedge clk) ##1 1'b0);
        now: assert property (@(posedge clk) 1'b0);";
    let all = items(source);
    // The assumptions hold in cycle 0 and fail in cycle 1: the assertion
    // that fails in cycle 0 keeps its violation, and the one due in cycle 1
    // reports the contradiction instead of a proof.
    let summary =
        induction::check_with_summary(&case.netlist(), &all, &proving(2, true, None), true);
    let results = results_of(&summary.report);
    assert_eq!(
        summary.report,
        induction::Report::ContradictoryAssumptions {
            unsupported: None,
            cycle: 1,
            total: 2,
            violated: 1,
            unknown: 1,
            truncated: false,
            results: results.clone()
        }
    );
    assert_eq!(
        results[0],
        induction::Assertion::ContradictoryAssumptions {
            property: 1,
            label: Some("due".into()),
            property_name: None,
            inline: None,
            cycle: 1
        }
    );
    assert!(matches!(
        &results[1],
        induction::Assertion::Violated {
            property: 2,
            label: Some(_),
            property_name: None,
            cycle: 0,
            start: 0,
            ..
        }
    ));
    assert!(summary.proofs.is_empty());
    replay(&case, &results[1], &all, None);
}

#[test]
fn an_assertion_a_proof_cannot_bind_is_unknown_with_its_diagnostics() {
    let case = Case::new(REQUEST);
    let source = "u: assert property (@(posedge clk) absent);
        h: assert property (@(posedge clk) req |-> ##1 req || !req);";
    let report = induction::check(&case.netlist(), &items(source), &proving(4, true, None));
    let results = results_of(&report);
    assert!(matches!(
        &results[0],
        induction::Assertion::Unknown {
            property: 0,
            label: Some(_),
            property_name: None,
            inline: None,
            k: 0,
            base_cycles: 0,
            total: 1,
            truncated: false,
            diagnostics
        } if diagnostics[0].kind == DiagnosticKind::Property
    ));
    assert_eq!(
        results[1],
        induction::Assertion::Proved {
            property: 1,
            label: Some("h".into()),
            property_name: None,
            inline: None,
            k: 1,
            base_cycles: 2
        }
    );
    // An assumption the netlist cannot bind withholds every result.
    let source = "assume property (@(posedge clk) absent);
        assert property (@(posedge clk) req |-> ##1 req || !req);";
    let report = induction::check(&case.netlist(), &items(source), &proving(4, true, None));
    assert!(matches!(
        report,
        induction::Report::Unknown {
            total: 1,
            truncated: false,
            diagnostics
        } if diagnostics[0].kind == DiagnosticKind::Property
    ));
}

#[test]
fn the_report_of_a_proof_is_deterministic_and_round_trips() {
    let case = Case::new(HOLD);
    let items = items("h: assert property (@(posedge clk) count != 2'b11);");
    let options = proving(4, true, Some(RESET));
    let report = induction::check(&case.netlist(), &items, &options);
    let json = report.to_json();
    assert_eq!(
        json,
        r#"{"verdict":"checked","total":1,"violated":0,"unknown":0,"truncated":false,"results":[{"verdict":"proved","property":0,"label":"h","k":2,"base_cycles":3}]}"#
    );
    assert_eq!(
        induction::check(&case.netlist(), &items, &options).to_json(),
        json
    );
    assert_eq!(
        serde_json::from_str::<induction::Report>(&json).unwrap(),
        report
    );
    assert_eq!(induction::Options::default().max_k, 16);
    assert!(induction::Options::default().distinct);
}

#[test]
fn induction_checks_gated_registers_against_their_enables() {
    let case = Case::clock_gated(ENABLE_GATE);
    let properties = items(
        "assert property (@(posedge clk) !rst_n |-> count == 4'd0 && held == 2'd0);
         assert property (@(posedge clk) !en && rst_n |=> (!rst_n || count == $past(count)));
         assert property (@(posedge clk) count != 4'd1);",
    );
    let summary = induction::check_with_summary(
        &case.netlist(),
        &properties,
        &proving(3, true, Some(RESET)),
        false,
    );
    assert_eq!(checked(&summary), vec![0, 1]);
    let results = results_of(&summary.report);
    assert!(matches!(
        results[2],
        induction::Assertion::Violated { cycle: 2, .. }
    ));
    replay(&case, &results[2], &properties, Some(RESET));
}

#[test]
fn unsupported_assumptions_on_one_line_keep_their_identity() {
    let case = Case::new(HOLD);
    let properties = items(
        "assume property (@(posedge clk) count[0] or !count[0]); \
         assume property (@(posedge clk) rst_n or !rst_n); \
         assert property (@(posedge clk) 1'b1);",
    );
    let report = induction::check(&case.netlist(), &properties, &proving(1, true, Some(RESET)));
    let induction::Report::Checked {
        unsupported: Some(unsupported),
        ..
    } = report
    else {
        panic!("{report:?}");
    };
    assert_eq!(unsupported.total, 2);
    assert!(!unsupported.truncated);
    for property in 0..2 {
        let source = format!("property {property} of the properties file, line 1");
        assert!(
            unsupported
                .diagnostics
                .iter()
                .any(|d| d.detail.contains(&source)),
            "{unsupported:?}"
        );
    }
}

#[test]
fn induction_reports_a_composed_property_as_not_supported() {
    let case = Case::new(HOLD);
    // An unsupported assertion affects only its own result.
    let properties = items(
        "assert property (@(posedge clk) not (count == 2'b11));
         assert property (@(posedge clk) count != 2'b11);",
    );
    let report = induction::check(&case.netlist(), &properties, &proving(4, true, Some(RESET)));
    let results = results_of(&report);
    assert!(
        matches!(
            &results[..],
            [
                induction::Assertion::Unknown { .. },
                induction::Assertion::Proved { .. }
            ]
        ),
        "{report:?}"
    );
    // The assumption can constrain the base, but prevents a proof step.
    let properties = items(
        "assume property (@(posedge clk) not (count == 2'b11));
         assert property (@(posedge clk) count != 2'b11);",
    );
    let report = induction::check(&case.netlist(), &properties, &proving(4, true, Some(RESET)));
    assert!(
        matches!(&report, induction::Report::Checked { unsupported: Some(unsupported), .. }
            if unsupported.total == 1 && unsupported.diagnostics[0].name == "line 1"),
        "{report:?}"
    );
    assert_eq!(the_result(&report), unproved(1, None, 0, 5));

    // The reset hold is part of the base even when this assumption
    // prevents a step. The first free reset input can violate the assertion.
    let properties = items(
        "assume property (@(posedge clk) 1'b1 or 1'b0);
         assert property (@(posedge clk) !rst_n);",
    );
    let report = induction::check(&case.netlist(), &properties, &proving(1, true, Some(RESET)));
    let violation = the_result(&report);
    assert!(matches!(
        violation,
        induction::Assertion::Violated { cycle: 1, .. }
    ));
    replay(&case, &violation, &properties, Some(RESET));
}

#[test]
fn base_only_plans_constrain_witnesses_and_preserve_the_first_contradiction() {
    let case = Case::new(REQUEST);
    let properties = items(
        "env: assume property (@(posedge clk) not req);
         guard: assert property (@(posedge clk) !req);
         fail: assert property (@(posedge clk) req or req);
         stop: assume property (@(posedge clk) (##2 req) or (##2 req));",
    );
    let options = proving(3, true, None);
    let summary = induction::check_with_summary(&case.netlist(), &properties, &options, true);
    let induction::Report::ContradictoryAssumptions {
        cycle: 2,
        violated: 1,
        unknown: 1,
        results,
        unsupported: Some(unsupported),
        ..
    } = &summary.report
    else {
        panic!("{:?}", summary.report)
    };
    assert_eq!(unsupported.total, 2);
    assert!(matches!(
        results[0],
        induction::Assertion::ContradictoryAssumptions { property: 1, .. }
    ));
    assert!(matches!(
        results[1],
        induction::Assertion::Violated {
            property: 2,
            start: 0,
            cycle: 0,
            ..
        }
    ));
    assert_eq!(summary.first_violation.as_ref(), Some(&results[1]));
    replay(&case, &results[1], &properties, None);
    assert!(summary.proofs.is_empty());
}

#[test]
fn an_early_violation_keeps_the_assumption_window() {
    // c starts free and loads zero. This one-cycle assumption can hold at
    // cycle 0, but never at cycle 1, after the long-window assertion failed.
    // At k 2 the assumption's own window reaches cycle 1; at k 1 it does not,
    // and the decided assertion's span does not extend it.
    let case = Case::new(REQUEST);
    let properties = items(
        "assume property (@(posedge clk) c);
         assert property (@(posedge clk) 1'b0 ##64 1'b1);",
    );
    let report = induction::check(&case.netlist(), &properties, &proving(1, true, None));
    assert!(
        matches!(report, induction::Report::Checked { violated: 1, .. }),
        "{report:?}"
    );
    let report = induction::check(&case.netlist(), &properties, &proving(2, true, None));
    assert!(
        matches!(
            report,
            induction::Report::ContradictoryAssumptions {
                cycle: 1,
                violated: 1,
                ..
            }
        ),
        "{report:?}"
    );
    let result = the_result(&report);
    assert!(matches!(
        result,
        induction::Assertion::Violated { cycle: 0, .. }
    ));
    replay(&case, &result, &properties, None);
}

#[test]
fn induction_binds_a_child_assertion_through_each_instance() {
    // One `leaf`, wired to a constant in one instance and to a free input in
    // the other, so one statement of it holds in `u0` and not in `u1`. The
    // step needs the same binding: `a |=> y` holds through each register.
    let source = "module top (input wire clk, input wire d, output wire q0, output wire q1);
    leaf u0 (.ck(clk), .a(1'b1), .y(q0));
    leaf u1 (.ck(clk), .a(d), .y(q1));
endmodule
module leaf (input wire ck, input wire a, output wire y);
    dfq r (.D(a), .CP(ck), .Q(y));
    high: assert property (@(posedge ck) a);
    next: assert property (@(posedge ck) a |=> y);
endmodule";
    let hier = Hier::new(source);
    let items = inline_items(source);
    let summary =
        induction::check_with_summary(&hier.netlist(), &items, &proving(4, true, None), false);
    let results = results_of(&summary.report);
    let found: Vec<_> = results
        .iter()
        .map(|result| match result {
            induction::Assertion::Proved { inline, .. } => (inline, None),
            induction::Assertion::Violated { inline, cycle, .. } => (inline, Some(*cycle)),
            other => panic!("{other:?}"),
        })
        .map(|(inline, cycle)| (inline.as_ref().expect("inline").instance.as_str(), cycle))
        .collect();
    assert_eq!(
        found,
        [("u0", None), ("u0", None), ("u1", Some(0)), ("u1", None)]
    );
    assert_eq!(checked(&summary), [0, 1, 3]);
}

#[test]
fn induction_results_name_the_property_each_assertion_uses() {
    let case = Case::new(REQUEST);
    let items = items(
        "property never_req; @(posedge clk) !req; endproperty
         property itself; @(posedge clk) req == req; endproperty
         request_stays_low: assert property (never_req);
         assert property (itself);",
    );
    let report = induction::check(&case.netlist(), &items, &proving(1, true, None));
    let induction::Report::Checked { results, .. } = &report else {
        panic!("{report:?}");
    };
    assert!(matches!(
        &results[0],
        induction::Assertion::Violated {
            label: Some(label),
            property_name: Some(name),
            ..
        } if label == "request_stays_low" && name == "never_req"
    ));
    assert!(matches!(
        &results[1],
        induction::Assertion::Proved {
            label: None,
            property_name: Some(name),
            ..
        } if name == "itself"
    ));
}

#[test]
fn a_zero_diagnostic_limit_keeps_the_count_of_shared_diagnostics() {
    let case = Case::new(REQUEST);
    let items = items("assume property (@(posedge clk) 1'b1 |-> ##[1:$] req);");
    let limits = Limits {
        diagnostics: 0,
        ..limits()
    };
    let proof = induction::Options {
        open_range_steps: 0,
        limits,
        ..proving(1, true, None)
    };
    assert_eq!(
        induction::check(&case.netlist(), &items, &proof),
        induction::Report::Unknown {
            total: 1,
            truncated: true,
            diagnostics: Vec::new(),
        }
    );
    let bounded = Options {
        open_range_steps: 0,
        limits,
        reset: None,
        ..Options::default()
    };
    assert!(matches!(
        check(&case.netlist(), &items, &bounded),
        Report::Unknown {
            total: 1,
            truncated: true,
            ..
        }
    ));
}
