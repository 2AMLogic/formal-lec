//! Delay ranges and repetitions without an upper bound: how they read, their
//! verdicts on hand-computed traces, the bounded check against the trace
//! evaluator over every short trace, the pending indicator of a bounded pass,
//! and the step limit of open-range matching.

use std::collections::BTreeMap;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{DiagnosticKind, Netlist};
use formal_lec::sva::bounded::{
    check, trace, Assertion, Cover, Limits, Options, Report, MAX_OPEN_RANGE_STEPS,
};
use formal_lec::sva::{parse, Directive, ErrorKind, Item, Trace, Verdict};

use Verdict::{Holds, Pending, Vacuous};

fn fails(tick: usize) -> Verdict {
    Verdict::Fails { tick }
}

fn source(body: &str) -> String {
    format!("assert property (@(posedge clk) {body});")
}

fn items(source: &str) -> Vec<Item> {
    parse(source).unwrap_or_else(|error| panic!("{source}: {error}"))
}

/// A trace from one string of `0` and `1` per net.
fn traced(nets: &[(&str, &str)]) -> Trace {
    let mut trace = Trace::new(nets[0].1.len());
    for (name, values) in nets {
        let values: Vec<bool> = values.bytes().map(|byte| byte == b'1').collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

fn judge(body: &str, nets: &[(&str, &str)]) -> Vec<Verdict> {
    items(&source(body))[0]
        .property
        .evaluate(&traced(nets))
        .unwrap()
}

fn first(body: &str, nets: &[(&str, &str)]) -> Verdict {
    judge(body, nets)[0]
}

/// Free inputs `a`, `b` and `c`, sampled on an external clock.
fn netlist() -> (Design, Library) {
    (
        Design::parse(
            "module m(input wire a, input wire b, input wire c, output wire q); \
             assign q = a; endmodule",
        )
        .unwrap(),
        Library::parse("library (empty) { }").unwrap(),
    )
}

fn options(depth: usize) -> Options<'static> {
    Options {
        depth,
        limits: Limits {
            cycles: usize::MAX,
            ..Limits::default()
        },
        ..Options::default()
    }
}

fn run(items: &[Item], options: &Options<'_>) -> Report {
    let (design, library) = netlist();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    check(&netlist, items, options)
}

fn results(report: &Report) -> &[Assertion] {
    match report {
        Report::Checked { results, .. } => results,
        other => panic!("expected results: {other:?}"),
    }
}

fn covers(report: &Report) -> &[Cover] {
    match report {
        Report::Checked {
            covers: Some(covers),
            ..
        } => &covers.results,
        other => panic!("expected covers: {other:?}"),
    }
}

fn pending_of(source: &str, depth: usize) -> Option<bool> {
    let report = run(&items(source), &options(depth));
    match &results(&report)[0] {
        Assertion::BoundedPass { pending, .. } => *pending,
        other => panic!("{source}: {other:?}"),
    }
}

#[test]
fn open_ranges_read_print_and_read_again() {
    for (written, printed) in [
        ("a ##[2:$] b", "a ##[2:$] b"),
        ("a ##[0:$] b", "a ##[0:$] b"),
        ("a ##[*] b", "a ##[0:$] b"),
        ("a ##[+] b", "a ##[1:$] b"),
        ("##[0:$] a", "##[0:$] a"),
        ("##[+] a", "##[1:$] a"),
        ("a[*2:$]", "a[*2:$]"),
        ("a[*0:$] ##1 b", "a[*0:$] ##1 b"),
        ("a[*] ##1 b", "a[*0:$] ##1 b"),
        ("a[+] |-> b", "a[*1:$] |-> b"),
        ("a[->2:$] |=> b", "a[->2:$] |=> b"),
        ("a[=2:$] |-> b", "a[=2:$] |-> b"),
        ("!(a && b)[+]", "!(a && b)[*1:$]"),
        ("(a ##[+] b) ##[*] c", "a ##[1:$] b ##[0:$] c"),
        ("a throughout (b ##[+] c)", "a throughout b ##[1:$] c"),
        ("a within (b[+] ##1 c)", "a within b[*1:$] ##1 c"),
        (
            "first_match(a ##[+] b) |-> c",
            "first_match(a ##[1:$] b) |-> c",
        ),
        ("##[+] (a or b)", "##[1:$] (a or b)"),
        ("a ##[*] (b intersect c)", "a ##[0:$] (b intersect c)"),
    ] {
        let parsed = items(&source(written));
        assert_eq!(
            parsed[0].to_string(),
            format!("assert property (@(posedge clk) {printed});"),
            "{written}"
        );
        assert_eq!(items(&parsed[0].to_string()), parsed, "{written}");
    }
    // Through a named sequence, whose delays are added to those of its use.
    let named = items(
        "sequence s; ##[1:$] b; endsequence\n\
         assert property (@(posedge clk) a ##2 s);",
    );
    assert_eq!(
        named[0].to_string(),
        "assert property (@(posedge clk) a ##[3:$] b);"
    );
    for (body, kind) in [
        ("a[*] ", ErrorKind::Syntax),
        ("a |-> b[*]", ErrorKind::Syntax),
        ("a ##[$] b", ErrorKind::Syntax),
        ("a ##[$:2] b", ErrorKind::Syntax),
        ("a[*$] ##1 b", ErrorKind::Syntax),
        ("a[+2] ##1 b", ErrorKind::Syntax),
    ] {
        let error = parse(&source(body)).expect_err(body);
        assert_eq!(error.kind, kind, "{body}: {error}");
    }
    for body in [
        "a[->0:$] |-> b",
        "a[=0:$] |-> b",
        "(a ##1 b)[->1:$]",
        "a[+] && b",
    ] {
        let error = parse(&source(body)).expect_err(body);
        assert!(
            matches!(error.kind, ErrorKind::Unsupported(_)),
            "{body}: {error}"
        );
    }
}

#[test]
fn open_ranges_wait_for_what_has_not_arrived() {
    let body = "a |-> ##[1:$] b";
    assert_eq!(first(body, &[("a", "1000"), ("b", "1000")]), Pending);
    assert_eq!(first(body, &[("a", "10001"), ("b", "10001")]), Holds);
    // A consecutive repetition fails once no match is possible.
    assert_eq!(
        first("a |-> b[*2:$]", &[("a", "10"), ("b", "10")]),
        fails(1)
    );
    assert_eq!(first("a |-> b[*2:$]", &[("a", "1"), ("b", "1")]), Pending);
    // A disable that aborts a pending attempt clears its obligation.
    assert_eq!(
        first(
            "disable iff (c) a |-> ##[1:$] b",
            &[("a", "100"), ("b", "000"), ("c", "001")]
        ),
        Vacuous
    );
    // An open antecedent owes every end it has, and stays open.
    let nets = |a, b| [("a", a), ("b", b)];
    assert_eq!(first("a[->1:$] |-> b", &nets("101", "100")), fails(2));
    assert_eq!(first("a[->1:$] |-> b", &nets("101", "101")), Pending);
    assert_eq!(first("a[=1:$] |-> b", &nets("100", "110")), fails(2));
    assert_eq!(first("a[+] |-> b", &nets("110", "110")), Holds);
    assert_eq!(first("a[+] |-> b", &nets("111", "101")), fails(1));
    // Each composed operator over an open operand.
    let abc = |a, b, c| [("a", a), ("b", b), ("c", c)];
    assert_eq!(
        first("a throughout (##[+] b)", &abc("1100", "0001", "0000")),
        fails(2)
    );
    assert_eq!(
        first("b[->1] within (a[+] ##1 c)", &abc("1110", "0100", "0001")),
        Holds
    );
    assert_eq!(
        first(
            "(##[+] a) intersect (b[+] ##1 c)",
            &abc("001", "110", "001")
        ),
        Holds
    );
    // `first_match` drops the later match of its operand, and with it the
    // obligation that was still open.
    let later = [("a", "0101"), ("c", "0001")];
    assert_eq!(first("(##[+] a) |-> ##2 c", &later), Pending);
    assert_eq!(first("first_match(##[+] a) |-> ##2 c", &later), Holds);
}

/// The nets of the trace whose bit `3 * t + i` is input `i` at tick `t`.
fn numbered(bits: u32, ticks: usize) -> Trace {
    let mut trace = Trace::new(ticks);
    for (input, name) in ["a", "b", "c"].iter().enumerate() {
        let values: Vec<bool> = (0..ticks)
            .map(|tick| bits >> (3 * tick + input) & 1 == 1)
            .collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

fn witness(cycles: &[BTreeMap<String, String>]) -> Trace {
    let mut trace = Trace::new(cycles.len());
    for name in ["a", "b", "c"] {
        let values: Vec<bool> = cycles
            .iter()
            .map(|cycle| cycle.get(name).is_some_and(|value| value == "1'b1"))
            .collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

/// Compares the check of an assertion and of a cover of `body` at every depth
/// through 3 with every trace, judged by the evaluator: the earliest failure
/// and its start, the earliest cover hit and its start, the pending
/// indicator of a pass, and the replay of each witness.
fn against_every_trace(assumed: &str, body: &str) {
    let all = items(&format!(
        "{assumed} assert property (@(posedge clk) {body});"
    ));
    let (assertion, assumptions) = all.split_last().unwrap();
    let mut cover = all.clone();
    cover.last_mut().unwrap().directive = Directive::Cover;
    let (design, library) = netlist();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let (mut violated, mut reached) = (None, None);
    for depth in 0..=3 {
        let at = format!("{assumed} {body} at {depth}");
        let mut pending = false;
        let (mut failing, mut holding) = (None::<usize>, None::<usize>);
        for bits in 0..1u32 << (3 * (depth + 1)) {
            let trace = numbered(bits, depth + 1);
            let legal = assumptions.iter().all(|item| {
                let verdicts = item.property.evaluate(&trace).unwrap();
                !verdicts.iter().any(|v| matches!(v, Verdict::Fails { .. }))
            });
            if !legal {
                continue;
            }
            let verdicts = assertion.property.evaluate(&trace).unwrap();
            pending |= verdicts.contains(&Pending);
            for (start, &verdict) in verdicts.iter().enumerate() {
                if verdict == fails(depth) {
                    failing = Some(failing.map_or(start, |s| s.min(start)));
                }
                if verdict == Holds {
                    holding = Some(holding.map_or(start, |s| s.min(start)));
                }
            }
        }
        violated = violated.or(failing.map(|start| (depth, start)));
        reached = reached.or(holding.map(|start| (depth, start)));

        let report = run(&all, &options(depth));
        match (&results(&report)[0], violated) {
            (
                result @ Assertion::Violated {
                    cycle,
                    start,
                    cycles,
                    ..
                },
                Some(expected),
            ) => {
                assert_eq!((*cycle, *start), expected, "{at}");
                let trace = witness(cycles);
                assert_eq!(
                    assertion.property.evaluate(&trace).unwrap()[*start],
                    fails(*cycle),
                    "{at}"
                );
                trace::vcd(&netlist, &all, &options(depth), result)
                    .unwrap_or_else(|error| panic!("{at}: {error}"));
            }
            (Assertion::BoundedPass { pending: found, .. }, None) => {
                let open = body.contains('$')
                    || ["[*]", "[+]", "##[*]", "##[+]"]
                        .iter()
                        .any(|short| body.contains(short));
                assert_eq!(*found, open.then_some(pending), "{at}");
            }
            (found, expected) => panic!("{at}: {found:?}, expected {expected:?}"),
        }

        let report = run(&cover, &options(depth));
        match (&covers(&report)[0], reached) {
            (
                result @ Cover::Reached {
                    cycle,
                    start,
                    cycles,
                    ..
                },
                Some(expected),
            ) => {
                assert_eq!((*cycle, *start), expected, "{at}");
                let trace = witness(cycles);
                assert_eq!(
                    assertion.property.evaluate(&trace).unwrap()[*start],
                    Holds,
                    "{at}"
                );
                trace::cover_vcd(&netlist, &cover, &options(depth), result)
                    .unwrap_or_else(|error| panic!("{at}: {error}"));
            }
            (Cover::NotReached { .. }, None) => {}
            (found, expected) => panic!("{at}: {found:?}, expected {expected:?}"),
        }
    }
}

#[test]
fn the_check_agrees_with_every_trace_on_delays_and_repetitions() {
    for body in [
        "a |-> ##[1:$] b",
        "a |-> ##[*] b",
        "a |=> ##[2:$] b",
        "##[+] a",
        "a ##[1:$] b ##1 c",
        "a |-> b[*2:$]",
        "a |-> b[+] ##1 c",
        "a |-> b[*] ##1 c",
        "a[+] |-> b",
        "a[*] ##1 b |-> c",
        "a[*] |=> c",
        "##[+] a |-> b",
        "a ##[*] b[*0] |=> c",
        "a[->1:$] |-> b",
        "a[=1:$] |-> b",
        "a |-> b[->2:$]",
        "a |=> b[=1:$] ##1 c",
        "disable iff (c) a |-> ##[1:$] b",
        "disable iff (c) a[+] |=> b",
    ] {
        against_every_trace("", body);
    }
}

#[test]
fn the_check_agrees_with_every_trace_on_composed_open_ranges() {
    for body in [
        "a |-> (b throughout (##[+] c))",
        "a |-> (b[->1] within (##[+] c))",
        "(a ##[+] b) intersect (c[*] ##1 b)",
        "a[+] and ##[1:$] b",
        "first_match(##[+] a) |-> ##1 b",
        "first_match(a[->1:$]) |=> b",
        "(a ##[*] b) or (c[=1:$])",
        "##[+] (a or b) |-> c",
        "not (a ##[+] b)",
        "a |-> not (##[*] b)",
        "a[+] #-# ##[+] b",
        "if (a) ##[+] b else c[+]",
        "a ##[+] b implies c ##[+] a",
        "disable iff (c) not (a ##[+] b)",
    ] {
        against_every_trace("", body);
    }
}

#[test]
fn a_pending_assumption_removes_no_trace() {
    for body in ["a |-> ##[1:$] b", "a |-> b"] {
        against_every_trace("assume property (@(posedge clk) a |-> ##[1:$] c);", body);
    }
    against_every_trace(
        "assume property (@(posedge clk) a |-> b[+] ##1 c);",
        "a |=> b",
    );
}

/// A linear congruential generator: the same bodies on every run.
struct Seeded(u64);

impl Seeded {
    fn pick<'a>(&mut self, of: &[&'a str]) -> &'a str {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        of[(self.0 >> 33) as usize % of.len()]
    }

    fn sequence(&mut self) -> String {
        let term = |seeded: &mut Self| {
            format!(
                "{}{}",
                seeded.pick(&["a", "b", "c", "!a"]),
                seeded.pick(&["", "", "[*]", "[+]", "[*2:$]", "[->1:$]", "[=1:$]", "[*1:2]"])
            )
        };
        let delays = ["##0", "##1", "##[*]", "##[+]", "##[2:$]", "##[0:1]"];
        let mut sequence = term(self);
        if self.pick(&["more", "more", "no"]) == "more" {
            let delay = self.pick(&delays);
            sequence = format!("{sequence} {delay} {}", term(self));
        }
        sequence
    }

    fn body(&mut self) -> String {
        let (left, right) = (self.sequence(), self.sequence());
        match self.pick(&["|->", "|=>", "intersect", "within", "plain"]) {
            "plain" => left,
            arrow @ ("|->" | "|=>") => format!("{left} {arrow} {right}"),
            operator => format!("({left}) {operator} ({right})"),
        }
    }
}

#[test]
fn the_check_agrees_with_every_trace_on_seeded_bodies() {
    let mut seeded = Seeded(182);
    let mut compared = 0;
    while compared < 40 {
        let body = seeded.body();
        // The empty-match rules refuse some of them.
        let open = body.contains('$') || body.contains("*]") || body.contains("+]");
        if !open || parse(&source(&body)).is_err() {
            continue;
        }
        against_every_trace("", &body);
        compared += 1;
    }
}

#[test]
fn a_bounded_pass_says_whether_an_attempt_can_still_be_pending() {
    // The trigger is at cycle 0 alone, and the acknowledgement from cycle 1
    // on, or never. `$changed` of a constant is true at cycle 0 alone.
    let fixed = |ack: &str| {
        format!(
            "assume property (@(posedge clk) $changed(c || !c) |-> a && !b);\n\
             assume property (@(posedge clk) $stable(c || !c) |-> !a && {ack});\n\
             assert property (@(posedge clk) a |-> ##[1:$] b);"
        )
    };
    assert_eq!(pending_of(&fixed("b"), 4), Some(false));
    assert_eq!(pending_of(&fixed("!b"), 4), Some(true));
    // At cycle 0 the acknowledgement has not had a cycle to come in.
    assert_eq!(pending_of(&fixed("b"), 0), Some(true));
    // Every attempt disabled, and no attempt left pending.
    assert_eq!(
        pending_of(&source("disable iff (1'b1) a |-> ##[1:$] b"), 3),
        Some(false)
    );
    // A property without an open range says nothing about it.
    assert_eq!(pending_of(&source("a |-> ##[0:3] (b || !b)"), 3), None);

    let report = run(&items(&source("a |-> ##[*] b || !b")), &options(3));
    let json = report.to_json();
    assert!(json.contains("\"pending\": false") || json.contains("\"pending\":false"));
    assert!(json.contains("bounded_pass"));
    assert_eq!(serde_json::from_str::<Report>(&json).unwrap(), report);
    let finite = run(&items(&source("a |-> b || !b")), &options(3));
    assert!(!finite.to_json().contains("pending"));
}

#[test]
fn covers_of_open_ranges_keep_their_rules() {
    let cover = |body: &str| {
        let items = items(&format!("cover property (@(posedge clk) {body});"));
        run(&items, &options(4))
    };
    assert!(matches!(
        covers(&cover("a ##[+] b"))[0],
        Cover::Reached {
            cycle: 1,
            start: 0,
            ..
        }
    ));
    // An implication is reached by a completed attempt, and one whose
    // antecedent can always match again never is.
    assert!(matches!(
        covers(&cover("a[->1:$] |-> b"))[0],
        Cover::NotReached { depth: 4, .. }
    ));
}

/// The diagnostic of an item that ran out of steps.
fn limited(result: &Assertion) -> bool {
    matches!(
        result,
        Assertion::Unknown { diagnostics, limit: None, .. }
            if diagnostics.iter().any(|d| d.kind == DiagnosticKind::OpenRangeLimit)
    )
}

/// The fewest steps with which `source` is judged at `depth`: with one less
/// it is left unjudged, and at exactly as many it is not.
fn fewest_steps(source: &str, depth: usize) -> usize {
    let items = items(source);
    let judged = |steps| {
        let report = run(
            &items,
            &Options {
                open_range_steps: steps,
                ..options(depth)
            },
        );
        !limited(&results(&report)[0])
    };
    let (mut low, mut high) = (0, MAX_OPEN_RANGE_STEPS);
    assert!(judged(high), "{source}");
    while low < high {
        let middle = (low + high) / 2;
        if judged(middle) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    assert!(judged(low) && low > 0 && !judged(low - 1), "{source}");
    low
}

#[test]
fn the_step_limit_is_exact_and_names_what_it_left() {
    // The consequent attempt from each cycle holds one state at its first
    // step and one more for each later one.
    let simple = fewest_steps(&source("a |-> ##[1:$] b"), 6);
    assert_eq!(simple, fewest_steps(&source("a |-> ##[1:$] b"), 6));
    // Alternatives of a composed expression multiply: the same depth takes
    // many times the steps.
    // An antecedent with no consequent to fail keeps every attempt open.
    let grown = fewest_steps(
        &source("(a[+] ##[+] b[->1:$]) intersect (c[=1:$] ##[+] a[+]) |-> 1'b1"),
        6,
    );
    assert!(grown > 10 * simple, "{grown} against {simple}");

    let all = items(
        "assert property (@(posedge clk) a |-> ##[1:$] b);\n\
         assert property (@(posedge clk) a |-> a);\n\
         cover property (@(posedge clk) a ##[+] b && !b);",
    );
    let report = run(
        &all,
        &Options {
            open_range_steps: 1,
            ..options(6)
        },
    );
    let Report::Checked {
        unknown,
        results,
        covers: Some(covers),
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    assert_eq!((*unknown, covers.unknown, covers.reached), (1, 1, 0));
    assert!(limited(&results[0]));
    // An item without an open range is not limited.
    assert!(matches!(results[1], Assertion::BoundedPass { .. }));
    assert!(matches!(
        &covers.results[0],
        Cover::Unknown { diagnostics, .. }
            if diagnostics[0].kind == DiagnosticKind::OpenRangeLimit
    ));
    let json = report.to_json();
    assert!(json.contains("open_range_limit"), "{json}");
    assert_eq!(serde_json::from_str::<Report>(&json).unwrap(), report);

    // The lists keep their bounds.
    let cut = run(
        &all,
        &Options {
            open_range_steps: 1,
            max_results: 0,
            ..options(6)
        },
    );
    assert!(matches!(
        cut,
        Report::Checked {
            unknown: 1,
            truncated: true,
            ..
        }
    ));
    let mut narrow = options(6);
    narrow.open_range_steps = 1;
    narrow.limits.diagnostics = 0;
    assert!(matches!(
        &results_of(&run(&all, &narrow))[0],
        Assertion::Unknown {
            total: 1,
            truncated: true,
            diagnostics,
            ..
        } if diagnostics.is_empty()
    ));
}

fn results_of(report: &Report) -> Vec<Assertion> {
    results(report).to_vec()
}

#[test]
fn an_assumption_out_of_steps_leaves_everything_after_it_unjudged() {
    let all = items(
        "assume property (@(posedge clk) a |-> ##[1:$] c);\n\
         assert property (@(posedge clk) b);\n\
         assert property (@(posedge clk) a |-> a);\n\
         cover property (@(posedge clk) a ##3 b);",
    );
    let report = run(
        &all,
        &Options {
            open_range_steps: 3,
            ..options(8)
        },
    );
    let Report::Checked {
        violated,
        unknown,
        results,
        covers: Some(covers),
        ..
    } = &report
    else {
        panic!("{report:?}")
    };
    // What failed before the limit stays failed, and nothing else passes.
    assert_eq!((*violated, *unknown), (1, 1));
    assert!(matches!(results[0], Assertion::Violated { cycle: 0, .. }));
    assert!(limited(&results[1]));
    assert_eq!((covers.reached, covers.unknown), (0, 1));
    assert!(matches!(covers.results[0], Cover::Unknown { .. }));
}

#[test]
fn assumptions_alone_out_of_steps_are_not_a_pass() {
    let all = items("assume property (@(posedge clk) a |-> ##[1:$] c);");
    let report = run(
        &all,
        &Options {
            open_range_steps: 3,
            ..options(8)
        },
    );
    assert!(
        matches!(
            &report,
            Report::Unknown { diagnostics, .. }
                if diagnostics[0].kind == DiagnosticKind::OpenRangeLimit
        ),
        "{report:?}"
    );
}
