//! Consecutive repetition of parenthesized and named sequences (IEEE Std
//! 1800-2017, 16.9.2): how it reads, what it refuses, its limits, its verdicts
//! on hand-computed traces and against the same sequences written out, and the
//! bounded check against the trace evaluator over every short trace.

use std::collections::BTreeMap;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::{DiagnosticKind, Netlist};
use formal_lec::sva::bounded::{
    check, trace, Antecedent, Assertion, Cover, Limits, Options, Report,
};
use formal_lec::sva::{
    parse, Construct, Directive, ErrorKind, Item, Trace, Verdict, MAX_EXPANSION,
};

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

/// The trace whose bit `n * t + i` is input `i` at tick `t`.
fn numbered(names: &[&str], bits: u64, ticks: usize) -> Trace {
    let mut trace = Trace::new(ticks);
    for (input, name) in names.iter().enumerate() {
        let values: Vec<bool> = (0..ticks)
            .map(|tick| bits >> (names.len() * tick + input) & 1 == 1)
            .collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

/// Both bodies give the same verdicts on every trace of up to `ticks` ticks.
#[track_caller]
fn same_on_every_trace(left: &str, right: &str, names: &[&str], ticks: usize) {
    let (a, b) = (items(&source(left)), items(&source(right)));
    for length in 1..=ticks {
        for bits in 0..1u64 << (names.len() * length) {
            let trace = numbered(names, bits, length);
            assert_eq!(
                a[0].property.evaluate(&trace).unwrap(),
                b[0].property.evaluate(&trace).unwrap(),
                "{left} and {right} on {bits:#b} over {length}"
            );
        }
    }
}

#[test]
fn repeated_groups_and_names_read_print_and_read_again() {
    for (written, printed) in [
        ("(a ##1 b)[*2]", "(a ##1 b)[*2]"),
        ("(a ##1 b)[*1:3] |-> c", "(a ##1 b)[*1:3] |-> c"),
        ("(a ##1 b)[*0:2] |=> c", "(a ##1 b)[*0:2] |=> c"),
        ("(a ##1 b)[*2:$]", "(a ##1 b)[*2:$]"),
        ("(a ##1 b)[*]  ##1 c", "(a ##1 b)[*0:$] ##1 c"),
        ("(a ##1 b)[+]", "(a ##1 b)[*1:$]"),
        ("##2 (a ##1 b)[*2]", "##2 (a ##1 b)[*2]"),
        ("c ##1 (##1 a)[*2]", "c ##1 (##1 a)[*2]"),
        ("((a ##1 b)[*2] ##1 c)[*3]", "((a ##1 b)[*2] ##1 c)[*3]"),
        (
            "(first_match(a ##[1:2] b))[*2]",
            "(first_match(a ##[1:2] b))[*2]",
        ),
        ("(a or b ##1 c)[*2]", "(a or b ##1 c)[*2]"),
        // One Boolean stays a term.
        ("(a)[*2]", "a[*2]"),
        ("((a && b))[*2] ##1 c", "a && b[*2] ##1 c"),
    ] {
        let parsed = items(&source(written));
        assert_eq!(
            parsed[0].to_string(),
            format!("assert property (@(posedge clk) {printed});"),
            "{written}"
        );
        assert_eq!(items(&parsed[0].to_string()), parsed, "{written}");
    }
}

#[test]
fn names_are_repeated_with_their_arguments_put_in() {
    let named = items(
        "sequence pair(x, y); x ##1 y; endsequence\n\
         sequence twice(x); pair(x, c)[*2]; endsequence\n\
         sequence one(x); x; endsequence\n\
         assert property (@(posedge clk) pair(a, b)[*2]);\n\
         assert property (@(posedge clk) twice(b)[*1:2] |-> c);\n\
         assert property (@(posedge clk) one(a)[*2]);",
    );
    let printed: Vec<String> = named.iter().map(Item::to_string).collect();
    assert_eq!(
        printed,
        [
            "assert property (@(posedge clk) (a ##1 b)[*2]);",
            "assert property (@(posedge clk) ((b ##1 c)[*2])[*1:2] |-> c);",
            "assert property (@(posedge clk) a[*2]);",
        ]
    );
}

#[test]
fn copies_follow_each_other_by_one_tick() {
    let written_out = "a ##1 b ##1 a ##1 b";
    same_on_every_trace("(a ##1 b)[*2]", written_out, &["a", "b"], 5);
    let named = items(
        "sequence s; a ##1 b; endsequence\n\
         assert property (@(posedge clk) s[*2]);",
    );
    assert_eq!(named, items(&source("(a ##1 b)[*2]")));
    for (repeated, written_out) in [
        (
            "(a ##[1:2] b)[*2] |-> c",
            "a ##[1:2] b ##1 a ##[1:2] b |-> c",
        ),
        (
            "(a ##1 b)[*1:3] |-> c",
            "((a ##1 b) or (a ##1 b ##1 a ##1 b) or (a ##1 b ##1 a ##1 b ##1 a ##1 b)) |-> c",
        ),
        (
            "c |-> (a ##[0:1] b)[*2]",
            "c |-> a ##[0:1] b ##1 a ##[0:1] b",
        ),
        ("(a ##1 b)[*0:1] ##1 c", "(c or a ##1 b ##1 c)"),
        ("(a ##1 b)[*0:1] |=> c", "((a ##1 b) or a[*0]) |=> c"),
        // An operand that can match empty.
        (
            "c ##1 (a[*0:1] or b)[*2] ##1 c",
            "c ##1 (a or b)[*0:2] ##1 c",
        ),
        // Without an upper bound, four copies cover six ticks.
        (
            "(a ##1 b)[+] |-> c",
            "((a ##1 b) or (a ##1 b ##1 a ##1 b) or ((a ##1 b)[*3]) or ((a ##1 b)[*4])) |-> c",
        ),
        (
            "c |-> (a ##[0:1] b)[+] ##1 c",
            "c |-> (a ##[0:1] b)[*1:6] ##1 c",
        ),
        (
            "c |-> (a ##[1:2] b)[*] ##1 c",
            "c |-> (a ##[1:2] b)[*0:4] ##1 c",
        ),
        // Lengths agree under `intersect` only where they should.
        (
            "(a ##[1:2] b)[+] intersect c[*5]",
            "(a ##[1:2] b)[*1:3] intersect c[*5]",
        ),
    ] {
        same_on_every_trace(repeated, written_out, &["a", "b", "c"], 5);
    }
}

#[test]
fn every_end_of_the_copies_is_kept() {
    // From cycle 0 the ends are 3, 4 and 5, and each owes `c`.
    let body = "(a ##[1:2] b)[*2] |-> c";
    let on = |c| first(body, &[("a", "111111"), ("b", "111111"), ("c", c)]);
    assert_eq!(on("000111"), Holds);
    assert_eq!(on("000011"), fails(3));
    assert_eq!(on("000101"), fails(4));
    assert_eq!(on("000110"), fails(5));
    // Not at any other cycle.
    assert_eq!(
        first(
            body,
            &[("a", "1111111"), ("b", "1111111"), ("c", "0001110")]
        ),
        Holds
    );

    // The last alternative dies where `b` cannot come any more.
    let body = "c |-> (a ##[1:2] b)[*2]";
    let nets = |a, b, c| [("a", a), ("b", b), ("c", c)];
    assert_eq!(first(body, &nets("101000", "010000", "100000")), fails(4));
    // The horizon cuts off a copy that can still come.
    assert_eq!(first(body, &nets("1010", "0100", "1000")), Pending);
    // `disable iff` cancels the pending attempt.
    assert_eq!(
        first(
            "disable iff (r) c |-> (a ##[1:2] b)[*2]",
            &[
                ("a", "10100"),
                ("b", "01000"),
                ("c", "10000"),
                ("r", "00010")
            ]
        ),
        Vacuous
    );
    // Without an upper bound the antecedent can always match again.
    assert_eq!(
        first(
            "(a ##1 b)[+] |-> c",
            &[("a", "1010"), ("b", "0101"), ("c", "0101")]
        ),
        Pending
    );
}

/// `body`, on line 5, is refused at `line`: that of the body, or 3, that of
/// the statement, for a rule of the whole property.
#[track_caller]
fn refused(body: &str, kind: ErrorKind, line: usize) {
    let text = format!(
        "sequence s; a ##1 b; endsequence\n\
         sequence e; a[*0:1]; endsequence\n\
         assert property (\n@(posedge clk)\n{body});"
    );
    let error = parse(&text).expect_err(body);
    assert_eq!(error.kind, kind, "{body}: {error}");
    assert_eq!(error.line, line, "{body}: {error}");
}

#[test]
fn repetitions_outside_the_rules_are_typed_errors() {
    let repetition = ErrorKind::Unsupported(Construct::Repetition);
    let syntax = ErrorKind::Syntax;
    for body in [
        "(a ##1 b)[->1]",
        "(a ##1 b)[=1]",
        "(a or b)[->1:2] |-> c",
        "s[->1]",
        "s[=1] |-> c",
        "(s)[=1]",
        "first_match(a ##1 b)[*2]",
        "(a ##1 b)[*2] && c",
    ] {
        refused(body, repetition, 5);
    }
    // Where lengths have to agree, which the whole property decides.
    for body in [
        "(a ##1 b)[+] intersect c[*3]",
        "c[*3] intersect s[+]",
        "c within s[*]  ##1 c",
        "(c ##1 ((a ##1 b)[+] or d)) intersect d[*3]",
    ] {
        refused(body, repetition, 3);
    }
    refused("(a |-> b)[*2]", ErrorKind::Unsupported(Construct::Other), 5);
    // Empty where none is allowed.
    for body in [
        "(a ##1 b)[*0:2]",
        "c |-> (a ##1 b)[*0:2]",
        "s[*0]",
        "(a ##1 b)[*0] |-> c",
    ] {
        refused(body, syntax, 3);
    }
    // An open range of an operand that can match empty.
    for body in [
        "(a[*0:1] or b)[*] ##1 c",
        "(a[*0:1] or b)[+] ##1 c",
        "(a[*0:1] or b)[*2:$] ##1 c",
        "e[+] ##1 c",
        "((a ##1 b)[*0:1])[*] ##1 c",
    ] {
        refused(body, syntax, 5);
    }
    refused("(a ##1 b)[*2:1]", syntax, 5);
    // The antecedent rules.
    items(&source("(a ##1 b)[*0:2] |-> c"));
    items(&source("(a ##1 b)[*0:2] |=> c"));
    items(&source("(a ##1 b)[*0] |=> c"));
}

#[test]
fn copies_are_held_to_the_expansion_limit() {
    assert_eq!(MAX_EXPANSION, 1024);
    items(&source("(a ##[1:2] b)[*10]"));
    refused("(a ##[1:2] b)[*11]", ErrorKind::Limit, 5);
    items(&source("(a ##1 b)[*1024]"));
    items(&source("(a ##1 b)[*1:1024]"));
    for body in [
        "(a ##1 b)[*1025]",
        "(a ##1 b)[*1025:$]",
        "(a ##1 b)[*4294967295]",
        "(a ##1 b)[*0:4294967295] ##1 c",
        "(a ##1 b)[*4294967295:$]",
        "((a ##1 b)[*1000])[*1000]",
        "((a ##1 b)[*65536])[*65536]",
        "(a ##[1:2] b)[*1:4294967295]",
        "s[*1025]",
    ] {
        let text = format!("sequence s; a ##1 b; endsequence\n{}", source(body));
        let error = parse(&text).expect_err(body);
        assert_eq!(error.kind, ErrorKind::Limit, "{body}: {error}");
    }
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

/// The inputs that stand as whole words in `text`, and `a` and `b`.
fn inputs(text: &str) -> &'static [&'static str] {
    let reads_c = text
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|word| word == "c");
    if reads_c {
        &["a", "b", "c"]
    } else {
        &["a", "b"]
    }
}

/// Compares the check of an assertion and of a cover of `body` at every depth
/// through 4 with every trace, judged by the evaluator: the earliest failure
/// and its start, the earliest cover hit and its start, the pending indicator
/// of a pass, and the replay and the VCD of each witness. With a `trigger`,
/// the antecedent of `body` as a sequence, the vacuity of a pass too.
fn against_every_trace(assumed: &str, body: &str, trigger: Option<&str>) {
    let all = items(&format!(
        "{assumed} assert property (@(posedge clk) {body});"
    ));
    let (assertion, assumptions) = all.split_last().unwrap();
    let trigger = trigger.map(|sequence| items(&source(sequence)).remove(0));
    let mut cover = all.clone();
    cover.last_mut().unwrap().directive = Directive::Cover;
    let (design, library) = netlist();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let names = inputs(&format!("{assumed} {body}"));
    let open = body.contains('$') || body.contains("*]") || body.contains("+]");
    let (mut violated, mut reached) = (None, None);
    for depth in 0..=4 {
        let at = format!("{assumed} {body} at {depth}");
        let (mut pending, mut triggered) = (false, false);
        let (mut failing, mut holding) = (None::<usize>, None::<usize>);
        for bits in 0..1u64 << (names.len() * (depth + 1)) {
            let trace = numbered(names, bits, depth + 1);
            let legal = assumptions.iter().all(|item| {
                let verdicts = item.property.evaluate(&trace).unwrap();
                !verdicts.iter().any(|v| matches!(v, Verdict::Fails { .. }))
            });
            if !legal {
                continue;
            }
            if let Some(trigger) = &trigger {
                triggered |= trigger.property.evaluate(&trace).unwrap().contains(&Holds);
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
            (
                Assertion::BoundedPass {
                    pending: found,
                    antecedent,
                    ..
                },
                None,
            ) => {
                assert_eq!(*found, open.then_some(pending), "{at}");
                if trigger.is_some() {
                    let expected = if triggered {
                        Antecedent::Matches
                    } else {
                        Antecedent::NeverMatches
                    };
                    assert_eq!(*antecedent, expected, "{at}");
                }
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

// Most bodies read `a` and `b` alone, which keeps the number of traces small.

#[test]
fn the_check_agrees_with_every_trace_on_bounded_counts() {
    for body in [
        "(a ##1 b)[*2]",
        "a |-> (a ##1 b)[*2]",
        "a |=> (a ##[0:1] b)[*1:2]",
        "(a ##1 b)[*0:2] ##1 a",
        "a |-> (a[*0:1] or b)[*2] ##1 !a",
        "a |-> (##1 b)[*2]",
        "(##2 a)[*1:2] |-> b",
        "a |-> ((a ##1 b)[*2] or !a)[*1:2]",
        "(first_match(a ##[1:2] b))[*2] |-> a",
        "not ((a ##1 b)[*2])",
        "disable iff (c) (a ##1 b)[*1:2] |=> a",
    ] {
        against_every_trace("", body, None);
    }
    for (body, trigger) in [
        ("(a ##[1:2] b)[*2] |-> !b", "(a ##[1:2] b)[*2]"),
        ("(a ##1 b)[*2] |=> a", "(a ##1 b)[*2]"),
        ("(a ##1 b)[*1:2] |-> !a", "(a ##1 b)[*1:2]"),
    ] {
        against_every_trace("", body, Some(trigger));
    }
    // An empty match starts nothing under `|->`, and the consequent at the
    // start under `|=>`.
    against_every_trace("", "(a ##1 b)[*0:2] |-> a", None);
    against_every_trace("", "(a ##1 b)[*0:2] |=> a", None);
    against_every_trace("", "(a ##1 b)[*0] |=> a", None);
}

#[test]
fn the_check_agrees_with_every_trace_on_open_counts() {
    for body in [
        "a |-> (a ##1 b)[+]",
        "a |-> (a ##1 b)[*2:$]",
        "a |-> (a ##1 b)[*] ##1 !a",
        "a |-> (a ##[1:$] b)[*2]",
        "a |-> (a ##[0:1] b)[+] ##1 !b",
        "(a ##1 b)[+] |=> a",
        "(a ##1 b)[*] ##1 b |-> a",
        "a |-> ((a ##1 b)[+] ##1 !a)[*1:2]",
        "a |-> ((a ##1 b)[*1:2])[+]",
        "a |-> (first_match(a ##[+] b))[+] ##1 !a",
        "a |-> (a ##[1:2] b)[+] intersect b[*5]",
        "a |-> (b within (a ##[0:1] b)[+])",
        "a |-> (b throughout (a ##1 !a)[+])",
        "a |-> first_match((a ##1 b)[+]) ##1 !b",
        "disable iff (c) a |-> (a ##1 b)[+]",
    ] {
        against_every_trace("", body, None);
    }
}

#[test]
fn assumptions_over_repeated_sequences_restrict_the_traces() {
    for assumed in [
        "assume property (@(posedge clk) a |-> (b ##1 a)[*2]);",
        "assume property (@(posedge clk) (a ##1 b)[+] |-> a);",
        "assume property (@(posedge clk) a |-> (b ##1 !b)[+] ##1 a);",
    ] {
        against_every_trace(assumed, "a |=> b", Some("a"));
        against_every_trace(assumed, "b |-> (a ##1 b)[*1:2]", None);
    }
}

#[test]
fn an_open_repetition_says_pending_and_stops_at_the_step_limit() {
    let all = items(&source("(a ##1 b)[+] |-> a || !a"));
    let report = run(&all, &options(3));
    assert!(matches!(
        results(&report)[0],
        Assertion::BoundedPass {
            pending: Some(true),
            ..
        }
    ));
    let report = run(
        &all,
        &Options {
            open_range_steps: 1,
            ..options(3)
        },
    );
    assert!(
        matches!(
            &results(&report)[0],
            Assertion::Unknown { diagnostics, limit: None, .. }
                if diagnostics.iter().any(|d| d.kind == DiagnosticKind::OpenRangeLimit)
        ),
        "{report:?}"
    );
    // A finite count is not limited by it, and says nothing of pending.
    let report = run(
        &items(&source("(a ##1 b)[*2] |-> a || !a")),
        &Options {
            open_range_steps: 1,
            ..options(3)
        },
    );
    assert!(matches!(
        results(&report)[0],
        Assertion::BoundedPass { pending: None, .. }
    ));
}
