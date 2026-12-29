//! `cover property` in the bounded check. The compiled search is compared
//! with the trace evaluator over every trace of small combinational
//! netlists, and its witnesses, limits and VCD files are checked.

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{
    check, check_with_summary, trace, Antecedent, Assertion, Cover, Covers, Limits, Options,
    Outcome, Report,
};
use formal_lec::sva::{parse, Directive, ErrorKind, Item, Trace, Verdict};

const INPUTS: [&str; 3] = ["a", "b", "r"];

fn wires() -> (Design, Library) {
    let design = Design::parse(
        "module m(input wire a, input wire b, input wire r, output wire q); \
         assign q = a; endmodule",
    )
    .unwrap();
    let library = Library::parse("library (empty) { }").unwrap();
    (design, library)
}

fn options(depth: usize) -> Options<'static> {
    Options {
        depth,
        ..Options::default()
    }
}

fn items(source: &str) -> Vec<Item> {
    parse(source).unwrap_or_else(|error| panic!("{source}: {error}"))
}

fn run(source: &str, depth: usize) -> Report {
    let (design, library) = wires();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    check(&netlist, &items(source), &options(depth))
}

fn covers(report: &Report) -> &Covers {
    match report {
        Report::Checked {
            covers: Some(covers),
            ..
        }
        | Report::ContradictoryAssumptions {
            covers: Some(covers),
            ..
        } => covers,
        _ => panic!("no cover results: {report:?}"),
    }
}

/// The cycle and start of a reached cover, and `None` for one not reached.
fn hit(cover: &Cover) -> Option<(usize, usize)> {
    match cover {
        Cover::Reached { cycle, start, .. } => Some((*cycle, *start)),
        Cover::NotReached { .. } => None,
        _ => panic!("undecided: {cover:?}"),
    }
}

/// The trace of `ticks` ticks in which bit `3 * t + i` of `bits` is input `i`
/// at tick `t`.
fn traced(bits: u32, ticks: usize) -> Trace {
    let mut trace = Trace::new(ticks);
    for (input, name) in INPUTS.iter().enumerate() {
        let values: Vec<bool> = (0..ticks)
            .map(|tick| bits >> (3 * tick + input) & 1 == 1)
            .collect();
        trace.add_bit(name, &values).unwrap();
    }
    trace
}

/// The earliest hit of the last item under the assumptions before it, by the
/// evaluator, over every trace.
fn expected(items: &[Item], depth: usize) -> Option<(usize, usize)> {
    let (cover, assumptions) = items.split_last().unwrap();
    assert_eq!(cover.directive, Directive::Cover);
    (0..=depth).find_map(|cycle| {
        let ticks = cycle + 1;
        (0..1u32 << (3 * ticks))
            .filter_map(|bits| {
                let trace = traced(bits, ticks);
                let legal = assumptions.iter().all(|item| {
                    let verdicts = item.property.evaluate(&trace).unwrap();
                    !verdicts
                        .iter()
                        .any(|verdict| matches!(verdict, Verdict::Fails { .. }))
                });
                if !legal {
                    return None;
                }
                let verdicts = cover.property.evaluate(&trace).unwrap();
                verdicts
                    .iter()
                    .position(|&verdict| verdict == Verdict::Holds)
            })
            .min()
            .map(|start| (cycle, start))
    })
}

#[test]
fn the_search_agrees_with_the_evaluator_on_every_trace() {
    let bodies = [
        "a",
        "$rose(a) ##1 b",
        "$past(a) && b",
        "##2 a",
        "a ##[1:3] b",
        "a[*3]",
        "a[*2:3] ##1 !a",
        "a ##[0:2] b[*2]",
        "a |-> b",
        "a |=> b",
        "a |-> ##[1:2] b",
        "a[*1:3] |-> b",
        "a[*1:2] |=> b ##1 a",
        "##[0:2] a |-> b",
        "##[0:2] a |=> !b",
        "a ##[1:3] b |-> !a",
        "a ##[0:2] b[*1:2] |=> a",
        "a[*2:3] ##[1:2] b |-> a",
        "a |-> !a",
        "a && !a |-> b",
        "a |-> a[*3]",
        "$fell(a) |=> ##[0:1] b[*2]",
        "a[->2]",
        "a[=1] ##1 b",
        "a ##1 b[*0:2] ##1 a",
        "a |-> b[->1]",
        "a[->1] |-> b",
        "a[=1] |-> b",
        "a[=1:2] |=> b",
        "a[*0:2] |-> b",
        "a[*0:2] |=> b",
        "a[*0] |=> b ##1 a",
    ];
    let assumptions = [
        "",
        "assume property (@(posedge clk) a |=> !b);",
        "assume property (@(posedge clk) !(a && b));",
        "assume property (@(posedge clk) a |-> b[->1] ##0 !a);",
    ];
    let mut reached = 0;
    let mut missed = 0;
    for body in bodies {
        for disable in ["", "disable iff (r) "] {
            for assumed in assumptions {
                let source = format!("{assumed} cover property (@(posedge clk) {disable}{body});");
                let found = hit(&covers(&run(&source, 4)).results[0]);
                assert_eq!(found, expected(&items(&source), 4), "{source}");
                match found {
                    Some(_) => reached += 1,
                    None => missed += 1,
                }
            }
        }
    }
    assert!(reached > 60 && missed > 3, "{reached} {missed}");
}

#[test]
fn an_implication_needs_a_match_and_a_successful_consequent() {
    for arrow in ["|->", "|=>"] {
        let after = usize::from(arrow == "|=>");
        // A real match, and the consequent holds.
        let report = run(&format!("cover property (@(posedge clk) a {arrow} b);"), 3);
        assert_eq!(hit(&covers(&report).results[0]), Some((after, 0)));
        for body in [
            // Only vacuous attempts.
            format!("a && !a {arrow} b"),
            // The antecedent matches and the consequent fails.
            format!("a {arrow} b && !b"),
            // The consequent is still pending at the bound.
            format!("a {arrow} ##9 b"),
            // So is an alternative of the antecedent.
            format!("a ##[0:9] b {arrow} b"),
        ] {
            let report = run(&format!("cover property (@(posedge clk) {body});"), 3);
            assert_eq!(hit(&covers(&report).results[0]), None, "{body}");
        }
    }
}

#[test]
fn disable_interrupts_a_delayed_or_repeated_match() {
    // `r` at the second tick of every attempt leaves no way to match, and
    // `r` in one cycle only delays the first hit past it.
    for body in ["a ##2 b", "a[*3]", "a |-> ##2 b", "a[*3] |-> b"] {
        let interrupted = format!(
            "assume property (@(posedge clk) !r |=> r);\n\
             cover property (@(posedge clk) disable iff (r) {body});"
        );
        assert_eq!(
            hit(&covers(&run(&interrupted, 6)).results[0]),
            None,
            "{body}"
        );
        let once = format!(
            "assume property (@(posedge clk) $past(1'b1, 2) && !$past(1'b1, 3) |-> r);\n\
             assume property (@(posedge clk) !r || !$past(1'b1, 3));\n\
             cover property (@(posedge clk) disable iff (r) {body});"
        );
        let found = hit(&covers(&run(&once, 8)).results[0]);
        assert_eq!(found, expected_long(&once, 8), "{body}");
    }
}

/// The earliest hit where the assumptions fix `r`, over the traces with `a`
/// and `b` always 1: the bodies it is used for are monotone in both.
fn expected_long(source: &str, depth: usize) -> Option<(usize, usize)> {
    let items = items(source);
    let (cover, assumptions) = items.split_last().unwrap();
    (0..=depth).find_map(|cycle| {
        let ticks = cycle + 1;
        (0..1u32 << ticks).find_map(|reset| {
            let mut trace = Trace::new(ticks);
            let r: Vec<bool> = (0..ticks).map(|t| reset >> t & 1 == 1).collect();
            trace.add_bit("a", &vec![true; ticks]).unwrap();
            trace.add_bit("b", &vec![true; ticks]).unwrap();
            trace.add_bit("r", &r).unwrap();
            let legal = assumptions.iter().all(|item| {
                let verdicts = item.property.evaluate(&trace).unwrap();
                !verdicts
                    .iter()
                    .any(|verdict| matches!(verdict, Verdict::Fails { .. }))
            });
            let verdicts = cover.property.evaluate(&trace).unwrap();
            let start = verdicts.iter().position(|&v| v == Verdict::Holds)?;
            legal.then_some((cycle, start))
        })
    })
}

#[test]
fn a_long_fixed_delay_is_reached_at_its_end() {
    for (body, cycle) in [
        ("a ##40 b", 40),
        ("a |-> ##40 b", 40),
        ("a ##20 b |=> ##19 a", 40),
    ] {
        let report = run(&format!("cover property (@(posedge clk) {body});"), 45);
        assert_eq!(hit(&covers(&report).results[0]), Some((cycle, 0)), "{body}");
    }
}

#[test]
fn assumptions_rule_out_hits_and_a_contradiction_stops_them() {
    // Legal traces remain, none of which reaches the cover.
    let report = run(
        "assume property (@(posedge clk) !a); cover property (@(posedge clk) a);",
        3,
    );
    assert!(matches!(report, Report::Checked { .. }), "{report:?}");
    assert!(matches!(
        covers(&report).results[0],
        Cover::NotReached { depth: 3, .. }
    ));
    // The witness meets the assumption in the hit cycle itself.
    let report = run(
        "assume property (@(posedge clk) b == a); cover property (@(posedge clk) ##2 a);",
        3,
    );
    let Cover::Reached { cycles, .. } = &covers(&report).results[0] else {
        panic!("{report:?}");
    };
    assert_eq!(cycles.len(), 3);
    assert_eq!(cycles[2]["a"], "1'b1");
    assert_eq!(cycles[2]["b"], "1'b1");
    // No trace passes cycle 2: the earlier hit stands, and the two covers
    // due at and after the contradiction are not reached.
    let report = run(
        "assume property (@(posedge clk) a ##2 !a);\n\
         assume property (@(posedge clk) a);\n\
         early: cover property (@(posedge clk) ##1 a);\n\
         at: cover property (@(posedge clk) ##2 a);\n\
         late: cover property (@(posedge clk) ##3 a);",
        5,
    );
    assert!(
        matches!(report, Report::ContradictoryAssumptions { cycle: 2, .. }),
        "{report:?}"
    );
    let found = covers(&report);
    assert_eq!((found.total, found.reached, found.unknown), (3, 1, 0));
    assert_eq!(hit(&found.results[0]), Some((1, 0)));
    for cover in &found.results[1..] {
        assert!(
            matches!(cover, Cover::ContradictoryAssumptions { cycle: 2, .. }),
            "{cover:?}"
        );
    }
}

#[test]
fn covers_leave_assertions_alone_and_bind_on_their_own() {
    let asserted = "p: assert property (@(posedge clk) a && !a |-> b);\n\
                    q: assert property (@(posedge clk) a |-> a);\n";
    let (design, library) = wires();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let alone = check_with_summary(&netlist, &items(asserted), &options(3), false);
    assert!(!alone.report.to_json().contains("covers"));
    let source = format!(
        "{asserted}hit: cover property (@(posedge clk) a);\n\
         miss: cover property (@(posedge clk) a && !a);\n\
         cover property (@(posedge clk) b);"
    );
    let mixed = check_with_summary(&netlist, &items(&source), &options(3), false);
    let results = |report: &Report| match report {
        Report::Checked { results, .. } => results.clone(),
        _ => panic!("{report:?}"),
    };
    assert_eq!(results(&alone.report), results(&mixed.report));
    assert!(matches!(
        results(&mixed.report)[0],
        Assertion::BoundedPass {
            antecedent: Antecedent::NeverMatches,
            ..
        }
    ));
    assert_eq!(alone.vacuity.total, mixed.vacuity.total);
    assert_eq!(mixed.outcome(), Outcome::Vacuous);
    // Report JSON reads back.
    let json = mixed.report.to_json();
    assert_eq!(serde_json::from_str::<Report>(&json).unwrap(), mixed.report);

    // A binding error names its cover, and the others are still searched.
    let source = "bad: cover property (@(posedge clk) nope);\n\
                  cover property (@(negedge clk) a);\n\
                  cover property (@(posedge clk) a);";
    let summary = check_with_summary(&netlist, &items(source), &options(1), false);
    assert_eq!(summary.outcome(), Outcome::Undecided);
    let found = covers(&summary.report);
    assert_eq!((found.total, found.reached, found.unknown), (3, 1, 2));
    let Cover::Unknown {
        property: 0,
        label: Some(label),
        diagnostics,
        ..
    } = &found.results[0]
    else {
        panic!("{found:?}");
    };
    assert_eq!(label, "bad");
    assert_eq!(diagnostics[0].name, "bad");
    assert!(matches!(
        found.results[1],
        Cover::Unknown { property: 1, .. }
    ));
    assert_eq!(hit(&found.results[2]), Some((0, 0)));
}

#[test]
fn the_parser_accepts_and_prints_cover() {
    for source in [
        "cover property (@(posedge clk) a |=> b);",
        "seen: cover property (@(negedge clk) disable iff (r) a[*2] ##[1:2] b);",
    ] {
        let parsed = items(source);
        assert_eq!(parsed[0].directive, Directive::Cover);
        assert_eq!(parsed[0].to_string(), source);
        assert_eq!(items(&parsed[0].to_string()), parsed);
    }
    let error = parse("cover sequence (@(posedge clk) a);").unwrap_err();
    assert!(matches!(error.kind, ErrorKind::Unsupported(_)));
    assert!(parse("assert property (@(posedge clk) cover);").is_err());
}

#[test]
fn a_witness_is_cut_for_display_and_traced_in_full() {
    let (design, library) = wires();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = items(
        "cover property (@(posedge clk) a && !a);\n\
         second: cover property (@(posedge clk) ##3 a);\n\
         third: cover property (@(posedge clk) b);",
    );
    let options = Options {
        depth: 4,
        max_results: 1,
        limits: Limits {
            cycles: 1,
            ..Limits::default()
        },
        ..Options::default()
    };
    let summary = check_with_summary(&netlist, &items, &options, true);
    let found = covers(&summary.report);
    assert_eq!((found.total, found.reached, found.truncated), (3, 2, true));
    assert_eq!(found.results.len(), 1);
    // The first reached cover in source order, though a later one is reached
    // at an earlier cycle and it was not printed.
    let reached = summary.first_reached.expect("a cover is reached");
    let Cover::Reached {
        property: 1,
        cycle: 3,
        start: 0,
        truncated: false,
        ref cycles,
        ..
    } = reached
    else {
        panic!("{reached:?}");
    };
    assert_eq!(cycles.len(), 4);
    let file = trace::cover_vcd(&netlist, &items, &options, &reached).unwrap();
    assert!(file.lines().any(|line| line == "#30"), "{file}");
    assert!(!file.lines().any(|line| line == "#40"), "{file}");

    // A result that says more or less than the witness shows is refused.
    let mut edited = reached.clone();
    if let Cover::Reached { start, .. } = &mut edited {
        *start = 1;
    }
    assert!(matches!(
        trace::cover_vcd(&netlist, &items, &options, &edited),
        Err(trace::Error::Replay(trace::Replay::Unreached { .. }))
    ));
    let mut edited = reached;
    if let Cover::Reached { property, .. } = &mut edited {
        *property = 2;
    }
    assert!(trace::cover_vcd(&netlist, &items, &options, &edited).is_err());
}
