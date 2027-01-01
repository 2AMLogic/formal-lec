//! Checker modules attached with SystemVerilog bind (IEEE 1800-2017, 23.11).
use formal_lec::frontend::{liberty::Library, verilog::Design};
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{check, trace, Assertion, Options, Report};
use formal_lec::sva::inline;

const DUT: &str = "
module top(input clk, input [1:0] data);
    leaf u0(clk, data, 1'b0);
    leaf u1(clk, data, 1'b1);
endmodule
module leaf(input clk, input [1:0] data, input good); endmodule
module observer(input clk, input [1:0] data, input good);
    wire agree;
    xnor (agree, data[1], data[0]);
    wire ok; assign ok = agree & good;
    default clocking @(posedge clk); endclocking
    default disable iff (!data[0]);
    a: assume property (data[1]);
    p: assert property (ok);
    c: cover property (ok);
endmodule";

#[test]
fn module_bind_checks_each_instance_and_replays_the_failing_one() {
    let design = Design::parse(&format!("{DUT}\nbind leaf observer chk (.*);")).unwrap();
    let library = Library::parse("library (empty) {}").unwrap();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = inline::read(&netlist, &[]).unwrap();
    let settings = Options {
        depth: 1,
        ..Options::default()
    };
    let Report::Checked { results, .. } = check(&netlist, &items, &settings) else {
        panic!("the bound design should be checkable");
    };
    assert_eq!(results.len(), 2);
    assert!(
        matches!(&results[0], Assertion::Violated { label: Some(label), .. } if label == "u0.chk.p")
    );
    assert!(
        matches!(&results[1], Assertion::BoundedPass { label: Some(label), .. } if label == "u1.chk.p")
    );
    let vcd = trace::vcd(&netlist, &items, &settings, &results[0]).unwrap();
    assert!(vcd.contains("u0.chk.p"));
}

fn with_netlist(source: &str, run: impl FnOnce(Netlist<'_>)) {
    let design = Design::parse(source).unwrap();
    let library = Library::parse("library (empty) {}").unwrap();
    run(Netlist {
        design: &design,
        library: &library,
        top: None,
    });
}

#[test]
fn a_named_consequent_works_in_both_explicit_and_bound_instances() {
    let source = "
module top(input clk, input req, input ack);
    checks direct (clk, req, ack);
endmodule
module checks(input clk, input req, input ack);
    property response(x, y); x |=> y; endproperty
    p: assert property (@(posedge clk) req |=> response(ack, req));
endmodule
bind top checks bound (.*);";
    with_netlist(source, |netlist| {
        let items = inline::read(&netlist, &[]).unwrap();
        let mut names: Vec<_> = items.iter().map(|item| item.name()).collect();
        names.sort();
        assert_eq!(names, ["bound.p", "direct.p"]);
        let settings = Options {
            depth: 2,
            ..Options::default()
        };
        let Report::Checked { results, .. } = check(&netlist, &items, &settings) else {
            panic!("expected assertion results");
        };
        assert_eq!(results.len(), 2);
        for result in &results {
            let Assertion::Violated {
                cycle: 2,
                start: 0,
                property_name: Some(name),
                ..
            } = result
            else {
                panic!("{result:?}");
            };
            assert_eq!(name, "response");
            trace::vcd(&netlist, &items, &settings, result).unwrap();
        }
    });
}

#[test]
fn paths_and_lists_bind_only_the_named_instances_in_their_own_scopes() {
    let source = "
module top(input clk, input [3:0] x);
    pair left(clk, x);
    pair right(clk, x);
endmodule
module pair(input clk, input [3:0] x);
    leaf a(clk, x[3:2]);
    leaf b(clk, x[1:0]);
endmodule
module leaf(input clk, input [1:0] x); endmodule
module obs(input clk, input [3:0] bus, input ok);
    p: assert property (@(posedge clk) bus == 4'b1010 && ok);
endmodule";
    let pins = "(.bus({2{x[1:0]}}), .ok((x[1] & ~x[0]) ? 1'b1 : 1'b0), .*)";
    for (target, paths) in [
        ("top.left.b", vec!["left.b.chk.p"]),
        (
            "leaf : top.right.a, left.b",
            vec!["left.b.chk.p", "right.a.chk.p"],
        ),
        ("right.b", vec!["right.b.chk.p"]),
    ] {
        with_netlist(
            &format!("bind {target} obs chk {pins};\n{source}"),
            |netlist| {
                let items = inline::read(&netlist, &[]).unwrap();
                assert_eq!(
                    items.iter().map(|item| item.name()).collect::<Vec<_>>(),
                    paths
                );
                let settings = Options::default();
                let Report::Checked { results, .. } = check(&netlist, &items, &settings) else {
                    panic!("checking {target}");
                };
                for (result, path) in results.iter().zip(&paths) {
                    let vcd = trace::vcd(&netlist, &items, &settings, result).unwrap();
                    assert!(vcd.contains(path));
                }
            },
        );
    }
}

#[test]
fn computed_ports_use_target_bits_and_order_for_passes_and_covers() {
    let source = "
module top(input clk, input [0:3] bus);
    branch left (.clk(clk), .x(bus[0:1]));
    branch right (.clk(clk), .x(bus[2:3]));
endmodule
module branch(input clk, input [1:0] x); endmodule
module obs(input clk, input [3:0] word, input [1:0] x);
    default clocking @(posedge clk); endclocking
    p: assert property (word[3:2] == x && word[1] == !x[0] && word[0]);
    c: cover property (word == 4'b1011);
endmodule
bind branch obs chk (.word({x[1:0], ~x[0], 1'b1}), .*);
";
    with_netlist(source, |netlist| {
        let items = inline::read(&netlist, &[]).unwrap();
        let settings = Options::default();
        let Report::Checked {
            results,
            covers: Some(covers),
            ..
        } = check(&netlist, &items, &settings)
        else {
            panic!("expected assertion and cover results");
        };
        assert_eq!(results.len(), 2);
        assert!(results
            .iter()
            .all(|r| matches!(r, Assertion::BoundedPass { .. })));
        assert_eq!((covers.reached, covers.unknown), (2, 0));
        for (cover, path) in covers.results.iter().zip(["left.chk.c", "right.chk.c"]) {
            let vcd = trace::cover_vcd(&netlist, &items, &settings, cover).unwrap();
            assert!(vcd.contains(path));
        }
    });
}

#[test]
fn invalid_binds_report_the_kind_and_name_before_any_property_is_judged() {
    use formal_lec::lec::DiagnosticKind::*;
    let base = "
module top(input clk, input x);
    leaf u (clk, x);
    wire dummy; buf named_gate(dummy, x);
endmodule
module leaf(input clk, input x); endmodule
module obs(input clk, input x, output y);
    assign y = x;
    p: assert property (@(posedge clk) x);
endmodule";
    for (directives, kind, name) in [
        ("bind missing obs chk (.*);", BindTarget, "missing"),
        ("bind top.missing obs chk (.*);", BindTarget, "missing"),
        (
            "bind leaf : top.u, top.absent obs chk (.y(), .*);",
            BindTarget,
            "absent",
        ),
        ("bind top : top.u obs chk (.y(), .*);", BindTarget, "u"),
        (
            "bind top missing chk (); bind leaf obs ok (.y(), .*);",
            BindTarget,
            "chk",
        ),
        (
            "bind leaf obs chk (.x({2{x}}), .y(), .*);",
            ConnectionWidth,
            "u.chk",
        ),
        ("bind leaf obs chk (.y(x), .*);", BindConnection, "u.chk"),
        (
            "bind leaf obs chk (.y(), .x(absent), .*);",
            BindConnection,
            "u.chk",
        ),
        ("bind top obs u (.y(), .*);", AmbiguousName, "u"),
        (
            "bind top obs named_gate (.y(), .*);",
            AmbiguousName,
            "named_gate",
        ),
        (
            "bind leaf obs chk (.y(), .*); bind top.u obs chk (.y(), .*);",
            AmbiguousName,
            "u.chk",
        ),
        (
            "bind leaf obs chk (.y(), .*); bind obs obs child (.y(), .*);",
            RecursiveModule,
            "u.chk.child",
        ),
        (
            "bind leaf obs chk (.missing(x), .y(), .*);",
            UnknownPort,
            "u.chk",
        ),
    ] {
        with_netlist(&format!("{base}\n{directives}"), |netlist| {
            let Err(inline::Error::Hierarchy(errors)) = inline::read(&netlist, &[]) else {
                panic!("expected a hierarchy error for {directives}");
            };
            assert!(
                errors.iter().any(|e| e.kind == kind && e.name == name),
                "{directives}: {errors:?}"
            );
            let Report::Unknown { diagnostics, .. } = check(&netlist, &[], &Options::default())
            else {
                panic!("expected unknown for {directives}");
            };
            assert!(
                diagnostics.iter().any(|e| e.kind == kind && e.name == name),
                "{directives}: {diagnostics:?}"
            );
        });
    }
}

#[test]
fn rebinding_uses_each_checkers_current_disable_condition() {
    let source = format!("{DUT}\nbind leaf observer chk (.*);");
    with_netlist(&source, |first| {
        let items = inline::read(&first, &[]).unwrap();
        let disabled = source.replace("u1(clk, data, 1'b1)", "u1(clk, 2'b00, 1'b0)");
        with_netlist(&disabled, |netlist| {
            let options = Options::default();
            let Report::Checked {
                results,
                covers: Some(covers),
                ..
            } = check(&netlist, &items, &options)
            else {
                panic!("the disabled instance's assumption must also be disabled");
            };
            assert!(matches!(results[0], Assertion::Violated { .. }));
            assert!(matches!(
                results[1],
                Assertion::BoundedPass {
                    antecedent: formal_lec::sva::bounded::Antecedent::Disabled,
                    ..
                }
            ));
            assert_eq!(covers.reached, 0);
            trace::vcd(&netlist, &items, &options, &results[0]).unwrap();
        });
    });
}

#[test]
fn a_chain_of_bound_checkers_obeys_the_hierarchy_depth_limit() {
    let mut source = String::from("module top(); endmodule\nbind top c0 chk();\n");
    for i in 0..300 {
        source.push_str(&format!(
            "module c{i}(); endmodule\nbind c{i} c{} chk();\n",
            i + 1
        ));
    }
    source.push_str("module c300(); endmodule");
    with_netlist(&source, |netlist| {
        let Err(inline::Error::Hierarchy(diagnostics)) = inline::read(&netlist, &[]) else {
            panic!("expected the expansion to stop at the depth limit");
        };
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].kind,
            formal_lec::lec::DiagnosticKind::HierarchyBound
        );
    });
}

#[test]
fn a_properties_file_commits_its_binds_only_after_the_file_parses() {
    use formal_lec::sva::parse_file_with_binds;

    let mut design = Design::parse(DUT).unwrap();
    let original = design.clone();
    let invalid = "bind top.u0 observer chk (.*);\ndefault disable iff ;";
    assert_eq!(
        parse_file_with_binds(invalid, &mut design)
            .unwrap_err()
            .line,
        2
    );
    assert_eq!(design, original);

    // A bind directive occupies one file item, with the following SVA
    // statements retaining their source lines and local identifiers.
    let file = parse_file_with_binds(
        "bind top.u0\n observer chk (.*);\nbind: assert property (@(posedge clk) bind);",
        &mut design,
    )
    .unwrap();
    assert_eq!(file.items[0].line, 3);
    assert_eq!(file.items[0].label.as_deref(), Some("bind"));
    let library = Library::parse("library (empty) {}").unwrap();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let items = inline::read_file(&netlist, &file).unwrap();
    assert_eq!(
        items.iter().map(|item| item.name()).collect::<Vec<_>>(),
        ["u0.chk.a", "u0.chk.p", "u0.chk.c", "bind"]
    );
}
