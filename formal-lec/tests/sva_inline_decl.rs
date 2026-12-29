//! Declarations, `default clocking` and `default disable iff` in module
//! bodies and in properties files.

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::{Design, VerilogError};
use formal_lec::lec::Netlist;
use formal_lec::sva::bounded::{check, Assertion, Options, Report};
use formal_lec::sva::inline::{self, Error};
use formal_lec::sva::{parse, parse_file, ErrorKind, Item, SvaError};

const EMPTY: &str = "library (empty) { }";

/// Two instances of `leaf` with their own resets, under a top module with
/// defaults of its own that must not reach them.
const HIERARCHY: &str = "module top (input clk, input ck2, input r0, input r1,
            input a0, input b0, input a1, input b1);
    default clocking @(posedge clk); endclocking
    default disable iff !r0;
    leaf u0 (.ck(clk), .rst(r0), .a(a0), .b(b0));
    leaf u1 (.ck(clk), .rst(r1), .a(a1), .b(b1));
    t: assert property (a0 |-> a0);
endmodule

module leaf (input ck, input rst, input a, input b);
    sequence s(x); x; endsequence : s
    property p; a |-> s(b); endproperty
    default clocking cb @(posedge ck); endclocking : cb
    default disable iff (rst);
    d: assert property (p);
    o: assert property (@(posedge ck) disable iff (1'b0) p);
endmodule
";

fn design(source: &str) -> Design {
    Design::parse(source).expect("the netlist reads")
}

fn read(source: &str) -> Result<Vec<Item>, Error> {
    let design = design(source);
    let library = Library::parse(EMPTY).unwrap();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: Some("top"),
    };
    inline::read(&netlist, &[])
}

fn report(source: &str, items: &[Item]) -> Report {
    let design = design(source);
    let library = Library::parse(EMPTY).unwrap();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: Some("top"),
    };
    let options = Options {
        depth: 3,
        ..Options::default()
    };
    check(&netlist, items, &options)
}

fn run(source: &str, items: &[Item]) -> Vec<Assertion> {
    match report(source, items) {
        Report::Checked { results, .. } => results,
        other => panic!("not checked: {other:?}"),
    }
}

fn texts(items: &[Item]) -> Vec<(String, String)> {
    items
        .iter()
        .map(|item| (item.name(), item.to_string()))
        .collect()
}

fn refused(source: &str) -> (String, SvaError) {
    match read(source) {
        Err(Error::Assertion { instance, error }) => (instance, error),
        other => panic!("expected a statement error, got {other:?}"),
    }
}

#[test]
fn defaults_and_declarations_hold_per_module_and_bind_per_instance() {
    let items = read(HIERARCHY).unwrap();
    let want = |name: &str, text: &str| (name.to_owned(), text.to_owned());
    assert_eq!(
        texts(&items),
        [
            want(
                "t",
                "t: assert property (@(posedge clk) disable iff (!r0) a0 |-> a0);"
            ),
            want(
                "u0.d",
                "d: assert property (@(posedge ck) disable iff (rst) a |-> b);"
            ),
            want(
                "u0.o",
                "o: assert property (@(posedge ck) disable iff (1'h0) a |-> b);"
            ),
            want(
                "u1.d",
                "d: assert property (@(posedge ck) disable iff (rst) a |-> b);"
            ),
            want(
                "u1.o",
                "o: assert property (@(posedge ck) disable iff (1'h0) a |-> b);"
            ),
        ]
    );
    let report = run(HIERARCHY, &items);
    let verdicts: Vec<_> = report
        .iter()
        .map(|result| matches!(result, Assertion::Violated { .. }))
        .collect();
    assert_eq!(verdicts, [false, true, true, true, true], "{report:?}");
}

#[test]
fn a_tied_reset_disables_only_its_own_instance_also_after_rebind() {
    // `u1` is always in reset, so its default disable aborts every attempt.
    let source = HIERARCHY.replace(".rst(r1)", ".rst(1'b1)");
    // Read from the netlist with the other binding, then checked on this
    // one: the check binds the items again.
    for items in [read(&source).unwrap(), read(HIERARCHY).unwrap()] {
        let report = run(&source, &items);
        let violated: Vec<_> = report
            .iter()
            .map(|result| matches!(result, Assertion::Violated { .. }))
            .collect();
        assert_eq!(violated, [false, true, true, false, true], "{report:?}");
    }
}

#[test]
fn each_instance_is_held_to_its_own_clock() {
    let source = HIERARCHY.replace(".ck(clk), .rst(r1)", ".ck(ck2), .rst(r1)");
    let items = read(&source).unwrap();
    let report = run(&source, &items);
    // All items share one sampling clock, so those of `u1` are not judged,
    // and their diagnostic is about its binding.
    for (index, result) in report.iter().enumerate() {
        match result {
            Assertion::Unknown { diagnostics, .. } => {
                assert!(index >= 3, "{report:?}");
                assert!(!diagnostics.is_empty());
            }
            _ => assert!(index < 3, "{report:?}"),
        }
    }
}

#[test]
fn a_netlist_with_another_declaration_or_default_is_rejected() {
    let items = read(HIERARCHY).unwrap();
    for (from, to) in [
        ("property p; a |-> s(b)", "property p; a |-> !s(b)"),
        ("sequence s(x); x;", "sequence s(x); ##1 x;"),
        ("default disable iff (rst);", "default disable iff (!rst);"),
        ("cb @(posedge ck)", "cb @(negedge ck)"),
        ("default disable iff (rst);", ""),
    ] {
        let other = HIERARCHY.replace(from, to);
        assert_ne!(other, HIERARCHY);
        let found = report(&other, &items);
        assert!(matches!(found, Report::Unknown { .. }), "{to:?}: {found:?}");
    }
}

/// `items`, one a line, in a module under `top`, from line 3.
fn in_child(items: &str) -> String {
    format!(
        "module top (input clk, input a); leaf u (.clk(clk), .a(a)); endmodule
module leaf (input clk, input a);
{items}
endmodule
"
    )
}

#[test]
fn errors_name_their_line_and_instance() {
    let clock = "default clocking @(posedge clk); endclocking";
    let cases = [
        (format!("{clock}\n{clock}"), ErrorKind::BadReference, 4),
        (
            "default disable iff a;\ndefault disable iff (a);".to_owned(),
            ErrorKind::BadReference,
            4,
        ),
        (
            "default disable iff a;\nassert property (a);".to_owned(),
            ErrorKind::Syntax,
            4,
        ),
        // Declarations are checked where nothing uses them.
        (
            "property p;\nq(\nendproperty".to_owned(),
            ErrorKind::BadReference,
            4,
        ),
        (
            "sequence s; a; endsequence\nsequence s; a; endsequence".to_owned(),
            ErrorKind::BadReference,
            4,
        ),
        (
            "\nsequence a; 1'b1; endsequence".to_owned(),
            ErrorKind::BadReference,
            4,
        ),
    ];
    for (items, kind, line) in cases {
        let (instance, error) = refused(&in_child(&items));
        assert_eq!(
            (instance.as_str(), error.kind, error.line),
            ("u", kind, line),
            "{items}: {error}"
        );
    }
}

#[test]
fn a_name_declared_elsewhere_is_not_visible() {
    for statement in [
        "x: assert property (@(posedge clk) s);",
        "x: assert property (@(posedge clk) a |-> s);",
        "x: assert property (@(posedge clk) s(a));",
        "x: assert property (s);",
    ] {
        // Declared in the parent only, and in a sibling only.
        for other in [
            in_child(statement).replace(
                "endmodule\nmodule leaf",
                "sequence s; a; endsequence endmodule\nmodule leaf",
            ),
            format!(
                "{}module other (input a); sequence s; a; endsequence endmodule\n",
                in_child(statement)
            ),
        ] {
            let (instance, error) = refused(&other);
            assert_eq!(
                (instance.as_str(), error.kind, error.line),
                ("u", ErrorKind::BadReference, 3),
                "{other}: {error}"
            );
        }
        // Declared in the properties file only.
        let source = in_child(statement);
        let file = parse_file("sequence s; a; endsequence").unwrap();
        let design = design(&source);
        let library = Library::parse(EMPTY).unwrap();
        let netlist = Netlist {
            design: &design,
            library: &library,
            top: Some("top"),
        };
        let Err(Error::Assertion { error, .. }) = inline::read_file(&netlist, &file) else {
            panic!("{statement}: read");
        };
        assert_eq!((error.kind, error.line), (ErrorKind::BadReference, 3));
    }
}

#[test]
fn a_child_does_not_inherit_the_defaults_of_its_parent_or_of_the_file() {
    let source = in_child("x: assert property (a);").replace(
        "leaf u (",
        "default clocking @(posedge clk); endclocking leaf u (",
    );
    let (_, error) = refused(&source);
    assert_eq!((error.kind, error.line), (ErrorKind::Syntax, 3));
    // Nor does a module take a default of the properties file.
    let design = design(&in_child("x: assert property (a);"));
    let library = Library::parse(EMPTY).unwrap();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: Some("top"),
    };
    let file =
        parse_file("default clocking @(posedge clk); endclocking assert property (a);").unwrap();
    assert!(inline::read_file(&netlist, &file).is_err());
}

#[test]
fn a_properties_file_takes_the_same_defaults_and_rules() {
    let items = parse(
        "a1: assert property (a);
         a2: assert property (@(negedge c2) disable iff (e) a);
         a3: assert property (p);
         property p; @(negedge c2) disable iff (e) b; endproperty
         default disable iff !r || e;
         default clocking @(posedge clk); endclocking",
    )
    .unwrap();
    let texts: Vec<_> = items.iter().map(ToString::to_string).collect();
    assert_eq!(
        texts,
        [
            "a1: assert property (@(posedge clk) disable iff (!r || e) a);",
            "a2: assert property (@(negedge c2) disable iff (e) a);",
            "a3: assert property (@(negedge c2) disable iff (e) b);",
        ]
    );
    for (source, kind, line) in [
        (
            "default disable iff a;\ndefault disable iff a;",
            ErrorKind::BadReference,
            2,
        ),
        (
            "default clocking @(posedge c); endclocking\ndefault clocking @(posedge c); endclocking",
            ErrorKind::BadReference,
            2,
        ),
        ("\nassert property (a);", ErrorKind::Syntax, 2),
        // A clock written inside a property is not overridden.
        (
            "default clocking @(posedge c); endclocking
             property p; @(posedge d) b; endproperty
             assert property (a |-> p);",
            ErrorKind::Unsupported(formal_lec::sva::Construct::Other),
            3,
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!((error.kind, error.line), (kind, line), "{source}: {error}");
    }
}

#[test]
fn cells_named_like_the_keywords_still_read_as_instances() {
    let source = "module top (input a, output y, output z);
        wire w;
        sequence u1 (a, w);
        property u2 (w, y);
        clocking u3 (.A(a), .Y(z));
        sequence u4 (.A(a), .Y());
        sequence property (a, w);
        property s; @(posedge a) a; endproperty
        sequence q(x, y); x ##1 y; endsequence
        sequence r(); a; endsequence
    endmodule";
    let design = design(source);
    let module = design.module("top").unwrap();
    assert_eq!(module.connections().len(), 5);
    let lines: Vec<_> = module.declarations().iter().map(|d| d.line).collect();
    assert_eq!(lines, [8, 9, 10]);
}

#[test]
fn unclosed_and_unsupported_items_are_refused_at_their_line() {
    for item in [
        "sequence s; a;",
        "property p; a;",
        "default clocking @(posedge a);",
        "default clocking cb;",
        "default disable iff a",
        "default input #1;",
    ] {
        let source = format!("module top (input a);\n{item}\nendmodule");
        let error: VerilogError = Design::parse(&source).unwrap_err();
        assert_eq!(error.line, 2, "{item}: {error}");
    }
    let (_, error) = refused(
        "module top (input a);
default clocking @(posedge a);
input b; endclocking
endmodule",
    );
    assert_eq!(error.line, 3, "{error}");
}

#[test]
fn an_unlabelled_statement_is_an_assertion_where_the_module_makes_it_one() {
    for (items, count) in [
        (
            "assert property (a);
             default clocking @(posedge clk); endclocking",
            1,
        ),
        (
            "default clocking @(posedge clk); endclocking
             assume property (a[0]); cover property ((a));",
            2,
        ),
        (
            "assert property (p);
             property p; @(posedge clk) a; endproperty
             assert property (p);",
            2,
        ),
    ] {
        let source = in_child(items);
        assert_eq!(
            design(&source).module("leaf").unwrap().assertions().len(),
            count,
            "{items}"
        );
    }
    // Without either, and with two terms, it is an instance.
    for items in [
        "assert property (a);",
        "default clocking @(posedge clk); endclocking assert property (a, clk);",
    ] {
        let source = in_child(items);
        let module = design(&source);
        let leaf = module.module("leaf").unwrap();
        assert!(leaf.assertions().is_empty(), "{items}");
        assert_eq!(leaf.connections().len(), 1, "{items}");
    }
}
