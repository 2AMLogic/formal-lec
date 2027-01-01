//! Named sequences and properties: each is read as the property written out
//! in full, or refused with a typed error at its line.

use std::process::Command;

use formal_lec::frontend::liberty::Library;
use formal_lec::frontend::verilog::Design;
use formal_lec::lec::Netlist;
use formal_lec::seq::{Polarity, Reset};
use formal_lec::sva::bounded::{check, Assertion, Cover, Options, Report};
use formal_lec::sva::{
    parse, Construct, ErrorKind, Item, Trace, Verdict, MAX_COMPOSITION_DEPTH, MAX_CONSTANT_BITS,
    MAX_DEPTH, MAX_EXPANDED_SIZE, MAX_TOKENS,
};

const CELLS: &str = include_str!("../fixtures/lec/gate_cells.lib");
const COUNTER: &str = include_str!("../fixtures/lec/counter_gate.v");

fn items(source: &str) -> Vec<Item> {
    parse(source).unwrap_or_else(|error| panic!("{source}: {error}"))
}

/// The statements of `named` say what `inline` says, and print as something
/// that reads back the same.
#[track_caller]
fn same(named: &str, inline: &str) {
    let found = items(named);
    assert_eq!(found, items(inline), "{named}");
    let printed: Vec<String> = found.iter().map(Item::to_string).collect();
    assert_eq!(items(&printed.join("\n")), found, "{printed:?}");
}

#[track_caller]
fn rejects(source: &str, kind: ErrorKind, line: usize) {
    let error = parse(source).expect_err(source);
    assert_eq!(
        (error.kind, error.line),
        (kind, line),
        "{source:?}: {}",
        error.message
    );
}

fn asserted(body: &str) -> String {
    format!("assert property (@(posedge clk) {body});")
}

#[test]
fn declarations_expand_to_the_property_written_out() {
    same(
        "sequence s; a ##1 b; endsequence
         property p; @(posedge clk) disable iff (r) s |=> c; endproperty : p
         assert property (p);
         assume property (p());
         cover property (p);",
        "assert property (@(posedge clk) disable iff (r) a ##1 b |=> c);
         assume property (@(posedge clk) disable iff (r) a ##1 b |=> c);
         cover property (@(posedge clk) disable iff (r) a ##1 b |=> c);",
    );
    // A property without a clock under an inline one, with and without an
    // inline condition, and with the same clock written twice.
    let p = "property p; a |-> b; endproperty\n";
    same(&format!("{p}{}", asserted("p")), &asserted("a |-> b"));
    same(
        &format!("{p}{}", asserted("disable iff (r) p")),
        &asserted("disable iff (r) a |-> b"),
    );
    same(
        &format!(
            "property q; @(posedge clk) a; endproperty {}",
            asserted("q")
        ),
        &asserted("a"),
    );
    // A property in a property, and as a consequent.
    same(
        &format!("property i; a |-> b; endproperty {}", asserted("a |-> i")),
        &asserted("a |-> (a |-> b)"),
    );
    same(
        &format!("{p}property q; p; endproperty {}", asserted("q")),
        &asserted("a |-> b"),
    );
    same(
        &format!("property t; b ##1 c; endproperty {}", asserted("a |=> t")),
        &asserted("a |=> b ##1 c"),
    );
    // A bare name that declares nothing stays a net.
    same(
        &format!("sequence s; a; endsequence {}", asserted("s |-> t")),
        &asserted("a |-> t"),
    );
}

#[test]
fn delays_at_a_splice_add() {
    for (declared, body, inline) in [
        ("##1 b", "a ##2 s", "a ##3 b"),
        ("##1 b", "a ##0 s", "a ##1 b"),
        ("##1 b", "s", "##1 b"),
        ("b ##1 c", "a ##1 s ##1 d", "a ##1 b ##1 c ##1 d"),
        ("##[1:2] b", "a ##[2:3] s", "a ##[3:5] b"),
        ("##2 b[*2]", "s |-> ##1 s", "##2 b[*2] |-> ##3 b[*2]"),
        // A repetition of a sequence that is one Boolean.
        ("b && c", "a ##2 s[*3]", "a ##2 b && c[*3]"),
    ] {
        same(
            &format!("sequence s; {declared}; endsequence {}", asserted(body)),
            &asserted(inline),
        );
    }
}

#[test]
fn formal_arguments_by_position_and_by_name() {
    let s = "sequence s(x, y); x ##1 !y && $past(x[1]) == 1'b1; endsequence\n";
    let inline = asserted("a ##1 !b[3:0] && $past(a[1]) == 1'b1");
    for call in ["s(a, b[3:0])", "s(.y(b[3:0]), .x(a))", "s(a, .y(b[3:0]))"] {
        same(&format!("{s}{}", asserted(call)), &inline);
    }
    // Constants, a formal passed on, and a formal as the clock.
    same(
        "sequence eq(x, y); x == y; endsequence
         property p(c, n, v); @(posedge c) eq(n, v) |-> eq(.y(v), .x(n[1:0])); endproperty
         assert property (p(clk, q, 2'b10));",
        "assert property (@(posedge clk) q == 2'b10 |-> q[1:0] == 2'b10);",
    );
    // A formal hides a declaration of its name, and an actual is never taken
    // for a formal of the sequence it is passed through, nor is a net of an
    // inner sequence taken for a formal of an outer one.
    same(
        &format!(
            "sequence x; z; endsequence
             sequence inner; y; endsequence
             sequence s(x, y); x ##1 inner ##1 y; endsequence {}",
            asserted("s(y, w)")
        ),
        &asserted("y ##1 y ##1 w"),
    );
    same(
        &format!("sequence s(); a; endsequence {}", asserted("s()")),
        &asserted("a"),
    );
}

#[test]
fn a_name_may_be_used_before_its_declaration() {
    same(
        "assert property (p);
         property p; @(posedge clk) s(a); endproperty
         sequence s(x); x ##1 t; endsequence
         sequence t; b; endsequence",
        "assert property (@(posedge clk) a ##1 b);",
    );
}

#[test]
fn the_named_property_of_a_statement_is_kept() {
    let found = items(
        "property p; a; endproperty
         sequence s; a; endsequence
         property q; p; endproperty
         one: assert property (@(posedge clk) q);
         assert property (@(posedge clk) b |-> p);
         assert property (@(posedge clk) a |-> b |-> p);
         assert property (@(posedge clk) s);",
    );
    let names: Vec<_> = found
        .iter()
        .map(|item| (item.label.as_deref(), item.property_name.as_deref()))
        .collect();
    assert_eq!(
        names,
        [
            (Some("one"), Some("q")),
            (None, Some("p")),
            (None, None),
            (None, None)
        ]
    );
}

#[test]
fn uses_that_do_not_expand_are_typed_errors_at_their_line() {
    use Construct::*;
    use ErrorKind::{BadReference, Syntax, Unsupported};
    let declarations = "sequence s; a ##1 b; endsequence
        sequence one(x); x; endsequence
        sequence late; ##1 a; endsequence
        property p; a; endproperty
        property i; a |-> b; endproperty
        property d; disable iff (r) a; endproperty
        property k; @(posedge other) a; endproperty";
    let line = declarations.lines().count() + 1;
    for (body, kind) in [
        ("s && c", BadReference),
        ("s == c", BadReference),
        ("c && s", BadReference),
        ("!s", BadReference),
        ("$past(s)", BadReference),
        ("s[0]", BadReference),
        ("disable iff (s) a", BadReference),
        ("s[->2]", Unsupported(Repetition)),
        ("s[=1]", Unsupported(Repetition)),
        ("late[->1]", Unsupported(Repetition)),
        ("p |-> a", BadReference),
        ("a ##1 p", BadReference),
        ("##1 p", BadReference),
        ("p ##1 a", BadReference),
        ("p[*2]", BadReference),
        ("i |-> a", BadReference),
        ("a |-> d", Unsupported(DisableIff)),
        ("disable iff (q) d", Unsupported(DisableIff)),
        ("a |-> k", Unsupported(Other)),
        ("k", Unsupported(Other)),
        ("nothing(a)", BadReference),
        ("a && nothing(a)", BadReference),
        ("one", BadReference),
        ("one()", BadReference),
        ("one(a, b)", BadReference),
        ("one(.y(a))", BadReference),
        ("one(.x(a), .x(a))", BadReference),
        ("s(a)", BadReference),
        ("one(a && b)", Unsupported(NamedSequence)),
        ("one(!a)", Unsupported(NamedSequence)),
        ("one(s)", Unsupported(NamedSequence)),
        ("one(a ##1 b)", Unsupported(NamedSequence)),
        ("one(a,)", Unsupported(NamedSequence)),
    ] {
        rejects(&format!("{declarations}\n{}", asserted(body)), kind, line);
        // The same inside a declaration that nothing uses.
        // With no clock written, a clocked consequent may yet inherit its own.
        if !body.starts_with("disable") && body != "k" && body != "a |-> k" {
            rejects(
                &format!("{declarations}\nproperty unused; {body}; endproperty"),
                kind,
                line,
            );
        }
    }
    for (source, kind) in [
        // A statement has to get a clock from somewhere.
        ("property p; a; endproperty\nassert property (p);", Syntax),
        ("\nassert property (a);", Syntax),
        // Names and formals are declared once.
        (
            "sequence s; a; endsequence\nproperty s; a; endproperty",
            BadReference,
        ),
        ("\nsequence s(x, x); x; endsequence", BadReference),
        // Recursion, direct and mutual.
        ("\nsequence s; a ##1 s; endsequence", BadReference),
        ("property p;\na |=> p; endproperty", BadReference),
        (
            "sequence s; t; endsequence\nsequence t; s; endsequence",
            BadReference,
        ),
        // A select of a selected actual, or outside a constant one.
        (
            "sequence s(x); x[0]; endsequence\nassert property (@(posedge c) s(a[1:0]));",
            BadReference,
        ),
        (
            "sequence s(x); x[0]; endsequence\nassert property (@(posedge c) s(1'b1[1]));",
            Unsupported(NamedSequence),
        ),
        (
            "sequence s(x); x[1]; endsequence\nassert property (@(posedge c) s(1'b1));",
            BadReference,
        ),
        (
            "sequence s(x); x[0:1]; endsequence\nassert property (@(posedge c) s(2'b11));",
            BadReference,
        ),
        // A property is not the body of a sequence.
        (
            "property p; @(posedge c) disable iff (1'b1) 1'b0; endproperty\nsequence s; p; endsequence",
            BadReference,
        ),
        (
            "property p; a |-> b; endproperty\nsequence s; p; endsequence",
            BadReference,
        ),
        // Clocks that differ once they are known.
        (
            "property p; @(posedge c) a; endproperty\nproperty u; @(posedge d) a |-> p; endproperty",
            Unsupported(Other),
        ),
        (
            "property p; @(posedge c) a; endproperty property q(k); @(posedge k) p; endproperty\nassert property (q(d));",
            Unsupported(Other),
        ),
        (
            "property p; @(posedge c) a; endproperty property q; en |-> p; endproperty\nassert property (@(posedge d) q);",
            Unsupported(Other),
        ),
        (
            "property p; @(posedge c) a; endproperty\nproperty q(k); @(negedge k) p; endproperty",
            Unsupported(Other),
        ),
        // What is left out.
        (
            "\nsequence s(logic x); x; endsequence",
            Unsupported(NamedSequence),
        ),
        (
            "\nsequence s(untyped logic x); x; endsequence",
            Unsupported(NamedSequence),
        ),
        (
            "\nproperty s(x = 1'b1); x; endproperty",
            Unsupported(NamedSequence),
        ),
        (
            "\nsequence s(local x); x; endsequence",
            Unsupported(LocalVariable),
        ),
        (
            "sequence s;\nlogic x; a; endsequence",
            Unsupported(LocalVariable),
        ),
        (
            "sequence s;\n@(posedge c) a; endsequence",
            Unsupported(Other),
        ),
        (
            "sequence s;\ndisable iff (r) a; endsequence",
            Unsupported(DisableIff),
        ),
        ("sequence s;\na |-> b; endsequence", Unsupported(Other)),
        ("sequence s; a;\nendproperty", Unsupported(NamedSequence)),
        ("sequence s; a; endsequence :\nt", Syntax),
        (
            "\nl: sequence s; a; endsequence",
            Unsupported(NamedSequence),
        ),
    ] {
        rejects(source, kind, 2);
    }
}

#[test]
fn the_limits_apply_to_the_expanded_property() {
    use ErrorKind::Limit;
    // 1024 alternatives are accepted and 1025 are not, however they are split
    // between a declaration and its use.
    let s = "sequence s; ##[0:31] b; endsequence\n";
    items(&format!("{s}{}", asserted("a ##1 s ##1 s")));
    rejects(
        &format!("{s}{}", asserted("a ##1 s ##1 s ##[0:1] c")),
        Limit,
        2,
    );
    // A spliced delay that leaves the range of a delay.
    rejects(
        &format!(
            "sequence s; ##4294967295 b; endsequence\n{}",
            asserted("a ##1 s")
        ),
        Limit,
        2,
    );
    // Constants copied by every use.
    let wide = MAX_CONSTANT_BITS / 4 + 1;
    let s = format!("sequence s(x); x == {wide}'b0; endsequence\n");
    rejects(
        &format!("{s}{}", asserted("s(a) ##1 s(b) ##1 s(c) ##1 s(d)")),
        Limit,
        2,
    );
}

#[test]
fn the_token_limit_counts_the_whole_expanded_statement() {
    // 1008 copies of 63 tokens, joined by two-token delays, take 65,518
    // tokens. The statement and clock take ten, leaving eight for the
    // arrows and their antecedents.
    let expr = vec!["a"; 32].join(" && ");
    let chain = vec!["s"; MAX_TOKENS / 65].join(" ##1 ");
    let declare = |antecedent: &str| {
        format!(
            "sequence s; {expr}; endsequence\n\
             property p; {antecedent} |-> {chain}; endproperty\n"
        )
    };
    let assume = |body: &str| format!("assume property (@(posedge clk) {body});");
    let declarations = declare("a && a && a && a");
    let exact = items(&format!("{declarations}{}", assume("p")));
    assert_eq!(parse(&exact[0].to_string()).unwrap(), exact);
    for arrow in ["|->", "|=>", "#-#", "#=#"] {
        let body = format!("b {arrow}\n p");
        let error = parse(&format!("{declarations}{}", assume(&body))).unwrap_err();
        assert_eq!((error.kind, error.line), (ErrorKind::Limit, 4));
        assert!(error.message.contains("expanded statement"), "{error}");
    }

    // Move two tokens outside the name. The outer arrow just fits, but
    // one unary operator, a label or a default disable would overflow.
    let shorter = declare("a && a && a");
    let nested = assume("b |->\n p");
    let exact = items(&format!("{shorter}{nested}"));
    assert_eq!(parse(&exact[0].to_string()).unwrap(), exact);
    for statement in [
        assume("!b |->\n p"),
        format!("label: {nested}"),
        format!("default disable iff (r); {nested}"),
    ] {
        rejects(&format!("{shorter}{statement}"), ErrorKind::Limit, 4);
    }
}

#[test]
fn required_groups_count_toward_the_depth_of_a_named_consequent() {
    // Each layer costs three levels for the arrow, `not` and the group.
    // One more arrow can fit either inside the name or around its use.
    let count = (MAX_COMPOSITION_DEPTH - 1) / 3;
    let assume = |body: &str| format!("assume property (@(posedge clk) {body});");
    for arrow in ["|->", "|=>", "#-#", "#=#"] {
        let prefix = format!("a {arrow} not (").repeat(count);
        let shorter = format!("{prefix}a and b{}", ")".repeat(count));
        same(
            &format!(
                "property p; {shorter}; endproperty\n{}",
                assume(&format!("a {arrow} p"))
            ),
            &assume(&format!("a {arrow} {shorter}")),
        );

        let inner = format!("{prefix}a {arrow} b{}", ")".repeat(count));
        let declaration = format!("property p; {inner}; endproperty\n");
        same(&format!("{declaration}{}", assume("p")), &assume(&inner));

        let over = format!("a {arrow}\n p");
        for use_site in [assume(&over), format!("property q; {over}; endproperty")] {
            rejects(&format!("{declaration}{use_site}"), ErrorKind::Limit, 3);
        }
        rejects(
            &format!(
                "sequence s; a; endsequence\n{declaration}{}",
                assume(&format!("s {arrow}\n p"))
            ),
            ErrorKind::Limit,
            4,
        );
    }
}

#[test]
fn clocks_are_compared_once_they_are_known() {
    let p = "property p; @(posedge clk) en; endproperty\n";
    for (declaration, statement) in [
        (
            "property q(c); @(posedge c) p; endproperty",
            "assert property (q(clk));",
        ),
        (
            "property q(c); @(posedge c) a |-> p; endproperty",
            "assert property (q(clk));",
        ),
        (
            "property q; en |-> p; endproperty",
            "assert property (@(posedge clk) q);",
        ),
        (
            "property m; en |-> p; endproperty property q(c); @(posedge c) m; endproperty",
            "assert property (q(clk));",
        ),
    ] {
        items(&format!("{p}{declaration}\n{statement}"));
    }
    same(
        &format!("{p}property q; en |-> p; endproperty\nassert property (@(posedge clk) q);"),
        "assert property (@(posedge clk) en |-> en);",
    );
}

#[test]
fn formals_may_be_written_untyped() {
    for declaration in [
        "sequence s(untyped x, untyped y); x ##1 y; endsequence",
        "sequence s(untyped x, y); x ##1 y; endsequence",
        "property s(untyped x, untyped y); x ##1 y; endproperty",
    ] {
        same(
            &format!("{declaration}\n{}", asserted("s(a, b)")),
            &asserted("a ##1 b"),
        );
    }
}

#[test]
fn a_select_of_a_constant_argument_reads_its_bits() {
    for (select, actual, read) in [
        ("x[0]", "2'b11", "1'b1"),
        ("x[0]", "2'b10", "1'b0"),
        ("x[3]", "4'b1000", "1'b1"),
        ("x[2:1]", "4'b0100", "2'b10"),
        ("x[3:0]", "4'b0011", "4'b0011"),
    ] {
        same(
            &format!(
                "sequence s(x); {select}; endsequence\n{}",
                asserted(&format!("s({actual})"))
            ),
            &asserted(read),
        );
    }
}

#[test]
fn unused_declarations_are_held_to_the_alternative_limit() {
    rejects(
        "sequence d; ##[0:32] en; endsequence\nproperty unused; d ##1 d; endproperty\n\
         assert property (@(posedge clk) en);",
        ErrorKind::Limit,
        2,
    );
}

/// `count` sequences, each but the first using the one before it as `body`
/// says, and a statement that uses the last.
fn chain(count: usize, body: impl Fn(usize) -> String) -> String {
    let mut source = String::from("sequence s0; a; endsequence\n");
    for k in 1..count {
        source += &format!("sequence s{k}; {}; endsequence\n", body(k - 1));
    }
    source + &asserted(&format!("s{}", count - 1))
}

#[test]
fn expansion_is_bounded_in_size_and_in_depth() {
    // Each uses the one before twice, so the last would be 2^199 terms long.
    let error = parse(&chain(200, |k| format!("s{k} ##1 s{k}"))).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert!(error.message.contains(&MAX_EXPANDED_SIZE.to_string()));
    // A long name, copied often.
    let long = "n".repeat(1 << 16);
    let uses = vec!["s"; 100].join(" ##1 ");
    rejects(
        &format!("sequence s; {long}; endsequence\n{}", asserted(&uses)),
        ErrorKind::Limit,
        2,
    );
    // A chain at the limit reads, one more does not, and a very long one does
    // not overflow the stack, in either order of declaration.
    items(&chain(MAX_DEPTH + 1, |k| format!("s{k}")));
    for count in [MAX_DEPTH + 2, 5000] {
        let error = parse(&chain(count, |k| format!("s{k}"))).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Limit);
        let mut forward = asserted("s0");
        for k in 0..count {
            forward += &format!("sequence s{k}; s{}; endsequence\n", k + 1);
        }
        assert_eq!(parse(&forward).unwrap_err().kind, ErrorKind::Limit);
    }
}

/// The verdicts of `source` on the four-bit counter.
fn checked(source: &str) -> Report {
    let design = Design::parse(COUNTER).unwrap();
    let library = Library::parse(CELLS).unwrap();
    let netlist = Netlist {
        design: &design,
        library: &library,
        top: None,
    };
    let options = Options {
        depth: 4,
        reset: Some(Reset {
            input: "rst_n",
            polarity: Polarity::ActiveLow,
            cycles: 1,
        }),
        ..Options::default()
    };
    check(&netlist, &items(source), &options)
}

const NAMED: &str = "
    sequence at(value); count == value; endsequence
    property quiet(value); at(value) |-> !wrap; endproperty
    property never(value); @(posedge clk) disable iff (!rst_n) count != value; endproperty
    ok: assert property (@(posedge clk) quiet(4'b0001));
    bad: assert property (@(posedge clk) count != 4'b0010);
";

#[test]
fn expanded_comparisons_keep_extension_and_signedness() {
    let source = "
        sequence widened(x); ~x[0] == 40'hff_ffff_ffff; endsequence
        sequence ordered(x, y); ~$countones(x) < $countones(y); endsequence
        assert property (@(posedge clk) widened(4'd2));
        assert property (@(posedge clk) ordered(4'd2, 4'd0));
    ";
    let trace = Trace::new(1);
    for item in items(source) {
        assert_eq!(
            item.property.evaluate(&trace).unwrap(),
            [Verdict::Holds],
            "{item}"
        );
    }

    let report = checked(source);
    let Report::Checked { results, .. } = report else {
        panic!("{report:?}");
    };
    assert!(
        matches!(
            results.as_slice(),
            [Assertion::BoundedPass { .. }, Assertion::BoundedPass { .. }]
        ),
        "{results:?}"
    );
}

#[test]
fn a_named_property_gives_the_verdict_and_witness_of_the_expanded_one() {
    let named = "
        sequence at(value); count == value; endsequence
        sequence then_quiet; ##1 !wrap; endsequence
        property quiet(value); at(value) |-> then_quiet; endproperty
        property differs(value); @(posedge clk) disable iff (!rst_n) count != value; endproperty
        holds: assert property (@(posedge clk) quiet(4'b0001));
        fails: assert property (differs(4'b0010));
        hit: cover property (@(posedge clk) at(4'b0011));
        also: cover property (differs(4'b0000));
    ";
    let inline = "
        holds: assert property (@(posedge clk) count == 4'b0001 |-> ##1 !wrap);
        fails: assert property (@(posedge clk) disable iff (!rst_n) count != 4'b0010);
        hit: cover property (@(posedge clk) count == 4'b0011);
        also: cover property (@(posedge clk) disable iff (!rst_n) count != 4'b0000);
    ";
    let (mut found, expected) = (checked(named), checked(inline));
    let Report::Checked {
        results, covers, ..
    } = &mut found
    else {
        panic!("{found:?}");
    };
    assert!(matches!(results[0], Assertion::BoundedPass { .. }));
    assert!(matches!(results[1], Assertion::Violated { .. }));
    // Only the names differ; take them out and compare everything else.
    let mut names = Vec::new();
    for result in results {
        match result {
            Assertion::BoundedPass { property_name, .. }
            | Assertion::Violated { property_name, .. } => names.push(property_name.take()),
            other => panic!("{other:?}"),
        }
    }
    for cover in &mut covers.as_mut().unwrap().results {
        match cover {
            Cover::Reached { property_name, .. } => names.push(property_name.take()),
            other => panic!("{other:?}"),
        }
    }
    let name = |text: &str| Some(text.to_owned());
    assert_eq!(
        names,
        [name("quiet"), name("differs"), None, name("differs")]
    );
    assert_eq!(found, expected);
}

#[test]
fn the_command_names_the_property_in_its_json() {
    let directory = std::env::temp_dir().join(format!("formal-lec-named-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let properties = directory.join("named.sva");
    let source = format!(
        "{NAMED}
         property any; @(posedge clk) en; endproperty
         assume property (any);
         property vacuous; @(posedge clk) 1'b0 |-> wrap; endproperty
         assert property (vacuous);
         cover property (never(4'b0000));"
    );
    std::fs::write(&properties, source).unwrap();
    let fixtures = concat!(env!("CARGO_MANIFEST_DIR"), "/fixtures/lec");
    let output = Command::new(env!("CARGO_BIN_EXE_formal-lec"))
        .args(["sva", "--netlist", &format!("{fixtures}/counter_gate.v")])
        .args(["--lib", &format!("{fixtures}/gate_cells.lib")])
        .arg("--properties")
        .arg(&properties)
        .args(["--depth", "4", "--reset", "rst_n"])
        .args(["--reset-polarity", "active-low"])
        .arg("--vcd")
        .arg(directory.join("named.vcd"))
        .output()
        .unwrap();
    std::fs::remove_dir_all(&directory).unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let json: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(json["results"][0]["label"], "ok", "{text}");
    assert_eq!(json["results"][0]["property_name"], "quiet");
    assert_eq!(json["results"][1]["label"], "bad");
    assert!(json["results"][1].get("property_name").is_none());
    assert_eq!(json["results"][2]["property_name"], "vacuous");
    assert_eq!(json["assumptions"][0]["property_name"], "any");
    assert_eq!(json["never_triggered"][0]["property_name"], "vacuous");
    assert_eq!(json["covers"]["results"][0]["property_name"], "never");
    assert_eq!(json["trace"]["label"], "bad", "{text}");
    assert!(json["trace"].get("property_name").is_none());
}
