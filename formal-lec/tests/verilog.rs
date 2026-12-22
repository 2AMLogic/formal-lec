//! The structural Verilog front end against original netlist fixtures.

use formal_lec::frontend::verilog::{
    Bit, BitExpr, Connection, Design, Direction, Gate, Module, Net, PinConnection, VerilogError,
};

const GATES: &str = include_str!("../fixtures/verilog/gates.v");
const BUS: &str = include_str!("../fixtures/verilog/bus_selects.v");
const ASSIGNS: &str = include_str!("../fixtures/verilog/boolean_assigns.v");
const CELLS: &str = include_str!("../fixtures/verilog/cells.v");

/// A port: its name, direction and declared range.
type Port<'a> = (&'a str, Direction, Option<(i32, i32)>);
/// A gate: its output net and index, `None` for a scalar, and its inputs.
type GateRow<'a> = (&'a str, Option<i32>, &'a [(&'a str, i32)]);
/// An instance: its name, cell type and pin bindings.
type CellRow<'a> = (&'a str, &'a str, &'a [(&'a str, &'a [(&'a str, i32)])]);
/// An instance with bus pins: its name, cell type and pin bindings.
type BusRow = (&'static str, &'static str, Vec<(&'static str, Vec<Bit>)>);

fn module(source: &str, name: &str) -> Module {
    Design::parse(source).unwrap().module(name).unwrap().clone()
}

fn scalar(module: &Module, name: &str) -> Bit {
    module.net(name).unwrap().bits().next().unwrap()
}

fn bit(module: &Module, name: &str, index: i32) -> Bit {
    let net = module.net(name).unwrap();
    net.bit(index).unwrap_or_else(|| {
        assert_eq!(index, 0, "{name} is a scalar");
        net.bits().next().unwrap()
    })
}

fn indices(module: &Module, name: &str, left: i32, right: i32) -> Vec<Bit> {
    let net = module.net(name).unwrap();
    let step = if net.range().unwrap().msb() >= net.range().unwrap().lsb() {
        -1
    } else {
        1
    };
    (0..left.abs_diff(right) + 1)
        .map(|k| net.bit(left + step * k as i32).unwrap())
        .collect()
}

fn names<'a>(nets: impl Iterator<Item = &'a Net>) -> Vec<&'a str> {
    nets.map(Net::name).collect()
}

fn ports(module: &Module) -> Vec<Port<'_>> {
    module
        .ports()
        .map(|port| {
            (
                port.name(),
                port.direction().unwrap(),
                port.range().map(|range| (range.msb(), range.lsb())),
            )
        })
        .collect()
}

fn net(bit: Bit) -> BitExpr {
    BitExpr::Net(bit)
}

fn not(operand: BitExpr) -> BitExpr {
    BitExpr::Not(Box::new(operand))
}

fn and(left: BitExpr, right: BitExpr) -> BitExpr {
    BitExpr::And(Box::new(left), Box::new(right))
}

fn or(left: BitExpr, right: BitExpr) -> BitExpr {
    BitExpr::Or(Box::new(left), Box::new(right))
}

fn xor(left: BitExpr, right: BitExpr) -> BitExpr {
    BitExpr::Xor(Box::new(left), Box::new(right))
}

/// The `(target, source)` pairs of every continuous assignment, in order.
fn assignments(module: &Module) -> Vec<(Bit, BitExpr)> {
    module
        .connections()
        .iter()
        .filter_map(|connection| match connection {
            Connection::Assign { assignments } => Some(assignments),
            _ => None,
        })
        .flatten()
        .map(|assignment| (assignment.target, assignment.source.clone()))
        .collect()
}

fn source(lines: &[&str]) -> String {
    lines.join("\n")
}

fn diagnostic(source: &str) -> VerilogError {
    Design::parse(source).unwrap_err()
}

#[test]
fn fixtures_exercise_the_grammar() {
    for gate in ["and", "or", "nand", "nor", "xor", "xnor", "not", "buf"] {
        assert!(GATES.contains(&format!(" {gate}")), "gates.v lost {gate}");
    }
    for fragment in ["[7:0]", "[0:3]", "[15:8]"] {
        assert!(BUS.contains(fragment), "bus_selects.v lost {fragment}");
    }
    for operator in ["~", "&", "|", "^", "^~", "~^", "(", "1'b0", "1'b1"] {
        assert!(
            ASSIGNS.contains(operator),
            "boolean_assigns.v lost {operator}"
        );
    }
    for pin in [".A(", ".B(", ".Y(", ".C(", ".D("] {
        assert!(CELLS.contains(pin), "cells.v lost {pin}");
    }
    assert!(CELLS.contains("{s, s}"), "cells.v lost a concatenation");
}

#[test]
fn gate_instances_keep_their_terminals_in_order() {
    let module = module(GATES, "gate_kinds");
    assert_eq!(module.name(), "gate_kinds");
    assert_eq!(
        names(module.inputs()),
        ["a", "b", "c"],
        "inputs in header order"
    );
    assert_eq!(
        names(module.outputs()),
        ["y_and", "y_or", "y_nand", "y_nor", "y_xor", "y_xnor", "y_not", "y_buf"]
    );
    assert_eq!(names(module.nets().iter()).last().copied(), Some("n_b"));
    assert_eq!(module.nets().len(), 12);
    assert_eq!(module.bit_count(), 12, "twelve scalars");
    assert_eq!(module.net("n_b").unwrap().direction(), None);
    assert_eq!(module.net("a").unwrap().width(), 1);
    assert_eq!(
        module.location(scalar(&module, "a")),
        Some((module.net("a").unwrap(), None))
    );

    let cases: [(Option<&str>, Gate, &str, &[&str]); 9] = [
        (None, Gate::Not, "n_b", &["b"]),
        (None, Gate::And, "y_and", &["a", "n_b", "c"]),
        (Some("g_or"), Gate::Or, "y_or", &["a", "b"]),
        (None, Gate::Nand, "y_nand", &["a", "b"]),
        (Some("g_nor"), Gate::Nor, "y_nor", &["a", "b", "c"]),
        (None, Gate::Xor, "y_xor", &["a", "b"]),
        (None, Gate::Xnor, "y_xnor", &["a", "b"]),
        (None, Gate::Not, "y_not", &["c"]),
        (Some("g_buf"), Gate::Buf, "y_buf", &["n_b"]),
    ];
    assert_eq!(module.connections().len(), cases.len());
    for (connection, (name, gate, output, inputs)) in module.connections().iter().zip(cases) {
        let Connection::Gate {
            name: found,
            gate: found_gate,
            output: found_output,
            inputs: found_inputs,
        } = connection
        else {
            panic!("every statement of gate_kinds is a gate: {connection:?}");
        };
        assert_eq!(found.as_deref(), name, "{gate:?} name");
        assert_eq!(*found_gate, gate);
        assert_eq!(*found_output, scalar(&module, output), "{gate:?} output");
        let expected: Vec<Bit> = inputs.iter().map(|&input| scalar(&module, input)).collect();
        assert_eq!(*found_inputs, expected, "{gate:?} inputs");
    }
    assert_eq!(Gate::Xnor.name(), "xnor");
    assert_eq!(Gate::Buf.name(), "buf");
}

#[test]
fn bus_selects_keep_declared_indices_and_ordering() {
    let module = module(BUS, "bus_selects");
    assert_eq!(
        ports(&module),
        [
            ("data", Direction::Input, Some((7, 0))),
            ("asc", Direction::Input, Some((0, 3))),
            ("offset", Direction::Input, Some((15, 8))),
            ("en", Direction::Input, None),
            ("q", Direction::Output, Some((7, 0))),
            ("hi", Direction::Output, Some((3, 0))),
            ("pair", Direction::Output, Some((1, 0))),
            ("asc_q", Direction::Output, Some((0, 3))),
            ("off_q", Direction::Output, Some((9, 8))),
            ("top", Direction::Output, None),
            ("bottom", Direction::Output, None),
            ("mixed", Direction::Output, None),
        ]
    );
    assert_eq!(module.bit_count(), 55);
    assert_eq!(module.net("data").unwrap().width(), 8);
    assert_eq!(module.net("asc").unwrap().width(), 4);
    assert_eq!(module.net("offset").unwrap().width(), 8);

    // Bits are numbered in declaration order, each bus from its left bound.
    let data = module.net("data").unwrap();
    assert_eq!(data.bit(7).map(Bit::index), Some(0));
    assert_eq!(data.bit(0).map(Bit::index), Some(7));
    assert_eq!(data.bit(8), None);
    assert_eq!(data.bit(-1), None);
    let asc = module.net("asc").unwrap();
    assert_eq!(
        asc.bit(0).map(Bit::index),
        Some(8),
        "the left bound of [0:3]"
    );
    assert_eq!(asc.bit(3).map(Bit::index), Some(11));
    assert_eq!(asc.bit(4), None);
    let offset = module.net("offset").unwrap();
    assert_eq!(
        offset.bit(15).map(Bit::index),
        Some(12),
        "the left bound of [15:8]"
    );
    assert_eq!(offset.bit(8).map(Bit::index), Some(19));
    assert_eq!(offset.bit(7), None);
    assert_eq!(offset.bit(16), None);
    assert_eq!(
        module.net("en").unwrap().bit(0),
        None,
        "a scalar has no index"
    );
    assert_eq!(
        data.bits().collect::<Vec<_>>(),
        indices(&module, "data", 7, 0)
    );
    assert_eq!(
        asc.bits().collect::<Vec<_>>(),
        indices(&module, "asc", 0, 3)
    );
    assert_eq!(
        module.location(Bit::from_index(12)),
        Some((module.net("offset").unwrap(), Some(15)))
    );
    assert_eq!(
        module.location(Bit::from_index(20)),
        Some((module.net("en").unwrap(), None))
    );
    assert_eq!(module.location(Bit::from_index(55)), None);

    let gates: Vec<GateRow<'_>> = vec![
        ("en_n", None, &[("en", 0)]),
        ("gated", Some(7), &[("data", 7), ("en", 0)]),
        ("gated", Some(6), &[("data", 6), ("en", 0)]),
        ("gated", Some(5), &[("data", 5), ("en", 0)]),
        ("gated", Some(4), &[("data", 4), ("en", 0)]),
        ("gated", Some(3), &[("data", 3), ("en_n", 0)]),
        ("gated", Some(2), &[("data", 2), ("en_n", 0)]),
        ("gated", Some(1), &[("data", 1), ("en", 0)]),
        ("gated", Some(0), &[("data", 0), ("en", 0)]),
    ];
    assert_eq!(module.connections().len(), gates.len() + 13);
    for (connection, (output_net, output, inputs)) in module.connections().iter().zip(&gates) {
        let Connection::Gate {
            gate,
            output: found,
            inputs: found_inputs,
            ..
        } = connection
        else {
            panic!("the first statements of bus_selects are gates: {connection:?}");
        };
        let expected = match output {
            Some(index) => bit(&module, output_net, *index),
            None => scalar(&module, output_net),
        };
        assert_eq!(*found, expected, "output of {connection:?}");
        assert_eq!(
            *gate,
            if output.is_none() {
                Gate::Not
            } else {
                Gate::And
            }
        );
        let expected: Vec<Bit> = inputs
            .iter()
            .map(|&(name, index)| bit(&module, name, index))
            .collect();
        assert_eq!(*found_inputs, expected, "inputs of {connection:?}");
    }

    // Whole buses, slices and single bits on either side, most significant
    // end first as declared.
    let mut expected = Vec::new();
    for i in (4..=7).rev() {
        expected.push((bit(&module, "q", i), net(bit(&module, "gated", i))));
    }
    for i in [3, 2] {
        expected.push((bit(&module, "q", i), net(bit(&module, "gated", i))));
    }
    expected.push((bit(&module, "q", 1), net(bit(&module, "gated", 1))));
    expected.push((bit(&module, "q", 0), net(bit(&module, "gated", 0))));
    for (k, i) in (0..4).zip((4..=7).rev()) {
        expected.push((bit(&module, "hi", 3 - k), net(bit(&module, "data", i))));
    }
    expected.push((bit(&module, "pair", 1), net(bit(&module, "data", 2))));
    expected.push((bit(&module, "pair", 0), net(bit(&module, "data", 1))));
    expected.push((bit(&module, "asc_q", 0), net(bit(&module, "asc", 0))));
    for i in [1, 2, 3] {
        expected.push((bit(&module, "asc_q", i), net(bit(&module, "asc", i))));
    }
    expected.push((bit(&module, "asc_pair", 0), net(bit(&module, "asc", 1))));
    expected.push((bit(&module, "asc_pair", 1), net(bit(&module, "asc", 2))));
    expected.push((bit(&module, "off_q", 9), net(bit(&module, "offset", 9))));
    expected.push((bit(&module, "off_q", 8), net(bit(&module, "offset", 8))));
    expected.push((scalar(&module, "top"), net(bit(&module, "data", 7))));
    expected.push((scalar(&module, "bottom"), net(bit(&module, "asc", 3))));
    expected.push((
        scalar(&module, "mixed"),
        xor(
            net(bit(&module, "offset", 10)),
            net(bit(&module, "asc_pair", 0)),
        ),
    ));
    assert_eq!(assignments(&module), expected);
}

#[test]
fn boolean_assigns_follow_operator_precedence() {
    let module = module(ASSIGNS, "boolean_assigns");
    assert_eq!(module.connections().len(), 13);
    let (a, b, c) = (
        scalar(&module, "a"),
        scalar(&module, "b"),
        scalar(&module, "c"),
    );
    let expected = [
        ("y_and", and(net(a), net(b))),
        ("y_or", or(net(a), net(b))),
        ("y_xor", xor(net(a), net(b))),
        ("y_xnor", not(xor(net(a), net(b)))),
        ("y_xnor_alt", not(xor(net(a), net(b)))),
        ("y_not", not(net(a))),
        // NOT binds over AND, AND over XOR and XOR over OR.
        ("y_flat", or(net(a), xor(and(net(b), net(c)), not(net(a))))),
        ("y_grouped", xor(and(or(net(a), net(b)), net(c)), net(a))),
        ("y_zero", BitExpr::Const(false)),
        ("y_one", BitExpr::Const(true)),
    ];
    let found = assignments(&module);
    for ((target, source), (name, expected_source)) in found.iter().zip(expected.iter()) {
        assert_eq!(*target, scalar(&module, name), "{name} target");
        assert_eq!(source, expected_source, "{name} source");
    }
    // Bit-wise application to buses, pairwise from each most significant end.
    let rest = &found[expected.len()..];
    for (k, found) in rest.iter().take(4).enumerate() {
        let i = 3 - k as i32;
        assert_eq!(
            found,
            &(
                bit(&module, "z", i),
                and(net(bit(&module, "x", i)), not(net(bit(&module, "y", i))))
            ),
            "z[{i}]"
        );
    }
    assert_eq!(rest[4].0, bit(&module, "w", 3));
    assert_eq!(
        rest[4].1,
        xor(net(bit(&module, "x", 3)), net(bit(&module, "y", 2)))
    );
    assert_eq!(rest[5].0, bit(&module, "w", 2));
    assert_eq!(
        rest[5].1,
        xor(net(bit(&module, "x", 2)), net(bit(&module, "y", 1)))
    );
    assert_eq!(rest[6].0, bit(&module, "w", 1));
    assert_eq!(
        rest[6].1,
        xor(net(bit(&module, "x", 1)), net(bit(&module, "y", 0)))
    );
    assert_eq!(rest[7], (bit(&module, "w", 0), net(bit(&module, "x", 0))));
    assert_eq!(rest.len(), 8);
}

#[test]
fn continuous_assignments_extend_narrow_operands_with_zeros_and_cut_wide_results() {
    let module = module(
        &source(&[
            "module t (input a, input [1:0] b, input [3:0] x, output [3:0] y, output s);",
            "  wire [7:0] wide;",
            "  assign y = a & b;",
            "  assign s = x | a;",
            "  assign wide = x;",
            "  assign y[1:0] = ~b;",
            "endmodule",
        ]),
        "t",
    );
    let (a, b0, b1) = (
        scalar(&module, "a"),
        bit(&module, "b", 0),
        bit(&module, "b", 1),
    );
    let zero = BitExpr::Const(false);
    let found = assignments(&module);
    let mut expected = Vec::new();
    // `a & b` is two bits wide: a is extended with a zero above its bit, and
    // the result is extended with zeros above that.
    for i in [3, 2] {
        expected.push((bit(&module, "y", i), zero.clone()));
    }
    expected.push((bit(&module, "y", 1), and(zero.clone(), net(b1))));
    expected.push((bit(&module, "y", 0), and(net(a), net(b0))));
    expected.push((scalar(&module, "s"), or(net(bit(&module, "x", 0)), net(a))));
    for i in (0..8).rev() {
        let source = if i < 4 {
            net(bit(&module, "x", i))
        } else {
            BitExpr::Const(false)
        };
        expected.push((bit(&module, "wide", i), source));
    }
    expected.push((bit(&module, "y", 1), not(net(b1))));
    expected.push((bit(&module, "y", 0), not(net(b0))));
    assert_eq!(found, expected);
}

#[test]
fn cell_instances_keep_named_pin_bindings() {
    let design = Design::parse(CELLS).unwrap();
    assert_eq!(
        design
            .modules()
            .iter()
            .map(Module::name)
            .collect::<Vec<_>>(),
        ["mapped_full_adder", "bus_pins"]
    );
    assert_eq!(design.module("missing"), None);

    let module = design.module("mapped_full_adder").unwrap();
    // A plain header: the ports keep the header order while the nets follow
    // the declarations of the body.
    assert_eq!(
        ports(module),
        [
            ("a", Direction::Input, Some((3, 0))),
            ("b", Direction::Input, Some((3, 0))),
            ("cin", Direction::Input, None),
            ("sum", Direction::Output, Some((3, 0))),
            ("cout", Direction::Output, None),
        ]
    );
    assert_eq!(
        names(module.nets().iter()),
        ["a", "b", "cin", "sum", "cout", "p", "c", "cin_n", "carry_lo", "carry_hi"]
    );

    let cases: Vec<CellRow<'_>> = vec![
        (
            "x0",
            "XOR2",
            &[("A", &[("a", 0)]), ("B", &[("b", 0)]), ("Y", &[("p", 0)])],
        ),
        (
            "x1",
            "XOR2",
            &[("A", &[("a", 1)]), ("B", &[("b", 1)]), ("Y", &[("p", 1)])],
        ),
        (
            "x2",
            "XOR2",
            &[("A", &[("a", 2)]), ("B", &[("b", 2)]), ("Y", &[("p", 2)])],
        ),
        (
            "x3",
            "XOR2",
            &[("A", &[("a", 3)]), ("B", &[("b", 3)]), ("Y", &[("p", 3)])],
        ),
        (
            "u_cin",
            "INV",
            &[("A", &[("cin", 0)]), ("Y", &[("cin_n", 0)])],
        ),
        ("u_buf", "BUFX", &[("A", &[("cin", 0)]), ("Y", &[("c", 0)])]),
        (
            "g0",
            "AND2",
            &[
                ("A", &[("a", 0)]),
                ("B", &[("b", 0)]),
                ("Y", &[("carry_lo", 1)]),
            ],
        ),
        (
            "o0",
            "OR2",
            &[
                ("A", &[("a", 0)]),
                ("B", &[("b", 0)]),
                ("Y", &[("carry_lo", 0)]),
            ],
        ),
        (
            "a0",
            "AOI21",
            &[
                ("A0", &[("p", 1)]),
                ("A1", &[("c", 1)]),
                ("B0", &[("carry_lo", 1)]),
                ("Y", &[("c", 2)]),
            ],
        ),
        (
            "a1",
            "AOI21",
            &[
                ("A0", &[("p", 2)]),
                ("A1", &[("c", 2)]),
                ("B0", &[("carry_hi", 0)]),
                ("Y", &[("c", 3)]),
            ],
        ),
        (
            "a2",
            "AOI21",
            &[
                ("A0", &[("p", 3)]),
                ("A1", &[("c", 3)]),
                ("B0", &[("a", 3)]),
                ("Y", &[("c", 4)]),
            ],
        ),
        (
            "s0",
            "XOR3",
            &[
                ("A", &[("p", 0)]),
                ("B", &[("b", 0)]),
                ("C", &[("cin", 0)]),
                ("Y", &[("sum", 0)]),
            ],
        ),
        (
            "s1",
            "XOR3",
            &[
                ("A", &[("p", 1)]),
                ("B", &[("a", 1)]),
                ("C", &[("c", 1)]),
                ("Y", &[("sum", 1)]),
            ],
        ),
        ("s2", "BUFX", &[("A", &[("p", 2)]), ("Y", &[("sum", 2)])]),
        ("s3", "BUFX", &[("A", &[("p", 3)]), ("Y", &[("sum", 3)])]),
    ];
    let instances: Vec<&Connection> = module
        .connections()
        .iter()
        .filter(|connection| matches!(connection, Connection::Instance { .. }))
        .collect();
    assert_eq!(instances.len(), 15);
    for (connection, (name, cell, pins)) in instances.iter().zip(&cases) {
        let Connection::Instance {
            name: found_name,
            cell: found_cell,
            pins: found_pins,
        } = *connection
        else {
            unreachable!()
        };
        assert_eq!(found_name, name);
        assert_eq!(found_cell, cell);
        let expected: Vec<PinConnection> = pins
            .iter()
            .map(|(pin, bits)| PinConnection {
                pin: pin.to_string(),
                bits: bits
                    .iter()
                    .map(|&(net, index)| bit(module, net, index))
                    .collect(),
            })
            .collect();
        assert_eq!(*found_pins, expected, "{name}");
    }
    let tail = assignments(module);
    assert_eq!(tail.len(), 3);
    assert_eq!(
        tail[0],
        (bit(module, "c", 1), net(bit(module, "carry_lo", 0)))
    );
    assert_eq!(tail[2], (scalar(module, "cout"), net(bit(module, "c", 4))));

    // Whole buses, slices and concatenations, most significant end first.
    let module = design.module("bus_pins").unwrap();
    let instances: Vec<&Connection> = module
        .connections()
        .iter()
        .filter(|connection| matches!(connection, Connection::Instance { .. }))
        .collect();
    let expected: Vec<BusRow> = vec![
        (
            "u_sel",
            "INV",
            vec![
                (
                    "A",
                    vec![
                        bit(module, "s", 1),
                        bit(module, "s", 0),
                        bit(module, "s", 1),
                        bit(module, "s", 0),
                    ],
                ),
                ("Y", indices(module, "sel", 3, 0)),
            ],
        ),
        (
            "u_lo",
            "BUFX",
            vec![
                ("A", indices(module, "d", 3, 0)),
                ("Y", indices(module, "q", 3, 0)),
            ],
        ),
        (
            "u_hi",
            "BUFX",
            vec![
                ("A", indices(module, "d", 7, 4)),
                (
                    "Y",
                    vec![
                        bit(module, "q", 4),
                        bit(module, "q", 5),
                        bit(module, "q", 6),
                        bit(module, "q", 7),
                    ],
                ),
            ],
        ),
        (
            "u_t",
            "NAND4",
            vec![
                ("A", vec![bit(module, "d", 0), bit(module, "d", 2)]),
                ("B", indices(module, "sel", 3, 2)),
                ("Y", vec![bit(module, "t", 1), bit(module, "t", 0)]),
                ("C", indices(module, "sel", 1, 0)),
                ("D", vec![bit(module, "d", 1), bit(module, "d", 3)]),
            ],
        ),
    ];
    assert_eq!(instances.len(), expected.len());
    for (connection, (name, cell, pins)) in instances.iter().zip(&expected) {
        let Connection::Instance {
            name: found_name,
            cell: found_cell,
            pins: found_pins,
        } = *connection
        else {
            unreachable!()
        };
        assert_eq!(found_name, name);
        assert_eq!(found_cell, cell);
        let expected: Vec<PinConnection> = pins
            .iter()
            .map(|(pin, bits)| PinConnection {
                pin: pin.to_string(),
                bits: bits.clone(),
            })
            .collect();
        assert_eq!(*found_pins, expected, "{name}");
    }
}

#[test]
fn plain_headers_keep_the_port_list_order() {
    let module = module(
        &source(&[
            "module t (y, b, a);",
            "  input a;",
            "  input b;",
            "  output y;",
            "  wire w;",
            "  wire [1:0] v;",
            "  not (w, b);",
            "  and (y, w, a);",
            "  buf (v[1], a);",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(
        ports(&module),
        [
            ("y", Direction::Output, None),
            ("b", Direction::Input, None),
            ("a", Direction::Input, None),
        ]
    );
    assert_eq!(names(module.nets().iter()), ["a", "b", "y", "w", "v"]);
    assert_eq!(names(module.inputs()), ["b", "a"]);
    assert_eq!(module.connections().len(), 3);
}

#[test]
fn comments_and_empty_port_lists_are_read() {
    let module = module(
        &source(&[
            "/* leading block comment */",
            "module t /* after the name */ ();",
            "  // a line comment with module endmodule keywords",
            "  wire w; /* a",
            "     multi-line comment */ wire v;",
            "  buf (v /* inline */, w);",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(module.ports().count(), 0);
    assert_eq!(names(module.nets().iter()), ["w", "v"]);
    assert_eq!(module.connections().len(), 1);
}

#[test]
fn ansi_headers_declare_outputs_before_inputs() {
    let module = module(
        &source(&[
            "module t (output y, output [1:0] z, input a, input wire [3:0] b);",
            "  assign y = a & b[3];",
            "  assign z = b[1:0];",
            "endmodule",
        ]),
        "t",
    );
    assert_eq!(
        ports(&module),
        [
            ("y", Direction::Output, None),
            ("z", Direction::Output, Some((1, 0))),
            ("a", Direction::Input, None),
            ("b", Direction::Input, Some((3, 0))),
        ]
    );
    assert_eq!(names(module.nets().iter()), ["y", "z", "a", "b"]);
}

#[test]
fn diagnostics_are_deterministic() {
    let header = "module t (input a, output y);";
    let cases: Vec<(Vec<&str>, usize, &str)> = vec![
        (
            vec![header, "  xor (y, b, a);", "endmodule"],
            2,
            "unresolved reference to net `b`",
        ),
        (
            vec![
                "module t (input [7:0] a, output y);",
                "  assign y = a[8];",
                "endmodule",
            ],
            2,
            "bit 8 of `a` is outside [7:0]",
        ),
        (
            vec![
                "module t (input [7:0] a, output [3:0] y);",
                "  assign y = a[3:9];",
                "endmodule",
            ],
            2,
            "the slice [3:9] of `a` is outside [7:0]",
        ),
        (
            vec![
                "module t (input [0:3] a, output y);",
                "  assign y = a[2:0];",
                "endmodule",
            ],
            2,
            "the slice [2:0] of `a` runs against its declared range [0:3]",
        ),
        (
            vec![
                "module t (input [3:0] a, output y);",
                "  assign y = a[0:1];",
                "endmodule",
            ],
            2,
            "the slice [0:1] of `a` runs against its declared range [3:0]",
        ),
        (
            vec![header, "  assign y = a[0];", "endmodule"],
            2,
            "`a` is a scalar and has no bit 0",
        ),
        (
            vec![header, "  assign y = a[0:0];", "endmodule"],
            2,
            "`a` is a scalar and has no slice",
        ),
        (
            vec![header, "  wire a;", "endmodule"],
            2,
            "the net `a` is declared twice",
        ),
        (
            vec!["module t (input a, input a, output y);", "endmodule"],
            1,
            "the net `a` is declared twice",
        ),
        (
            vec![header, "  wire w, w;", "endmodule"],
            2,
            "the net `w` is declared twice",
        ),
        (
            vec![header, "  INV u (.A(a), .B(a), .A(a), .Y(y));", "endmodule"],
            2,
            "the pin `A` is connected twice on instance `u`",
        ),
        (
            vec![header, "  INV u (.A(), .Y(y));", "endmodule"],
            2,
            "the pin `A` of instance `u` has no connection",
        ),
        (
            vec![header, "  INV u (.*);", "endmodule"],
            2,
            "the wildcard connection `.*` is not supported",
        ),
        (
            vec![header, "  INV u (y, a);", "endmodule"],
            2,
            "a cell instance needs named pin connections",
        ),
        (
            vec![header, "  INV u ();", "endmodule"],
            2,
            "the instance `u` has no pin connections",
        ),
        (
            vec![header, "  INV u (.A(a), .Y(w));", "endmodule"],
            2,
            "unresolved reference to net `w`",
        ),
        (
            vec!["module t (input a, inout b, output y);", "endmodule"],
            1,
            "`inout` ports are not supported",
        ),
        (
            vec!["module t (input a, output reg y);", "endmodule"],
            1,
            "the `reg` type is not supported; nets are `wire`",
        ),
        (
            vec!["module t (input tri a, output y);", "endmodule"],
            1,
            "the `tri` type is not supported; nets are `wire`",
        ),
        (
            vec![header, "  wire logic w;", "endmodule"],
            2,
            "the `logic` type is not supported; nets are `wire`",
        ),
        (
            vec![header, "  always @(*) y = a;", "endmodule"],
            2,
            "`always` is not part of a structural netlist",
        ),
        (
            vec![header, "  initial y = 1'b0;", "endmodule"],
            2,
            "`initial` is not part of a structural netlist",
        ),
        (
            vec![header, "  bufif0 (y, a, a);", "endmodule"],
            2,
            "the `bufif0` primitive is not supported",
        ),
        (
            vec![header, "  assign y = a ? a : a;", "endmodule"],
            2,
            "the operator `?` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a && a;", "endmodule"],
            2,
            "the operator `&&` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = !a;", "endmodule"],
            2,
            "the operator `!` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a + a;", "endmodule"],
            2,
            "the operator `+` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = a >> a;", "endmodule"],
            2,
            "the operator `>>` is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign y = {a, a};", "endmodule"],
            2,
            "a concatenation is not supported in a continuous assignment",
        ),
        (
            vec![header, "  assign {y, y} = a;", "endmodule"],
            2,
            "a concatenation is not supported on the left of an assignment",
        ),
        (
            vec![header, "  assign y = 2'b01;", "endmodule"],
            2,
            "the constant 2'b01 is not supported; only 1'b0 and 1'b1 are",
        ),
        (
            vec![header, "  assign y = 1'bx;", "endmodule"],
            2,
            "the constant 1'bx is not supported; only 1'b0 and 1'b1 are",
        ),
        (
            vec![header, "  assign y = 8'h00;", "endmodule"],
            2,
            "the constant 8'h00 is not supported; only 1'b0 and 1'b1 are",
        ),
        (
            vec![header, "  assign a = y;", "endmodule"],
            2,
            "the input `a` cannot be driven",
        ),
        (
            vec![header, "  buf (a, y);", "endmodule"],
            2,
            "the input `a` cannot be driven",
        ),
        (
            vec![header, "  assign y = ;", "endmodule"],
            2,
            "expected an operand",
        ),
        (
            vec![header, "  assign y a;", "endmodule"],
            2,
            "expected `=`",
        ),
        (
            vec![header, "  assign y = a & ;", "endmodule"],
            2,
            "expected an operand",
        ),
        (
            vec![header, "  assign y = (a;", "endmodule"],
            2,
            "expected `)`",
        ),
        (
            vec![header, "  assign y = a", "endmodule"],
            3,
            "expected `;`",
        ),
        (
            vec![header, "  assign #1 y = a;", "endmodule"],
            2,
            "a delay on `assign` is not supported",
        ),
        (
            vec![header, "  assign w = a;", "endmodule"],
            2,
            "unresolved reference to net `w`",
        ),
        (
            vec![header, "  wire w = a;", "endmodule"],
            2,
            "expected `;`",
        ),
        (
            vec![header, "  and (y, a[0]);", "endmodule"],
            2,
            "`a` is a scalar and has no bit 0",
        ),
        (
            vec![
                "module t (input [7:0] a, output y);",
                "  buf (y, a);",
                "endmodule",
            ],
            2,
            "a gate terminal must be one bit",
        ),
        (
            vec![
                "module t (input [7:0] a, output [7:0] y);",
                "  buf (y, a[3:0]);",
                "endmodule",
            ],
            2,
            "a gate terminal must be one bit",
        ),
        (
            vec![
                "module t (input a, output y, output z);",
                "  buf (y, z, a);",
                "endmodule",
            ],
            2,
            "a `buf` instance has one output and one input",
        ),
        (
            vec!["module t (input a, output y);", "  not (y);", "endmodule"],
            2,
            "a `not` instance has one output and one input",
        ),
        (
            vec![header, "  xor (y);", "endmodule"],
            2,
            "a `xor` instance has an output and at least one input",
        ),
        (
            vec![header, "  and #1 (y, a);", "endmodule"],
            2,
            "gate delays and drive strength are not supported",
        ),
        (
            vec![header, "  INV #(.X(1)) u (.A(a), .Y(y));", "endmodule"],
            2,
            "instance parameter values are not supported",
        ),
        (
            vec![header, "  INV u [1:0] (.A(a), .Y(y));", "endmodule"],
            2,
            "instance arrays are not supported",
        ),
        (
            vec![
                header,
                "  INV u (.A(a), .Y(y));",
                "  INV u (.A(a), .Y(y));",
                "endmodule",
            ],
            3,
            "the instance `u` is declared twice",
        ),
        (
            vec![header, "  and g (y, a);", "  or g (y, a);", "endmodule"],
            3,
            "the instance `g` is declared twice",
        ),
        (
            vec![header, "  INV u (.A(a) .Y(y));", "endmodule"],
            2,
            "expected `)`",
        ),
        (
            vec![header, "  INV u (.A a, .Y(y));", "endmodule"],
            2,
            "expected `(`",
        ),
        (
            vec![header, "  INV u (.3(a), .Y(y));", "endmodule"],
            2,
            "expected a pin name after `.`",
        ),
        (
            vec![header, "  INV u (.A(a), .Y(y))", "endmodule"],
            3,
            "expected `;`",
        ),
        (
            vec![header, "  y = a;", "endmodule"],
            2,
            "expected an instance name after the cell type `y`",
        ),
        (
            vec![header, "  ;", "endmodule"],
            2,
            "expected a declaration, an instance or `assign`",
        ),
        (
            vec![header, "endmodule : t"],
            2,
            "a label after `endmodule` is not supported",
        ),
        (
            vec![header, "  reg r;", "endmodule"],
            2,
            "`reg` is not part of a structural netlist",
        ),
        (vec![header], 1, "the module is not closed with `endmodule`"),
        (
            vec![header, "  /* open", "endmodule"],
            2,
            "unterminated comment",
        ),
        (
            vec!["module t (a, y);", "endmodule"],
            1,
            "the port `a` has no `input` or `output` declaration",
        ),
        (
            vec!["module t (a, y);", "  input a;", "endmodule"],
            1,
            "the port `y` has no `input` or `output` declaration",
        ),
        (
            vec!["module t (a, y);", "  input a;", "  wire y;", "endmodule"],
            1,
            "the port `y` has no `input` or `output` declaration",
        ),
        (
            vec!["module t (a, y);", "  input b;", "endmodule"],
            2,
            "the port `b` is not in the port list",
        ),
        (
            vec!["module t (a, a);", "  input a;", "endmodule"],
            1,
            "the port `a` is listed twice",
        ),
        (
            vec![header, "  input b;", "endmodule"],
            2,
            "the port `b` is declared in the body of a module with an ANSI header",
        ),
        (
            vec![
                "module t (output y input a);",
                "  assign y = a;",
                "endmodule",
            ],
            1,
            "expected `)`",
        ),
        (
            vec!["module t #(1) (input a, output y);", "endmodule"],
            1,
            "a module parameter list is not supported",
        ),
        (
            vec!["module t (input [7:a] a, output y);", "endmodule"],
            1,
            "a range bound is a decimal number",
        ),
        (
            vec!["module t (input [7] a, output y);", "endmodule"],
            1,
            "expected `:`",
        ),
        (
            vec!["module t (input [7:0 a, output y);", "endmodule"],
            1,
            "expected `]`",
        ),
        (
            vec!["module t (input [99999999999:0] a, output y);", "endmodule"],
            1,
            "the range bound is too large",
        ),
        (
            vec!["module t (input [1048577:0] a, output y);", "endmodule"],
            1,
            "the range [1048577:0] is too wide",
        ),
        (
            vec!["module t (input [8'h0:0] a, output y);", "endmodule"],
            1,
            "a range bound is a decimal number",
        ),
        (
            vec!["module 9 (input a);", "endmodule"],
            1,
            "expected a module name after `module`",
        ),
        (vec!["endmodule"], 1, "expected `module`"),
        (
            vec!["", "module t;", "endmodule", "module t;", "endmodule"],
            4,
            "the module `t` is defined twice",
        ),
        (
            vec![header, "  @;", "endmodule"],
            2,
            "unexpected character U+0040",
        ),
        (
            vec![header, "  `define X 1", "endmodule"],
            2,
            "a compiler directive is not supported",
        ),
        (
            vec![header, "  wire \\a ;", "endmodule"],
            2,
            "an escaped identifier is not supported",
        ),
        (
            vec![header, "  wire 'b0;", "endmodule"],
            2,
            "unexpected character U+0027",
        ),
    ];
    for (lines, line, message) in cases {
        let source = source(&lines);
        assert_eq!(
            diagnostic(&source),
            VerilogError {
                line,
                message: message.to_owned(),
            },
            "source: {source:?}"
        );
    }
    // The first construct outside the grammar stops the read.
    assert_eq!(
        diagnostic(&source(&[
            header,
            "  xor (y, b, a);",
            "  not (q, a);",
            "endmodule"
        ])),
        VerilogError {
            line: 2,
            message: "unresolved reference to net `b`".to_owned(),
        }
    );
}

#[test]
fn diagnostics_display_their_line() {
    let error = Design::parse(&source(&[
        "module t (input a, output y);",
        "  xor (y, b, a);",
        "endmodule",
    ]))
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Verilog line 2: unresolved reference to net `b`"
    );
    assert_eq!(
        error,
        VerilogError {
            line: 2,
            message: "unresolved reference to net `b`".to_owned(),
        }
    );
}
