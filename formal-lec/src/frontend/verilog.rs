//! Structural Verilog reader: modules, nets, gate primitives, cell instances
//! and continuous Boolean assignments, resolved to single bits, and the
//! concurrent assertions of the module bodies, kept as text.
//!
//! Written from the published Verilog hardware description language (IEEE
//! Std 1364: the module declaration with an ANSI or a plain port list, the
//! `input`, `output` and `wire` declarations and their `[msb:lsb]` ranges,
//! the built-in gate primitives `and`, `or`, `nand`, `nor`, `xor`, `xnor`,
//! `not` and `buf`, module instances with named or positional port
//! connections, sized constants, and continuous assignments over the bitwise
//! Boolean operators `~`, `&`, `^`, `^~` or `~^`, and `|`, which bind in
//! that order, the conditional `?:`, concatenations, replications and
//! parentheses). One `assign`, gate or instance statement may list
//! several items apart by commas. A line ends at a line feed, a carriage
//! return or the two together.
//!
//! Attribute instances (IEEE Std 1364-2005, 3.8) may prefix a module,
//! an ANSI port declaration, a module item or a named or positional port
//! connection. Consecutive instances are allowed. Each `(* ... *)` contains
//! one or more comma-separated `name [= constant_expression]` entries.
//! Values may use integer and real literals, strings, names, operators, parentheses,
//! calls, selects, concatenations and replications. Names and values are
//! discarded without resolving names or evaluating expressions.
//!
//! An escaped identifier (IEEE Std 1364-2005, 3.7.1) is a
//! backslash, one or more characters that are not white space, and the
//! white space that ends it. The name is the characters between the two, so
//! `\a.n ` names `a.n`, and a dot or a bracket may be part of a name. A
//! reserved word after a backslash is a name, not the word. Yosys names the
//! nets and instances of a flattened hierarchy this way (`write_verilog`
//! after `flatten`), which is how a netlist with `a.b` in it is read.
//!
//! The reader keeps what equivalence checking needs: module, port, net and
//! instance names; the declared range of every bus, ascending or descending;
//! and, for every connection, the single bits it joins in source order. A
//! cell instance keeps its cell type and pin bindings unresolved, so that a
//! later stage can bind them to a library model. A pin may be left
//! unconnected, written `.p()`, and so may every pin of an instance, written
//! `()`; the reader keeps the pin without bits, and the model decides what
//! an unconnected pin means. A connection by position is kept in the order
//! of the instance, as the reader meets it before the module it names.
//!
//! A concurrent assertion in the body of a module, `[label :]
//! (assert | assume | cover) property (...);` (IEEE Std 1800-2017, 16.14),
//! names no net and joins no bit: the reader cuts the statement out of the
//! source, from its label or its keyword to the `;` that ends it, and keeps
//! it as text with its line ([`Module::assertions`]). Its parentheses must
//! balance and the `;` must follow the closing one, apart from comments;
//! an error says so at the line of the statement, or at what stands where
//! the `;` should. Nothing else in the parentheses is read here, so a
//! property may hold any character, and a statement outside the subset a
//! property checker reads is kept like any other: a comparison reads the
//! netlist, and [`formal_lec::sva`](crate::sva) alone reads the property.
//! A label is a name; an escaped one is kept with its backslash, for that
//! reader to refuse. A word that only SystemVerilog gives a meaning, such
//! as `assert`, still names a cell where an instance name follows it.
//!
//! The items `sequence name ... endsequence`, `property name ...
//! endproperty`, `default clocking [name] @(...); endclocking` and `default
//! disable iff ...;` of a module body (IEEE Std 1800-2017, 14.12, 16.8,
//! 16.12 and 16.15) are kept the same way, each as text with its line
//! ([`Module::declarations`]), from its first keyword to its end keyword (and
//! the `: name` after it) or, for `default disable iff`, to the first `;`
//! outside parentheses. `default clocking name;` is refused. `sequence`,
//! `property` and `clocking` are not reserved words of Verilog, so each may
//! still name a cell. Where `sequence a (b, c);` reads both as the header of a
//! declaration and as an instance of a cell `sequence` connected by
//! position, it is a declaration only when `endsequence` follows it before
//! any word that no declaration body holds, such as `wire`, `assert` or
//! `endmodule`, and likewise for `property`.
//!
//! An unlabelled `assert property (a);`, `assume` or `cover`, also reads as
//! an instance `property` of a cell, connected by position. It is an
//! assertion when the parentheses hold one term and its module holds one of
//! the declaration or default items below, anywhere in it; otherwise it is the
//! instance, as `a` then has to be a net.
//!
//! A design with more than one module has a hierarchy, and
//! [`Design::flattened`] expands it: every instance of a module of the
//! design is replaced by the contents of that module, with its nets and its
//! instances named by the path to them, joined with a dot, as Yosys names
//! them. The ports of the expanded module are joined to the bits the
//! instance connects, so a port connected to a part select or to a constant
//! reads that, and a port left unconnected keeps a net of its own. The
//! assertions and declarations take no part in the expansion, so a netlist reads the same
//! with and without them; `Design::flattened_with_assertions` keeps them
//! too, each with the path of its instance and an [`Expansion`] that gives
//! the signal of the flattened module for every bit of that module, as the
//! logic of the instance binds them.
//!
//! File-scope `bind` directives (IEEE Std 1800-2017, 23.11) name a module
//! or selected instance paths. SVA expansion attaches the checker as a
//! child at each target and resolves its named and wildcard connections
//! there. Equivalence checking expands only ordinary instances.
//!
//! Every bit of a module is one [`Bit`]. Bits are numbered per module: each
//! net takes the next bits in declaration order, from its left range bound
//! to its right, so a scalar is one bit and `wire [7:0] w` takes `w[7]`
//! first and `w[0]` last. A port of a plain port list may be declared in
//! two parts, its direction (`input a;`) and its net type (`wire a;`), in
//! either order and with the same range: the two name one net, which keeps
//! the bits of the first.
//!
//! The left side of a continuous assignment is a net, a bit or part select,
//! or a concatenation of these and of further concatenations, its first item
//! the most significant (IEEE Std 1364-2005, 6.1 and 5.1.14). No bit is
//! listed twice within one left side, and neither an expression nor a
//! replication stands there.
//!
//! On the right, a concatenation may stand wherever an operand may, so
//! `{a, b} & c` is read. Its items are expressions, nested concatenations and
//! conditionals included: `{a & b, ~c}`. Each item has its own width, the
//! width of the concatenation is their sum, leftmost most significant, and it
//! is unsigned: like a net, it is extended with zeros or cut by its context.
//! A replication `{N{item, item}}` repeats its whole group `N` times in
//! order, where `N` is a positive decimal number without a size or a base.
//!
//! The conditional `c ? t : e` binds below `|` and associates to the right
//! (IEEE Std 1364-2005, 5.1.2 and 5.1.13). Its condition has its own width
//! and is true when any of its bits is set. Its branches take the wider of
//! the context and their own widths.
//!
//! The connection of an instance pin is a list of signals, not an expression:
//! nets, selects, sized constants, concatenations and replications of these.
//! A replication cannot be connected to an output: of a module of the design
//! that is an error of [`Design::parse`], and of a library cell one that the
//! binding to the library reports.
//!
//! A continuous assignment is resolved bit by bit at the width of its
//! context: every operand is extended with zeros to the wider of the two
//! sides before an operator is applied to it, so `~a` drives ones into the
//! bits of a target that is wider than `a`, and the bits of the right side
//! above the target are cut.
//!
//! # Bounds
//!
//! A source is rejected, at its line and before anything of the rejected size
//! is allocated, when it passes one of these:
//!
//! * an attribute instance occupies at most 65,536 source bytes, including
//!   its delimiters, comments and white space. Nested attribute operands
//!   are limited to 256 levels;
//! * no concatenation or replication on the right side of an assignment or
//!   in a pin connection is wider than 2^20 bits, whatever reads it. A
//!   concatenation on the left of an assignment has no bound of its own: it
//!   names each declared bit at most once;
//! * one source expands to at most 2^22 = 4,194,304 units of work. A
//!   replication in a pin connection costs its width. An assignment with a
//!   conditional, a replication or a concatenation with an operator in an
//!   item costs its target width times an upper bound on the terms of one of
//!   its bits, where a condition of width `w` whose bits have `n` terms
//!   counts `w * (n + 1)`;
//! * concatenations nest at most 256 deep, and so do parentheses,
//!   conditionals and concatenations taken together;
//! * the Boolean function of one bit is at most 1024 operators deep. A chain
//!   of one operator, such as `a | b | c | d`, is balanced, so its depth
//!   grows with the logarithm of its length.
//!
//! A sized constant in binary, octal, decimal or hexadecimal, such as `1'b0`
//! or `4'ha`, may stand wherever a net is read: in an expression, at an input
//! of a gate, at a pin of a cell instance and in a concatenation there. A
//! connection holds it as [`Signal::Const`] bits. The size, the base and the
//! digits are three tokens: white space or a comment may stand between the
//! size and the base, and white space between the base and the digits, so
//! `1 'b 1` is `1'b1`. The value is read at the size of the constant, however
//! wide. A constant with an `x` or `z` bit, one without a size and one whose
//! value exceeds its size are rejected, as is a constant at an output of a
//! gate.
//!
//! Every reference in the module body is checked against the declarations
//! before a [`Design`] is returned: a net that is not declared, a bit or
//! slice outside its net's range, a slice that runs against the declared
//! direction, a select on a scalar, a duplicate net or pin, a net and an
//! instance that share a name, a reserved word used as a name, a driven
//! input and every construct outside the grammar above are reported at
//! their line, and nothing is returned. Concurrent assertions, declarations
//! and default items are the constructs whose inside is not read.
//!
//! ```
//! use formal_lec::frontend::verilog::{Connection, Design, Gate, Signal};
//!
//! let design = Design::parse(
//!     r#"module inv (input a, output y);
//!         wire n;
//!         not (n, a);
//!         buf (y, n);
//!     endmodule"#,
//! )
//! .unwrap();
//! let module = design.module("inv").unwrap();
//! assert_eq!(module.name(), "inv");
//! let [Connection::Gate { gate: Gate::Not, inputs, .. }, ..] = module.connections() else {
//!     panic!("the first connection is the inverter");
//! };
//! let a = module.net("a").unwrap().bits().next().unwrap();
//! assert_eq!(*inputs, [Signal::Net(a)]);
//! ```

mod attribute;
mod bind;
use bind::BindPlan;
pub(crate) use bind::{read_bind, Bind};

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range as Span;
use std::{fmt, mem};

/// One bit of one net of one module.
///
/// Bits are numbered within their module, so a `Bit` is only read back
/// through the [`Module`] it came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bit(u32);

impl Bit {
    /// The position of the bit in its module's numbering.
    pub const fn index(self) -> u32 {
        self.0
    }

    /// The bit at a position of a module's numbering; [`Module::location`]
    /// tells whether a module holds it.
    pub const fn from_index(index: u32) -> Self {
        Bit(index)
    }
}

/// What one bit of a connection is tied to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Signal {
    /// A bit of a constant, such as `1'b1`.
    Const(bool),
    /// A bit of a net.
    Net(Bit),
}

/// The declared index range of a bus: its left and right bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    msb: i32,
    lsb: i32,
}

impl Range {
    /// The left bound, the most significant end.
    pub fn msb(&self) -> i32 {
        self.msb
    }

    /// The right bound, the least significant end.
    pub fn lsb(&self) -> i32 {
        self.lsb
    }

    /// The number of bits from the left bound to the right bound.
    fn width(self) -> u64 {
        u64::from(self.msb.abs_diff(self.lsb)) + 1
    }

    /// How far `index` is from the left bound, or `None` outside the range.
    fn offset(self, index: i32) -> Option<u32> {
        let within = if self.msb >= self.lsb {
            self.lsb <= index && index <= self.msb
        } else {
            self.msb <= index && index <= self.lsb
        };
        within.then(|| index.abs_diff(self.msb))
    }

    /// The declared index `offset` bits from the left bound.
    fn index(self, offset: i64) -> Option<i32> {
        let step = if self.msb >= self.lsb { -1 } else { 1 };
        i32::try_from(i64::from(self.msb) + step * offset).ok()
    }
}

/// The direction of a port, from its `input` or `output` declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Input,
    Output,
}

/// A scalar net or a bus: a port, or an internal wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Net {
    name: String,
    direction: Option<Direction>,
    range: Option<Range>,
    first: u32,
}

impl Net {
    /// The name the declarations and connections use.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// `None` for a wire.
    pub fn direction(&self) -> Option<Direction> {
        self.direction
    }

    /// `None` for a scalar.
    pub fn range(&self) -> Option<Range> {
        self.range
    }

    /// One for a scalar, the range width for a bus.
    pub fn width(&self) -> usize {
        self.range.map_or(1, Range::width) as usize
    }

    /// The bit at the declared index `index` of a bus.
    pub fn bit(&self, index: i32) -> Option<Bit> {
        self.range?
            .offset(index)
            .map(|offset| Bit(self.first + offset))
    }

    /// The bits from the left range bound to the right bound; one for a
    /// scalar.
    pub fn bits(&self) -> impl Iterator<Item = Bit> + '_ {
        (self.first..self.first + self.width() as u32).map(Bit)
    }
}

/// A built-in Verilog gate primitive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    And,
    Or,
    Nand,
    Nor,
    Xor,
    Xnor,
    Not,
    Buf,
}

impl Gate {
    /// The keyword of the primitive, as written in a netlist.
    pub fn name(self) -> &'static str {
        match self {
            Gate::And => "and",
            Gate::Or => "or",
            Gate::Nand => "nand",
            Gate::Nor => "nor",
            Gate::Xor => "xor",
            Gate::Xnor => "xnor",
            Gate::Not => "not",
            Gate::Buf => "buf",
        }
    }

    /// The primitive named `keyword`.
    fn parse(keyword: &str) -> Option<Self> {
        Some(match keyword {
            "and" => Gate::And,
            "or" => Gate::Or,
            "nand" => Gate::Nand,
            "nor" => Gate::Nor,
            "xor" => Gate::Xor,
            "xnor" => Gate::Xnor,
            "not" => Gate::Not,
            "buf" => Gate::Buf,
            _ => return None,
        })
    }

    /// Whether the gate combines inputs: its first terminal is its output
    /// and the rest its inputs. `not` and `buf` instead drive every terminal
    /// but the last from the last one, their single input.
    fn combines_inputs(self) -> bool {
        !matches!(self, Gate::Not | Gate::Buf)
    }
}

/// A Boolean function of single bits: one bit of a continuous assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BitExpr {
    /// A bit of a constant, or a bit beyond the width of an operand, which
    /// a continuous assignment extends with zeros before it applies an
    /// operator.
    Const(bool),
    /// A bit of a net.
    Net(Bit),
    Not(Box<BitExpr>),
    And(Box<BitExpr>, Box<BitExpr>),
    Or(Box<BitExpr>, Box<BitExpr>),
    Xor(Box<BitExpr>, Box<BitExpr>),
    /// The second expression when the first, the select, is 1, and the third
    /// when it is 0: one bit of a conditional `?:`.
    Mux(Box<BitExpr>, Box<BitExpr>, Box<BitExpr>),
}

/// One bit of a continuous assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assignment {
    /// The bit being driven.
    pub target: Bit,
    /// The function driving it.
    pub source: BitExpr,
}

/// The connection of one named pin of a cell instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinConnection {
    /// The pin name of the cell.
    pub pin: String,
    /// The bits connected to the pin, from the most significant end, or
    /// none when the pin is left unconnected, written `.p()`. The direction
    /// of the pin is unknown here, so a constant on an output pin is for
    /// the library model to reject.
    pub bits: Vec<Signal>,
}

/// One statement in the body of a module that joins bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Connection {
    /// An instance of a built-in gate primitive, its terminals in source
    /// order.
    Gate {
        /// The instance name, when the instance has one.
        name: Option<String>,
        gate: Gate,
        /// The terminals the gate drives: the first terminal of a gate that
        /// combines its inputs, and every terminal but the last of a `not`
        /// or a `buf`, which drives one or more outputs alike.
        outputs: Vec<Bit>,
        /// The terminals the gate reads: one or more after the output, and
        /// the last terminal alone for a `not` or a `buf`.
        inputs: Vec<Signal>,
    },
    /// An instance of a named cell, its pins bound by name, each connected
    /// or left unconnected.
    Instance {
        name: String,
        /// The cell type, left for a library model to resolve.
        cell: String,
        /// The pin connections in source order. A pin that is not listed is
        /// unconnected.
        pins: Vec<PinConnection>,
    },
    /// An instance of a named cell, its ports bound by position (IEEE Std
    /// 1364-2005, 12.2.2): one entry per connection in source order, each
    /// with the bits it connects or `None` for an empty connection. Only a
    /// module of the design has its ports in a known order, so a later
    /// stage resolves the entries against the module it names, or reports
    /// an instance it cannot.
    Positional {
        name: String,
        /// The cell type, left for a later stage to resolve.
        cell: String,
        /// The connections in source order.
        ports: Vec<Option<Vec<Signal>>>,
    },
    /// A continuous assignment, one entry per driven bit from its most
    /// significant end.
    Assign { assignments: Vec<Assignment> },
}

/// An `assert property`, `assume property` or `cover property` statement
/// of the body of a module, kept as it was written (IEEE Std 1800-2017,
/// 16.14). The reader names no net of it: the statement is cut out of the
/// source between its label or keyword and its `;`, and
/// [`formal_lec::sva`](crate::sva) reads the text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assertion {
    /// The one-based line of the netlist the statement starts on.
    pub line: usize,
    /// The statement from its label or its keyword to its `;`, both included.
    pub text: String,
    /// The path of the instance whose module holds the statement, once the
    /// hierarchy is expanded and the statement is below the compared
    /// module: `None` in the module it was read in, and in the compared
    /// module itself.
    pub instance: Option<String>,
    /// The [`Expansion`] that binds the names of the statement to the
    /// flattened module, for a statement below the compared module, as an
    /// index into [`Module::expansions`]; `None` otherwise.
    pub expansion: Option<usize>,
}

/// A `sequence ... endsequence`, `property ... endproperty`, `default
/// clocking ... endclocking` or `default disable iff ...;` item of the body
/// of a module, kept as it was written (IEEE Std 1800-2017, 14.12, 16.8,
/// 16.12 and 16.15). As for an [`Assertion`], the reader names no net of it,
/// and [`formal_lec::sva`](crate::sva) reads the text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    /// The one-based line of the netlist the item starts on.
    pub line: usize,
    /// The item from its first keyword to its end, both included.
    pub text: String,
}

/// A module expanded under an instance of a flattened hierarchy, as its
/// assertions read it: the nets it declares, and for every bit of it the
/// signal the flattened module holds there, indexed by [`Bit::index`]. A
/// port joined to the instance's connection reads the bits or the constant
/// it is joined to, so `a[3]` of the module may be `w[7]` of the flattened
/// module, and an internal net its net under the path of the instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expansion {
    /// The nets of the module as it declares them, in declaration order.
    pub nets: Vec<Net>,
    /// The signal of each bit of the module in the flattened module.
    pub bits: Vec<Signal>,
    /// Whether the instance is in a bound checker.
    pub bound_checker: bool,
}

impl Expansion {
    /// The net the module declares with `name`.
    pub fn net(&self, name: &str) -> Option<&Net> {
        self.nets.iter().find(|net| net.name == name)
    }
}

/// One parsed module: its nets, its ports and its connections.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    name: String,
    nets: Vec<Net>,
    ports: Vec<u32>,
    connections: Vec<Connection>,
    bits: u32,
    /// The concurrent assertions of the body, in source order; of a
    /// flattened module, those of every instance below it too.
    assertions: Vec<Assertion>,
    /// The expansions its assertions below the compared module bind through.
    expansions: Vec<Expansion>,
    /// The declarations and defaults of the body, in source order; none in
    /// a flattened module.
    declarations: Vec<Declaration>,
    /// Of a module flattened with its assertions, the path and the module
    /// name of every instance, the compared module included, that holds an
    /// assertion or a declaration, in the order of the expansion.
    scopes: Vec<(String, String)>,
    replicated: Replicated,
}

impl Module {
    /// Whether the connection of `pin` of the instance `name` holds a
    /// replication, so the pin must not drive it.
    pub(crate) fn replicates(&self, name: &str, pin: &str) -> bool {
        !self.replicated.is_empty()
            && self
                .replicated
                .contains_key(&(name.to_owned(), PinKey::Named(pin.to_owned())))
    }

    /// The name in the module declaration.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Every net in declaration order: the ports of an ANSI header first,
    /// then each declaration of the body. A port declared in two parts
    /// stands where its first part does.
    pub fn nets(&self) -> &[Net] {
        &self.nets
    }

    /// The net declared with `name`.
    pub fn net(&self, name: &str) -> Option<&Net> {
        self.nets.iter().find(|net| net.name == name)
    }

    /// The ports in port-list order.
    pub fn ports(&self) -> impl Iterator<Item = &Net> {
        self.ports.iter().map(|&port| &self.nets[port as usize])
    }

    /// The input ports in port-list order.
    pub fn inputs(&self) -> impl Iterator<Item = &Net> {
        self.ports()
            .filter(|net| net.direction == Some(Direction::Input))
    }

    /// The output ports in port-list order.
    pub fn outputs(&self) -> impl Iterator<Item = &Net> {
        self.ports()
            .filter(|net| net.direction == Some(Direction::Output))
    }

    /// The connections in source order.
    pub fn connections(&self) -> &[Connection] {
        &self.connections
    }

    /// The number of bits the module declares.
    pub fn bit_count(&self) -> u32 {
        self.bits
    }

    /// The concurrent assertions of the module body, in source order; of
    /// a module expanded with them kept, those of every instance below it
    /// too, each under the path of its instance. A module expanded for a
    /// comparison, which reads no assertion, holds none.
    pub fn assertions(&self) -> &[Assertion] {
        &self.assertions
    }

    /// The expansions the assertions below the compared module bind
    /// through, in the order of the expansion.
    pub fn expansions(&self) -> &[Expansion] {
        &self.expansions
    }

    /// The `sequence`, `property`, `default clocking` and `default disable
    /// iff` items of the module body, in source order. They are scoped to
    /// this module, and a flattened module holds none.
    pub fn declarations(&self) -> &[Declaration] {
        &self.declarations
    }

    /// The instances of a module flattened with its assertions that hold an
    /// assertion or a declaration: the path, empty for the compared module,
    /// and the module name of each.
    pub(crate) fn scopes(&self) -> &[(String, String)] {
        &self.scopes
    }

    /// The net a bit belongs to and, for a bus, its declared index.
    pub fn location(&self, bit: Bit) -> Option<(&Net, Option<i32>)> {
        if bit.index() >= self.bits {
            return None;
        }
        let net = &self.nets[self.nets.partition_point(|net| net.first <= bit.index()) - 1];
        let index = net
            .range
            .and_then(|range| range.index(i64::from(bit.index() - net.first)));
        Some((net, index))
    }
}

/// A parsed Verilog source: its modules in source order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Design {
    modules: Vec<Module>,
    pub(crate) binds: Vec<Bind>,
}

impl Design {
    /// Reads every module of `source`. Each reference in a module body is
    /// resolved against that module's declarations, and the first construct
    /// outside the grammar, or the first malformed or unresolved reference,
    /// stops the read at its line.
    pub fn parse(text: &str) -> Result<Self, VerilogError> {
        let mut design = Self {
            modules: Vec::new(),
            binds: Vec::new(),
        };
        design.add_source(text)?;
        Ok(design)
    }

    /// Reads another compilation unit, preserving its source line numbers.
    /// References between modules are resolved across all units.
    pub fn add_source(&mut self, text: &str) -> Result<(), VerilogError> {
        let modules = self.modules.len();
        let binds = self.binds.len();
        let result = Parser::new(text.strip_prefix('\u{feff}').unwrap_or(text))?
            .design(self)
            .and_then(|()| self.check_replicated_outputs());
        if result.is_err() {
            self.modules.truncate(modules);
            self.binds.truncate(binds);
        }
        result
    }

    /// Whether SVA must elaborate any bind directives in this design.
    pub fn has_binds(&self) -> bool {
        !self.binds.is_empty()
    }

    pub(crate) fn bound_checker(&self, module: &Module) -> bool {
        self.binds.iter().any(|bind| bind.checker == module.name())
    }

    /// The modules in source order.
    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    /// The module declared with `name`.
    pub fn module(&self, name: &str) -> Option<&Module> {
        self.modules.iter().find(|module| module.name == name)
    }

    /// Reports a replication connected to an output of a module of the
    /// design, at the first such line.
    fn check_replicated_outputs(&self) -> Result<(), VerilogError> {
        let mut first: Option<VerilogError> = None;
        for module in &self.modules {
            if module.replicated.is_empty() {
                continue;
            }
            let cells: BTreeMap<&str, &Module> = module
                .connections
                .iter()
                .filter_map(|connection| match connection {
                    Connection::Instance { name, cell, .. }
                    | Connection::Positional { name, cell, .. } => {
                        Some((name.as_str(), self.module(cell)?))
                    }
                    _ => None,
                })
                .collect();
            for ((instance, pin), &line) in &module.replicated {
                let Some(cell) = cells.get(instance.as_str()) else {
                    continue;
                };
                let port = match pin {
                    PinKey::Named(pin) => cell.ports().find(|port| port.name() == pin),
                    PinKey::Position(position) => cell.ports().nth(*position),
                };
                let Some(port) = port.filter(|port| port.direction() == Some(Direction::Output))
                else {
                    continue;
                };
                if first.as_ref().is_none_or(|first| line < first.line) {
                    first = Some(error(
                        line,
                        format!(
                            "a replication cannot be connected to the output port `{}` of module `{}`",
                            port.name(),
                            cell.name()
                        ),
                    ));
                }
            }
        }
        first.map_or(Ok(()), Err)
    }

    /// The module `top` with every instance of a module of this design
    /// expanded into it, the one module a checker lowers.
    ///
    /// The nets of `top` come first with their bits unchanged, so a
    /// [`Bit`] of `top` is the same bit here. Each instance of a module of
    /// the design is replaced by the contents of that module, whatever a
    /// library cell of the same name computes: its nets and its instances
    /// are named by the path to them, joined with a dot, as `flatten` in
    /// Yosys names them, so an instance `r` of module `b` in an instance
    /// `a` of `top` is `a.r` once `b` is expanded into `a`, and `a` into
    /// `top`. Each port of an expanded module is joined to the bits the
    /// instance connects, most significant end first: a part select, a
    /// concatenation or a constant. A port that the instance leaves
    /// unconnected, or that it connects to something the port cannot take,
    /// keeps a net of its own under its path, so an input nothing drives
    /// reads as undriven. A connection by position is resolved against the
    /// port list of the module it names. An instance of a cell that is no
    /// module of the design is kept as it is, under its path.
    ///
    /// A module expanded within itself, a connection to a port the module
    /// lacks or wider than the port, an output tied to a constant, a name
    /// two nets or instances share once expanded (an escaped instance
    /// `\a.b ` beside an instance `b` in an instance `a`) and an expansion
    /// past a [`FlattenLimits`] bound are errors, and nothing is returned:
    /// all of them, or those found up to the bound. The names of gate primitives are not part of the rule:
    /// nothing reads them.
    ///
    /// The concurrent assertions of the modules take no part in the
    /// expansion: the module returned holds none, so a netlist reads the
    /// same with and without them. [`Design::flattened_with_assertions`]
    /// keeps them.
    ///
    /// A module named in `black_boxes` is not expanded: each of its
    /// instances is kept as an instance of that name, under its path, with
    /// its connections by name, like an instance of a library cell. A
    /// connection by position is resolved against the module's ports first,
    /// and a connection to a port the module lacks or of another width is
    /// an error as for an expanded module.
    pub(crate) fn flattened<'d>(
        &'d self,
        top: &'d Module,
        black_boxes: &[&str],
    ) -> Result<Module, Vec<FlattenError>> {
        self.flattened_within(
            top,
            FlattenLimits::default(),
            black_boxes,
            FlattenMode::Netlist,
        )
    }

    /// [`Design::flattened`] with bound checker modules attached and concurrent assertions kept: the
    /// assertions of `top` first, then those of every instance below it,
    /// once per instance, in the order of the expansion, each with the path
    /// of its instance and the [`Expansion`] its names bind through. They
    /// count against the `objects` bound, so a hierarchy whose assertions
    /// take the expansion past it is a [`FlattenErrorKind::Bound`] error
    /// here, and may well expand without them.
    pub(crate) fn flattened_with_assertions<'d>(
        &'d self,
        top: &'d Module,
    ) -> Result<Module, Vec<FlattenError>> {
        self.flattened_within(top, FlattenLimits::default(), &[], FlattenMode::Assertions)
    }

    /// The circuit for SVA checking and replay, including checker logic.
    pub(crate) fn flattened_for_sva<'d>(
        &'d self,
        top: &'d Module,
    ) -> Result<Module, Vec<FlattenError>> {
        self.flattened_within(top, FlattenLimits::default(), &[], FlattenMode::Checkers)
    }

    /// Expands this hierarchy under the bounds of the requested mode.
    fn flattened_within<'d>(
        &'d self,
        top: &'d Module,
        limits: FlattenLimits,
        black_boxes: &[&str],
        mode: FlattenMode,
    ) -> Result<Module, Vec<FlattenError>> {
        let identity: Vec<Signal> = (0..top.bit_count())
            .map(|index| Signal::Net(Bit(index)))
            .collect();
        let mut flattener = Flattener::new(
            self,
            top,
            limits,
            black_boxes,
            matches!(mode, FlattenMode::Assertions),
        );
        if !matches!(mode, FlattenMode::Netlist) {
            flattener.bind_plan = BindPlan::new(self, top);
        }
        flattener.expand(top, "", &identity, None);
        flattener.finish_binds();
        match flattener.errors.is_empty() {
            true => Ok(Module {
                name: top.name().to_owned(),
                nets: flattener.nets,
                ports: top.ports.clone(),
                connections: flattener.connections,
                bits: flattener.bits,
                assertions: flattener.assertions,
                expansions: flattener.expansions,
                declarations: Vec::new(),
                scopes: flattener.scopes,
                replicated: flattener.replicated,
            }),
            false => Err(flattener.errors),
        }
    }
}

/// The most bits a flattened module may declare. Expanding a hierarchy can
/// grow with its depth, each level instantiating the next twice, so the
/// expansion stops at this size with a [`FlattenErrorKind::Bound`] error.
pub(crate) const MAX_FLAT_BITS: u32 = 1 << 22;

/// The most objects the expanded modules may add: instances, connections,
/// pins, the terms of assigned expressions and nets. A hierarchy of
/// connected ports grows without declaring a new bit.
const MAX_FLAT_OBJECTS: u64 = 1 << 22;

/// The most bits of the modules being expanded together: the compared
/// module aside, one instance a level, each with a map from its bits to the
/// flattened ones. A bit a port joins is no new bit of the flattened module
/// but takes room in the map.
const MAX_MAPPED_BITS: u64 = 1 << 22;

/// The most levels of module instances below the compared module. The
/// expansion recurses once per level, and each level lengthens every path.
const MAX_FLAT_DEPTH: usize = 256;

enum FlattenMode {
    Netlist,
    Checkers,
    Assertions,
}

/// The bounds of one expansion.
#[derive(Clone, Copy, Debug)]
struct FlattenLimits {
    bits: u32,
    objects: u64,
    mapped: u64,
    depth: usize,
}

impl Default for FlattenLimits {
    fn default() -> Self {
        Self {
            bits: MAX_FLAT_BITS,
            objects: MAX_FLAT_OBJECTS,
            mapped: MAX_MAPPED_BITS,
            depth: MAX_FLAT_DEPTH,
        }
    }
}

/// Why [`Design::flattened`] cannot expand a design into one module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FlattenErrorKind {
    /// A module instantiated within itself.
    Recursive,
    /// A connection to a port the module lacks, or more connections by
    /// position than the module has ports.
    UnknownPort,
    /// A connection wider or narrower than the port of the module.
    Width,
    /// Two nets or instances with one name once expanded.
    Ambiguous,
    /// An expansion past a [`FlattenLimits`] bound: its bits, the objects
    /// it adds, the bits of the modules expanded together or the depth of
    /// its hierarchy.
    Bound,
    /// An output port connected to a constant.
    ConstantOutput,
    /// An unresolved bind target or checker module.
    BindTarget,
    /// An invalid actual for a checker port.
    BindConnection,
}

/// One reason a design cannot be flattened, with what it is about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FlattenError {
    pub(crate) kind: FlattenErrorKind,
    /// The instance path, or the name that two nets or instances share.
    pub(crate) name: String,
    pub(crate) detail: String,
}

/// The number of terms of an expression.
fn terms(expr: &BitExpr) -> usize {
    match expr {
        BitExpr::Const(_) | BitExpr::Net(_) => 1,
        BitExpr::Not(operand) => 1 + terms(operand),
        BitExpr::And(lhs, rhs) | BitExpr::Or(lhs, rhs) | BitExpr::Xor(lhs, rhs) => {
            1 + terms(lhs) + terms(rhs)
        }
        BitExpr::Mux(select, then, otherwise) => 1 + terms(select) + terms(then) + terms(otherwise),
    }
}

/// The pin connections of an instance as the reader kept them.
enum Pins<'p> {
    Named(&'p [PinConnection]),
    Positional(&'p [Option<Vec<Signal>>]),
    Bound(&'p Bind, &'p Module),
}

/// Assembles the flattened module of a design: the nets and connections
/// expanded so far, the names they took, and the errors found.
struct Flattener<'d> {
    design: &'d Design,
    /// The modules whose instances are kept, not expanded.
    black_boxes: &'d [&'d str],
    nets: Vec<Net>,
    connections: Vec<Connection>,
    /// The replicated pins of the library cells kept, under their paths.
    replicated: Replicated,
    bits: u32,
    /// What each name of the flattened module stands for, for the error of
    /// a name that two nets or instances share.
    names: BTreeMap<String, String>,
    /// The modules being expanded, the compared module first.
    stack: Vec<&'d str>,
    errors: Vec<FlattenError>,
    limits: FlattenLimits,
    /// The objects the expanded modules have added.
    objects: u64,
    /// The bits of the modules being expanded, the compared module aside.
    mapped: u64,
    /// Whether a bound was reported, after which the expansion stops: one
    /// error says it.
    exhausted: bool,
    /// Whether the assertions of the modules are kept.
    keeps_assertions: bool,
    bind_plan: BindPlan<'d>,
    instance_path: Vec<&'d str>,
    in_checker: bool,
    /// The assertions kept so far.
    assertions: Vec<Assertion>,
    /// An expansion per instance kept so far, in the order of the expansion.
    expansions: Vec<Expansion>,
    /// The scopes met so far, as [`Module::scopes`] gives them.
    scopes: Vec<(String, String)>,
}

/// The path of `name` below `path`: the two joined with a dot, or `name`
/// alone at the compared module.
fn under(path: &str, name: &str) -> String {
    if path.is_empty() {
        name.to_owned()
    } else {
        format!("{path}.{name}")
    }
}

impl<'d> Flattener<'d> {
    fn new(
        design: &'d Design,
        top: &'d Module,
        limits: FlattenLimits,
        black_boxes: &'d [&'d str],
        keeps_assertions: bool,
    ) -> Self {
        // The reader already gives the nets and instances of a module one
        // name space, so the names of the compared module are taken.
        let mut names = BTreeMap::new();
        for net in top.nets() {
            names.insert(net.name().to_owned(), format!("the net `{}`", net.name()));
        }
        for connection in top.connections() {
            let name = match connection {
                Connection::Instance { name, .. } | Connection::Positional { name, .. } => name,
                _ => continue,
            };
            names.insert(name.clone(), format!("the instance `{name}`"));
        }
        Self {
            design,
            black_boxes,
            nets: top.nets.to_vec(),
            connections: Vec::new(),
            replicated: Replicated::new(),
            bits: top.bits,
            names,
            stack: vec![top.name()],
            errors: Vec::new(),
            limits,
            objects: 0,
            mapped: 0,
            exhausted: false,
            keeps_assertions,
            bind_plan: BindPlan::default(),
            instance_path: Vec::new(),
            in_checker: false,
            assertions: Vec::new(),
            expansions: Vec::new(),
            scopes: Vec::new(),
        }
    }

    fn error(&mut self, kind: FlattenErrorKind, name: impl Into<String>, detail: String) {
        self.errors.push(FlattenError {
            kind,
            name: name.into(),
            detail,
        });
    }

    /// Reports that the expansion passed a bound, and stops it.
    fn exhaust(&mut self, instance: &str, detail: String) {
        self.exhausted = true;
        self.error(FlattenErrorKind::Bound, instance, detail);
    }

    /// Counts `cost` objects added by the expansion of `instance`, and
    /// tells whether the expansion may go on. The connections of the
    /// compared module, whose path is empty, are the source's own and are
    /// not counted.
    fn charge(&mut self, instance: &str, cost: usize) -> bool {
        if !instance.is_empty() {
            self.objects = self.objects.saturating_add(cost as u64);
            if self.objects > self.limits.objects && !self.exhausted {
                let limit = self.limits.objects;
                self.exhaust(
                    instance,
                    format!("expanding it adds more than {limit} objects to the flattened module"),
                );
            }
        }
        !self.exhausted
    }

    /// Takes the name of a net or instance of the flattened module for
    /// `what`, or reports that something else has it.
    fn claim(&mut self, name: &str, what: impl Into<String>) {
        let what = what.into();
        match self.names.get(name) {
            None => {
                self.names.insert(name.to_owned(), what);
            }
            Some(other) => self.error(
                FlattenErrorKind::Ambiguous,
                name,
                format!("{what} and {other} are both named `{name}` once expanded"),
            ),
        }
    }

    /// Copies the connections of `module` into the flattened module under
    /// `path`, each bit of the module read through `map`: a [`Signal::Net`]
    /// of the flattened module for a net the module keeps, or the bit or
    /// constant an instance joins to a port of the module. An instance of a
    /// module of the design is expanded in place. The assertions of the
    /// module are kept under `path` when they are kept at all, each bound
    /// through `expansion` when it stands below the compared module.
    fn expand(&mut self, module: &'d Module, path: &str, map: &[Signal], expansion: Option<usize>) {
        if self.keeps_assertions {
            let items = module.assertions().len() + module.declarations().len();
            if !self.charge(path, items) {
                return;
            }
            if items > 0 {
                self.scopes
                    .push((path.to_owned(), module.name().to_owned()));
            }
            for assertion in module.assertions() {
                self.assertions.push(Assertion {
                    line: assertion.line,
                    text: assertion.text.clone(),
                    instance: (!path.is_empty()).then(|| path.to_owned()),
                    expansion,
                });
            }
        }
        for connection in module.connections() {
            let cost = match connection {
                Connection::Gate {
                    outputs, inputs, ..
                } => 1 + outputs.len() + inputs.len(),
                Connection::Assign { assignments } => assignments
                    .iter()
                    .map(|assignment| 1 + terms(&assignment.source))
                    .sum(),
                Connection::Instance { pins, .. } => {
                    1 + pins.iter().map(|pin| 1 + pin.bits.len()).sum::<usize>()
                }
                Connection::Positional { ports, .. } => {
                    1 + ports
                        .iter()
                        .map(|port| 1 + port.as_ref().map_or(0, Vec::len))
                        .sum::<usize>()
                }
            };
            if !self.charge(path, cost) {
                return;
            }
            match connection {
                Connection::Gate {
                    name,
                    gate,
                    outputs,
                    inputs,
                } => {
                    self.connections.push(Connection::Gate {
                        name: name.clone(),
                        gate: *gate,
                        outputs: outputs.iter().map(|&bit| self.bit(bit, map)).collect(),
                        inputs: inputs
                            .iter()
                            .map(|&signal| Self::signal(signal, map))
                            .collect(),
                    });
                }
                Connection::Assign { assignments } => {
                    self.connections.push(Connection::Assign {
                        assignments: assignments
                            .iter()
                            .map(|assignment| Assignment {
                                target: self.bit(assignment.target, map),
                                source: self.expr(&assignment.source, map),
                            })
                            .collect(),
                    });
                }
                Connection::Instance { name, cell, pins } => {
                    if self.design.module(cell).is_none() {
                        for pin in pins {
                            if module.replicates(name, &pin.pin) {
                                let key = PinKey::Named(pin.pin.clone());
                                self.replicated.insert((under(path, name), key), 0);
                            }
                        }
                    }
                    self.instance(path, map, name, cell, Pins::Named(pins));
                }
                Connection::Positional { name, cell, ports } => {
                    self.instance(path, map, name, cell, Pins::Positional(ports));
                }
            }
        }
        self.expand_binds(module, path, map);
    }

    /// The bit of the flattened module that `map` gives a driven bit of an
    /// expanded module. Only a port joined to a constant maps to one, and
    /// an output joined to a constant is reported and keeps a net, so a
    /// driver never meets a constant.
    fn bit(&self, bit: Bit, map: &[Signal]) -> Bit {
        match map[bit.index() as usize] {
            Signal::Net(bit) => bit,
            Signal::Const(_) => unreachable!("a driver of a module targets a net"),
        }
    }

    /// `map` applied to a connection bit of an expanded module.
    fn signal(signal: Signal, map: &[Signal]) -> Signal {
        match signal {
            Signal::Const(value) => Signal::Const(value),
            Signal::Net(bit) => map[bit.index() as usize],
        }
    }

    fn expr(&self, expr: &BitExpr, map: &[Signal]) -> BitExpr {
        match expr {
            BitExpr::Const(value) => BitExpr::Const(*value),
            BitExpr::Net(bit) => match map[bit.index() as usize] {
                Signal::Const(value) => BitExpr::Const(value),
                Signal::Net(bit) => BitExpr::Net(bit),
            },
            BitExpr::Not(operand) => BitExpr::Not(Box::new(self.expr(operand, map))),
            BitExpr::And(lhs, rhs) => {
                BitExpr::And(Box::new(self.expr(lhs, map)), Box::new(self.expr(rhs, map)))
            }
            BitExpr::Or(lhs, rhs) => {
                BitExpr::Or(Box::new(self.expr(lhs, map)), Box::new(self.expr(rhs, map)))
            }
            BitExpr::Xor(lhs, rhs) => {
                BitExpr::Xor(Box::new(self.expr(lhs, map)), Box::new(self.expr(rhs, map)))
            }
            BitExpr::Mux(select, then, otherwise) => BitExpr::Mux(
                Box::new(self.expr(select, map)),
                Box::new(self.expr(then, map)),
                Box::new(self.expr(otherwise, map)),
            ),
        }
    }

    /// Copies or expands the instance `name` of `cell` in the module at
    /// `path`, its connections read through `map`.
    fn instance(&mut self, path: &str, map: &[Signal], name: &'d str, cell: &str, pins: Pins<'_>) {
        let full = under(path, name);
        // The compared module's own names are the reader's, already apart.
        if !path.is_empty() || matches!(pins, Pins::Bound(..)) {
            let what = match self.design.module(cell) {
                Some(module) => format!("the instance `{full}` of module `{}`", module.name()),
                None => format!("the instance `{full}` of cell `{cell}`"),
            };
            self.claim(&full, what);
        }
        let Some(module) = self.design.module(cell) else {
            // A library cell, or a cell the library lacks: kept under its
            // path for the binding to resolve.
            self.connections.push(match pins {
                Pins::Bound(bind, _) => {
                    self.error(
                        FlattenErrorKind::BindTarget,
                        full,
                        format!("line {}: unknown checker module `{cell}`", bind.line),
                    );
                    return;
                }
                Pins::Named(pins) => Connection::Instance {
                    name: full,
                    cell: cell.to_owned(),
                    pins: pins
                        .iter()
                        .map(|pin| PinConnection {
                            pin: pin.pin.clone(),
                            bits: pin.bits.iter().map(|&bit| Self::signal(bit, map)).collect(),
                        })
                        .collect(),
                },
                Pins::Positional(ports) => Connection::Positional {
                    name: full,
                    cell: cell.to_owned(),
                    ports: ports
                        .iter()
                        .map(|port| {
                            port.as_ref().map(|bits| {
                                bits.iter().map(|&bit| Self::signal(bit, map)).collect()
                            })
                        })
                        .collect(),
                },
            });
            return;
        };
        if self.black_boxes.contains(&cell) {
            // A black box: kept as an instance of the module's name, its
            // connections by name against the module's ports.
            let ports = self.ports(module, &full, map, pins);
            let pins = module
                .ports()
                .zip(ports)
                .filter_map(|(port, bits)| {
                    bits.map(|bits| PinConnection {
                        pin: port.name().to_owned(),
                        bits,
                    })
                })
                .collect();
            self.connections.push(Connection::Instance {
                name: full,
                cell: cell.to_owned(),
                pins,
            });
            return;
        }
        if self.stack.contains(&module.name()) {
            self.error(
                FlattenErrorKind::Recursive,
                full,
                format!("module `{cell}` is instantiated within itself"),
            );
            return;
        }
        // The stack holds the compared module and one module a level.
        let depth = self.limits.depth;
        if self.stack.len() > depth {
            self.exhaust(
                &full,
                format!("it is more than {depth} levels of instances below the compared module"),
            );
            return;
        }
        // An instance costs its ports, connected or not.
        if !self.charge(&full, 1 + module.ports.len()) {
            return;
        }
        // The connections of the ports and the map of the bits each take
        // room for every bit of the module, joined or not.
        let size = u64::from(module.bit_count());
        if self.mapped + size > self.limits.mapped {
            let limit = self.limits.mapped;
            self.exhaust(
                &full,
                format!("the modules expanded together hold more than {limit} bits"),
            );
            return;
        }
        let was_in_checker = self.in_checker;
        let bound = matches!(pins, Pins::Bound(..));
        let ports = self.ports(module, &full, map, pins);
        if self.exhausted {
            return;
        }
        let mut joined: Vec<bool> = vec![false; module.nets().len()];
        for (index, bits) in ports.iter().enumerate() {
            if bits.is_some() {
                joined[module.ports[index] as usize] = true;
            }
        }
        // The nets no port joins are new bits. They are counted before
        // anything the size of the module is allocated.
        let added = module
            .nets()
            .iter()
            .zip(&joined)
            .filter(|(_, joined)| !**joined)
            .map(|(net, _)| net.width() as u64)
            .sum::<u64>();
        if u64::from(self.bits) + added > u64::from(self.limits.bits) {
            let limit = self.limits.bits;
            self.exhaust(
                &full,
                format!("expanding it takes the flattened module past {limit} bits"),
            );
            return;
        }
        // A bit of the module as the flattened module holds it: the bits a
        // port is joined to, or a new net under the path of the instance.
        let mut inner = vec![Signal::Const(false); module.bit_count() as usize];
        for (index, bits) in ports.iter().enumerate() {
            let Some(bits) = bits else {
                continue;
            };
            let net = &module.nets()[module.ports[index] as usize];
            // A joined port adds no net, and its path is still its name.
            let name = under(&full, net.name());
            let what = format!("the port `{name}` of instance `{full}`");
            // The same port already claimed means that two instances share
            // this path, which is reported for the instances.
            if self.names.get(&name) != Some(&what) {
                self.claim(&name, what);
            }
            for (bit, signal) in net.bits().zip(bits) {
                inner[bit.index() as usize] = *signal;
            }
        }
        for (net, joined) in module.nets().iter().zip(&joined) {
            if *joined {
                continue;
            }
            let width = u32::try_from(net.width()).expect("a net width fits in u32");
            if !self.charge(&full, 1) {
                return;
            }
            let name = under(&full, net.name());
            self.claim(&name, format!("the net `{name}` of instance `{full}`"));
            let first = self.bits;
            self.bits += width;
            // A port of the expanded module is a wire of the flattened one.
            self.nets.push(Net {
                name,
                direction: None,
                range: net.range,
                first,
            });
            for (offset, bit) in net.bits().enumerate() {
                inner[bit.index() as usize] = Signal::Net(Bit(first + offset as u32));
            }
        }
        // Only the map is needed below.
        drop(ports);
        // The module's assertions, when kept, read its bits through the map.
        let expansion = if self.keeps_assertions && !module.assertions().is_empty() {
            if !self.charge(&full, module.nets().len() + inner.len()) {
                return;
            }
            self.expansions.push(Expansion {
                nets: module.nets().to_vec(),
                bits: inner.clone(),
                bound_checker: was_in_checker || bound,
            });
            Some(self.expansions.len() - 1)
        } else {
            None
        };
        self.stack.push(module.name());
        self.mapped += size;
        self.in_checker |= bound;
        self.instance_path.push(name);
        self.expand(module, &full, &inner, expansion);
        self.instance_path.pop();
        self.in_checker = was_in_checker;
        self.mapped -= size;
        self.stack.pop();
    }

    /// The bits each port of `module` is connected to on the instance
    /// `instance`, in port-list order and most significant end first, or
    /// `None` for a port left unconnected or connected in a way reported.
    /// The connections are read through `map`, the map of the module the
    /// instance stands in, so that a nested instance joins its ports to the
    /// bits of the flattened module.
    fn ports(
        &mut self,
        module: &Module,
        instance: &str,
        map: &[Signal],
        pins: Pins<'_>,
    ) -> Vec<Option<Vec<Signal>>> {
        let joined = |bits: &[Signal]| bits.iter().map(|&bit| Self::signal(bit, map)).collect();
        let mut ports: Vec<Option<Vec<Signal>>> = match pins {
            Pins::Bound(bind, target) => {
                return self.bound_ports(module, instance, map, bind, target)
            }
            Pins::Named(pins) => {
                for pin in pins {
                    if module
                        .net(&pin.pin)
                        .is_none_or(|net| net.direction().is_none())
                    {
                        self.error(
                            FlattenErrorKind::UnknownPort,
                            instance,
                            format!("module `{}` has no port `{}`", module.name(), pin.pin),
                        );
                    }
                }
                module
                    .ports()
                    .map(|port| {
                        pins.iter()
                            .find(|pin| pin.pin == port.name())
                            .filter(|pin| !pin.bits.is_empty())
                            .map(|pin| joined(&pin.bits))
                    })
                    .collect()
            }
            Pins::Positional(connections) => {
                let count = module.ports().count();
                if connections.len() > count {
                    self.error(
                        FlattenErrorKind::UnknownPort,
                        instance,
                        format!(
                            "module `{}` has {count} ports and the instance has {} connections by position",
                            module.name(),
                            connections.len()
                        ),
                    );
                }
                module
                    .ports()
                    .enumerate()
                    .map(|(index, _)| {
                        connections
                            .get(index)
                            .and_then(Option::as_ref)
                            .map(|bits| joined(bits))
                    })
                    .collect()
            }
        };
        for (index, port) in module.ports().enumerate() {
            let Some(bits) = ports[index].as_ref() else {
                continue;
            };
            // A connection the port cannot take is reported, and the port
            // is left unconnected.
            let problem = if bits.len() != port.width() {
                Some((
                    FlattenErrorKind::Width,
                    format!(
                        "port `{}` of module `{}` is {} bits wide and its connection holds {}",
                        port.name(),
                        module.name(),
                        port.width(),
                        bits.len()
                    ),
                ))
            } else if port.direction() == Some(Direction::Output)
                && bits.iter().any(|bit| matches!(bit, Signal::Const(_)))
            {
                Some((
                    FlattenErrorKind::ConstantOutput,
                    format!(
                        "the output port `{}` of module `{}` is connected to a constant, and a constant cannot be driven",
                        port.name(),
                        module.name()
                    ),
                ))
            } else {
                None
            };
            if let Some((kind, detail)) = problem {
                self.error(kind, instance, detail);
                ports[index] = None;
            }
        }
        ports
    }
}

/// A syntax or reference error at one line of a Verilog source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerilogError {
    /// The one-based source line the diagnostic refers to.
    pub line: usize,
    pub message: String,
}

impl fmt::Display for VerilogError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Verilog line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for VerilogError {}

/// The widest bus a module may declare.
const MAX_NET_WIDTH: u64 = 1 << 20;

/// The deepest a concatenation may nest. Each level is a level of recursion
/// in the parser, so an unbounded depth would let a source overflow the
/// stack.
const MAX_CONCAT_DEPTH: usize = 256;

/// The deepest parentheses, conditionals and concatenations may nest taken
/// together. Each level is several frames of recursion in the parser.
const MAX_EXPR_NESTING: usize = 256;

/// The most operators on a path through the function of one bit. The function
/// is a tree that is built, copied, evaluated and dropped by recursion.
const MAX_EXPR_HEIGHT: usize = 1024;

/// The widest concatenation or replication.
const MAX_EXPR_WIDTH: usize = MAX_NET_WIDTH as usize;

/// The most one source expands to, as the module documentation counts it.
const MAX_EXPANSION: u64 = 1 << 22;

/// Switch-level primitives, which have no Boolean function.
const UNSUPPORTED_GATES: &[&str] = &[
    "bufif0", "bufif1", "notif0", "notif1", "nmos", "pmos", "cmos", "rnmos", "rpmos", "rcmos",
    "tran", "tranif0", "tranif1", "rtran", "rtranif0", "rtranif1", "pullup", "pulldown",
];

/// Keywords of procedural, variable and other constructs that a structural
/// netlist does not hold.
const BEHAVIORAL: &[&str] = &[
    "always",
    "always_comb",
    "always_ff",
    "always_latch",
    "initial",
    "final",
    "reg",
    "logic",
    "integer",
    "real",
    "realtime",
    "time",
    "event",
    "genvar",
    "parameter",
    "localparam",
    "defparam",
    "function",
    "endfunction",
    "task",
    "endtask",
    "generate",
    "endgenerate",
    "specify",
    "endspecify",
    "begin",
    "end",
    "if",
    "else",
    "case",
    "casex",
    "casez",
    "endcase",
    "for",
    "while",
    "repeat",
    "forever",
    "signed",
    "unsigned",
    "bit",
    "byte",
    "int",
    "shortint",
    "longint",
    "var",
    "supply0",
    "supply1",
    "tri",
    "tri0",
    "tri1",
    "triand",
    "trior",
    "trireg",
    "wand",
    "wor",
    "uwire",
    "interconnect",
    "primitive",
    "endprimitive",
    "table",
    "endtable",
    "config",
    "endconfig",
];

/// Whether `word` is a reserved word of the language (IEEE Std 1364-2005,
/// Annex B), which names no module, port, net, instance, pin or cell type.
fn is_reserved(word: &str) -> bool {
    matches!(
        word,
        "always"
            | "and"
            | "assign"
            | "automatic"
            | "begin"
            | "buf"
            | "bufif0"
            | "bufif1"
            | "case"
            | "casex"
            | "casez"
            | "cell"
            | "cmos"
            | "config"
            | "deassign"
            | "default"
            | "defparam"
            | "design"
            | "disable"
            | "edge"
            | "else"
            | "end"
            | "endcase"
            | "endconfig"
            | "endfunction"
            | "endgenerate"
            | "endmodule"
            | "endprimitive"
            | "endspecify"
            | "endtable"
            | "endtask"
            | "event"
            | "for"
            | "force"
            | "forever"
            | "fork"
            | "function"
            | "generate"
            | "genvar"
            | "highz0"
            | "highz1"
            | "if"
            | "ifnone"
            | "incdir"
            | "include"
            | "initial"
            | "inout"
            | "input"
            | "instance"
            | "integer"
            | "join"
            | "large"
            | "liblist"
            | "library"
            | "localparam"
            | "macromodule"
            | "medium"
            | "module"
            | "nand"
            | "negedge"
            | "nmos"
            | "nor"
            | "noshowcancelled"
            | "not"
            | "notif0"
            | "notif1"
            | "or"
            | "output"
            | "parameter"
            | "pmos"
            | "posedge"
            | "primitive"
            | "pull0"
            | "pull1"
            | "pulldown"
            | "pullup"
            | "pulsestyle_ondetect"
            | "pulsestyle_onevent"
            | "rcmos"
            | "real"
            | "realtime"
            | "reg"
            | "release"
            | "repeat"
            | "rnmos"
            | "rpmos"
            | "rtran"
            | "rtranif0"
            | "rtranif1"
            | "scalared"
            | "showcancelled"
            | "signed"
            | "small"
            | "specify"
            | "specparam"
            | "strong0"
            | "strong1"
            | "supply0"
            | "supply1"
            | "table"
            | "task"
            | "time"
            | "tran"
            | "tranif0"
            | "tranif1"
            | "tri"
            | "tri0"
            | "tri1"
            | "triand"
            | "trior"
            | "trireg"
            | "unsigned"
            | "use"
            | "uwire"
            | "vectored"
            | "wait"
            | "wand"
            | "weak0"
            | "weak1"
            | "while"
            | "wire"
            | "wor"
            | "xnor"
            | "xor"
    )
}

/// The operators of an expression (IEEE Std 1364-2005, 5.1) and the `=` of
/// an assignment, the longer ones first: the scanner takes the longest
/// operator that starts at a position and stops there, so `=~` is `=` and
/// `~`, and `&~` is `&` and `~`.
const OPERATORS: &[&str] = &[
    "===", "!==", "<<<", ">>>", "==", "!=", "&&", "||", "**", "<=", ">=", "<<", ">>", "^~", "~^",
    "~&", "~|", "~", "!", "&", "|", "^", "=", "<", ">", "+", "-", "*", "/", "%", "?",
];

/// What a replication count must be.
const COUNT: &str = "a replication count is a positive decimal number without a size or a base";

/// Reports a concatenation or replication of more than [`MAX_EXPR_WIDTH`]
/// bits.
fn check_width(line: usize, width: usize) -> Result<(), VerilogError> {
    if width > MAX_EXPR_WIDTH {
        return Err(error(
            line,
            format!("a concatenation or replication is wider than {MAX_EXPR_WIDTH} bits"),
        ));
    }
    Ok(())
}

/// The width of `count` copies of `group` bits.
fn replicated_width(line: usize, count: u64, group: usize) -> Result<usize, VerilogError> {
    let width = usize::try_from(count)
        .ok()
        .and_then(|count| count.checked_mul(group))
        .unwrap_or(usize::MAX);
    check_width(line, width).map(|()| width)
}

fn error(line: usize, message: impl Into<String>) -> VerilogError {
    VerilogError {
        line,
        message: message.into(),
    }
}

/// The bits a reference to `net` selects, or `None` when it selects none:
/// a select on a scalar, an index outside the declared range, or a slice
/// that runs against the declared direction.
///
/// The selected bits are consecutive, so they are returned as the positions
/// of the first and past the last, which takes no storage a bit.
fn select(net: &Net, left: i32, right: Option<i32>) -> Option<Span<u32>> {
    let range = net.range()?;
    let base = range.offset(left)?;
    let count = match right {
        None => 1,
        Some(right) => {
            range.offset(right)?;
            if left != right && (left > right) != (range.msb() >= range.lsb()) {
                return None;
            }
            u64::from(left.abs_diff(right)) + 1
        }
    };
    let first = net.first + base;
    Some(first..first + count as u32)
}

/// Why a reference to `net` selecting `left`, or `[left:right]`, selects
/// no bit.
fn select_error(net: &Net, left: i32, right: Option<i32>) -> String {
    let name = net.name();
    let Some(range) = net.range() else {
        return match right {
            Some(_) => format!("`{name}` is a scalar and has no slice"),
            None => format!("`{name}` is a scalar and has no bit {left}"),
        };
    };
    let declared = format!("[{}:{}]", range.msb(), range.lsb());
    match right {
        None => format!("bit {left} of `{name}` is outside {declared}"),
        Some(right) if range.offset(left).is_some() && range.offset(right).is_some() => {
            format!(
                "the slice [{left}:{right}] of `{name}` runs against its declared range {declared}"
            )
        }
        Some(right) => format!("the slice [{left}:{right}] of `{name}` is outside {declared}"),
    }
}

/// The bits of a sized constant such as `1'b0` or `4'ha`, from the most
/// significant end (IEEE Std 1364-2005, 3.5.1), or why it cannot be tied to
/// a net: every bit of a constant here is 0 or 1, and its value fits its
/// size.
///
/// `size` is the size as written. `based` is the rest as [`Lexer::based`]
/// reads it: the apostrophe, the base letter, and the digits after any white
/// space. A diagnostic spells the constant without that white space.
pub(crate) fn constant_bits(size: &str, based: &str) -> Result<Vec<bool>, String> {
    let (base, digits) = based.split_at(2);
    let digits = digits.trim_start_matches(|space: char| space.is_ascii_whitespace());
    let text = format!("{size}{base}{digits}");
    let malformed = || format!("the constant {text} is malformed");
    let size = size
        .replace('_', "")
        .parse::<u64>()
        .ok()
        .filter(|size| (1..=MAX_NET_WIDTH).contains(size))
        .ok_or_else(|| {
            format!("the size of the constant {text} is not between 1 and {MAX_NET_WIDTH}")
        })? as usize;
    let radix = base_radix(base.as_bytes()[1]).ok_or_else(malformed)?;
    if digits.contains(['x', 'X', 'z', 'Z', '?']) {
        return Err(format!(
            "the constant {text} has an unknown or high-impedance bit"
        ));
    }
    if digits.is_empty() || digits.starts_with('_') {
        return Err(malformed());
    }
    let digits = digits.chars().filter(|&digit| digit != '_');
    let too_large = || format!("the constant {text} does not fit its size");
    // Least significant first, until the value is checked against the size.
    let mut bits = Vec::new();
    if radix == 10 {
        let digits: String = digits.collect();
        if !digits.bytes().all(|digit| digit.is_ascii_digit()) {
            return Err(malformed());
        }
        bits = decimal_bits(digits.as_bytes(), size).ok_or_else(too_large)?;
    } else {
        for digit in digits.rev() {
            let value = digit.to_digit(radix).ok_or_else(malformed)?;
            bits.extend((0..radix.trailing_zeros()).map(|k| value >> k & 1 == 1));
        }
    }
    if bits.iter().skip(size).any(|&bit| bit) {
        return Err(too_large());
    }
    bits.resize(size, false);
    bits.reverse();
    Ok(bits)
}

/// The bits of the decimal number `digits`, least significant first, or
/// `None` when the number is too large for `size` bits by a whole limb or
/// more. The caller checks the bits of the last limb against the size.
///
/// A decimal constant is as wide as its size says, so its value is read
/// into as many 64-bit limbs as it takes, least significant first, and
/// nineteen digits at a time from the most significant end: every step
/// multiplies what was read by the power of ten of its digits and adds
/// them. No leading part of a decimal number is larger than the number, so
/// the reading stops at the first one that outgrows the size, and holds at
/// most one limb more than the size takes.
fn decimal_bits(digits: &[u8], size: usize) -> Option<Vec<bool>> {
    // Nineteen digits are the most whose value always fits one limb.
    const STEP: usize = 19;
    let mut limbs: Vec<u64> = Vec::new();
    for step in digits.chunks(STEP) {
        let scale = 10_u128.pow(step.len() as u32);
        let mut carry = step
            .iter()
            .fold(0_u128, |value, digit| value * 10 + u128::from(digit - b'0'));
        for limb in &mut limbs {
            // Below 2^128: a limb and a carry are below 2^64, a scale at
            // most 10^19.
            let wide = u128::from(*limb) * scale + carry;
            *limb = wide as u64;
            carry = wide >> u64::BITS;
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
        if limbs.len() > size.div_ceil(u64::BITS as usize) {
            return None;
        }
    }
    Some(
        limbs
            .iter()
            .flat_map(|limb| (0..u64::BITS).map(move |k| limb >> k & 1 == 1))
            .collect(),
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind {
    Ident,
    /// An unsigned decimal number: a range bound or the size of a constant.
    Number,
    /// The base and the digits of a sized constant, such as `'b0`.
    Based,
    Real,
    String,
    Attribute,
    Op,
    Punct,
    Eof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Token<'a> {
    kind: TokenKind,
    /// The text of an identifier, number, operator or punctuation; of a
    /// based token, its source from the apostrophe to the last digit. An
    /// escaped identifier is its name, without the backslash and the white
    /// space that ends it.
    text: &'a str,
    /// The one-based line the token starts on.
    line: usize,
    /// Whether an identifier was escaped (IEEE Std 1364-2005, 3.7.1): a
    /// backslash, its name and a white space. A reserved word so written
    /// is a name, and not the word.
    escaped: bool,
    /// The offset of the token in the source: of an escaped identifier, of
    /// its backslash.
    start: usize,
}

fn is_identifier_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

fn is_identifier_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'$')
}

/// The longest operator that `bytes` starts with.
fn operator(bytes: &[u8]) -> Option<&'static str> {
    OPERATORS
        .iter()
        .copied()
        .find(|operator| bytes.starts_with(operator.as_bytes()))
}

fn base_radix(byte: u8) -> Option<u32> {
    match byte.to_ascii_lowercase() {
        b'b' => Some(2),
        b'o' => Some(8),
        b'd' => Some(10),
        b'h' => Some(16),
        _ => None,
    }
}

fn is_based_digit(byte: u8) -> bool {
    byte.is_ascii_hexdigit() || matches!(byte, b'_' | b'x' | b'X' | b'z' | b'Z' | b'?')
}

fn is_punctuation(byte: u8) -> bool {
    matches!(
        byte,
        b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b';' | b':' | b'.' | b'#'
    )
}

#[derive(Clone)]
struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    /// Whether the last token was an unsigned number: the size that the base
    /// of a constant may follow, after any white space and comments.
    sized: bool,
    /// Reading the value syntax inside a bounded attribute instance.
    in_attribute: bool,
}

impl<'a> Lexer<'a> {
    fn next(&mut self) -> Result<Token<'a>, VerilogError> {
        let token = self.scan()?;
        self.sized = token.kind == TokenKind::Number;
        Ok(token)
    }

    fn scan(&mut self) -> Result<Token<'a>, VerilogError> {
        loop {
            match self.bytes.get(self.pos) {
                None => {
                    return Ok(Token {
                        kind: TokenKind::Eof,
                        text: "",
                        line: self.line,
                        escaped: false,
                        start: self.pos,
                    })
                }
                Some(byte) if byte.is_ascii_whitespace() => {
                    self.line += usize::from(self.at_line_end());
                    self.pos += 1;
                }
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'/') => self.line_comment(),
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'*') => {
                    let line = self.line;
                    self.block_comment(line)?;
                }
                Some(b'(') if !self.in_attribute && self.opens_attribute(self.pos) => {
                    return self.attribute();
                }
                Some(b'"') if self.in_attribute => {
                    let (start, line) = (self.pos, self.line);
                    self.string_literal()?;
                    return Ok(Token {
                        line,
                        ..self.token(TokenKind::String, start)
                    });
                }
                Some(&byte) if is_identifier_start(byte) || (self.in_attribute && byte == b'$') => {
                    let start = self.pos;
                    while matches!(self.bytes.get(self.pos), Some(&byte) if is_identifier_byte(byte))
                    {
                        self.pos += 1;
                    }
                    return Ok(self.token(TokenKind::Ident, start));
                }
                Some(b'+' | b'-')
                    if self.in_attribute && self.bytes.get(self.pos + 1) == Some(&b':') =>
                {
                    let start = self.pos;
                    self.pos += 2;
                    return Ok(self.token(TokenKind::Punct, start));
                }
                Some(&byte) if self.in_attribute && byte.is_ascii_digit() => {
                    return self.attribute_number()
                }
                Some(&byte) if byte.is_ascii_digit() => return Ok(self.number()),
                Some(b'\'')
                    if (self.sized || self.in_attribute) && self.base_offset().is_some() =>
                {
                    return Ok(self.based())
                }
                Some(&byte) if is_punctuation(byte) => {
                    let start = self.pos;
                    self.pos += 1;
                    return Ok(self.token(TokenKind::Punct, start));
                }
                Some(b'\\') => return self.escaped(),
                Some(b'`') => {
                    return Err(error(self.line, "a compiler directive is not supported"))
                }
                Some(_) => {
                    // One operator at a time: what follows it is scanned on
                    // its own, be it another operator or a comment.
                    if let Some(operator) = operator(&self.bytes[self.pos..]) {
                        let start = self.pos;
                        self.pos += operator.len();
                        return Ok(self.token(TokenKind::Op, start));
                    }
                    let character = self.text[self.pos..].chars().next().unwrap_or_default();
                    return Err(error(
                        self.line,
                        format!("unexpected character U+{:04X}", character as u32),
                    ));
                }
            }
        }
    }

    /// Skips a `//` comment up to its line end, which is read as white
    /// space after it.
    fn line_comment(&mut self) {
        while !matches!(self.bytes.get(self.pos), None | Some(b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    /// Skips a `/* */` comment from its slash, counting its line ends. One
    /// that the source ends inside is an error at the line it starts on.
    fn block_comment(&mut self, line: usize) -> Result<(), VerilogError> {
        self.pos += 2;
        loop {
            match self.bytes.get(self.pos) {
                None => return Err(error(line, "unterminated comment")),
                Some(b'*') if self.bytes.get(self.pos + 1) == Some(&b'/') => {
                    self.pos += 2;
                    return Ok(());
                }
                Some(_) => {
                    self.line += usize::from(self.at_line_end());
                    self.pos += 1;
                }
            }
        }
    }

    /// Skips a string literal from its opening quote. A backslash takes the
    /// character after it, a line end included, into the string; a line end
    /// with none ends no string, and is an error. A triple-quoted string is
    /// refused rather than read as three strings.
    fn string_literal(&mut self) -> Result<(), VerilogError> {
        let line = self.line;
        if self.bytes[self.pos..].starts_with(br#"""""#) {
            return Err(error(line, "a triple-quoted string is not supported"));
        }
        self.pos += 1;
        loop {
            match self.bytes.get(self.pos) {
                None | Some(b'\n' | b'\r') => return Err(error(line, "unterminated string")),
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some(b'\\') => {
                    self.pos += 1;
                    if self.bytes.get(self.pos) == Some(&b'\r')
                        && self.bytes.get(self.pos + 1) == Some(&b'\n')
                    {
                        self.pos += 1;
                    }
                    if self.pos < self.bytes.len() {
                        self.line += usize::from(self.at_line_end());
                        self.pos += 1;
                    }
                }
                Some(_) => self.pos += 1,
            }
        }
    }

    /// Whether the byte at `pos` is the last of a line end: a line feed, or a
    /// carriage return that no line feed follows. LF, CR and CRLF so each end
    /// one line.
    fn at_line_end(&self) -> bool {
        match self.bytes.get(self.pos) {
            Some(b'\n') => true,
            Some(b'\r') => self.bytes.get(self.pos + 1) != Some(&b'\n'),
            _ => false,
        }
    }

    /// The token that starts at `start` and ends where the lexer stopped.
    fn token(&self, kind: TokenKind, start: usize) -> Token<'a> {
        Token {
            kind,
            text: &self.text[start..self.pos],
            line: self.line,
            escaped: false,
            start,
        }
    }

    /// Reads an escaped identifier (IEEE Std 1364-2005, 3.7.1) at its
    /// backslash: the characters up to the white space that ends it are its
    /// name, without the backslash and without that space, which is read as
    /// part of the token. The name may hold any character but white space,
    /// a dot or a bracket included. A backslash that white space or the end
    /// of the source follows at once names nothing.
    fn escaped(&mut self) -> Result<Token<'a>, VerilogError> {
        let start = self.pos + 1;
        self.pos = start;
        while matches!(self.bytes.get(self.pos), Some(&byte) if !byte.is_ascii_whitespace()) {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(error(self.line, "an escaped identifier has no name"));
        }
        let token = Token {
            kind: TokenKind::Ident,
            text: &self.text[start..self.pos],
            line: self.line,
            escaped: true,
            start: start - 1,
        };
        match self.bytes.get(self.pos) {
            None => {
                return Err(error(
                    self.line,
                    "an escaped identifier is not ended by white space",
                ))
            }
            Some(byte) if byte.is_ascii_whitespace() => {
                self.line += usize::from(self.at_line_end());
                self.pos += 1;
            }
            Some(_) => unreachable!("the name stops at the first white space"),
        }
        Ok(token)
    }

    /// Reads an unsigned decimal number.
    fn number(&mut self) -> Token<'a> {
        let start = self.pos;
        while matches!(self.bytes.get(self.pos), Some(&byte) if byte.is_ascii_digit() || byte == b'_')
        {
            self.pos += 1;
        }
        self.token(TokenKind::Number, start)
    }

    fn base_offset(&self) -> Option<usize> {
        let signed = self.in_attribute && matches!(self.bytes.get(self.pos + 1), Some(b's' | b'S'));
        let offset = if signed { 2 } else { 1 };
        self.bytes
            .get(self.pos + offset)
            .and_then(|&b| base_radix(b))
            .map(|_| offset)
    }

    /// Reads the base and the digits of a sized constant, such as `'b0` or
    /// `'h a5`, at the apostrophe of a base.
    ///
    /// The size, the base and the digits are three tokens (IEEE Std
    /// 1364-2005, 3.5.1). The base letter follows its apostrophe with no
    /// space, and the digits follow the base "optionally preceded by white
    /// space", which is spaces, tabs, line ends and form feeds (3.2) but not
    /// a comment. The digits themselves hold no space.
    fn based(&mut self) -> Token<'a> {
        let (start, line) = (self.pos, self.line);
        self.pos += self.base_offset().expect("base after apostrophe") + 1;
        while matches!(self.bytes.get(self.pos), Some(byte) if byte.is_ascii_whitespace()) {
            self.line += usize::from(self.at_line_end());
            self.pos += 1;
        }
        while matches!(self.bytes.get(self.pos), Some(&byte) if is_based_digit(byte)) {
            self.pos += 1;
        }
        Token {
            kind: TokenKind::Based,
            text: &self.text[start..self.pos],
            line,
            escaped: false,
            start,
        }
    }

    /// The next unescaped word, or the next other character, of a text that
    /// is not read as Verilog: comments, string literals and escaped
    /// identifiers are passed over, and a compiler directive is an error.
    /// `None` at the end of the source.
    fn piece(&mut self) -> Result<Option<&'a str>, VerilogError> {
        loop {
            match self.bytes.get(self.pos) {
                None => return Ok(None),
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'/') => self.line_comment(),
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'*') => {
                    let start = self.line;
                    self.block_comment(start)?;
                }
                Some(b'"') => self.string_literal()?,
                Some(b'\\') => {
                    self.escaped()?;
                }
                Some(b'`') => {
                    return Err(error(self.line, "a compiler directive is not supported"))
                }
                Some(byte) if byte.is_ascii_whitespace() => {
                    self.line += usize::from(self.at_line_end());
                    self.pos += 1;
                }
                Some(&byte) => {
                    let start = self.pos;
                    if is_identifier_byte(byte) {
                        while matches!(self.bytes.get(self.pos), Some(&byte) if is_identifier_byte(byte))
                        {
                            self.pos += 1;
                        }
                    } else {
                        self.pos += self.text[start..].chars().next().map_or(1, char::len_utf8);
                    }
                    return Ok(Some(&self.text[start..self.pos]));
                }
            }
        }
    }

    /// Looks ahead across module items. An attribute may itself name
    /// `endproperty` or `endsequence`; neither ends a declaration there.
    fn module_piece(&mut self) -> Result<Option<&'a str>, VerilogError> {
        loop {
            let piece = self.piece()?;
            if piece != Some("(") || !self.opens_attribute(self.pos - 1) {
                return Ok(piece);
            }
            self.pos -= 1;
            self.attribute()?;
        }
    }

    /// Whether the word `end` follows before any of [`OUTSIDE_DECLARATIONS`].
    fn end_follows(mut self, end: &str) -> bool {
        while let Ok(Some(piece)) = self.module_piece() {
            if piece == end {
                return true;
            }
            if OUTSIDE_DECLARATIONS.contains(&piece) {
                return false;
            }
        }
        false
    }

    /// Reads to the end of a declaration or default item that starts on
    /// `line`: the word `end`, or for `;` the first one outside parentheses.
    /// The item cannot run past the end of its module.
    fn item_end(&mut self, end: &str, line: usize) -> Result<(), VerilogError> {
        let mut depth = 0usize;
        loop {
            match self.piece()? {
                None | Some("endmodule") => {
                    return Err(error(line, format!("the item is not closed with `{end}`")))
                }
                Some("(") => depth += 1,
                Some(")") => depth = depth.saturating_sub(1),
                Some(found) if found == end && (end != ";" || depth == 0) => break,
                Some(_) => {}
            }
        }
        // The item is no number a base could follow.
        self.sized = false;
        Ok(())
    }

    /// Reads to the `;` that ends a concurrent assertion whose `(` was the
    /// last token read, and tells where that `;` ends: the bytes from the
    /// `(` to it are the property. Its parentheses must balance, where those
    /// of a comment, of a string literal or of an escaped identifier do not
    /// count. A compiler directive is an error, as elsewhere, since what it
    /// stands for is unknown. Nothing else in it is read here, so the
    /// characters a property holds that no structural token does are no
    /// error. `line` is the line the statement starts on.
    fn assertion_end(&mut self, line: usize) -> Result<usize, VerilogError> {
        let mut depth = 1usize;
        loop {
            match self.bytes.get(self.pos) {
                None => return Err(error(line, "expected `)` to close the property")),
                Some(b'(') => {
                    depth += 1;
                    self.pos += 1;
                }
                Some(b')') => {
                    depth -= 1;
                    self.pos += 1;
                    if depth == 0 {
                        break;
                    }
                }
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'/') => self.line_comment(),
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'*') => {
                    let start = self.line;
                    self.block_comment(start)?;
                }
                Some(b'"') => self.string_literal()?,
                Some(b'\\') => {
                    self.escaped()?;
                }
                Some(b'`') => {
                    return Err(error(self.line, "a compiler directive is not supported"))
                }
                Some(byte) if byte.is_ascii_whitespace() => {
                    self.line += usize::from(self.at_line_end());
                    self.pos += 1;
                }
                Some(_) => self.pos += 1,
            }
        }
        loop {
            match self.bytes.get(self.pos) {
                Some(b';') => {
                    self.pos += 1;
                    break;
                }
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'/') => self.line_comment(),
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'*') => {
                    let start = self.line;
                    self.block_comment(start)?;
                }
                Some(byte) if byte.is_ascii_whitespace() => {
                    self.line += usize::from(self.at_line_end());
                    self.pos += 1;
                }
                Some(_) | None => return Err(error(self.line, "expected `;` after the property")),
            }
        }
        // The statement is no number a base could follow.
        self.sized = false;
        Ok(self.pos)
    }
}

/// Words that no body of a `sequence` or `property` declaration holds.
const OUTSIDE_DECLARATIONS: &[&str] = &[
    "assert",
    "assign",
    "assume",
    "cover",
    "default",
    "endmodule",
    "endproperty",
    "endsequence",
    "inout",
    "input",
    "module",
    "output",
    "property",
    "sequence",
    "wire",
];

/// Whether what follows the `(` last read by `lexer` is the pin list of an
/// instance: empty, by name, or by position, where each term is empty, a net
/// with an optional select, a constant, a concatenation or a replication.
fn pin_list_follows(mut lexer: Lexer<'_>) -> bool {
    let (mut braces, mut brackets) = (0usize, 0usize);
    // Whether a term has ended, so only `[` , `,` or a close may follow.
    let mut ended = false;
    let mut after_open_brace = false;
    let mut after_count = false;
    let mut first = true;
    loop {
        let Ok(token) = lexer.next() else {
            return false;
        };
        if token.kind == TokenKind::Attribute {
            continue;
        }
        let word = token.kind == TokenKind::Ident;
        match token.text {
            "." if first && !token.escaped => return true,
            ")" if !token.escaped => return braces == 0 && brackets == 0,
            "[" if !token.escaped => brackets += 1,
            "]" if !token.escaped && brackets > 0 => (brackets, ended) = (brackets - 1, true),
            ":" | "-" if !token.escaped && brackets > 0 => {}
            // A decimal count directly after `{` can open a replication group.
            "{" if !token.escaped && (!ended || after_count) => {
                (braces, ended) = (braces + 1, false)
            }
            "}" if !token.escaped && braces > 0 => (braces, ended) = (braces - 1, true),
            "," if !token.escaped && brackets == 0 => ended = false,
            _ if token.kind == TokenKind::Number && brackets > 0 => {}
            // The base and digits of a sized constant follow its size.
            _ if token.kind == TokenKind::Based => ended = true,
            _ if (word || token.kind == TokenKind::Number) && !ended => ended = true,
            _ => return false,
        }
        after_count = after_open_brace && token.kind == TokenKind::Number;
        after_open_brace = !token.escaped && token.text == "{";
        first = false;
    }
}

/// A continuous-assignment expression as written, before the width of its
/// context is applied to it. Concatenations and replications are not expanded
/// here: only the bits a context reads are ever built.
struct Expr {
    kind: ExprKind,
    /// The self-determined width (IEEE Std 1364-2005, 5.4.1).
    width: usize,
    /// An upper bound on the terms of one bit of the expression.
    terms: u64,
    /// An upper bound on the depth of one bit of the expression.
    height: usize,
    /// Whether it holds a conditional, a replication or a concatenation
    /// with an operator in an item, which are charged to the expansion
    /// bound.
    expands: bool,
}

enum ExprKind {
    /// A net reference: the positions of its bits, the most significant
    /// first. It is held as a span, so an operand takes no storage a bit
    /// before a bit of it is read.
    Nets(Span<u32>),
    /// A constant: its bits from the most significant end, without its
    /// leading zeros, which every bit above the ones held reads as.
    Constant(Vec<bool>),
    Not(Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    /// The condition and the two branches.
    Conditional(Box<Expr>, Box<Expr>, Box<Expr>),
    /// The items from the least significant end, each with the position of
    /// its lowest bit.
    Concat(Vec<(usize, Expr)>),
    /// A group repeated to the width of the expression.
    Repeat(Box<Expr>),
}

#[derive(Clone, Copy)]
enum BinaryOp {
    And,
    Or,
    Xor,
}

impl Expr {
    fn nets(bits: Span<u32>) -> Self {
        Self::operand(bits.len(), ExprKind::Nets(bits))
    }

    /// The constant of these bits, the most significant first.
    fn constant(mut bits: Vec<bool>) -> Self {
        let width = bits.len();
        let zeros = bits.iter().position(|&bit| bit).unwrap_or(width);
        Self::operand(width, ExprKind::Constant(bits.split_off(zeros)))
    }

    /// An expression that holds no other.
    fn operand(width: usize, kind: ExprKind) -> Self {
        Self {
            width,
            kind,
            terms: 1,
            height: 1,
            expands: false,
        }
    }

    fn not(operand: Expr) -> Self {
        Self {
            width: operand.width,
            terms: operand.terms.saturating_add(1),
            height: operand.height + 1,
            expands: operand.expands,
            kind: ExprKind::Not(Box::new(operand)),
        }
    }

    fn binary(op: BinaryOp, left: Expr, right: Expr) -> Self {
        Self {
            width: left.width.max(right.width),
            terms: left.terms.saturating_add(right.terms).saturating_add(1),
            height: left.height.max(right.height) + 1,
            expands: left.expands || right.expands,
            kind: ExprKind::Binary(op, Box::new(left), Box::new(right)),
        }
    }

    /// Joins the operands of a chain of one associative operator in pairs,
    /// keeping their order, until one expression is left.
    fn balanced(op: BinaryOp, mut operands: Vec<Expr>) -> Self {
        while operands.len() > 1 {
            let mut rest = operands.into_iter();
            let mut joined = Vec::new();
            while let Some(left) = rest.next() {
                joined.push(match rest.next() {
                    Some(right) => Expr::binary(op, left, right),
                    None => left,
                });
            }
            operands = joined;
        }
        operands.pop().expect("a chain has an operand")
    }

    fn conditional(condition: Expr, then: Expr, otherwise: Expr) -> Self {
        // The select is the OR of the bits of the condition, a balanced tree.
        let width = condition.width as u64;
        let select_terms = width.saturating_mul(condition.terms.saturating_add(1));
        let select_height =
            condition.height + condition.width.next_power_of_two().trailing_zeros() as usize;
        Self {
            width: then.width.max(otherwise.width),
            terms: select_terms
                .saturating_add(then.terms)
                .saturating_add(otherwise.terms)
                .saturating_add(1),
            height: select_height.max(then.height).max(otherwise.height) + 1,
            expands: true,
            kind: ExprKind::Conditional(Box::new(condition), Box::new(then), Box::new(otherwise)),
        }
    }

    /// A concatenation of `items`, the most significant first.
    fn concat(items: Vec<Expr>) -> Self {
        let mut low = 0;
        let mut terms = 1;
        let mut height = 1;
        let mut expands = false;
        let items = items
            .into_iter()
            .rev()
            .map(|item| {
                let at = low;
                low += item.width;
                terms = item.terms.max(terms);
                height = item.height.max(height);
                // An item with an operator is built afresh for every bit
                // it gives, so the assignment is charged for its terms.
                expands |= item.expands || item.terms > 1;
                (at, item)
            })
            .collect();
        Self {
            kind: ExprKind::Concat(items),
            width: low,
            terms,
            height,
            expands,
        }
    }

    /// `group` repeated to `width` bits, a multiple of its own width.
    fn repeat(group: Expr, width: usize) -> Self {
        Self {
            width,
            terms: group.terms,
            height: group.height,
            expands: true,
            kind: ExprKind::Repeat(Box::new(group)),
        }
    }

    /// The function of the bit `from_right` bits from the least significant
    /// end of the expression in its context.
    ///
    /// The operands of a bitwise operator, and the branches of a conditional,
    /// take the width of their context, the wider side of the assignment,
    /// before the operator is applied (IEEE Std 1364-2005, 5.4 and 5.5): a
    /// net, a constant or a concatenation is unsigned, so it reads as zero
    /// above its own width, and an operator is applied at every bit of the
    /// context, the ones above its operands included.
    fn bit(&self, from_right: usize) -> BitExpr {
        let bit = |operand: &Expr| Box::new(operand.bit(from_right));
        match &self.kind {
            ExprKind::Nets(bits) if from_right < bits.len() => {
                BitExpr::Net(Bit(bits.end - 1 - from_right as u32))
            }
            ExprKind::Nets(_) => BitExpr::Const(false),
            ExprKind::Constant(bits) => BitExpr::Const(
                bits.len()
                    .checked_sub(1 + from_right)
                    .is_some_and(|position| bits[position]),
            ),
            ExprKind::Not(operand) => BitExpr::Not(bit(operand)),
            ExprKind::Binary(op, left, right) => {
                let (left, right) = (bit(left), bit(right));
                match op {
                    BinaryOp::And => BitExpr::And(left, right),
                    BinaryOp::Or => BitExpr::Or(left, right),
                    BinaryOp::Xor => BitExpr::Xor(left, right),
                }
            }
            ExprKind::Conditional(condition, then, otherwise) => BitExpr::Mux(
                Box::new(condition.any(0, condition.width)),
                bit(then),
                bit(otherwise),
            ),
            // An item and a group are read below their own widths only, at
            // which they are self-determined.
            ExprKind::Concat(items) if from_right < self.width => {
                let after = items.partition_point(|&(low, _)| low <= from_right);
                let (low, item) = &items[after - 1];
                item.bit(from_right - low)
            }
            ExprKind::Repeat(group) if from_right < self.width => {
                group.bit(from_right % group.width)
            }
            ExprKind::Concat(_) | ExprKind::Repeat(_) => BitExpr::Const(false),
        }
    }

    /// Whether any of the `count` bits from `low` up is set.
    fn any(&self, low: usize, count: usize) -> BitExpr {
        if count == 1 {
            return self.bit(low);
        }
        let half = count.div_ceil(2);
        BitExpr::Or(
            Box::new(self.any(low, half)),
            Box::new(self.any(low + half, count - half)),
        )
    }
}

/// The operands read so far of the chains of `&`, of `^` and of `|` that are
/// not yet ended, and the `~` before the next operand.
#[derive(Default)]
struct Chain {
    ands: Vec<Expr>,
    xors: Vec<Expr>,
    ors: Vec<Expr>,
    /// Whether an odd number of XNORs stands in the chain of `^`.
    complemented: bool,
    negate: bool,
}

/// What is open around the expression being read.
enum Open {
    /// A `(`, with the chains it is an operand of.
    Parenthesis(Chain),
    /// A `?` after its condition.
    Then(Expr),
    /// A `:` after the condition and the first branch.
    Otherwise(Expr, Expr),
    /// The `{` of a concatenation, or both of a replication.
    Concatenation {
        enclosing: Chain,
        line: usize,
        count: Option<u64>,
        items: Vec<Expr>,
        width: usize,
    },
}

/// How a range reads in a diagnostic.
fn describe(range: Option<Range>) -> String {
    range.map_or_else(
        || "a scalar".to_owned(),
        |range| format!("[{}:{}]", range.msb(), range.lsb()),
    )
}

/// Which pin of an instance: its name, or its position from 0.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum PinKey {
    Named(String),
    Position(usize),
}

/// The pins whose connection holds a replication, by instance and pin, each
/// with its line: no output may be connected so.
type Replicated = BTreeMap<(String, PinKey), usize>;

/// Net references in an expression can be resolved while reading a module
/// or later, in the target module of a bind.
trait NetScope {
    fn net(&self, name: &str) -> Option<&Net>;
}

impl NetScope for Module {
    fn net(&self, name: &str) -> Option<&Net> {
        self.net(name)
    }
}

impl NetScope for ModuleBuilder<'_> {
    fn net(&self, name: &str) -> Option<&Net> {
        self.net(name)
    }
}

struct ModuleBuilder<'a> {
    replicated: Replicated,
    name: String,
    /// Whether the ports were declared in the module header.
    ansi: bool,
    nets: Vec<Net>,
    /// For every net, whether its declaration is complete: it names the net
    /// type, or stands in an ANSI header. Only a port of a plain header is
    /// declared without one, and a `wire` declaration may then complete it.
    typed: Vec<bool>,
    /// Under a plain header, the line of the first connection that drives
    /// each net declared without a direction so far: a later `input`
    /// declaration of the same net contradicts it.
    driven: BTreeMap<u32, usize>,
    index: BTreeMap<&'a str, u32>,
    /// The ports of a plain header: name and line, in port-list order.
    header: Vec<(&'a str, usize)>,
    ports: Vec<u32>,
    connections: Vec<Connection>,
    instances: BTreeSet<String>,
    /// The concurrent assertions of the body, in source order.
    assertions: Vec<Assertion>,
    /// The declarations and defaults of the body, in source order.
    declarations: Vec<Declaration>,
    /// Whether the module holds a declaration or a default item, once a
    /// statement that also reads as an instance has asked.
    has_declarations: Option<bool>,
    bits: u32,
}

impl<'a> ModuleBuilder<'a> {
    fn new(name: &'a str, ansi: bool) -> Self {
        Self {
            replicated: Replicated::new(),
            name: name.to_owned(),
            ansi,
            nets: Vec::new(),
            typed: Vec::new(),
            driven: BTreeMap::new(),
            index: BTreeMap::new(),
            header: Vec::new(),
            ports: Vec::new(),
            connections: Vec::new(),
            instances: BTreeSet::new(),
            assertions: Vec::new(),
            declarations: Vec::new(),
            has_declarations: None,
            bits: 0,
        }
    }

    fn net(&self, name: &str) -> Option<&Net> {
        self.index.get(name).map(|&net| &self.nets[net as usize])
    }

    /// Records the name of an instance, which no other instance and no net
    /// of the module has: the two share the name space of the module.
    fn instance(&mut self, name: &str, line: usize) -> Result<(), VerilogError> {
        if self.index.contains_key(name) {
            return Err(error(
                line,
                format!("the instance `{name}` is already declared as a net"),
            ));
        }
        if !self.instances.insert(name.to_owned()) {
            return Err(error(
                line,
                format!("the instance `{name}` is declared twice"),
            ));
        }
        Ok(())
    }

    /// The position in `nets` of the net that holds `bit`.
    fn net_index(&self, bit: Bit) -> usize {
        self.nets.partition_point(|net| net.first <= bit.index()) - 1
    }

    /// How a diagnostic names `bit`: its net, with the index of a bus.
    fn bit_name(&self, bit: Bit) -> String {
        let net = &self.nets[self.net_index(bit)];
        let offset = i64::from(bit.index() - net.first);
        match net.range.and_then(|range| range.index(offset)) {
            Some(index) => format!("{}[{index}]", net.name),
            None => net.name.clone(),
        }
    }

    /// Declares a net, or joins the declaration to an earlier one of the
    /// same name. `typed` tells whether the declaration is complete, as the
    /// field of that name records.
    fn declare(
        &mut self,
        name: &'a str,
        range: Option<Range>,
        direction: Option<Direction>,
        typed: bool,
        line: usize,
    ) -> Result<(), VerilogError> {
        if let Some(&net) = self.index.get(name) {
            return self.redeclare(net as usize, range, direction, typed, line);
        }
        if self.instances.contains(name) {
            return Err(error(
                line,
                format!("the net `{name}` is already declared as an instance"),
            ));
        }
        let first = self.bits;
        self.bits = self
            .bits
            .checked_add(
                u32::try_from(range.map_or(1, Range::width))
                    .map_err(|_| error(line, "the module declares too many bits"))?,
            )
            .ok_or_else(|| error(line, "the module declares too many bits"))?;
        self.nets.push(Net {
            name: name.to_owned(),
            direction,
            range,
            first,
        });
        self.typed.push(typed);
        let net = u32::try_from(self.nets.len() - 1).expect("a net index fits in u32");
        self.index.insert(name, net);
        Ok(())
    }

    /// Joins a second declaration of a net to its first. The direction of a
    /// port and its net type may be declared apart, in either order
    /// (`input a;` and `wire a;`), and then name one net, which keeps its
    /// place and its bits; the two ranges are identical. A second direction
    /// or a second net type declares the net twice.
    fn redeclare(
        &mut self,
        net: usize,
        range: Option<Range>,
        direction: Option<Direction>,
        typed: bool,
        line: usize,
    ) -> Result<(), VerilogError> {
        let declared = &self.nets[net];
        let name = declared.name();
        if (direction.is_some() && declared.direction.is_some()) || (typed && self.typed[net]) {
            return Err(error(line, format!("the net `{name}` is declared twice")));
        }
        if declared.range != range {
            return Err(error(
                line,
                format!(
                    "the declarations of the port `{name}` disagree: {} and {}",
                    describe(declared.range),
                    describe(range)
                ),
            ));
        }
        if direction == Some(Direction::Input) {
            if let Some(&driver) = self.driven.get(&(net as u32)) {
                return Err(error(
                    driver,
                    format!("the input `{name}` cannot be driven"),
                ));
            }
        }
        self.nets[net].direction = self.nets[net].direction.or(direction);
        self.typed[net] |= typed;
        Ok(())
    }

    /// Checks a port direction declared in the module body: only a plain
    /// header leaves the directions to the body, and then only for a port
    /// the header lists.
    fn body_port(&self, name: &str, line: usize) -> Result<(), VerilogError> {
        if self.ansi {
            return Err(error(
                line,
                format!(
                    "the port `{name}` is declared in the body of a module with an ANSI header"
                ),
            ));
        }
        if !self.header.iter().any(|(port, _)| *port == name) {
            return Err(error(
                line,
                format!("the port `{name}` is not in the port list"),
            ));
        }
        Ok(())
    }

    /// Reports an input among the bits a connection would drive, and notes
    /// the nets it drives that may yet be declared an input.
    fn check_drivable(&mut self, bits: &[Bit], line: usize) -> Result<(), VerilogError> {
        let mut last = None;
        for &bit in bits {
            let net = self.net_index(bit);
            if last == Some(net) {
                continue;
            }
            last = Some(net);
            match self.nets[net].direction {
                Some(Direction::Input) => {
                    return Err(error(
                        line,
                        format!("the input `{}` cannot be driven", self.nets[net].name()),
                    ));
                }
                // Only a plain header leaves a direction to a later
                // declaration.
                None if !self.ansi => {
                    self.driven.entry(net as u32).or_insert(line);
                }
                Some(Direction::Output) | None => {}
            }
        }
        Ok(())
    }

    fn finish(mut self) -> Result<Module, VerilogError> {
        if !self.ansi {
            let mut seen = BTreeSet::new();
            for &(name, line) in &self.header {
                let net = self.net(name).ok_or_else(|| {
                    error(
                        line,
                        format!("the port `{name}` has no `input` or `output` declaration"),
                    )
                })?;
                if net.direction.is_none() {
                    return Err(error(
                        line,
                        format!("the port `{name}` has no `input` or `output` declaration"),
                    ));
                }
                if !seen.insert(name) {
                    return Err(error(line, format!("the port `{name}` is listed twice")));
                }
                self.ports.push(self.index[name]);
            }
        }
        Ok(Module {
            name: self.name,
            nets: self.nets,
            ports: self.ports,
            connections: self.connections,
            bits: self.bits,
            assertions: self.assertions,
            expansions: Vec::new(),
            declarations: self.declarations,
            scopes: Vec::new(),
            replicated: self.replicated,
        })
    }
}

struct Parser<'a> {
    lexer: Lexer<'a>,
    token: Token<'a>,
    /// How many concatenations are open around the current token.
    nesting: usize,
    /// How many parentheses, conditionals and concatenations of an
    /// expression are open around the current token.
    depth: usize,
    /// What the source has expanded to so far, at most [`MAX_EXPANSION`].
    expanded: u64,
    /// Whether a connection read a replication since this was last cleared.
    replication: bool,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str) -> Result<Self, VerilogError> {
        Self::at_line(text, 1, false)
    }

    fn at_line(text: &'a str, line: usize, in_attribute: bool) -> Result<Self, VerilogError> {
        let mut lexer = Lexer {
            text,
            bytes: text.as_bytes(),
            pos: 0,
            line,
            sized: false,
            in_attribute,
        };
        let token = lexer.next()?;
        Ok(Self {
            lexer,
            token,
            nesting: 0,
            depth: 0,
            expanded: 0,
            replication: false,
        })
    }

    fn advance(&mut self) -> Result<Token<'a>, VerilogError> {
        let next = self.lexer.next()?;
        Ok(mem::replace(&mut self.token, next))
    }

    fn error(&self, message: impl Into<String>) -> VerilogError {
        error(self.token.line, message)
    }

    /// Whether the current token is `text`, an operator or punctuation.
    /// An escaped identifier spelled like one, such as `\~ `, is a name.
    fn at(&self, text: &str) -> bool {
        matches!(self.token.kind, TokenKind::Op | TokenKind::Punct) && self.token.text == text
    }

    /// The current token when it is the identifier `keyword`.
    fn at_keyword(&self, keyword: &str) -> bool {
        self.token.kind == TokenKind::Ident && !self.token.escaped && self.token.text == keyword
    }

    /// Consumes `text` when it is the current token.
    fn eat(&mut self, text: &str) -> Result<bool, VerilogError> {
        if self.at(text) {
            self.advance()?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn expect(&mut self, text: &str) -> Result<Token<'a>, VerilogError> {
        if !self.at(text) {
            return Err(self.error(format!("expected `{text}`")));
        }
        self.advance()
    }

    /// Reads the current identifier as a name, or reports `message`. A
    /// reserved word is not a name.
    fn identifier(&mut self, message: &str) -> Result<&'a str, VerilogError> {
        if self.token.kind != TokenKind::Ident {
            return Err(self.error(message));
        }
        if !self.token.escaped && is_reserved(self.token.text) {
            return Err(self.error(format!(
                "the reserved word `{}` cannot be used as a name",
                self.token.text
            )));
        }
        Ok(self.advance()?.text)
    }

    fn design(&mut self, design: &mut Design) -> Result<(), VerilogError> {
        while self.token.kind != TokenKind::Eof {
            if self.at_keyword("bind") {
                design.binds.push(self.bind()?);
                self.expect(";")?;
                continue;
            }
            self.attributes()?;
            if !self.at_keyword("module") {
                return Err(self.error("expected `module`"));
            }
            let line = self.token.line;
            let module = self.module()?;
            if design.module(module.name()).is_some() {
                return Err(error(
                    line,
                    format!("the module `{}` is defined twice", module.name()),
                ));
            }
            design.modules.push(module);
        }
        Ok(())
    }

    fn module(&mut self) -> Result<Module, VerilogError> {
        self.advance()?;
        let name = self.identifier("expected a module name after `module`")?;
        if self.at("#") {
            return Err(self.error("a module parameter list is not supported"));
        }
        let header = self.eat("(")?;
        let ansi = header && (self.is_direction() || self.token.kind == TokenKind::Attribute);
        let mut builder = ModuleBuilder::new(name, ansi);
        if header && !self.eat(")")? {
            if ansi {
                self.ansi_ports(&mut builder)?;
            } else {
                self.plain_ports(&mut builder)?;
            }
        }
        self.expect(";")?;
        while !self.at_keyword("endmodule") {
            if self.token.kind == TokenKind::Eof {
                return Err(self.error("the module is not closed with `endmodule`"));
            }
            self.item(&mut builder)?;
        }
        self.advance()?;
        if self.at(":") {
            return Err(self.error("a label after `endmodule` is not supported"));
        }
        builder.finish()
    }

    /// Reads the port names of a plain header; their directions follow in
    /// the module body.
    fn plain_ports(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        loop {
            let line = self.token.line;
            let port = self.identifier("expected a port name")?;
            builder.header.push((port, line));
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(")").map(|_| ())
    }

    fn ansi_ports(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        loop {
            self.attributes()?;
            let line = self.token.line;
            let direction = self.direction()?;
            self.net_type()?;
            let range = self.range()?;
            loop {
                let name = self.identifier("expected a port name")?;
                // A port of an ANSI header is completely declared there.
                builder.declare(name, range, Some(direction), true, line)?;
                builder.ports.push(builder.index[name]);
                // A comma followed by a direction starts the next port
                // declaration; anything else is another name or the end.
                if !self.eat(",")? {
                    return self.expect(")").map(|_| ());
                }
                if self.is_direction() || self.token.kind == TokenKind::Attribute {
                    break;
                }
            }
        }
    }

    fn is_direction(&self) -> bool {
        self.token.kind == TokenKind::Ident
            && !self.token.escaped
            && matches!(self.token.text, "input" | "output" | "inout")
    }

    fn direction(&mut self) -> Result<Direction, VerilogError> {
        let token = self.advance()?;
        match token.text {
            "input" if !token.escaped => Ok(Direction::Input),
            "output" if !token.escaped => Ok(Direction::Output),
            "inout" if !token.escaped => Err(error(token.line, "`inout` ports are not supported")),
            _ => Err(error(token.line, "expected `input` or `output`")),
        }
    }

    /// Consumes the `wire` net type of a port declaration when it is
    /// written, and tells whether it was; rejects every other type.
    fn net_type(&mut self) -> Result<bool, VerilogError> {
        let wire = self.at_keyword("wire");
        if wire {
            self.advance()?;
        }
        self.other_type()?;
        Ok(wire)
    }

    /// Rejects a net or variable type where the range or the first name of
    /// a declaration follows: nets are `wire`, written once. A word that only
    /// SystemVerilog reserves, such as `bit`, is a name where the declaration
    /// ends or goes on to its next name.
    fn other_type(&self) -> Result<(), VerilogError> {
        let word = self.token.text;
        if self.token.kind != TokenKind::Ident || self.token.escaped || !BEHAVIORAL.contains(&word)
        {
            return Ok(());
        }
        let next = self.lexer.clone().next();
        if !is_reserved(word)
            && matches!(
                next,
                Ok(Token {
                    text: "," | ";" | ")",
                    escaped: false,
                    ..
                })
            )
        {
            return Ok(());
        }
        Err(self.error(format!(
            "the `{word}` type is not supported; nets are `wire`"
        )))
    }

    /// Whether an instance name and `(` follow the current token, as they
    /// follow a cell type.
    fn instance_follows(&self) -> bool {
        let mut ahead = self.lexer.clone();
        matches!(
            ahead.next(),
            Ok(Token {
                kind: TokenKind::Ident,
                ..
            })
        ) && matches!(
            ahead.next(),
            Ok(Token {
                text: "(",
                escaped: false,
                ..
            })
        )
    }

    fn range(&mut self) -> Result<Option<Range>, VerilogError> {
        if !self.eat("[")? {
            return Ok(None);
        }
        let line = self.token.line;
        let msb = self.bound()?;
        self.expect(":")?;
        let lsb = self.bound()?;
        self.expect("]")?;
        let range = Range { msb, lsb };
        if range.width() > MAX_NET_WIDTH {
            return Err(error(line, format!("the range [{msb}:{lsb}] is too wide")));
        }
        Ok(Some(range))
    }

    fn bound(&mut self) -> Result<i32, VerilogError> {
        let negative = self.eat("-")?;
        if self.token.kind != TokenKind::Number {
            return Err(self.error("a range bound is a decimal number"));
        }
        let token = self.advance()?;
        // A base after the number makes it a sized constant.
        if self.token.kind == TokenKind::Based {
            return Err(error(token.line, "a range bound is a decimal number"));
        }
        let magnitude: i64 = token
            .text
            .replace('_', "")
            .parse()
            .map_err(|_| error(token.line, "the range bound is too large"))?;
        i32::try_from(if negative { -magnitude } else { magnitude })
            .map_err(|_| error(token.line, "the range bound is too large"))
    }

    fn item(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        self.attributes()?;
        if self.token.kind != TokenKind::Ident {
            return Err(self.error("expected a declaration, an instance or `assign`"));
        }
        // A concurrent assertion, labelled or not, before anything reads
        // its property.
        if self.at_assertion(builder) || self.at_labelled_assertion() {
            return self.assertion(builder);
        }
        if self.at_declaration() {
            return self.declaration(builder);
        }
        // An escaped identifier is a name, and at the start of an item it
        // names a cell.
        // `cell_instance` consumes the type, as for a plain one.
        if self.token.escaped {
            return self.cell_instance(builder, self.token.text);
        }
        match self.token.text {
            "input" | "output" | "inout" => self.port_declaration(builder),
            "wire" => self.wire_declaration(builder),
            "assign" => self.assignment(builder),
            keyword if Gate::parse(keyword).is_some() => self.gate_instance(builder),
            keyword if UNSUPPORTED_GATES.contains(&keyword) => {
                Err(self.error(format!("the `{keyword}` primitive is not supported")))
            }
            // A word that only SystemVerilog reserves, such as `final`, may
            // name a cell.
            keyword
                if is_reserved(keyword)
                    || (BEHAVIORAL.contains(&keyword) && !self.instance_follows()) =>
            {
                Err(self.error(format!("`{keyword}` is not part of a structural netlist")))
            }
            cell => self.cell_instance(builder, cell),
        }
    }

    /// Whether the current token is `assert`, `assume` or `cover` before
    /// `property`, each an unescaped word: a concurrent assertion with no
    /// label. A cell of one of these names has an instance name next, which
    /// may be `property`: what follows is then its parameters or its pin
    /// list, and is read as an instance. So `(a)`, which reads either way,
    /// is a pin list, unless the module makes it a property: see
    /// [`Parser::is_local_property`].
    fn at_assertion(&self, builder: &mut ModuleBuilder<'a>) -> bool {
        if self.token.kind != TokenKind::Ident
            || self.token.escaped
            || !matches!(self.token.text, "assert" | "assume" | "cover")
        {
            return false;
        }
        let mut ahead = self.lexer.clone();
        if !matches!(
            ahead.next(),
            Ok(Token {
                kind: TokenKind::Ident,
                text: "property",
                escaped: false,
                ..
            })
        ) {
            return false;
        }
        match ahead.next() {
            Ok(Token { text: "#", .. }) => false,
            Ok(Token { text: "(", .. }) => {
                !pin_list_follows(ahead.clone()) || self.is_local_property(builder, ahead)
            }
            _ => true,
        }
    }

    /// Whether the parentheses `lexer` has just opened, which read as a pin
    /// list by position too, hold a property of this module: they hold one
    /// term, and the module has a declaration or a default item anywhere in
    /// it, which only assertions have a use for.
    fn is_local_property(&self, builder: &mut ModuleBuilder<'a>, mut lexer: Lexer<'a>) -> bool {
        let Ok(first) = lexer.next() else {
            return false;
        };
        if first.kind == TokenKind::Attribute || matches!(first.text, "." | ")") {
            return false;
        }
        // A pin list has a comma between two terms.
        let mut rest = lexer.clone();
        let (mut open, mut text) = (0usize, first.text);
        loop {
            match text {
                "(" | "{" | "[" => open += 1,
                ")" if open == 0 => break,
                ")" | "}" | "]" => open = open.saturating_sub(1),
                "," if open == 0 => return false,
                "" => return false,
                _ => {}
            }
            let Ok(token) = rest.next() else {
                return false;
            };
            if token.kind == TokenKind::Attribute {
                return false;
            }
            text = if token.escaped { "name" } else { token.text };
        }
        *builder.has_declarations.get_or_insert_with(|| {
            // Those read so far, and then the rest of the module.
            let mut ahead = self.lexer.clone();
            let mut before = "";
            while let Ok(Some(piece)) = ahead.module_piece() {
                match (before, piece) {
                    (_, "endmodule") => break,
                    (_, "endsequence" | "endproperty") | ("default", "clocking" | "disable") => {
                        return true
                    }
                    _ => before = piece,
                }
            }
            !builder.declarations.is_empty()
        })
    }

    /// Whether the current token is the label of a concurrent assertion: a
    /// name, `:`, then `assert`, `assume` or `cover` before `property`.
    fn at_labelled_assertion(&self) -> bool {
        if self.token.kind != TokenKind::Ident {
            return false;
        }
        let mut ahead = self.lexer.clone();
        matches!(
            ahead.next(),
            Ok(Token {
                text: ":",
                escaped: false,
                ..
            })
        ) && matches!(
            ahead.next(),
            Ok(Token {
                kind: TokenKind::Ident,
                text: "assert" | "assume" | "cover",
                escaped: false,
                ..
            })
        ) && matches!(
            ahead.next(),
            Ok(Token {
                kind: TokenKind::Ident,
                text: "property",
                escaped: false,
                ..
            })
        )
    }

    /// Reads a concurrent assertion, `[label :] (assert | assume | cover)
    /// property (...);`, as the text it was written in. Nothing in the
    /// parentheses is read as Verilog: the property may hold characters no
    /// structural token does, and the statement names no net here.
    fn assertion(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let (start, line) = (self.token.start, self.token.line);
        if self.at_labelled_assertion() {
            self.identifier("expected a label")?;
            self.expect(":")?;
        }
        self.advance()?;
        self.advance()?;
        if !self.at("(") {
            return Err(self.error("expected `(` after `property`"));
        }
        // The current token is the `(`, so the lexer stands right after it.
        let end = self.lexer.assertion_end(line)?;
        builder.assertions.push(Assertion {
            line,
            text: self.lexer.text[start..end].to_owned(),
            instance: None,
            expansion: None,
        });
        self.token = self.lexer.next()?;
        Ok(())
    }

    /// Whether the current token starts a `sequence` or `property`
    /// declaration or a `default clocking` or `default disable iff` item.
    ///
    /// `sequence` and `property` are not Verilog words, so each may name a
    /// cell. A declaration is the word, a name and `;`, or the word, a name,
    /// a parenthesized list and `;`. Where that list also reads as the pin
    /// list of an instance, by position, it is a declaration only when the
    /// matching `endsequence` or `endproperty` follows before anything that
    /// cannot stand in its body.
    fn at_declaration(&self) -> bool {
        if self.token.kind != TokenKind::Ident || self.token.escaped {
            return false;
        }
        let mut ahead = self.lexer.clone();
        let Ok(second) = ahead.next() else {
            return false;
        };
        let word = second.kind == TokenKind::Ident && !second.escaped;
        let end = match self.token.text {
            "default" => return word && matches!(second.text, "clocking" | "disable"),
            "sequence" => "endsequence",
            "property" => "endproperty",
            _ => return false,
        };
        if second.kind != TokenKind::Ident || (word && is_reserved(second.text)) {
            return false;
        }
        match ahead.next() {
            Ok(Token { text: ";", .. }) => true,
            Ok(Token { text: "(", .. }) => {
                if !pin_list_follows(ahead.clone()) {
                    return true;
                }
                // Only a pin connection starts with a dot or an attribute.
                if matches!(
                    ahead.clone().next(),
                    Ok(Token { text: ".", .. }
                        | Token {
                            kind: TokenKind::Attribute,
                            ..
                        })
                ) {
                    return false;
                }
                ahead.end_follows(end)
            }
            _ => false,
        }
    }

    /// Reads a declaration or default item as the text it was written in.
    fn declaration(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let (start, line) = (self.token.start, self.token.line);
        let end = match self.token.text {
            "sequence" => "endsequence",
            "property" => "endproperty",
            _ => {
                self.advance()?;
                if self.token.text == "clocking" {
                    let mut ahead = self.lexer.clone();
                    let named = matches!(
                        ahead.next(),
                        Ok(Token {
                            kind: TokenKind::Ident,
                            ..
                        })
                    );
                    if named && matches!(ahead.next(), Ok(Token { text: ";", .. })) {
                        return Err(error(line, "`default clocking <name>;` is not supported"));
                    }
                    "endclocking"
                } else {
                    ";"
                }
            }
        };
        self.lexer.item_end(end, line)?;
        let mut stop = self.lexer.pos;
        self.token = self.lexer.next()?;
        // The name after the end keyword.
        if end != ";" && self.at(":") {
            self.advance()?;
            if self.token.kind == TokenKind::Ident {
                stop = self.lexer.pos;
                self.advance()?;
            }
        }
        builder.declarations.push(Declaration {
            line,
            text: self.lexer.text[start..stop].to_owned(),
        });
        Ok(())
    }

    fn port_declaration(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let line = self.token.line;
        let direction = self.direction()?;
        let typed = self.net_type()?;
        let range = self.range()?;
        self.declaration_names(builder, range, Some(direction), typed, line)
    }

    fn wire_declaration(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let line = self.token.line;
        self.advance()?;
        self.other_type()?;
        let range = self.range()?;
        self.declaration_names(builder, range, None, true, line)
    }

    /// Reads `name, name, ... ;` and declares each name.
    fn declaration_names(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        range: Option<Range>,
        direction: Option<Direction>,
        typed: bool,
        line: usize,
    ) -> Result<(), VerilogError> {
        loop {
            let name = self.identifier("expected a net name")?;
            if direction.is_some() {
                builder.body_port(name, line)?;
            }
            builder.declare(name, range, direction, typed, line)?;
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(";").map(|_| ())
    }

    /// Reads a reference to a declared net: a name with an optional bit or
    /// slice select, resolved to its bits from the most significant end.
    fn net_reference(&mut self, builder: &impl NetScope) -> Result<Span<u32>, VerilogError> {
        let line = self.token.line;
        let name = self.identifier("expected a net name")?;
        let net = builder
            .net(name)
            .ok_or_else(|| error(line, format!("unresolved reference to net `{name}`")))?;
        if !self.eat("[")? {
            return Ok(net.first..net.first + net.width() as u32);
        }
        let left = self.bound()?;
        let right = if self.eat(":")? {
            Some(self.bound()?)
        } else {
            None
        };
        self.expect("]")?;
        select(net, left, right).ok_or_else(|| error(line, select_error(net, left, right)))
    }

    /// Reads the current number as the size of a sized constant, and the
    /// base and the digits after it. The constant is reported at the line of
    /// its size.
    fn constant(&mut self) -> Result<Vec<bool>, VerilogError> {
        let size = self.advance()?;
        if self.at("{") {
            return Err(error(size.line, "a replication is written `{count{...}}`"));
        }
        if self.token.kind != TokenKind::Based {
            return Err(error(
                size.line,
                format!(
                    "the constant {} has no size; write one such as 1'b0",
                    size.text
                ),
            ));
        }
        let based = self.advance()?;
        constant_bits(size.text, based.text).map_err(|message| error(size.line, message))
    }

    /// Reads a connection: a net reference, a sized constant, or a
    /// concatenation or replication of them.
    fn connection(&mut self, builder: &ModuleBuilder<'a>) -> Result<Vec<Signal>, VerilogError> {
        if self.token.kind == TokenKind::Number {
            let bits = self.constant()?;
            return Ok(bits.into_iter().map(Signal::Const).collect());
        }
        if !self.at("{") {
            let bits = self.net_reference(builder)?;
            return Ok(bits.map(|bit| Signal::Net(Bit(bit))).collect());
        }
        let line = self.token.line;
        self.open_concatenation()?;
        let bits = if let Some(count) = self.replication_count()? {
            if !self.at("{") {
                return Err(self.error("expected `{` after a replication count"));
            }
            self.open_concatenation()?;
            let group = self.connection_items(builder, line)?;
            let width = replicated_width(line, count, group.len())?;
            self.charge(line, width as u64)?;
            self.replication = true;
            self.expect("}")?;
            self.nesting -= 1;
            group.iter().copied().cycle().take(width).collect()
        } else {
            self.connection_items(builder, line)?
        };
        self.expect("}")?;
        self.nesting -= 1;
        Ok(bits)
    }

    /// Reads the items of a concatenation in a connection, up to its `}`.
    fn connection_items(
        &mut self,
        builder: &ModuleBuilder<'a>,
        line: usize,
    ) -> Result<Vec<Signal>, VerilogError> {
        let mut bits = Vec::new();
        loop {
            let item = self.connection(builder)?;
            check_width(line, bits.len() + item.len())?;
            bits.extend(item);
            // A count that is not a bare number, such as `2'd2 {a}`.
            if self.at("{") {
                return Err(self.error(COUNT));
            }
            if !self.eat(",")? {
                return Ok(bits);
            }
        }
    }

    /// Reads the count of a replication after its `{`, or `None` when the
    /// braces hold a concatenation.
    fn replication_count(&mut self) -> Result<Option<u64>, VerilogError> {
        // A name, a number or a parenthesis before `{` is meant as a count.
        if self.token.kind == TokenKind::Ident {
            if matches!(self.lexer.clone().next(), Ok(Token { text: "{", .. })) {
                return Err(self.error(COUNT));
            }
            return Ok(None);
        }
        if self.token.kind != TokenKind::Number
            || !matches!(
                self.lexer.clone().next(),
                Ok(Token {
                    kind: TokenKind::Punct,
                    text: "{",
                    ..
                })
            )
        {
            return Ok(None);
        }
        let token = self.advance()?;
        match token.text.replace('_', "").parse::<u64>() {
            Ok(0) => Err(error(token.line, COUNT)),
            Ok(count) => Ok(Some(count)),
            Err(_) => Err(error(token.line, "the replication count is too large")),
        }
    }

    /// Counts `cost` units of expansion, or reports that the source passes
    /// the bound.
    fn charge(&mut self, line: usize, cost: u64) -> Result<(), VerilogError> {
        self.expanded = self.expanded.saturating_add(cost);
        if self.expanded > MAX_EXPANSION {
            return Err(error(
                line,
                format!(
                    "concatenations, replications and conditionals expand the source past \
                     {MAX_EXPANSION} units"
                ),
            ));
        }
        Ok(())
    }

    /// Enters one level of an expression. The reader leaves it when it is
    /// done; an error ends the parse, so it need not.
    fn deepen(&mut self) -> Result<(), VerilogError> {
        if self.depth == MAX_EXPR_NESTING {
            return Err(self.error(format!(
                "an expression nests more than {MAX_EXPR_NESTING} deep"
            )));
        }
        self.depth += 1;
        Ok(())
    }

    /// Reads the `{` that opens a concatenation, one level deeper than the
    /// one around it. The reader of the concatenation leaves the level at
    /// its `}`; an error ends the parse, so it need not.
    fn open_concatenation(&mut self) -> Result<(), VerilogError> {
        if self.nesting == MAX_CONCAT_DEPTH {
            return Err(self.error(format!(
                "concatenations nest more than {MAX_CONCAT_DEPTH} deep"
            )));
        }
        self.expect("{")?;
        self.nesting += 1;
        Ok(())
    }

    /// Reads a connection that must denote exactly one bit.
    fn single_bit(
        &mut self,
        builder: &ModuleBuilder<'a>,
        what: &str,
    ) -> Result<Signal, VerilogError> {
        let line = self.token.line;
        let bits = self.connection(builder)?;
        match bits.as_slice() {
            [bit] => Ok(*bit),
            _ => Err(error(line, format!("{what} must be one bit"))),
        }
    }

    fn assignment(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        self.advance()?;
        if self.at("#") {
            return Err(self.error("a delay on `assign` is not supported"));
        }
        loop {
            self.net_assignment(builder)?;
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(";").map(|_| ())
    }

    /// Reads one `target = expression` of an `assign` statement.
    fn net_assignment(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let mut target = Vec::new();
        self.assignment_target(builder, &mut BTreeSet::new(), &mut target)?;
        self.expect("=")?;
        let source = self.expression(builder, target.len())?;
        builder.connections.push(Connection::Assign {
            assignments: target
                .into_iter()
                .zip(source)
                .map(|(target, source)| Assignment { target, source })
                .collect(),
        });
        Ok(())
    }

    /// Reads the left side of an assignment, or one item of a concatenation
    /// there, and appends its bits to `target` from the most significant
    /// end. One left side names a bit once: `listed` holds the bits read so
    /// far inside a concatenation. A net or a select that stands alone
    /// cannot repeat one, so its bits are not listed.
    fn assignment_target(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        listed: &mut BTreeSet<Bit>,
        target: &mut Vec<Bit>,
    ) -> Result<(), VerilogError> {
        const ONLY: &str = "only a net, a select or a concatenation of them \
                            can be on the left of an assignment";
        let line = self.token.line;
        if self.at("{") {
            self.open_concatenation()?;
            loop {
                self.assignment_target(builder, listed, target)?;
                if !self.eat(",")? {
                    break;
                }
            }
            // A replication, or an expression that starts with a net.
            if !self.eat("}")? {
                return Err(self.error(ONLY));
            }
            self.nesting -= 1;
            return Ok(());
        }
        // A constant or an expression. Anything else that is not a name is
        // reported as a missing one.
        if matches!(self.token.kind, TokenKind::Number | TokenKind::Op) || self.at("(") {
            return Err(self.error(ONLY));
        }
        let bits: Vec<Bit> = self.net_reference(builder)?.map(Bit).collect();
        builder.check_drivable(&bits, line)?;
        if self.nesting == 0 {
            *target = bits;
            return Ok(());
        }
        if let Some(&bit) = bits.iter().find(|&&bit| !listed.insert(bit)) {
            return Err(error(
                line,
                format!(
                    "`{}` is listed twice on the left of an assignment",
                    builder.bit_name(bit)
                ),
            ));
        }
        target.extend(bits);
        Ok(())
    }

    /// Reads a continuous Boolean expression and resolves it to the `width`
    /// bits of its target, from the most significant end: every operand is
    /// extended with zeros to the width of the context before an operator
    /// is applied to it, and the bits of the expression above the target
    /// are cut, as a continuous assignment does.
    fn expression(
        &mut self,
        builder: &ModuleBuilder<'a>,
        width: usize,
    ) -> Result<Vec<BitExpr>, VerilogError> {
        let line = self.token.line;
        let expr = self.conditional(builder)?;
        if self.token.kind == TokenKind::Op {
            return Err(self.unsupported_operator());
        }
        if expr.expands {
            self.charge(line, expr.terms.saturating_mul(width as u64))?;
        }
        Ok((0..width)
            .rev()
            .map(|from_right| expr.bit(from_right))
            .collect())
    }

    fn unsupported_operator(&self) -> VerilogError {
        self.error(format!(
            "the operator `{}` is not supported in a continuous assignment",
            self.token.text
        ))
    }

    /// Rejects an expression whose bits are deeper than the bound.
    fn bounded(&self, expr: Expr) -> Result<Expr, VerilogError> {
        if expr.height > MAX_EXPR_HEIGHT {
            return Err(self.error(format!(
                "an expression is more than {MAX_EXPR_HEIGHT} operators deep"
            )));
        }
        Ok(expr)
    }

    /// Reads one expression: `condition ? then : otherwise`, which associates
    /// to the right, or what binds tighter.
    ///
    /// The open parentheses, conditionals and concatenations are kept on a
    /// stack of their own rather than in recursion, so the depth of a source
    /// takes no call stack.
    fn conditional(&mut self, builder: &impl NetScope) -> Result<Expr, VerilogError> {
        let mut open: Vec<Open> = Vec::new();
        let mut chain = Chain::default();
        loop {
            // An operand, or what opens one.
            if self.eat("~")? {
                if self.at("~") {
                    return Err(self.error("a `~` directly after `~` needs parentheses"));
                }
                chain.negate = true;
            }
            if self.at("(") {
                self.deepen()?;
                self.advance()?;
                open.push(Open::Parenthesis(mem::take(&mut chain)));
                continue;
            }
            if self.at("{") {
                let line = self.token.line;
                self.open_braces()?;
                let count = self.replication_count()?;
                if count.is_some() {
                    if !self.at("{") {
                        return Err(self.error("expected `{` after a replication count"));
                    }
                    self.open_braces()?;
                }
                open.push(Open::Concatenation {
                    enclosing: mem::take(&mut chain),
                    line,
                    count,
                    items: Vec::new(),
                    width: 0,
                });
                continue;
            }
            let mut operand = self.leaf(builder)?;
            // The operand, and whatever it closes, up to where another one
            // is wanted.
            loop {
                if mem::take(&mut chain.negate) {
                    operand = self.bounded(Expr::not(operand))?;
                }
                chain.ands.push(operand);
                if self.eat("&")? {
                    break;
                }
                let ands = mem::take(&mut chain.ands);
                chain.xors.push(self.chain(BinaryOp::And, ands, false)?);
                // XNOR complements XOR, so a chain of them is the XOR of
                // its operands, complemented once for each XNOR.
                let xnor = self.eat("^~")? || self.eat("~^")?;
                if xnor || self.eat("^")? {
                    chain.complemented ^= xnor;
                    break;
                }
                let xors = mem::take(&mut chain.xors);
                let complemented = mem::take(&mut chain.complemented);
                chain
                    .ors
                    .push(self.chain(BinaryOp::Xor, xors, complemented)?);
                if self.eat("|")? {
                    break;
                }
                let ors = mem::take(&mut chain.ors);
                let mut value = self.chain(BinaryOp::Or, ors, false)?;
                if self.at("?") {
                    self.deepen()?;
                    self.advance()?;
                    open.push(Open::Then(value));
                    break;
                }
                // `value` is a whole expression: close what it completes.
                let closed = loop {
                    match open.pop() {
                        None => return Ok(value),
                        Some(Open::Then(condition)) => {
                            if !self.at(":") {
                                return Err(self.error("expected `:` in a conditional expression"));
                            }
                            self.advance()?;
                            open.push(Open::Otherwise(condition, value));
                            break None;
                        }
                        Some(Open::Otherwise(condition, then)) => {
                            self.depth -= 1;
                            value = self.bounded(Expr::conditional(condition, then, value))?;
                        }
                        Some(Open::Parenthesis(enclosing)) => {
                            self.expect(")")?;
                            self.depth -= 1;
                            chain = enclosing;
                            break Some(value);
                        }
                        Some(Open::Concatenation {
                            enclosing,
                            line,
                            count,
                            mut items,
                            mut width,
                        }) => {
                            width += value.width;
                            check_width(line, width)?;
                            items.push(value);
                            if self.at("{") {
                                return Err(self.error(COUNT));
                            }
                            if self.token.kind == TokenKind::Op {
                                return Err(self.unsupported_operator());
                            }
                            if self.eat(",")? {
                                open.push(Open::Concatenation {
                                    enclosing,
                                    line,
                                    count,
                                    items,
                                    width,
                                });
                                break None;
                            }
                            self.close_braces()?;
                            let mut joined = Expr::concat(items);
                            if let Some(count) = count {
                                let width = replicated_width(line, count, width)?;
                                joined = Expr::repeat(joined, width);
                                self.close_braces()?;
                            }
                            chain = enclosing;
                            break Some(joined);
                        }
                    }
                };
                match closed {
                    Some(closed) => operand = closed,
                    None => break,
                }
            }
        }
    }

    /// The expression of one chain of operands.
    fn chain(
        &self,
        op: BinaryOp,
        operands: Vec<Expr>,
        complemented: bool,
    ) -> Result<Expr, VerilogError> {
        let joined = Expr::balanced(op, operands);
        self.bounded(if complemented {
            Expr::not(joined)
        } else {
            joined
        })
    }

    /// Reads an operand that holds no other: a net reference or a constant.
    fn leaf(&mut self, builder: &impl NetScope) -> Result<Expr, VerilogError> {
        if self.token.kind == TokenKind::Number {
            return Ok(Expr::constant(self.constant()?));
        }
        if self.token.kind == TokenKind::Ident {
            return Ok(Expr::nets(self.net_reference(builder)?));
        }
        if self.token.kind == TokenKind::Op {
            return Err(self.unsupported_operator());
        }
        Err(self.error("expected an operand"))
    }

    /// Reads the `{` of a concatenation in an expression, which counts both
    /// against the concatenations and against the nesting of the expression.
    fn open_braces(&mut self) -> Result<(), VerilogError> {
        // The bound on concatenations is reported before that on nesting.
        if self.nesting < MAX_CONCAT_DEPTH {
            self.deepen()?;
        }
        self.open_concatenation()
    }

    /// Reads the `}` that [`Parser::open_braces`] matches.
    fn close_braces(&mut self) -> Result<(), VerilogError> {
        self.expect("}")?;
        self.nesting -= 1;
        self.depth -= 1;
        Ok(())
    }

    fn gate_instance(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let gate = self.advance()?;
        let gate = Gate::parse(gate.text).expect("the keyword of a gate");
        if self.at("#") {
            return Err(self.error("gate delays and drive strength are not supported"));
        }
        loop {
            self.gate_terminals(builder, gate)?;
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(";").map(|_| ())
    }

    /// Reads one instance of a gate statement: an optional name and the
    /// terminals in parentheses.
    fn gate_terminals(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        gate: Gate,
    ) -> Result<(), VerilogError> {
        let name = match self.token.kind {
            TokenKind::Ident => {
                let line = self.token.line;
                let name = self.identifier("expected an instance name")?;
                builder.instance(name, line)?;
                Some(name.to_owned())
            }
            _ => None,
        };
        let line = self.token.line;
        self.expect("(")?;
        let mut terminals = Vec::new();
        let mut replicated = Vec::new();
        loop {
            self.replication = false;
            terminals.push(self.single_bit(builder, "a gate terminal")?);
            replicated.push(self.replication);
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(")")?;
        // A gate that combines its inputs drives its first terminal from the
        // rest; a `not` or a `buf` drives every terminal but the last from
        // the last (IEEE Std 1364-2005, 7.2 and 7.3).
        let split = if gate.combines_inputs() {
            terminals.split_at_checked(1)
        } else {
            terminals.split_at_checked(terminals.len().saturating_sub(1))
        };
        let (outputs, inputs) = match split {
            Some((outputs, inputs)) if !outputs.is_empty() && !inputs.is_empty() => {
                (outputs, inputs)
            }
            _ => {
                return Err(error(
                    line,
                    format!(
                        "a `{}` instance has {}",
                        gate.name(),
                        if gate.combines_inputs() {
                            "an output and at least one input"
                        } else {
                            "at least one output and one input"
                        }
                    ),
                ))
            }
        };
        // The outputs are the first terminals.
        if replicated[..outputs.len()].contains(&true) {
            return Err(error(
                line,
                format!(
                    "a replication cannot be on an output of a `{}` instance",
                    gate.name()
                ),
            ));
        }
        let outputs = outputs
            .iter()
            .map(|&terminal| match terminal {
                Signal::Net(bit) => Ok(bit),
                Signal::Const(_) => Err(error(
                    line,
                    format!("a `{}` instance cannot drive a constant", gate.name()),
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        builder.check_drivable(&outputs, line)?;
        builder.connections.push(Connection::Gate {
            name,
            gate,
            outputs,
            inputs: inputs.to_vec(),
        });
        Ok(())
    }

    fn cell_instance(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        cell: &'a str,
    ) -> Result<(), VerilogError> {
        self.advance()?;
        self.instance_parameters()?;
        loop {
            self.named_instance(builder, cell)?;
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(";").map(|_| ())
    }

    /// Reads one instance of a cell statement: its name and its
    /// connections, by name or by position. Every pin may be left
    /// unconnected, written `()`, and a pin named with empty brackets is
    /// unconnected too (IEEE Std 1364-2005, 12.2.2). A connection by
    /// position is one entry per term in the parentheses, an empty term
    /// included; the port each stands for is the module's to say.
    fn named_instance(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        cell: &str,
    ) -> Result<(), VerilogError> {
        let name_line = self.token.line;
        let name = self.identifier(&format!(
            "expected an instance name after the cell type `{cell}`"
        ))?;
        builder.instance(name, name_line)?;
        if self.at("[") {
            return Err(self.error("instance arrays are not supported"));
        }
        self.instance_parameters()?;
        self.expect("(")?;
        self.attributes()?;
        if self.eat(")")? {
            builder.connections.push(Connection::Instance {
                name: name.to_owned(),
                cell: cell.to_owned(),
                pins: Vec::new(),
            });
            return Ok(());
        }
        if self.at(".") {
            self.named_pins(builder, name, cell)
        } else {
            self.positional_pins(builder, name, cell)
        }
    }

    /// Reads the named pin connections of instance `name` of `cell`, up to
    /// the closing bracket.
    fn named_pins(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        name: &str,
        cell: &str,
    ) -> Result<(), VerilogError> {
        let mut pins: Vec<PinConnection> = Vec::new();
        loop {
            self.expect(".")?;
            if self.at("*") {
                return Err(self.error("the wildcard connection `.*` is not supported"));
            }
            let pin_line = self.token.line;
            let pin = self.identifier("expected a pin name after `.`")?;
            self.expect("(")?;
            self.replication = false;
            // A pin with empty brackets is unconnected: it holds no bit.
            let bits = if self.at(")") {
                Vec::new()
            } else {
                self.connection(builder)?
            };
            self.expect(")")?;
            if pins.iter().any(|binding| binding.pin == pin) {
                return Err(error(
                    pin_line,
                    format!("the pin `{pin}` is connected twice on instance `{name}`"),
                ));
            }
            if self.replication {
                let key = (name.to_owned(), PinKey::Named(pin.to_owned()));
                builder.replicated.insert(key, pin_line);
            }
            pins.push(PinConnection {
                pin: pin.to_owned(),
                bits,
            });
            if !self.eat(",")? {
                break;
            }
            self.attributes()?;
        }
        self.expect(")")?;
        builder.connections.push(Connection::Instance {
            name: name.to_owned(),
            cell: cell.to_owned(),
            pins,
        });
        Ok(())
    }

    /// Reads the connections by position of instance `name` of `cell`, in
    /// the order they are written, up to the closing bracket.
    fn positional_pins(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        name: &str,
        cell: &str,
    ) -> Result<(), VerilogError> {
        let mut ports: Vec<Option<Vec<Signal>>> = Vec::new();
        loop {
            // An empty term, a comma or a closing bracket right after
            // another, connects nothing.
            let line = self.token.line;
            self.replication = false;
            let term = if self.at(",") || self.at(")") {
                None
            } else {
                Some(self.connection(builder)?)
            };
            if self.replication {
                let key = (name.to_owned(), PinKey::Position(ports.len()));
                builder.replicated.insert(key, line);
            }
            ports.push(term);
            if !self.eat(",")? {
                break;
            }
            self.attributes()?;
        }
        self.expect(")")?;
        builder.connections.push(Connection::Positional {
            name: name.to_owned(),
            cell: cell.to_owned(),
            ports,
        });
        Ok(())
    }

    fn instance_parameters(&mut self) -> Result<(), VerilogError> {
        if self.at("#") {
            return Err(self.error("instance parameter values are not supported"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_child_property_is_collected_from_a_module_that_can_be_black_boxed() {
        let design = Design::parse(
            "module top (input clk, input a, output y);
                leaf u (clk, a, y);
            endmodule
            module leaf (input ck, input a, output y);
                assign y = a;
                p: assert property (@(posedge ck) y);
            endmodule",
        )
        .unwrap();
        let top = design.module("top").unwrap();

        let comparison = design.flattened(top, &["leaf"]).unwrap();
        assert!(comparison.assertions().is_empty());
        assert!(matches!(
            comparison.connections(),
            [Connection::Instance { name, cell, .. }] if name == "u" && cell == "leaf"
        ));

        let checked = design.flattened_with_assertions(top).unwrap();
        let [assertion] = checked.assertions() else {
            panic!("expected one assertion from the expanded leaf");
        };
        assert_eq!(assertion.instance.as_deref(), Some("u"));
        let expansion = &checked.expansions()[assertion.expansion.unwrap()];
        let local_clock = expansion.net("ck").unwrap().bits().next().unwrap();
        let top_clock = top.net("clk").unwrap().bits().next().unwrap();
        assert_eq!(
            expansion.bits[local_clock.index() as usize],
            Signal::Net(top_clock)
        );
    }

    #[test]
    fn declarations_and_defaults_leave_the_flattened_netlist_as_it_is() {
        let with = "module top (input clk, input a, output y);
                leaf u (clk, a, y);
                default clocking @(posedge clk); endclocking
            endmodule
            module leaf (input ck, input a, output y);
                sequence s; a; endsequence : s
                property p; @(posedge ck) s; endproperty
                default clocking cb @(posedge ck); endclocking : cb
                default disable iff !a;
                assign y = a;
                assert property (p);
            endmodule";
        let without = "module top (input clk, input a, output y);
                leaf u (clk, a, y);


            endmodule
            module leaf (input ck, input a, output y);




                assign y = a;

            endmodule";
        let flat = |source: &str| {
            let design = Design::parse(source).unwrap();
            design
                .flattened(design.module("top").unwrap(), &[])
                .unwrap()
        };
        assert_eq!(flat(with), flat(without));
        let design = Design::parse(with).unwrap();
        assert_eq!(design.module("leaf").unwrap().declarations().len(), 4);
    }

    fn bound(source: &str, limits: FlattenLimits) -> Vec<(FlattenErrorKind, String)> {
        let design = Design::parse(source).unwrap();
        let top = design.module("top").unwrap();
        match design.flattened_within(top, limits, &[], FlattenMode::Netlist) {
            Ok(_) => Vec::new(),
            Err(errors) => errors
                .into_iter()
                .map(|error| (error.kind, error.name))
                .collect(),
        }
    }

    #[test]
    fn bounds_an_expansion_that_declares_no_new_bit() {
        // Every port is connected, so no level adds a bit, and each level
        // doubles the instances.
        let source = "module top (input i); b u (.i(i)); endmodule
            module b (input i); c u (.i(i)); c v (.i(i)); endmodule
            module c (input i); d u (.i(i)); d v (.i(i)); endmodule
            module d (input i); endmodule";
        assert_eq!(bound(source, FlattenLimits::default()), []);
        let limits = FlattenLimits {
            objects: 12,
            ..FlattenLimits::default()
        };
        let errors = bound(source, limits);
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].0, FlattenErrorKind::Bound);
    }

    #[test]
    fn bounds_the_bits_of_all_the_nets_of_one_instance() {
        // Either bus of `a` fits the limit and the two together do not; a
        // bus joined to a port adds no bit.
        let source = "module top (input [7:0] i); a u (.p(i)); endmodule
            module a (input [7:0] p); wire [7:0] v; wire [7:0] w; endmodule";
        let limits = |bits| FlattenLimits {
            bits,
            ..FlattenLimits::default()
        };
        assert_eq!(bound(source, limits(24)), []);
        assert_eq!(
            bound(source, limits(23)),
            [(FlattenErrorKind::Bound, "u".to_owned())]
        );
    }

    #[test]
    fn bounds_the_maps_of_the_modules_expanded_together() {
        // Every port is joined to the same bus, so no level adds a bit, and
        // the map of each still holds every bit of its module.
        let source = "module top (input [7:0] i); a u (.p(i), .q(i), .r(i)); endmodule
            module a (input [7:0] p, input [7:0] q, input [7:0] r);
              b u (.p(p)); b v (.p(q));
            endmodule
            module b (input [7:0] p); endmodule";
        let within = |mapped| {
            bound(
                source,
                FlattenLimits {
                    mapped,
                    ..FlattenLimits::default()
                },
            )
        };
        // 24 bits of `a` and 8 of one `b` at a time: the second `b` takes
        // the room the first gave back.
        assert_eq!(within(32), []);
        assert_eq!(within(31), [(FlattenErrorKind::Bound, "u.u".to_owned())]);
        assert_eq!(within(23), [(FlattenErrorKind::Bound, "u".to_owned())]);
    }

    #[test]
    fn bounds_the_depth_of_an_expansion() {
        let source = "module top (); a u (); endmodule
            module a (); b u (); endmodule
            module b (); c u (); endmodule
            module c (); endmodule";
        let within = |depth| {
            bound(
                source,
                FlattenLimits {
                    depth,
                    ..FlattenLimits::default()
                },
            )
        };
        assert_eq!(within(3), []);
        assert_eq!(within(2), [(FlattenErrorKind::Bound, "u.u.u".to_owned())]);
    }

    #[test]
    fn stops_a_long_chain_of_modules_before_the_stack_runs_out() {
        let mut source = "module top (); m0 u (); endmodule\n".to_owned();
        for level in 0..20_000 {
            source.push_str(&format!(
                "module m{level} (); m{} u (); endmodule\n",
                level + 1
            ));
        }
        source.push_str("module m20000 (); endmodule");
        let errors = bound(&source, FlattenLimits::default());
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].0, FlattenErrorKind::Bound);
    }
}
