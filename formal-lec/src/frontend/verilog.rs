//! Structural Verilog reader: modules, nets, gate primitives, cell instances
//! and continuous Boolean assignments, resolved to single bits.
//!
//! Written from the published Verilog hardware description language (IEEE
//! Std 1364: the module declaration with an ANSI or a plain port list, the
//! `input`, `output` and `wire` declarations and their `[msb:lsb]` ranges,
//! the built-in gate primitives `and`, `or`, `nand`, `nor`, `xor`, `xnor`,
//! `not` and `buf`, module instances with named port connections, and
//! continuous assignments over the bitwise Boolean operators `~`, `&`, `^`,
//! `^~` and `|`, which bind in that order, and parentheses).
//!
//! The reader keeps what equivalence checking needs: module, port, net and
//! instance names; the declared range of every bus, ascending or descending;
//! and, for every connection, the single bits it joins in source order. A
//! cell instance keeps its cell type and named pin bindings unresolved, so
//! that a later stage can bind them to a library model.
//!
//! Every bit of a module is one [`Bit`]. Bits are numbered per module: each
//! net takes the next bits in declaration order, from its left range bound
//! to its right, so a scalar is one bit and `wire [7:0] w` takes `w[7]`
//! first and `w[0]` last. Every reference in the module body is checked
//! against the declarations before a [`Design`] is returned: a net that is
//! not declared, a bit or slice outside its net's range, a slice that runs
//! against the declared direction, a select on a scalar, a duplicate net or
//! pin, a driven input and every construct outside the grammar above are
//! reported at their line, and nothing is returned.
//!
//! ```
//! use formal_lec::frontend::verilog::{Connection, Design, Gate};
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
//! assert_eq!(*inputs, [module.net("a").unwrap().bits().next().unwrap()]);
//! ```

use std::collections::{BTreeMap, BTreeSet};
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

    /// Whether the first terminal is the output and the rest the inputs;
    /// `not` and `buf` take one input after their single output instead.
    fn output_first(self) -> bool {
        !matches!(self, Gate::Not | Gate::Buf)
    }
}

/// A Boolean function of single bits: one bit of a continuous assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BitExpr {
    /// The constant `1'b0` or `1'b1`, or a bit beyond the width of an
    /// operand, which a continuous assignment extends with zeros.
    Const(bool),
    /// A bit of a net.
    Net(Bit),
    Not(Box<BitExpr>),
    And(Box<BitExpr>, Box<BitExpr>),
    Or(Box<BitExpr>, Box<BitExpr>),
    Xor(Box<BitExpr>, Box<BitExpr>),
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
    /// The bits connected to the pin, from the most significant end.
    pub bits: Vec<Bit>,
}

/// One statement in the body of a module that joins bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Connection {
    /// An instance of a built-in gate primitive. `inputs` keeps the
    /// terminals in source order after the output.
    Gate {
        /// The instance name, when the instance has one.
        name: Option<String>,
        gate: Gate,
        output: Bit,
        inputs: Vec<Bit>,
    },
    /// An instance of a named cell, its pins bound by name.
    Instance {
        name: String,
        /// The cell type, left for a library model to resolve.
        cell: String,
        /// The pin connections in source order.
        pins: Vec<PinConnection>,
    },
    /// A continuous assignment, one entry per driven bit from its most
    /// significant end.
    Assign { assignments: Vec<Assignment> },
}

/// One parsed module: its nets, its ports and its connections.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    name: String,
    nets: Vec<Net>,
    ports: Vec<u32>,
    connections: Vec<Connection>,
    bits: u32,
}

impl Module {
    /// The name in the module declaration.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Every net in declaration order: the ports of an ANSI header first,
    /// then each declaration of the body.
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
}

impl Design {
    /// Reads every module of `source`. Each reference in a module body is
    /// resolved against that module's declarations, and the first construct
    /// outside the grammar, or the first malformed or unresolved reference,
    /// stops the read at its line.
    pub fn parse(text: &str) -> Result<Self, VerilogError> {
        Parser::new(text.strip_prefix('\u{feff}').unwrap_or(text))?.design()
    }

    /// The modules in source order.
    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    /// The module declared with `name`.
    pub fn module(&self, name: &str) -> Option<&Module> {
        self.modules.iter().find(|module| module.name == name)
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

fn error(line: usize, message: impl Into<String>) -> VerilogError {
    VerilogError {
        line,
        message: message.into(),
    }
}

/// The bits a reference to `net` selects, or `None` when it selects none:
/// a select on a scalar, an index outside the declared range, or a slice
/// that runs against the declared direction.
fn select(net: &Net, left: i32, right: Option<i32>) -> Option<Vec<Bit>> {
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
    Some(
        (0..count as u32)
            .map(|k| Bit(net.first + base + k))
            .collect(),
    )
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind {
    Ident,
    Number,
    Op,
    Punct,
    Eof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Token<'a> {
    kind: TokenKind,
    /// The text of an identifier, number, operator or punctuation.
    text: &'a str,
    /// The one-based line the token starts on.
    line: usize,
}

fn is_identifier_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

fn is_identifier_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'$')
}

fn is_operator(byte: u8) -> bool {
    matches!(
        byte,
        b'~' | b'!'
            | b'&'
            | b'|'
            | b'^'
            | b'='
            | b'<'
            | b'>'
            | b'+'
            | b'-'
            | b'*'
            | b'/'
            | b'%'
            | b'?'
    )
}

fn is_base(byte: u8) -> bool {
    matches!(byte, b'b' | b'o' | b'd' | b'h' | b'B' | b'O' | b'D' | b'H')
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

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
}

impl<'a> Lexer<'a> {
    fn next(&mut self) -> Result<Token<'a>, VerilogError> {
        loop {
            match self.bytes.get(self.pos) {
                None => {
                    return Ok(Token {
                        kind: TokenKind::Eof,
                        text: "",
                        line: self.line,
                    })
                }
                Some(b'\n') => {
                    self.line += 1;
                    self.pos += 1;
                }
                Some(byte) if byte.is_ascii_whitespace() => self.pos += 1,
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'/') => {
                    while !matches!(self.bytes.get(self.pos), None | Some(b'\n')) {
                        self.pos += 1;
                    }
                }
                Some(b'/') if self.bytes.get(self.pos + 1) == Some(&b'*') => {
                    let line = self.line;
                    self.pos += 2;
                    loop {
                        match self.bytes.get(self.pos) {
                            None => return Err(error(line, "unterminated comment")),
                            Some(b'*') if self.bytes.get(self.pos + 1) == Some(&b'/') => {
                                self.pos += 2;
                                break;
                            }
                            Some(b'\n') => {
                                self.line += 1;
                                self.pos += 1;
                            }
                            Some(_) => self.pos += 1,
                        }
                    }
                }
                Some(&byte) if is_identifier_start(byte) => {
                    let start = self.pos;
                    while matches!(self.bytes.get(self.pos), Some(&byte) if is_identifier_byte(byte))
                    {
                        self.pos += 1;
                    }
                    return Ok(self.token(TokenKind::Ident, start));
                }
                Some(&byte) if byte.is_ascii_digit() => return Ok(self.number()),
                Some(&byte) if is_operator(byte) => {
                    let start = self.pos;
                    while matches!(self.bytes.get(self.pos), Some(&byte) if is_operator(byte)) {
                        self.pos += 1;
                    }
                    return Ok(self.token(TokenKind::Op, start));
                }
                Some(&byte) if is_punctuation(byte) => {
                    let start = self.pos;
                    self.pos += 1;
                    return Ok(self.token(TokenKind::Punct, start));
                }
                Some(b'\\') => {
                    return Err(error(self.line, "an escaped identifier is not supported"))
                }
                Some(b'`') => {
                    return Err(error(self.line, "a compiler directive is not supported"))
                }
                Some(_) => {
                    let character = self.text[self.pos..].chars().next().unwrap_or_default();
                    return Err(error(
                        self.line,
                        format!("unexpected character U+{:04X}", character as u32),
                    ));
                }
            }
        }
    }

    /// The token that starts at `start` and ends where the lexer stopped.
    fn token(&self, kind: TokenKind, start: usize) -> Token<'a> {
        Token {
            kind,
            text: &self.text[start..self.pos],
            line: self.line,
        }
    }

    /// Reads a decimal number or a based literal such as `1'b0`.
    fn number(&mut self) -> Token<'a> {
        let start = self.pos;
        while matches!(self.bytes.get(self.pos), Some(&byte) if byte.is_ascii_digit() || byte == b'_')
        {
            self.pos += 1;
        }
        if matches!(
            self.bytes.get(self.pos),
            Some(b'\'') if matches!(self.bytes.get(self.pos + 1), Some(&byte) if is_base(byte))
        ) {
            self.pos += 2;
            while matches!(self.bytes.get(self.pos), Some(&byte) if is_based_digit(byte)) {
                self.pos += 1;
            }
        }
        self.token(TokenKind::Number, start)
    }
}

/// One operand bit of an expression under construction.
#[derive(Clone)]
enum Operand {
    Const(bool),
    Net(Bit),
    Expr(BitExpr),
}

impl From<Operand> for BitExpr {
    fn from(operand: Operand) -> Self {
        match operand {
            Operand::Const(value) => BitExpr::Const(value),
            Operand::Net(bit) => BitExpr::Net(bit),
            Operand::Expr(expr) => expr,
        }
    }
}

impl From<BitExpr> for Operand {
    fn from(expr: BitExpr) -> Self {
        match expr {
            BitExpr::Const(value) => Operand::Const(value),
            BitExpr::Net(bit) => Operand::Net(bit),
            other => Operand::Expr(other),
        }
    }
}

/// The operand bits of an expression, from its most significant end.
struct Value(Vec<Operand>);

impl Value {
    /// The operand bit `from_right` bits from the least significant end, zero
    /// beyond the expression's width as a continuous assignment extends an
    /// operand.
    fn at(&self, from_right: usize) -> Operand {
        self.0
            .len()
            .checked_sub(1 + from_right)
            .and_then(|position| self.0.get(position).cloned())
            .unwrap_or(Operand::Const(false))
    }

    fn unary(self, wrap: impl Fn(BitExpr) -> BitExpr) -> Self {
        Value(
            self.0
                .into_iter()
                .map(|operand| Operand::Expr(wrap(operand.into())))
                .collect(),
        )
    }

    /// Applies a bitwise operator operand bit by operand bit, aligned at the
    /// least significant end of the wider one.
    fn binary(self, right: Self, wrap: impl Fn(BitExpr, BitExpr) -> BitExpr) -> Self {
        let width = self.0.len().max(right.0.len());
        Value(
            (0..width)
                .map(|position| {
                    let from_right = width - 1 - position;
                    Operand::Expr(wrap(
                        self.at(from_right).into(),
                        right.at(from_right).into(),
                    ))
                })
                .collect(),
        )
    }

    /// Fits the expression to `width` bits: extended with zeros at its most
    /// significant end when narrower, cut there when wider.
    fn resize(self, width: usize) -> Vec<BitExpr> {
        let kept = &self.0[self.0.len().saturating_sub(width)..];
        let padding = vec![Operand::Const(false); width.saturating_sub(self.0.len())];
        padding
            .iter()
            .chain(kept)
            .cloned()
            .map(BitExpr::from)
            .collect()
    }
}

struct ModuleBuilder<'a> {
    name: String,
    /// Whether the ports were declared in the module header.
    ansi: bool,
    nets: Vec<Net>,
    index: BTreeMap<&'a str, u32>,
    /// The ports of a plain header: name and line, in port-list order.
    header: Vec<(&'a str, usize)>,
    ports: Vec<u32>,
    connections: Vec<Connection>,
    instances: BTreeSet<String>,
    bits: u32,
}

impl<'a> ModuleBuilder<'a> {
    fn new(name: &'a str, ansi: bool) -> Self {
        Self {
            name: name.to_owned(),
            ansi,
            nets: Vec::new(),
            index: BTreeMap::new(),
            header: Vec::new(),
            ports: Vec::new(),
            connections: Vec::new(),
            instances: BTreeSet::new(),
            bits: 0,
        }
    }

    fn net(&self, name: &str) -> Option<&Net> {
        self.index.get(name).map(|&net| &self.nets[net as usize])
    }

    /// Records the name of an instance, which is unique within a module.
    fn instance(&mut self, name: &str, line: usize) -> Result<(), VerilogError> {
        if !self.instances.insert(name.to_owned()) {
            return Err(error(
                line,
                format!("the instance `{name}` is declared twice"),
            ));
        }
        Ok(())
    }

    fn net_of(&self, bit: Bit) -> &Net {
        &self.nets[self.nets.partition_point(|net| net.first <= bit.index()) - 1]
    }

    /// Declares a net; a port also joins the port list.
    fn declare(
        &mut self,
        name: &'a str,
        range: Option<Range>,
        direction: Option<Direction>,
        line: usize,
    ) -> Result<(), VerilogError> {
        if self.index.contains_key(name) {
            return Err(error(line, format!("the net `{name}` is declared twice")));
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
        let net = u32::try_from(self.nets.len() - 1).expect("a net index fits in u32");
        self.index.insert(name, net);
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

    /// Reports an input among the bits a connection would drive.
    fn check_drivable(&self, bits: &[Bit], line: usize) -> Result<(), VerilogError> {
        if let Some(net) = bits
            .iter()
            .map(|&bit| self.net_of(bit))
            .find(|net| net.direction == Some(Direction::Input))
        {
            return Err(error(
                line,
                format!("the input `{}` cannot be driven", net.name()),
            ));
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
        })
    }
}

struct Parser<'a> {
    lexer: Lexer<'a>,
    token: Token<'a>,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str) -> Result<Self, VerilogError> {
        let mut lexer = Lexer {
            text,
            bytes: text.as_bytes(),
            pos: 0,
            line: 1,
        };
        let token = lexer.next()?;
        Ok(Self { lexer, token })
    }

    fn advance(&mut self) -> Result<Token<'a>, VerilogError> {
        let next = self.lexer.next()?;
        Ok(mem::replace(&mut self.token, next))
    }

    fn error(&self, message: impl Into<String>) -> VerilogError {
        error(self.token.line, message)
    }

    /// Whether the current token is `text`, an operator or punctuation.
    fn at(&self, text: &str) -> bool {
        self.token.text == text
    }

    /// The current token when it is the identifier `keyword`.
    fn at_keyword(&self, keyword: &str) -> bool {
        self.token.kind == TokenKind::Ident && self.token.text == keyword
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

    /// Reads the current identifier, or reports `message`.
    fn identifier(&mut self, message: &str) -> Result<&'a str, VerilogError> {
        if self.token.kind != TokenKind::Ident {
            return Err(self.error(message));
        }
        Ok(self.advance()?.text)
    }

    fn design(&mut self) -> Result<Design, VerilogError> {
        let mut modules: Vec<Module> = Vec::new();
        while self.token.kind != TokenKind::Eof {
            if !self.at_keyword("module") {
                return Err(self.error("expected `module`"));
            }
            let line = self.token.line;
            let module = self.module()?;
            if modules.iter().any(|other| other.name() == module.name()) {
                return Err(error(
                    line,
                    format!("the module `{}` is defined twice", module.name()),
                ));
            }
            modules.push(module);
        }
        Ok(Design { modules })
    }

    fn module(&mut self) -> Result<Module, VerilogError> {
        self.advance()?;
        let name = self.identifier("expected a module name after `module`")?;
        if self.at("#") {
            return Err(self.error("a module parameter list is not supported"));
        }
        let mut builder = ModuleBuilder::new(name, self.ansi_header());
        if self.at("(") {
            self.port_list(&mut builder)?;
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

    /// Whether the port list after `(` declares its ports, as an ANSI
    /// header does, rather than only naming them.
    fn ansi_header(&self) -> bool {
        if !self.at("(") {
            return false;
        }
        let mut probe = Lexer {
            text: self.lexer.text,
            bytes: self.lexer.bytes,
            pos: self.lexer.pos,
            line: self.lexer.line,
        };
        matches!(
            probe.next(),
            Ok(Token {
                kind: TokenKind::Ident,
                text: "input" | "output" | "inout",
                ..
            })
        )
    }

    fn port_list(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        self.expect("(")?;
        if self.eat(")")? {
            return Ok(());
        }
        if builder.ansi {
            self.ansi_ports(builder)
        } else {
            self.plain_ports(builder)
        }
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
            let line = self.token.line;
            let direction = self.direction()?;
            self.net_type()?;
            let range = self.range()?;
            loop {
                let name = self.identifier("expected a port name")?;
                builder.declare(name, range, Some(direction), line)?;
                builder.ports.push(builder.index[name]);
                // A comma followed by a direction starts the next port
                // declaration; anything else is another name or the end.
                if !self.eat(",")? {
                    return self.expect(")").map(|_| ());
                }
                if self.is_direction() {
                    break;
                }
            }
        }
    }

    fn is_direction(&self) -> bool {
        self.token.kind == TokenKind::Ident
            && matches!(self.token.text, "input" | "output" | "inout")
    }

    fn direction(&mut self) -> Result<Direction, VerilogError> {
        let token = self.advance()?;
        match token.text {
            "input" if token.kind == TokenKind::Ident => Ok(Direction::Input),
            "output" if token.kind == TokenKind::Ident => Ok(Direction::Output),
            "inout" if token.kind == TokenKind::Ident => {
                Err(error(token.line, "`inout` ports are not supported"))
            }
            _ => Err(error(token.line, "expected `input` or `output`")),
        }
    }

    /// Consumes the `wire` net type, and rejects every other type.
    fn net_type(&mut self) -> Result<(), VerilogError> {
        if self.at_keyword("wire") {
            self.advance()?;
        } else if self.token.kind == TokenKind::Ident && BEHAVIORAL.contains(&self.token.text) {
            return Err(self.error(format!(
                "the `{}` type is not supported; nets are `wire`",
                self.token.text
            )));
        }
        Ok(())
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
        if !token
            .text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || byte == b'_')
        {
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
        if self.token.kind != TokenKind::Ident {
            return Err(self.error("expected a declaration, an instance or `assign`"));
        }
        match self.token.text {
            "input" | "output" | "inout" => self.port_declaration(builder),
            "wire" => self.wire_declaration(builder),
            "assign" => self.assignment(builder),
            keyword if Gate::parse(keyword).is_some() => self.gate_instance(builder),
            keyword if UNSUPPORTED_GATES.contains(&keyword) => {
                Err(self.error(format!("the `{keyword}` primitive is not supported")))
            }
            keyword if BEHAVIORAL.contains(&keyword) => {
                Err(self.error(format!("`{keyword}` is not part of a structural netlist")))
            }
            cell => self.cell_instance(builder, cell),
        }
    }

    fn port_declaration(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let line = self.token.line;
        let direction = self.direction()?;
        self.net_type()?;
        let range = self.range()?;
        self.declaration_names(builder, range, Some(direction), line)
    }

    fn wire_declaration(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let line = self.token.line;
        self.advance()?;
        self.net_type()?;
        let range = self.range()?;
        self.declaration_names(builder, range, None, line)
    }

    /// Reads `name, name, ... ;` and declares each name.
    fn declaration_names(
        &mut self,
        builder: &mut ModuleBuilder<'a>,
        range: Option<Range>,
        direction: Option<Direction>,
        line: usize,
    ) -> Result<(), VerilogError> {
        loop {
            let name = self.identifier("expected a net name")?;
            if direction.is_some() {
                builder.body_port(name, line)?;
            }
            builder.declare(name, range, direction, line)?;
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(";").map(|_| ())
    }

    /// Reads a reference to a declared net: a name with an optional bit or
    /// slice select, resolved to its bits from the most significant end.
    fn net_reference(&mut self, builder: &ModuleBuilder<'a>) -> Result<Vec<Bit>, VerilogError> {
        let line = self.token.line;
        let name = self.identifier("expected a net name")?;
        let net = builder
            .net(name)
            .ok_or_else(|| error(line, format!("unresolved reference to net `{name}`")))?;
        if !self.eat("[")? {
            return Ok(net.bits().collect());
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

    /// Reads a connection: a net reference, or a concatenation of them.
    fn connection(&mut self, builder: &ModuleBuilder<'a>) -> Result<Vec<Bit>, VerilogError> {
        if !self.eat("{")? {
            return self.net_reference(builder);
        }
        let mut bits = Vec::new();
        loop {
            bits.extend(self.connection(builder)?);
            if !self.eat(",")? {
                break;
            }
        }
        self.expect("}")?;
        Ok(bits)
    }

    /// Reads a connection that must denote exactly one bit.
    fn single_bit(&mut self, builder: &ModuleBuilder<'a>, what: &str) -> Result<Bit, VerilogError> {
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
        let line = self.token.line;
        if self.at("{") {
            return Err(self.error("a concatenation is not supported on the left of an assignment"));
        }
        let target = self.net_reference(builder)?;
        builder.check_drivable(&target, line)?;
        self.expect("=")?;
        let source = self.expression(builder, target.len())?;
        self.expect(";")?;
        builder.connections.push(Connection::Assign {
            assignments: target
                .into_iter()
                .zip(source)
                .map(|(target, source)| Assignment { target, source })
                .collect(),
        });
        Ok(())
    }

    /// Reads a continuous Boolean expression and resolves it to `width`
    /// bits from the most significant end: a wider expression is cut and a
    /// narrower one extended with zeros, as a continuous assignment does.
    fn expression(
        &mut self,
        builder: &ModuleBuilder<'a>,
        width: usize,
    ) -> Result<Vec<BitExpr>, VerilogError> {
        let value = self.or_expr(builder)?;
        if self.token.kind == TokenKind::Op {
            return Err(self.error(format!(
                "the operator `{}` is not supported in a continuous assignment",
                self.token.text
            )));
        }
        Ok(value.resize(width))
    }

    fn or_expr(&mut self, builder: &ModuleBuilder<'a>) -> Result<Value, VerilogError> {
        let mut left = self.xor_expr(builder)?;
        while self.eat("|")? {
            let right = self.xor_expr(builder)?;
            left = left.binary(right, |l, r| BitExpr::Or(Box::new(l), Box::new(r)));
        }
        Ok(left)
    }

    fn xor_expr(&mut self, builder: &ModuleBuilder<'a>) -> Result<Value, VerilogError> {
        let mut left = self.and_expr(builder)?;
        loop {
            let xnor = self.eat("^~")? || self.eat("~^")?;
            let xor = !xnor && self.eat("^")?;
            if !xnor && !xor {
                return Ok(left);
            }
            let right = self.and_expr(builder)?;
            left = left.binary(right, |l, r| {
                let xor = BitExpr::Xor(Box::new(l), Box::new(r));
                if xnor {
                    BitExpr::Not(Box::new(xor))
                } else {
                    xor
                }
            });
        }
    }

    fn and_expr(&mut self, builder: &ModuleBuilder<'a>) -> Result<Value, VerilogError> {
        let mut left = self.unary_expr(builder)?;
        while self.eat("&")? {
            let right = self.unary_expr(builder)?;
            left = left.binary(right, |l, r| BitExpr::And(Box::new(l), Box::new(r)));
        }
        Ok(left)
    }

    fn unary_expr(&mut self, builder: &ModuleBuilder<'a>) -> Result<Value, VerilogError> {
        if self.eat("~")? {
            let operand = self.unary_expr(builder)?;
            return Ok(operand.unary(|operand| BitExpr::Not(Box::new(operand))));
        }
        self.primary(builder)
    }

    fn primary(&mut self, builder: &ModuleBuilder<'a>) -> Result<Value, VerilogError> {
        if self.eat("(")? {
            let value = self.or_expr(builder)?;
            self.expect(")")?;
            return Ok(value);
        }
        if self.token.kind == TokenKind::Number {
            let token = self.advance()?;
            return match token.text.to_ascii_uppercase().as_str() {
                "1'B0" => Ok(Value(vec![Operand::Const(false)])),
                "1'B1" => Ok(Value(vec![Operand::Const(true)])),
                _ => Err(error(
                    token.line,
                    format!(
                        "the constant {} is not supported; only 1'b0 and 1'b1 are",
                        token.text
                    ),
                )),
            };
        }
        if self.token.kind == TokenKind::Ident {
            let bits = self.net_reference(builder)?;
            return Ok(Value(bits.into_iter().map(Operand::Net).collect()));
        }
        if self.token.kind == TokenKind::Op {
            return Err(self.error(format!(
                "the operator `{}` is not supported in a continuous assignment",
                self.token.text
            )));
        }
        if self.at("{") {
            return Err(self.error("a concatenation is not supported in a continuous assignment"));
        }
        Err(self.error("expected an operand"))
    }

    fn gate_instance(&mut self, builder: &mut ModuleBuilder<'a>) -> Result<(), VerilogError> {
        let gate = self.advance()?;
        let gate = Gate::parse(gate.text).expect("the keyword of a gate");
        if self.at("#") {
            return Err(self.error("gate delays and drive strength are not supported"));
        }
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
        loop {
            terminals.push(self.single_bit(builder, "a gate terminal")?);
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(")")?;
        self.expect(";")?;
        let (output, inputs) = match terminals.as_slice() {
            [output, inputs @ ..] if gate.output_first() && !inputs.is_empty() => (*output, inputs),
            [output, input] if !gate.output_first() => (*output, std::slice::from_ref(input)),
            _ => {
                return Err(error(
                    line,
                    format!(
                        "a `{}` instance has {}",
                        gate.name(),
                        if gate.output_first() {
                            "an output and at least one input"
                        } else {
                            "one output and one input"
                        }
                    ),
                ))
            }
        };
        builder.check_drivable(std::slice::from_ref(&output), line)?;
        builder.connections.push(Connection::Gate {
            name,
            gate,
            output,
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
        let name_line = self.token.line;
        let name = self.identifier(&format!(
            "expected an instance name after the cell type `{cell}`"
        ))?;
        builder.instance(name, name_line)?;
        if self.at("[") {
            return Err(self.error("instance arrays are not supported"));
        }
        self.instance_parameters()?;
        let line = self.token.line;
        self.expect("(")?;
        if self.at(")") {
            return Err(error(
                line,
                format!("the instance `{name}` has no pin connections"),
            ));
        }
        if !self.at(".") {
            return Err(self.error("a cell instance needs named pin connections"));
        }
        let mut pins: Vec<PinConnection> = Vec::new();
        loop {
            self.expect(".")?;
            if self.at("*") {
                return Err(self.error("the wildcard connection `.*` is not supported"));
            }
            let pin_line = self.token.line;
            let pin = self.identifier("expected a pin name after `.`")?;
            self.expect("(")?;
            if self.at(")") {
                return Err(error(
                    self.token.line,
                    format!("the pin `{pin}` of instance `{name}` has no connection"),
                ));
            }
            let bits = self.connection(builder)?;
            self.expect(")")?;
            if pins.iter().any(|binding| binding.pin == pin) {
                return Err(error(
                    pin_line,
                    format!("the pin `{pin}` is connected twice on instance `{name}`"),
                ));
            }
            pins.push(PinConnection {
                pin: pin.to_owned(),
                bits,
            });
            if !self.eat(",")? {
                break;
            }
        }
        self.expect(")")?;
        self.expect(";")?;
        builder.connections.push(Connection::Instance {
            name: name.to_owned(),
            cell: cell.to_owned(),
            pins,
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
