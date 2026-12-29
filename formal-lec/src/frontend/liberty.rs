//! Liberty library reader: cell pin functions and sequential state models.
//!
//! Written from the published Liberty syntax (Si2, *Liberty Reference Manual*:
//! the group and attribute file syntax; the `library`, `cell`, `pin`, `ff`,
//! `latch` and `statetable` groups; the Boolean operators of the `function`
//! and `state_function` attributes).
//! Operator precedence, tightest first: NOT (`!` prefix or `'` postfix), XOR
//! (`^`), AND (`*`, `&`, or a blank between operands), OR (`+`, `|`);
//! parentheses group.
//!
//! The reader keeps what equivalence checking needs: cell and pin names, pin
//! directions and pin `function` expressions. The pin conditions `three_state`
//! and `x_function` specify when the pin is at high impedance or its value is
//! unknown, respectively. Each `ff` or `latch` group retains its state symbols
//! and the `next_state`, `clocked_on`, `clocked_on_also`, `data_in`, `enable`,
//! `clear` and `preset` expressions that are present.
//!
//! A `statetable` group of one internal node is read into the same model: a
//! latch when no input has edge values, and a flip-flop when one, its clock,
//! does. The state symbols are the node and, for its complement, the node
//! after `!`, a name no expression can read. Every combination of the inputs
//! and the node needs a row, and matching rows must agree. A pin's
//! `state_function` is its function. An output pin with an `internal_node`
//! and no function of its own is the node, complemented under
//! `inverted_output`. A table that is neither model, a second state
//! description beside it and an `input_map` are diagnostics.
//! Timing, power, and every other non-functional group or attribute are
//! skipped without a diagnostic.
//!
//! Every name read into an [`Expr`] is checked against the pins and state
//! symbols of its cell, so a [`Library`] that parsed holds only names that
//! [`Cell::resolve`] answers.
//!
//! ```
//! use formal_lec::frontend::liberty::{Direction, Expr, Library, Reference, Sequential};
//!
//! let library = Library::parse(
//!     r#"library ( demo ) {
//!         cell ( DFF ) {
//!             ff ( IQ, IQN ) { next_state : "D"; clocked_on : "CK"; clear : "RN"; }
//!             pin ( D ) { direction : input; }
//!             pin ( CK ) { direction : input; }
//!             pin ( RN ) { direction : input; }
//!             pin ( Q ) { direction : output; function : "IQ"; }
//!         }
//!     }"#,
//! )
//! .unwrap();
//! let cell = library.cell("DFF").unwrap();
//! assert_eq!(cell.pin("Q").unwrap().direction(), Some(Direction::Output));
//! assert!(matches!(cell.resolve("IQ"), Some(Reference::State(_))));
//! let [Sequential::FlipFlop { next_state: Some(next_state), .. }] = cell.sequential() else {
//!     panic!("DFF holds one flip-flop with a next_state");
//! };
//! assert_eq!(next_state.to_string(), "D");
//! assert!(matches!(Expr::parse("(A & B) ^ C").unwrap(), Expr::Xor(..)));
//! assert!(matches!(Expr::parse("A B ^ C").unwrap(), Expr::And(..)));
//! ```

use std::borrow::Cow;
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};
use std::{fmt, mem, str};

mod statetable;

/// A Boolean function over the pin and state names of a cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// The constant `0` or `1`.
    Const(bool),
    /// A pin or state symbol of the enclosing cell.
    Ref(String),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Xor(Box<Expr>, Box<Expr>),
}

/// Why a function expression could not be parsed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExprError {
    /// The zero-based byte offset in the expression where parsing stopped.
    pub offset: usize,
    pub message: &'static str,
}

impl fmt::Display for ExprError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at column {}", self.message, self.offset + 1)
    }
}

impl std::error::Error for ExprError {}

impl Expr {
    /// Parses a `function`-style expression. Names are identifiers; `!` and
    /// `'` complement, `*`, `&`, and a blank between operands intersect, `+`
    /// and `|` unite, `^` is exclusive OR, and `0` and `1` are constants.
    /// Operands that touch without an operator or a blank, as in `1A`, are
    /// malformed.
    pub fn parse(text: &str) -> Result<Self, ExprError> {
        let mut parser = ExprParser {
            text: text.as_bytes(),
            pos: 0,
            blank: false,
        };
        let expr = parser.or()?;
        if parser.peek().is_some() {
            return Err(parser.error("expected an operator or the end of the expression"));
        }
        Ok(expr)
    }

    /// Evaluates the function, asking `value` for each name it reads.
    pub fn evaluate(&self, value: impl Fn(&str) -> bool) -> bool {
        self.evaluate_with(&value)
    }

    fn evaluate_with(&self, value: &dyn Fn(&str) -> bool) -> bool {
        match self {
            Expr::Const(constant) => *constant,
            Expr::Ref(name) => value(name),
            Expr::Not(operand) => !operand.evaluate_with(value),
            Expr::And(left, right) => left.evaluate_with(value) && right.evaluate_with(value),
            Expr::Or(left, right) => left.evaluate_with(value) || right.evaluate_with(value),
            Expr::Xor(left, right) => left.evaluate_with(value) ^ right.evaluate_with(value),
        }
    }

    /// The names the function reads, sorted and without duplicates.
    pub fn supports(&self) -> BTreeSet<&str> {
        fn collect<'a>(expr: &'a Expr, names: &mut BTreeSet<&'a str>) {
            match expr {
                Expr::Const(_) => {}
                Expr::Ref(name) => {
                    names.insert(name);
                }
                Expr::Not(operand) => collect(operand, names),
                Expr::And(left, right) | Expr::Or(left, right) | Expr::Xor(left, right) => {
                    collect(left, names);
                    collect(right, names);
                }
            }
        }
        let mut names = BTreeSet::new();
        collect(self, &mut names);
        names
    }
}

/// Binding strength of an operator; a child prints in parentheses when weaker.
fn precedence(expr: &Expr) -> u8 {
    match expr {
        Expr::Or(..) => 0,
        Expr::And(..) => 1,
        Expr::Xor(..) => 2,
        Expr::Not(_) => 3,
        Expr::Const(_) | Expr::Ref(_) => 4,
    }
}

fn write_expr(expr: &Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        Expr::Const(value) => write!(f, "{}", u8::from(*value)),
        Expr::Ref(name) => f.write_str(name),
        Expr::Not(operand) => {
            f.write_str("!")?;
            write_operand(operand, 3, f)
        }
        Expr::And(left, right) => write_binary(left, right, "&", 1, f),
        Expr::Xor(left, right) => write_binary(left, right, "^", 2, f),
        Expr::Or(left, right) => write_binary(left, right, "|", 0, f),
    }
}

fn write_operand(operand: &Expr, operator: u8, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    if precedence(operand) < operator {
        f.write_str("(")?;
        write_expr(operand, f)?;
        f.write_str(")")
    } else {
        write_expr(operand, f)
    }
}

fn write_binary(
    left: &Expr,
    right: &Expr,
    operator: &str,
    binding: u8,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    write_operand(left, binding, f)?;
    write!(f, " {operator} ")?;
    write_operand(right, binding, f)
}

impl fmt::Display for Expr {
    /// Writes the function with `!`, `&`, `^`, and `|`, parenthesizing only
    /// where the precedence above would group differently.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_expr(self, f)
    }
}

fn is_name_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

fn is_name_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// Whether `byte` can open an operand, so that a blank before it ANDs.
fn starts_operand(byte: u8) -> bool {
    matches!(byte, b'!' | b'(' | b'0' | b'1') || is_name_start(byte)
}

struct ExprParser<'a> {
    text: &'a [u8],
    pos: usize,
    /// Whether a blank separates the byte at `pos` from the last one read.
    blank: bool,
}

impl ExprParser<'_> {
    /// The next byte, past any blank.
    fn peek(&mut self) -> Option<u8> {
        while matches!(self.text.get(self.pos), Some(byte) if byte.is_ascii_whitespace()) {
            self.pos += 1;
            self.blank = true;
        }
        self.text.get(self.pos).copied()
    }

    /// Reads the byte that `peek` returned.
    fn bump(&mut self) {
        self.pos += 1;
        self.blank = false;
    }

    fn error(&self, message: &'static str) -> ExprError {
        ExprError {
            offset: self.pos,
            message,
        }
    }

    fn or(&mut self) -> Result<Expr, ExprError> {
        let mut left = self.and()?;
        while let Some(b'+' | b'|') = self.peek() {
            self.bump();
            left = Expr::Or(Box::new(left), Box::new(self.and()?));
        }
        Ok(left)
    }

    fn and(&mut self) -> Result<Expr, ExprError> {
        let mut left = self.xor()?;
        loop {
            match self.peek() {
                Some(b'*' | b'&') => self.bump(),
                Some(byte) if self.blank && starts_operand(byte) => {}
                _ => return Ok(left),
            }
            left = Expr::And(Box::new(left), Box::new(self.xor()?));
        }
    }

    fn xor(&mut self) -> Result<Expr, ExprError> {
        let mut left = self.unary()?;
        while let Some(b'^') = self.peek() {
            self.bump();
            left = Expr::Xor(Box::new(left), Box::new(self.unary()?));
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expr, ExprError> {
        if let Some(b'!') = self.peek() {
            self.bump();
            return Ok(Expr::Not(Box::new(self.unary()?)));
        }
        let mut operand = self.primary()?;
        while let Some(b'\'') = self.peek() {
            self.bump();
            operand = Expr::Not(Box::new(operand));
        }
        Ok(operand)
    }

    fn primary(&mut self) -> Result<Expr, ExprError> {
        match self.peek() {
            Some(b'0' | b'1') => {
                let constant = self.text[self.pos] == b'1';
                self.bump();
                Ok(Expr::Const(constant))
            }
            Some(b'(') => {
                self.bump();
                let inner = self.or()?;
                if let Some(b')') = self.peek() {
                    self.bump();
                    Ok(inner)
                } else {
                    Err(self.error("expected ')'"))
                }
            }
            Some(byte) if is_name_start(byte) => {
                let start = self.pos;
                self.bump();
                while let Some(byte) = self.text.get(self.pos) {
                    if !is_name_byte(*byte) {
                        break;
                    }
                    self.bump();
                }
                let name = str::from_utf8(&self.text[start..self.pos]).unwrap_or("");
                Ok(Expr::Ref(name.to_owned()))
            }
            _ => Err(self.error("expected an operand")),
        }
    }
}

/// A parsed Liberty library: its named cells, independent of any netlist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Library {
    name: String,
    cells: BTreeMap<String, Cell>,
}

/// The pins and sequential elements of one `cell` group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pins: BTreeMap<String, Pin>,
    sequential: Vec<Sequential>,
}

/// The direction of a pin, from its `direction` attribute.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Input,
    Output,
    Inout,
    Internal,
}

/// One `pin` group of a cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    direction: Option<Direction>,
    function: Option<Expr>,
    three_state: Option<Expr>,
    x_function: Option<Expr>,
}

/// One `ff` or `latch` group: a state element with its two state symbols and
/// the control expressions that were present.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sequential {
    FlipFlop {
        /// The state symbol and its complement, in declaration order.
        states: [String; 2],
        next_state: Option<Expr>,
        clocked_on: Option<Expr>,
        /// The slave clock of a master-slave flip-flop, when specified.
        clocked_on_also: Option<Expr>,
        clear: Option<Expr>,
        preset: Option<Expr>,
    },
    Latch {
        /// The state symbol and its complement, in declaration order.
        states: [String; 2],
        data_in: Option<Expr>,
        enable: Option<Expr>,
        clear: Option<Expr>,
        preset: Option<Expr>,
    },
}

/// What a name in a cell's expressions denotes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reference<'a> {
    Pin(&'a Pin),
    State(&'a Sequential),
}

/// A syntax or model error at one line of a Liberty library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibertyError {
    /// The one-based source line the diagnostic refers to.
    pub line: usize,
    pub message: String,
}

impl fmt::Display for LibertyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Liberty line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for LibertyError {}

impl LibertyError {
    fn syntax(line: usize, message: &'static str) -> Self {
        Self {
            line,
            message: message.to_owned(),
        }
    }
}

impl Direction {
    fn parse(text: &str) -> Option<Self> {
        match text.to_ascii_lowercase().as_str() {
            "input" => Some(Self::Input),
            "output" => Some(Self::Output),
            "inout" => Some(Self::Inout),
            "internal" => Some(Self::Internal),
            _ => None,
        }
    }
}

impl Library {
    /// Reads one `library` group. Timing, power, and other non-functional
    /// groups and attributes are skipped. A syntax error stops the read at
    /// its line; within a cell, a malformed expression, an unresolved pin or
    /// state reference, or a duplicate pin or state name is reported from its
    /// earliest line.
    pub fn parse(text: &str) -> Result<Self, LibertyError> {
        Parser::new(text.strip_prefix('\u{feff}').unwrap_or(text))?.library()
    }

    /// The name argument of the `library` group.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The cells in name order.
    pub fn cells(&self) -> impl Iterator<Item = (&str, &Cell)> {
        self.cells.iter().map(|(name, cell)| (name.as_str(), cell))
    }

    /// The cell whose group is named `name`.
    pub fn cell(&self, name: &str) -> Option<&Cell> {
        self.cells.get(name)
    }
    /// The cell whose group is named `name`, with that name as the
    /// library holds it: the name lives as long as the library, whatever
    /// borrows the cell.
    pub(crate) fn cell_entry(&self, name: &str) -> Option<(&str, &Cell)> {
        self.cells
            .get_key_value(name)
            .map(|(key, cell)| (key.as_str(), cell))
    }
}

impl Cell {
    /// The pins in name order. Bits and bundle members inside `bus` and
    /// `bundle` groups are not cell pins.
    pub fn pins(&self) -> impl Iterator<Item = (&str, &Pin)> {
        self.pins.iter().map(|(name, pin)| (name.as_str(), pin))
    }

    /// The pin whose group is named `name`, with that name as the cell
    /// holds it: the name lives as long as the cell, whatever borrows the
    /// pin.
    pub(crate) fn pin_entry(&self, name: &str) -> Option<(&str, &Pin)> {
        self.pins
            .get_key_value(name)
            .map(|(key, pin)| (key.as_str(), pin))
    }

    /// The pin whose group is named `name`.
    pub fn pin(&self, name: &str) -> Option<&Pin> {
        self.pins.get(name)
    }

    /// The `ff` and `latch` groups in declaration order, or the one element
    /// a `statetable` group describes.
    pub fn sequential(&self) -> &[Sequential] {
        &self.sequential
    }

    /// The sequential element one of whose state symbols is `symbol`.
    pub fn state(&self, symbol: &str) -> Option<&Sequential> {
        self.sequential
            .iter()
            .find(|element| element.symbols().contains(&symbol))
    }

    /// What `name` denotes in this cell's expressions. A name declared as a
    /// state symbol denotes that state even when a pin has the same name,
    /// because such a pin is defined as the state itself.
    pub fn resolve(&self, name: &str) -> Option<Reference<'_>> {
        if let Some(element) = self.state(name) {
            return Some(Reference::State(element));
        }
        self.pins.get(name).map(Reference::Pin)
    }
}

impl Pin {
    /// `None` when the `direction` attribute is absent.
    pub fn direction(&self) -> Option<Direction> {
        self.direction
    }

    /// The `function` or `state_function` attribute, or the state the pin's
    /// `internal_node` names; present on output and internal pins.
    pub fn function(&self) -> Option<&Expr> {
        self.function.as_ref()
    }

    /// The `three_state` attribute: the condition under which the pin is at
    /// high impedance instead of driving its `function`. `None` for a pin
    /// that always drives.
    pub fn three_state(&self) -> Option<&Expr> {
        self.three_state.as_ref()
    }

    /// The condition under which the pin's value is unknown.
    pub fn x_function(&self) -> Option<&Expr> {
        self.x_function.as_ref()
    }
}

impl Sequential {
    /// The state symbol and its complement, in declaration order.
    pub fn symbols(&self) -> [&str; 2] {
        let states = match self {
            Sequential::FlipFlop { states, .. } | Sequential::Latch { states, .. } => states,
        };
        [&states[0], &states[1]]
    }

    /// The `clear` attribute, when present.
    pub fn clear(&self) -> Option<&Expr> {
        let clear = match self {
            Sequential::FlipFlop { clear, .. } | Sequential::Latch { clear, .. } => clear,
        };
        clear.as_ref()
    }

    /// The `preset` attribute, when present.
    pub fn preset(&self) -> Option<&Expr> {
        let preset = match self {
            Sequential::FlipFlop { preset, .. } | Sequential::Latch { preset, .. } => preset,
        };
        preset.as_ref()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind {
    BraceOpen,
    BraceClose,
    ParenOpen,
    ParenClose,
    Colon,
    Semi,
    Comma,
    Word,
    Str,
    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token<'a> {
    kind: TokenKind,
    /// The text of a word, or the unescaped text of a string.
    text: Cow<'a, str>,
    /// The one-based line the token starts on.
    line: usize,
}

struct Lexer<'a> {
    text: &'a str,
    pos: usize,
    line: usize,
}

fn is_delimiter(byte: u8) -> bool {
    byte.is_ascii_whitespace()
        || matches!(byte, b'{' | b'}' | b'(' | b')' | b':' | b';' | b',' | b'"')
}

fn line_continuation_len(bytes: &[u8], pos: usize) -> Option<usize> {
    match bytes.get(pos..)? {
        [b'\\', b'\n', ..] => Some(2),
        [b'\\', b'\r', b'\n', ..] => Some(3),
        _ => None,
    }
}

fn unescape(raw: &str) -> String {
    let mut text = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            text.push(c);
            continue;
        }
        match chars.next() {
            Some(escaped @ ('"' | '\\')) => text.push(escaped),
            Some(other) => {
                text.push('\\');
                text.push(other);
            }
            None => text.push('\\'),
        }
    }
    text
}

impl<'a> Lexer<'a> {
    fn next(&mut self) -> Result<Token<'a>, LibertyError> {
        let bytes = self.text.as_bytes();
        loop {
            if let Some(len) = line_continuation_len(bytes, self.pos) {
                self.pos += len;
                self.line += 1;
                continue;
            }
            match bytes.get(self.pos) {
                Some(b'\n') => {
                    self.line += 1;
                    self.pos += 1;
                }
                Some(byte) if byte.is_ascii_whitespace() => self.pos += 1,
                Some(b'/') if bytes.get(self.pos + 1) == Some(&b'/') => {
                    self.pos += 2;
                    while !matches!(bytes.get(self.pos), None | Some(b'\n')) {
                        self.pos += 1;
                    }
                }
                Some(b'/') if bytes.get(self.pos + 1) == Some(&b'*') => {
                    let line = self.line;
                    self.pos += 2;
                    loop {
                        match bytes.get(self.pos) {
                            None => return Err(LibertyError::syntax(line, "unterminated comment")),
                            Some(b'*') if bytes.get(self.pos + 1) == Some(&b'/') => {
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
                _ => break,
            }
        }
        let line = self.line;
        let kind = match bytes.get(self.pos) {
            None => TokenKind::Eof,
            Some(b'{') => TokenKind::BraceOpen,
            Some(b'}') => TokenKind::BraceClose,
            Some(b'(') => TokenKind::ParenOpen,
            Some(b')') => TokenKind::ParenClose,
            Some(b':') => TokenKind::Colon,
            Some(b';') => TokenKind::Semi,
            Some(b',') => TokenKind::Comma,
            Some(b'"') => {
                self.pos += 1;
                return self.string(line);
            }
            Some(_) => {
                let start = self.pos;
                while let Some(byte) = bytes.get(self.pos).copied() {
                    if is_delimiter(byte)
                        || (byte == b'\\' && line_continuation_len(bytes, self.pos).is_some())
                        || (byte == b'/'
                            && matches!(bytes.get(self.pos + 1), Some(b'/') | Some(b'*')))
                    {
                        break;
                    }
                    self.pos += 1;
                }
                return Ok(Token {
                    kind: TokenKind::Word,
                    text: Cow::Borrowed(&self.text[start..self.pos]),
                    line,
                });
            }
        };
        self.pos += 1;
        Ok(Token {
            kind,
            text: Cow::Borrowed(""),
            line,
        })
    }

    /// Reads the remainder of a string whose opening quote is consumed.
    fn string(&mut self, line: usize) -> Result<Token<'a>, LibertyError> {
        let bytes = self.text.as_bytes();
        let start = self.pos;
        let mut escaped = false;
        loop {
            match bytes.get(self.pos) {
                None => return Err(LibertyError::syntax(line, "unterminated string")),
                Some(b'"') => break,
                Some(b'\\') => {
                    escaped = true;
                    if bytes.get(self.pos + 1) == Some(&b'\n') {
                        self.line += 1;
                    }
                    self.pos += 2;
                }
                Some(b'\n') => {
                    self.line += 1;
                    self.pos += 1;
                }
                Some(_) => self.pos += 1,
            }
        }
        let raw = &self.text[start..self.pos];
        self.pos += 1;
        let text = if escaped {
            Cow::Owned(unescape(raw))
        } else {
            Cow::Borrowed(raw)
        };
        Ok(Token {
            kind: TokenKind::Str,
            text,
            line,
        })
    }
}

/// The part of a statement that follows its name.
enum Head<'a> {
    /// `name : value ;`
    Attribute(Token<'a>),
    /// `name ( arguments ) ;`
    Complex,
    /// `name ( arguments ) {`, with the body left to the caller.
    Group(Vec<Token<'a>>),
}

/// An expression and the line of the attribute that carried it.
struct Located {
    line: usize,
    expr: Expr,
}

#[derive(Default)]
struct PinBuilder {
    direction: Option<Direction>,
    function: Option<Located>,
    three_state: Option<Located>,
    x_function: Option<Located>,
    state_function: Option<Located>,
    internal_node: Option<(usize, String)>,
    inverted_output: Option<bool>,
    input_map: Option<usize>,
}

struct TableBuilder {
    line: usize,
    inputs: Vec<String>,
    nodes: Vec<String>,
    /// The `table` attribute and its line.
    table: Option<(usize, String)>,
}

struct SequentialBuilder {
    /// `"ff"` or `"latch"`.
    kind: &'static str,
    states: [String; 2],
    attributes: BTreeMap<&'static str, Located>,
}

#[derive(Default)]
struct CellBuilder {
    pins: BTreeMap<String, PinBuilder>,
    state_symbols: BTreeSet<String>,
    sequential: Vec<SequentialBuilder>,
    tables: Vec<TableBuilder>,
    diagnostics: Vec<LibertyError>,
}

struct Parser<'a> {
    lexer: Lexer<'a>,
    token: Token<'a>,
}

fn single_name<'t>(
    args: &'t [Token<'t>],
    line: usize,
    group: &str,
) -> Result<&'t str, LibertyError> {
    match args {
        [name] => Ok(&name.text),
        _ => Err(LibertyError {
            line,
            message: format!("the {group} group needs exactly one name"),
        }),
    }
}

fn duplicate(line: usize, attribute: &str, context: &str) -> LibertyError {
    LibertyError {
        line,
        message: format!("duplicate {attribute} attribute on {context}"),
    }
}

/// Parses the value of a retained expression attribute, or records why not.
fn expression(
    line: usize,
    value: &Token<'_>,
    attribute: &str,
    context: &str,
    diagnostics: &mut Vec<LibertyError>,
) -> Option<Located> {
    match Expr::parse(&value.text) {
        Ok(expr) => Some(Located { line, expr }),
        Err(err) => {
            diagnostics.push(LibertyError {
                line,
                message: format!(
                    "malformed {attribute} expression {:?} on {context}: {err}",
                    value.text
                ),
            });
            None
        }
    }
}

fn check_references(
    expr: &Expr,
    line: usize,
    describe: impl FnOnce() -> String,
    resolves: impl Fn(&str) -> bool,
    diagnostics: &mut Vec<LibertyError>,
) {
    if let Some(name) = expr.supports().into_iter().find(|name| !resolves(name)) {
        diagnostics.push(LibertyError {
            line,
            message: format!("unresolved reference {name:?} in {}", describe()),
        });
    }
}

/// `expr` with each name `from` read as `to`.
fn rename(expr: &mut Expr, from: &str, to: &str) {
    match expr {
        Expr::Const(_) => {}
        Expr::Ref(name) => {
            if name == from {
                to.clone_into(name);
            }
        }
        Expr::Not(operand) => rename(operand, from, to),
        Expr::And(left, right) | Expr::Or(left, right) | Expr::Xor(left, right) => {
            rename(left, from, to);
            rename(right, from, to);
        }
    }
}

impl CellBuilder {
    fn report(&mut self, line: usize, message: String) {
        self.diagnostics.push(LibertyError { line, message });
    }

    /// Makes each `state_function` the function of its pin, and reads the
    /// `statetable` group into a state element.
    fn lower_tables(&mut self, cell: &str) {
        let mut twice = Vec::new();
        for (name, pin) in &mut self.pins {
            if let Some(state_function) = pin.state_function.take() {
                if pin.function.is_some() {
                    twice.push((state_function.line, name.clone()));
                } else {
                    pin.function = Some(state_function);
                }
            }
        }
        for (line, pin) in twice {
            let message =
                format!("pin {pin:?} in cell {cell:?} has both function and state_function");
            self.report(line, message);
        }
        let tables = mem::take(&mut self.tables);
        let Some(table) = tables.first() else {
            return;
        };
        if let Some(second) = tables.get(1) {
            let message = format!("cell {cell:?} has a second statetable group");
            return self.report(second.line, message);
        }
        if !self.sequential.is_empty() {
            let message = format!("cell {cell:?} has a statetable beside an ff or latch group");
            return self.report(table.line, message);
        }
        let context = format!("the statetable of cell {cell:?}");
        let [node] = &table.nodes[..] else {
            let message = format!("{context} needs exactly one internal node");
            return self.report(table.line, message);
        };
        let Some((line, text)) = &table.table else {
            return self.report(table.line, format!("{context} has no table"));
        };
        if let Some(input) = table
            .inputs
            .iter()
            .find(|input| *input == node || !self.pins.contains_key(*input))
        {
            let message = format!("{context} reads {input:?}, which is not an input pin");
            return self.report(table.line, message);
        }
        let model = match statetable::model(&table.inputs, node, text) {
            Ok(model) => model,
            Err(why) => {
                let message = format!("{context} is neither a latch nor a flip-flop: {why}");
                return self.report(*line, message);
            }
        };
        let (kind, exprs) = match model {
            statetable::Model::Latch { data_in, enable } => (
                "latch",
                vec![("data_in", Some(data_in)), ("enable", Some(enable))],
            ),
            statetable::Model::FlipFlop {
                next_state,
                clocked_on,
                clear,
                preset,
            } => (
                "ff",
                vec![
                    ("next_state", Some(next_state)),
                    ("clocked_on", Some(clocked_on)),
                    ("clear", clear),
                    ("preset", preset),
                ],
            ),
        };
        let attributes = exprs
            .into_iter()
            .filter_map(|(name, expr)| {
                Some((
                    name,
                    Located {
                        line: *line,
                        expr: expr?,
                    },
                ))
            })
            .collect();
        self.state_symbols.insert(node.clone());
        self.sequential.push(SequentialBuilder {
            kind,
            states: [node.clone(), format!("!{node}")],
            attributes,
        });
        self.bind_internal_nodes(cell, node);
    }

    /// Ties the pins of a cell with a `statetable` to its node.
    fn bind_internal_nodes(&mut self, cell: &str, node: &str) {
        let mut aliases = Vec::new();
        let mut faults = Vec::new();
        for (name, pin) in &mut self.pins {
            if let Some(line) = pin.input_map {
                faults.push((line, format!("input_map on pin {name:?} in cell {cell:?}")));
            }
            let Some((line, internal)) = &pin.internal_node else {
                continue;
            };
            if internal != node {
                faults.push((
                    *line,
                    format!("unknown internal_node {internal:?} on pin {name:?} in cell {cell:?}"),
                ));
            } else if pin.direction == Some(Direction::Internal) {
                if name != node {
                    aliases.push(name.clone());
                }
            } else if pin.function.is_none() {
                let state = Expr::Ref(node.to_owned());
                let expr = if pin.inverted_output == Some(true) {
                    Expr::Not(Box::new(state))
                } else {
                    state
                };
                pin.function = Some(Located { line: *line, expr });
            }
        }
        for (line, fault) in faults {
            self.report(line, format!("unsupported {fault}"));
        }
        // An internal pin under another name stands for the node.
        for alias in aliases {
            for pin in self.pins.values_mut() {
                if let Some(function) = &mut pin.function {
                    rename(&mut function.expr, &alias, node);
                }
            }
        }
    }

    /// Reports each unresolved pin or state reference at its attribute.
    fn validate(&mut self, cell: &str) {
        let resolves =
            |name: &str| self.pins.contains_key(name) || self.state_symbols.contains(name);
        for (name, pin) in &self.pins {
            let attributes = [
                ("function", &pin.function),
                ("three_state", &pin.three_state),
                ("x_function", &pin.x_function),
            ];
            for (attribute, located) in attributes {
                if let Some(Located { line, expr }) = located {
                    check_references(
                        expr,
                        *line,
                        || format!("{attribute} of pin {name:?} in cell {cell:?}"),
                        resolves,
                        &mut self.diagnostics,
                    );
                }
            }
        }
        for element in &self.sequential {
            for (attribute, Located { line, expr }) in &element.attributes {
                check_references(
                    expr,
                    *line,
                    || {
                        format!(
                            "{attribute} of {} {:?} in cell {cell:?}",
                            element.kind, element.states[0]
                        )
                    },
                    resolves,
                    &mut self.diagnostics,
                );
            }
        }
    }

    fn finish(self) -> Cell {
        Cell {
            pins: self
                .pins
                .into_iter()
                .map(|(name, pin)| {
                    (
                        name,
                        Pin {
                            direction: pin.direction,
                            function: pin.function.map(|located| located.expr),
                            three_state: pin.three_state.map(|located| located.expr),
                            x_function: pin.x_function.map(|located| located.expr),
                        },
                    )
                })
                .collect(),
            sequential: self
                .sequential
                .into_iter()
                .map(|element| {
                    let SequentialBuilder {
                        kind,
                        states,
                        mut attributes,
                    } = element;
                    let mut take =
                        |attribute: &str| attributes.remove(attribute).map(|located| located.expr);
                    match kind {
                        "ff" => Sequential::FlipFlop {
                            states,
                            next_state: take("next_state"),
                            clocked_on: take("clocked_on"),
                            clocked_on_also: take("clocked_on_also"),
                            clear: take("clear"),
                            preset: take("preset"),
                        },
                        _ => Sequential::Latch {
                            states,
                            data_in: take("data_in"),
                            enable: take("enable"),
                            clear: take("clear"),
                            preset: take("preset"),
                        },
                    }
                })
                .collect(),
        }
    }
}

impl<'a> Parser<'a> {
    fn new(text: &'a str) -> Result<Self, LibertyError> {
        let mut lexer = Lexer {
            text,
            pos: 0,
            line: 1,
        };
        let token = lexer.next()?;
        Ok(Self { lexer, token })
    }

    fn advance(&mut self) -> Result<Token<'a>, LibertyError> {
        let next = self.lexer.next()?;
        Ok(mem::replace(&mut self.token, next))
    }

    fn syntax(&self, message: &'static str) -> LibertyError {
        LibertyError::syntax(self.token.line, message)
    }

    fn expect(&mut self, kind: TokenKind, message: &'static str) -> Result<(), LibertyError> {
        if self.token.kind != kind {
            return Err(self.syntax(message));
        }
        self.advance().map(|_| ())
    }

    /// Reads a word or string; anything else is not a value.
    fn value(&mut self) -> Result<Token<'a>, LibertyError> {
        if !matches!(self.token.kind, TokenKind::Word | TokenKind::Str) {
            return Err(self.syntax("expected a value"));
        }
        self.advance()
    }

    /// Reads `( value, value, ... )`, or `( )`.
    fn arguments(&mut self) -> Result<Vec<Token<'a>>, LibertyError> {
        self.expect(TokenKind::ParenOpen, "expected '('")?;
        let mut values = Vec::new();
        while self.token.kind != TokenKind::ParenClose {
            values.push(self.value()?);
            match self.token.kind {
                TokenKind::Comma => {
                    self.advance()?;
                }
                TokenKind::ParenClose => break,
                _ => return Err(self.syntax("expected ',' or ')' after the value")),
            }
        }
        self.advance()?;
        Ok(values)
    }

    fn head(&mut self) -> Result<Head<'a>, LibertyError> {
        let mut parenthesised = false;
        let mut values = Vec::new();
        if self.token.kind == TokenKind::ParenOpen {
            parenthesised = true;
            values = self.arguments()?;
        }
        match self.token.kind {
            TokenKind::Colon => {
                self.advance()?;
                let value = self.value()?;
                self.expect(TokenKind::Semi, "expected ';' after the attribute value")?;
                Ok(Head::Attribute(value))
            }
            TokenKind::Semi if parenthesised => {
                self.advance()?;
                Ok(Head::Complex)
            }
            TokenKind::BraceOpen => {
                self.advance()?;
                Ok(Head::Group(values))
            }
            _ => Err(self.syntax("expected ':', '(' or '{' after the name")),
        }
    }

    fn skip_statement(&mut self) -> Result<(), LibertyError> {
        let name = self.advance()?;
        if name.kind != TokenKind::Word {
            return Err(LibertyError::syntax(
                name.line,
                "expected a group or attribute name",
            ));
        }
        match self.head()? {
            Head::Group(_) => self.skip_group_body(),
            _ => Ok(()),
        }
    }

    /// Reads the current statement when its name is one of `keywords`, and
    /// skips it otherwise.
    fn statement(
        &mut self,
        keywords: &[&'static str],
    ) -> Result<Option<(&'static str, usize, Head<'a>)>, LibertyError> {
        let keyword = match &self.token {
            Token {
                kind: TokenKind::Word,
                text,
                ..
            } => keywords
                .iter()
                .copied()
                .find(|keyword| *keyword == text.as_ref()),
            _ => None,
        };
        let Some(keyword) = keyword else {
            return self.skip_statement().map(|_| None);
        };
        let line = self.token.line;
        self.advance()?;
        Ok(Some((keyword, line, self.head()?)))
    }

    fn skip_group_body(&mut self) -> Result<(), LibertyError> {
        let mut depth = 1usize;
        loop {
            match self.token.kind {
                TokenKind::BraceOpen => depth += 1,
                TokenKind::BraceClose => {
                    depth -= 1;
                    if depth == 0 {
                        return self.advance().map(|_| ());
                    }
                }
                TokenKind::Eof => return Err(self.syntax("unexpected end of file inside a group")),
                _ => {}
            }
            self.advance()?;
        }
    }

    /// Consumes the closing brace of the group being read.
    fn body_done(&mut self) -> Result<bool, LibertyError> {
        match self.token.kind {
            TokenKind::BraceClose => {
                self.advance()?;
                Ok(true)
            }
            TokenKind::Eof => Err(self.syntax("unexpected end of file inside a group")),
            _ => Ok(false),
        }
    }

    fn library(mut self) -> Result<Library, LibertyError> {
        let first = self.advance()?;
        if first.kind != TokenKind::Word || first.text != "library" {
            return Err(LibertyError::syntax(first.line, "expected a library group"));
        }
        if self.token.kind != TokenKind::ParenOpen {
            return Err(LibertyError::syntax(
                first.line,
                "the library group needs exactly one name",
            ));
        }
        let arguments = self.arguments()?;
        let name = single_name(&arguments, first.line, "library")?.to_owned();
        self.expect(
            TokenKind::BraceOpen,
            "expected '{' to open the library group",
        )?;
        let mut cells = BTreeMap::new();
        while !self.body_done()? {
            if let Some((_, line, Head::Group(arguments))) = self.statement(&["cell"])? {
                let (name, cell) = self.cell(line, &arguments)?;
                match cells.entry(name.clone()) {
                    Entry::Occupied(_) => {
                        return Err(LibertyError {
                            line,
                            message: format!("duplicate cell {name:?}"),
                        });
                    }
                    Entry::Vacant(entry) => {
                        entry.insert(cell);
                    }
                }
            }
        }
        if self.token.kind != TokenKind::Eof {
            return Err(self.syntax("unexpected content after the library group"));
        }
        Ok(Library { name, cells })
    }

    fn cell(
        &mut self,
        line: usize,
        arguments: &[Token<'a>],
    ) -> Result<(String, Cell), LibertyError> {
        let name = single_name(arguments, line, "cell")?;
        let mut builder = CellBuilder::default();
        if let Err(err) = self.cell_body(name, &mut builder) {
            builder.diagnostics.push(err);
        } else {
            builder.lower_tables(name);
            builder.validate(name);
        }
        builder
            .diagnostics
            .sort_by_key(|diagnostic| diagnostic.line);
        if let Some(err) = builder.diagnostics.first() {
            return Err(err.clone());
        }
        Ok((name.to_owned(), builder.finish()))
    }

    fn cell_body(&mut self, cell: &str, builder: &mut CellBuilder) -> Result<(), LibertyError> {
        while !self.body_done()? {
            let Some((keyword, line, head)) =
                self.statement(&["pin", "ff", "latch", "statetable"])?
            else {
                continue;
            };
            let Head::Group(arguments) = head else {
                continue;
            };
            match keyword {
                "pin" => {
                    let (name, pin) = self.pin(line, cell, &arguments, builder)?;
                    match builder.pins.entry(name.clone()) {
                        Entry::Occupied(_) => builder.diagnostics.push(LibertyError {
                            line,
                            message: format!("duplicate pin {name:?} in cell {cell:?}"),
                        }),
                        Entry::Vacant(entry) => {
                            entry.insert(pin);
                        }
                    }
                }
                "statetable" => {
                    let table = self.statetable(line, cell, &arguments, builder)?;
                    builder.tables.push(table);
                }
                kind => {
                    let element = self.sequential(kind, line, cell, &arguments, builder)?;
                    builder.sequential.push(element);
                }
            }
        }
        Ok(())
    }

    fn pin(
        &mut self,
        line: usize,
        cell: &str,
        arguments: &[Token<'a>],
        builder: &mut CellBuilder,
    ) -> Result<(String, PinBuilder), LibertyError> {
        let name = single_name(arguments, line, "pin")?.to_owned();
        let context = format!("pin {name:?} in cell {cell:?}");
        let mut pin = PinBuilder::default();
        while !self.body_done()? {
            let keywords = [
                "direction",
                "function",
                "three_state",
                "x_function",
                "state_function",
                "internal_node",
                "inverted_output",
                "input_map",
            ];
            let Some((attribute, line, head)) = self.statement(&keywords)? else {
                continue;
            };
            let Head::Attribute(value) = head else {
                if let Head::Group(_) = head {
                    self.skip_group_body()?;
                }
                continue;
            };
            match attribute {
                "internal_node" if pin.internal_node.is_some() => builder
                    .diagnostics
                    .push(duplicate(line, attribute, &context)),
                "internal_node" => pin.internal_node = Some((line, value.text.to_string())),
                "inverted_output" => {
                    pin.inverted_output = Some(value.text.eq_ignore_ascii_case("true"));
                }
                "input_map" => pin.input_map = Some(line),
                "direction" if pin.direction.is_some() => builder
                    .diagnostics
                    .push(duplicate(line, attribute, &context)),
                "direction" => {
                    pin.direction = match Direction::parse(&value.text) {
                        Some(direction) => Some(direction),
                        None => {
                            builder.diagnostics.push(LibertyError {
                                line,
                                message: format!("unknown direction {:?} on {context}", value.text),
                            });
                            None
                        }
                    };
                }
                _ => {
                    let slot = match attribute {
                        "function" => &mut pin.function,
                        "three_state" => &mut pin.three_state,
                        "x_function" => &mut pin.x_function,
                        "state_function" => &mut pin.state_function,
                        _ => continue,
                    };
                    if slot.is_some() {
                        builder
                            .diagnostics
                            .push(duplicate(line, attribute, &context));
                    } else {
                        *slot =
                            expression(line, &value, attribute, &context, &mut builder.diagnostics);
                    }
                }
            }
        }
        Ok((name, pin))
    }

    fn statetable(
        &mut self,
        line: usize,
        cell: &str,
        arguments: &[Token<'a>],
        builder: &mut CellBuilder,
    ) -> Result<TableBuilder, LibertyError> {
        let [inputs, nodes] = arguments else {
            return Err(LibertyError {
                line,
                message: "the statetable group needs a list of inputs and one of nodes".to_owned(),
            });
        };
        let names = |list: &Token<'_>| -> Vec<String> {
            list.text
                .split(|c: char| c.is_whitespace() || c == '\\')
                .filter(|name| !name.is_empty())
                .map(str::to_owned)
                .collect()
        };
        let mut table = TableBuilder {
            line,
            inputs: names(inputs),
            nodes: names(nodes),
            table: None,
        };
        while !self.body_done()? {
            let Some((attribute, line, head)) = self.statement(&["table"])? else {
                continue;
            };
            let Head::Attribute(value) = head else {
                if let Head::Group(_) = head {
                    self.skip_group_body()?;
                }
                continue;
            };
            if table.table.is_some() {
                let context = format!("the statetable of cell {cell:?}");
                builder
                    .diagnostics
                    .push(duplicate(line, attribute, &context));
            } else {
                table.table = Some((line, value.text.into_owned()));
            }
        }
        Ok(table)
    }

    fn sequential(
        &mut self,
        kind: &'static str,
        line: usize,
        cell: &str,
        arguments: &[Token<'a>],
        builder: &mut CellBuilder,
    ) -> Result<SequentialBuilder, LibertyError> {
        let [first, second] = arguments else {
            return Err(LibertyError {
                line,
                message: format!("the {kind} group needs exactly two state names"),
            });
        };
        for symbol in [first, second] {
            if !builder.state_symbols.insert(symbol.text.to_string()) {
                builder.diagnostics.push(LibertyError {
                    line,
                    message: format!("duplicate state symbol {:?} in cell {cell:?}", symbol.text),
                });
            }
        }
        let keywords: &[&'static str] = if kind == "ff" {
            &[
                "next_state",
                "clocked_on",
                "clocked_on_also",
                "clear",
                "preset",
            ]
        } else {
            &["data_in", "enable", "clear", "preset"]
        };
        let context = format!("{kind} {:?} in cell {cell:?}", first.text);
        let mut attributes = BTreeMap::new();
        while !self.body_done()? {
            let Some((attribute, line, head)) = self.statement(keywords)? else {
                continue;
            };
            let Head::Attribute(value) = head else {
                if let Head::Group(_) = head {
                    self.skip_group_body()?;
                }
                continue;
            };
            if let Entry::Vacant(entry) = attributes.entry(attribute) {
                if let Some(located) =
                    expression(line, &value, attribute, &context, &mut builder.diagnostics)
                {
                    entry.insert(located);
                }
            } else {
                builder
                    .diagnostics
                    .push(duplicate(line, attribute, &context));
            }
        }
        Ok(SequentialBuilder {
            kind,
            states: [first.text.to_string(), second.text.to_string()],
            attributes,
        })
    }
}
