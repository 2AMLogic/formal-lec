//! The property reader: a lexer and a recursive descent parser for the
//! subset in the [module documentation](super).

use std::collections::BTreeSet;

use super::{
    error, BinaryOp, Body, Construct, Delay, Directive, Edge, ErrorKind, Expr, ExprKind, Item,
    Property, Repetition, Select, Sequence, SvaError, Term,
};
use crate::frontend::verilog::constant_bits;

/// The most tokens a source may hold.
pub const MAX_TOKENS: usize = 1 << 16;

/// The most bits the constants of a source may hold together.
pub const MAX_CONSTANT_BITS: usize = 1 << 20;

/// The deepest nesting of parentheses, unary operators and calls, and the
/// greatest height of an expression tree.
pub const MAX_DEPTH: usize = 256;

/// The most ways the delay ranges and repetitions of one property can
/// choose their delays and counts: the product of `n - m + 1` over every
/// `##[m:n]` and `[*m:n]` of its antecedent and its consequent, which is
/// the number of obligations an attempt can have.
pub const MAX_EXPANSION: usize = 1 << 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// An identifier, a keyword or a system name such as `$past`.
    Word,
    Number,
    /// The base and digits of a constant, from the apostrophe.
    Based,
    Symbol,
    Eof,
}

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    kind: Kind,
    text: &'a str,
    line: usize,
}

/// Every operator and punctuation mark, longer ones before their prefixes.
const SYMBOLS: &[&str] = &[
    "|->", "|=>", "#-#", "#=#", "===", "!==", "==?", "!=?", "<->", "<<<", ">>>", "##", "&&", "||",
    "==", "!=", "->", "<=", ">=", "<<", ">>", "^~", "~^", "~&", "~|", "(", ")", "[", "]", "{", "}",
    ";", ":", ",", ".", "@", "!", "~", "&", "|", "^", "=", "<", ">", "+", "-", "*", "/", "%", "?",
    "#",
];

/// Words that cannot name a net, and what each one asks for.
const RESERVED: &[(Construct, &[&str])] = &[
    (Construct::DisableIff, &["disable"]),
    (
        Construct::LocalVariable,
        &[
            "bit", "byte", "int", "integer", "logic", "longint", "reg", "shortint", "var", "wire",
        ],
    ),
    (
        Construct::NamedSequence,
        &["sequence", "endsequence", "endproperty"],
    ),
    (Construct::Cover, &["cover"]),
    (
        Construct::Liveness,
        &[
            "always",
            "eventually",
            "nexttime",
            "s_always",
            "s_eventually",
            "s_nexttime",
            "s_until",
            "s_until_with",
            "strong",
            "until",
            "until_with",
            "weak",
        ],
    ),
    (
        Construct::Other,
        &[
            "accept_on",
            "and",
            "case",
            "clocking",
            "default",
            "else",
            "expect",
            "first_match",
            "if",
            "iff",
            "implies",
            "intersect",
            "module",
            "not",
            "or",
            "reject_on",
            "restrict",
            "sync_accept_on",
            "sync_reject_on",
            "throughout",
            "within",
        ],
    ),
];

/// The words of the accepted grammar, which cannot name a net either.
const GRAMMAR_WORDS: &[&str] = &[
    "assert", "assume", "property", "posedge", "negedge", "edge", "iff",
];

fn reserved(word: &str) -> Option<Construct> {
    RESERVED
        .iter()
        .find(|(_, words)| words.contains(&word))
        .map(|&(construct, _)| construct)
}

fn lex(text: &str, first_line: usize) -> Result<Vec<Token<'_>>, SvaError> {
    let bytes = text.as_bytes();
    let mut tokens: Vec<Token> = Vec::new();
    let (mut pos, mut line) = (0, first_line);
    // A carriage return, a line feed or the two together end a line.
    let line_end = |pos: usize| {
        bytes[pos] == b'\n' || bytes[pos] == b'\r' && bytes.get(pos + 1) != Some(&b'\n')
    };
    let run = |mut pos: usize, accept: fn(u8) -> bool| {
        while bytes.get(pos).is_some_and(|&byte| accept(byte)) {
            pos += 1;
        }
        pos
    };
    while pos < bytes.len() {
        let (byte, start, first_line) = (bytes[pos], pos, line);
        let rest = &bytes[pos..];
        let kind = if byte.is_ascii_whitespace() {
            line += usize::from(line_end(pos));
            pos += 1;
            continue;
        } else if rest.starts_with(b"//") {
            pos = run(pos, |byte| byte != b'\n' && byte != b'\r');
            continue;
        } else if rest.starts_with(b"/*") {
            pos += 2;
            while pos < bytes.len() && !bytes[pos..].starts_with(b"*/") {
                line += usize::from(line_end(pos));
                pos += 1;
            }
            if pos == bytes.len() {
                return Err(error(first_line, ErrorKind::Syntax, "unterminated comment"));
            }
            pos += 2;
            continue;
        } else if byte.is_ascii_alphabetic() || byte == b'_' || byte == b'$' {
            pos = run(pos + 1, |byte| {
                byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'$'
            });
            Kind::Word
        } else if byte.is_ascii_digit() {
            pos = run(pos, |byte| byte.is_ascii_digit() || byte == b'_');
            Kind::Number
        } else if byte == b'\'' {
            let base = bytes.get(pos + 1).map(u8::to_ascii_lowercase);
            if !matches!(base, Some(b'b' | b'o' | b'd' | b'h')) {
                return Err(error(
                    line,
                    ErrorKind::BadConstant,
                    "only unsigned binary, octal, decimal and hexadecimal constants are accepted",
                ));
            }
            pos += 2;
            while bytes.get(pos).is_some_and(u8::is_ascii_whitespace) {
                line += usize::from(line_end(pos));
                pos += 1;
            }
            pos = run(pos, |byte| {
                byte.is_ascii_hexdigit() || b"_xXzZ?".contains(&byte)
            });
            Kind::Based
        } else if let Some(symbol) = SYMBOLS.iter().find(|s| rest.starts_with(s.as_bytes())) {
            pos += symbol.len();
            Kind::Symbol
        } else {
            let character = text[pos..].chars().next().unwrap_or_default();
            return Err(error(
                line,
                ErrorKind::Syntax,
                format!("unexpected character U+{:04X}", u32::from(character)),
            ));
        };
        if tokens.len() == MAX_TOKENS {
            return Err(error(
                first_line,
                ErrorKind::Limit,
                format!("the source holds more than {MAX_TOKENS} tokens"),
            ));
        }
        tokens.push(Token {
            kind,
            text: &text[start..pos],
            line: first_line,
        });
    }
    tokens.push(Token {
        kind: Kind::Eof,
        text: "",
        line,
    });
    Ok(tokens)
}

/// Reads every item of `source`. The first construct outside the accepted
/// subset stops the read at its line.
pub fn parse(source: &str) -> Result<Vec<Item>, SvaError> {
    parse_at(source, 1)
}

/// [`parse`] with the first line of `source` numbered `line`: the lines of
/// the items and of an error are those of the larger text `source` was cut
/// from.
pub(crate) fn parse_at(source: &str, line: usize) -> Result<Vec<Item>, SvaError> {
    let mut parser = Parser {
        tokens: lex(source.strip_prefix('\u{feff}').unwrap_or(source), line)?,
        pos: 0,
        constant_bits: 0,
        expansion: 1,
    };
    let mut items = Vec::new();
    let mut labels = BTreeSet::new();
    while parser.peek().kind != Kind::Eof {
        let item = parser.item()?;
        if let Some(label) = &item.label {
            if !labels.insert(label.clone()) {
                return Err(error(
                    item.line,
                    ErrorKind::Syntax,
                    format!("the label {label} is used twice"),
                ));
            }
        }
        items.push(item);
    }
    Ok(items)
}

struct Parser<'a> {
    /// Ends with one [`Kind::Eof`] token, which is never passed.
    tokens: Vec<Token<'a>>,
    pos: usize,
    constant_bits: usize,
    /// The ways the delay ranges and repetitions of the item being read can
    /// choose their delays and counts so far.
    expansion: u64,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Token<'a> {
        self.tokens[self.pos]
    }

    /// The text of the token `ahead` places after the next one.
    fn text_at(&self, ahead: usize) -> &'a str {
        self.tokens.get(self.pos + ahead).map_or("", |t| t.text)
    }

    fn bump(&mut self) -> Token<'a> {
        let token = self.peek();
        if token.kind != Kind::Eof {
            self.pos += 1;
        }
        token
    }

    fn eat(&mut self, text: &str) -> bool {
        let found = self.peek().text == text;
        if found {
            self.pos += 1;
        }
        found
    }

    fn expect(&mut self, text: &str) -> Result<(), SvaError> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(self.unexpected(&format!("`{text}`")))
        }
    }

    /// The error for the next token where `wanted` should stand: the
    /// construct it belongs to when it is one of SystemVerilog's, and a
    /// syntax error otherwise.
    fn unexpected(&self, wanted: &str) -> SvaError {
        let token = self.peek();
        let construct = match token.text {
            "##" => Some((Construct::Other, "a parenthesized sequence")),
            "|->" | "|=>" => Some((Construct::Other, "a nested or parenthesized implication")),
            "[" if matches!(self.text_at(1), "*" | "+" | "->" | "=") => {
                Some((Construct::Repetition, "a repetition inside an expression"))
            }
            "=" => Some((
                Construct::LocalVariable,
                "an assignment to a local variable",
            )),
            "," => Some((Construct::LocalVariable, "a sequence match item")),
            "@" => Some((Construct::Other, "a second clocking event")),
            "#-#" | "#=#" | "===" | "!==" | "==?" | "!=?" | "<->" | "<<<" | ">>>" | "->" | "<="
            | ">=" | "<<" | ">>" | "^~" | "~^" | "~&" | "~|" | "<" | ">" | "+" | "-" | "*"
            | "/" | "%" | "?" | "{" | "." | "[" => Some((Construct::Other, "this operator")),
            "disable" => Some((
                Construct::DisableIff,
                "`disable iff` anywhere but right after the clocking event",
            )),
            word => reserved(word).map(|construct| (construct, "this keyword")),
        };
        let found = if token.kind == Kind::Eof {
            "the end of the source".to_string()
        } else {
            format!("`{}`", token.text)
        };
        match construct {
            Some((construct, what)) => error(
                token.line,
                ErrorKind::Unsupported(construct),
                format!("{what} is not supported: found {found}"),
            ),
            None => error(
                token.line,
                ErrorKind::Syntax,
                format!("expected {wanted}, found {found}"),
            ),
        }
    }

    /// A word that may name a net or a label.
    fn name(&mut self, wanted: &str) -> Result<&'a str, SvaError> {
        let token = self.peek();
        if token.kind != Kind::Word
            || token.text.starts_with('$')
            || reserved(token.text).is_some()
            || GRAMMAR_WORDS.contains(&token.text)
        {
            return Err(self.unexpected(wanted));
        }
        self.pos += 1;
        Ok(token.text)
    }

    fn item(&mut self) -> Result<Item, SvaError> {
        let line = self.peek().line;
        self.expansion = 1;
        let label = if self.text_at(1) == ":" {
            let label = self.name("a label")?.to_string();
            self.expect(":")?;
            Some(label)
        } else {
            None
        };
        let directive = if self.eat("assert") {
            Directive::Assert
        } else if self.eat("assume") {
            Directive::Assume
        } else if self.eat("cover") {
            Directive::Cover
        } else if self.peek().text == "property" {
            return Err(error(
                self.peek().line,
                ErrorKind::Unsupported(Construct::NamedSequence),
                "a named property is not supported",
            ));
        } else {
            return Err(self.unexpected("`assert`, `assume` or `cover`"));
        };
        if directive == Directive::Cover && self.peek().text == "sequence" {
            return Err(error(
                self.peek().line,
                ErrorKind::Unsupported(Construct::Cover),
                "`cover sequence` is not supported: write `cover property`",
            ));
        }
        self.expect("property")?;
        self.expect("(")?;
        self.expect("@")?;
        self.expect("(")?;
        let edge = if self.eat("posedge") {
            Edge::Posedge
        } else if self.eat("negedge") {
            Edge::Negedge
        } else {
            return Err(self.unexpected("`posedge` or `negedge`"));
        };
        let clock = self.name("the clock name")?.to_string();
        self.expect(")")?;
        let disable = if self.eat("disable") {
            self.expect("iff")?;
            self.expect("(")?;
            let condition = self.expression(0, 0)?;
            self.expect(")")?;
            Some(condition)
        } else {
            None
        };
        let antecedent = self.sequence()?;
        let body = match self.peek().text {
            arrow @ ("|->" | "|=>") => {
                self.pos += 1;
                Body::Implication {
                    antecedent,
                    overlapping: arrow == "|->",
                    consequent: self.sequence()?,
                }
            }
            _ => Body::Sequence(antecedent),
        };
        self.expect(")")?;
        self.expect(";")?;
        Ok(Item::file(
            line,
            label,
            directive,
            Property {
                edge,
                clock,
                disable,
                body,
            },
        ))
    }

    fn sequence(&mut self) -> Result<Sequence, SvaError> {
        let mut terms = Vec::new();
        let mut delay = if self.peek().text == "##" {
            self.delay()?
        } else {
            Delay::fixed(0)
        };
        loop {
            // The repetition stands after the whole Boolean term, so it is
            // read once the expression is complete.
            let expr = self.expression(0, 0)?;
            let repetition = self.repetition()?;
            terms.push(Term {
                delay,
                repetition,
                expr,
            });
            if self.peek().text != "##" {
                return Ok(Sequence { terms });
            }
            delay = self.delay()?;
        }
    }

    /// The `##` before a term: a constant delay or a range of constants.
    fn delay(&mut self) -> Result<Delay, SvaError> {
        self.expect("##")?;
        let Some(line) = self.eat("[").then(|| self.tokens[self.pos - 1].line) else {
            return Ok(Delay::fixed(self.count("a constant delay")?));
        };
        let unbounded = |found: &str| {
            error(
                line,
                ErrorKind::Unsupported(Construct::DelayRange),
                format!(
                    "a delay range without a constant upper bound is not supported: found `{found}`"
                ),
            )
        };
        if matches!(self.peek().text, "*" | "+" | "$") {
            return Err(unbounded(self.peek().text));
        }
        let min = self.count("a constant delay")?;
        self.expect(":")?;
        if self.peek().text == "$" {
            return Err(unbounded("$"));
        }
        let max = self.count("a constant delay")?;
        self.expect("]")?;
        let delay = Delay { min, max };
        delay.include_in(&mut self.expansion, line)?;
        Ok(delay)
    }

    /// The `[*n]` or `[*m:n]` after a Boolean term (IEEE Std 1800-2017,
    /// 16.9.2), or one read when nothing is written.
    fn repetition(&mut self) -> Result<Repetition, SvaError> {
        if self.peek().text != "[" || !matches!(self.text_at(1), "*" | "+" | "->" | "=") {
            return Ok(Repetition::ONCE);
        }
        let bracket = self.bump();
        let marker = self.bump();
        let unsupported = |what: &str, found: &str| {
            error(
                marker.line,
                ErrorKind::Unsupported(Construct::Repetition),
                format!("{what} is not supported: found `{found}`"),
            )
        };
        match marker.text {
            // `[+]` reads one or more ticks, and `[*]` any number: neither
            // has a constant count.
            "+" => return Err(unsupported("a repetition without a constant count", "+")),
            "*" => {}
            _ => {
                return Err(unsupported(
                    "a repetition that is not consecutive",
                    marker.text,
                ))
            }
        }
        if self.eat("]") {
            return Err(unsupported("a repetition without a constant count", "*"));
        }
        let unbounded = || unsupported("a repetition without a constant bound", "$");
        if self.peek().text == "$" {
            return Err(unbounded());
        }
        let min = self.count("a constant count")?;
        let max = if self.eat(":") {
            if self.peek().text == "$" {
                return Err(unbounded());
            }
            self.count("a constant count")?
        } else {
            min
        };
        self.expect("]")?;
        let repetition = Repetition { min, max };
        repetition.include_in(&mut self.expansion, bracket.line)?;
        // The repetition ends the term: no operator of an expression follows it.
        if let Some(op) = BinaryOp::ALL
            .into_iter()
            .find(|op| op.symbol() == self.peek().text)
        {
            return Err(error(
                self.peek().line,
                ErrorKind::Unsupported(Construct::Repetition),
                format!(
                    "a repetition applies to the whole Boolean term before it, so `{}` cannot follow it",
                    op.symbol()
                ),
            ));
        }
        Ok(repetition)
    }

    fn count(&mut self, wanted: &str) -> Result<u32, SvaError> {
        let token = self.peek();
        if token.kind != Kind::Number || self.tokens[self.pos + 1].kind == Kind::Based {
            return Err(self.unexpected(wanted));
        }
        self.pos += 1;
        token.text.replace('_', "").parse().map_err(|_| {
            error(
                token.line,
                ErrorKind::Limit,
                format!("the number {} is not below 2^32", token.text),
            )
        })
    }

    /// The node `kind` at `line`, refused when the tree grows too high.
    fn node(kind: ExprKind, line: usize) -> Result<Expr, SvaError> {
        let height = 1 + match &kind {
            ExprKind::Net { .. } | ExprKind::Const(_) => 0,
            ExprKind::LogicalNot(a)
            | ExprKind::BitNot(a)
            | ExprKind::Past(a, _)
            | ExprKind::Rose(a)
            | ExprKind::Fell(a)
            | ExprKind::Stable(a)
            | ExprKind::Changed(a)
            | ExprKind::OneHot(a)
            | ExprKind::OneHot0(a)
            | ExprKind::CountOnes(a) => a.height,
            ExprKind::Binary(_, a, b) => a.height.max(b.height),
        };
        if height > MAX_DEPTH {
            return Err(too_deep(line));
        }
        Ok(Expr { kind, line, height })
    }

    /// An expression of operators that bind at least as tightly as
    /// `precedence`, `depth` parentheses, unary operators and calls deep.
    fn expression(&mut self, precedence: u8, depth: usize) -> Result<Expr, SvaError> {
        let mut left = self.operand(depth)?;
        loop {
            let token = self.peek();
            let Some(op) = BinaryOp::ALL
                .into_iter()
                .find(|op| op.symbol() == token.text && op.precedence() >= precedence)
            else {
                return Ok(left);
            };
            self.pos += 1;
            // The right operand takes only tighter operators, so operators
            // of one precedence associate to the left.
            let right = self.expression(op.precedence() + 1, depth)?;
            left = Self::node(
                ExprKind::Binary(op, Box::new(left), Box::new(right)),
                token.line,
            )?;
        }
    }

    fn operand(&mut self, depth: usize) -> Result<Expr, SvaError> {
        let token = self.peek();
        let nested = |parser: &mut Self| {
            if depth == MAX_DEPTH {
                return Err(too_deep(token.line));
            }
            parser.pos += 1;
            Ok(depth + 1)
        };
        let kind = match token.text {
            "!" => {
                let depth = nested(self)?;
                ExprKind::LogicalNot(Box::new(self.operand(depth)?))
            }
            "~" => {
                let depth = nested(self)?;
                ExprKind::BitNot(Box::new(self.operand(depth)?))
            }
            "(" => {
                let depth = nested(self)?;
                let inner = self.expression(0, depth)?;
                self.expect(")")?;
                return Ok(inner);
            }
            name @ ("$past" | "$rose" | "$fell" | "$stable" | "$changed" | "$onehot"
            | "$onehot0" | "$countones") => {
                let depth = nested(self)?;
                self.expect("(")?;
                let argument = Box::new(self.expression(0, depth)?);
                let kind = match name {
                    "$past" => {
                        let ticks = if self.eat(",") {
                            let ticks = self.count("a constant number of ticks")?;
                            if ticks == 0 {
                                return Err(error(
                                    token.line,
                                    ErrorKind::Syntax,
                                    "$past takes at least 1 tick",
                                ));
                            }
                            Some(ticks)
                        } else {
                            None
                        };
                        ExprKind::Past(argument, ticks)
                    }
                    "$rose" => ExprKind::Rose(argument),
                    "$fell" => ExprKind::Fell(argument),
                    "$stable" => ExprKind::Stable(argument),
                    "$changed" => ExprKind::Changed(argument),
                    "$onehot" => ExprKind::OneHot(argument),
                    "$onehot0" => ExprKind::OneHot0(argument),
                    _ => ExprKind::CountOnes(argument),
                };
                // A further argument is not accepted: a gate or a clock of a
                // sampled value function, which the standard allows, or a
                // second argument of a bit vector function, which it does not.
                if self.peek().text == "," {
                    let line = self.peek().line;
                    return Err(match name {
                        "$onehot" | "$onehot0" | "$countones" => error(
                            line,
                            ErrorKind::Syntax,
                            format!("{name} takes one argument: found a second"),
                        ),
                        _ => error(
                            line,
                            ErrorKind::Unsupported(Construct::Other),
                            format!("this argument of {name} is not supported"),
                        ),
                    });
                }
                self.expect(")")?;
                kind
            }
            text if text.starts_with('$') => {
                return Err(error(
                    token.line,
                    ErrorKind::Unsupported(Construct::Other),
                    format!("the system function {text} is not supported"),
                ))
            }
            _ if token.kind == Kind::Number => ExprKind::Const(self.constant()?),
            _ if token.kind == Kind::Based => {
                return Err(error(
                    token.line,
                    ErrorKind::BadConstant,
                    "a constant needs a size",
                ))
            }
            _ => {
                let name = self.name("a Boolean expression")?.to_string();
                if self.peek().text == "(" {
                    return Err(error(
                        token.line,
                        ErrorKind::Unsupported(Construct::NamedSequence),
                        format!("the named sequence or property {name} is not supported"),
                    ));
                }
                let select = self.select()?;
                ExprKind::Net { name, select }
            }
        };
        Self::node(kind, token.line)
    }

    fn select(&mut self) -> Result<Option<Select>, SvaError> {
        if self.peek().text != "[" || matches!(self.text_at(1), "*" | "+" | "->" | "=") {
            return Ok(None);
        }
        self.pos += 1;
        let left = self.count("a constant index")?;
        let select = if self.eat(":") {
            Select::Part(left, self.count("a constant index")?)
        } else {
            Select::Bit(left)
        };
        self.expect("]")?;
        Ok(Some(select))
    }

    fn constant(&mut self) -> Result<Vec<bool>, SvaError> {
        let size = self.bump();
        let based = self.peek();
        if based.kind != Kind::Based {
            return Err(error(
                size.line,
                ErrorKind::BadConstant,
                format!("the constant {} needs a size and a base", size.text),
            ));
        }
        self.pos += 1;
        let bits = constant_bits(size.text, based.text)
            .map_err(|message| error(size.line, ErrorKind::BadConstant, message))?;
        self.constant_bits += bits.len();
        if self.constant_bits > MAX_CONSTANT_BITS {
            return Err(error(
                size.line,
                ErrorKind::Limit,
                format!("the constants hold more than {MAX_CONSTANT_BITS} bits"),
            ));
        }
        Ok(bits)
    }
}

fn too_deep(line: usize) -> SvaError {
    error(
        line,
        ErrorKind::Limit,
        format!("an expression is nested more than {MAX_DEPTH} deep"),
    )
}
