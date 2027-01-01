//! The property reader: a lexer and a recursive descent parser for the
//! subset in the [module documentation](super).

use std::collections::{BTreeMap, BTreeSet};

use super::composed::MAX_COMPOSITION_DEPTH;
use super::expand::{
    expand, formal, Actual, Chain, Clock, Declaration, Defaults, Instance, Node, Operator, Spec,
    Statement, Step, Unit,
};
use super::{
    error, BinaryOp, Construct, Delay, Directive, Edge, ErrorKind, Expr, ExprKind, Item,
    Repetition, RepetitionKind, Select, SvaError,
};
use crate::frontend::verilog::{constant_bits, read_bind, Bind, Design};

/// The most tokens a source or one expanded statement may hold.
pub const MAX_TOKENS: usize = 1 << 16;

/// The most bits the constants of a source may hold together.
pub const MAX_CONSTANT_BITS: usize = 1 << 20;

/// The deepest nesting of parentheses, unary operators and calls, and the
/// greatest height of an expression tree.
pub const MAX_DEPTH: usize = 256;

/// The most ways the delay ranges and repetitions of one property can
/// choose their delays and counts: the product of `n - m + 1` over every
/// `##[m:n]`, `[*m:n]`, `[->m:n]` and `[=m:n]` of its antecedent and its
/// consequent, a range up to `$` counting 1. With only delay ranges and consecutive repetitions that is
/// the number of obligations an attempt can have; after a goto or a
/// non-consecutive repetition the obligations also grow with the trace.
pub const MAX_EXPANSION: usize = 1 << 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// An identifier, a keyword or a system name such as `$past`.
    Word,
    Bind,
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

/// The words that compose sequences and properties. They are reserved, so
/// no net has one of them as its name.
const COMPOSING_WORDS: &[&str] = &[
    "and",
    "first_match",
    "if",
    "iff",
    "implies",
    "intersect",
    "not",
    "or",
    "throughout",
    "within",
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
    lex_file(text, first_line, None)
}

fn lex_file<'a>(
    text: &'a str,
    first_line: usize,
    binds: Option<&mut Vec<Bind>>,
) -> Result<Vec<Token<'a>>, SvaError> {
    let mut tokens = Vec::new();
    scan(text, first_line, "source", binds, |token| {
        tokens.push(token)
    })?;
    Ok(tokens)
}

/// Apply the reader's token limit to exactly what an item prints, including
/// its label, clock and disable condition. Every token takes at least one
/// byte. Only longer spellings need a scan, and we need not keep the tokens.
pub(super) fn check_item_tokens(item: &Item) -> Result<(), SvaError> {
    let text = item.to_string();
    if text.len() > MAX_TOKENS {
        scan(&text, item.line, "expanded statement", None, |_| {})?;
    }
    Ok(())
}

fn scan<'a>(
    text: &'a str,
    first_line: usize,
    subject: &str,
    mut binds: Option<&mut Vec<Bind>>,
    mut emit: impl FnMut(Token<'a>),
) -> Result<(), SvaError> {
    let bytes = text.as_bytes();
    let mut count = 0;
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
            // Recognize a whole directive. A structural net or a label
            // named `bind` remains a word in an ordinary SVA statement.
            let directive = match &text[start..pos] {
                "bind" if binds.is_some() => read_bind(&text[start..], first_line).ok(),
                _ => None,
            };
            if let (Some(found), Some((bind, bytes))) = (binds.as_deref_mut(), directive) {
                pos = start + bytes;
                line += (start..pos).filter(|&at| line_end(at)).count();
                found.push(bind);
                Kind::Bind
            } else {
                Kind::Word
            }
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
        if count == MAX_TOKENS {
            return Err(error(
                first_line,
                ErrorKind::Limit,
                format!("the {subject} holds more than {MAX_TOKENS} tokens"),
            ));
        }
        count += 1;
        emit(Token {
            kind,
            text: if kind == Kind::Bind {
                "bind"
            } else {
                &text[start..pos]
            },
            line: first_line,
        });
    }
    emit(Token {
        kind: Kind::Eof,
        text: "",
        line,
    });
    Ok(())
}

/// What a properties file holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PropertiesFile {
    /// Its items, as [`parse`] returns them.
    pub items: Vec<Item>,
    /// The names of the sequences and properties it declares, which are
    /// visible in the file alone.
    pub declared: BTreeSet<String>,
}

/// Reads every item of `source`, with the named sequences and properties it
/// declares expanded into the items that use them, and its `default
/// clocking` and `default disable iff` applied to the statements that say
/// neither. The first construct outside the accepted subset stops the read at
/// its line: what is wrong with the text of a declaration or a statement
/// first, in source order, and then what is wrong with a use of a name.
pub fn parse(source: &str) -> Result<Vec<Item>, SvaError> {
    parse_file(source).map(|file| file.items)
}

/// [`parse`], keeping the names `source` declares, for
/// [`super::inline::read_file`].
pub fn parse_file(source: &str) -> Result<PropertiesFile, SvaError> {
    file_items(lex(source.strip_prefix('\u{feff}').unwrap_or(source), 1)?)
}

/// Reads a properties file and attaches its file-scope bind directives to
/// the design used for both checking and replay. A read error leaves the
/// design intact.
pub fn parse_file_with_binds(
    source: &str,
    design: &mut Design,
) -> Result<PropertiesFile, SvaError> {
    let mut binds = Vec::new();
    let tokens = lex_file(
        source.strip_prefix('\u{feff}').unwrap_or(source),
        1,
        Some(&mut binds),
    )?;
    let file = file_items(tokens)?;
    design.binds.extend(binds);
    Ok(file)
}

fn file_items(tokens: Vec<Token<'_>>) -> Result<PropertiesFile, SvaError> {
    // A name may be used before its declaration, so every declared name is
    // found before anything is read.
    let declared = declared_names(&tokens).collect();
    let foreign = BTreeSet::new();
    let mut parser = Parser::new(tokens, &declared, &foreign);
    let mut scope = Scope::default();
    let mut statements = Vec::new();
    let mut labels = BTreeSet::new();
    while parser.peek().kind != Kind::Eof {
        if parser.peek().kind == Kind::Bind {
            parser.bump();
            continue;
        }
        if parser.scope_item(&mut scope)? {
            continue;
        }
        let statement = parser.statement()?;
        if let Some(label) = &statement.label {
            if !labels.insert(label.clone()) {
                return Err(error(
                    statement.line,
                    ErrorKind::Syntax,
                    format!("the label {label} is used twice"),
                ));
            }
        }
        statements.push(statement);
    }
    let (items, _) = expand(&scope.declarations, statements, &scope.defaults, false)?;
    Ok(PropertiesFile {
        items,
        declared: declared.into_iter().map(str::to_owned).collect(),
    })
}

/// The text of one item of a module body, and its line.
pub(super) type Piece<'a> = (&'a str, usize);

/// The items of the statements of one module body.
pub(super) struct ModuleItems {
    /// One item for each statement, in order.
    pub items: Vec<Item>,
    /// The size of what the declarations and defaults copied into them.
    pub copied: usize,
}

/// The names of the sequences and properties that the items `declarations` of
/// a module body declare, each with its line. A text that cannot be read
/// gives none; [`parse_module`] reports it.
pub(super) fn module_declarations<'a>(declarations: &[Piece<'a>]) -> Vec<(&'a str, usize)> {
    declarations
        .iter()
        .filter_map(|&(text, line)| {
            let tokens = lex(text, line).ok()?;
            let name = declared_names(&tokens).next()?;
            Some((name, line))
        })
        .collect()
}

/// Reads the `statements` of one module body in the scope its `declarations`
/// make: its sequences, properties and defaults, and nothing from elsewhere.
/// Each text holds one item. A name in `foreign`, declared only outside the
/// module and no net of it, is refused where a net is read.
pub(super) fn parse_module(
    declarations: &[Piece<'_>],
    statements: &[Piece<'_>],
    foreign: &BTreeSet<&str>,
) -> Result<ModuleItems, SvaError> {
    let declared = module_declarations(declarations)
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    let mut scope = Scope::default();
    let mut constant_bits = 0;
    for &(text, line) in declarations {
        let mut parser = Parser::new(lex(text, line)?, &declared, foreign);
        parser.constant_bits = constant_bits;
        if !parser.scope_item(&mut scope)? || parser.peek().kind != Kind::Eof {
            return Err(parser.unexpected("the end of the declaration"));
        }
        constant_bits = parser.constant_bits;
    }
    let mut read = Vec::with_capacity(statements.len());
    for &(text, line) in statements {
        let mut parser = Parser::new(lex(text, line)?, &declared, foreign);
        read.push(parser.statement()?);
        if parser.peek().kind != Kind::Eof {
            return Err(parser.unexpected("the end of the statement"));
        }
    }
    let (items, copied) = expand(&scope.declarations, read, &scope.defaults, true)?;
    Ok(ModuleItems { items, copied })
}

/// The name after each `sequence` or `property` word.
fn declared_names<'t, 'a>(tokens: &'t [Token<'a>]) -> impl Iterator<Item = &'a str> + 't {
    tokens
        .windows(2)
        .filter(|pair| matches!(pair[0].text, "sequence" | "property"))
        .filter(|pair| is_name(pair[1]))
        .map(|pair| pair[1].text)
}

/// The declarations and defaults read so far.
#[derive(Default)]
struct Scope<'a> {
    declarations: Vec<Declaration<'a>>,
    names: BTreeSet<&'a str>,
    defaults: Defaults,
}

/// Whether `token` is a word that may name a net, a label or a declaration.
fn is_name(token: Token<'_>) -> bool {
    token.kind == Kind::Word
        && !token.text.starts_with('$')
        && reserved(token.text).is_none()
        && !GRAMMAR_WORDS.contains(&token.text)
}

struct Parser<'a, 's> {
    /// Ends with one [`Kind::Eof`] token, which is never passed.
    tokens: Vec<Token<'a>>,
    pos: usize,
    constant_bits: usize,
    /// The ways the delay ranges and repetitions of the item being read can
    /// choose their delays and counts so far.
    expansion: u64,
    /// The names of every sequence and property the scope declares.
    declared: &'s BTreeSet<&'a str>,
    /// Names declared outside the scope that no net of it has.
    foreign: &'s BTreeSet<&'s str>,
    /// The formal arguments of the declaration being read, by position.
    formals: BTreeMap<&'a str, usize>,
}

impl<'a, 's> Parser<'a, 's> {
    fn new(
        tokens: Vec<Token<'a>>,
        declared: &'s BTreeSet<&'a str>,
        foreign: &'s BTreeSet<&'s str>,
    ) -> Self {
        Self {
            tokens,
            pos: 0,
            constant_bits: 0,
            expansion: 1,
            declared,
            foreign,
            formals: BTreeMap::new(),
        }
    }

    /// Reads a declaration or a default into `scope` when one is next, and
    /// tells whether one was.
    fn scope_item(&mut self, scope: &mut Scope<'a>) -> Result<bool, SvaError> {
        match self.peek().text {
            "sequence" | "property" => {
                let declaration = self.declaration()?;
                if !scope.names.insert(declaration.name) {
                    return Err(error(
                        declaration.line,
                        ErrorKind::BadReference,
                        format!("the name {} is declared twice", declaration.name),
                    ));
                }
                scope.declarations.push(declaration);
            }
            "default" => self.default_item(&mut scope.defaults)?,
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// `default clocking [name] @(edge clock); endclocking [: name]` (14.12)
    /// or `default disable iff condition;` (16.15).
    fn default_item(&mut self, defaults: &mut Defaults) -> Result<(), SvaError> {
        let line = self.bump().line;
        self.expansion = 1;
        self.formals.clear();
        let second = |what: &str| {
            Err(error(
                line,
                ErrorKind::BadReference,
                format!("a second `default {what}` in one scope"),
            ))
        };
        if self.eat("disable") {
            self.expect("iff")?;
            if defaults.disable.is_some() {
                return second("disable iff");
            }
            defaults.disable = Some(self.expression(0, 0)?);
            return self.expect(";");
        }
        if !self.eat("clocking") {
            return Err(self.unexpected("`clocking` or `disable iff`"));
        }
        let name = if self.peek().text == "@" {
            None
        } else {
            Some(self.name("the name of the clocking block")?)
        };
        if name.is_some() && self.peek().text == ";" {
            return Err(error(
                line,
                ErrorKind::Unsupported(Construct::Other),
                "`default clocking <name>;` is not supported",
            ));
        }
        if defaults.clock.is_some() {
            return second("clocking");
        }
        defaults.clock = Some(self.clocking_event()?);
        self.expect(";")?;
        if self.peek().kind != Kind::Eof && self.peek().text != "endclocking" {
            return Err(error(
                self.peek().line,
                ErrorKind::Unsupported(Construct::Other),
                format!(
                    "the items of a clocking block are not supported: found `{}`",
                    self.peek().text
                ),
            ));
        }
        self.expect("endclocking")?;
        if self.eat(":") {
            let line = self.peek().line;
            if Some(self.name("the name of the clocking block")?) != name {
                return Err(error(
                    line,
                    ErrorKind::Syntax,
                    "the name after `endclocking` is not that of the clocking block",
                ));
            }
        }
        Ok(())
    }

    /// `@(posedge clock)` or `@(negedge clock)`.
    fn clocking_event(&mut self) -> Result<Clock, SvaError> {
        self.expect("@")?;
        self.expect("(")?;
        let edge = if self.eat("posedge") {
            Edge::Posedge
        } else if self.eat("negedge") {
            Edge::Negedge
        } else {
            return Err(self.unexpected("`posedge` or `negedge`"));
        };
        let token = self.peek();
        let name = self.name("the clock name")?;
        let name = match self.formals.get(name) {
            Some(&position) => formal(position),
            None if self.declared.contains(name) => {
                return Err(misplaced(name, token.line, "as a clock"))
            }
            None => name.to_string(),
        };
        self.expect(")")?;
        Ok((edge, name))
    }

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
            "##" => Some((Construct::Other, "a sequence inside an expression")),
            "|->" | "|=>" => Some((Construct::Other, "an implication here")),
            "#-#" | "#=#" => Some((Construct::Other, "a followed-by here")),
            "[" if matches!(self.text_at(1), "*" | "+" | "->" | "=") => {
                Some((Construct::Repetition, "a repetition inside an expression"))
            }
            "=" => Some((
                Construct::LocalVariable,
                "an assignment to a local variable",
            )),
            "," => Some((Construct::LocalVariable, "a sequence match item")),
            "@" => Some((Construct::Other, "a second clocking event")),
            "===" | "!==" | "==?" | "!=?" | "<->" | "<<<" | ">>>" | "->" | "<<" | ">>" | "^~"
            | "~^" | "~&" | "~|" | "+" | "-" | "*" | "/" | "%" | "?" | "{" | "." | "[" => {
                Some((Construct::Other, "this operator"))
            }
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
        if !is_name(token) {
            return Err(self.unexpected(wanted));
        }
        self.pos += 1;
        Ok(token.text)
    }

    fn statement(&mut self) -> Result<Statement, SvaError> {
        let line = self.peek().line;
        self.expansion = 1;
        self.formals.clear();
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
        let spec = self.spec()?;
        self.expect(")")?;
        self.expect(";")?;
        Ok(Statement {
            line,
            label,
            directive,
            spec,
        })
    }

    /// `sequence ... endsequence` or `property ... endproperty`.
    fn declaration(&mut self) -> Result<Declaration<'a>, SvaError> {
        let keyword = self.bump();
        let property = keyword.text == "property";
        self.expansion = 1;
        self.formals.clear();
        let name = self.name("the name of the declaration")?;
        if self.eat("(") && !self.eat(")") {
            loop {
                self.formal_argument()?;
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(")")?;
        }
        self.expect(";")?;
        if !property {
            let clock = self.peek().text == "@";
            if clock || self.peek().text == "disable" {
                return Err(error(
                    self.peek().line,
                    ErrorKind::Unsupported(if clock {
                        Construct::Other
                    } else {
                        Construct::DisableIff
                    }),
                    format!(
                        "`{}` in a sequence declaration is not supported",
                        self.peek().text
                    ),
                ));
            }
        }
        let spec = if property {
            self.spec()?
        } else {
            Spec {
                clock: None,
                disable: None,
                body: self.property(0)?,
            }
        };
        self.eat(";");
        let end = if property {
            "endproperty"
        } else {
            "endsequence"
        };
        self.expect(end)?;
        if self.eat(":") {
            let line = self.peek().line;
            if self.name("the name of the declaration")? != name {
                return Err(error(
                    line,
                    ErrorKind::Syntax,
                    format!("the name after `{end}` is not {name}"),
                ));
            }
        }
        let formals = std::mem::take(&mut self.formals);
        Ok(Declaration {
            line: keyword.line,
            name,
            property,
            formals,
            spec,
        })
    }

    /// One untyped formal argument without a default, with or without the
    /// keyword `untyped`.
    fn formal_argument(&mut self) -> Result<(), SvaError> {
        self.eat("untyped");
        let token = self.peek();
        let unsupported = |construct, what: &str| {
            Err(error(
                token.line,
                ErrorKind::Unsupported(construct),
                format!("{what} is not supported: found `{}`", token.text),
            ))
        };
        if token.text == "local" {
            return unsupported(Construct::LocalVariable, "a local variable argument");
        }
        let next = self.tokens.get(self.pos + 1);
        if matches!(token.text, "sequence" | "property" | "[")
            || reserved(token.text) == Some(Construct::LocalVariable)
            || token.kind == Kind::Word
                && next.is_some_and(|next| next.kind == Kind::Word || next.text == "[")
        {
            return unsupported(Construct::NamedSequence, "a typed formal argument");
        }
        let name = self.name("a formal argument")?;
        if self.peek().text == "=" {
            return unsupported(Construct::NamedSequence, "a default argument value");
        }
        let position = self.formals.len();
        if self.formals.insert(name, position).is_some() {
            return Err(error(
                token.line,
                ErrorKind::BadReference,
                format!("the formal argument {name} is written twice"),
            ));
        }
        Ok(())
    }

    /// The clocking event, the disable condition and the body of a statement
    /// or of a property declaration. The first two may be left to a property
    /// the body names.
    fn spec(&mut self) -> Result<Spec, SvaError> {
        let clock = if self.peek().text == "@" {
            Some(self.clocking_event()?)
        } else {
            None
        };
        let disable = if self.eat("disable") {
            let line = self.tokens[self.pos - 1].line;
            self.expect("iff")?;
            self.expect("(")?;
            let condition = self.expression(0, 0)?;
            self.expect(")")?;
            if clock.is_none() && self.peek().text == "@" {
                return Err(error(
                    line,
                    ErrorKind::Unsupported(Construct::DisableIff),
                    "`disable iff` anywhere but right after the clocking event is not supported",
                ));
            }
            Some(condition)
        } else {
            None
        };
        Ok(Spec {
            clock,
            disable,
            body: self.property(0)?,
        })
    }

    /// An `if`, an implication or a followed-by, or anything that binds
    /// tighter (16.9.1, 16.12.1). `depth` counts the parentheses, `not`s and
    /// right operands around it.
    fn property(&mut self, depth: usize) -> Result<Node, SvaError> {
        if self.peek().text == "if" {
            return self.condition(depth);
        }
        let antecedent = self.implies(depth)?;
        let token = self.peek();
        if !matches!(token.text, "|->" | "|=>" | "#-#" | "#=#") {
            return Ok(antecedent);
        }
        let depth = self.deeper(depth)?;
        self.pos += 1;
        // The consequent counts its alternatives with those before it.
        Ok(Node::Implication {
            antecedent: Box::new(antecedent),
            overlapping: matches!(token.text, "|->" | "#-#"),
            followed_by: token.text.starts_with('#'),
            consequent: Box::new(self.property(depth)?),
            line: token.line,
        })
    }

    /// `if (b) p [else q]`. The branches extend as far as they can, so an
    /// `else` belongs to the nearest `if`.
    fn condition(&mut self, depth: usize) -> Result<Node, SvaError> {
        let line = self.peek().line;
        let depth = self.deeper(depth)?;
        self.pos += 1;
        self.expect("(")?;
        let condition = self.expression(0, 0)?;
        self.expect(")")?;
        let outer = self.expansion;
        let then = Box::new(self.property(depth)?);
        let otherwise = if self.eat("else") {
            // Alternatives of the two branches are added, not multiplied.
            self.expansion = outer;
            Some(Box::new(self.property(depth)?))
        } else {
            None
        };
        Ok(Node::If {
            condition,
            then,
            otherwise,
            line,
        })
    }

    /// `implies`, which groups to the right, or anything that binds tighter.
    fn implies(&mut self, depth: usize) -> Result<Node, SvaError> {
        let left = self.equivalence(depth)?;
        self.right_operand(left, "implies", Self::implies, depth)
    }

    /// `iff`, which groups to the right, or anything that binds tighter.
    fn equivalence(&mut self, depth: usize) -> Result<Node, SvaError> {
        let left = self.operands(Operator::Or, depth)?;
        self.right_operand(left, "iff", Self::equivalence, depth)
    }

    /// `left`, or `left word right` where `word` is next.
    fn right_operand(
        &mut self,
        left: Node,
        word: &str,
        level: fn(&mut Self, usize) -> Result<Node, SvaError>,
        depth: usize,
    ) -> Result<Node, SvaError> {
        let line = self.peek().line;
        if self.peek().text != word {
            return Ok(left);
        }
        let depth = self.deeper(depth)?;
        self.pos += 1;
        self.expansion = 1;
        let right = if self.peek().text == "if" {
            self.condition(depth)?
        } else {
            level(self, depth)?
        };
        Ok(Node::Property {
            equivalence: word == "iff",
            left: Box::new(left),
            right: Box::new(right),
            line,
        })
    }

    /// `throughout`, which groups to the right (16.9.9), or a chain.
    fn throughout(&mut self, depth: usize) -> Result<Node, SvaError> {
        let left = self.chain(depth)?;
        let line = self.peek().line;
        if self.peek().text != "throughout" {
            return Ok(left);
        }
        let depth = self.deeper(depth)?;
        self.pos += 1;
        self.expansion = 1;
        Ok(Node::Throughout {
            condition: Box::new(left),
            body: Box::new(self.throughout(depth)?),
            line,
        })
    }

    fn deeper(&self, depth: usize) -> Result<usize, SvaError> {
        if depth == MAX_COMPOSITION_DEPTH {
            return Err(error(
                self.peek().line,
                ErrorKind::Limit,
                format!("a property is composed more than {MAX_COMPOSITION_DEPTH} deep"),
            ));
        }
        Ok(depth + 1)
    }

    /// The operands of one of `or`, `and`, `intersect` and `within`, or the
    /// one node that binds tighter.
    fn operands(&mut self, operator: Operator, depth: usize) -> Result<Node, SvaError> {
        let word = operator.word();
        let line = self.peek().line;
        let mut operands = Vec::new();
        loop {
            operands.push(match operator {
                Operator::Or => self.operands(Operator::And, depth)?,
                Operator::And => self.negation(depth)?,
                Operator::Intersect => self.operands(Operator::Within, depth)?,
                Operator::Within => self.throughout(depth)?,
            });
            if !self.eat(word) {
                break;
            }
            // Alternatives are counted for the whole property once it is
            // expanded; here each operand is counted on its own.
            self.expansion = 1;
        }
        Ok(if operands.len() == 1 {
            operands.remove(0)
        } else {
            Node::Operands {
                operator,
                operands,
                line,
            }
        })
    }

    fn negation(&mut self, depth: usize) -> Result<Node, SvaError> {
        let line = self.peek().line;
        if self.peek().text != "not" {
            return self.operands(Operator::Intersect, depth);
        }
        let depth = self.deeper(depth)?;
        self.pos += 1;
        Ok(Node::Not {
            operand: Box::new(self.negation(depth)?),
            line,
        })
    }

    /// Whether the `(` next in line opens a sequence or a property, and not a
    /// Boolean expression: something up to its `)` only those can hold.
    fn opens_group(&self) -> bool {
        let mut depth = 0usize;
        for at in self.pos..self.tokens.len() {
            let text = self.tokens[at].text;
            match text {
                "(" => depth += 1,
                ")" => {
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                "##" | "|->" | "|=>" | "#-#" | "#=#" => return true,
                "[" if matches!(self.tokens[at + 1].text, "*" | "+" | "->" | "=") => return true,
                word if COMPOSING_WORDS.contains(&word) => return true,
                word if self.declared.contains(word) && !self.formals.contains_key(word) => {
                    return true
                }
                _ => {}
            }
        }
        false
    }

    /// Terms joined by `##`. A group on its own, with nothing before or
    /// after it, is what it holds.
    fn chain(&mut self, depth: usize) -> Result<Node, SvaError> {
        let mut steps: Chain = Vec::new();
        let mut delayed = self.peek().text == "##";
        let mut delay = if delayed {
            self.delay()?
        } else {
            Delay::fixed(0)
        };
        loop {
            let token = self.peek();
            let instance = is_name(token)
                && !self.formals.contains_key(token.text)
                && (self.declared.contains(token.text) || self.text_at(1) == "(");
            let group = token.text == "(" && self.opens_group();
            let first_match = token.text == "first_match";
            let unit = if first_match {
                let inner = self.deeper(depth)?;
                self.pos += 1;
                self.expect("(")?;
                let outer = std::mem::replace(&mut self.expansion, 1);
                let node = self.property(inner)?;
                if self.peek().text == "," {
                    return Err(self.unexpected("`)`"));
                }
                self.expect(")")?;
                self.expansion = outer;
                Unit::FirstMatch(Box::new(node), token.line)
            } else if instance {
                Unit::Instance(self.instance()?)
            } else if group {
                let inner = self.deeper(depth)?;
                self.pos += 1;
                // The group counts its own alternatives.
                let outer = std::mem::replace(&mut self.expansion, 1);
                let node = self.property(inner)?;
                self.expect(")")?;
                self.expansion = outer;
                Unit::Group(Box::new(node), token.line)
            } else {
                Unit::Expr(self.expression(0, 0)?)
            };
            // The repetition stands after the whole Boolean term, so it is
            // read once the expression is complete.
            let repeated =
                self.peek().text == "[" && matches!(self.text_at(1), "*" | "+" | "->" | "=");
            // A group takes a consecutive repetition; `first_match` takes
            // one only in parentheses.
            let refused = first_match || group && matches!(self.text_at(1), "->" | "=");
            if refused && repeated {
                return Err(error(
                    self.peek().line,
                    ErrorKind::Unsupported(Construct::Repetition),
                    if first_match {
                        "a repetition of `first_match` is written around parentheses"
                    } else {
                        "a goto or non-consecutive repetition applies to one Boolean, not to a sequence"
                    },
                ));
            }
            let repetition = self.repetition()?;
            if instance || group || first_match {
                let next = self.peek().text;
                if next == "[" || BinaryOp::ALL.iter().any(|op| op.symbol() == next) {
                    return Err(if instance {
                        misplaced(token.text, token.line, "as an operand or with a select")
                    } else {
                        error(
                            self.peek().line,
                            ErrorKind::Unsupported(Construct::Other),
                            format!(
                                "a sequence or property cannot be an operand of an expression or have a select: found `{next}`"
                            ),
                        )
                    });
                }
            }
            steps.push(Step {
                delayed,
                delay,
                repeated,
                repetition,
                unit,
            });
            if self.peek().text != "##" {
                break;
            }
            delayed = true;
            delay = self.delay()?;
        }
        if matches!(
            steps.as_slice(),
            [Step {
                delayed: false,
                repeated: false,
                unit: Unit::Group(..),
                ..
            }]
        ) {
            if let Some(Step {
                unit: Unit::Group(node, _),
                ..
            }) = steps.pop()
            {
                return Ok(*node);
            }
        }
        Ok(Node::Chain(steps))
    }

    /// A use of a declared name, with its actual arguments.
    fn instance(&mut self) -> Result<Instance, SvaError> {
        let token = self.bump();
        if !self.declared.contains(token.text) {
            return Err(undeclared(token.text, token.line));
        }
        let mut actuals = Vec::new();
        if self.eat("(") && !self.eat(")") {
            loop {
                let actual = if self.eat(".") {
                    let name = self.name("a formal argument")?.to_string();
                    self.expect("(")?;
                    let value = self.actual()?;
                    self.expect(")")?;
                    Actual {
                        name: Some(name),
                        value,
                    }
                } else {
                    Actual {
                        name: None,
                        value: self.actual()?,
                    }
                };
                actuals.push(actual);
                if !self.eat(",") {
                    break;
                }
            }
            if self.peek().text != ")" {
                return Err(self.bad_actual());
            }
            self.pos += 1;
        }
        Ok(Instance {
            name: token.text.to_string(),
            actuals,
            line: token.line,
        })
    }

    fn bad_actual(&self) -> SvaError {
        let token = self.peek();
        error(
            token.line,
            ErrorKind::Unsupported(Construct::NamedSequence),
            format!(
                "an actual argument other than a net name, with an optional constant select, or a sized constant is not supported: found `{}`",
                token.text
            ),
        )
    }

    /// A net name with an optional select, a formal argument of the
    /// declaration being read, or a sized constant.
    fn actual(&mut self) -> Result<Expr, SvaError> {
        let token = self.peek();
        let kind = if token.kind == Kind::Number {
            ExprKind::Const(self.constant()?)
        } else if self.formals.contains_key(token.text)
            || is_name(token) && !self.declared.contains(token.text)
        {
            self.net()?
        } else {
            return Err(self.bad_actual());
        };
        if !matches!(self.peek().text, "," | ")") {
            return Err(self.bad_actual());
        }
        Self::node(kind, token.line)
    }

    /// A net, or a formal argument, with its select.
    fn net(&mut self) -> Result<ExprKind, SvaError> {
        let token = self.peek();
        let name = self.name("a Boolean expression")?;
        let position = self.formals.get(name).copied();
        if position.is_none() && self.declared.contains(name) {
            return Err(misplaced(name, token.line, "inside an expression"));
        }
        if position.is_none() && self.foreign.contains(name) {
            return Err(error(
                token.line,
                ErrorKind::BadReference,
                format!(
                    "{name} is no net of this module, and the sequence or property of that name is declared outside it"
                ),
            ));
        }
        if self.peek().text == "(" {
            return Err(match position {
                Some(_) => misplaced(name, token.line, "as a formal argument with arguments"),
                None => undeclared(name, token.line),
            });
        }
        let name = position.map_or_else(|| name.to_string(), formal);
        let select = self.select()?;
        Ok(ExprKind::Net { name, select })
    }

    /// The `##` before a term: a constant delay or a range of constants.
    fn delay(&mut self) -> Result<Delay, SvaError> {
        self.expect("##")?;
        let Some(line) = self.eat("[").then(|| self.tokens[self.pos - 1].line) else {
            return Ok(Delay::fixed(self.count("a constant delay")?));
        };
        // `[*]` is `[0:$]` and `[+]` is `[1:$]` (16.7).
        if let marker @ ("*" | "+") = self.peek().text {
            self.pos += 1;
            self.expect("]")?;
            return Ok(Delay::at_least(u32::from(marker == "+")));
        }
        let min = self.count("a constant delay")?;
        self.expect(":")?;
        let max = self.upper_bound("a constant delay")?;
        self.expect("]")?;
        let delay = Delay { min, max };
        delay.include_in(&mut self.expansion, line)?;
        Ok(delay)
    }

    /// The upper bound of a range: a constant, or `None` for `$`.
    fn upper_bound(&mut self, wanted: &str) -> Result<Option<u32>, SvaError> {
        if self.eat("$") {
            Ok(None)
        } else {
            self.count(wanted).map(Some)
        }
    }

    /// The `[*m:n]`, `[->m:n]` or `[=m:n]` after a Boolean term (IEEE Std
    /// 1800-2017, 16.9.2), or one read when nothing is written.
    fn repetition(&mut self) -> Result<Repetition, SvaError> {
        if self.peek().text != "[" || !matches!(self.text_at(1), "*" | "+" | "->" | "=") {
            return Ok(Repetition::ONCE);
        }
        let bracket = self.bump();
        let marker = self.bump();
        let kind = match marker.text {
            "->" => RepetitionKind::Goto,
            "=" => RepetitionKind::NonConsecutive,
            _ => RepetitionKind::Consecutive,
        };
        // `[*]` is `[*0:$]` and `[+]` is `[*1:$]` (16.9.2).
        let (min, max) = if marker.text == "+" || marker.text == "*" && self.peek().text == "]" {
            self.expect("]")?;
            (u32::from(marker.text == "+"), None)
        } else {
            let min = self.count("a constant count")?;
            let max = if self.eat(":") {
                self.upper_bound("a constant count")?
            } else {
                Some(min)
            };
            self.expect("]")?;
            (min, max)
        };
        let repetition = Repetition { kind, min, max };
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
        Ok(Expr::new(kind, line, height))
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
            _ => self.net()?,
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

fn undeclared(name: &str, line: usize) -> SvaError {
    error(
        line,
        ErrorKind::BadReference,
        format!("no sequence or property {name} is declared"),
    )
}

/// A declared name, or a formal argument, where it cannot stand.
fn misplaced(name: &str, line: usize, place: &str) -> SvaError {
    error(
        line,
        ErrorKind::BadReference,
        format!("{name} cannot be used {place}"),
    )
}

fn too_deep(line: usize) -> SvaError {
    error(
        line,
        ErrorKind::Limit,
        format!("an expression is nested more than {MAX_DEPTH} deep"),
    )
}
