//! The ANSI port list of a Verilog module header, and nothing else.
//!
//! This is a deliberately narrow reader: it finds `module <name> ( ... );`
//! and reports each port's direction and width, so a fixture's Verilog text
//! can be checked against the interface its evaluator claims. It is not a
//! Verilog parser: a non-ANSI header, an `inout`, a parameter list or a
//! non-constant range is rejected rather than interpreted.

use std::fmt;

use crate::design::Direction;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortDecl {
    pub name: String,
    pub direction: Direction,
    pub width: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeaderError {
    ModuleNotFound,
    NotAnsiPortList,
    Unsupported(&'static str),
    Malformed(&'static str),
}

impl fmt::Display for HeaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HeaderError::ModuleNotFound => write!(f, "no module header with that name"),
            HeaderError::NotAnsiPortList => write!(f, "the module header has no ANSI port list"),
            HeaderError::Unsupported(what) => {
                write!(f, "{what} is outside the fixture header grammar")
            }
            HeaderError::Malformed(what) => write!(f, "malformed module header: {what}"),
        }
    }
}

impl std::error::Error for HeaderError {}

/// Read the ports declared by `module` in `source`.
pub fn ports(source: &str, module: &str) -> Result<Vec<PortDecl>, HeaderError> {
    let tokens = lex(source);
    for position in 0..tokens.len() {
        let is_wanted = matches!(&tokens[position], Token::Ident(keyword) if keyword == "module")
            && matches!(tokens.get(position + 1), Some(Token::Ident(name)) if name == module);
        if is_wanted {
            return Header {
                tokens: &tokens,
                position: position + 2,
            }
            .parse();
        }
    }
    Err(HeaderError::ModuleNotFound)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Ident(String),
    Number(String),
    Punct(char),
}

fn lex(source: &str) -> Vec<Token> {
    let mut tokens = Vec::new();
    let mut chars = source.chars().peekable();
    while let Some(&ch) = chars.peek() {
        match ch {
            ' ' | '\t' | '\r' | '\n' => {
                chars.next();
            }
            '/' if chars.clone().nth(1) == Some('/') => {
                for next in chars.by_ref() {
                    if next == '\n' {
                        break;
                    }
                }
            }
            '/' if chars.clone().nth(1) == Some('*') => {
                chars.next();
                chars.next();
                while let Some(next) = chars.next() {
                    if next == '*' && chars.peek() == Some(&'/') {
                        chars.next();
                        break;
                    }
                }
            }
            '0'..='9' => {
                chars.next();
                let mut number = ch.to_string();
                while matches!(chars.peek(), Some('0'..='9')) {
                    number.push(chars.next().expect("a digit"));
                }
                tokens.push(Token::Number(number));
            }
            '_' | '$' | 'a'..='z' | 'A'..='Z' => {
                chars.next();
                let mut ident = ch.to_string();
                while matches!(
                    chars.peek(),
                    Some('_' | '$' | 'a'..='z' | 'A'..='Z' | '0'..='9')
                ) {
                    ident.push(chars.next().expect("an identifier character"));
                }
                tokens.push(Token::Ident(ident));
            }
            _ => {
                chars.next();
                tokens.push(Token::Punct(ch));
            }
        }
    }
    tokens
}

struct Header<'a> {
    tokens: &'a [Token],
    position: usize,
}

impl Header<'_> {
    fn next(&mut self) -> Result<&Token, HeaderError> {
        let token = self
            .tokens
            .get(self.position)
            .ok_or(HeaderError::Malformed("it ends early"))?;
        self.position += 1;
        Ok(token)
    }

    fn parse(mut self) -> Result<Vec<PortDecl>, HeaderError> {
        match self.next()? {
            Token::Punct('(') => {}
            Token::Punct('#') => return Err(HeaderError::Unsupported("a parameter list")),
            _ => return Err(HeaderError::NotAnsiPortList),
        }
        let mut ports = Vec::new();
        loop {
            let direction = match self.next()? {
                Token::Ident(ident) if ident == "input" => Direction::Input,
                Token::Ident(ident) if ident == "output" => Direction::Output,
                Token::Ident(ident) if ident == "inout" => {
                    return Err(HeaderError::Unsupported("`inout`"))
                }
                _ => return Err(HeaderError::NotAnsiPortList),
            };
            if matches!(self.tokens.get(self.position), Some(Token::Ident(ident)) if ident == "wire" || ident == "reg")
            {
                self.next()?;
            }
            let mut width = 1;
            if self.tokens.get(self.position) == Some(&Token::Punct('[')) {
                self.next()?;
                let msb = self.range_bound()?;
                if self.next()? != &Token::Punct(':') {
                    return Err(HeaderError::Malformed("a port range needs `:`"));
                }
                let lsb = self.range_bound()?;
                if self.next()? != &Token::Punct(']') {
                    return Err(HeaderError::Malformed("a port range needs `]`"));
                }
                width = msb.abs_diff(lsb).saturating_add(1);
            }
            let Token::Ident(name) = self.next()? else {
                return Err(HeaderError::Malformed("a port needs a name"));
            };
            ports.push(PortDecl {
                name: name.clone(),
                direction,
                width,
            });
            match self.next()? {
                Token::Punct(',') => continue,
                Token::Punct(')') => break,
                _ => return Err(HeaderError::Malformed("ports are separated by `,`")),
            }
        }
        match self.next()? {
            Token::Punct(';') => Ok(ports),
            _ => Err(HeaderError::Malformed("the port list needs `;`")),
        }
    }

    fn range_bound(&mut self) -> Result<usize, HeaderError> {
        match self.next()? {
            Token::Number(number) => number
                .parse()
                .map_err(|_| HeaderError::Malformed("the range bound is too large")),
            _ => Err(HeaderError::Unsupported("a non-constant port range")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ansi_port_lists_are_read_in_declaration_order() {
        let source = "module m #(unused)\nendmodule\n// module decoy (input x);\n/* block */ module top (\n  input [7:0] a,\n  input wire cin,\n  output reg [3:0] y,\n  output [0:3] z\n);\nassign y = a;\nendmodule\n";
        assert_eq!(
            ports(source, "top").unwrap(),
            [
                PortDecl {
                    name: "a".to_string(),
                    direction: Direction::Input,
                    width: 8
                },
                PortDecl {
                    name: "cin".to_string(),
                    direction: Direction::Input,
                    width: 1
                },
                PortDecl {
                    name: "y".to_string(),
                    direction: Direction::Output,
                    width: 4
                },
                PortDecl {
                    name: "z".to_string(),
                    direction: Direction::Output,
                    width: 4
                },
            ]
        );
        assert_eq!(ports(source, "missing"), Err(HeaderError::ModuleNotFound));
    }

    #[test]
    fn anything_beyond_a_plain_ansi_list_is_rejected() {
        assert_eq!(
            ports("module m (a, b);\ninput a;\nendmodule", "m"),
            Err(HeaderError::NotAnsiPortList)
        );
        assert_eq!(
            ports("module m;\nendmodule", "m"),
            Err(HeaderError::NotAnsiPortList)
        );
        assert_eq!(
            ports("module m (input a, inout b);\nendmodule", "m"),
            Err(HeaderError::Unsupported("`inout`"))
        );
        assert_eq!(
            ports("module m #(parameter W = 8) (input a);\nendmodule", "m"),
            Err(HeaderError::Unsupported("a parameter list"))
        );
        assert_eq!(
            ports("module m (input [W-1:0] a);\nendmodule", "m"),
            Err(HeaderError::Unsupported("a non-constant port range"))
        );
        assert_eq!(
            ports("module m (input [7:0 a);\nendmodule", "m"),
            Err(HeaderError::Malformed("a port range needs `]`"))
        );
        assert_eq!(
            ports("module m (input a input b);\nendmodule", "m"),
            Err(HeaderError::Malformed("ports are separated by `,`"))
        );
        assert_eq!(
            ports("module m (input a)\nendmodule", "m"),
            Err(HeaderError::Malformed("the port list needs `;`"))
        );
        assert_eq!(
            ports("module m (input a, output", "m"),
            Err(HeaderError::Malformed("it ends early"))
        );
        assert_eq!(
            ports("module m (input signed a);\nendmodule", "m"),
            Err(HeaderError::Malformed("ports are separated by `,`"))
        );
        assert_eq!(
            ports("module m (input [7:0], output b);\nendmodule", "m"),
            Err(HeaderError::Malformed("a port needs a name"))
        );
    }
}
