//! Attribute instances (IEEE Std 1364-2005, 3.8). The lexer delimits one
//! instance as a token. Only grammar positions that accept it read its entries.

use super::{base_radix, error, Lexer, Parser, Token, TokenKind, VerilogError, MAX_EXPR_NESTING};

const MAX_ATTRIBUTE_BYTES: usize = 1 << 16;

impl<'a> Lexer<'a> {
    /// At an opening parenthesis, distinguish an attribute from the
    /// wildcard event control in `@(*)`.
    pub(super) fn opens_attribute(&self, paren: usize) -> bool {
        self.bytes.get(paren + 1) == Some(&b'*') && self.bytes.get(paren + 2) != Some(&b')')
    }

    pub(super) fn attribute(&mut self) -> Result<Token<'a>, VerilogError> {
        let (start, line) = (self.pos, self.line);
        let limit = self
            .text
            .floor_char_boundary(start.saturating_add(MAX_ATTRIBUTE_BYTES));
        let text = &self.text[..limit];
        let mut end = Lexer {
            text,
            bytes: text.as_bytes(),
            pos: start + 2,
            ..self.clone()
        };
        // piece skips comments, strings and escaped identifiers. Only an
        // exposed star immediately followed by a close parenthesis ends us.
        loop {
            match end.piece() {
                Ok(Some("*")) if end.bytes.get(end.pos) == Some(&b')') => break,
                Ok(Some(_)) => continue,
                Err(e) if end.pos < limit => return Err(e),
                _ if limit < self.text.len() => {
                    return Err(error(
                        line,
                        format!("an attribute instance exceeds {MAX_ATTRIBUTE_BYTES} bytes"),
                    ));
                }
                _ => return Err(error(line, "unterminated attribute instance")),
            }
        }
        self.pos = end.pos + 1;
        self.line = end.line;
        Ok(Token {
            line,
            ..self.token(TokenKind::Attribute, start)
        })
    }

    /// An unsigned decimal or real literal in metadata. Keep its spelling
    /// even when the exponent or integer would exceed a machine number.
    pub(super) fn attribute_number(&mut self) -> Result<Token<'a>, VerilogError> {
        let integer = self.number();
        let fraction = self.bytes.get(self.pos) == Some(&b'.')
            && self.bytes.get(self.pos + 1).is_some_and(u8::is_ascii_digit);
        if fraction {
            self.pos += 1;
            self.number();
        }
        let exponent = matches!(self.bytes.get(self.pos), Some(b'e' | b'E'));
        if exponent {
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                return Err(error(
                    self.line,
                    "expected digits in the attribute exponent",
                ));
            }
            self.number();
        }
        if fraction || exponent {
            Ok(self.token(TokenKind::Real, integer.start))
        } else {
            Ok(integer)
        }
    }
}

impl Parser<'_> {
    pub(super) fn attributes(&mut self) -> Result<(), VerilogError> {
        while self.token.kind == TokenKind::Attribute {
            let token = self.token;
            let body = &token.text[2..token.text.len() - 2];
            let mut entries = Parser::at_line(body, token.line, true)?;
            loop {
                if !entries.token.escaped && entries.token.text.starts_with('$') {
                    return Err(entries.error("expected an attribute name"));
                }
                entries.identifier("expected an attribute name")?;
                if entries.eat("=")? {
                    entries.attribute_expr(0)?;
                }
                if entries.token.kind == TokenKind::Eof {
                    break;
                }
                entries.expect(",")?;
            }
            self.advance()?;
        }
        Ok(())
    }

    /// Checks operand and operator syntax. Precedence and the value of a
    /// constant name have no bearing on the netlist, so no tree is built.
    fn attribute_expr(&mut self, depth: usize) -> Result<(), VerilogError> {
        if depth > MAX_EXPR_NESTING {
            return Err(self.error("attribute expression nesting is too deep"));
        }
        loop {
            while self.token.kind == TokenKind::Op
                && matches!(
                    self.token.text,
                    "+" | "-" | "!" | "~" | "&" | "~&" | "|" | "~|" | "^" | "~^" | "^~"
                )
            {
                self.advance()?;
            }
            self.attribute_primary(depth)?;
            while self.eat("[")? {
                self.attribute_expr(depth + 1)?;
                if self.eat(":")? || self.eat("+:")? || self.eat("-:")? {
                    self.attribute_expr(depth + 1)?;
                }
                self.expect("]")?;
            }
            if self.eat("?")? {
                self.attribute_expr(depth + 1)?;
                self.expect(":")?;
            } else if self.token.kind == TokenKind::Op
                && !matches!(self.token.text, "=" | "!" | "~" | "~&" | "~|")
            {
                self.advance()?;
            } else {
                return Ok(());
            }
        }
    }

    fn attribute_primary(&mut self, depth: usize) -> Result<(), VerilogError> {
        if self.eat("(")? {
            self.attribute_expr(depth + 1)?;
            if self.eat(":")? {
                self.attribute_expr(depth + 1)?;
                self.expect(":")?;
                self.attribute_expr(depth + 1)?;
            }
            self.expect(")")?;
        } else if self.eat("{")? {
            self.attribute_expr(depth + 1)?;
            if self.eat("{")? {
                self.attribute_list(depth + 1)?;
                self.expect("}")?;
            } else {
                while self.eat(",")? {
                    self.attribute_expr(depth + 1)?;
                }
            }
            self.expect("}")?;
        } else {
            match self.token.kind {
                TokenKind::Ident => {
                    self.identifier("expected an attribute value")?;
                    if self.eat("(")? {
                        if !self.at(")") {
                            self.attribute_list(depth + 1)?;
                        }
                        self.expect(")")?;
                    }
                }
                TokenKind::Number => {
                    self.advance()?;
                    if self.token.kind == TokenKind::Based {
                        self.attribute_based()?;
                    }
                }
                TokenKind::Based => self.attribute_based()?,
                TokenKind::String | TokenKind::Real => {
                    self.advance()?;
                }
                _ => return Err(self.error("expected an attribute value")),
            }
        }
        Ok(())
    }

    fn attribute_list(&mut self, depth: usize) -> Result<(), VerilogError> {
        loop {
            self.attribute_expr(depth)?;
            if !self.eat(",")? {
                return Ok(());
            }
        }
    }

    fn attribute_based(&mut self) -> Result<(), VerilogError> {
        let literal = self.token.text[1..].trim_start_matches(['s', 'S']);
        let digits = literal[1..].trim_start();
        let radix = base_radix(literal.as_bytes()[0]).expect("a based token");
        if digits.is_empty()
            || digits.starts_with('_')
            || !digits
                .chars()
                .all(|c| c.is_digit(radix) || matches!(c, 'x' | 'X' | 'z' | 'Z' | '?' | '_'))
        {
            return Err(self.error("invalid digits in an attribute constant"));
        }
        self.advance()?;
        Ok(())
    }
}
