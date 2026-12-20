//! Four-state logic values and bit-vectors.
//!
//! Gate semantics follow the primitive tables of IEEE Std 1364. Logic gates,
//! including `buf`, read a `z` input as `x`. The conditional operator forwards
//! the selected bit and preserves equal data bits under an unknown select.

use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// One four-state logic bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bit {
    Zero,
    One,
    Unknown,
    HighImpedance,
}

impl Bit {
    /// The bit for a Verilog literal digit, lower or upper case.
    pub const fn from_char(digit: char) -> Option<Bit> {
        match digit {
            '0' => Some(Bit::Zero),
            '1' => Some(Bit::One),
            'x' | 'X' => Some(Bit::Unknown),
            'z' | 'Z' => Some(Bit::HighImpedance),
            _ => None,
        }
    }

    pub const fn as_char(self) -> char {
        match self {
            Bit::Zero => '0',
            Bit::One => '1',
            Bit::Unknown => 'x',
            Bit::HighImpedance => 'z',
        }
    }

    pub const fn from_bool(value: bool) -> Bit {
        if value {
            Bit::One
        } else {
            Bit::Zero
        }
    }

    /// `true` for `0` and `1`, the only values a concrete witness may carry.
    pub const fn is_concrete(self) -> bool {
        matches!(self, Bit::Zero | Bit::One)
    }

    /// The output of a `not` gate: an `x` or `z` input gives `x`.
    pub const fn not(self) -> Bit {
        match self {
            Bit::Zero => Bit::One,
            Bit::One => Bit::Zero,
            _ => Bit::Unknown,
        }
    }

    /// A `buf` gate passes concrete bits through and maps `x` and `z` to `x`.
    pub const fn buf(self) -> Bit {
        match self {
            Bit::HighImpedance => Bit::Unknown,
            bit => bit,
        }
    }

    /// The output of an `and` gate: `0` dominates, an unknown loses only to it.
    pub const fn and(self, rhs: Bit) -> Bit {
        match (self, rhs) {
            (Bit::Zero, _) | (_, Bit::Zero) => Bit::Zero,
            (Bit::One, Bit::One) => Bit::One,
            _ => Bit::Unknown,
        }
    }

    /// The output of an `or` gate: `1` dominates, an unknown loses only to it.
    pub const fn or(self, rhs: Bit) -> Bit {
        match (self, rhs) {
            (Bit::One, _) | (_, Bit::One) => Bit::One,
            (Bit::Zero, Bit::Zero) => Bit::Zero,
            _ => Bit::Unknown,
        }
    }

    /// The output of an `xor` gate: any unknown input gives `x`.
    pub const fn xor(self, rhs: Bit) -> Bit {
        if !self.is_concrete() || !rhs.is_concrete() {
            Bit::Unknown
        } else if matches!((self, rhs), (Bit::Zero, Bit::Zero) | (Bit::One, Bit::One)) {
            Bit::Zero
        } else {
            Bit::One
        }
    }

    pub const fn nand(self, rhs: Bit) -> Bit {
        self.and(rhs).not()
    }

    pub const fn nor(self, rhs: Bit) -> Bit {
        self.or(rhs).not()
    }

    pub const fn xnor(self, rhs: Bit) -> Bit {
        self.xor(rhs).not()
    }

    /// The conditional operator `select ? when_set : when_clear`, per bit: a
    /// concrete select picks a data bit, an unknown select keeps the data bits
    /// that agree and yields `x` where they differ.
    pub const fn select(select: Bit, when_clear: Bit, when_set: Bit) -> Bit {
        match select {
            Bit::Zero => when_clear,
            Bit::One => when_set,
            _ if Bit::same(when_clear, when_set) => when_clear,
            _ => Bit::Unknown,
        }
    }

    const fn same(lhs: Bit, rhs: Bit) -> bool {
        matches!(
            (lhs, rhs),
            (Bit::Zero, Bit::Zero)
                | (Bit::One, Bit::One)
                | (Bit::Unknown, Bit::Unknown)
                | (Bit::HighImpedance, Bit::HighImpedance)
        )
    }

    /// An n-input `and` gate over its inputs, in order.
    pub fn all(bits: impl IntoIterator<Item = Bit>) -> Bit {
        bits.into_iter().fold(Bit::One, Bit::and)
    }

    /// An n-input `or` gate over its inputs, in order.
    pub fn any(bits: impl IntoIterator<Item = Bit>) -> Bit {
        bits.into_iter().fold(Bit::Zero, Bit::or)
    }
}

/// A vector of four-state bits; `bits[0]` is the least significant bit.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Signal {
    bits: Vec<Bit>,
}

/// A signal value that is not a valid `<width>'b<digits>` literal, or a
/// literal table that names one signal twice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignalParseError {
    MissingWidth,
    BadWidth,
    BinaryBaseOnly,
    ZeroWidth,
    BadDigit(char),
    LengthMismatch { width: usize, found: usize },
    DuplicateName { name: String },
}

impl fmt::Display for SignalParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SignalParseError::MissingWidth => write!(f, "expected a decimal width before `'b`"),
            SignalParseError::BadWidth => write!(f, "the width is not a decimal number"),
            SignalParseError::BinaryBaseOnly => {
                write!(f, "only binary (`'b`) literals are supported")
            }
            SignalParseError::ZeroWidth => write!(f, "the width must be at least 1"),
            SignalParseError::BadDigit(digit) => write!(f, "`{digit}` is not a 0, 1, x or z digit"),
            SignalParseError::LengthMismatch { width, found } => {
                write!(f, "a width of {width} needs {width} digits, found {found}")
            }
            SignalParseError::DuplicateName { name } => write!(f, "`{name}` is named twice"),
        }
    }
}

impl std::error::Error for SignalParseError {}

impl Signal {
    pub const fn new(bits: Vec<Bit>) -> Signal {
        Signal { bits }
    }

    /// A signal of `width` copies of `bit`.
    pub fn filled(width: usize, bit: Bit) -> Signal {
        Signal {
            bits: vec![bit; width],
        }
    }

    /// A signal of `width` zeros.
    pub fn zero(width: usize) -> Signal {
        Signal::filled(width, Bit::Zero)
    }

    /// A concrete signal of `width` bits, truncating or zero-extending `value`.
    pub fn from_uint(width: usize, value: u64) -> Signal {
        Signal {
            bits: (0..width)
                .map(|index| {
                    Bit::from_bool(index < u64::BITS as usize && (value >> index) & 1 != 0)
                })
                .collect(),
        }
    }

    pub fn width(&self) -> usize {
        self.bits.len()
    }

    /// Bit `index`, counting from the least significant bit.
    pub fn bit(&self, index: usize) -> Bit {
        self.bits[index]
    }

    pub fn bits(&self) -> &[Bit] {
        &self.bits
    }

    pub fn is_concrete(&self) -> bool {
        self.bits.iter().all(|bit| bit.is_concrete())
    }

    /// The unsigned value of a concrete signal, or `None` when any bit is `x` or `z`.
    pub fn to_uint(&self) -> Option<u64> {
        if !self.is_concrete() {
            return None;
        }
        Some(
            self.bits
                .iter()
                .rev()
                .fold(0u64, |value, bit| value << 1 | u64::from(*bit == Bit::One)),
        )
    }

    /// The digits of the signal, most significant first.
    pub fn digits(&self) -> String {
        self.bits.iter().rev().map(|bit| bit.as_char()).collect()
    }

    /// Parse a `<width>'b<digits>` literal such as `8'b0000x1z`.
    pub fn parse(literal: &str) -> Result<Signal, SignalParseError> {
        let (width, digits) = literal
            .split_once('\'')
            .ok_or(SignalParseError::MissingWidth)?;
        if !matches!(digits.as_bytes().first(), Some(b'b') | Some(b'B')) {
            return Err(SignalParseError::BinaryBaseOnly);
        }
        let width: usize = width.parse().map_err(|_| SignalParseError::BadWidth)?;
        if width == 0 {
            return Err(SignalParseError::ZeroWidth);
        }
        let digits = &digits[1..];
        if digits.len() != width {
            return Err(SignalParseError::LengthMismatch {
                width,
                found: digits.len(),
            });
        }
        let mut bits = Vec::with_capacity(width);
        for digit in digits.chars().rev() {
            bits.push(Bit::from_char(digit).ok_or(SignalParseError::BadDigit(digit))?);
        }
        Ok(Signal { bits })
    }
}

impl FromStr for Signal {
    type Err = SignalParseError;

    fn from_str(literal: &str) -> Result<Signal, SignalParseError> {
        Signal::parse(literal)
    }
}

impl fmt::Display for Signal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}'b{}", self.width(), self.digits())
    }
}

impl Serialize for Signal {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Signal {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Signal, D::Error> {
        let literal = String::deserialize(deserializer)?;
        Signal::parse(&literal).map_err(serde::de::Error::custom)
    }
}

/// Named signals, sorted by name so that serialized maps are deterministic.
pub type SignalMap = std::collections::BTreeMap<String, Signal>;

/// Parse a table of `(name, literal)` pairs into a signal map; a name that
/// appears twice is an error.
pub fn signals(entries: &[(&str, &str)]) -> Result<SignalMap, SignalParseError> {
    let mut map = SignalMap::new();
    for (name, literal) in entries {
        let signal = Signal::parse(literal)?;
        if map.insert((*name).to_string(), signal).is_some() {
            return Err(SignalParseError::DuplicateName {
                name: (*name).to_string(),
            });
        }
    }
    Ok(map)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn logic_gates_follow_the_primitive_tables() {
        let (z, o, x, hz) = (Bit::Zero, Bit::One, Bit::Unknown, Bit::HighImpedance);
        for unknown in [x, hz] {
            assert_eq!(z.and(unknown), z);
            assert_eq!(o.and(unknown), x);
            assert_eq!(unknown.and(unknown), x);
            assert_eq!(o.or(unknown), o);
            assert_eq!(z.or(unknown), x);
            assert_eq!(unknown.or(unknown), x);
            assert_eq!(z.xor(unknown), x);
            assert_eq!(o.xor(unknown), x);
            assert_eq!(z.nand(unknown), o);
            assert_eq!(o.nor(unknown), z);
            assert_eq!(z.xnor(unknown), x);
            assert_eq!(unknown.not(), x);
            assert_eq!(unknown.buf(), x);
        }
        assert_eq!(z.and(o), z);
        assert_eq!(o.and(o), o);
        assert_eq!(z.or(z), z);
        assert_eq!(z.xor(o), o);
        assert_eq!(o.xor(o), z);
        assert_eq!(o.xnor(o), o);
        assert_eq!(z.nand(z), o);
        assert_eq!(z.nor(z), o);
        assert_eq!(z.not(), o);
        assert_eq!(z.buf(), z);
        assert_eq!(o.buf(), o);
    }

    #[test]
    fn conditional_operator_merges_equal_bits_under_an_unknown_select() {
        let (z, o, x, hz) = (Bit::Zero, Bit::One, Bit::Unknown, Bit::HighImpedance);
        assert_eq!(Bit::select(z, z, o), z);
        assert_eq!(Bit::select(o, z, o), o);
        for select in [x, hz] {
            assert_eq!(Bit::select(select, z, o), x);
            assert_eq!(Bit::select(select, o, o), o);
            assert_eq!(Bit::select(select, o, hz), x);
            assert_eq!(Bit::select(select, hz, hz), hz);
        }
    }

    #[test]
    fn multi_input_gates_fold_in_input_order() {
        assert_eq!(Bit::all([Bit::Zero, Bit::Unknown]), Bit::Zero);
        assert_eq!(Bit::all([Bit::One, Bit::HighImpedance]), Bit::Unknown);
        assert_eq!(Bit::any([Bit::One, Bit::Unknown]), Bit::One);
        assert_eq!(Bit::any([Bit::Zero, Bit::HighImpedance]), Bit::Unknown);
        assert_eq!(Bit::all([]), Bit::One);
        assert_eq!(Bit::any([]), Bit::Zero);
    }

    #[test]
    fn literals_parse_and_print_most_significant_bit_first() {
        let signal = Signal::parse("8'b00000x1z").unwrap();
        assert_eq!(signal.width(), 8);
        assert_eq!(signal.bit(0), Bit::HighImpedance);
        assert_eq!(signal.bit(1), Bit::One);
        assert_eq!(signal.bit(2), Bit::Unknown);
        assert_eq!(signal.bit(7), Bit::Zero);
        assert_eq!(signal.to_uint(), None);
        assert_eq!(signal.digits(), "00000x1z");
        assert_eq!(signal.to_string(), "8'b00000x1z");
        assert_eq!("8'B00000X1Z".parse::<Signal>().unwrap(), signal);
        assert_eq!(
            signal,
            serde_json::from_str::<Signal>(r#""8'b00000x1z""#).unwrap()
        );
    }

    #[test]
    fn concrete_signals_convert_to_and_from_integers() {
        let signal = Signal::parse("4'b1010").unwrap();
        assert_eq!(signal.to_uint(), Some(10));
        assert_eq!(Signal::from_uint(4, 10), signal);
        assert_eq!(Signal::from_uint(4, 0x1a), signal);
        let wide = Signal::from_uint(65, u64::MAX);
        assert_eq!(wide.bit(63), Bit::One);
        assert_eq!(wide.bit(64), Bit::Zero);
        assert_eq!(Signal::from_uint(4, 10).to_uint(), Some(10));
        assert_eq!(Signal::zero(3), Signal::parse("3'b000").unwrap());
        assert_eq!(
            Signal::filled(2, Bit::Unknown),
            Signal::parse("2'bxx").unwrap()
        );
        assert!(signal.is_concrete());
        assert!(!Signal::parse("1'bz").unwrap().is_concrete());
    }

    #[test]
    fn malformed_literals_are_rejected() {
        let cases = [
            ("00001010", SignalParseError::MissingWidth),
            ("'b1010", SignalParseError::BadWidth),
            ("8'o77", SignalParseError::BinaryBaseOnly),
            ("0'b", SignalParseError::ZeroWidth),
            ("4'b101?", SignalParseError::BadDigit('?')),
            (
                "8'b1010",
                SignalParseError::LengthMismatch { width: 8, found: 4 },
            ),
            (
                "2'b101",
                SignalParseError::LengthMismatch { width: 2, found: 3 },
            ),
        ];
        for (literal, error) in cases {
            assert_eq!(Signal::parse(literal), Err(error.clone()), "{literal}");
            assert!(!error.to_string().is_empty());
        }
        assert!(serde_json::from_str::<Signal>(r#""2'b1x2""#).is_err());
    }

    #[test]
    fn signal_maps_are_sorted_by_name() {
        let map = signals(&[("cin", "1'b1"), ("a", "2'b01")]).unwrap();
        assert_eq!(
            map.keys().map(String::as_str).collect::<Vec<_>>(),
            ["a", "cin"]
        );
        assert_eq!(
            signals(&[("a", "1'bx"), ("a", "1'b0")]),
            Err(SignalParseError::DuplicateName {
                name: "a".to_string()
            })
        );
        assert!(signals(&[("a", "1'bx"), ("b", "b1")]).is_err());
    }
}
