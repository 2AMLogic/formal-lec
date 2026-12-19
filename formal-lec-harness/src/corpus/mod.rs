//! The six original structural Verilog pairs.
//!
//! Each fixture binds two Verilog modules to their evaluated behavior and to
//! the four-state vectors they are expected to produce. The first three pairs
//! are equivalent over concrete inputs, the last three are not.

mod adder8;
mod carry_polarity;
mod corner_minterm;
mod demorgan;
mod mux4;
mod shift_tap;

use crate::design::Pair;
use crate::logic::{Signal, SignalMap};

/// Every fixture, in a fixed order.
pub static ALL: [Pair; 6] = [
    adder8::PAIR,
    demorgan::PAIR,
    mux4::PAIR,
    carry_polarity::PAIR,
    shift_tap::PAIR,
    corner_minterm::PAIR,
];

/// The fixture with that name.
pub fn get(name: &str) -> Option<&'static Pair> {
    ALL.iter().find(|pair| pair.name == name)
}

/// An output map built from `(port, value)` pairs.
fn outputs<const N: usize>(entries: [(&'static str, Signal); N]) -> SignalMap {
    entries
        .into_iter()
        .map(|(name, signal)| (name.to_string(), signal))
        .collect()
}

/// A one-bit signal.
fn bit(bit: crate::logic::Bit) -> Signal {
    Signal::new(vec![bit])
}
