//! The mapped netlist pairs of the differential check of the checker.
//!
//! A [`MappedPair`] holds two structural Verilog netlists and the Liberty
//! library of each, as text. The checker ([`formal_lec::lec`]) reads them
//! through its own front end; the harness reads them through the same front
//! end for its [evaluator](crate::evaluate), and writes them to disk for the
//! Yosys and ABC oracles. [`fixtures`] lists the seven pairs of
//! `formal-lec/fixtures/lec/`, which the tests of the checker hold to their
//! own expectations only; [`mutate`](crate::mutant) seeds faults into them.

use formal_lec::frontend::liberty::{LibertyError, Library};
use formal_lec::frontend::verilog::{Design, Module, VerilogError};
use formal_lec::lec::{self, Limits, Netlist, Report};

use crate::evaluate::Evaluator;

/// One side of a pair: a netlist and the library of its cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Side {
    /// The module to compare.
    pub module: String,
    pub source: String,
    pub liberty: String,
}

/// A reference netlist (`gold`) and a netlist under test (`gate`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MappedPair {
    pub name: String,
    pub gold: Side,
    pub gate: Side,
}

/// Both sides of a pair, parsed.
pub struct Parsed {
    pub gold: (Design, Library),
    pub gate: (Design, Library),
}

#[derive(Debug)]
pub enum ParseError {
    Verilog(Side2, VerilogError),
    Liberty(Side2, LibertyError),
    /// The module to compare is not in the design, or the design holds
    /// other modules.
    Module(Side2, String),
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ParseError::Verilog(side, error) => {
                write!(f, "the {side} netlist does not parse: {error}")
            }
            ParseError::Liberty(side, error) => {
                write!(f, "the {side} library does not parse: {error}")
            }
            ParseError::Module(side, name) => {
                write!(f, "the {side} design does not single out module `{name}`")
            }
        }
    }
}

impl std::error::Error for ParseError {}

/// Which netlist of a pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side2 {
    Gold,
    Gate,
}

impl std::fmt::Display for Side2 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Side2::Gold => f.write_str("reference"),
            Side2::Gate => f.write_str("gate"),
        }
    }
}

impl Side2 {
    /// The side's role in the scripts of the Yosys oracles.
    pub fn design(self) -> &'static str {
        match self {
            Side2::Gold => "ref",
            Side2::Gate => "dut",
        }
    }
}

impl MappedPair {
    /// Parses both sides. The module to compare must be the only module of
    /// its design, as the fixtures are single-module files.
    pub fn parse(&self) -> Result<Parsed, ParseError> {
        let parse = |side: Side2, netlist: &Side| {
            let design =
                Design::parse(&netlist.source).map_err(|error| ParseError::Verilog(side, error))?;
            let library = Library::parse(&netlist.liberty)
                .map_err(|error| ParseError::Liberty(side, error))?;
            if design.modules().len() != 1 || design.modules()[0].name() != netlist.module {
                return Err(ParseError::Module(side, netlist.module.clone()));
            }
            Ok((design, library))
        };
        Ok(Parsed {
            gold: parse(Side2::Gold, &self.gold)?,
            gate: parse(Side2::Gate, &self.gate)?,
        })
    }
}

impl Parsed {
    /// The module and library of one side.
    pub fn side(&self, side: Side2) -> (&Module, &Library) {
        let (design, library) = match side {
            Side2::Gold => (&self.gold.0, &self.gold.1),
            Side2::Gate => (&self.gate.0, &self.gate.1),
        };
        (&design.modules()[0], library)
    }

    pub fn evaluator(&self, side: Side2) -> Evaluator<'_> {
        let (module, library) = self.side(side);
        Evaluator::new(module, library)
    }

    /// Runs the checker on the pair.
    pub fn check(&self, limits: &Limits) -> Report {
        let netlist = |side: Side2| {
            let (design, library) = match side {
                Side2::Gold => (&self.gold.0, &self.gold.1),
                Side2::Gate => (&self.gate.0, &self.gate.1),
            };
            Netlist {
                design,
                library,
                top: Some(design.modules()[0].name()),
            }
        };
        lec::check(&netlist(Side2::Gold), &netlist(Side2::Gate), limits)
    }
}

const GOLD_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gold_cells.lib");
const GATE_CELLS: &str = include_str!("../../formal-lec/fixtures/lec/gate_cells.lib");

fn side(module: &str, source: &str, liberty: &str) -> Side {
    Side {
        module: module.to_owned(),
        source: source.to_owned(),
        liberty: liberty.to_owned(),
    }
}

/// The seven pairs of `formal-lec/fixtures/lec/`, in file order.
pub fn fixtures() -> Vec<MappedPair> {
    let mut pairs = Vec::new();
    let mut add =
        |name: &str, module: &str, gold: &str, gold_cells: &str, gate: &str, gate_cells: &str| {
            pairs.push(MappedPair {
                name: name.to_owned(),
                gold: side(module, gold, gold_cells),
                gate: side(module, gate, gate_cells),
            });
        };
    add(
        "adder8",
        "adder8",
        include_str!("../../formal-lec/fixtures/lec/adder8_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/adder8_gate.v"),
        GATE_CELLS,
    );
    add(
        "adder8_bug",
        "adder8",
        include_str!("../../formal-lec/fixtures/lec/adder8_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/adder8_bug.v"),
        GATE_CELLS,
    );
    add(
        "adder16",
        "adder16",
        include_str!("../../formal-lec/fixtures/lec/adder16_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/adder16_gate.v"),
        GATE_CELLS,
    );
    add(
        "rotator",
        "rotator",
        include_str!("../../formal-lec/fixtures/lec/rotator_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/rotator_gate.v"),
        GOLD_CELLS,
    );
    add(
        "select4",
        "select4",
        include_str!("../../formal-lec/fixtures/lec/select4_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/select4_gate.v"),
        GATE_CELLS,
    );
    add(
        "counter",
        "counter",
        include_str!("../../formal-lec/fixtures/lec/counter_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/counter_gate.v"),
        GATE_CELLS,
    );
    add(
        "counter_bug",
        "counter",
        include_str!("../../formal-lec/fixtures/lec/counter_gold.v"),
        GOLD_CELLS,
        include_str!("../../formal-lec/fixtures/lec/counter_bug.v"),
        GATE_CELLS,
    );
    pairs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_fixture_parses_into_one_module_per_side() {
        let pairs = fixtures();
        assert_eq!(pairs.len(), 7);
        for pair in &pairs {
            let parsed = pair
                .parse()
                .unwrap_or_else(|error| panic!("{}: {error}", pair.name));
            let sequential = pair.name.starts_with("counter");
            for side in [Side2::Gold, Side2::Gate] {
                assert_eq!(
                    parsed.evaluator(side).sequential().unwrap(),
                    sequential,
                    "{} {side}",
                    pair.name
                );
            }
        }
    }
}
