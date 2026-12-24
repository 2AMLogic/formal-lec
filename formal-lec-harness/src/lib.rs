//! `formal_lec_harness` — differential LEC benchmark harness.
//!
//! The harness holds six original structural Verilog pairs, classifies every
//! pair over its shared primary inputs with an independent four-state
//! evaluator and, when a Yosys executable is available, cross-checks the
//! verdicts and replays the oracle's witnesses. A second oracle compares BLIF
//! networks that Yosys converts with ABC `cec`, and two more check the
//! crate's SAT solver against an external solver and an external DRAT
//! checker:
//!
//! - [`logic`] is the four-state value type the evaluator computes with;
//! - [`design`] binds a Verilog module to its ports and its evaluated behavior;
//! - [`verilog`] reads a module header so that binding can be checked;
//! - [`corpus`] holds the fixtures and their four-state vectors;
//! - [`check`] classifies a pair, replays witnesses and checks the vectors;
//! - [`oracle`] runs Yosys, ABC on networks Yosys converts, and a SAT solver
//!   and a DRAT checker on the crate's own CNF formulas and proofs, as
//!   black-box subprocesses, and scripts the bounded sequence comparison
//!   with which Yosys checks the library's sequential checker;
//! - [`verdict`] is the JSON verdict schema both sides emit;
//! - [`report`] is the per-fixture summary of a full run;
//! - [`mapped`] holds the mapped netlist pairs of the checker's fixtures,
//!   [`evaluate`] evaluates them from the parsed netlist and library, and
//!   [`mutant`] seeds faults into them;
//! - [`lec`] is the differential check of `formal_lec::lec` against Yosys
//!   and ABC on those pairs and faults.
//!
//! Lists in the JSON surfaces are bounded: a counterexample names the
//! differing outputs only, and an oracle report keeps at most the last 8 KiB
//! of each process log and 200 bytes of the Yosys version line.

pub mod check;
pub mod corpus;
pub mod design;
pub mod evaluate;
pub mod lec;
pub mod logic;
pub mod mapped;
pub mod mutant;
pub mod oracle;
pub mod report;
pub mod verdict;
pub mod verilog;

pub use logic::{Signal, SignalMap};
pub use verdict::Verdict;
