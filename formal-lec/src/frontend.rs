//! Front ends that read design formats into named structural models.
//!
//! Every front end stands on its own: a reader imports neither another reader
//! nor the checker's engines, and each keeps the names — cells, pins, state
//! symbols, modules, nets — that later stages match on.

pub mod liberty;
pub mod verilog;
