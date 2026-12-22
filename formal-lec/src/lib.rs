//! From-scratch, MIT-licensed building blocks for combinational logic
//! equivalence checking (LEC): structural Verilog and Liberty readers
//! ([`frontend`]), structurally hashed And-Inverter Graphs ([`aig`]), Tseitin
//! CNF encoding ([`tseitin`]), an incremental CDCL SAT solver with DRAT proof
//! output ([`sat`]), and an independent RUP proof checker ([`rup`]).
//!
//! [`lec::check`] compares mapped netlists using their Liberty cell models.
//! When structural hashing leaves endpoints unresolved, a SAT sweeping pass
//! ([`lec::sweep`]) merges internal nodes that the solver proves equal
//! before the checker queries the endpoints. Sequential equivalence checking
//! and bounded SystemVerilog Assertion (SVA) property checking are planned.

pub mod aig;
pub mod frontend;
pub mod lec;
pub mod rup;
pub mod sat;
pub mod tseitin;

#[cfg(test)]
mod tests {
    #[test]
    fn skeleton_builds() {
        assert_eq!(2 + 2, 4);
    }
}
