//! From-scratch, MIT-licensed building blocks for logic equivalence
//! checking: structural Verilog and Liberty readers ([`frontend`]),
//! structurally hashed And-Inverter Graphs ([`aig`]), Tseitin CNF encoding
//! ([`tseitin`]), an incremental CDCL SAT solver with DRAT proof output
//! ([`sat`]), and an independent RUP proof checker ([`rup`]).
//!
//! [`lec::check`] compares mapped netlists using their Liberty cell models.
//! When structural hashing leaves endpoints unresolved, a SAT sweeping pass
//! ([`lec::sweep`]) merges internal nodes that the solver proves equal
//! before the checker queries the endpoints. [`lec::certify`] returns an
//! `Equivalent` verdict only with a certificate: the miter before sweeping,
//! and a DRAT refutation of it that [`rup`] checks before it is returned.
//! [`seq::check`] unrolls two netlists from reset and searches, cycle by
//! cycle, for an input sequence on which an output differs: a bounded check,
//! not a proof. [`seq::induction`] proves the same equivalence for all time
//! by `k`-induction, with a certificate of checked DRAT refutations.
//! [`seq::safety`] unrolls one netlist the same way and asks whether a named
//! net can take a forbidden value. [`seq::trace`] writes the witness of a
//! sequential difference as a VCD file of both netlists, with [`vcd`], a
//! writer for the format of IEEE Std 1364. [`sva`] reads a subset of SystemVerilog
//! concurrent assertions and judges them on a finite trace, and
//! [`sva::bounded`] checks them against a netlist: it compiles each property
//! onto the bounded search and reports a bounded pass, a violation with
//! a witness, or binding diagnostics for each assertion. If assumptions
//! become contradictory, the report retains earlier results and gives the
//! first unreachable cycle. [`sva::induction`] proves each assertion for all
//! time by `k`-induction, with a certificate of checked DRAT refutations.
//! [`sva::bounded::trace`] writes the witness of a violated assertion as a
//! VCD trace of the netlist, judged by [`sva::Property::evaluate`] before
//! the file is given.

pub mod aig;
pub mod frontend;
pub mod lec;
pub mod limit;
pub mod rup;
pub mod sat;
pub mod seq;
pub mod sva;
mod trim;
pub mod tseitin;
pub mod vcd;

#[cfg(test)]
pub(crate) mod test_circuits;

#[cfg(test)]
mod tests {
    #[test]
    fn skeleton_builds() {
        assert_eq!(2 + 2, 4);
    }
}
