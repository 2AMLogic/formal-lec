# formal-lec

From-scratch, MIT-licensed Rust building blocks for logic equivalence checking: a combinational checker (LEC) and a bounded sequential checker, with structural Verilog and Liberty readers, structurally hashed And-Inverter Graphs (AIGs), Tseitin CNF encoding, an incremental CDCL SAT solver with DRAT proof output, and an independent RUP proof checker.

The combinational checker (`formal_lec::lec::check`) compares mapped netlists using their Liberty cell models. If all endpoint literals match after structural hashing, it reports equivalence immediately. Otherwise, a SAT sweeping pass (`formal_lec::lec::sweep`) merges internal nodes that the solver proves equal before the checker queries the endpoints. Its JSON report contains a proof result, replayable witnesses for differences, or diagnostics explaining why the comparison could not be completed.

The bounded sequential checker (`formal_lec::seq::check`) unrolls two netlists from a reset, cycle by cycle up to a depth, and searches for an input sequence on which a primary output differs. It matches inputs and outputs by name and no registers, so designs with different registers can be compared. It reports `bounded_equivalent` with the depth (not a proof), a replayable witness naming the first cycle and output that differ, or diagnostics. Only single-clock flip-flop netlists are supported; latches, gated or multiple clocks, and flip-flops whose clear and preset can be active together are diagnostics.

A reader and a trace evaluator for a subset of SystemVerilog concurrent assertions (`formal_lec::sva`) judge an `assert property` or `assume property` on one finite trace of net values; the accepted subset is listed in [`ROADMAP.md`](../ROADMAP.md) §SVA checker scope. Bounded SystemVerilog Assertion (SVA) property checking against a netlist is planned.

See the [workspace README](../README.md) for the architecture and plan.
