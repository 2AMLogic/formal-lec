# formal-lec

A from-scratch, MIT-licensed Rust logical equivalence checker (LEC) and bounded SystemVerilog Assertion (SVA) property-checking engine for RTL and gate-level netlists.

**Status: foundational work in progress.** The clean-room MIT licence gate,
structurally hashed AIG, incremental CDCL SAT solver, Tseitin AIG-to-SAT
encoder, RUP-checked DRAT proofs, Liberty cell-function parser, structural
Verilog parser, combinational miter checker with replayable JSON witnesses,
SAT sweeping of the miter, bounded sequential checker that unrolls two
netlists from reset, bounded checker of SystemVerilog concurrent assertions
against one netlist, and differential harness with optional Yosys, ABC, SAT
solver, and DRAT checker oracles are in place. A browser (WebAssembly)
workbench for combinational checks is in [`formal-lec-wasm/`](formal-lec-wasm/)
and [`site/`](site/).

See [ROADMAP.md](ROADMAP.md) for direction, [WORK_PLAN.md](WORK_PLAN.md) for
the backlog snapshot and
[WORK_LOG.md](WORK_LOG.md) for completed work.

## Why build this

Synthesis transformations, buffer trees, ECO netlist repairs, and multi-PDK retargets need mathematical equivalence proofs rather than simulation sampling alone. Today [klayout-tools](https://github.com/2AMLogic/klayout-tools) shells out to external subprocesses for equivalence checks while [iapyx](https://github.com/2AMLogic/iapyx) and [chronos](https://github.com/2AMLogic/chronos) already process structural Verilog and SystemVerilog in Rust. `formal-lec` provides a clean-room MIT Rust miter, AIG/fraig, CDCL SAT, and `k`-induction engine with deterministic JSON counterexamples.

## The plan

1. **Licence gate and black-box differential miter harness.** Enforce `cargo-deny`, copyleft notice checks, and spec-route PR isolation alongside differential tests against external black-box Yosys (`equiv_simple`/`equiv_induct`) and ABC (`cec`).
2. **And-Inverter Graph (AIG) and clean-room CDCL SAT core.** Structural hashing, constant propagation, Tseitin CNF encoding, watched-literal CDCL solver, and UNSAT DRAT proof emission.
3. **Combinational LEC miter builder.** Structural Verilog + Liberty cell Boolean function ingestion, key-point matching (ports and state elements), fraiging/sweeping, and minimal counterexample vector extraction.
4. **Sequential LEC (`k`-induction and bounded model checking).** Latch/flip-flop state-correspondence unrolling, reset initialization, and invariant induction across retimed or clock-gated pipelines. The first half, bounded model checking from reset over single-clock flip-flop netlists, has landed as `formal_lec::seq` ([`ROADMAP.md`](ROADMAP.md) §Sequential LEC scope).
5. **Bounded SVA safety property checker.** Concurrent `assert property` / `assume property` checking and `cover property` reachability against one netlist, to a depth. An implication or followed-by takes a sequence on the left and a property on the right, so `req |=> gnt |=> done` means `req |=> (gnt |=> done)`. Sequences join Boolean expressions by `##N` with a constant `N` or by `##[m:n]`. They may repeat a term `[*n]` or `[*m:n]` (`m` may be 0, where the position allows an empty match), `[->n]`, `[->m:n]`, `[=n]` or `[=m:n]` (`m >= 1`), repeat a parenthesized or named sequence with the consecutive forms (`(a ##1 b)[*2]`, `s[+]`), leave any of those ranges without an upper bound (`##[m:$]`, `##[*]`, `##[+]`, `[*m:$]`, `[*]`, `[+]`, `[->m:$]`, `[=m:$]`), and read `$past`, `$rose`, `$fell`, `$stable` and `$changed`, with `$onehot`, `$onehot0` and `$countones` over vectors, and compare them with `==`, `!=`, `<`, `<=`, `>` and `>=` across differing widths. Sequences and properties compose with `and`, `or`, `intersect`, `not`, `throughout`, `within`, `first_match`, `if`-`else`, `implies`, `iff`, `#-#` and `#=#`. It has landed as `formal_lec::sva` and `formal_lec::sva::bounded` ([`ROADMAP.md`](ROADMAP.md) §SVA checker scope), with replayable JSON witnesses and a VCD trace of a violated assertion or a reached cover (`formal-lec sva --vcd`).

## Attaching a checker

A checker can live in its own Verilog file. For example, this file attaches
an assertion to every instance of `fifo` and samples the signals of that instance.

```systemverilog
module fifo_checks(input clk, input full, input push);
    p_space: assert property (@(posedge clk) !(full && push));
endmodule
bind fifo fifo_checks chk (.*);
```

Run `formal-lec sva --netlist design.v --lib cells.lib --verilog fifo_checks.sv --depth 8`.
A failure in instance `u0` is reported as `u0.chk.p_space`. Use
`bind top.u0 fifo_checks chk (.*);` to check just that instance.

## Correctness

Every module is tested against analytical / synthetic cases with known exact
answers and differentially checked against Yosys, ABC, and external SAT solvers run as black-box oracle binaries — sharing zero
oracle source code.

## Licence

MIT. See [`LICENSE`](LICENSE) and [`CONTRIBUTING.md`](CONTRIBUTING.md).
