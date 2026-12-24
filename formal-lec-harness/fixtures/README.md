# Fixture corpus

Six original structural Verilog pairs, written for this repository. Every
directory holds `gold.v`, the reference design, and `gate.v`, the design under
test. The Rust model of each module lives in `src/corpus/` and is bound to the
Verilog text by the module header: `tests/corpus.rs` checks that the port list
the model claims is the one the header declares.

| Fixture | `gold.v` | `gate.v` | Expected |
|---|---|---|---|
| `adder8` | 8-bit ripple-carry adder from gate primitives | 8-bit adder with two 4-bit carry-lookahead blocks | equivalent |
| `demorgan` | AND, OR and NOR forms | the same functions as De Morgan rewrites in NAND and NOR gates | equivalent |
| `mux4` | 4:1 multiplexer as a tree of 2:1 multiplexers | 2-to-4 decoder with an AND-OR output | equivalent |
| `carry_polarity` | 1-bit full adder | the same adder with its carry output inverted | not equivalent |
| `shift_tap` | 8:1 tap selecting `data[sel]` | a tap off by one, selecting `data[sel + 1]` | not equivalent |
| `corner_minterm` | 2-bit equality comparator from XNOR gates | minterm sum without the `11 == 11` corner | not equivalent |

## Four-state behavior

The models evaluate `0`, `1`, `x` and `z` with the primitive gate tables of
IEEE Std 1364. Logic gates, including `buf`, read `z` as `x`. The conditional
operator forwards the selected data bit, including `z`, and keeps matching
data bits under an unknown select. The 2:1 multiplexer leaf of `mux4` is the
only behavioral module in the corpus (`assign y = s ? b : a;`). Every other
design uses only gate primitives.

Two-state equivalent designs need not agree in four-state logic, so each
vector in `src/corpus/` records the expected output of each design separately:

- with `sel = x1` and `d = 1010`, the multiplexer tree returns `1` because both
  candidate inputs are `1`, while the decoder returns `x` because its gate
  logic has lost that information;
- with `sel = 10` and `d = 0z00`, the tree returns `z` and the decoder `x`.

## Yosys oracle

With a Yosys executable (`YOSYS_BIN`, or `yosys` on `PATH`), `tests/oracle.rs`
compares each pair with the `equiv_make`, `equiv_simple`, `equiv_induct` and
`equiv_status` passes. A pair that is not proven is searched with
`miter -equiv -flatten` and `sat` for a concrete input assignment on which an
output differs. The miter names each input of the designs `in_<name>`. The
harness takes exactly that one prefix off, so an input that is itself called
`in_a` is read from `in_in_a`. The model must assign every declared input and
show nothing else but the miter's `trigger` output. The assignment is then
replayed through the Rust models before it counts. Without Yosys those tests
skip.

### Sequence oracle

With Yosys installed, `tests/sequence_oracle.rs` also checks the bounded
sequential checker (`formal_lec::seq`) of the library against Yosys. For
every pair of the library's fixtures, each side is read with its own Liberty
library, flattened and passed through `async2sync`; `miter -equiv -flatten
-make_assert` then asserts that the outputs of the two agree, and `sat -seq`
proves the assertion cycle by cycle from one cycle of reset. The checker's
depth `d` is the oracle's `d + 1` cycles: the oracle finds no difference
over `d + 1` cycles exactly when the checker reports `bounded_equivalent`
at depth `d`, and finds one over `N + 1` cycles but not over `N` exactly
when the checker reports a difference at cycle `N`. A pair that needs its
reset must differ in the first cycle for both without the reset. Run it with:

    cargo test -p formal-lec-harness --test sequence_oracle -- --nocapture

The version line Yosys printed is shown with `--nocapture`. Without Yosys
the live checks print `skipping: ...` and pass.

Each `OracleReport` carries the version line Yosys printed in `version`, cut
to 200 bytes. The line is read from the first 8 KiB of a process's stdout,
where Yosys prints it under its banner, and failing that from the last 1 MiB.
It is `null` when no process ran or neither part shows one. A phase that exits
non-zero is reported as `failed` together with that version, however much it
printed first, so a break that only one release shows can be told apart in the
report.

## ABC oracle

With both an ABC executable and Yosys, `tests/abc_oracle.rs` adds a second,
independent comparison. When set, `ABC_BIN` and `YOSYS_BIN` must each name an
executable file. An invalid override skips the check. For each unset variable,
the harness searches `PATH` for the corresponding tool, trying `abc` then
`yosys-abc` in each directory for ABC, and `yosys` for the converter.

For each side of a fixture Yosys runs `read_verilog`, `hierarchy -top` with the
module the fixture metadata declares, `flatten`, `synth -noabc` and
`write_blif`, so the BLIF networks keep the names of their primary inputs and
outputs (`cin`, `data[3]`), and `abc` compares the two networks with `cec`,
which matches them by name. The result goes into its own `AbcReport`, separate
from the Yosys `OracleReport`:

- `equivalent`: the `cec` output states `Networks are equivalent`, with or
  without `after structural hashing`;
- `mismatch`: it states `Networks are NOT EQUIVALENT` and prints one
  `Input pattern:` line. The pattern is mapped back onto the fixture's named
  inputs and replayed through the Rust models, and the mismatch counts only
  when an output differs there;
- `failed`, `unknown` or `skipped` for anything else: a conversion that exits
  non-zero or writes no network, a process that exceeds its time limit, an
  unrecognized or self-contradictory log, or a missing, incomplete or
  non-concrete pattern.

`abc` exits with status 0 whether the networks are equal, unequal or
unreadable, so the exit status alone never establishes a result. Every report
keeps the tail of each process log, bounded as for the Yosys oracle. If the
comparison prints more than 1 MiB to stdout, the report records a failure
with undetermined agreement because earlier verdicts may be missing.

Run the ABC corpus check with both executables installed:

    cargo test -p formal-lec-harness --test abc_oracle -- --nocapture

`ABC_BIN` and `YOSYS_BIN` select executables that are not on `PATH`. Without
the tools the live check prints `skipping: ...` and passes.

## SAT solver and DRAT checker oracles

`tests/sat_oracle.rs` turns the same differential check on the checker's own
SAT solver, `formal_lec::sat`. Its corpus is generated, not stored: random
3-SAT near the satisfiability threshold (4.26 clauses per variable, 30 to 50
variables, three seeds each), the pigeonhole principle with as many pigeons as
holes and with one more, and Tseitin encodings built on the AIG API of a
ripple-carry adder against a majority-carry adder that is sound or drops one
term of its carry. Each formula is first solved by a fresh instance of the
crate's solver. For SAT, the harness checks the assignment length against the
DIMACS header and evaluates every original clause. For UNSAT, it keeps the
lemmas of that solve as the DRAT proof.

Each external program then answers for the same formula:

- With `SAT_SOLVER_BIN` naming a solver that follows the SAT Competition
  conventions, the oracle writes the formula in DIMACS, runs the solver on
  that one file argument and reads its exit status together with its `s`
  line. For `s SATISFIABLE`, the `v` lines must give a model that assigns
  every variable of the header exactly once and satisfies every original
  clause. The model may span multiple `v` lines. An optional `0` ends the
  whole assignment. The two solvers may choose different valid assignments.
- With `DRAT_CHECKER_BIN` naming a `drat-trim`-compatible checker, the oracle
  writes the formula and the crate's proof as two files, runs the checker on
  them and reads `s VERIFIED` or `s NOT VERIFIED` together with the exit
  status. An additional or unrecognized `s` line fails the check. The proof of
  every unsatisfiable formula must be verified. On every case that needs a
  lemma, the checker must reject the same proof with every lemma dropped.
  A satisfiable formula has no refutation, so the checker is not run on it:
  the report is `skipped` and its agreement undetermined.

Each report goes into its own `SatReport` or `DratReport`:

- `satisfiable`: `s SATISFIABLE`, exit status 10 and a complete, valid model;
- `unsatisfiable`: `s UNSATISFIABLE` with exit status 20 and no `v` line;
- `unknown`: `s UNKNOWN` with exit status 0, or a solver that ran out of time;
- `verified` and `rejected`: the checker's stated result, with exit status 0
  and a nonzero status respectively;
- `failed`: anything else — an exit status that contradicts the `s` line, no
  `s` line or two of them, a missing, partial, inconsistent or falsifying
  model, any other exit status, a process killed by a signal, a checker that
  timed out or printed no result, or more than 1 MiB of stdout, since an
  earlier verdict may then be missing from the capture;
- `skipped`: the executable is missing, or a proof check was asked for a
  satisfiable formula.

A disagreement fails the test with the case identifier, its seed where it has
one and the bounded diagnostics of each process, as for the other oracles.
Nothing is searched for on `PATH`: with a variable unset that tool's test
prints `skipping: ...` and passes, while a variable that names no executable
file, or a program that cannot be run, fails it. Without both tools the
stand-in executables in the test file still cover every outcome. Run the
corpus with both configured:

    cargo test -p formal-lec-harness --test sat_oracle -- --nocapture

Only the conventions matter, not the program: the solver must take one DIMACS
file argument, exit with 10 or 20, and print `s SATISFIABLE` or
`s UNSATISFIABLE` with `v` lines for a model; the checker must take the
formula and the proof as file arguments and print `s VERIFIED` or
`s NOT VERIFIED`. A program that does not, such as a solver that prints its
verdict without the `s` prefix or omits the model, is reported as `failed`,
never as agreement.
