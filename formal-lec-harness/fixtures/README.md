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
`equiv_status` passes. A pair that is not proven is searched with `equiv_miter`
and `sat` for a concrete input assignment on which an output differs, and that
assignment is replayed through the Rust models before it counts. Without Yosys
those tests skip.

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
