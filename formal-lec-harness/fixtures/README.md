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
