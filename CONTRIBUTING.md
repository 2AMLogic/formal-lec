# Contributing

## The one hard rule: written from scratch, and MIT-clean

`formal-lec` is released under MIT. Everything in this repository is written from
scratch from published specifications, peer-reviewed papers, textbooks, and our
own measurements. No code, comments, lookup tables, error messages, or test
fixtures are copied or transliterated from another tool.

| Source | Licence | Rule |
|---|---|---|
| IEEE Std 1364 / IEEE Std 1800 specifications, open Liberty Boolean function syntax, peer-reviewed SAT/AIG/LEC literature (Mishchenko/Brayton fraiging, Silva-Sakallah/Moskewicz CDCL, Sheeran-Singh-Stalmarck k-induction), and MIT/ISC benchmarks | n/a / permissive | Read freely; cite the paper, standard, or clause in the implementing module |
| Copyleft SAT/SMT/model-checking engines or GPL synthesis/formal codebases | GPL / LGPL / AGPL | Run as external black-box programs only. Source strictly through the spec route below |

## The spec route for copyleft sources

1. **A spec issue names the source.** Title starts with `Spec:` and records the
   project, revision, and licence.
2. **The reading session writes only the spec.** Its PR touches `docs/specs/`
   and `docs/sources.md` only — zero Rust code, tests, or fixtures.
3. **The spec holds behaviour, not expression.** Mathematical definitions,
   observable semantics, file grammar, edge cases, and defaults — zero code
   excerpts or mirrored identifiers.
4. **A separate session reviews the spec** before merge.
5. **Implementing sessions read the spec, never the copyleft repository.**

## Oracle tools

The differential tests run Yosys, ABC, a SAT solver and a DRAT checker as
external black-box programs: nothing from them is copied into the tree or
enters the dependency graph. `scripts/oracle-tools.sh` obtains them. It
downloads the Yosys `v0.67` release tree (which carries ABC), the Kissat
`4.0.4` binary and the drat-trim source at `v05.22.2023`, checks each download
against a SHA-256 recorded in the script, builds Yosys and drat-trim, and
installs the four programs into a directory outside the repository. The CI
`oracle` job runs that script and then the live tests with
`FORMAL_LEC_REQUIRE_ORACLES` set, so a missing program fails the job; a local
run without the tools skips the live tests as before. To run them locally:

    scripts/oracle-tools.sh
    eval "$(scripts/oracle-tools.sh env)"
    cargo test -p formal-lec-harness -- --nocapture
