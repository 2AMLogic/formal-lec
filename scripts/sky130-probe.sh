#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# The opt-in SKY130 HD probe. It maps the block of
# formal-lec-harness/probes/sky130/probe_block.v with the SKY130 HD typical
# Liberty library, compares the netlists with formal-lec, and has Yosys judge
# the same pairs. Nothing in `cargo test` or CI runs it.
#
# The library is fetched at a pinned commit and checked against a pinned
# SHA-256 before anything reads it. It and every netlist stay under the work
# directory, which is not tracked.
#
# usage: scripts/sky130-probe.sh
#
#   SKY130_PROBE_DIR     work directory (default: target/sky130-probe)
#   SKY130_PROBE_LIMIT   time limit of each stage in seconds (default: 600)
#   YOSYS_BIN            the pinned Yosys (default: yosys on PATH)
#
# Exit status: 0 when the reduced block gave the expected result in both
# tools, for the mapped pair and for the mutant; 1 when it did not; 2 when the
# probe could not run. The other stages are recorded and do not change it.
set -euo pipefail

LIBERTY_COMMIT=b5dceb3c08fd30c9a1c5c0587bc6a57e0392080a
LIBERTY_SHA256=ec0e1067a35c8bf20b11e58d1e8ac53326067e4dac84a125cc1b917a3518d0d9
LIBERTY_URL="https://raw.githubusercontent.com/The-OpenROAD-Project/OpenROAD-flow-scripts/$LIBERTY_COMMIT/flow/platforms/sky130hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib"
YOSYS_PIN="Yosys 0.67+post (git sha1 b8e7da6f40ae8f552c116bf6c359b07c6533e159"

die() {
    echo "sky130-probe: $*" >&2
    exit 2
}

root=$(cd "$(dirname "$0")/.." && pwd)
work=${SKY130_PROBE_DIR:-$root/target/sky130-probe}
limit=${SKY130_PROBE_LIMIT:-600}
yosys=${YOSYS_BIN:-yosys}

[[ $limit =~ ^[1-9][0-9]*$ ]] || die "SKY130_PROBE_LIMIT is not a number of seconds: $limit"
for tool in bc curl sha256sum timeout cargo "$yosys"; do
    command -v "$tool" >/dev/null || die "missing tool: $tool"
done
version=$("$yosys" -V)
[[ $version == "$YOSYS_PIN"* ]] ||
    die "the pinned Yosys is '$YOSYS_PIN ...)', found '$version'"

# The library, checked before any tool reads it.
mkdir -p "$work/liberty"
liberty=$work/liberty/sky130_fd_sc_hd__tt_025C_1v80.lib
if [[ ! -f $liberty ]]; then
    curl -sSfL --max-time "$limit" -o "$liberty.part" "$LIBERTY_URL" ||
        die "could not fetch the library"
    mv "$liberty.part" "$liberty"
fi
echo "$LIBERTY_SHA256  $liberty" | sha256sum --check --status ||
    die "SHA-256 of $liberty is not $LIBERTY_SHA256; remove the file to fetch it again"

export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$root/target}
cargo build --quiet --release --manifest-path "$root/Cargo.toml" -p formal-lec ||
    die "could not build formal-lec"
lec=$(cd "$CARGO_TARGET_DIR" && pwd)/release/formal-lec

run=$work/run
rm -rf "$run"
mkdir -p "$run"
cp "$root/formal-lec-harness/probes/sky130/probe_block.v" "$run/"
cp "$liberty" "$run/lib.lib"
cd "$run"

echo "formal-lec: $(git -C "$root" rev-parse --short HEAD 2>/dev/null || echo unknown)"
echo "yosys: $version"
echo "liberty: $LIBERTY_COMMIT sha256 $LIBERTY_SHA256"
echo "host: $(uname -srm), $(nproc) CPUs"
echo "time limit per stage: $limit s"

# stage <name> <command...>: runs the command under the time limit, its output
# in <name>.log, and prints its exit status and wall time. STATUS keeps the
# status; 124 is the time limit.
stage() {
    local name=$1 start end
    shift
    start=$(date +%s.%N)
    STATUS=0
    timeout --kill-after=10 "$limit" "$@" >"$name.log" 2>&1 || STATUS=$?
    end=$(date +%s.%N)
    printf '\n[%s] exit %s, %.1f s%s\n' "$name" "$STATUS" \
        "$(echo "$end - $start" | bc)" \
        "$([[ $STATUS == 124 ]] && echo ", did not finish within the limit")"
}

# map <name> <defines> <synth options> <abc prepass>: maps the block to
# <name>.v. <name>.unnamed.v is the same netlist before the flip-flop
# instances are named after the nets they drive.
map() {
    local name=$1 defines=$2 synth=$3 prepass=$4
    cat >"$name.ys" <<YS
read_verilog $defines probe_block.v
synth -flatten -top probe_block -nofsm $synth
dfflibmap -liberty lib.lib
$prepass
abc -liberty lib.lib
hilomap -hicell sky130_fd_sc_hd__conb_1 HI -locell sky130_fd_sc_hd__conb_1 LO
opt_clean -purge
write_verilog -noattr $name.unnamed.v
read_liberty -lib -ignore_miss_func lib.lib
rename -wire -suffix _reg t:sky130_fd_sc_hd__df*
tee -o $name.stat stat -liberty lib.lib
write_verilog -noattr $name.v
YS
    stage "map-$name" "$yosys" -s "$name.ys"
    [[ $STATUS == 0 ]] || die "mapping $name failed; see $run/map-$name.log"
    echo "cells: $(awk '$NF == "cells" { print $1; exit }' "$name.stat")," \
        "flip-flops: $(grep -cE '^ *sky130_fd_sc_hd__df' "$name.v")"
}

# The head of the report formal-lec printed, cut to 400 bytes.
lec_stage() {
    local name=$1
    shift
    stage "$name" "$lec" "$@" --gold-lib lib.lib --gate-lib lib.lib
    if [[ -s $name.log ]]; then
        head -c 400 "$name.log"
        echo
    fi
}

verdict() {
    grep -o '^{"verdict":"[a-z_]*"' "$1.log" | cut -d'"' -f4 || true
}

# The two designs of a Yosys judgement. Automatic names are hidden so that
# equiv_make and the miter match ports and registers, not unrelated nets.
judge_header() {
    local side source
    for side in gold gate; do
        if [[ $side == gold ]]; then source=$1; else source=$2; fi
        cat <<YS
read_liberty -ignore_miss_func lib.lib
read_verilog $source.v
hierarchy -top probe_block
flatten
async2sync
rename -hide w:_*
rename probe_block $side
design -stash ${side}_side
YS
    done
    echo "design -copy-from gold_side -as gold gold"
    echo "design -copy-from gate_side -as gate gate"
}

# yosys_equiv <name> <gold> <gate>: the proof by equiv_induct.
yosys_equiv() {
    {
        judge_header "$2" "$3"
        printf '%s\n' "equiv_make gold gate eq" "hierarchy -top eq" \
            equiv_simple equiv_induct equiv_status
    } >"$1.ys"
    stage "$1" "$yosys" -s "$1.ys"
    grep -E 'unproven \$equiv cells|Of those cells' "$1.log" | tail -n 2 || true
}

# yosys_bounded <name> <gold> <gate>: a counterexample search over four cycles
# from reset.
yosys_bounded() {
    {
        judge_header "$2" "$3"
        printf '%s\n' "miter -equiv -flatten -make_assert gold gate m" "hierarchy -top m" \
            "sat -seq 4 -set-at 1 in_rst_n 0 -set-at 2 in_rst_n 1 -set-at 3 in_rst_n 1 -set-at 4 in_rst_n 1 -prove-asserts -show-inputs m"
    } >"$1.ys"
    stage "$1" "$yosys" -s "$1.ys"
    grep 'SAT proof finished' "$1.log" || true
}

equiv_proved() {
    grep -qE 'Of those cells [1-9][0-9]* are proven and 0 are unproven' "$1.log"
}

reset=(--reset rst_n --reset-polarity active-low)
prepass_b="abc -g AND,NAND,OR,NOR,XOR,XNOR,MUX"
ok=1

echo
echo "== reduced block: mapping A against mapping B"
map reduced_a -DPROBE_REDUCED -noalumacc ""
map reduced_b -DPROBE_REDUCED "-noalumacc -noshare" "$prepass_b"
lec_stage reduced-comb comb --gold reduced_a.v --gate reduced_b.v
[[ $(verdict reduced-comb) == equivalent ]] || ok=0
yosys_equiv reduced-yosys reduced_a reduced_b
equiv_proved reduced-yosys || ok=0
lec_stage reduced-seq seq --gold reduced_a.v --gate reduced_b.v --depth 2 "${reset[@]}"
lec_stage reduced-induction seq --gold reduced_a.v --gate reduced_b.v --induction 2 "${reset[@]}"
lec_stage reduced-unnamed comb --gold reduced_a.unnamed.v --gate reduced_b.unnamed.v
[[ $(verdict reduced-unnamed) == equivalent ]] || ok=0

echo
echo "== mutant: one nand2 of mapping B made a nor2"
sed '0,/sky130_fd_sc_hd__nand2_1 /s//sky130_fd_sc_hd__nor2_1 /' reduced_b.v >mutant.v
changed=$(diff reduced_b.v mutant.v | grep -c '^>' || true)
[[ $changed == 1 ]] || die "the mutant changes $changed lines, not 1"
lec_stage mutant-comb comb --gold reduced_a.v --gate mutant.v
[[ $(verdict mutant-comb) == non_equivalent ]] || ok=0
lec_stage mutant-seq seq --gold reduced_a.v --gate mutant.v --depth 3 "${reset[@]}"
yosys_bounded mutant-yosys reduced_a mutant
grep -q 'model found: FAIL' mutant-yosys.log || ok=0

echo
echo "== reduced block mapped with alumacc (the synth default) against mapping B"
map reduced_alumacc -DPROBE_REDUCED "" ""
lec_stage alumacc-seq seq --gold reduced_alumacc.v --gate reduced_b.v --depth 3 "${reset[@]}"
yosys_bounded alumacc-yosys reduced_alumacc reduced_b

echo
echo "== full block: mapping A against mapping B"
map full_a "" -noalumacc ""
map full_b "" "-noalumacc -noshare" "$prepass_b"
lec_stage full-comb comb --gold full_a.v --gate full_b.v
yosys_equiv full-yosys full_a full_b
lec_stage full-seq-2 seq --gold full_a.v --gate full_b.v --depth 2 "${reset[@]}"
lec_stage full-seq-4 seq --gold full_a.v --gate full_b.v --depth 4 "${reset[@]}"
lec_stage full-induction seq --gold full_a.v --gate full_b.v --induction 2 "${reset[@]}"

echo
echo "== mutant of the full block: one nand2 of mapping B made a nor2"
sed '0,/sky130_fd_sc_hd__nand2_1 /s//sky130_fd_sc_hd__nor2_1 /' full_b.v >full_mutant.v
changed=$(diff full_b.v full_mutant.v | grep -c '^>' || true)
[[ $changed == 1 ]] || die "the mutant changes $changed lines, not 1"
lec_stage full-mutant-seq seq --gold full_a.v --gate full_mutant.v --depth 4 "${reset[@]}"

echo
if [[ $ok == 1 ]]; then
    echo "result: the reduced pair and its mutant gave the expected verdicts in both tools"
else
    echo "result: the reduced pair or its mutant did not give the expected verdicts"
    exit 1
fi
