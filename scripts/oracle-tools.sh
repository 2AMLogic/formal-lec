#!/usr/bin/env bash
set -euo pipefail

# The external programs of the live oracle tests of the harness: Yosys with
# its bundled ABC, the Kissat SAT solver and the drat-trim proof checker.
# Each is pinned by version and by the SHA-256 of what is downloaded, so a
# new pin is an edit to this file. They are built into one prefix outside
# the repository, kept as long as the pins hold, and run only as separate
# processes: nothing from them is copied into the tree.

readonly yosys_tag=v0.67
readonly yosys_sha256=608d758a6efc73c9f866b0a822aa2f788c2889fcb70dcdcc0e758009465049f6
readonly kissat_tag=rel-4.0.4
readonly kissat_member=kissat-4.0.4-linux-amd64
readonly kissat_sha256=63282e5168ca040a2018edfba0726bf893a7a6bcdb1db87feb67857e2da697a7
readonly drat_trim_tag=v05.22.2023
readonly drat_trim_commit=2e5e29cb0019d5cfd547d4208dca1b3ec290349f
readonly drat_trim_sha256=f7619bdc338bc8151b2f6bb87488052795c926b048d5040cf165742eb1ba9a26

readonly yosys_url="https://github.com/YosysHQ/yosys/releases/download/$yosys_tag/yosys.tar.gz"
readonly kissat_url="https://github.com/arminbiere/kissat/releases/download/$kissat_tag/$kissat_member.zip"
readonly drat_trim_url="https://raw.githubusercontent.com/marijnheule/drat-trim/$drat_trim_commit/drat-trim.c"

# What the prefix must hold: one line per download, with its pin.
readonly pins="yosys $yosys_tag $yosys_sha256
kissat $kissat_tag $kissat_sha256
drat-trim $drat_trim_tag $drat_trim_sha256"

readonly stamp=.oracle-tools

# The temporary directory of an install in progress, removed on exit.
work=''

usage() {
  cat <<'EOF'
usage: scripts/oracle-tools.sh [install] [--prefix DIR]
       scripts/oracle-tools.sh env [--prefix DIR]
       scripts/oracle-tools.sh versions [--prefix DIR]

install
    Download, verify, build and install the programs into DIR, then print
    the version of each. DIR defaults to $XDG_CACHE_HOME/formal-lec/oracle-tools,
    or ~/.cache/formal-lec/oracle-tools. A complete install of the same pins
    is reused. The pinned programs are for Linux on x86-64, and the build
    needs curl, cc, cmake, make, bison, flex, python3 and the development
    headers of readline, Tcl and zlib.

env
    Print export lines for YOSYS_BIN, ABC_BIN, SAT_SOLVER_BIN and
    DRAT_CHECKER_BIN that name the installed programs:

        eval "$(scripts/oracle-tools.sh env)"

versions
    Print the version of each installed program.

ORACLE_TOOLS_JOBS sets the parallel jobs of the Yosys build. The default is
every processor.
EOF
}

die() {
  printf 'oracle-tools: %s\n' "$*" >&2
  exit 1
}

# The prefix named by --prefix, made absolute, or the default: a directory
# under the cache directory of the user.
prefix_of() {
  local prefix=''
  while [ "$#" -gt 0 ]; do
    case $1 in
      --prefix)
        [ "$#" -ge 2 ] || die '--prefix needs a directory'
        prefix=$2
        shift 2
        ;;
      *) die "unknown argument: $1" ;;
    esac
  done
  [ -n "$prefix" ] || prefix="${XDG_CACHE_HOME:-$HOME/.cache}/formal-lec/oracle-tools"
  case $prefix in
    / | //) die "--prefix must name a directory, not $prefix" ;;
    /*) ;;
    *) prefix=$PWD/$prefix ;;
  esac
  printf '%s\n' "$prefix"
}

sha256_of() {
  if command -v sha256sum >/dev/null; then
    sha256sum < "$1" | cut -d ' ' -f 1
  else
    shasum -a 256 < "$1" | cut -d ' ' -f 1
  fi
}

# Download `url` to `file` and check it against `expected`.
fetch() {
  local url=$1 file=$2 expected=$3 actual
  curl -fsSL --retry 3 -o "$file" "$url"
  actual=$(sha256_of "$file")
  [ "$actual" = "$expected" ] || die "$url: SHA-256 $actual, expected $expected"
}

# Extract the one member of the Kissat archive as an executable.
unzip_kissat() {
  python3 - "$1" "$2" "$3" <<'PY'
import sys, zipfile
with open(sys.argv[3], "wb") as out:
    out.write(zipfile.ZipFile(sys.argv[1]).read(sys.argv[2]))
PY
  chmod 755 "$3"
}

# Build Yosys from the verified release tree and install it into `prefix`.
install_yosys() {
  local tree=$1 prefix=$2 jobs
  jobs=${ORACLE_TOOLS_JOBS:-$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN)}
  cmake -S "$tree" -B "$tree/build" -DCMAKE_BUILD_TYPE=Release
  cmake --build "$tree/build" -j "$jobs"
  cmake --install "$tree/build" --prefix "$prefix"
}

# Whether `prefix` holds a complete install of the current pins.
is_complete() {
  local prefix=$1 program
  [ -f "$prefix/$stamp" ] && [ "$(cat "$prefix/$stamp")" = "$pins" ] || return 1
  for program in yosys yosys-abc kissat drat-trim; do
    [ -x "$prefix/bin/$program" ] || return 1
  done
}

# Fail unless `prefix` holds a complete install.
require_complete() {
  is_complete "$1" || die "the oracle tools are not installed under $1: run scripts/oracle-tools.sh"
}

# Print what `program` prints for its version, or fail if it does not run.
version_of() {
  local program=$1 output
  shift
  output=$("$program" "$@") || die "$program does not run"
  printf '%s\n' "$output"
}

print_versions() {
  local prefix=$1 yosys abc kissat
  require_complete "$prefix"
  yosys=$(version_of "$prefix/bin/yosys" -V)
  abc=$(version_of "$prefix/bin/yosys-abc" -q version)
  kissat=$(version_of "$prefix/bin/kissat" --version)
  printf 'yosys: %s\nyosys-abc: %s\nkissat: %s\n' "$yosys" "$abc" "$kissat"
  # drat-trim prints no version: its pin identifies it.
  printf 'drat-trim: %s, source %s\n' "$drat_trim_tag" "$drat_trim_commit"
}

# Print `export NAME='value'`, quoting the value for the shell.
export_line() {
  local value=${2//\'/\'\\\'\'}
  printf "export %s='%s'\n" "$1" "$value"
}

print_env() {
  local prefix=$1
  require_complete "$prefix"
  export_line YOSYS_BIN "$prefix/bin/yosys"
  export_line ABC_BIN "$prefix/bin/yosys-abc"
  export_line SAT_SOLVER_BIN "$prefix/bin/kissat"
  export_line DRAT_CHECKER_BIN "$prefix/bin/drat-trim"
}

install_tools() {
  local prefix=$1 tree
  if is_complete "$prefix"; then
    printf 'oracle-tools: reusing %s\n' "$prefix" >&2
  else
    if [ -e "$prefix" ] && [ ! -f "$prefix/$stamp" ]; then
      die "$prefix exists and is not an oracle-tools prefix"
    fi
    for tool in curl cc cmake make bison flex python3; do
      command -v "$tool" >/dev/null || die "$tool is needed to build the oracle tools"
    done
    rm -rf -- "$prefix"
    mkdir -p "$(dirname "$prefix")" "$prefix/bin"
    work=$(mktemp -d) || die 'cannot create a temporary directory'
    trap 'rm -rf -- "$work"' EXIT
    tree=$work/yosys
    # The release archive has no directory of its own around its root.
    mkdir "$tree"
    fetch "$yosys_url" "$work/yosys.tar.gz" "$yosys_sha256"
    tar -xzf "$work/yosys.tar.gz" -C "$tree"
    install_yosys "$tree" "$prefix"
    fetch "$kissat_url" "$work/kissat.zip" "$kissat_sha256"
    unzip_kissat "$work/kissat.zip" "$kissat_member" "$prefix/bin/kissat"
    fetch "$drat_trim_url" "$work/drat-trim.c" "$drat_trim_sha256"
    cc -O2 -o "$prefix/bin/drat-trim" "$work/drat-trim.c"
    printf '%s\n' "$pins" > "$prefix/$stamp"
  fi
  print_versions "$prefix"
}

main() {
  local command=install prefix
  case ${1:-} in
    '') ;;
    install | env | versions)
      command=$1
      shift
      ;;
    -h | --help | help)
      usage
      exit 0
      ;;
    --prefix) ;;
    *) die "unknown command or argument: $1 (run with --help for usage)" ;;
  esac
  [ "$(uname -s)" = Linux ] && [ "$(uname -m)" = x86_64 ] ||
    die 'the pinned oracle tools are for Linux on x86-64'
  prefix=$(prefix_of "$@")
  case $command in
    install) install_tools "$prefix" ;;
    env) print_env "$prefix" ;;
    versions) print_versions "$prefix" ;;
  esac
}

main "$@"
