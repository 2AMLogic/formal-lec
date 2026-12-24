#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TARGET_DIR="${CARGO_TARGET_DIR:-$REPO_ROOT/target}"
SITE_SRC="$REPO_ROOT/site"
DIST_DIR="$SITE_SRC/dist"

cd "$REPO_ROOT"

printf '[build-site] compiling formal-lec-wasm (wasm32-wasip1, release)...\n'
CARGO_PROFILE_RELEASE_STRIP=symbols \
CARGO_PROFILE_RELEASE_LTO=thin \
  cargo build -p formal-lec-wasm --target wasm32-wasip1 --release

WASM_BIN="$TARGET_DIR/wasm32-wasip1/release/formal-lec-wasm.wasm"
if [ ! -f "$WASM_BIN" ]; then
  printf '[build-site] error: expected WASM binary at %s\n' "$WASM_BIN" >&2
  exit 1
fi

rm -rf "$DIST_DIR"
mkdir -p "$DIST_DIR/assets/wasm" "$DIST_DIR/assets/brand"

cp "$SITE_SRC/index.html" "$DIST_DIR/index.html"
cp "$SITE_SRC/404.html" "$DIST_DIR/404.html"
cp "$SITE_SRC/assets/styles.css" "$DIST_DIR/assets/styles.css"
cp "$SITE_SRC/assets/workbench.js" "$DIST_DIR/assets/workbench.js"
cp "$SITE_SRC/assets/workbench-worker.js" "$DIST_DIR/assets/workbench-worker.js"
cp "$SITE_SRC/assets/brand/"*.webp "$DIST_DIR/assets/brand/"
cp "$WASM_BIN" "$DIST_DIR/assets/wasm/formal_lec_wasm.wasm"

WASM_BYTES="$(wc -c < "$DIST_DIR/assets/wasm/formal_lec_wasm.wasm" | tr -d ' ')"
printf '[build-site] staged %s (formal_lec_wasm.wasm: %s bytes)\n' "$DIST_DIR" "$WASM_BYTES"
