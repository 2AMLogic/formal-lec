#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

gate=$(cd "$(dirname "$0")" && pwd)/licence-gate.sh
passed=0
failed=0
output=''
status=0

pass() {
  printf 'ok - %s\n' "$1"
  passed=$((passed + 1))
}

fail() {
  printf 'not ok - %s: %s\n' "$1" "$2"
  failed=$((failed + 1))
}

run_gate() {
  local dir=$1
  shift
  output=$(cd "$dir" && "$gate" "$@" 2>&1) && status=0 || status=$?
}

expect_pass() {
  local name=$1 dir=$2
  shift 2
  run_gate "$dir" "$@"
  if [ "$status" -eq 0 ]; then
    pass "$name"
  else
    fail "$name" "expected exit 0, got $status: $output"
  fi
}

expect_reject() {
  local name=$1 dir=$2 wanted=$3
  shift 3
  run_gate "$dir" "$@"
  if [ "$status" -eq 1 ] && printf '%s\n' "$output" | grep -q -F -- "$wanted"; then
    pass "$name"
  else
    fail "$name" "expected exit 1 mentioning $wanted, got $status: $output"
  fi
}

expect_usage_error() {
  local name=$1 dir=$2
  shift 2
  run_gate "$dir" "$@"
  if [ "$status" -eq 2 ]; then
    pass "$name"
  else
    fail "$name" "expected exit 2, got $status: $output"
  fi
}

write() {
  mkdir -p "$(dirname "$1")"
  cat > "$1"
}

track() {
  git -C "$repo" add -A
}

commit() {
  git -C "$repo" commit -q -m "$1"
}

start_pr() {
  git -C "$repo" checkout -q -B "$1" main
}

notice_case() {
  local name=$1 path=$2
  local scan_dir=${3:-$repo} wanted=${4:-$path}
  write "$repo/$path"
  track
  expect_reject "$name" "$scan_dir" "$wanted" notice
  rm -f "$repo/$path"
  track
}

append_case() {
  local name=$1 path=$2
  shift 2
  cat >> "$repo/$path"
  expect_reject "$name" "$repo" "$path" notice
  git -C "$repo" checkout -q -- "$path"
}

append_allowed_case() {
  local name=$1 path=$2
  cat >> "$repo/$path"
  expect_pass "$name" "$repo" notice
  git -C "$repo" checkout -q -- "$path"
}

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
repo=$work/repo
git init -q -b main "$repo"
git -C "$repo" config user.name 'licence gate selftest'
git -C "$repo" config user.email 'selftest@localhost'
git -C "$repo" config commit.gpgsign false
git -C "$repo" config core.quotePath true
git -C "$repo" config core.hooksPath /dev/null

write "$repo/Cargo.toml" <<'EOF'
[package]
name = "fixture"
version = "0.0.0"
edition = "2021"
license = "MIT"
EOF
write "$repo/LICENSE" <<'EOF'
MIT License
EOF
write "$repo/src/lib.rs" <<'EOF'
// SPDX-License-Identifier: (MIT OR Apache-2.0) AND BSD-3-Clause
// SPDX-License-Identifier: MIT WITH GPL-3.0-linking-exception
pub fn placeholder() {}
EOF
write "$repo/src/old.rs" <<'EOF'
pub fn old() {}
EOF
write "$repo/src/x.rs" <<'EOF'
pub fn x() {}
EOF
write "$repo/notes/guide.md" <<'EOF'
# Reading notes

GPL-3.0-only
EOF
write "$repo/scripts/oracle.sh" <<'EOF'
#!/usr/bin/env bash
# GPL tools run as black-box oracles; none of their source is read here.
EOF
write "$repo/CONTRIBUTING.md" <<'EOF'
## The one hard rule: written from scratch, and MIT-clean

| Source | Licence | Rule |
|---|---|---|
| Copyleft SAT/SMT/model-checking engines or GPL synthesis/formal codebases | GPL / LGPL / AGPL | Run as external black-box programs only |
EOF
write "$repo/README.md" <<'EOF'
## Licence

MIT.
EOF
write "$repo/docs/specs/README.md" <<'EOF'
A specification starts with a header:

    Source:    <project and URL>
    Revision:  <tag or commit read>
    Licence:   <licence of the source>
EOF
write "$repo/docs/specs/tool.md" <<'EOF'
Source:    Example Tool, https://example.invalid/tool
Revision:  v1.0
Licence:   GPL-3.0-or-later
Read on:   2026-01-01
Scope:     Output of the tool's `-print` mode.

The tool is GPL-3.0-or-later, so it is run as a black box and only its
behaviour is recorded here.
The reference tool is licensed under the GNU General Public License, so we run it externally.
EOF
write "$repo/docs/specs/example.md" <<'EOF'
Source:    ExampleTool
Revision:  v1.1
Licence:   GPL-3.0-only
EOF
write "$repo/docs/specs/old.md" <<'EOF'
Source:    Example Tool
Licence:   ISC
EOF
write "$repo/docs/sources.md" <<'EOF'
| Source | Revision | Licence |
|---|---|---|
| Example Tool | v1.0 | GPL-3.0-or-later |
EOF
cp "$gate" "$(dirname "$gate")/licence-gate-selftest.sh" "$repo/scripts/"
track
commit 'base'
git -C "$repo" update-ref refs/remotes/origin/main main

expect_pass 'notice: permissive SPDX expressions, source headers and policy prose pass' "$repo" notice

notice_case 'notice: an SPDX tag in code is rejected' src/vendored.rs <<'EOF'
// SPDX-License-Identifier: GPL-2.0-or-later
pub fn vendored() {}
EOF
notice_case 'notice: an SPDX expression is checked after any number of alternatives' src/long.rs <<'EOF'
// SPDX-License-Identifier: MIT OR ISC OR Apache-2.0 OR BSD-3-Clause OR (Zlib AND GPL-2.0-only)
EOF
notice_case 'notice: a grouped SPDX expression naming copyleft is rejected' src/group.rs <<'EOF'
// SPDX-License-Identifier: (MIT OR Apache-2.0) AND MPL-2.0
EOF
notice_case 'notice: a late copyleft alternative in a manifest is rejected' vendor/pkg.toml <<'EOF'
license = "(MIT OR ISC) AND (BSD-2-Clause OR Zlib OR LGPL-2.1-only)"
EOF
notice_case 'notice: a subdirectory invocation checks the entire repository' src/copied.rs "$repo/docs/specs" <<'EOF'
// SPDX-License-Identifier: GPL-3.0-only
EOF
notice_case 'notice: a Licence key in code is rejected' src/port.rs <<'EOF'
//! License: LGPL-2.1-or-later
pub fn port() {}
EOF
notice_case 'notice: a GNU-prefixed licence key is rejected' debian/copyright "$repo" 'debian/copyright:1:' <<'EOF'
License: GNU GPLv3
EOF
notice_case 'notice: a package manifest declaring copyleft is rejected' vendor/dep/Cargo.toml <<'EOF'
[package]
name = "dep"
version = "0.0.0"
license = "GPL-3.0-only"
EOF
notice_case 'notice: a grant in a vendored file is rejected' vendor/driver.c <<'EOF'
/* This file is distributed under the terms of the Mozilla Public License, v. 2.0. */
EOF
notice_case 'notice: a wrapped line-comment grant is rejected' vendor/wrapped.rs "$repo" 'vendor/wrapped.rs:1:' <<'EOF'
// This file is licensed under the GNU General Public
// License version 3.
EOF
notice_case 'notice: a grant wrapped over several block-comment lines is rejected' vendor/wrapped.c "$repo" 'vendor/wrapped.c:2:' <<'EOF'
/*
 * This file is licensed under
 * the GNU General
 * Public License version 3.
 */
EOF
notice_case 'notice: licence grant boilerplate is rejected' vendor/wrapper.v <<'EOF'
// This program is free software; you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation; either version 2 of the License, or
// (at your option) any later version.
EOF
notice_case 'notice: pasted licence text is rejected' COPYING <<'EOF'
GNU GENERAL PUBLIC LICENSE
Version 3, 29 June 2007

Everyone is permitted to copy and distribute verbatim copies of this license document.
EOF
append_case 'notice: a bare copyleft identifier in the root LICENSE is rejected' LICENSE <<'EOF'
GPL-3.0-only
EOF
notice_case 'notice: a bare identifier in COPYING is rejected' COPYING "$repo" 'COPYING:1:' <<'EOF'
GPL-3.0-or-later
EOF
notice_case 'notice: a vendored LICENSE is checked' vendor/component/LICENSE "$repo" 'vendor/component/LICENSE:1:' <<'EOF'
GPL-3.0-only
EOF
notice_case 'notice: a mixed-case licence filename with an extension is checked' vendor/tool/Licence.txt <<'EOF'
  MPL-2.0
EOF
notice_case 'notice: a copyleft licence named as the licence of a file is rejected' vendor/adapter.v <<'EOF'
// This adapter is GPL-licensed.
EOF
notice_case 'notice: an SPDX tag is rejected even in spec prose' docs/specs/bad.md <<'EOF'
SPDX-License-Identifier: AGPL-3.0-only
EOF
append_case 'notice: licence text is rejected even in policy prose' README.md <<'EOF'

This program is free software; you can redistribute it and/or modify it.
EOF
for path in README.md CONTRIBUTING.md docs/specs/tool.md docs/sources.md; do
  append_allowed_case "notice: an external tool policy in $path is permitted" "$path" <<'EOF'
GPL-licensed tools may run as external black boxes.
EOF
  append_allowed_case "notice: a policy prohibition in $path is permitted" "$path" <<'EOF'
Do not copy GPL-licensed code into this repository.
EOF
  append_allowed_case "notice: a named external-source attribution in $path is permitted" "$path" <<'EOF'
ExampleTool is licensed under the GNU General Public License.
EOF
  append_case "notice: a wrapped project grant in $path is rejected" "$path" <<'EOF'
This project is licensed under the GNU General Public
License.
EOF
  append_case "notice: a project grant in $path is rejected" "$path" <<'EOF'
This project is licensed under the GNU General Public License.
EOF
  append_case "notice: an adjectival project grant in $path is rejected" "$path" <<'EOF'
This project is GPL-licensed.
EOF
done
append_allowed_case 'notice: an instruction to run an external solver is permitted' README.md <<'EOF'
Run MPL-licensed solvers
only as black-box oracles.
EOF
append_case 'notice: an external tool policy cannot hide a separate project grant' CONTRIBUTING.md <<'EOF'
GPL-licensed tools may run as external black boxes. This project is GPL-licensed.
EOF
append_case 'notice: a declaration about bundled tools is rejected' README.md <<'EOF'
This project includes GPL-licensed tools.
EOF
append_allowed_case 'notice: a source name with spaces and a URL in its header is permitted' docs/specs/tool.md <<'EOF'
Example Tool is licensed under the terms of the GNU General Public License.
EOF
append_allowed_case 'notice: a policy prohibition with a grant phrase is permitted' CONTRIBUTING.md <<'EOF'
Do not copy code licensed under the GNU General Public License into this repository.
EOF
append_allowed_case 'notice: a wrapped source attribution is permitted' docs/specs/tool.md <<'EOF'
ExampleTool is licensed under the GNU General
Public License.
EOF
append_allowed_case 'notice: a wrapped policy prohibition is permitted' CONTRIBUTING.md <<'EOF'
Do not copy
GPL-licensed code into this repository.
EOF
append_case 'notice: a policy prohibition cannot hide a project grant' CONTRIBUTING.md <<'EOF'
Do not copy GPL-licensed code into this repository. This project is licensed under the GNU General
Public License.
EOF
append_case 'notice: a named attribution cannot hide a project grant' docs/specs/tool.md <<'EOF'
ExampleTool is licensed under the GNU General Public License. This project is licensed under the GNU General
Public License.
EOF
append_case 'notice: an external attribution cannot hide a project grant on the same line' docs/specs/tool.md <<'EOF'
The reference tool is GPL-licensed. This project is licensed under the GNU General Public License.
EOF
append_case 'notice: a licence key outside the spec source header is rejected' docs/specs/tool.md <<'EOF'
Licence: GPL-3.0-only
EOF
for path in scripts/licence-gate.sh scripts/licence-gate-selftest.sh; do
  write "$repo/$path" <<'EOF'
#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-only
EOF
  expect_reject "notice: an SPDX header in $path is rejected" "$repo" "$path" notice
  git -C "$repo" checkout -q -- "$path"
done
expect_pass 'notice: the repository is clean again after the fixtures are removed' "$repo" notice

start_pr spec-only
write "$repo/docs/specs/timing.md" <<'EOF'
Source:    Example Tool
Revision:  v1.0
Licence:   GPL-3.0-or-later
Read on:   2026-01-02
Scope:     Timing of the tool's `-timing` mode.
EOF
printf '%s\n' '| Example Tool | v1.0 | GPL-3.0-or-later |' >> "$repo/docs/sources.md"
track
commit 'spec: add timing spec'
expect_pass 'spec-route: a spec-only change with the source inventory is permitted (default base)' "$repo" spec-route

start_pr spec-moves
git -C "$repo" mv docs/specs/old.md docs/specs/moved.md
rm "$repo/docs/specs/tool.md"
track
commit 'spec: move and drop specs'
expect_pass 'spec-route: deleting and renaming inside docs/specs is permitted' "$repo" spec-route --base main

start_pr code
printf 'pub fn extra() {}\n' >> "$repo/src/lib.rs"
rm "$repo/src/old.rs"
git -C "$repo" mv src/x.rs src/y.rs
write "$repo/src/new.rs" <<'EOF'
pub fn new() {}
EOF
write "$repo/docs/guide.md" <<'EOF'
# Guide
EOF
track
commit 'feat: ordinary code change'
expect_pass 'spec-route: an ordinary code change is permitted' "$repo" spec-route --base main

start_pr mixed
write "$repo/docs/specs/extra.md" <<'EOF'
Source:    Example Tool
Licence:   ISC
EOF
printf '// touched\n' >> "$repo/src/lib.rs"
track
commit 'spec: add a spec and touch code'
expect_reject 'spec-route: a mixed spec and code change is rejected' "$repo" src/lib.rs spec-route --base main

start_pr quoted
printf '%s\n' 'Timing.' > "$repo/docs/specs/résumé.md"
printf '// touched\n' >> "$repo/src/lib.rs"
track
commit 'spec: add a non-ASCII spec and edit code'
expect_reject 'spec-route: a Git-quoted spec path still triggers isolation' "$repo" src/lib.rs spec-route --base main

start_pr split
printf '// touched\n' >> "$repo/src/lib.rs"
track
commit 'code: first commit'
write "$repo/docs/specs/late.md" <<'EOF'
Source:    Example Tool
Licence:   ISC
EOF
track
commit 'spec: second commit'
expect_reject 'spec-route: commits are judged on the whole diff, not the last commit' "$repo" src/lib.rs spec-route --base main

start_pr spec-delete
write "$repo/docs/specs/delete.md" <<'EOF'
Source:    Example Tool
Licence:   ISC
EOF
rm "$repo/README.md"
track
commit 'spec: add a spec and delete a readme'
expect_reject 'spec-route: a deletion outside docs/specs is rejected' "$repo" README.md spec-route --base main

start_pr rename-in
git -C "$repo" mv notes/guide.md docs/specs/guide.md
track
commit 'spec: move notes into docs/specs'
expect_reject 'spec-route: both paths of a rename into docs/specs are rejected' "$repo" notes/guide.md spec-route --base main

start_pr rename-out
git -C "$repo" mv docs/specs/old.md docs/old.md
track
commit 'spec: move a spec out of docs/specs'
expect_reject 'spec-route: both paths of a rename out of docs/specs are rejected' "$repo" docs/old.md spec-route --base main

start_pr empty
expect_pass 'spec-route: no change against the base passes' "$repo" spec-route --base main

unrelated=$(git -C "$repo" -c commit.gpgsign=false commit-tree 'main^{tree}' -m unrelated)
expect_usage_error 'spec-route: a failed three-dot diff is an error' "$repo" spec-route --base "$unrelated"

expect_usage_error 'usage: an unknown mode is a usage error' "$repo" bogus
expect_usage_error 'usage: an unknown base is an error' "$repo" spec-route --base no-such-ref
expect_usage_error 'usage: an unknown argument is a usage error' "$repo" spec-route --no-such-flag

printf '%d passed, %d failed\n' "$passed" "$failed"
[ "$failed" -eq 0 ]
