#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

readonly max_findings=40
readonly gate_self=(':(exclude)scripts/licence-gate.sh' ':(exclude)scripts/licence-gate-selftest.sh')
readonly licence_prose=(':(exclude)CONTRIBUTING.md' ':(exclude)README.md' ':(exclude)docs/sources.md' ':(exclude,glob)docs/specs/**')

readonly space='[[:space:]]+'
readonly word_start='(^|[^A-Za-z0-9])'
readonly word_end='([^A-Za-z]|$)'
readonly versioned='(-[0-9][^[:space:]]*|[[:space:]]*v[0-9][^[:space:]]*)?'
readonly copyleft_ids='AGPL|GPL|LGPL|GFDL|MPL|EPL|CPL|CDDL|CECILL|EUPL|OSL|RPL|APSL|SISSL|NPOSL|LPPL|SSPL|IPL|ODbL|CC-BY-NC-SA|CC-BY-SA|Sleepycat|Ms-RL|Ms-LPL'
readonly copyleft_names="(GNU${space})?(Affero${space}|Lesser${space}|Library${space})?General${space}Public${space}License|(GNU${space})?Free${space}Documentation${space}License|Mozilla${space}Public${space}License|Eclipse${space}Public${space}License|Common${space}(Development${space}and${space}Distribution${space}|Public${space})License|European${space}Union${space}Public${space}License|Open${space}Software${space}License|Reciprocal${space}Public${space}License|Apple${space}Public${space}Source${space}License|Sun${space}(Industry${space}Standards${space}Source${space}|Public${space})License|Server${space}Side${space}Public${space}License|Nokia${space}Open${space}Source${space}License|LaTeX${space}Project${space}Public${space}License|IBM${space}Public${space}License|Open${space}Database${space}License|(Attribution-)?ShareAlike"
readonly copyleft_id="((${copyleft_ids})${versioned}${word_end})"
readonly copyleft="(${copyleft_id}|${copyleft_names})"
readonly filler='(the|terms|of|in|either|version|or|and|any|later|v\.?|by|gnu|a|an|under|this|file|form|source|code|dual|library|affero|lesser|free|documentation|mit|apache|bsd|isc|licen[cs]e[ds]?|[0-9.]+|creative|commons|international)[,;]?'

readonly licence_text='(free software[;:,][[:space:]]+you can redistribute|either version [0-9.]+ of the licen[cs]e|at your option\)[[:space:]]+any later version|any later version published by the free software foundation|everyone is permitted to copy and distribute verbatim copies|terms and conditions for copying, distribution and modification|copy of the mpl was not distributed)'
readonly licence_expr="([A-Za-z0-9.+-]+[[:space:]]+(OR|AND)[[:space:]]+){0,3}"
readonly spdx_tag="spdx-license-identifier[[:space:]]*:[[:space:]]*([(][[:space:]]*)?${licence_expr}${copyleft}"
readonly licence_key="${word_start}(spdx-)?licen[cs]e[A-Za-z_]*[\"']?[[:space:]]*([:=]|[[:space:]]+(is|was)[[:space:]]+)[\"'[:space:]]*([(][[:space:]]*)?([A-Za-z0-9.+-]+[\"'[:space:]]+(OR|AND)[\"'[:space:]]+){0,3}${copyleft}"
readonly grant="${word_start}((dual-?)?licen[cs]ed|under|subject[[:space:]]+to|distributed|released|governed|covered)([[:space:]]+${filler})*[[:space:]]+${copyleft}"
readonly licenced="(${copyleft_ids}|${copyleft_names})[[:space:]-]+licen[cs]ed"

readonly spec_dir='docs/specs'
readonly spec_inventory='docs/sources.md'

findings=0

usage() {
  cat <<'EOF'
usage: scripts/licence-gate.sh notice
       scripts/licence-gate.sh spec-route [--base <ref>]

notice
    Scan tracked content and reject copyleft notices. A notice is a line that
    declares a copyleft licence: an SPDX tag, a Licence:/License: key, a grant
    such as "under the terms of the ... License", or text of a copyleft
    licence. Naming a copyleft licence in running prose is not a notice. The
    key and grant forms are tolerated in the licence policy (CONTRIBUTING.md,
    README.md) and the spec prose (docs/specs/, docs/sources.md), where a
    spec header records the licence of its source. An SPDX tag or licence
    text is rejected everywhere. The two gate scripts are not scanned.

spec-route
    Check the diff from the merge base with <ref> (default origin/main) to
    HEAD, which is the whole pull request diff. A change under docs/specs/
    may touch nothing else except docs/sources.md. Deletions count, and both
    paths of a rename count.

Exit status: 0 pass, 1 findings, 2 usage or environment error.
EOF
}

die() {
  printf 'licence-gate: %s\n' "$*" >&2
  exit 2
}

scan() {
  local kind=$1 pattern=$2
  shift 2
  local hits status=0
  hits=$(git grep -n -I -i -E -e "$pattern" -- . "$@") || status=$?
  case $status in
    0) ;;
    1) return 0 ;;
    *)
      printf 'licence-gate: %s scan failed\n%s\n' "$kind" "$hits" >&2
      exit 2
      ;;
  esac
  findings=1
  local total shown=0 line
  total=$(printf '%s\n' "$hits" | wc -l)
  while IFS= read -r line; do
    shown=$((shown + 1))
    if [ "$shown" -gt "$max_findings" ]; then
      break
    fi
    printf 'copyleft notice, %s: %s\n' "$kind" "$line" >&2
  done <<< "$hits"
  if [ "$total" -gt "$max_findings" ]; then
    printf 'copyleft notice, %s: %d more not shown\n' "$kind" "$((total - max_findings))" >&2
  fi
}

notice() {
  scan 'licence text' "$licence_text" "${gate_self[@]}"
  scan 'SPDX tag' "$spdx_tag" "${gate_self[@]}"
  scan 'licence key' "$licence_key" "${gate_self[@]}" "${licence_prose[@]}"
  scan 'grant' "$grant" "${gate_self[@]}" "${licence_prose[@]}"
  scan 'grant' "$licenced" "${gate_self[@]}" "${licence_prose[@]}"
  if [ "$findings" -ne 0 ]; then
    printf 'notice: copyleft notices found in tracked content\n' >&2
    return 1
  fi
  printf 'notice: ok\n'
}

spec_route() {
  local base=''
  while [ $# -gt 0 ]; do
    case $1 in
      --base)
        if [ $# -lt 2 ]; then
          die '--base needs a ref'
        fi
        base=$2
        shift 2
        ;;
      *)
        die "unknown argument: $1"
        ;;
    esac
  done
  if [ -z "$base" ]; then
    local candidate
    for candidate in origin/main main; do
      if git rev-parse --verify --quiet "${candidate}^{commit}" >/dev/null; then
        base=$candidate
        break
      fi
    done
  fi
  if [ -z "$base" ]; then
    die 'no base found: pass --base <ref>'
  fi
  git rev-parse --verify --quiet "${base}^{commit}" >/dev/null || die "unknown base: $base"
  local paths path touched_specs=0
  paths=$(git diff --no-renames --name-only "${base}...HEAD") || die "cannot diff $base...HEAD"
  local -a outside=()
  while IFS= read -r path; do
    if [ -z "$path" ]; then
      continue
    fi
    case $path in
      "$spec_dir" | "$spec_dir"/*)
        touched_specs=1
        ;;
    esac
    case $path in
      "$spec_dir" | "$spec_dir"/* | "$spec_inventory") ;;
      *)
        outside+=("$path")
        ;;
    esac
  done <<< "$paths"
  if [ "$touched_specs" -eq 0 ]; then
    printf 'spec-route: ok, %s unchanged\n' "$spec_dir"
    return 0
  fi
  if [ "${#outside[@]}" -eq 0 ]; then
    printf 'spec-route: ok, change confined to %s and %s\n' "$spec_dir" "$spec_inventory"
    return 0
  fi
  printf 'spec-route: a change under %s/ may touch only %s/ and %s; also changed:\n' "$spec_dir" "$spec_dir" "$spec_inventory" >&2
  local shown=0
  for path in "${outside[@]}"; do
    shown=$((shown + 1))
    if [ "$shown" -gt "$max_findings" ]; then
      break
    fi
    printf '  %s\n' "$path" >&2
  done
  if [ "${#outside[@]}" -gt "$max_findings" ]; then
    printf '  %d more\n' "$(( ${#outside[@]} - max_findings ))" >&2
  fi
  return 1
}

main() {
  local mode=''
  if [ $# -gt 0 ]; then
    mode=$1
    shift
  fi
  case $mode in
    -h | --help | help)
      usage
      exit 0
      ;;
    notice | spec-route) ;;
    *)
      usage >&2
      die "unknown mode: ${mode:-<none>}"
      ;;
  esac
  git rev-parse --is-inside-work-tree >/dev/null 2>&1 || die 'not a git work tree'
  if [ "$mode" = notice ]; then
    if [ $# -gt 0 ]; then
      die "unknown argument: $1"
    fi
    notice
  else
    spec_route "$@"
  fi
}

main "$@"
