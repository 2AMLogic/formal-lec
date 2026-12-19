#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

readonly max_findings=40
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
# A preceding SPDX operand can have any number of surrounding parentheses.
readonly expr_gap="[()'\"[:space:]]+"
readonly expr_token='[A-Za-z0-9.:+-]+'
readonly expr_prefix="[()[:space:]]*(${expr_token}${expr_gap}(WITH${expr_gap}${expr_token}${expr_gap})?(OR|AND)${expr_gap})*"
readonly spdx_tag="spdx-license-identifier[[:space:]]*:[[:space:]]*${expr_prefix}${copyleft}"
readonly licence_key="${word_start}(spdx-)?licen[cs]e[A-Za-z_]*[\"']?[[:space:]]*([:=]|[[:space:]]+(is|was)[[:space:]]+)[\"'[:space:]]*${expr_prefix}${copyleft}"
readonly grant="${word_start}((dual-?)?licen[cs]ed|under|subject[[:space:]]+to|distributed|released|governed|covered)([[:space:]]+${filler})*[[:space:]]+${copyleft}"
readonly licenced="(${copyleft_ids}|${copyleft_names})[[:space:]-]+licen[cs]ed"

# Remove explicit attributions before checking the remaining prose for grants.
readonly source_subject="(reference|upstream|external|third-party)${space}(tool|source|project|library|program)"
readonly source_licence="((${copyleft_ids})(-[[:alnum:].+-]+)?|${copyleft_names})"
readonly attribution="${word_start}${source_subject}${space}(is|was)${space}((licen[cs]ed|released|distributed)${space}under${space}(the${space})?)?${source_licence}(-licen[cs]ed)?"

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
    licence. Policy and spec prose may name external licences. A spec's
    Source/Revision/Licence header describes the reference source. The
    gate scans both scripts, including their own licence declarations.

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

# Only the input to fixture-writing helpers is test data. Other lines in the
# self-test (including its own header) are project content.
fixture_line() {
  awk -v target="$1" '
    NR == target { exit }
    /^[[:space:]]*(write|notice_case|append_case) .*<<\047EOF\047$/ { fixture = 1 }
    /^EOF$/ { fixture = 0 }
    END { exit !fixture }
  ' scripts/licence-gate-selftest.sh
}

source_header() {
  awk -v target="$2" '
    NR == target {
      header = tolower($0) ~ /^[[:space:]]*licen[cs]e[[:space:]]*:/ &&
               (previous == "source" || (previous == "revision" && earlier == "source"))
      exit
    }
    { earlier = previous; previous = "" }
    /^[[:space:]]*Source:[[:space:]]*[^[:space:]]/ { previous = "source" }
    /^[[:space:]]*Revision:[[:space:]]*[^[:space:]]/ { previous = "revision" }
    END { exit !header }
  ' "$1"
}

scan() {
  local kind=$1 pattern=$2 status=0 path number line remainder total=0
  git grep --no-color --no-heading --no-break --no-column -n -z -I -i -E -e "$pattern" -- . > "$gate_buffer" || status=$?
  case $status in
    0) ;;
    1) return 0 ;;
    *) die "$kind scan failed" ;;
  esac
  while IFS= read -r -d '' path && IFS= read -r -d '' number && IFS= read -r line; do
    case "$kind:$path" in
      *:scripts/licence-gate-selftest.sh)
        if fixture_line "$number"; then
          continue
        fi
        ;;
      'licence text:scripts/licence-gate.sh')
        if [[ $line == "readonly licence_text='$licence_text'" ]]; then
          continue
        fi
        ;;
      "licence key:$spec_dir"/*)
        if source_header "$path" "$number"; then
          continue
        fi
        ;;
      grant:README.md|grant:CONTRIBUTING.md|"grant:$spec_inventory"|"grant:$spec_dir"/*)
        remainder=$(sed -E "s~$attribution~ ~gI" <<< "$line")
        if [[ $remainder != "$line" ]] && ! grep -Eiq -e "$pattern" <<< "$remainder"; then
          continue
        fi
        ;;
    esac
    total=$((total + 1))
    if [ "$total" -le "$max_findings" ]; then
      printf 'copyleft notice, %s: %s:%s:%s\n' "$kind" "$path" "$number" "$line" >&2
    fi
  done < "$gate_buffer"
  if [ "$total" -gt 0 ]; then
    findings=1
  fi
  if [ "$total" -gt "$max_findings" ]; then
    printf 'copyleft notice, %s: %d more not shown\n' "$kind" "$((total - max_findings))" >&2
  fi
}

notice() {
  scan 'licence text' "$licence_text"
  scan 'SPDX tag' "$spdx_tag"
  scan 'licence key' "$licence_key"
  scan 'grant' "$grant"
  scan 'grant' "$licenced"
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
  local path touched_specs=0
  git diff --no-renames --name-only -z "${base}...HEAD" -- > "$gate_buffer" || die "cannot diff $base...HEAD"
  local -a outside=()
  while IFS= read -r -d '' path; do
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
  done < "$gate_buffer"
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
    printf '  %q\n' "$path" >&2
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
  local root
  root=$(git rev-parse --show-toplevel) || die 'not a git work tree'
  cd -- "$root" || die 'cannot enter the work tree'
  gate_buffer=$(mktemp) || die 'cannot create temporary file'
  trap 'rm -f -- "$gate_buffer"' EXIT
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
