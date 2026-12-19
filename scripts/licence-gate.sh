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
readonly copyleft_id="((GNU${space})?(${copyleft_ids})${versioned}${word_end})"
readonly copyleft="(${copyleft_id}|${copyleft_names})"
readonly filler='(the|terms|of|in|either|version|or|and|any|later|v\.?|by|gnu|a|an|under|this|file|form|source|code|dual|library|affero|lesser|free|documentation|mit|apache|bsd|isc|licen[cs]e[ds]?|[0-9.]+|creative|commons|international)[,;]?'

readonly licence_text='(free software[;:,][[:space:]]+you can redistribute|either version [0-9.]+ of the licen[cs]e|at your option\)[[:space:]]+any later version|any later version published by the free software foundation|everyone is permitted to copy and distribute verbatim copies|terms and conditions for copying, distribution and modification|copy of the mpl was not distributed)'
# A preceding SPDX operand can have any number of surrounding parentheses.
readonly expr_gap="[()'\"[:space:]]+"
readonly expr_token='[A-Za-z0-9.:+-]+'
readonly expr_prefix="[()[:space:]]*(${expr_token}${expr_gap}(WITH${expr_gap}${expr_token}${expr_gap})?(OR|AND)${expr_gap})*"
readonly spdx_tag="spdx-license-identifier[[:space:]]*:[[:space:]]*${expr_prefix}${copyleft}"
readonly licence_key="${word_start}(spdx-)?licen[cs]e[A-Za-z_]*[\"']?[[:space:]]*([:=]|[[:space:]]+(is|was)[[:space:]]+)[\"'[:space:]]*${expr_prefix}${copyleft}"
readonly grant_verb='((dual-?)?licen[cs]ed|under|subject[[:space:]]+to|distributed|released|governed|covered)'
readonly grant_phrase="${grant_verb}([[:space:]]+${filler})*[[:space:]]+${copyleft}"
readonly grant="${word_start}${grant_phrase}"
readonly licenced="(${copyleft_ids}|${copyleft_names})[[:space:]-]+licen[cs]ed"

# Remove explicit attributions before checking the remaining prose for grants.
readonly source_subject="(reference|upstream|external|third-party)${space}(tool|source|project|library|program)"
readonly source_licence="((GNU${space})?(${copyleft_ids})(-[[:alnum:].+-]+)?|${copyleft_names})"
readonly attribution_tail="${space}(is|was)${space}(${grant_phrase}|${source_licence}(-licen[cs]ed)?)"
readonly policy_object='(code|sources?|software|libraries|files?)'
readonly prohibition="${word_start}(do${space}not|never|must${space}not|may${space}not)${space}(copy|include|import|vendor|incorporate|use)${space}(${licenced}${space}${policy_object}${word_end}|${policy_object}${space}${grant_phrase})"
# The adjective can describe a tool used externally. Match only that use so
# declarations about bundled tools and separate project grants are still seen.
readonly qualified_tool="((an?|the)${space})?${licenced}${space}(tools?|programs?|engines?|solvers?|binar(y|ies))"
readonly run_mode="(only${space})?(externally|as${space}(an?${space})?(external|black[ -]box))${word_end}"
readonly tool_runs="((may|can|must|should)${space})?(only${space})?(run|operate|be${space}(run|used|invoked|executed))"
readonly external_tool_use="((^[[:space:]]*|[.!?:;|]${space})${qualified_tool}${space}${tool_runs}|${word_start}(run|use|invoke|execute)${space}${qualified_tool})${space}${run_mode}"

readonly spec_dir='docs/specs'
readonly spec_inventory='docs/sources.md'

findings=0

usage() {
  cat <<'EOF'
usage: scripts/licence-gate.sh notice
       scripts/licence-gate.sh spec-route [--base <ref>]

notice
    Scan tracked content and reject copyleft notices. A notice declares a
    copyleft licence: a standalone identifier in a licence file, an SPDX tag,
    a Licence:/License: key, a grant such as "under the terms of the ...
    License", or text of a copyleft licence. Grants may span comment or prose
    lines. Policy and spec prose may describe external licences and prohibit
    use of copyleft code. A spec's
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
    /^[[:space:]]*(write|notice_case|append_case|append_allowed_case) .*<<\047EOF\047$/ { fixture = 1 }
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

# Derive literal subject names from documented source headers in tracked specs.
# These subjects may also appear in the companion inventory or policy prose.
source_subjects() {
  local status=0 path name
  git grep -l -z -I -e '^[[:space:]]*Source:' -- "$spec_dir/" > "$gate_paths" || status=$?
  [ "$status" -le 1 ] || die 'cannot read spec sources'
  printf '%s' "$source_subject"
  while IFS= read -r -d '' path; do
    name=$(awk '
      /^[[:space:]]*Source:[[:space:]]*[^[:space:]]/ {
        source = $0
        sub(/^[[:space:]]*Source:[[:space:]]*/, "", source)
        next
      }
      /^[[:space:]]*Revision:[[:space:]]*[^[:space:]]/ && source != "" { next }
      tolower($0) ~ /^[[:space:]]*licen[cs]e[[:space:]]*:/ && source != "" {
        sub(/([[:space:]]*,[[:space:]]*|[[:space:]]+)https?:\/\/.*$/, "", source)
        sub(/[[:space:]]+$/, "", source)
        print source
        exit
      }
      { source = "" }
    ' < "$path") || die "cannot read source header in $path"
    case "${name,,}" in
      ''|formal-lec|project|repository|file|code|'this project'|'this repository'|'this file'|'the project') continue ;;
    esac
    # Escape ERE punctuation in the source name.
    name=$(sed -E 's/[][\.^$*+?(){}|\\]/\\&/g' <<< "$name")
    printf '|%s' "$name"
  done < "$gate_paths"
}

# Search consecutive prose or comment lines as a paragraph, preserving each
# original line and number. A grant may wrap over more than two physical lines.
collect_grants() {
  local pattern=$1 status=0 path subjects allowed
  subjects=$(source_subjects) || die 'cannot read spec sources'
  git grep -l -z -I -i -E -e "${grant_verb}|licen[cs]ed|subject" -- . > "$gate_paths" || status=$?
  [ "$status" -le 1 ] || die 'cannot list grant candidates'
  : > "$gate_buffer"
  while IFS= read -r -d '' path; do
    allowed=''
    case "$path" in
      README.md|CONTRIBUTING.md|"$spec_inventory"|"$spec_dir"/*)
        allowed="${word_start}(${subjects})${attribution_tail}|${prohibition}|${external_tool_use}"
        ;;
    esac
    # Pass regexes through the environment so awk does not reinterpret escapes.
    GATE_PATTERN="$pattern" GATE_ALLOWED="$allowed" awk '
      BEGIN {
        pattern = tolower(ENVIRON["GATE_PATTERN"])
        allowed = tolower(ENVIRON["GATE_ALLOWED"])
      }

      # Mask only the matched external attribution or policy clause. Keep character
      # offsets so a separate declaration in the same paragraph is reported.
      function mask(text, regex,    result) {
        while (match(text, regex)) {
          result = result substr(text, 1, RSTART - 1) sprintf("%*s", RLENGTH, "")
          text = substr(text, RSTART + RLENGTH)
        }
        return result text
      }

      function flush(    text, offset, first, row) {
        if (rows == 0) return
        text = tolower(paragraph)
        if (allowed != "") text = mask(text, allowed)
        offset = 0
        row = 1
        while (match(text, pattern)) {
          first = offset + RSTART
          # The word-start boundary may be the space joining two lines.
          if (substr(text, RSTART, 1) ~ /[[:space:]]/) first++
          while (row < rows && ends[row] < first) row++
          printf "%s%c%d%c%s\n", substr(FILENAME, 3), 0, numbers[row], 0, originals[row]
          offset += RSTART + RLENGTH - 1
          text = substr(text, RSTART + RLENGTH)
        }
        rows = 0
        paragraph = ""
      }

      {
        line = $0
        sub(/^[[:space:]]+/, "", line)
        sub(/[[:space:]]+$/, "", line)
        style = "plain"
        closed = 0
        if (block_comment || line ~ /^\/\*/) {
          style = "block"
          block_comment = 1
          if (line ~ /\*\//) {
            sub(/\*\/[[:space:]]*$/, "", line)
            block_comment = 0
            closed = 1
          }
          sub(/^(\/\*+|\*+)[[:space:]]*/, "", line)
        } else if (line ~ /^\/\//) {
          style = "slash"
          sub(/^\/+!?[[:space:]]*/, "", line)
        } else if (line ~ /^#/) {
          style = "hash"
          sub(/^#+[[:space:]]*/, "", line)
        } else if (line ~ /^--/) {
          style = "dash"
          sub(/^--+[[:space:]]*/, "", line)
        }

        if (line == "" || style != previous_style) flush()
        if (line != "") {
          if (rows > 0) paragraph = paragraph " "
          paragraph = paragraph line
          ends[++rows] = length(paragraph)
          numbers[rows] = NR
          originals[rows] = $0
        }
        if (closed) flush()
        previous_style = style
      }
      END { flush() }
    ' "./$path" >> "$gate_buffer" || die "grant scan failed in $path"
  done < "$gate_paths"
}

scan() {
  local kind=$1 pattern=$2 status=0 path number line total=0
  shift 2
  if [ "$#" -eq 0 ]; then set -- .; fi
  if [ "$kind" = grant ]; then
    collect_grants "$pattern"
  else
    git grep --no-color --no-heading --no-break --no-column -n -z -I -i -E -e "$pattern" -- "$@" > "$gate_buffer" || status=$?
    case $status in
      0) ;;
      1) return 0 ;;
      *) die "$kind scan failed" ;;
    esac
  fi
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
  local name
  local -a licence_files=()
  for name in LICENSE LICENCE COPYING COPYING.LESSER; do
    licence_files+=(":(icase,glob)**/$name"{,.txt,.md,.rst})
  done
  scan 'licence file' "^[[:space:]]*${source_licence}[[:space:]]*$" "${licence_files[@]}"
  scan 'licence text' "$licence_text"
  scan 'SPDX tag' "$spdx_tag"
  scan 'licence key' "$licence_key"
  scan 'grant' "($grant|$licenced)"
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
  trap 'rm -f -- "$gate_buffer" "${gate_paths:-}"' EXIT
  gate_paths=$(mktemp) || die 'cannot create temporary file'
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
