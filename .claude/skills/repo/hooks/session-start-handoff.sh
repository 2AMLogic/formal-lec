#!/usr/bin/env bash
# session-start-handoff.sh - SessionStart hook that surfaces a pending
# /repo:handoff note at the start of a Claude Code session.
#
# Part of Repo Skills (https://github.com/2AMLogic/repo), installed by
# install.sh into .claude/skills/repo/hooks/ and wired into the consumer repo's
# .claude/settings.json under hooks.SessionStart (matchers "startup" and
# "resume").
#
# WHY: /repo:handoff writes .claude/handoff.md and adds a pointer line to the
# agent's memory index. That makes the note findable, but nothing announces it,
# and the command's one-shot contract ("read it, then delete it") means a note
# that never gets absorbed lingers silently. handoff.md calls a stale note "a
# trap of its own". This hook makes both facts visible at session start.
#
# WHERE THE NOTE IS LOOKED FOR (issue #1618): first in the current checkout's
#         own .claude/handoff.md, exactly as before. If it has none and it is
#         a LINKED worktree, in the main checkout's .claude/handoff.md instead.
#         /repo:handoff writes a worktree's note there, because Loom removes a
#         merged worktree once git reports it clean and an ignored file does
#         not make it dirty: a note left in the worktree went with it, and the
#         next session, opened in the main checkout, never saw it.
#         See main_checkout_note for how the main checkout is recognised.
#
# =============================================================================
# STABLE INTERFACE (the contract install.sh/uninstall.sh and the tests rely on)
# =============================================================================
#
# Input:  JSON on stdin (Claude Code SessionStart payload). Fields consumed:
#           .cwd    - the session's working directory
#           .source - "startup" | "resume" | "clear" | "compact" | "fork"
#         Anything else in the payload is ignored.
#
# Output: silence + exit 0  => nothing to surface;  otherwise EXACTLY one JSON
#         object on stdout (pointer-only mode, below, has its own shape):
#           { "hookSpecificOutput": { "hookEventName": "SessionStart",
#               "additionalContext": "..." } }
#         The "hookEventName" field is REQUIRED by Claude Code's schema -
#         without it the additionalContext is silently discarded.
#
# Exit:   ALWAYS 0, on every path including internal error. SessionStart has no
#         decision control (a hook cannot block session start), so the only
#         thing a failure here can accomplish is noise in the transcript.
#
# Errors: this script MUST never exit non-zero and never emit invalid output.
#         Any internal error is caught by the ERR trap, logged to
#         <script-dir>/../logs/hook-errors.log (<consumer>/.repo/logs/ when
#         running out of a linked version tree — see "LINKED-MODE RUNTIME
#         OUTPUT" below), and resolves to silence (fail
#         open) - mirroring guard-destructive.sh's convention.
#
# READ-ONLY: this hook never writes, deletes, or modifies .claude/handoff.md or
#         any other file in the repo. Deleting the note after it is absorbed is
#         the /repo:handoff one-shot contract's job, not this hook's. The only
#         file it may ever write is its own diagnostic error log.
#
# WHOSE NOTE (issue #1606): only the operator's own untracked file is a
#         pending note. The hook reads no other, because its body is inlined
#         on the Claude Code path and a repository can ship a file at that path. Not
#         announced, on any path:
#           - a note git tracks. The index decides, whatever the ignore rules
#             say: `git add -f` tracks, `git rm --cached` releases. In a
#             repository whose index git cannot read, the note is not
#             announced either.
#           - a note that is a symlink, wherever it points;
#           - a note inside a .claude/ directory that is a symlink or a
#             nested checkout (including an initialized submodule).
#         Each is treated like no note at all: silence, or the sibling scan.
#
# SOURCE GATING: only "startup" and "resume" are acted on. install.sh wires
#         exactly those two matchers, and this script re-checks .source anyway
#         so a hand-edited settings.json that routes "clear"/"compact"/"fork"
#         here still no-ops. A /clear is not a process relaunch and the note has
#         not been touched, so repeating the banner there is pure noise.
#
# AUDIENCE GATING (issue #389): the /repo:handoff note is written for the
#         operator's next interactive session, not for autonomous Loom role
#         agents that also start via "startup"/"resume". Two layers guard
#         against a role agent consuming (and, per the one-shot contract,
#         deleting) a note that was never meant for it:
#           Layer 2 - if ${LOOM_ROLE:-} is non-empty (set on daemon-spawned
#             role sessions - see .loom/hooks/methodology-inject.sh), this
#             hook exits silently before reading the note at all.
#           Layer 1 - LOOM_ROLE only covers daemon-spawned sessions, not an
#             interactive `/loom:<role>` invocation, so the injected
#             additionalContext itself conditions the one-shot deletion
#             directive on the reader being the operator's interactive
#             session; an autonomous/role reader is told to leave the note and
#             its MEMORY.md pointer untouched.
#
# SIBLING VISIBILITY (issue #257), opt-in via the environment:
#   REPO_HANDOFF_SIBLING_ROOT - unset/empty (the default) => byte-identical to
#         the behavior above; the hook never looks outside $REPO_ROOT. Set it to
#         a directory that holds your checkouts (e.g. ~/GitHub) and, ONLY when
#         this repo has no pending note of its own, the hook additionally reports
#         which sibling repos directly under that root do have one - PATH AND AGE
#         ONLY, never the body. That closes the gap where "no note here" and "no
#         note anywhere" were indistinguishable at session start: a note written
#         in repo A left no trace readable from repo B.
#         The scan is deliberately bounded and inert: a single level
#         ("$ROOT"/*/.claude/handoff.md), at most MAX_SIBLING_DIRS entries
#         examined, no recursion, no `cd` into a sibling repo, no git
#         invocation, and no write of any kind. A root that is missing,
#         unreadable, or empty of notes resolves to silence, like every other
#         failure path here.
#
# BOUND READ (issue #1606): the note is read from one open descriptor, and the
#         checks above are made against the file on that descriptor. A note or
#         .claude/ that is replaced while the hook runs resolves to silence.
#
# POINTER-ONLY MODE (issue #1606), REPO_HANDOFF_POINTER_ONLY=1, set by
#         hooks/repo/guard-agy-bridge.sh for Antigravity, whose systemMessage
#         must carry no text from a note. The note is not opened, and the
#         output is metadata in a shape of its own, never additionalContext:
#           {"handoffPointer":{"kind":"local","path":P,"ageHours":N}}
#           {"handoffPointer":{"kind":"sibling","capped":B,
#               "notes":[{"path":P,"ageHours":N}, ...]}}
#         The bridge words the message itself. A copy of this hook that
#         predates the mode (one pinned across an upgrade) answers with
#         additionalContext, which the bridge drops. Everything else (whose
#         note, audience, source gating) is unchanged. Any other value, or
#         unset: the ordinary payload policy below.
# =============================================================================

# Probe with empty stdin. An older hook ignores the argument and prints nothing.
if [[ "${1:-}" == --handoff-protocol ]]; then
    echo handoff-pointer-v1
    exit 0
fi

# Older managed wiring may still call the bridge directly after a payload-only
# resync. Antigravity identifies itself even if that bridge predates pointer mode.
if [[ "${ANTIGRAVITY_AGENT:-}" == 1 ]]; then REPO_HANDOFF_POINTER_ONLY=1; fi

# Age thresholds (hours). STALE_HOURS is the ">7d" line handoff.md warns about.
RECENT_HOURS=48
STALE_HOURS=168

# Sibling-scan bound (issue #257). A configured root is a directory of
# checkouts, not a filesystem to walk: at most this many immediate
# subdirectories are examined, in glob (alphabetical) order, so a root that
# unexpectedly holds thousands of entries cannot make session start pay for it.
MAX_SIBLING_DIRS=64

# Payload sizing (issue #33). When the note is small enough (<= MAX_BODY_BYTES)
# it is cheap to inline verbatim on every launch, and the full body is what
# carries the actionable content - a headers-only outline conveys shape but
# nothing to act on. Above that cap we fall back to a headers-only outline
# (capped at MAX_HEADERS) plus a loud oversize warning, bounding the pathological
# case. The 10 KB cap comfortably covers the ~9 KB real-world note that motivated
# the hook, and /repo:handoff's exclusion discipline is designed to keep notes
# short, so the common case inlines.
MAX_BODY_BYTES=10240
MAX_HEADERS=9

SCRIPT_DIR="$(CDPATH= cd "$(dirname "${BASH_SOURCE[0]}")" && pwd 2>/dev/null || echo ".")"

# =============================================================================
# LINKED-MODE RUNTIME OUTPUT (INSTALLER-CONTRACT.md L4, repo#880) — the same
# relocation guard-destructive.sh carries, duplicated for the same reason as
# ensure_log_dir below: each hook is installed as a standalone script with no
# shared library on the consumer side to source.
#
# In a linked consumer this script runs out of a read-only version tree
# (<link-root>/repo/<channel>/skills/repo/hooks/), so `${SCRIPT_DIR}/../logs`
# resolves into the link root, where no session may write. There the error log
# moves to the consumer's own `.repo/logs/`, found from the harness
# (CLAUDE_PROJECT_DIR) or by walking up from the payload's cwd — never from
# this script's location (L4). When linked but no consumer root can be
# resolved, logging is skipped: never write under the link root, never drop a
# log into whatever the cwd is. Copy mode keeps `${SCRIPT_DIR}/../logs/`.
# Fork-free, and re-run once CWD is known.
# =============================================================================
REPO_SKILLS_LINKED=false
REPO_LOGS_ROOT=""

_repo_skills_inside_version_tree() {
    # This script is <version>/skills/repo/hooks/<name>, so the version root is
    # THREE levels up; it carries VERSION and layout_version by contract (L1)
    # and the dispatcher (L6). In a copy install that resolves to .claude/.
    [[ -f "$SCRIPT_DIR/../../../VERSION" && -f "$SCRIPT_DIR/../../../layout_version" \
       && -f "$SCRIPT_DIR/../../../hooks/dispatch.sh" ]]
}

_repo_skills_nearest_consumer() {  # <start-dir> -> prints the consumer root, or nothing
    local d="$1"
    [[ -n "$d" && -d "$d" && "$d" == /* ]] || return 0
    while :; do
        if [[ -f "$d/.repo/install-metadata.json" || -d "$d/.git" ]]; then
            printf '%s' "$d"
            return 0
        fi
        [[ "$d" == "/" ]] && return 0
        d="${d%/*}"
        [[ -z "$d" ]] && d="/"
    done
}

_repo_skills_log_home() {
    local cand
    REPO_SKILLS_LINKED=false
    REPO_LOGS_ROOT=""
    if [[ -n "${CLAUDE_PROJECT_DIR:-}" && -d "$CLAUDE_PROJECT_DIR" ]] && {
        [[ -L "$CLAUDE_PROJECT_DIR/.claude/skills/repo" || -f "$CLAUDE_PROJECT_DIR/.repo/install-metadata.json" ]]; }; then
        REPO_SKILLS_LINKED=true
        REPO_LOGS_ROOT="$CLAUDE_PROJECT_DIR"
        return 0
    fi
    _repo_skills_inside_version_tree || return 0
    REPO_SKILLS_LINKED=true
    if [[ -n "${CLAUDE_PROJECT_DIR:-}" && -d "$CLAUDE_PROJECT_DIR" ]]; then
        REPO_LOGS_ROOT="$CLAUDE_PROJECT_DIR"
        return 0
    fi
    # REPO_ROOT is the git toplevel of the payload cwd once resolved (below);
    # CWD itself may be a subdirectory of the consumer.
    cand="$(_repo_skills_nearest_consumer "${REPO_ROOT:-}")"
    [[ -n "$cand" ]] || cand="$(_repo_skills_nearest_consumer "${CWD:-}")"
    [[ -n "$cand" ]] && REPO_LOGS_ROOT="$cand"
    return 0
}

_repo_skills_apply_log_home() {
    HOOK_ERROR_LOG="${SCRIPT_DIR}/../logs/hook-errors.log"
    if [[ "$REPO_SKILLS_LINKED" == true ]]; then
        if [[ -n "$REPO_LOGS_ROOT" ]]; then
            HOOK_ERROR_LOG="$REPO_LOGS_ROOT/.repo/logs/hook-errors.log"
        else
            HOOK_ERROR_LOG=""   # linked, consumer unknown: no safe place to write
        fi
    fi
}

_repo_skills_log_home
_repo_skills_apply_log_home

# ensure_log_dir <log-file> — create the log file's directory and make that
# directory ignore its own contents (repo#482).
#
# Byte-for-byte the same helper guard-destructive.sh carries, and for the same
# reason: both hooks write into the SAME directory
# (.claude/skills/repo/logs/ in a real install), whichever one happens to run
# first creates it, and install.sh never creates it at all. A `*`-only
# .gitignore dropped in at creation time makes the directory ignore its own
# contents — that .gitignore included — so a consumer needs no .gitignore rule
# of their own for hook runtime output, and an untracked hook-errors.log can no
# longer keep `git status --porcelain` permanently dirty (which is what stalls
# an installed-surface resync that gates on a clean tree).
#
# The two copies are duplicated rather than shared because each hook is
# installed as a standalone script — there is no shared library on the consumer
# side to source. An existing .gitignore is never overwritten.
#
# Best-effort like everything else on this hook's failure path: a failed mkdir
# or write never changes behaviour and never produces a non-zero exit.
ensure_log_dir() {  # <log-file-path>
    local dir
    dir="$(dirname "$1" 2>/dev/null)" || return 0
    [[ -n "$dir" ]] || return 0
    mkdir -p "$dir" 2>/dev/null || return 0
    [[ -e "$dir/.gitignore" ]] && return 0
    # Grouped so a FAILED redirection-open (unwritable dir) has its bash-level
    # error suppressed by the group's stderr redirect too.
    { printf '%s\n' \
        "# Runtime output from the installed Repo Skills hooks (repo#482)." \
        "# Machine-local: these logs routinely carry absolute filesystem paths," \
        "# so they must never be committed. This file ignores the whole" \
        "# directory, itself included, so no consumer .gitignore rule is needed." \
        "*" >"$dir/.gitignore"; } 2>/dev/null || true
    return 0
}

# Log a diagnostic error message (best-effort, never fails the script).
log_hook_error() {
    local msg="$1"
    # Empty path = linked mode with no resolvable consumer root (L4): skip.
    [[ -n "$HOOK_ERROR_LOG" ]] || return 0
    ensure_log_dir "$HOOK_ERROR_LOG"
    echo "[$(date -u '+%Y-%m-%dT%H:%M:%SZ')] [session-start-handoff] $msg" >> "$HOOK_ERROR_LOG" 2>/dev/null || true
}

# note_age_hours <file> -> echoes whole hours since mtime, or returns 1.
#
# Portable mtime: BSD/macOS `stat -f %m` vs GNU `stat -c %Y`. GNU's `-f` means
# "filesystem status" (not "-f FORMAT"), so it does not fail cleanly - it can
# print a filesystem report. Validate against ^[0-9]+$ before trusting either
# form rather than relying on exit status alone.
note_age_hours() {  # <file>
    local f="$1" mtime now age
    mtime=$(stat -f %m "$f" 2>/dev/null) || mtime=""
    [[ "$mtime" =~ ^[0-9]+$ ]] || { mtime=$(stat -c %Y "$f" 2>/dev/null) || mtime=""; }
    [[ "$mtime" =~ ^[0-9]+$ ]] || return 1
    now=$(date +%s 2>/dev/null) || now=""
    [[ "$now" =~ ^[0-9]+$ ]] || return 1
    age=$(( (now - mtime) / 3600 ))
    # Clock skew / a future mtime would otherwise produce a negative age.
    if (( age < 0 )); then age=0; fi
    printf '%s' "$age"
}

# age_label <hours> -> "just now" | "Nh old" | "Nd old"
age_label() {  # <hours>
    local h="$1"
    if   (( h < 1 ));            then printf 'just now'
    elif (( h < RECENT_HOURS )); then printf '%sh old' "$h"
    else                              printf '%sd old' "$(( h / 24 ))"
    fi
}

# Bind the eligibility checks, age, size and content to one directory and
# file identity. Bash redirections cannot request O_NOFOLLOW or O_NONBLOCK.
# Pointer mode uses only metadata and never opens the note.
local_note() {  # <checkout-root> <in-git>
    python3 -I -S - "$1" "$2" "${REPO_HANDOFF_POINTER_ONLY:-}" \
        "$MAX_BODY_BYTES" "$MAX_HEADERS" <<'PYTHON'
import json
import os
import stat
import subprocess
import sys
import time

root, in_git, pointer_only, body_cap, max_headers = sys.argv[1:]
directory = os.path.join(root, ".claude")
name = "handoff.md"


def open_directory():
    # Only lookup in the directory is needed, so do not require permission to
    # list it: O_PATH on Linux, O_SEARCH on macOS.
    flags = os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NONBLOCK
    if hasattr(os, "O_PATH"):
        return os.open(directory, os.O_PATH | flags)
    try:
        return os.open(directory, os.O_RDONLY | flags)
    except PermissionError:
        if sys.platform != "darwin":
            raise
        # O_SEARCH is O_EXEC | O_DIRECTORY; not every Python exports either.
        return os.open(directory, getattr(os, "O_EXEC", 0x40000000) | flags)


def pending_note():
    # This short-lived process owns both descriptors until it exits.
    parent = open_directory()
    parent_stat = os.fstat(parent)
    info = os.stat(name, dir_fd=parent, follow_symlinks=False)
    if not stat.S_ISREG(info.st_mode) or not os.access(name, os.R_OK, dir_fd=parent):
        return

    def same_local_note():
        # A nested checkout has its own index, outside the parent index check.
        try:
            os.stat(".git", dir_fd=parent, follow_symlinks=False)
        except FileNotFoundError:
            current = os.stat(name, dir_fd=parent, follow_symlinks=False)
            return os.path.samestat(parent_stat, os.lstat(directory)) and os.path.samestat(info, current)
        return False

    if not same_local_note():
        return
    if in_git == "true":
        # Git may record either component with different case on a folding
        # volume. Compare each indexed spelling to the original file identity.
        tracked = subprocess.check_output(
            ["git", "--icase-pathspecs", "ls-files", "-z", "--", ".claude/handoff.md"], cwd=root)
        for path in tracked.split(b"\0")[:-1]:
            if path == b".claude/handoff.md":
                return
            try:
                indexed = os.stat(os.path.join(os.fsencode(root), path))
            except FileNotFoundError:
                continue
            if os.path.samestat(info, indexed):
                return

    result = {"ageHours": max(0, (int(time.time()) - int(info.st_mtime)) // 3600)}
    if pointer_only == "1":
        return result if same_local_note() else None

    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    opened = os.fstat(fd)
    if not stat.S_ISREG(opened.st_mode) or not os.path.samestat(info, opened) or not same_local_note():
        return
    result["size"] = opened.st_size
    if opened.st_size <= int(body_cap):
        content = subprocess.check_output(["head", "-c", body_cap], stdin=fd)
    else:
        # grep returns 1 for a valid note without headings.
        headings = subprocess.run(["grep", "-m", max_headers, "-E", "^#{1,2} "],
                                  stdin=fd, stdout=subprocess.PIPE)
        if headings.returncode not in (0, 1):
            return
        content = b"\n".join(line.lstrip(b"#").lstrip(b" ") for line in headings.stdout.split(b"\n"))
    result["text"] = content.decode("utf-8", "replace").rstrip("\n")
    if same_local_note():
        return result


try:
    result = pending_note()
    if result is not None:
        print(json.dumps(result))
except (OSError, subprocess.CalledProcessError):
    pass
PYTHON
}

# emit_pointer <handoffPointer JSON> -> the pointer-only mode's one object.
emit_pointer() {
    local out
    out=$(jq -cn --argjson p "$1" '{handoffPointer: $p}' 2>/dev/null) || out=""
    [[ -n "$out" ]] || { log_hook_error "jq failed to build output JSON - emitting no pointer"; return 0; }
    printf '%s\n' "$out"
}

# emit_context <text> -> the ONE JSON object this hook is allowed to print.
# Every emitting path funnels through here or emit_pointer, so the output
# contract (exactly one well-formed object, or silence) holds on each. Never emits
# anything when jq could not build valid JSON.
emit_context() {  # <additionalContext text>
    local out
    out=$(jq -cn --arg ctx "$1" \
        '{hookSpecificOutput: {hookEventName: "SessionStart", additionalContext: $ctx}}' 2>/dev/null) || out=""
    [[ -n "$out" ]] || { log_hook_error "jq failed to build output JSON - emitting no context"; return 0; }
    printf '%s\n' "$out"
}

# main_checkout_note <repo-root> -> prints <main-checkout>/.claude/handoff.md
# when <repo-root> is a LINKED worktree, or nothing.
#
# The main checkout is where git keeps the repository's own .git directory:
# `--git-common-dir` names it from every worktree, and a linked worktree is the
# one checkout whose own git dir (`--absolute-git-dir`) is something else. Run
# with -C <repo-root> so a relative answer is relative to the checkout, not to
# wherever the session's cwd sits. Anything else prints nothing, and the note
# stays where this checkout keeps it: the main checkout itself (same answer
# either way), a bare repository's worktrees (common dir `x.git`: there is no
# main checkout to hold a note), a separate git dir, or not a git repository.
# Mirrors the NOTE_ROOT rule in commands/repo/handoff.md check 4 and in the
# Antigravity preflight block of skills/repo/references/handoff-runtimes.md -
# hooks are installed as standalone scripts, so it is duplicated, not sourced,
# and test-session-start-handoff.sh holds the three equal. Every failure is
# "no main checkout", never an error.
main_checkout_note() {  # <repo-root>
    local common gitdir
    common=$(git -C "$1" rev-parse --git-common-dir 2>/dev/null) || return 0
    [[ -n "$common" ]] || return 0
    [[ "$common" == /* ]] || common="$1/$common"
    [[ "$common" == */.git ]] || return 0
    gitdir=$(git -C "$1" rev-parse --absolute-git-dir 2>/dev/null) || return 0
    [[ -n "$gitdir" && "$gitdir" != "$common" ]] || return 0
    printf '%s/.claude/handoff.md' "${common%/.git}"
}

# sibling_context -> echoes the sibling-note context text, or nothing at all.
#
# Opt-in (issue #257): does nothing unless REPO_HANDOFF_SIBLING_ROOT names an
# existing, readable directory. Called ONLY when this repo has no pending note
# of its own, so a local note always wins and the common single-repo case pays
# nothing. Reports path + age per sibling note and NEVER the body: a handoff is
# one-shot for the repository it belongs to, and this hook is read-only by
# contract (see the READ-ONLY header note above).
#
# Bounded by construction: one glob level, at most MAX_SIBLING_DIRS entries
# examined, no recursion, no `cd`, no git invocation. Any failure resolves to
# silence rather than noise.
sibling_context() {
    local root="${REPO_HANDOFF_SIBLING_ROOT:-}"
    [[ -n "$root" ]] || return 0
    # Trailing slashes would double up in the reported paths ("/repos//foo/...").
    # Strip them, but never reduce "/" itself to the empty string.
    while [[ "$root" == */ && ${#root} -gt 1 ]]; do root="${root%/}"; done
    if [[ ! -d "$root" || ! -r "$root" || ! -x "$root" ]]; then
        log_hook_error "REPO_HANDOFF_SIBLING_ROOT=$root is not a readable directory - skipping sibling scan"
        return 0
    fi

    if [[ "$root" != /* ]]; then
        root=$(CDPATH='' cd -- "$root" && pwd -P) || return 0
    fi

    local dir note examined=0 capped=0 found=0 lines="" hours label notes='[]'
    for dir in "${root%/}"/*/; do
        # An unmatched glob comes back as the literal pattern; -d rejects it.
        [[ -d "$dir" ]] || continue
        if (( examined >= MAX_SIBLING_DIRS )); then capped=1; break; fi
        examined=$(( examined + 1 ))

        # Never report the repo the session is already in.
        [[ ! "$dir" -ef "$REPO_ROOT" ]] || continue

        note="${dir}.claude/handoff.md"
        [[ -f "$note" && -r "$note" ]] || continue

        hours=$(note_age_hours "$note") || hours=""
        [[ "$hours" =~ ^[0-9]+$ ]] || continue
        label=$(age_label "$hours")
        if (( hours >= STALE_HOURS )); then
            label="$label, STALE - older than 7 days"
        fi

        found=$(( found + 1 ))
        if [[ "${REPO_HANDOFF_POINTER_ONLY:-}" == 1 ]]; then
            notes=$(jq -cn --argjson a "$notes" --arg p "$note" --argjson h "$hours" \
                '$a + [{path: $p, ageHours: $h}]' 2>/dev/null) || return 0
        fi
        lines="$lines
  - $note ($label)"
    done

    # Silence is still the answer when there is nothing to say; "no note here"
    # only becomes worth reporting once a note exists somewhere else.
    (( found > 0 )) || return 0

    if [[ "${REPO_HANDOFF_POINTER_ONLY:-}" == 1 ]]; then
        jq -cn --argjson n "$notes" --argjson c "$capped" \
            '{kind: "sibling", capped: ($c == 1), notes: $n}' 2>/dev/null || true
        return 0
    fi

    local noun="note"
    if (( found > 1 )); then noun="notes"; fi

    local ctx="No /repo:handoff note is pending in THIS repository.

A sibling scan found ${found} pending handoff ${noun} in other repositories
under REPO_HANDOFF_SIBLING_ROOT ($root):
$lines"

    if (( capped == 1 )); then
        ctx="$ctx

  (scan stopped after ${MAX_SIBLING_DIRS} directories - later siblings, in
   alphabetical order, were not examined.)"
    fi

    printf '%s' "$ctx

Path and age only - the body of another repository's note is deliberately not
shown, and this hook has not read it. A handoff note is one-shot for the
repository it belongs to: to absorb one of the above, start a session in that
repository, where the ordinary banner will surface it in full.

Do NOT open, act on, or delete another repository's note from this session."
}

# Top-level error trap: on ANY unexpected error, emit nothing and exit 0. Note
# this exits BEFORE any stdout is produced (the only printf to stdout is the
# single already-complete JSON object emit_context writes, immediately before
# the script ends), so the trap can never truncate a half-written JSON object
# into malformed output.
trap 'log_hook_error "Unexpected error on line ${LINENO}: ${BASH_COMMAND:-unknown} (exit=$?)"; exit 0' ERR

# Read stdin safely - if cat fails, the ERR trap fires and we stay silent.
INPUT=$(cat 2>/dev/null) || INPUT=""

# jq is how we both parse the payload and build well-formed output. Without it
# we cannot guarantee valid JSON, so stay silent rather than hand-roll one.
if ! command -v jq &>/dev/null; then
    log_hook_error "jq not found in PATH - emitting no context"
    exit 0
fi

SOURCE=$(printf '%s' "$INPUT" | jq -r '.source // empty' 2>/dev/null) || SOURCE=""
CWD=$(printf '%s' "$INPUT" | jq -r '.cwd // empty' 2>/dev/null) || CWD=""

# Linked, and the consumer is still unknown: the payload's cwd may name it now.
if [[ "$REPO_SKILLS_LINKED" == true && -z "$REPO_LOGS_ROOT" ]]; then
    _repo_skills_log_home
    _repo_skills_apply_log_home
fi

# Source gating. An absent/unparseable source means malformed input, which
# fails open to silence rather than guessing.
case "$SOURCE" in
    startup|resume) ;;
    *) exit 0 ;;
esac

# Layer 2 (issue #389): autonomous/role sessions are never the intended
# recipient of a handoff note - the one-shot deletion directive below is
# written for a human operator's interactive session and is destructive if a
# role agent obeys it. LOOM_ROLE is set on daemon-spawned role sessions (see
# .loom/hooks/methodology-inject.sh's identical check), so when present we
# skip emitting the banner entirely rather than rely on the reader correctly
# interpreting Layer 1's conditional wording.
if [[ -n "${LOOM_ROLE:-}" ]]; then
    exit 0
fi

# Git uses the same exit status for an ordinary non-repository directory and
# discovery errors such as refused ownership. Only fall back to cwd when Git
# reports no repository and there is no inaccessible or damaged checkout.
[[ -n "$CWD" && -d "$CWD" ]] || exit 0
NOTE_IN_GIT_REPO=true
if ! REPO_ROOT=$(git -C "$CWD" rev-parse --show-toplevel 2>/dev/null); then
    # Both the normal and mount-boundary forms start with this diagnostic.
    diagnostic=$(LC_ALL=C git -C "$CWD" rev-parse --git-dir 2>&1) && exit 0
    [[ "$diagnostic" == 'fatal: not a git repository (or any '* ]] || exit 0
    # A missing HEAD can make Git skip a .git directory during discovery.
    REPO_ROOT=$(CDPATH='' cd -- "$CWD" && pwd -P) || exit 0
    ancestor="$REPO_ROOT"
    while :; do
        [[ -x "$ancestor" && ! -e "$ancestor/.git" && ! -L "$ancestor/.git" ]] || exit 0
        [[ "$ancestor" != / ]] || break
        ancestor=${ancestor%/*}
        ancestor=${ancestor:-/}
    done
    NOTE_IN_GIT_REPO=false
fi

# This checkout's own note first: a note in the main checkout, or one left in
# this worktree by an older /repo:handoff, is read exactly as before.
NOTE="$REPO_ROOT/.claude/handoff.md"
NOTE_HOME=""
LOCAL_NOTE=""
# pending_at <checkout-root> <in-git> -> sets LOCAL_NOTE when that checkout holds
# an eligible note. An ineligible note reads as no note at all.
pending_at() {
    local n="$1/.claude/handoff.md"
    [[ ! -L "$1/.claude" && ! -L "$n" && -f "$n" ]] || return 0
    command -v python3 >/dev/null || { log_hook_error "python3 is required to verify a handoff note"; exit 0; }
    LOCAL_NOTE=$(local_note "$1" "$2" 2>/dev/null) || exit 0
}
pending_at "$REPO_ROOT" "$NOTE_IN_GIT_REPO"
if [[ -z "$LOCAL_NOTE" ]]; then
    # No note HERE. A linked worktree's note is written to the main checkout
    # (issue #1618, see the header), so look there before concluding anything.
    MAIN_NOTE=$(main_checkout_note "$REPO_ROOT") || MAIN_NOTE=""
    if [[ -n "$MAIN_NOTE" ]]; then
        pending_at "${MAIN_NOTE%/.claude/handoff.md}" true
        if [[ -n "$LOCAL_NOTE" ]]; then
            NOTE="$MAIN_NOTE"
            NOTE_HOME="the main checkout"
        fi
    fi
fi
if [[ -z "$LOCAL_NOTE" ]]; then
    # No note in this repository. Before going silent, the opt-in sibling scan
    # (issue #257) gets a chance to say whether there is one somewhere else -
    # path and age only. Unset root => sibling_context prints nothing =>
    # unchanged silence.
    SIB_CONTEXT=$(sibling_context) || SIB_CONTEXT=""
    [[ -n "$SIB_CONTEXT" ]] || exit 0
    if [[ "${REPO_HANDOFF_POINTER_ONLY:-}" == 1 ]]; then
        emit_pointer "$SIB_CONTEXT"
    else
        emit_context "$SIB_CONTEXT"
    fi
    exit 0
fi

AGE_H=$(jq -er '.ageHours' <<<"$LOCAL_NOTE") || exit 0
[[ "$AGE_H" =~ ^[0-9]+$ ]] || { log_hook_error "could not stat mtime of $NOTE - emitting no context"; exit 0; }
AGE_LABEL=$(age_label "$AGE_H")

# Pointer-only mode (issue #1606): path and age, and the note is not opened.
if [[ "${REPO_HANDOFF_POINTER_ONLY:-}" == 1 ]]; then
    POINTER=$(jq -cn --arg p "$NOTE" --argjson h "$AGE_H" \
        '{kind: "local", path: $p, ageHours: $h}' 2>/dev/null) || POINTER=""
    [[ -z "$POINTER" ]] || emit_pointer "$POINTER"
    exit 0
fi

NOTE_BYTES=$(jq -er '.size' <<<"$LOCAL_NOTE") || exit 0
NOTE_TEXT=$(jq -r '.text' <<<"$LOCAL_NOTE") || exit 0

CONTEXT="A /repo:handoff note is pending in this repository.

  Path: $NOTE
  Age:  $AGE_LABEL"

if [[ -n "$NOTE_HOME" ]]; then
    # Read from a linked worktree: say why the Path is outside this checkout,
    # so it is not mistaken for the sibling scan's do-not-touch foreign note.
    CONTEXT="$CONTEXT
  Home: $NOTE_HOME. /repo:handoff writes a worktree's note there so that it
        survives the worktree's removal (issue #1618); the Path above is the
        file to read, and to delete once absorbed."
fi

if (( AGE_H >= STALE_HOURS )); then
    CONTEXT="$CONTEXT
  STALE: this note is older than 7 days. A handoff describes one moment; verify
         every claim in it against the repo before acting on it."
fi

# Payload policy (issue #33). Under the size cap, inline the full note body -
# that is where the load-bearing, actionable content lives; a headers-only
# outline conveys shape but nothing to act on, which was the observed failure.
# Above the cap, fall back to that outline plus an explicit oversize warning so a
# pathological note cannot bloat every launch. The read-in-full / one-shot
# directive below is appended in EVERY branch.
if (( NOTE_BYTES <= MAX_BODY_BYTES )); then
    CONTEXT="$CONTEXT

The full note follows between the markers - read it now:

----- BEGIN HANDOFF NOTE -----
$NOTE_TEXT
----- END HANDOFF NOTE -----"
else
    CONTEXT="$CONTEXT
  OVERSIZE: this note is ${NOTE_BYTES} bytes, above the ${MAX_BODY_BYTES}-byte
        inline cap, so only its section headers are shown below. Open the
        note and read it in full now - the actionable detail is in the body,
        not these headers."
    if [[ -n "$NOTE_TEXT" ]]; then
        CONTEXT="$CONTEXT

Sections:
$(printf '%s\n' "$NOTE_TEXT" | sed 's/^/  - /')"
    fi
fi

CONTEXT="$CONTEXT

Read the note in full before doing anything else.

If you are the operator's interactive session: per the /repo:handoff one-shot
contract, once you have absorbed it, delete both the note and its pointer line
in the memory index - promote anything durable into real memory files or issues.

If you are an autonomous or role agent (a Loom role, a headless/scripted run, a
subagent) rather than the operator's interactive session: do NOT act on this
note and do NOT delete it or its pointer - leave both in place for the
operator's next interactive session to absorb."

emit_context "$CONTEXT"
exit 0
