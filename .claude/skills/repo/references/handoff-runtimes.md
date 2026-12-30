# `/repo:handoff` — Antigravity CLI and Codex CLI

## Antigravity preflight (step 0)

For `ANTIGRAVITY_AGENT=1`. The reader of the note is
the `"repo-skills-handoff"` entry in `.agents/hooks.json`. Verify that the file
contains one JSON object, that the entry and its `SessionStart` hook are
enabled, and that the command reaches the handoff hook from `.agents/`.
The copy-installed entry checks that both the bridge and the handoff hook
support pointer announcements. Linked installs check the same pair through
the recorded channel's dispatcher and enforce the minimum version. The block also prints a check-4
verdict on `.claude/handoff.md`; only the reader check decides the block's
exit status.

```bash
# Where the note lives (step 4): a linked worktree's note goes to the main
# checkout, which Loom's cleanup does not remove. NOTE_ROOT is the checkout
# that holds it, so check 4 asks there.
NOTE_ROOT="$(git rev-parse --show-toplevel 2>/dev/null)" || NOTE_ROOT="$PWD"
COMMON="$(git -C "$NOTE_ROOT" rev-parse --git-common-dir 2>/dev/null)" || COMMON=""
GITDIR="$(git -C "$NOTE_ROOT" rev-parse --absolute-git-dir 2>/dev/null)" || GITDIR=""
if test "$COMMON" = "${COMMON#/}"; then COMMON="$NOTE_ROOT/$COMMON"; fi
case "$COMMON" in */.git)
  if test -n "$GITDIR" && test "$GITDIR" != "$COMMON"; then NOTE_ROOT="${COMMON%/.git}"; fi ;;
esac

# Check 4 — is the note safe from being committed? Non-blocking: it
# auto-fixes (see below), so it prints its verdict and never the exit status.
if git -C "$NOTE_ROOT" check-ignore -q .claude/handoff.md; then
  echo "check 4: .claude/handoff.md is gitignored"
elif git -C "$NOTE_ROOT" ls-files --error-unmatch .claude/handoff.md >/dev/null 2>&1; then
  echo "check 4: .claude/handoff.md is TRACKED — no ignore rule protects it"
else
  echo "check 4: .claude/handoff.md is not gitignored — add the entry"
fi

# Reader preflight — the blocking half.
(
  # Select enabled entries explicitly because jq's // treats false as absent.
  AGY_CMDS="$(jq -sre '
    select(length == 1 and (.[0] | type == "object"))
    | .[0]["repo-skills-handoff"] as $e
    | select(($e | type) == "object" and $e.enabled != false)
    | ($e.SessionStart // [])[]?
    | select(.enabled != false and (has("type") == false or .type == "command"))
    | .command | strings' .agents/hooks.json)" || exit 1
  AGY_DISPATCH=""
  if [ -f .repo/install-metadata.json ]; then
    AGY_DISPATCH="$(jq -sr '
      if length == 1 and (.[0] | type == "object") then .[0]
      else error("install metadata must contain one JSON object") end
      | select(.mode == "linked")
      | .link_root + "/repo/" + .channel + "/hooks/dispatch.sh"
    ' .repo/install-metadata.json)" || exit 1
  fi
  if [ -n "$AGY_DISPATCH" ]; then
    AGY_QUOTED="$(jq -nr --arg p "$AGY_DISPATCH" '$p | @sh')" || exit 1
    # Match the installed dispatcher invocation without evaluating hook commands.
    AGY_PREFIX="d=$AGY_QUOTED"'; if [ -x "$d" ]; then "$d" '
    AGY_SUFFIX=' && exit 0; fi; '
    # Both managed spellings count: consumers linked by an earlier release keep
    # agy:SessionStart. The channel must pass the pointer check either way.
    while IFS= read -r c; do
      case "$c" in
        "$AGY_PREFIX"agy:HandoffPointer"$AGY_SUFFIX"* | "$AGY_PREFIX"agy:SessionStart"$AGY_SUFFIX"*)
          (cd .agents && "$AGY_DISPATCH" agy:HandoffPointer --check </dev/null) && exit 0
          ;;
      esac
    done <<<"$AGY_CMDS"
  else
    while IFS= read -r c; do
      case "$c" in
        ../.claude/skills/repo/hooks/agy-handoff.sh)
          (cd .agents && "$c" --check </dev/null) && exit 0
          ;;
      esac
    done <<<"$AGY_CMDS"
  fi
  exit 1
)
```

If the entry or its command is missing, disabled, or stale, re-run the
installer in the consumer's copy or linked mode with `--no-codex` omitted.
If the installer skipped local hooks because the workspace shares its hook
configuration, make the copy-installed hook scripts trackable and reinstall.
The reader requires Git, jq and Python 3 on PATH. If a copy-installed hook
is pinned at an incompatible version, update the pinned copy or remove its
pin and reinstall.
For a missing or outdated linked channel, repair the host payload or
activate a compatible version in the recorded channel. If
`.agents/hooks.json` fails validation, correct it to contain one JSON object.

The check-4 verdict never blocks; it auto-fixes, exactly as check 4 does in
the Claude Code path. `install.sh` writes no `.claude/handoff.md` rule, so a
fresh install reports `not gitignored` until the entry exists: add a
`.claude/handoff.md` line to `$NOTE_ROOT/.gitignore`, only if that file does
not already carry that line, and say that it was added. Then rerun
`git -C "$NOTE_ROOT" check-ignore -q .claude/handoff.md`: an existing or new
line can lose to a later `!` rule. If it still fails, name the winning rule to
the operator (`git -C "$NOTE_ROOT" check-ignore -v .claude/handoff.md`) and do
not write the note to disk. Under `--dry-run`, report the verdict and add
nothing. `TRACKED` means the note is already in the index, which no ignore
rule can protect: do not add one, report it, and leave
`git -C "$NOTE_ROOT" rm --cached .claude/handoff.md` to the operator. Until
then step 4 leaves the file as it is and gives the note in the conversation.

## Version check (step 3)

```bash
agy --version                    # Antigravity: no upstream check, so latest is unknown
codex --version                  # Codex
npm view @openai/codex version 2>/dev/null   # latest Codex, if npm is available
```

`agy update` applies any available Antigravity upgrade.

## Restart block (step 5)

Use these rows only after step 4 writes the new note to disk. For a note
delivered in chat, copy it before quitting and paste it into the next session,
even under `--force`.

| Runtime | Quit | Update | Relaunch | Note |
|---|---|---|---|---|
| Antigravity CLI | `Ctrl+D Ctrl+D` or `/exit` | `agy update` | `cd <repo-root> && agy` (`agy -c` resumes) | announced by path and age by the `.agents/hooks.json` SessionStart hook when the reader preflight passes; it passes on none of the note, so the next session reads it itself. After a forced reader failure, run `cat <note-path>`. |
| Codex CLI | `Ctrl+C` or `/exit` | `npm update -g @openai/codex` | `cd <repo-root> && codex` | not announced: `cat <note-path>` (`$NOTE_ROOT/.claude/handoff.md`, expanded) |

## Publishing the note (step 4, every runtime)

The reader requires Git to confirm that the checkout holding the note ignores
it. It also skips a tracked note, a symlink or non-file, and a note under a
symlinked or separately checked-out `.claude/`. A separate check
followed by a write can land somewhere else, so this block checks and writes in
one process, bound to the directory it checked. The note is owner-only, and is
staged in a directory that ignores its own contents, so a run killed part-way
leaves nothing for `git add` to pick up. Set `NOTE_ROOT` with check 4's
lines, put the whole note between the two `REPO_HANDOFF_NOTE_END` markers (pick
another marker if a line of the note is exactly that) and run it. Exit 0 means
the note is published: only then add the memory pointer. Any other exit sends
the note to chat.

```bash
(cd "${NOTE_ROOT:?}" && python3 -I -S -c '
import os, stat, subprocess, sys

body = sys.stdin.buffer.read()
directory = os.path.join(os.getcwd(), ".claude")
name = "handoff.md"
staging = ".handoff-staging.%d.%s" % (os.getpid(), os.urandom(4).hex())
note = ".claude/handoff.md"

def require(ok, why):
    if not ok:
        sys.exit("handoff note not published: " + why)

def check():
    require(os.path.samestat(os.fstat(parent), os.lstat(directory)), ".claude/ changed")
    require(not os.path.lexists(os.path.join(directory, ".git")), ".claude/ is its own checkout")
    try:
        info = os.stat(name, dir_fd=parent, follow_symlinks=False)
    except FileNotFoundError:
        info = None
    require(info is None or stat.S_ISREG(info.st_mode) and os.access(name, os.R_OK, dir_fd=parent),
            "the note is not a readable regular file")
    require(subprocess.call(["git", "check-ignore", "-q", note]) == 0, "git does not ignore it")
    # The reader identity rule: another case spelling counts only if it is this file.
    tracked = subprocess.check_output(["git", "--icase-pathspecs", "ls-files", "-z", "--", note])
    for path in tracked.split(b"\0")[:-1]:
        require(path != os.fsencode(note), "git tracks it")
        try:
            indexed = os.stat(path)
        except FileNotFoundError:
            continue
        require(info is None or not os.path.samestat(info, indexed), "git tracks it")
    return info

require(body.strip(), "empty note")
try:
    os.mkdir(directory)
except FileExistsError:
    pass
parent = os.open(directory, getattr(os, "O_PATH", os.O_RDONLY) | os.O_DIRECTORY | os.O_NOFOLLOW)
check()
os.mkdir(staging, 0o700, dir_fd=parent)
stage = None
try:
    stage = os.open(staging, getattr(os, "O_PATH", os.O_RDONLY) | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
    create = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    # Before any note byte exists: the single-file rule does not cover a second name.
    with os.fdopen(os.open(".gitignore", create, 0o600, dir_fd=stage), "wb") as out:
        out.write(b"*\n")
    with os.fdopen(os.open(name, create, 0o600, dir_fd=stage), "wb") as out:
        out.write(body)
        out.flush()
        info = check()
        # A replacement is never more open than the note it replaces.
        if info is not None:
            os.fchmod(out.fileno(), info.st_mode & 0o600)
        written = os.fstat(out.fileno())
    # Replaces the name itself: a link put there meanwhile is never followed.
    os.rename(name, name, src_dir_fd=stage, dst_dir_fd=parent)
finally:
    if stage is not None:
        # The note goes first, so it is never left without the ignore file.
        for leftover in (name, ".gitignore"):
            try:
                os.unlink(leftover, dir_fd=stage)
            except FileNotFoundError:
                pass
    os.rmdir(staging, dir_fd=parent)
published = False
try:
    info = check()
    require(info is not None and os.path.samestat(info, written), "the note changed")
    published = True
finally:
    if not published:
        try:
            if os.path.samestat(written, os.stat(name, dir_fd=parent, follow_symlinks=False)):
                os.unlink(name, dir_fd=parent)
        except FileNotFoundError:
            pass
') <<'REPO_HANDOFF_NOTE_END'
<the handoff note>
REPO_HANDOFF_NOTE_END
```
