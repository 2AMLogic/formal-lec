#!/usr/bin/env bash
# Managed Antigravity SessionStart entry. Copy installs can pin either sibling
# independently. Probe both with empty stdin before giving the bridge an event.
set -u
# Resolve once, physically: the probes and the dispatch below must reach the
# same files even if a linked channel is re-pointed while this script runs.
dir="$(CDPATH= cd -P -- "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)" || exit 1

mode="${1:-}"
unavailable() {
    if [[ "$mode" == --check ]]; then
        echo "Repo Skills: $1" >&2
        exit 1
    fi
    echo '{}'
    exit 0
}
for tool in git jq python3; do
    command -v "$tool" >/dev/null || unavailable "$tool is required for handoff announcements."
done
for hook in guard-agy-bridge.sh session-start-handoff.sh; do
    if ! protocol=$("$dir/$hook" --handoff-protocol </dev/null 2>/dev/null) ||
       [[ "$protocol" != handoff-pointer-v1 ]]; then
        unavailable "$hook does not support handoff-pointer-v1. Check the installed hooks and their pins."
    fi
done
[[ "$mode" == --check ]] && exit 0
export REPO_HANDOFF_POINTER_ONLY=1
exec "$dir/guard-agy-bridge.sh"
