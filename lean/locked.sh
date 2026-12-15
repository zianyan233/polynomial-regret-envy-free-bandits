#!/usr/bin/env bash
set -euo pipefail
lock=/tmp/math-sprint-lean-build.lock
if [[ ! -e "$lock" ]]; then mkdir -p "$lock"; fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
exec flock "$lock" "$@"
