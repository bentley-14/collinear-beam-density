#!/bin/bash
# usage: bash verify_checksums.sh [--inputs]
#
# Checks the files listed in checksums.sha256 (paths relative to the repository root). With --inputs only the input
# data, the Lean files and the code are checked (the lines that are not stored outputs); reproduce.sh does this before
# it starts. Exit status 0 if every listed file matches.
REV="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$REV/../.." && pwd)"
cd "$ROOT" || exit 1
if [ "$1" = "--inputs" ]; then
    LIST="$(grep -E '\.(npz|lean|py)$|radius/gen/frame_' "$REV/checksums.sha256" | grep -vE '\.rat\.tight')"
else
    LIST="$(cat "$REV/checksums.sha256")"
fi
if command -v shasum > /dev/null; then SUM="shasum -a 256 -c"; else SUM="sha256sum -c"; fi
RES="$(echo "$LIST" | $SUM 2>&1)"; st=$?
echo "$RES" | grep -v ': OK$'
echo "$(echo "$RES" | grep -c ': OK$') of $(echo "$LIST" | wc -l | tr -d ' ') files match"
exit $st
