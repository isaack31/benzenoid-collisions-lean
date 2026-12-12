#!/bin/sh
# Fetch the transitive closure of the Mathlib imports used by this project.
set -eu
cd "$(dirname "$0")"
set -- $(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' \
    benzenoids/lean/*.lean benzenoids/lean/family/*.lean | LC_ALL=C sort -u)
[ "$#" -gt 0 ] || { echo "No Mathlib imports found" >&2; exit 1; }
# A trimmed toolchain can run Lean but may lack static libraries for linking.
if [ ! -f "$(lean --print-prefix)/lib/lean/libLean.a" ]; then
    lake build Cache.Main
    exec lake env lean --run .lake/packages/mathlib/Cache/Main.lean get "$@"
fi
exec lake exe cache get "$@"
