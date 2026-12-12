#!/bin/sh
# Default: the unconditional graph theorems use only Lean's standard library.
set -eu
cd "$(dirname "$0")"
root=$(cd ../.. && pwd)
if [ -x "$root/.tools/lean/bin/lean" ]; then
    export PATH="$root/.tools/lean/bin:$PATH"
fi
case "${1:-graphs}" in
    graphs|family|transfer|scores|all) mode=${1:-graphs} ;;
    *) echo 'Usage: sh check.sh [graphs|family|transfer|scores|all]' >&2; exit 2 ;;
esac
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lean --version
lean --version | grep -q 'version 4\.24\.0,' || {
    echo 'Use Lean 4.24.0, as pinned in lean-toolchain.' >&2; exit 1;
}

# Load only fresh local objects, plus the bundled standard library.
export LEAN_PATH="$scratch"
compile_module() {
    echo "Checking $1.lean"
    lean -j1 -s65536 -o "$scratch/$1.olean" "$1.lean"
}

if [ "$mode" = graphs ] || [ "$mode" = all ]; then
    compile_module Benzenoid
    compile_module Distances
    for module in Benz9 Benz10 Benz11 Results; do
        compile_module "$module"
    done
    lean -j1 GraphAudit.lean
fi

if [ "$mode" = scores ] || [ "$mode" = all ]; then
    "${CXX:-c++}" -std=c++17 -O3 -DBENZENOID_LEAN_RECORDS ../independent.cpp -o "$scratch/enumerate"
    "$scratch/enumerate" > "$scratch/rows"
    grep -v '^record ' "$scratch/rows" > "$scratch/census"
    diff -u ../census.txt "$scratch/census"
    python3 records.py "$scratch/rows" > "$scratch/Records.lean"
    compile_module Scores
    # The generated file is outside the checkout. Keep elan on the same release.
    cp "$root/lean-toolchain" "$scratch/lean-toolchain"
    (cd "$scratch" && lean -j1 -s65536 Records.lean)
fi

if [ "$mode" = transfer ] || [ "$mode" = family ] || [ "$mode" = all ]; then
    # A linked checkout may reuse the same pinned lake dependency cache.
    project=${BENZENOID_LAKE_ROOT:-$root}
    if [ "$project" != "$root" ]; then
        for manifest in lean-toolchain lake-manifest.json lakefile.toml; do
            cmp "$root/$manifest" "$project/$manifest"
        done
    fi
    lib=$(cd "$project" && unset LEAN_PATH && lake env printenv LEAN_PATH)
    export LEAN_PATH="$scratch:$lib"
    compile_module Transfer
    lean -j1 TransferAudit.lean
fi
if [ "$mode" = family ] || [ "$mode" = all ]; then
    if [ "$mode" = family ]; then
        compile_module Benzenoid
    fi
    cd family
    for module in StripDefs Wing StripMetric Paths Transport Comparisons Polynomials \
        Geometry Bonds Noniso Family MatchWingBase MatchWing MatchCell MatchJoin \
        MatchSum MatchStrip MatchIndex MatchingFamily; do
        compile_module "$module"
    done
    lean -j1 -s65536 FamilyAudit.lean
fi
echo "Verified: $mode"
