#!/bin/sh
# Run from this directory. Optional argument: path to the unmodified source ZIP.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 verify.py "$@"
for src in census independent; do
    "${CXX:-c++}" -std=c++17 -Wall -Wextra -pedantic -O3 "$src.cpp" -o "$tmp/$src"
    "$tmp/$src" > "$tmp/$src.txt" 2> "$tmp/$src.log"
    diff -u census.txt "$tmp/$src.txt"
    if [ "$src" = census ]; then diff -u ties.txt "$tmp/$src.log"; fi
    echo "$src.cpp reproduced the census."
done
