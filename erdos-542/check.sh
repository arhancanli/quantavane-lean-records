#!/bin/sh
# Re-check Erdos Problem 542 (variant only_two, n <= 12) in Lean 4 + Mathlib, plus two failing red controls.
# Usage: sh check.sh /path/to/a/Mathlib-project-on-Lean-v4.35.0   (lake env supplies LEAN_PATH)
set -u
PROJ=$1; HERE=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d)
cd "$PROJ" || exit 2
lake env lean "$HERE/Erdos542Bitmask.lean" > "$T/green.out" 2>&1; G=$?
grep "depends on axioms" "$T/green.out"; echo "RESULT green rc=$G (must be 0)"
sed 's/{3, 4, 5, 7, 11}/{3, 4, 5, 7, 13}/g' "$HERE/Erdos542Bitmask.lean" > "$T/R1.lean"
lake env lean "$T/R1.lean" > "$T/r1.out" 2>&1; R1=$?; echo "RESULT red1 (wrong set {3,4,5,7,13}) rc=$R1 (must be nonzero)"
sed 's/ || m == 2232//' "$HERE/Erdos542Bitmask.lean" > "$T/R2.lean"
lake env lean "$T/R2.lean" > "$T/r2.out" 2>&1; R2=$?; echo "RESULT red2 (kernel check without {3,4,5,7,11}) rc=$R2 (must be nonzero)"
python3 "$HERE/check542_fractions.py" | tail -1
