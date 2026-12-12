#!/bin/sh
# Re-check Erdos Problem 1159 with C = 4 for the cyclic projective plane of order 11, plus two failing red controls.
# Usage: sh check_pg11.sh /path/to/a/Mathlib-project-on-Lean-v4.35.0   (lake env supplies LEAN_PATH)
set -u
PROJ=$1; HERE=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d)
cd "$PROJ" || exit 2
lake env lean "$HERE/Erdos1159PG11.lean" > "$T/green.out" 2>&1; G=$?
grep "depends on axioms" "$T/green.out"; echo "RESULT green rc=$G (must be 0)"
sed 's/\.card ≤ 4 := by/.card ≤ 3 := by/' "$HERE/Erdos1159PG11.lean" > "$T/R1.lean"
lake env lean "$T/R1.lean" > "$T/r1.out" 2>&1; R1=$?; echo "RESULT red1 (every line meets S in <= 3 points) rc=$R1 (must be nonzero)"
sed 's/124, 125, 132\]/124, 125, 133]/' "$HERE/Erdos1159PG11.lean" > "$T/R2.lean"
lake env lean "$T/R2.lean" > "$T/r2.out" 2>&1; R2=$?; echo "RESULT red2 (D with 133 for 132) rc=$R2 (must be nonzero)"
python3 "$HERE/check1159_pgq.py" "$HERE/Erdos1159PG11.lean" 4 | tail -1
