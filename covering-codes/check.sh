#!/bin/sh
# Re-check the covering-code proofs with core Lean 4 v4.35.0 (no Mathlib).
# Usage: ./check.sh /path/to/lean   (e.g. ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean)
# Expect: CovCode, CovSplit, CovADS and the ten codes build (K22_4S: split proof over the last 5 coordinates, files data, c0-c7, split) (rc=0, axioms [propext, Classical.choice, Quot.sound]); every RED file fails (rc=1).
L=${1:?path to lean}; cd "$(dirname "$0")/lean" || exit 2; export LEAN_PATH="$PWD"; bad=0
LIBS="CovCode CovSplit CovADS"
for f in $LIBS $(for t in K15_3 K17_3 K17_4 K18_4 K20_6 K21_4 K22_7 K26_5A K28_6A; do echo $t ${t}_RED_del ${t}_RED_r; done) \
  K22_4S_data K22_4S_c0 K22_4S_c1 K22_4S_c2 K22_4S_c3 K22_4S_c4 K22_4S_c5 K22_4S_c6 K22_4S_c7 K22_4S_split K22_4S_RED_del K22_4S_RED_r; do
  "$L" -o $f.olean $f.lean > $f.out 2>&1; rc=$?
  echo "RESULT $f.lean rc=$rc errors=$(grep -c error $f.out) $(grep -o 'axioms: \[.*\]' $f.out | sort -u | tr '\n' ' ')"
  case $f in *RED*) [ $rc -ne 0 ] || bad=1;; *) [ $rc -eq 0 ] || bad=1;; esac
done
[ $bad -eq 0 ] && echo "ALL AS EXPECTED" || { echo "UNEXPECTED RESULT"; exit 1; }
