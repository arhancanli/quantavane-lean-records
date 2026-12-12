#!/bin/sh
# Re-check the covering-code proofs with core Lean 4 v4.35.0 (no Mathlib).
# Usage: ./check.sh /path/to/lean   (e.g. ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean)
# Expect: CovCode and the seven codes build (rc=0, axioms [propext, Classical.choice, Quot.sound]); every RED file fails (rc=1).
L=${1:?path to lean}; cd "$(dirname "$0")/lean" || exit 2; export LEAN_PATH="$PWD"; bad=0
for f in CovCode $(for t in K15_3 K17_3 K17_4 K18_4 K20_6 K21_4 K22_7; do echo $t ${t}_RED_del ${t}_RED_r; done); do
  "$L" -o $f.olean $f.lean > $f.out 2>&1; rc=$?
  echo "RESULT $f.lean rc=$rc errors=$(grep -c error $f.out) $(grep -o 'axioms: \[.*\]' $f.out | sort -u | tr '\n' ' ')"
  case $f in *RED*) [ $rc -ne 0 ] || bad=1;; *) [ $rc -eq 0 ] || bad=1;; esac
done
[ $bad -eq 0 ] && echo "ALL AS EXPECTED" || { echo "UNEXPECTED RESULT"; exit 1; }
