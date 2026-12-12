#!/bin/zsh
# Build the D(C_6^13) >= 67 chain with Lean 4 v4.35.0 and Mathlib (commit 56a005855ea17e0b0958f73ec801ae140b0a1679).
# Usage: MATHLIB_LP=<colon-separated build/lib/lean dirs of Mathlib and its packages> ./build.sh
# Greens: C6Glue C6V C6T C6Hom C6Main (rc=0, axioms printed). Reds: C6Main_red2 (strong), C6Main_red (weak); both must fail (rc=1).
L=${LEAN:-~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
cd ${0:A:h}; mkdir -p build
for s in C6Glue C6V C6T C6Hom C6Main C6Main_red2 C6Main_red; do
  S=$(date +%s); O=""; [[ $s != *_red* ]] && O="-o build/$s.olean"
  LEAN_PATH=$MATHLIB_LP:build /usr/bin/time -l $L ${=O} $s.lean > build/$s.out 2> build/$s.time
  rc=$?; m=$(grep 'maximum resident' build/$s.time | awk '{print $1}')
  e=$(grep -c ': error' build/$s.out); ax=$(grep -o "depends on axioms: \[[^]]*\]" build/$s.out | sort -u | tr '\n' ' ')
  echo "RESULT $s rc=$rc errors=$e peakMB=$(( ${m:-0} / 1048576 )) sec=$(( $(date +%s) - S )) $ax"
done
