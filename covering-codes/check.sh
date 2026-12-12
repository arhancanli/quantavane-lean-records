#!/bin/sh
# Re-check the covering-code proofs with core Lean 4 v4.35.0 (no Mathlib).
# Usage: ./check.sh /path/to/lean   (e.g. ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean)
# Expect: CovCode, CovSplit, CovADS, CovNSplit, the nineteen codes and the normality proofs K22_7NS, K25_7NS, K28_8NS build (K22_4S: split proof over the last 5 coordinates, files data, c0-c7, split) (rc=0, axioms [propext, Classical.choice, Quot.sound]); every RED file fails (rc=1).
L=${1:?path to lean}; cd "$(dirname "$0")/lean" || exit 2; export LEAN_PATH="$PWD"; bad=0
LIBS="CovCode CovSplit CovADS"
for f in $LIBS $(for t in K15_3 K17_3 K17_4 K18_4 K20_6 K21_4 K22_7 K26_5A K28_6A; do echo $t ${t}_RED_del ${t}_RED_r; done) \
  K22_4S_data K22_4S_c0 K22_4S_c1 K22_4S_c2 K22_4S_c3 K22_4S_c4 K22_4S_c5 K22_4S_c6 K22_4S_c7 K22_4S_split K22_4S_RED_del K22_4S_RED_r; do
  "$L" -o $f.olean $f.lean > $f.out 2>&1; rc=$?
  echo "RESULT $f.lean rc=$rc errors=$(grep -c error $f.out) $(grep -o 'axioms: \[.*\]' $f.out | sort -u | tr '\n' ' ')"
  case $f in *RED*) [ $rc -ne 0 ] || bad=1;; *) [ $rc -eq 0 ] || bad=1;; esac
done
for f in CovNSplit K16_3 K16_3_RED_del K16_3_RED_r K22_7NS_D K22_7NS_c0 K22_7NS_c1 K22_7NS_c2 K22_7NS_c3 K22_7NS K22_7NS_RED_del K22_7NS_RED_r K24_8A K24_8A_RED_r K26_9A K26_9A_RED_r K28_10A K28_10A_RED_r K25_7NS_D K25_7NS_c0 K25_7NS_c1 K25_7NS_c2 K25_7NS_c3 K25_7NS_c4 K25_7NS_c5 K25_7NS_c6 K25_7NS_c7 K25_7NS K25_7NS_RED_del K25_7NS_RED_r K27_8A K27_8A_RED_r K29_9A K29_9A_RED_r K31_10A K31_10A_RED_r K28_8NS_D K28_8NS_c0 K28_8NS_c1 K28_8NS_c2 K28_8NS_c3 K28_8NS_c4 K28_8NS_c5 K28_8NS_c6 K28_8NS_c7 K28_8NS_c8 K28_8NS_c9 K28_8NS_c10 K28_8NS_c11 K28_8NS_c12 K28_8NS_c13 K28_8NS_c14 K28_8NS_c15 K28_8NS K28_8NS_RED_del K28_8NS_RED_r K30_9A K30_9A_RED_r K32_10A K32_10A_RED_r; do
  "$L" -o $f.olean $f.lean > $f.out 2>&1; rc=$?
  echo "RESULT $f.lean rc=$rc errors=$(grep -c error $f.out) $(grep -o 'axioms: \[.*\]' $f.out | sort -u | tr '\n' ' ')"
  case $f in *RED*) [ $rc -ne 0 ] || bad=1;; *) [ $rc -eq 0 ] || bad=1;; esac
done
for f in CovADSNodup K26_5B K26_5B_RED_del K26_5B_RED_r K16_3E K16_3E_RED_del K16_3E_RED_r K16_3D K16_3D_RED_del K16_3D_RED_r K16_3C K16_3C_RED_del K16_3C_RED_r K16_3B K16_3B_RED_del K16_3B_RED_r ADSNodup_K24_8A ADSNodup_K26_5A ADSNodup_K26_9A ADSNodup_K27_8A ADSNodup_K28_10A ADSNodup_K28_6A ADSNodup_K29_9A ADSNodup_K31_10A ADSNodup_RED ADSNodup_K26_5B ADSNodup_K26_5B_RED; do
  "$L" -o $f.olean $f.lean > $f.out 2>&1; rc=$?
  echo "RESULT $f.lean rc=$rc errors=$(grep -c error $f.out) $(grep -o 'axioms: \[.*\]' $f.out | sort -u | tr '\n' ' ')"
  case $f in *RED*) [ $rc -ne 0 ] || bad=1;; *) [ $rc -eq 0 ] || bad=1;; esac
done
[ $bad -eq 0 ] && echo "ALL AS EXPECTED" || { echo "UNEXPECTED RESULT"; exit 1; }
