#!/bin/zsh
# Re-check every covering file with core Lean 4 v4.35.0 (no Mathlib). usage: ./check.sh [path/to/lean] [regex filter]
# Prints one RESULT line per file. Passing files: rc=0 errors=0 and axioms within [propext, Classical.choice, Quot.sound].
# Files ending in _RED are planted wrong designs and must FAIL (rc != 0).
L=${1:-lean}; F=${2:-.}; H=${0:A:h}; O=$H/build; mkdir -p $O
one() { local f=$1 lp=$2 od=$3; LEAN_PATH=$lp $L -o $od/${f:t:r}.olean $f > $od/${f:t:r}.out 2>&1; local rc=$?
  echo "RESULT ${f#$H/} rc=$rc errors=$(grep -c 'error' $od/${f:t:r}.out) axioms=$(grep -o 'depends on axioms: \[.*\]' $od/${f:t:r}.out | tail -1 | tr -d ' ')"; }
one $H/cov/CovCheck.lean $O $O; one $H/cov2/CovSplit.lean $O $O; one $H/cov4/CovPrune.lean $O $O; one $H/cov4/CovPrune2.lean $O $O
for f in $H/cov/C_*.lean $H/cov2/C_*.lean $H/cov3/C_*.lean; do [[ ${f#$H/} =~ $F ]] && one $f $O $O; done
for d in $H/cov4/C_*(/); do [[ ${d#$H/} =~ $F ]] || continue; mkdir -p $O/${d:t}
  one $d/B.lean $O:$O/${d:t} $O/${d:t}; for s in $d/S*.lean; do one $s $O:$O/${d:t} $O/${d:t}; done; one $d/${d:t}.lean $O:$O/${d:t} $O/${d:t}; done
