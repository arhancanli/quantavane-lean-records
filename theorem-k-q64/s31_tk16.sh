#!/bin/zsh
# D3 step 31: Theorem K q=16 build stages under ONE lean_slot. usage: s31_tk16.sh <NS: TK16|TK16R> <file stem...>  (Defs P0 ... Main)
# Each file compiled with lean -o into build/<NS>/<stem>.olean (LEAN_PATH=build); stops at the first failure or 440 s budget.
L=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
cd ~/quantavane-hq/research/family-theorems/A_covering_arrays/three_row/lean_tk/split
NS=$1; shift; mkdir -p build/$NS; T0=$(date +%s); echo "START $NS $(date)"
for s in "$@"; do
  [ -e build/$NS/$s.olean ] && { echo "SKIP $s (olean exists)"; continue; }
  LEFT=$(( ${BUDGET:-440} - ($(date +%s) - T0) )); [ $LEFT -lt ${MINLEFT:-20} ] && { echo "BUDGET stop before $s"; break; }
  S=$(date +%s)
  LEAN_PATH=build perl -e "alarm $LEFT; exec @ARGV" /usr/bin/time -l $L --root=. -o build/$NS/$s.olean $NS/$s.lean > build/$NS/$s.out 2> build/$NS/$s.time
  rc=$?; m=$(grep 'maximum resident' build/$NS/$s.time | awk '{print $1}'); pk=$(( ${m:-0} / 1048576 ))
  [ -z "$m" ] && { echo "RESULT $NS/$s ALARM (no time record; olean removed)"; rm -f build/$NS/$s.olean; break; }
  echo "RESULT $NS/$s rc=$rc errors=$(grep -c 'error' build/$NS/$s.out) peakMB=$pk sec=$(( $(date +%s) - S )) $(grep 'axioms' build/$NS/$s.out | cut -c1-120)"
  [ $rc -ne 0 ] && { rm -f build/$NS/$s.olean; break; }
done
echo "END $(date)"
