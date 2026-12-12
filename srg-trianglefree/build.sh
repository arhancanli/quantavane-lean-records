#!/bin/zsh
# D3 step 36: build SRG/Common, then the graph files (greens + RED RHS) with lean -o; RESULT line per file.
L=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
cd ~/quantavane-hq/research/lean-records/srg; mkdir -p build/SRG; echo "START srg $(date)"
for s in "$@"; do
  S=$(date +%s)
  LEAN_PATH=build perl -e "alarm 900; exec @ARGV" /usr/bin/time -l $L --root=. -o build/SRG/$s.olean SRG/$s.lean > build/$s.out 2> build/$s.time
  rc=$?; m=$(grep 'maximum resident' build/$s.time | awk '{print $1}'); pk=$(( ${m:-0} / 1048576 ))
  e=$(grep -c 'error' build/$s.out); ax=$(grep -o "depends on axioms: \[[^]]*\]" build/$s.out | sort -u | tr '\n' ' ')
  echo "RESULT SRG/$s rc=$rc errors=$e peakMB=$pk sec=$(( $(date +%s) - S )) $ax"
  [ $rc -ne 0 ] && [ $s = Common ] && break
done
echo "END srg $(date)"
