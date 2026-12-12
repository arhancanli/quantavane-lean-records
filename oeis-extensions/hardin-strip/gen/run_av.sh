#!/bin/zsh
# D3 step 53: run_av.sh QVAvoid <A...> <A_RED...>: library lean/QVAvoid.lean, instances lean/inst_av/. Same pass rule as run_hc.sh.
# Run under ONE lean_slot. usage: run_hc.sh [names...]  (QVStrip = the library; default: library + k<=5 instances + reds)
# RESULT lines; pass = library rc=0 sorry=0, instance rc=0 with axioms [propext, Classical.choice, Quot.sound] only,
# RED rc=1 (the kernel check fails on data[0]+1).
H=${0:A:h}; L=$H/lean; cd ~/quantavane-lean-contrib; export PATH=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH
LP="$(lake env printenv LEAN_PATH):$HOME/quantavane-hq/research/lean-oeis/build:$L"
cd $L  # s52: lean needs the input file inside the root dir (= cwd); s51 RESULT rc=1 in 0 s was this path error
names=("$@")
echo "START $(date '+%F %T %z')"
for f in $names; do
  if [[ $f == QVAvoid ]]; then src=$L/QVAvoid.lean; out=$L/QVAvoid.olean; log=$L/QVAvoid.out; else src=$L/inst_av/$f.lean; out=$L/inst_av/$f.olean; log=$L/inst_av/$f.out; fi
  s=$(date +%s); LEAN_PATH=$LP perl -e 'alarm 2400; exec @ARGV' /usr/bin/time -l lean -o $out $src > $log 2>&1; rc=$?
  ax=$(grep -o "depends on axioms: \[.*\]" $log | tr -d ' ' | sort -u | tr '\n' ' ')
  echo "RESULT $f rc=$rc errors=$(grep -c 'error' $log) sorry=$(grep -c sorry $log) secs=$(( $(date +%s)-s )) peakMB=$(( $(grep 'maximum resident' $log | awk '{print $1}')/1048576 )) axioms=${ax:-none}"
  [[ $f == QVAvoid && $rc != 0 ]] && { echo "LIBRARY FAILED, stop"; break; }
done
echo "END $(date '+%F %T %z')"
