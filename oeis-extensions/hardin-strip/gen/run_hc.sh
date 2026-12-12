#!/bin/zsh
# D3 step 51: build the general strip lemma lean/QVStrip.lean, then instances lean/inst/<A>.lean and reds <A>_RED.lean.
# Run under ONE lean_slot. usage: run_hc.sh [names...]  (QVStrip = the library; default: library + k<=5 instances + reds)
# RESULT lines; pass = library rc=0 sorry=0, instance rc=0 with axioms [propext, Classical.choice, Quot.sound] only,
# RED rc=1 (the kernel check fails on data[0]+1).
H=${0:A:h}; L=$H/lean; cd ~/quantavane-lean-contrib; export PATH=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH
LP="$(lake env printenv LEAN_PATH):$HOME/quantavane-hq/research/lean-oeis/build:$L"
cd $L  # s52: lean needs the input file inside the root dir (= cwd); s51 RESULT rc=1 in 0 s was this path error
names=("$@"); (( $#names )) || names=(QVStrip A185459 A185459_RED A185761 A185761_RED A185460 A185460_RED A185762 A185762_RED A185461 A185461_RED A185763 A185763_RED A185764 A185764_RED A185462 A185462_RED)
echo "START $(date '+%F %T %z')"
for f in $names; do
  if [[ $f == QVStrip ]]; then src=$L/QVStrip.lean; out=$L/QVStrip.olean; log=$L/QVStrip.out; else src=$L/inst/$f.lean; out=$L/inst/$f.olean; log=$L/inst/$f.out; fi
  s=$(date +%s); LEAN_PATH=$LP perl -e 'alarm 2400; exec @ARGV' /usr/bin/time -l lean -o $out $src > $log 2>&1; rc=$?
  ax=$(grep -o "depends on axioms: \[.*\]" $log | tr -d ' ' | sort -u | tr '\n' ' ')
  echo "RESULT $f rc=$rc errors=$(grep -c 'error' $log) sorry=$(grep -c sorry $log) secs=$(( $(date +%s)-s )) peakMB=$(( $(grep 'maximum resident' $log | awk '{print $1}')/1048576 )) axioms=${ax:-none}"
  [[ $f == QVStrip && $rc != 0 ]] && { echo "LIBRARY FAILED, stop"; break; }
done
echo "END $(date '+%F %T %z')"
