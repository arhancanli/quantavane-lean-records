#!/bin/zsh
# D3 step 55: build lean/QVLocal.lean (local-rule template with boundary rows) and/or lean/instl/<A>.lean (+ _RED).
# Run under ONE lean_slot. usage: run_loc.sh QVLocal A123 A123_RED ...   RESULT lines as run_v.sh.
# pass = library rc=0 sorry=0; instance rc=0 with axioms [propext, Classical.choice, Quot.sound] only; RED rc=1.
H=${0:A:h}; L=$H/lean; cd ~/quantavane-lean-contrib; export PATH=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH
LP="$(lake env printenv LEAN_PATH):$HOME/quantavane-hq/research/lean-oeis/build:$L"
cd $L
names=("$@")
echo "START $(date '+%F %T %z')"
for f in $names; do
  if [[ $f == QVLocal ]]; then src=$L/QVLocal.lean; out=$L/QVLocal.olean; log=$L/QVLocal.out; else src=$L/${VDIR:-instl}/$f.lean; out=$L/${VDIR:-instl}/$f.olean; log=$L/${VDIR:-instl}/$f.out; fi
  s=$(date +%s); LEAN_PATH=$LP perl -e 'alarm 2400; exec @ARGV' /usr/bin/time -l lean -o $out $src > $log 2>&1; rc=$?
  ax=$(grep -o "depends on axioms: \[.*\]" $log | tr -d ' ' | sort -u | tr '\n' ' ')
  echo "RESULT $f rc=$rc errors=$(grep -c 'error' $log) sorry=$(grep -c sorry $log) secs=$(( $(date +%s)-s )) peakMB=$(( $(grep 'maximum resident' $log | awk '{print $1}')/1048576 )) axioms=${ax:-none}"
  [[ $f == QVLocal && $rc != 0 ]] && { echo "LIBRARY FAILED, stop"; break; }
done
echo "END $(date '+%F %T %z')"
