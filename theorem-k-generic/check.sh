#!/bin/zsh
# Rebuild Theorem K (generic) with Lean 4 v4.35.0 (core only, no Mathlib). Expect: TKGen, TKG4 rc=0 with axioms
# [propext, Classical.choice, Quot.sound]; both reds rc=1.
L=${LEAN:-lean}; cd "${0:a:h}"; mkdir -p build out
for t in "TKGen TKGen.lean build/TKGen.olean" "TKG4 TKG4.lean -" "RedChar red/TKGenRedChar.lean -" "RedCube red/TKGenRedCube.lean -"; do
  set -- ${=t}
  if [ "$3" = "-" ]; then LEAN_PATH=build $L --root=. $2 > out/$1.out 2>&1; else LEAN_PATH=build $L --root=. -o $3 $2 > out/$1.out 2>&1; fi
  echo "RESULT $1 rc=$? errors=$(grep -c error out/$1.out) $(grep axioms out/$1.out | tr '\n' ' ')"
done
