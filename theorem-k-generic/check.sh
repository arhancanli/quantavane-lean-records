#!/bin/zsh
# Rebuild Theorem K (generic + concrete fields) with Lean 4 v4.35.0 (core only, no Mathlib).
# Expect: TKGen, TKG4, TKGF, TKGF16C, TKGF64C rc=0 with axioms [propext, Classical.choice, Quot.sound]; all six reds rc=1.
# TKGF16C peaks at about 4.8 GB (kernel decide over the 37,128 point pairs of PG(2,16)).
# TKGF64C (CPHF(3; 8322, 64, 3)) peaks at about 5.0 GB, 42 s; its two reds must fail (hinvOK; e64_inj and hinvOK).
L=${LEAN:-lean}; cd "${0:a:h}"; mkdir -p build out
for t in "TKGen TKGen.lean build/TKGen.olean" "TKG4 TKG4.lean build/TKG4.olean" "RedChar red/TKGenRedChar.lean -" \
         "RedCube red/TKGenRedCube.lean -" "TKGF TKGF.lean build/TKGF.olean" "TKGFRedCube red/TKGFRedCube.lean -" \
         "TKGFRedRep red/TKGFRedRep.lean -" "TKGF16C TKGF16C.lean -" "TKGF16CRedRep red/TKGF16CRedRep.lean -" \
         "TKGF64C TKGF64C.lean -" "TKGF64CRedInv red/TKGF64CRedInv.lean -" "TKGF64CRedDup red/TKGF64CRedDup.lean -"; do
  set -- ${=t}
  if [ "$3" = "-" ]; then LEAN_PATH=build $L --root=. $2 > out/$1.out 2>&1; else LEAN_PATH=build $L --root=. -o $3 $2 > out/$1.out 2>&1; fi
  echo "RESULT $1 rc=$? errors=$(grep -c error out/$1.out) $(grep axioms out/$1.out | tr '\n' ' ')"
done
