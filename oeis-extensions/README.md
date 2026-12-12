# OEIS b-file extensions, kernel-checked in Lean 4

Family RX: OEIS entries whose name is "Expansion of p(x)/q(x)" (a rational generating function) and that had no b-file
when we read them (local clone of oeis/oeisdata). For each entry we give 1000 terms a(n) computed from the name,
and a Lean 4 file that checks them against the name. Nothing here has been submitted to the OEIS.

## What each Lean file proves
`rx/lean/RX_<A>.lean` (Lean 4.35.0 core, no imports, `decide +kernel`, no `native_decide`):
* `num_<A>`, `den_<A>`: the numerator and denominator polynomials, transcribed literally from the OEIS name as expression trees; Lean expands them itself.
* `den(0) != 0`, and `den * C = num` modulo x^M, where `C` is the list of coefficients 0..M-1 (the new terms);
* the OEIS DATA terms equal a window of `C` (so the offset and the published terms agree).
`#print axioms` must show only `[propext, Classical.choice, Quot.sound]`.

## Red controls
`rx/red/RX_<A>.lean` is the same file with the last term increased by 1. It must FAIL to build (rc = 1).

## Counting rule
An entry counts iff its main file builds with rc = 0, 0 errors, standard axioms only, and its red file fails with rc = 1.
`rx/RESULTS.tsv` has one row per counted entry (range of n, number of terms, main rc/errors/axioms/seconds/peak MB,
red rc/errors). `rx/bfiles/b<number>.txt` is the b-file text (`n a(n)` per line).

## Rebuild
    for f in rx/lean/*.lean rx/red/*.lean; do lean "$f"; echo "$f rc=$?"; done
or `python3 rx/run_lean.py rx <log.jsonl> <seconds>` (expects rx/main and rx/red) and `python3 rx/count_rx.py <log.jsonl> out.txt`.
Two separate programs computed the terms (rx/progA.py: own parser and long division; rx/progB.py: sympy) and agreed on
every entry; rx/gen_lean.py writes the Lean files. The Lean build is the check that counts.

## Licence and attribution
The sequences, their names and DATA come from The On-Line Encyclopedia of Integer Sequences (OEIS), https://oeis.org/,
published under the Creative Commons Attribution Share-Alike 4.0 licence (CC BY-SA 4.0; see
https://oeis.org/wiki/The_OEIS_End-User_License_Agreement, read 12 Dec 2026). Each b-file links its sequence page
(https://oeis.org/A______). This folder (terms, b-files, Lean files) is therefore shared under CC BY-SA 4.0.
