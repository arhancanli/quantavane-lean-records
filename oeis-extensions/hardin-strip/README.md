# Hardin strip arrays: OEIS "Empirical" formulas proved in Lean 4 (12 Dec 2026)

Seven OEIS entries by R. H. Hardin count binary arrays with a fixed number of columns (or rows) and a local rule.
Their formula lines are marked "Empirical" (found from data, not proved). Here each one is proved in Lean 4 for the
array count exactly as the OEIS name defines it.

## What is proved

For each entry `<A>.lean`, `a n` is DEFINED as a `Fintype.card` of the set of arrays in the name (no recurrence or
matrix in the definition). The file proves:

* `data_match`: every listed OEIS term equals `a n` (subblock family: all listed terms; avoid family: every listed
  term from n = 2 on, because the two-row lemma starts at two rows; a(1) is not claimed);
* `formula_j`: each OEIS "Empirical: a(n) = ..." recurrence holds for every n at or above the start written in the
  theorem (the OEIS range, or a later start when the OEIS range reaches below what the lemma covers; such cases say so).

Two families, each under one general lemma proved once:

| family | names | general lemma |
|---|---|---|
| `subblock/` | (n+1) X k binary arrays with no 2 X 2 subblock determinant (trace) equal to any horizontal or vertical neighbour 2 X 2 subblock determinant (trace) | `lib/QVStrip.lean`: `card_words`, `card_eq_dot`, `rule_iff`, `strip_sound` |
| `avoid/` | n X k and k X n 0..1 arrays avoiding given 3-letter patterns horizontally and vertically | `lib/QVAvoid.lean`: `avoid_iff`, `cntT_eq` (transpose), `avoid_sound` |

The general lemmas show that the array count equals `u · M^n v` for an explicit transfer matrix `M` on pairs of row
codes. Per entry, the only computation is `decide +kernel` on the certificate check `chk` (terms, recurrence,
annihilating polynomial). No `sorry`, no native code; `#print axioms` gives only `propext, Classical.choice, Quot.sound`.

## Controls

`<family>/red/<A>_RED.lean` is the same file with the first checked term increased by 1. Each red file FAILS to build
(rc = 1, the kernel check). An entry is listed only if its main file builds with rc = 0, 0 errors, standard axioms,
and its red file fails with rc = 1. `RESULTS.log` holds the RESULT lines verbatim; `RESULTS.tsv` one row per entry.

## Rebuild

Lean toolchain v4.35.0 and any Lake project with Mathlib (for the `Mathlib.*` imports of `lib/QVStrip.lean`). With
`LEAN_PATH` = the project's `lake env` path plus an output directory `O` that is also on `LEAN_PATH`:
`lean -o O/QVOEIS/Basic.olean lib/QVOEIS/Basic.lean`, then `lib/QVStrip.lean`, `lib/QVAvoid.lean`, then each entry and
each red file (`gen/run_hc.sh`, `gen/run_av.sh` are the runners used here).

Two programs per entry before any Lean file is written (`gen/gen_hc.py`, `gen/gen_av.py`): program A builds the
transfer matrix and its minimal polynomial; program B counts the arrays by brute force straight from the name for
small sizes. Both agree with each other, with every listed OEIS term and with every recurrence.

Not claimed: width-5 subblock entries (their kernel builds stopped abnormally, 12 Dec 2026), and anything about the
OEIS terms beyond those listed.

License: CC BY 4.0.

## Added 13 Dec 2026: transposed strips and "nondecreasing" rules

* `lib/QVLocalT.lean`: many entries are stated as `K X n` arrays (K rows fixed). `cntT q t2 t3 k n` counts the
  `k X n` arrays obeying `LocRule t2 t3` with the tests read in that orientation; `cntT_eq` proves it equals the
  `n X k` count under the transposed windows, and `locT_sound` gives every claimed recurrence and every listed term.
  Family `local-transposed/` (A297315, A297339).
* Family `local-nd/` (A250461, A250576): "nondecreasing F in the i direction and nondecreasing G in the j direction";
  every consecutive pair of the rule lies in one 2 X 2 subblock, so it is a `QVLocal.LocRule` with `t3` true.
* Generator `gen/gen_loc3.py`: program A brute-forces arrays from the name (for transposed entries also in the
  original orientation), program V is the transfer count; both must equal the OEIS terms before a file is written.
  Each entry has a planted red (`red/`, first term + 1) that fails to build. RESULT lines: `RESULTS.log`.
