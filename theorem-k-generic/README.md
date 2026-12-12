# Theorem K, one Lean proof for every field of characteristic 2

`TKGen.lean` proves Theorem K once, with no per-q data. F is any field of characteristic 2 (`Lean.Grind.Field`,
`IsCharP F 2`) and c is any element of F with no cube root. Let K = F[b]/(b^3 - c). The 3-row array has
2|PG(2,F)| columns,

    B_x = (x, x^-1, x)    and    E_x = (x, b x^-1, b x)    (x a nonzero element of K, up to F-scalars).

- `TKG.theoremK`: any three distinct columns have a row whose three entries are F-linearly independent (det != 0).
- `TKG.field_of_noncube`: every nonzero element of K has an inverse, so every point of PG(2,F) gives both columns.

For F = GF(q) with q = 4^s, a non-cube exists (3 divides q - 1). The array is then a CPHF(3; 2(q^2+q+1), q, 3), so
CAN(3, k, q) <= 3q^3 - 2 for every k <= 2(q^2+q+1). The proof is the paper proof written as polynomial identities in
characteristic 2: Lemma 1 (the inverses of three collinear points are independent; the only place the non-cube is
used), Lemma 2 (the nucleus: for distinct points p, q of span(1, b), the elements p^-1, q^-1, b are independent),
and four cases (BBB, EEE, BBE, BEE, plus their permutations). There are no tables and no pair certificates.

`TKG4.lean` is the q = 4 corollary. GF(4) is a `Lean.Grind.Field` of characteristic 2 (table proofs by `cases`),
w is a non-cube, and `TKG4.theoremK_q4` and `TKG4.field_q4` follow from the generic theorems. This shows the
hypotheses can be met.

Reds (both must fail): `red/TKGenRedChar.lean` drops characteristic 2 (11 errors). `red/TKGenRedCube.lean` changes
the non-cube hypothesis to "c + 1 is a non-cube" (3 errors).

    RESULT TKGen rc=0 errors=0 peakMB=559 sec=3 'TKG.theoremK' depends on axioms: [propext, Classical.choice, Quot.sound]
      'TKG.theoremK_field' ... [propext, Classical.choice, Quot.sound] 'TKG.field_of_noncube' ... [propext, Classical.choice, Quot.sound]
    RESULT TKG4 rc=0 errors=0 peakMB=423 sec=0 'TKG4.theoremK_q4' / 'TKG4.field_q4' depend on axioms: [propext, Classical.choice, Quot.sound]
    RESULT RedChar rc=1 errors=11
    RESULT RedCube rc=1 errors=3

These were built on 12 Dec 2026, 15:18 +0400, with Lean 4 v4.35.0 (core only, no Mathlib). The full log is in
`RESULTS_20261212.log`. To re-run: `LEAN=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean ./check.sh`.

What is still needed for a given q = 4^s: a `Lean.Grind.Field` instance for GF(q) of characteristic 2, and one
`decide` showing that a chosen c is a non-cube (q cases). The general fact "GF(4^s) exists and has a non-cube"
needs Mathlib (GaloisField, cyclic unit group) and is not formalized here. The earlier per-q builds
(theorem-k-q16, theorem-k-q64) check the explicit Singer-exponent arrays by computation. This file proves the
theorem itself.
