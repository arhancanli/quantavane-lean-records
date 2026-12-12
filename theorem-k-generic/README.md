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

## Concrete fields and the CPHF (step 2, 12 Dec 2026, 15:40 +0400)

`TKGF.lean` builds GF(16) = GF(4)[t]/(t^2 + t + w) and GF(64) = GF(4)[b]/(b^3 - w) as `Lean.Grind.Field` instances
of characteristic 2 (polynomial basis over GF(4); the ring laws come from a generic quadratic or cubic extension
proved by `grind`; the inverse is x^(q-2), checked on all q elements by `decide`). One `decide` each shows a
non-cube: c16 = w in GF(16) and b in GF(64). Then:

- `TKGF.theoremK_q16`, `TKGF.theoremK_q64`: Theorem K over GF(16) and GF(64), taken directly from `TKG.theoremK`.
- `TKGF.field_q16`, `TKGF.field_q64`: GF(16)[b]/(b^3 - w) = GF(4096) and GF(64)[b]/(b^3 - b) = GF(2^18) are fields.
- `TKGF.IsCPHF3 n k A`: an n x k array with entries in F^3 such that any three distinct columns have a row whose three
  entries have nonzero determinant (are linearly independent over F). This is the definition of a CPHF(n; k, |F|, 3).
- `TKGF.cphf_of_reps`: for any char-2 field F, any non-cube c and any N points x_i of K = F[b]/(b^3 - c) that are
  pairwise independent, with inverses, the 3 x 2N Theorem K array (rows x, x^-1 or b x^-1, x or b x) is a
  CPHF(3; 2N, |F|, 3). With all N = q^2 + q + 1 points of PG(2, q) this gives CPHF(3; 2(q^2+q+1), q, 3).
- `TKGF.cphf_q4`: the explicit 3 x 42 array over GF(4) (the 21 points g^k of PG(2,4), g = 1 + b^2 in GF(64)) is a
  CPHF(3; 42, 4, 3).
- `TKGF16C.cphf_q16` (`TKGF16C.lean`): the explicit 3 x 546 array over GF(16) (the 273 points g^k of PG(2,16) in
  GF(4096)) is a CPHF(3; 546, 16, 3). Pairwise independence of all 37,128 point pairs is one kernel `decide` of a
  list checker (`pairsB`), proved sound in `TKGF.pairsB_sound`.
- `TKGF.cphf_q16_of_reps`, `TKGF.cphf_q64_of_reps`: the same for q = 16 and q = 64 from any listing of the points
  (q = 64 has 4,161 points and 8.7 million pairs).
- `TKGF64C.cphf_q64` (`TKGF64C.lean`, added 12 Dec 2026 15:5x +0400): the explicit 3 x 8,322 array over GF(64) is a
  CPHF(3; 8322, 64, 3). The 4,161 points of PG(2,64) are given by a formula in normal form over GF(64) inside
  GF(2^18) = GF(64)[b]/(b^3 - b): index i < 4096 gives (1, e(i/64), e(i%64)), 4096 <= i < 4160 gives (0, 1, e(i-4096)),
  i = 4160 gives (0, 0, 1), with e : 0..63 -> GF(64) read from base-4 digits. Pairwise independence is PROVED for any
  field (lemmas `L11`-`L23`: two distinct normal-form vectors are independent) plus injectivity of e (one `decide`
  over 64 x 64), so the 8.7 million pairs are never enumerated. The 4,161 inverses are an explicit list of naturals
  (base-4 digits of the GF(2^18) element), checked in one linear kernel pass (`invOK`, proved sound in `invOK_sound`).

Reds (all must fail): `red/TKGFRedCube.lean` uses c16 = 1, a cube (3 errors, at the non-cube `decide`);
`red/TKGFRedRep.lean` repeats a point of PG(2,4) (1 error, at the pair check); `red/TKGF16CRedRep.lean` repeats a
point of PG(2,16) (1 error, at `pairs16`); `red/TKGF64CRedInv.lean` alters inverse entry 3000 (1 error, at `hinvOK`);
`red/TKGF64CRedDup.lean` sends base-4 digit 3 to w, so e is not injective (2 errors, at `e64_inj` and `hinvOK`).

    RESULT TKGF rc=0 errors=0  theoremK_q16, field_q16, theoremK_q64, field_q64, cphf_of_reps, cphf_q4:
           each depends on axioms: [propext, Classical.choice, Quot.sound]   (about 7 s, 0.5 GB)
    RESULT TKGF16C rc=0 errors=0 'TKGF16C.cphf_q16' depends on axioms: [propext, Classical.choice, Quot.sound]
           (39 s, peak 4.8 GB)
    RESULT TKGFRedCube rc=1 errors=3   RESULT TKGFRedRep rc=1 errors=1   RESULT TKGF16CRedRep rc=1 errors=1
    RESULT TKGF64C rc=0 errors=0 peakMB=4731 sec=60 'TKGF64C.cphf_q64' depends on axioms: [propext, Classical.choice, Quot.sound]
    RESULT TKGF64CRedInv rc=1 errors=1   RESULT TKGF64CRedDup rc=1 errors=2      (log RESULTS_20261212c.log, 15:54-15:57)

Built on 12 Dec 2026, 15:38-15:40 +0400 from this folder with `check.sh` (log `RESULTS_20261212b.log`). The point
lists come from `fields/gen_reps.py` `fields/gen_q16.py` and `fields/gen_q64.py` (which also checks 20,000 random column triples of the
q = 64 array: 0 bad), an independent Python model of the same fields that
also checks the inverses, the non-cubes and pairwise independence before the Lean files are written (regenerating
gives byte-identical files).

What is still open: the general fact "GF(4^s) exists and has a non-cube" for every s needs Mathlib (GaloisField,
cyclic unit group) and is not formalized here; the Theorem K arrays for q = 256 and beyond are covered by
`cphf_of_reps` only once a field instance for GF(256) is built (the normal-form route above makes the pair check free).
