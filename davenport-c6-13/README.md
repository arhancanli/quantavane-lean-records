# D(C_6^13) >= 67, checked in Lean

This folder checks in Lean 4 (v4.35.0, with Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679) that the
group C_6^13 has a sequence of 66 terms with no nonempty zero-sum subsequence. So its Davenport constant satisfies
D(C_6^13) >= 67 = 5*13 + 2, one more than the value 5r + 1 of the van Emde Boas-Kruyswijk conjecture.

Context. Gao, Geroldinger, Wang and Zeng (arXiv 2611.24775, November 2026) disproved that conjecture and showed
D(C_6^r) >= 5r + floor(r/23) + 1, so D(C_6^r) > 5r + 1 for r >= 23. The 66-term sequence here (found 19 November 2026,
checked then by two independent programs and an independent reviewer) gives D(C_6^r) > 5r + 1 for every r >= 13, and
D(C_6^r) >= 5r + floor(r/13) + 1 for every r, by direct sums with copies of it and with basis terms. Those two
consequences are standard direct-sum arguments; only the r = 13 statement below is in Lean.

## What is proved

    theorem C6Main.d_C6_13 : ∃ s : Fin 66 → (Fin 13 → ZMod 6), C6Glue.ZSF s

where `C6Glue.ZSF s` means: for every nonempty finite set I of indices, the sum of s i over I is not 0.

Axioms: [propext, Classical.choice, Quot.sound]. No `sorry`, no `native_decide`.

The proof follows the construction, so every kernel computation stays below 8,000 group elements (one direct check
over all 6^13 = 1.3e10 sums is far beyond the kernel):

- `C6Glue.lean`: the gluing lemma. If S1 over G1 and S2 over G2 are zero-sum free, h1 = S1(none) has order 3,
  h2 = S2(none) is nonzero, and the kernel of a homomorphism phi : G1 x G2 -> K is {j (h1, -h2) : j < 3}, then the
  family phi(S1 minus h1, 0), phi(0, S2 minus h2) is zero-sum free.
- `C6V.lean`: a 20-term sequence V over C_2^3 x C_3^5 is zero-sum free (a subset-sum check over a 1,944-bit set, with
  a soundness lemma, run by `decide +kernel`); V 14 and V 17 have order 3.
- `C6T.lean`: a 25-term sequence over C_6^5 is zero-sum free (the same check over 7,776 elements); its term 0 has
  order 3.
- `C6Hom.lean`: the two gluing maps (into C_2^8 x C_3^9, then into C_2^13 x C_3^13) and their kernels.
- `C6Main.lean`: glue V and the 25-term sequence (19 + 24 = 43 terms), glue the result with a second copy
  (42 + 24 = 66 terms), map C_2^13 x C_3^13 -> C_6^13 coordinatewise by (b, t) -> 3b + 4t (trivial kernel), and
  reindex to Fin 66.

The Lean statement is existential; it does not refer to the certificate file. `certs/c6_13_len66.txt` is the same
66-term sequence written out (one term per line, 13 coordinates in 0..5; `c6_13_len66.json` labels the terms); it
was checked separately by two programs (a full subset-sum computation over C_6^13 and a meet-in-the-middle check).

## Red controls (planted false statements that must fail)

- `C6Main_red2.lean` (strong): changes ONE term of the 66-term family. The generator V 3 is replaced by -(V 0), the
  whole C6Main chain is run on the changed sequence, and the file claims the changed 66-term family is zero-sum
  free. That is false: the file also states, and must accept, `witness_V` (V' 0 + V' 3 = 0) and `witness_66` (the
  images of V' 0 and V' 3 in the 66-term family sum to 0 in C_6^13). The claim must fail at the decision step that
  finds the zero sum, `V'_check`. Status 12 December 2026: FAILS as it should. RESULT 20:45:09 +04: rc = 1. The first error is at line 27,
  `V'_check` (the kernel rejects `decide` because the check finds the zero sum); `d_red` then depends on `sorryAx`.
  A second, unrelated error at line 75 is a code-generation message (a definition that needs `noncomputable`), not a
  proof step. `witness_V` and `witness_66` are accepted. RESULT line in `RESULTS_20261212.log`.
- `C6Main_red.lean` (weak): claims the glued index type has 67 elements; fails (rc = 1).

## Build

`RESULTS_20261212.log` has the RESULT line of our run for each file, verbatim. To re-run:

    MATHLIB_LP=<the build/lib/lean folders of Mathlib and its packages, colon-separated> ./build.sh

The greens print their axioms; the reds must end with rc = 1. Some files need up to 7.7 GB of memory.
