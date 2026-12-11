# Lean-checked records (Quantavane)

Arhan Canli (Quantavane). Licence CC BY 4.0. Three parts.

## 1. Covering designs checked in Lean 4 (`covering/`)

44 covering designs, listed in `covering/RECORDS.txt`. For each there is a Lean 4 file whose kernel check proves

    ok v k t m b blocks = true

that is: `blocks` is a list of b k-subsets of {1, ..., v} and every m-subset of {1, ..., v} meets some block in at
least t points (a C(v,k,t,m) covering; for m = t, every t-subset lies in a block). The definition of `ok` is in
`covering/cov/CovCheck.lean`, with two sanity theorems: `fano` (the Fano plane is a C(7,3,2) covering with 7 blocks)
and `fano_minus` (dropping one block makes `ok` false). File names give the parameters: `C_v_k_t_b` (m = t) or
`C_v_k_t_m_b`.

- Core Lean 4 v4.35.0 only (no Mathlib); proofs are `decide +kernel`, so the kernel itself evaluates the check; no
  `native_decide`, no `sorry`. Every passing file prints axioms within [propext, Classical.choice, Quot.sound].
- Routes: `cov/` (one file per design, 29 designs), `cov2/` and `cov3/` (the check split into chunk lemmas,
  `CovSplit.lean`; 9 and 4 designs), `cov4/` (search pruned and sharded over files `B.lean`, `S0.lean`, ... and a
  top file, `CovPrune.lean`, `CovPrune2.lean`; 2 designs).
- Red controls: in every run a planted wrong design (`*_RED`) was checked too and failed, as it must.
- `covering/RESULTS.tsv`: for every file, its sha256 and the RESULT line of our run log, verbatim.
- Record status is a comparison with the La Jolla Covering Repository, not a Lean statement: each design had fewer
  blocks than the repository's entry when we found it. 38 of them are in
  https://github.com/arhancanli/quantavane-covering-records (uploaded to the repository); the other 6
  (C_21_14_8_10_14, C_21_7_5_11_14, C_36_15_3_25, C_61_7_2_3_50, C_62_10_2_49, C_63_11_2_41) are being uploaded.

Re-check: `cd covering && ./check.sh ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` (optional second
argument: a regex to select files, e.g. `'cov/C_36_6_2_46'`). Some files need up to 3.5 GB of memory and minutes each.

## 2. Audit summary of our Lean-checked statement counts (`counts/summary.txt`)

The output of our counting script (12 December 2026), with internal paths removed: for each source of Lean-checked
statements (lab-generated sequence statements, OEIS formula statements, generated families, carrier packs,
extensions) the number of statements counted, the audit verdict (chunks passed, failed, sources matching) and the
red-control verdict (planted false statements that must be rejected). Total: 1,036,693 statements. The statement
files themselves are not in this repository (they are large and kept in our archive); this summary is our audit
record, not a public certificate. Distinctness: every counted sequence prefix hash is unique (distinct_ok=True).

## 3. Theorem K, range block s = 44, checked in Lean 4 (`theorem-k-range/`)

Theorem K (stated in https://github.com/arhancanli/quantavane-records, section "Family cells"; construction and proof
sketch in https://github.com/arhancanli/quantavane-covering-arrays, folder `three-row/`)
gives CAN(3, k, q) <= 3q^3 - 2 for q = 4^s and every k <= 2(q^2 + q + 1). Which of those cells are new depends on a
range analysis: the competing construction class I with a prime power Q needs rows_I(Q) = 2Q^3 - Q^2 - 2(Q - q)
rows, so its reach is set by q1(s), the largest prime power Q with rows_I(Q) <= N_K = 3q^3 - 2. That analysis is
certified by two programs for s <= 48. This folder checks one block of it in Lean 4.

`CertB_s44.lean` proves, with q = 4^44, Q1 = 354271898599251494308760773 and Q2 = 354271898599251494308760869,

    theorem block_s44 : Nat.Prime Q1 ∧ Nat.Prime Q2 ∧ 4^44 ≤ Q1 ∧ rows_I(Q1) ≤ 3(4^44)^3 - 2 ∧
      3(4^44)^3 - 2 < rows_I(Q2) ∧ ∀ n, Q1 < n → n < Q2 → ¬ IsPrimePow n

(written out with the numbers in the file). Primality is by Pratt certificates through Mathlib's
`lucas_primality`; each of the 95 numbers between Q1 and Q2 is shown not a prime power by a coprime split n = a b.

- What this gives: Q2 is the next prime power after Q1, and rows_I(Q2) > N_K, so (with rows_I increasing in Q,
  which is elementary and not in the Lean file) Q1 = q1(44), and the class I reach at s = 44 is q1^2 + q1 + 1.
- What is NOT in Lean: Theorem K itself (the covering perfect hash family and Sherwood-Martirosyan-Colbourn), the
  comparison with the other construction classes, the facts about the published literature that the range
  analysis rests on, the count of cells, and the blocks for s other than 44. s = 44 is outside the declared range
  of quantavane-records; this file is the first Lean-checked piece of the range analysis, not a new count.
- Lean 4 v4.35.0 with Mathlib (tag v4.35.0, rev 56a005855ea17e0b0958f73ec801ae140b0a1679); no `sorry`, no
  `native_decide`; `#print axioms` gives [propext, Classical.choice, Quot.sound]. Our run: 1,830 s on one core.
- Red control: `CertB_s44_RED.lean` is the same file with Q2 replaced by Q2 + 1 (not prime); it fails, with errors
  only at lines 2486 and 2488 of the planted block.
- `RESULTS.tsv`: sha256 and the RESULT line of our run for both files, verbatim. `cert_B_s44.txt`: the s = 44 block
  of the range certificate. `gen_certB_lean.py` (Python 3, standard library) reads only its S and Q1/Q2 lines,
  recomputes the Pratt trees and splits itself, and regenerates both Lean files byte for byte.
- Re-check: `theorem-k-range/check.sh /path/to/a/Mathlib-v4.35.0-project` (about 30 minutes and a few GB of memory).

## Cite

See `CITATION.cff`. Corrections welcome: arhan@quantavane.com.
