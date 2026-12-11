# Lean-checked records (Quantavane)

Arhan Canli (Quantavane). Licence CC BY 4.0. Two parts.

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

## Cite

See `CITATION.cff`. Corrections welcome: arhan@quantavane.com.
