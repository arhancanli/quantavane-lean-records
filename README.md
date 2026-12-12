# Lean-checked records (Quantavane)

Arhan Canli (Quantavane). Licence CC BY 4.0. Parts listed below.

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

### Blocks s = 45, 46, 47, 48 (added 12 December 2026)

The same theorem `block_s<s>`, generated by the same `gen_certB_lean.py` from `cert_B_s48.txt` (the range certificate
for s = 3 to 48; regenerated byte for byte from it), each with its red control (Q2 replaced by Q2 + 1):

- s = 45: Q1 = 1417087594397005977235043029, Q2 = 1417087594397005977235043279; main rc=0, no errors, axioms [propext, Classical.choice, Quot.sound], 2,007 s; red fails with errors only at lines 2383 and 2385 of the planted block.
- s = 46: Q1 = 5668350377588023908940172867, Q2 = 5668350377588023908940173167; main rc=0, no errors, axioms [propext, Classical.choice, Quot.sound], 1,582 s; red fails with errors only at lines 2778 and 2780 of the planted block.
- s = 47: Q1 = 22673401510352095635760691641, Q2 = 22673401510352095635760691779; main rc=0, no errors, axioms [propext, Classical.choice, Quot.sound], 841 s; red fails with errors only at lines 2650 and 2652 of the planted block.
- s = 48: Q1 = 90693606041408382543042766937, Q2 = 90693606041408382543042767107; main rc=0, no errors, axioms [propext, Classical.choice, Quot.sound], 733 s; red fails with errors only at lines 3061 and 3063 of the planted block.

With these, the q1(s) step of the range analysis is Lean-checked for s = 44 to 48; everything listed above as NOT in Lean
is still not in Lean. `check.sh` now runs all ten files.

## 4. Binary covering codes checked in Lean 4 (`covering-codes/`)

Twenty-one binary codes (one per table cell; earlier codes we superseded are kept and marked), each with fewer words than the upper bound in Kéri's Tables for Bounds on Covering Codes
(binary table old.sztaki.hu/~keri/codes/2_tables.pdf, file dated 15 October 2009; the site was last updated in 2011); K(n,R) is the least size of a binary code of length n with covering radius R:

| file | n | R | words | Kéri's table |
|---|---|---|---|---|
| K15_3 | 15 | 3 | 104 | 70 <= K(15,3) <= 112 |
| K17_3 | 17 | 3 | 316 | 187 <= K(17,3) <= 320 |
| K17_4 | 17 | 4 | 104 | 52 <= K(17,4) <= 112 |
| K18_4 | 18 | 4 | 160 | K(18,4) <= 192 |
| K20_6 | 20 | 6 | 54 | K(20,6) <= 64 |
| K21_4 | 21 | 4 | 768 | K(21,4) <= 896 |
| K22_7 | 22 | 7 | 48 | K(22,7) <= 64 |
| K22_4S | 22 | 4 | 1408 | 553 <= K(22,4) <= 1536 |
| K26_5B | 26 | 5 | 3948 | 981 <= K(26,5) <= 4096 |
| K26_5A | 26 | 5 | 4056 (superseded by K26_5B) | 981 <= K(26,5) <= 4096 |
| K28_6A | 28 | 6 | 3328 | 663 <= K(28,6) <= 3584 |
| K16_3E | 16 | 3 | 180 | 115 <= K(16,3) <= 192 |
| K16_3D | 16 | 3 | 183 (superseded by K16_3E) | 115 <= K(16,3) <= 192 |
| K16_3C | 16 | 3 | 184 (superseded by K16_3D) | 115 <= K(16,3) <= 192 |
| K16_3B | 16 | 3 | 187 (superseded by K16_3C) | 115 <= K(16,3) <= 192 |
| K16_3 | 16 | 3 | 190 (superseded by K16_3B) | 115 <= K(16,3) <= 192 |
| K24_8A | 24 | 8 | 48 | 18 <= K(24,8) <= 64 |
| K26_9A | 26 | 9 | 48 | 16 <= K(26,9) <= 56 |
| K28_10A | 28 | 10 | 48 | 15 <= K(28,10) <= 56 |
| K27_8A | 27 | 8 | 192 | 50 <= K(27,8) <= 224 |
| K29_9A | 29 | 9 | 192 | 43 <= K(29,9) <= 224 |
| K31_10A | 31 | 10 | 192 | 37 <= K(31,10) <= 224 |
| K30_9A | 30 | 9 | 256 | 61 <= K(30,9) <= 384 |
| K32_10A | 32 | 10 | 256 | 53 <= K(32,10) <= 384 |
| K25_7NS | 25 | 7 | 192 | 60 <= K(25,7) <= 224 |
| K28_8NS | 28 | 8 | 256 | 73 <= K(28,8) <= 384 |

K25_7NS and K28_8NS prove normality with radius R (at coordinate 0), which implies covering radius at most R: `lean/K25_7NS.lean`
joins 256 chunks in `K25_7NS_c0.lean` to `K25_7NS_c7.lean`, `lean/K28_8NS.lean` joins 2048 chunks in `K28_8NS_c0.lean` to
`K28_8NS_c15.lean` (word lists in `K25_7NS_D.lean`, `K28_8NS_D.lean`; words in `codes/K2_25_7/K2_25_7_642514219_M192.txt`,
`codes/K2_28_8/K2_28_8_684660751_M256.txt`). RESULT lines of our run (`RESULTS.tsv`):

    RESULT K25_7NS.lean rc=0 errors=0 sec=1 peakMB=417  axioms: [propext, Classical.choice, Quot.sound]
    RESULT K28_8NS.lean rc=0 errors=0 sec=3 peakMB=568  axioms: [propext, Classical.choice, Quot.sound]
    RESULT K25_7NS_RED_del.lean rc=1 errors=1   RESULT K25_7NS_RED_r.lean rc=1 errors=1   (red controls refused)
    RESULT K28_8NS_RED_del.lean rc=1 errors=1   RESULT K28_8NS_RED_r.lean rc=1 errors=1   (red controls refused)

K25_7 is 3 cosets of a linear [25,6] code; K28_8 is a coset of a linear [28,8] code. They are also the base codes of
K27_8A, K29_9A, K31_10A and K30_9A, K32_10A above.

Each `lean/<name>.lean` proves `<name>_card` (the list has that many distinct words, all < 2^n) and
`<name>_covering` (every y < 2^n is within distance R of a word of the list). For K(17,3):

`covering-codes/codes/K2_17_3/K2_17_3_c1_M316.txt` lists 316 binary words of length 17 (one per line, character j
= coordinate j). `covering-codes/lean/K17_3.lean` holds the same 316 words as numbers (bit j = coordinate j) and
proves

    theorem K17_3_card : K17_3.length = 316 ∧ K17_3.Nodup ∧ K17_3.all (· < 2 ^ 17) = true
    theorem K17_3_covering : ∀ y, y < 2 ^ 17 → ∃ c, c ∈ K17_3 ∧ dst y c 17 ≤ 3

where `dst y c 17` is the number of the 17 coordinates where y and c differ (Hamming distance), defined in
`covering-codes/lean/CovCode.lean`. That is: these 316 distinct words of length 17 have covering radius at most 3.
`CovCode.lean` contains the checker (a bitset computation: start from the codewords and apply three rounds of
"flip one coordinate") and the theorem `cover_of_check`, proved in Lean, that the checker returning true implies
the covering statement; it also has sanity theorems (repetition code, Hamming [7,4] code with and without a word).

- Core Lean 4 v4.35.0 only (no Mathlib); `decide +kernel`, no `native_decide`, no `sorry`; axioms printed:
  [propext, Classical.choice, Quot.sound]. Build: 4 s, 1.6 GB.
- Red controls, both refused by the kernel: `K17_3_RED_del.lean` (one word deleted, radius 3) and `K17_3_RED_r.lean`
  (all 316 words, radius 2); the same two red controls for each of the other codes, all refused.
- `covering-codes/RESULTS.tsv`: sha256 of each Lean file and the RESULT line of our run, verbatim.
- A second, independent check in plain Python: `cd covering-codes && python3 check_words.py` (marks the radius-R
  ball of every word, for the first fifteen codes, numpy dilation for n = 24 to 28; for K29_9A, K31_10A, K30_9A and
  K32_10A it checks the base code's normality over all 2^25 or 2^28 words and that the word file is the ADS list; also confirms each word file equals its Lean list and that both red controls
  are refused).
- What is NOT in Lean: the comparison with the literature. For K(17,3): Kéri's Tables for Bounds on Covering Codes (binary
  table) give 187 <= K(17,3) <= 320; this code gives K(17,3) <= 316. The code was found by the matrix
  method: C = {x : Hx in S} for a 15 x 17 binary matrix H of rank 15 and a set S of 79 syndromes (79 cosets of a
  [17,2] code). For K(15,3) the table gives 70 <= K(15,3) <= 112 (upper bound from Honkala and Hämäläinen,
  1988); this code gives K(15,3) <= 104: 26 cosets of a [15,2] code, found by the same method with a 13 x 15 matrix of
  rank 13 and 26 syndromes. K(17,4) <= 104 (table 52 <= K(17,4) <= 112) is its amalgamated direct sum with the
  repetition code {000, 111}; its covering radius is proved directly in Lean, not taken from the theory.
- K22_4S (1408 words, `codes/K2_22_4/K22_4_M1408.txt`) is proved in pieces with `lean/CovSplit.lean`: a word is split
  into its first 17 and last 5 coordinates; each of the 32 values of the last 5 coordinates is one theorem
  (`lean/K22_4S_c0.lean` to `K22_4S_c7.lean`, four values per file) and `lean/K22_4S_split.lean` joins them
  (`cover_of_chunks`) into the statement for all 2^22 words; `K22_4S_card` also proves the 1408 words distinct.
- K26_5A and K28_6A (lengths 26 and 28, too long for a direct bitset check) are proved through the amalgamated
  direct sum, which `lean/CovADS.lean` proves once in Lean for all lengths and radii (`ads_cover`): if C1 (length
  a+1) is normal at its last coordinate with radius R1 and C2 (length b+1) is normal at its first coordinate with
  radius R2, then the words c1 % 2^a + 2^a * c2 over pairs with equal shared bit cover F_2^(a+b+1) with radius R1+R2.
  Normality (every x has d(x, C^0) + d(x, C^1) <= 2R+1) is checked by `nchk`, proved sound in `normal_of_nchk`.
  K26_5A: C1 = a second K(15,3) code with 104 words, C2 = a K(12,2) code with 78 words; K28_6A: the same C1 and a
  K(14,3) code with 64 words. `<name>_card` states the length of the list (4056 and 3328) and that every word is
  < 2^n. Distinctness of the words is checked by `check_words.py` and in Lean (`ADSNodup_<name>.lean`, below). A list of that length that covers
  already gives K(n,R) <= length, so the bound does not need it. The red controls are C1 with one word deleted and
  C2 with radius R2-1: the kernel refuses both normality claims.
- K26_5B (3948 words, `codes/K2_26_5/K26_5_ads180x44_M3948L.txt`) supersedes K26_5A: the same ADS route as K26_5A
  (CovADS ads_cover with nchk normality of both parts, `K26_5B_card` states the list length; distinctness is checked
  by check_words.py and in Lean: `ADSNodup_K26_5B.lean` proves `K26_5B_size` (length 3948 and no repeated word, 12 Dec
  2026), red `ADSNodup_K26_5B_RED.lean` (C2 listed twice) refused); red controls (one C1 word deleted, C2 radius one
  less) refused. C1 = K16_3X (180 words, our K(16,3) record of 12 Dec) with coordinates 7 and 15 swapped, C2 = a
  K(11,2) code with 44 words with coordinates 0 and 1 swapped (normal at the shared coordinate); found by
  d3s26/ads26.py, checked by covchk_dilate, covchk_ball and covchk_py2 over all 2^26 words.
- K16_3 (190 words, `codes/K2_16_3/K16_3L_230877172_M190.txt`; table upper bound 192 from Hämäläinen, Honkala,
  Litsyn and Östergård, 1995) is checked directly like K17_3, with distinctness in `K16_3_card`. Found by the matrix
  method (lifting from a 12 x 16 to a 16 x 16 matrix).
- K16_3B (187 words, `codes/K2_16_3/K16_3N_352915320_M187.txt`) supersedes K16_3: the same direct check, with
  distinctness in `K16_3B_card`; red controls (one word deleted, radius 2) refused. Found by the matrix method
  (lifting chain from 13 x 16 to 16 x 16).
- K16_3C (184 words, `codes/K2_16_3/K16_3T_554183612_M184.txt`) supersedes K16_3B: the same direct check, with
  distinctness in `K16_3C_card`; red controls refused. Found by the same weighted tabu search started from K16_3B
  (16 x 16 matrix, 186 then fewer syndromes).
- K16_3D (183 words, `codes/K2_16_3/K16_3V_929578921_M183.txt`) supersedes K16_3C: the same direct check, with
  distinctness in `K16_3D_card`; red controls refused. Found by the same search started from K16_3B.
- K16_3E (180 words, `codes/K2_16_3/K16_3X_1030084787_M180.txt`) supersedes K16_3D: the same direct check, with
  distinctness in `K16_3E_card`; red controls (one word deleted, radius 2) refused. Found by the same weighted tabu
  search started from K16_3D (16 x 16 matrix; 182, 181, then 180 syndromes in 44 s).
- Normality of long codes in pieces (`lean/CovNSplit.lean`, proved once): for a fixed value v of the last k
  coordinates, `nck m k R i v l` checks on 2^m-bit sets that every word with those last coordinates has
  d(x, C^0) + d(x, C^1) <= 2R+1 (C^b = codewords with coordinate i equal to b), and `normal_of_chunks` joins the 2^k
  chunk theorems into the `Normal` hypothesis of `ads_cover`. `lean/K22_7NS.lean` proves our K(22,7) 48 code
  (`codes/K2_22_7`) normal at its last coordinate with radius 7 (32 chunks, m = 17); `lean/K25_7NS.lean` proves our
  K(25,7) 192 code (`codes/K2_25_7`) and `lean/K28_8NS.lean` our K(28,8) 256 code (`codes/K2_28_8`) normal at their
  first coordinate with radius 7 and 8 (256 and 2048 chunks, m = 17; files `_c0` ... hold the chunk theorems). Red
  controls: the code with one word deleted and the code at radius R-1 each fail on a named chunk.
- K24_8A, K26_9A, K28_10A: `ads_cover` of the K(22,7) 48 code (normal at its last coordinate) with the repetition code of
  length 3, 5, 7. K27_8A, K29_9A, K31_10A: the repetition code of length 3, 5, 7 (normal at its last coordinate) with
  the K(25,7) 192 code (normal at its first); K30_9A, K32_10A: lengths 3 and 5 with the K(28,8) 256 code. These cells
  are consequences of the three base codes (the same construction that gives many of the table's own entries). Each
  `<name>_card` states the list length and that every word is < 2^n; `check_words.py` checks distinctness and that
  each word file equals the Lean list. Red controls: the repetition code at radius one less.
- Distinctness of ADS words in Lean (`lean/CovADSNodup.lean`, proved once): `ads_nodup` shows that `ads a C1 C2` has
  no repeated word when C1 and C2 have none and every word of C1 is < 2^(a+1) (a join word gives back C2's word by
  a shift, the low a bits of C1's word, and its bit a through the compatibility condition).
  `lean/ADSNodup_<name>.lean` proves `<name>_size` (length and no repeated word) for K24_8A, K26_5A, K26_9A, K27_8A,
  K28_10A, K28_6A, K29_9A and K31_10A. Red control `ADSNodup_RED.lean` (C2 listed twice) is refused. For K30_9A and
  K32_10A distinctness is so far checked by `check_words.py` only.
- Re-check: `covering-codes/check.sh ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` (about 12 minutes, most of it the 16 K28_8NS chunk files of about 35 s each; K21_4 needs about 8 GB of
  memory, the others under 1 GB).

## 5. Erdos Problem 542, variant `only_two`, for n <= 12, checked in Lean 4 (`erdos-542/`)

Added 12 December 2026. Statement (the formal-conjectures entry `erdos_542.variants.only_two`, restricted to n <= 12):
if A is a subset of {1, ..., n} with n < lcm(a, b) for all distinct a, b in A (`IsLcmFree`, copied verbatim) and
sum_{a in A} 1/a > 1, then A = {2, 3, 5} or A = {3, 4, 5, 7, 11}. This is a finite check, not a resolution of the
problem; it is stated over Mathlib's `Finset` and real numbers.

How the proof is built (`erdos-542/Erdos542Bitmask.lean`): the kernel evaluates only a Boolean check on bitmasks
m < 2^(n+1) (bit a = element a, integer weights 27720/a with 27720 = lcm(1..12)), split into 13 separate kernel terms
(one per n). A decoder lemma, proved once from Mathlib's `Finset.toFinset_bitIndices_sum_two_pow`, shows that bit i of
sum_{a in A} 2^a is set exactly when i is in A; the real sum of reciprocals is linked to the integer sum by a proved
identity. No `sorry`, no `native_decide`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.

- Re-check: `sh erdos-542/check.sh /path/to/a/Mathlib-project-on-Lean-v4.35.0` (a few minutes; about 7.5 GB peak with
  Mathlib loaded). It runs the green file and two red controls that must fail: red 1 claims {3, 4, 5, 7, 13}; red 2
  removes the {3, 4, 5, 7, 11} escape from the kernel check, which the kernel must refuse.
- Independent second check in plain Python with exact fractions and no bitmasks: `python3 erdos-542/check542_fractions.py`
  (prints `RESULT PASS`, under a second).
- `erdos-542/RESULTS.txt`: sha256 of each file and the RESULT lines of our run, verbatim.

## 6. Erdos Problem 1159 with C = 4 for the projective plane of order 16, checked in Lean 4 (`erdos-1159/`)

Added 12 December 2026. Erdos Problem 1159 (open; formal-conjectures `erdos_1159`) asks whether some constant C > 1
works for every finite projective plane: a point set S with 1 <= |S n l| <= C for every line l. This folder proves the
inner statement with C = 4 for one plane: the cyclic plane of order 16 (points Z/273, lines D + j for the Singer
difference set D = {0, 27, 59, 75, 83, 87, 89, 90, 108, 125, 130, 159, 169, 182, 227, 236, 247}), with S = the 39
multiples of 7. The file first proves that this incidence structure is a Mathlib `Configuration.ProjectivePlane`
(two distinct lines meet, two distinct points are joined, the meeting point is unique, a non-degenerate quadrilateral
exists), using a kernel-checked fact that every nonzero residue mod 273 is a - b for exactly one pair in D. That this
plane is PG(2,16) is Singer's theorem (1938), not formalised here. One plane and one constant: a data point for the
problem, not a resolution. No `sorry`, no `native_decide`; `#print axioms` gives only `propext`, `Classical.choice`,
`Quot.sound`.

- Re-check: `sh erdos-1159/check.sh /path/to/a/Mathlib-project-on-Lean-v4.35.0` (a few minutes; about 7 GB peak with
  Mathlib loaded). Red 1 claims every line meets S in at most 3 points (117 lines meet it in 4); red 2 replaces 247 by
  248 in D, which is then not a difference set. Both must fail.
- Independent second check in plain Python: `python3 erdos-1159/check1159_pg16.py` (difference set, direct check that
  every two points lie on exactly one line, line loads 1..4, the reds, the quadrilateral; prints `RESULT PASS`).
- `erdos-1159/RESULTS.txt`: sha256 of each file and the RESULT lines of our run, verbatim.

### 6b. A CHECK for the projective plane of order 11 (`erdos-1159/Erdos1159PG11.lean`)

This entry is a CHECK, not a new result: Plasma already published a C = 4 set for the plane of order 11. What we add is
a witness found independently and its kernel-checked Lean proof.

Added 12 December 2026. Same file pattern for the cyclic plane of order 11 (points Z/133, lines D + j for the Singer
difference set D = {12, 30, 34, 39, 45, 64, 96, 108, 122, 124, 125, 132}, built from the trace-0 plane of GF(11^3)).
Here neither subgroup (the multiples of 7, or of 19) meets every line, so S
is an explicit 21-point set found by an exact constraint solver (OR-Tools CP-SAT):
S = {0, 18, 20, 23, 29, 30, 46, 53, 54, 56, 58, 62, 68, 71, 96, 97, 98, 99, 105, 113, 132}. Every line meets S in 1 to 4
points. A C = 4 set for order 11 was already published by Plasma; ours was found independently (we have not compared the two sets), and what this entry adds is the
kernel-checked Lean proof on Mathlib's `Configuration.ProjectivePlane`. Whether C = 3 is possible for this plane is open to us (the
solver returned UNKNOWN in 45 s).

- Re-check: `sh erdos-1159/check_pg11.sh /path/to/a/Mathlib-project-on-Lean-v4.35.0`. Red 1 claims every line meets S in
  at most 3 points; red 2 replaces 132 by 133 in D. Both must fail.
- Independent second check in plain Python: `python3 erdos-1159/check1159_pgq.py erdos-1159/Erdos1159PG11.lean 4` (reads D
  and S from the Lean text; every two points on exactly one line; loads 1..4; prints `RESULT PASS`).
- `erdos-1159/RESULTS_PG11.txt`: sha256 of each file and the RESULT lines of our run, verbatim.

## 7. Davenport constant: D(C_6^13) >= 67, checked in Lean 4 with Mathlib (`davenport-c6-13/`)

`C6Main.d_C6_13 : ∃ s : Fin 66 → (Fin 13 → ZMod 6), C6Glue.ZSF s`: a 66-term sequence over C_6^13 with no nonempty
zero-sum subsequence, so D(C_6^13) >= 67 = 5*13 + 2. Axioms [propext, Classical.choice, Quot.sound]; no `sorry`, no
`native_decide`. This gives D(C_6^r) > 5r + 1 from r = 13 on (Gao, Geroldinger, Wang and Zeng, arXiv 2611.24775:
r >= 23); only the r = 13 statement is in Lean. The proof glues a 20-term and two 25-term zero-sum-free sequences
(each checked by a kernel-evaluated subset-sum computation) along two explicit homomorphisms. Details, red controls,
the certificate and the build script are in `davenport-c6-13/README.md`.

## 8. Covering arrays from sequence-covering perfect hash families, checked in Lean 4 with Mathlib (`covering-arrays/`)

Added 12 December 2026. Three covering arrays, each a Lean 4 theorem depending only on the standard axioms
`[propext, Classical.choice, Quot.sound]`:

| array | built from | theorem |
|---|---|---|
| CA(9583; 4, 62, 7) | SCPHF, t = 4, q = 7, 4 rows, 62 columns | `apply/CA_SCPHF_4_7_4_62.lean` |
| CA(1351; 3, 234, 7) | SCPHF, t = 3, q = 7, 4 rows, 234 columns | `apply/CA_SCPHF_3_7_4_234.lean` |
| CA(605; 3, 247, 5) | SCPHF, t = 3, q = 5, 5 rows, 247 columns | `apply/CA_SCPHF_3_5_5_247.lean` |

How it is checked. `split/<name>/` holds the certificate: the columns (`D.lean`), leaf files `L*.lean` that each check
one part of the t-subsets of columns, and `G.lean`, which glues the leaves into the SCPHF property. `BRIDGE.lean`
(t = 3) and `BRIDGE4.lean` (t = 4) prove once, for every prime q, that an SCPHF over Z_q with n rows gives a
CA(n(q^t - q) + q; t, K, q) (explicit Cramer solution over `ZMod q`); the files in `apply/` instantiate the bridge.
Red controls fail as they must (rc = 1): `BRIDGE_RED.lean`, `BRIDGE4_RED.lean` (collinear columns) and the red
certificate `split/SCPHF_4_7_4_62_RED` (leaf `L0000` fails). Build RESULT lines: `RESULTS_20261212.log`.

Rebuild (Lean v4.35.0 with Mathlib), inside a Mathlib project:
`LEAN_PATH=$(lake env printenv LEAN_PATH):covering-arrays:covering-arrays/split/<name> lean -o X.olean X.lean`
for `SCPHF`, `BRIDGE`, `BRIDGE4`, then `split/<name>/D`, the `L*` leaves and `G`, then `apply/CA_<name>.lean`.

## Cite

See `CITATION.cff`. Corrections welcome: arhan@quantavane.com.
