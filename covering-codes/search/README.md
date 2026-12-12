# Search programs behind the 21 covering codes

The codes in ../codes/ and the Lean files in ../lean/ do not depend on these programs: every code is checked on its own
(../check.sh, the Lean kernel). This folder is published so that the searches can be re-run and audited.

| program | what it does | produced |
|---|---|---|
| mmbin2.c | matrix method: weighted tabu over (H, S), every replacement of one syndrome or one column scored exactly by Walsh-Hadamard transforms; lifting r -> r+1 after STALL seconds without progress; START=file.mat restarts from a covering and drops syndromes | A K(15,3) 104, B K(16,3) 180 (190 -> 187 -> 184 -> 183 -> 180 chain), C K(17,3) 316, D K(18,4) 160, E K(20,6) 54, F K(21,4) 768, G K(22,4) 1408, H K(22,7) 48, I K(25,7) 192, J K(28,8) 256, P, Q K(14,3) 64 |
| wtabu.c | word-level weighted tabu with descent (Ostergard-style moves) | S K(11,2) 44 and the small partner codes in partners/ |
| ads_search.py | for every pool code and coordinate: exact normality (max d(x,C0)+d(x,C1)); lists every amalgamated direct sum below Keri's value (keri_binary.tsv) | the ADS cells K(17,4), K(24,8), K(26,5) 3948, K(26,9), K(27,8), K(28,6), K(28,10), K(29,9), K(30,9), K(31,10), K(32,10) |
| check_cover.py | independent exact covering-radius check (numpy, n <= 28) for re-run outputs | - |

Seeds and parameters of each code: PROVENANCE section below and the file names (label_SEED_M<size>). mmbin2 is called
`env SALL=1 KCOL=n STALL=45 mmbin2 n R r s SECONDS SEED OUTPREFIX RMAX`. mmbin2.c here is byte-identical to the lab
copy of 17 Nov 2026 12:39 (the K(21,4)/K(22,4) runs at 11:54-11:56 used the 12:01 version, which differs only by the
optional PARTMAX near-miss writer, off by default). The runs are seeded, but lifting is triggered by wall-clock stall
time, so a re-run follows the original path only up to the first lift: a re-run reproduces a code of the same size,
not necessarily the same words.

## Provenance (from the lab notes; 17 Nov run logs were scratch files and are not kept)
- A K(15,3) 104: r 12, s 15, RMAX 15, seed 9414860 (lift 12 -> 13 at 66 s, 104 at 67 s; 12 Dec). Seeds 968650434 (r 13 s 29 RMAX 16) and 1005572896 also reached 104.
- B K(16,3): 190 seed 230877172 (r 12 s 13 RMAX 16), 187 seed 352915320 (r 13 s 26), then START restarts at r 16: 184 seed 554183612 (s 186), 183 seed 929578921, 180 seed 1030084787 (START = the 183 matrix, s 182; 183 -> 180 in 44 s).
- C K(17,3) 316: START = an r 15 s 80 covering, 52 s. D K(18,4) 160 seed 772965322 (r 16, s 40). E K(20,6) 54 seed 811780754 (lifted from a 56-word code, r 19). F K(21,4) 768 seed 2142 (r 14, s 6; seed 2141 also). G K(22,4) 1408 seed 2241 (r 15, s 11). H K(22,7) 48 seed 507629125 (r 20). I K(25,7) 192 seed 642514219 (r 19). J K(28,8) 256 seed 684660751 (r 21). Q K(14,3) 64 seed 558283609.
- ADS cells: ads_search.py over the pool (EXPECTED_ADS.txt = its 21 output lines of 12 Dec); K(26,5) 3948 = B at coordinate 7 with S at coordinate 1 (split 87/93 x 20/24).

## Re-run
`sh reproduce.sh` (C compiler, python3 with numpy, about 6-8 minutes, under 1.5 GB). It runs the smallest case of each
program: mmbin2 on K(15,3) with the three seeds above (240 s each, in parallel), wtabu on K(11,2) from random
54-word starts, ads_search.py (output compared with EXPECTED_ADS.txt).

Result on 12 Dec 2026 (Apple M-series, load ~50): mmbin2 reached 104 words with all three seeds, each checked by
check_cover.py (last line = the published code A):
    K15_3_9414860_M104.txt: PASS n 15 M 104 distinct 104 radius 3 claimed 3
    K15_3b_968650434_M104.txt: PASS n 15 M 104 distinct 104 radius 3 claimed 3
    K15_3L_1005572896_M104.txt: PASS n 15 M 104 distinct 104 radius 3 claimed 3
    K15_3_9414860_M104.txt: PASS n 15 M 104 distinct 104 radius 3 claimed 3
    red control (first file, radius 2 claimed): FAIL n 15 M 104 distinct 104 radius 3 claimed 2
(Correction 12 Dec: the first two versions of check_cover.py used an in-place relaxation that was wrong in uint8
(radius 1, then 120); it is now a plain breadth-first dilation over all 2^n words.)
wtabu from a random 54-word start (seed 1, 30 s) reached 47, not 44: the start of the original K(11,2) 44 run was not
recorded, so this case is NOT reproduced yet. ads_search.py, re-run 12 Dec 2026 11:51 +0400 (python 3 with numpy, 21 s, 1.12 GB peak): RESULT ADS PASS (21 cells =
EXPECTED_ADS.txt): the cells below Keri's value reached by the pool codes and their amalgamated direct sums are exactly
the 21 cells of the paper.

Correction 12 Dec 2026 (mmbin2.c): with RMAX larger than n, a full-rank solution (r = n) was lifted to r = n + 1,
and the loop that draws a rank-(n+1) matrix from n columns never ends. The third K(15,3) line of reproduce.sh
(RMAX 16 at n = 15) hit this after reaching 104 words and hung, so reproduce.sh never reached its ADS step. mmbin2.c
now caps RMAX at n. Re-run of that line with the fixed program (11:52-11:56 +0400): lifts 13 -> 14 -> 15, 104 words at
126 s, stops at 240 s; check_cover.py: PASS n 15 M 104 distinct 104 radius 3 claimed 3. No published code is affected
(every code is checked by its own Lean proof and by check_cover.py).

SHA-256 (first 16 hex): 
0e2788fda6e64938  mmbin2.c
842b33d0c73f6fa3  wtabu.c
813ef25bf20f4dda  ads_search.py
c5257eac71cd0f7a  check_cover.py
