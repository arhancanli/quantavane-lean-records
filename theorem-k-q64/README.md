# Theorem K at q = 64, kernel-checked in Lean 4 (column-invariance route)

**What is proved.** Lean theorem `TK64.cphf_inv` (file `TK64I/Main.lean`): over GF(64) = GF(2)[x]/(x^6+x+1) and
GF(64^3) = GF(64)[b]/(b^3 - 2) (2 a non-cube, proved in `TK64/Defs`), let pt 0..4160 be the 4,161 points of PG(2,64).
The 3 x 8,322 array with columns B_x = (x, x^-1, x) and E_x = (x, b x^-1, b x) has, for every three columns
c1 < c2 < c3, a row whose three entries are linearly independent over GF(64) (nonzero 3x3 determinant):

    theorem cphf_inv : ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N →
        ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0

So the array is a CPHF(3; 8322, 64, 3), and by Sherwood-Martirosyan-Colbourn (published theorem, not part of the Lean
files) CAN(3, k, 64) <= 3 * 64^3 - 2 = 786,430 for every k <= 8,322.

**How (the column-invariance lemma).** Checking all column triples directly is about 34.6 million column pairs at
q = 64 (the brute-force route used at q = 16, `../theorem-k-q16`). This build proves instead that multiplication by a
generator g of GF(q^3)^*/GF(q)^* maps the array to itself column by column (B_x -> B_gx, E_x -> E_gx), each row being
a GF(q)-linear map up to a nonzero scalar per column, and that det3(G u, G v, G w) = det3(G e1, G e2, G e3) det3(u, v, w)
holds in every commutative ring of characteristic 2 (`TK64I/Alg.lean`, proved by `grind` with no q-specific data,
over the field built from the decided GF(64) table). The orbit of point 0 under x -> g x is all 4,161 points
(`TK64I/Tab.lean`, decided), so every column is an image of column 0 (B) or N (E), and only the pairs (0, b) and (N, b)
need certificates: 12,481 pairs (`PI0`-`PI13`) with line masks for the lines through columns 0 and N (`MI0`-`MI12`).

**What it beats (q = 64, strength 3).** At k = 8,322 the best published construction is the Shokri-Moura 2-plication,
4q^3 - 5q^2 + 2q = 1,028,224 rows (J. Combin. Des. 33(4), 2025; Shokri thesis 2026, Thm 5.2.7); Theorem K gives 786,430,
241,794 rows fewer. Over the range the lab counts, k = 5,404 .. 8,322 (2,919 values of k: above 5,403, the reach of the
best competitor we found, the fused Raaphorst-Moura-Stevens construction from 73 columns), Theorem K gives the smallest
known strength-3 covering array over 64 symbols. The comparison with the literature is the lab's written analysis, not
part of the Lean proof.

## Lean RESULT lines (Lean 4 v4.35.0, core only, no Mathlib; 12 Dec 2026 +04)
Every one of the 30 files rc=0 with no error; `Main` prints the standard axioms only.

    RESULT TK64/Defs rc=0 errors=0 peakMB=5121 sec=170 
    RESULT TK64I/Alg rc=0 errors=0 peakMB=547 sec=1 
    RESULT TK64I/Tab rc=0 errors=0 peakMB=4738 sec=102 
    RESULT TK64I/MI0 rc=0 errors=0 peakMB=1768 sec=105 
    RESULT TK64I/MI1 rc=0 errors=0 peakMB=1592 sec=101 
    RESULT TK64I/MI2 rc=0 errors=0 peakMB=1661 sec=98 
    RESULT TK64I/MI3 rc=0 errors=0 peakMB=1602 sec=119 
    RESULT TK64I/MI4 rc=0 errors=0 peakMB=2131 sec=112 
    RESULT TK64I/MI5 rc=0 errors=0 peakMB=2132 sec=104 
    RESULT TK64I/MI6 rc=0 errors=0 peakMB=1985 sec=97 
    RESULT TK64I/MI7 rc=0 errors=0 peakMB=1976 sec=121 
    RESULT TK64I/MI8 rc=0 errors=0 peakMB=1927 sec=115 
    RESULT TK64I/MI9 rc=0 errors=0 peakMB=2032 sec=96 
    RESULT TK64I/MI10 rc=0 errors=0 peakMB=2000 sec=90 
    RESULT TK64I/MI11 rc=0 errors=0 peakMB=2000 sec=81 
    RESULT TK64I/MI12 rc=0 errors=0 peakMB=1962 sec=50 
    RESULT TK64I/PI0 rc=0 errors=0 peakMB=1192 sec=5 
    RESULT TK64I/PI1 rc=0 errors=0 peakMB=1185 sec=5 
    RESULT TK64I/PI2 rc=0 errors=0 peakMB=1181 sec=5 
    RESULT TK64I/PI3 rc=0 errors=0 peakMB=1173 sec=4 
    RESULT TK64I/PI4 rc=0 errors=0 peakMB=1324 sec=6 
    RESULT TK64I/PI5 rc=0 errors=0 peakMB=1346 sec=5 
    RESULT TK64I/PI6 rc=0 errors=0 peakMB=1341 sec=5 
    RESULT TK64I/PI7 rc=0 errors=0 peakMB=1280 sec=6 
    RESULT TK64I/PI8 rc=0 errors=0 peakMB=702 sec=2 
    RESULT TK64I/PI9 rc=0 errors=0 peakMB=1324 sec=6 
    RESULT TK64I/PI10 rc=0 errors=0 peakMB=1317 sec=6 
    RESULT TK64I/PI11 rc=0 errors=0 peakMB=1313 sec=7 
    RESULT TK64I/PI12 rc=0 errors=0 peakMB=1305 sec=5 
    RESULT TK64I/PI13 rc=0 errors=0 peakMB=552 sec=1 
    RESULT TK64I/Main rc=0 errors=0 peakMB=475 sec=1 'TK64.cphf_inv' depends on axioms: [propext, Classical.choice, Quot.sound]

Red control `TK64RI`: the same generator on the red definitions `TK64R` (row 2 of E changed from b x^-1 to b x).
`TK64RI/Tab` FAILS (rc=1: `decide` proved the invariance table false for the red array):

    RESULT TK64R/Defs rc=0 errors=0 peakMB=4862 sec=253 
    RESULT TK64RI/Alg rc=0 errors=0 peakMB=549 sec=2 
    RESULT TK64RI/Tab rc=1 errors=1 peakMB=2502 sec=72 

## Files and re-run
`TK64/Defs.lean.gz` and `TK64R/Defs.lean.gz` (31 MB each unpacked; SHA256SUMS) are written by `gen_tk2.py`;
`TK64I`, `TK64RI` by `gen_inv.py`.

    python3 gen_tk2.py 64 main OUT 1 ; python3 gen_tk2.py 64 red OUT 1     # Defs.lean (or gunzip the .gz files)
    PTPF=1 python3 gen_inv.py TK64 TK64I 4 1000 8 ; PTPF=1 python3 gen_inv.py TK64R TK64RI 4 1000 8 --red
    BUDGET=3000 ./s31_tk16.sh TK64 Defs ; BUDGET=3000 ./s31_tk16.sh TK64I $(cat TK64I/stems.txt)    # all rc=0
    BUDGET=600 ./s31_tk16.sh TK64R Defs ; BUDGET=600 ./s31_tk16.sh TK64RI Alg Tab                   # Tab rc=1

(`s31_tk16.sh` compiles each file with `lean -o build/<NS>/<stem>.olean`, LEAN_PATH=build; edit its path line.)
Peak memory: Defs 5.1 GB, Tab 4.7 GB, other files under 2.2 GB. Second program: kummer3.c / singer_check.c (lab) check
q = 64 by the same invariance reduction; q = 4 and q = 16 are also built by brute force (`../theorem-k-q16`).

Licence CC BY 4.0 (see ../LICENSE).
