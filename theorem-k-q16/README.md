# Theorem K at q = 16, kernel-checked in Lean 4

Statement (Lean theorem `TK16.cphf`, file `TK16/Main.lean`): over GF(16) = GF(2)[x]/(x^4+x+1) and
GF(16^3) = GF(16)[b]/(b^3 - 2) (2 is a non-cube, proved in `Defs`), let pt 0..272 be the 273 points of PG(2,16).
The 3 x 546 array with columns B_x = (x, x^-1, x) and E_x = (x, b x^-1, b x) has, for every three columns
c1 < c2 < c3, a row whose three entries are linearly independent over GF(16) (nonzero 3x3 determinant). That is,
it is a CPHF(3; 546, 16, 3); by Sherwood-Martirosyan-Colbourn this gives CAN(3, 546, 16) <= 3*16^3 - 2 = 12286.
The CPHF-to-covering-array step is the published theorem and is not part of the Lean file.

Lean 4 v4.35.0, core only (no Mathlib). The proof is split into 44 files (Defs, Pts, mask files M0-M25, pair files
P0-P14, Main) because the single-file build grew the kernel cache to 6.2 GB. Built 12 Dec 2026 12:26-12:57 +04,
every file rc=0 with no error; Main prints
`'TK16.cphf' depends on axioms: [propext, Classical.choice, Quot.sound]` (logs/s32_tk16_2.log).
Peak memory per file 0.48-1.16 GB; P files 20-54 s, Main 10 s.

Red control `TK16R`: the same files with row 2 of E changed from b x^-1 to b x. `TK16R/P0` FAILS (rc=1, 8 kernel
errors, one per `rows_k` coverage theorem; logs/s32_tk16r.log). q = 4 (`TK4`, `TK4R`) is the same construction,
green and red respectively (logs/s31_all_*.log).

Log note: in logs/s32_tk16_1.log the runner's wall-time alarm stopped the timer during P7 ("bad math expression");
that P7 olean was deleted unverified and P7 was rebuilt in logs/s32_tk16_2.log (rc=0).

Rebuild (from this folder; L = path to the v4.35.0 `lean` binary inside s31_tk16.sh, edit if needed):

    BUDGET=3000 ./s31_tk16.sh TK16 Defs Pts M{0..25} P{0..14} Main
    ./s31_tk16.sh TK16R Defs Pts P0        # must stop with rc=1 at P0

Each file is compiled with `lean --root=. -o build/<NS>/<stem>.olean` and LEAN_PATH=build.
