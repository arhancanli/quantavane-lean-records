/* mmbin.c: binary covering codes by the matrix method (Quantavane records-covering lane, 17 Nov 2026).

   Code C = { x in F_2^n : H x in S }, H an r x n binary matrix of rank r (columns h_1..h_n), S a set of s
   syndromes. |C| = s * 2^(n-r). C has covering radius <= R iff S + B_R = F_2^r, where B_R is the set of sums of
   at most R columns (the ball of radius R around 0 in the Cayley graph Cay(F_2^r, {h_j})).
   This is the matrix method (Blokhuis-Lam for R = 1, Ostergard and others in general).

   Search: weighted tabu over (H, S). Every uncovered syndrome y carries a weight w(y) that grows by 1 each
   iteration it stays uncovered. Each iteration scores exactly
     (a) replacing the element of S with the least weighted loss by EVERY syndrome s' (one XOR convolution of the
         weighted uncovered indicator with B_R, by Walsh-Hadamard transforms), and
     (b) replacing each of K sampled columns h_j by EVERY nonzero h' (multi-source BFS from S without column j,
         then one XOR correlation of the weighted uncovered set with the radius R-1 set),
   and makes the best non-tabu move. (Exact scoring of all replacements by Walsh-Hadamard transforms is the idea
   described in the Fohn-Labs K(20,3) repository, 2026; this is an independent implementation.)
   When nothing is uncovered the code is written and the element of S with the least loss is dropped (s -> s-1).

   usage: mmbin2 n R r s SECONDS SEED OUTPREFIX [RMAX]
   mmbin2 adds lifting (as in the Fohn-Labs K(20,3) chain): when no covering has been found for STALL seconds
   (default 60) since the last one, the last covering (H, S) is lifted to r+1 rows (a random new row; S -> S x {0,1},
   the same code) and the element of S with the least loss is dropped; r never exceeds RMAX (default r + 3).
   env: KCOL (columns scored per iteration, default 3), TABU (tenure, default 7), LOADYIELD (pause above this
        1-minute load, default 0 = never)
   output: OUTPREFIX_M<size>.mat (n r s, columns, syndromes as integers) and OUTPREFIX_M<size>.txt (codewords) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <unistd.h>

static int n, R, r, s;
static uint32_t N;
static uint32_t cols[40];
static uint32_t *S; static int ns;
static uint8_t *inS;
static uint8_t *dist0;           /* Cayley distance from 0, capped */
static uint32_t *Blist; static uint32_t nB;
static int32_t *cov;
static uint32_t *w;
static uint64_t *fa, *fb, *fB;   /* WHT buffers */
static uint8_t *dtmp; static uint32_t *queue;
static uint64_t rs = 0x9E3779B97F4A7C15ULL;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs * 0x2545F4914F6CDD1DULL; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

static void wht(uint64_t *a) {           /* unnormalised Walsh-Hadamard, arithmetic mod 2^64 (exact for our ranges) */
    for (uint32_t h = 1; h < N; h <<= 1)
        for (uint32_t i = 0; i < N; i += h << 1)
            for (uint32_t j = i; j < i + h; j++) { uint64_t x = a[j], y = a[j + h]; a[j] = x + y; a[j + h] = x - y; }
}

/* multi-source BFS in Cay(F_2^r, cols except skip) from the list src[0..m-1], up to depth R; result in d (255 = > R) */
static void bfs(const uint32_t *src, int m, int skip, uint8_t *d) {
    memset(d, 255, N);
    uint32_t qh = 0, qt = 0;
    for (int i = 0; i < m; i++) if (d[src[i]] == 255) { d[src[i]] = 0; queue[qt++] = src[i]; }
    while (qh < qt) {
        uint32_t y = queue[qh++]; uint8_t dy = d[y];
        if (dy >= R) continue;
        for (int j = 0; j < n; j++) { if (j == skip) continue; uint32_t z = y ^ cols[j]; if (d[z] == 255) { d[z] = dy + 1; queue[qt++] = z; } }
    }
}

static void rebuild_ball(void) {
    uint32_t zero = 0; bfs(&zero, 1, -1, dist0);
    nB = 0; for (uint32_t y = 0; y < N; y++) if (dist0[y] <= R) Blist[nB++] = y;
    for (uint32_t y = 0; y < N; y++) fB[y] = dist0[y] <= R;
    wht(fB);
    memset(cov, 0, sizeof(int32_t) * N);
    for (int i = 0; i < ns; i++) for (uint32_t k = 0; k < nB; k++) cov[S[i] ^ Blist[k]]++;
}

static int rank_of(const uint32_t *c, int m) {
    uint32_t basis[32] = {0}; int rk = 0;
    for (int i = 0; i < m; i++) { uint32_t v = c[i];
        for (int b = r - 1; b >= 0 && v; b--) if (v >> b & 1) { if (basis[b]) v ^= basis[b]; else { basis[b] = v; rk++; v = 0; } } }
    return rk;
}
/* is v in the span of the columns other than skip? */
static int in_span_without(int skip, uint32_t v) {
    uint32_t basis[32] = {0};
    for (int i = 0; i < n; i++) { if (i == skip) continue; uint32_t u = cols[i];
        for (int b = r - 1; b >= 0 && u; b--) if (u >> b & 1) { if (basis[b]) u ^= basis[b]; else { basis[b] = u; u = 0; } } }
    for (int b = r - 1; b >= 0 && v; b--) if (v >> b & 1) { if (basis[b]) v ^= basis[b]; else return 0; }
    return 1;
}

/* near miss: (H, S) with few uncovered syndromes, for patching by extra words (patch.c) */
static void write_partial(const char *prefix, uint32_t unc) {
    char fn[512]; snprintf(fn, sizeof fn, "%s_partial_r%d_s%d.mat", prefix, r, ns);
    FILE *f = fopen(fn, "w");
    fprintf(f, "# near miss: %u uncovered syndromes. n R r s M\n%d %d %d %d %llu\ncols", unc, n, R, r, ns, (unsigned long long)((uint64_t)ns << (n - r)));
    for (int j = 0; j < n; j++) fprintf(f, " %u", cols[j]);
    fprintf(f, "\nS"); for (int i = 0; i < ns; i++) fprintf(f, " %u", S[i]); fprintf(f, "\n"); fclose(f);
}
static void write_code(const char *prefix) {
    uint64_t M = (uint64_t)ns << (n - r);
    char fn[512];
    snprintf(fn, sizeof fn, "%s_M%llu.mat", prefix, (unsigned long long)M);
    FILE *f = fopen(fn, "w");
    fprintf(f, "# matrix method: C = {x in F_2^%d : H x in S}; column j of H is the integer cols[j] (bit b = row b),\n", n);
    fprintf(f, "# coordinate j of a codeword string (j = 0 leftmost) selects column j. n R r s M\n%d %d %d %d %llu\ncols", n, R, r, ns, (unsigned long long)M);
    for (int j = 0; j < n; j++) fprintf(f, " %u", cols[j]);
    fprintf(f, "\nS");
    for (int i = 0; i < ns; i++) fprintf(f, " %u", S[i]);
    fprintf(f, "\n"); fclose(f);
    snprintf(fn, sizeof fn, "%s_M%llu.txt", prefix, (unsigned long long)M);
    f = fopen(fn, "w");
    char line[64]; line[n] = '\n'; line[n + 1] = 0;
    /* Gray-code walk over all x, syndrome updated by one column per step */
    uint32_t syn = 0; uint64_t x = 0, total = 1ULL << n, cnt = 0;
    for (uint64_t g = 0; g < total; g++) {
        if (g) { int bit = __builtin_ctzll(g); x ^= 1ULL << bit; syn ^= cols[n - 1 - bit]; }
        if (inS[syn]) { for (int j = 0; j < n; j++) line[j] = '0' + (int)(x >> (n - 1 - j) & 1); fputs(line, f); cnt++; }
    }
    fclose(f);
    if (cnt != M) { fprintf(stderr, "internal: wrote %llu words, expected %llu\n", (unsigned long long)cnt, (unsigned long long)M); exit(3); }
}

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: mmbin2 n R r s SECONDS SEED OUTPREFIX [RMAX]\n"); return 2; }
    n = atoi(argv[1]); R = atoi(argv[2]); r = atoi(argv[3]); s = atoi(argv[4]);
    double secs = atof(argv[5]); rs ^= strtoull(argv[6], 0, 10) * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    const char *prefix = argv[7]; uint64_t stopsize = 0; int RMAX = argc > 8 ? atoi(argv[8]) : r + 3; if (RMAX < r) RMAX = r;
    if (RMAX > n) RMAX = n; /* fix 12 Dec 2026: n columns have rank <= n, so a lift to r > n never ends (it hung with RMAX 16 at n = 15) */
    double STALL = getenv("STALL") ? atof(getenv("STALL")) : 60;
    int PARTMAX = getenv("PARTMAX") ? atoi(getenv("PARTMAX")) : 0;
    if (n > 34 || r > 26 || r > n || R < 1 || RMAX > 26) { fprintf(stderr, "bad parameters\n"); return 2; }
    int WMODE = getenv("WMODE") ? atoi(getenv("WMODE")) : 0, SALL = getenv("SALL") ? atoi(getenv("SALL")) : 0, KCOL = getenv("KCOL") ? atoi(getenv("KCOL")) : 3, TABU = getenv("TABU") ? atoi(getenv("TABU")) : 7;
    double LOADYIELD = getenv("LOADYIELD") ? atof(getenv("LOADYIELD")) : 0;
    uint32_t NM = 1u << RMAX; N = 1u << r;
    S = malloc(4 * (size_t)NM); inS = calloc(NM, 1); dist0 = malloc(NM); dtmp = malloc(NM); Blist = malloc(4 * (size_t)NM);
    queue = malloc(4 * (size_t)NM); cov = malloc(4 * (size_t)NM); w = malloc(4 * (size_t)NM);
    fa = malloc(8 * (size_t)NM); fb = malloc(8 * (size_t)NM); fB = malloc(8 * (size_t)NM);
    uint32_t *lastS = malloc(4 * (size_t)NM), lastcols[40]; int lastns = -1, lastr = r; double tprog = now();
    if (!fB) { fprintf(stderr, "memory\n"); return 2; }
    for (uint32_t y = 0; y < N; y++) w[y] = 1;
    const char *start = getenv("START");
    if (start) {   /* lift a saved (H, S) of r0 <= r rows: random extra rows, S -> S x F_2^(r - r0); then drop to s */
        FILE *f = fopen(start, "r"); if (!f) { perror(start); return 2; }
        char buf[1 << 16]; int n0 = 0, R0 = 0, r0 = 0, s0 = 0; unsigned long long M0;
        while (fgets(buf, sizeof buf, f)) { if (buf[0] == '#') continue; if (sscanf(buf, "%d %d %d %d %llu", &n0, &R0, &r0, &s0, &M0) == 5) break; }
        if (n0 != n || r0 > r) { fprintf(stderr, "START does not match\n"); return 2; }
        if (fscanf(f, " cols") != 0) {}
        for (int j = 0; j < n; j++) if (fscanf(f, "%u", &cols[j]) != 1) { fprintf(stderr, "bad START cols\n"); return 2; }
        if (fscanf(f, " S") != 0) {}
        uint32_t *S0 = malloc(4 * (size_t)s0);
        for (int i = 0; i < s0; i++) if (fscanf(f, "%u", &S0[i]) != 1) { fprintf(stderr, "bad START S\n"); return 2; }
        fclose(f);
        int L = r - r0;
        do { for (int j = 0; j < n; j++) cols[j] = (cols[j] & ((1u << r0) - 1)) | (uint32_t)((rnd() & ((1u << L) - 1)) << r0); } while (rank_of(cols, n) < r);
        ns = 0; for (int i = 0; i < s0; i++) for (uint32_t t2 = 0; t2 < (1u << L); t2++) { uint32_t v = S0[i] | (t2 << r0); S[ns++] = v; inS[v] = 1; }
        rebuild_ball();
        while (ns > s) {
            int bi2 = 0; uint64_t bl2 = UINT64_MAX;
            for (int i = 0; i < ns; i++) { uint64_t l = 0; for (uint32_t k = 0; k < nB; k++) if (cov[S[i] ^ Blist[k]] == 1) l++;
                if (l < bl2 || (l == bl2 && rnd() % 2)) { bl2 = l; bi2 = i; } }
            uint32_t v = S[bi2]; for (uint32_t k = 0; k < nB; k++) cov[v ^ Blist[k]]--; inS[v] = 0; S[bi2] = S[--ns];
        }
    } else {
    /* random columns of full rank */
    do { for (int j = 0; j < n; j++) { uint32_t v; do v = rnd() & (N - 1); while (!v); cols[j] = v; } } while (rank_of(cols, n) < r);
    ns = 0; rebuild_ball();
    }
    /* greedy start: add the syndrome covering most uncovered until s elements */
    while (ns < s) {
        for (uint32_t y = 0; y < N; y++) fa[y] = cov[y] == 0;
        wht(fa); for (uint32_t y = 0; y < N; y++) fa[y] *= fB[y]; wht(fa);
        uint64_t best = 0; uint32_t bs = 0; int ties = 0;
        for (uint32_t y = 0; y < N; y++) { if (inS[y]) continue; uint64_t g = fa[y] >> r;
            if (g > best) { best = g; bs = y; ties = 1; } else if (g == best && rnd() % (++ties) == 0) bs = y; }
        S[ns++] = bs; inS[bs] = 1; for (uint32_t k = 0; k < nB; k++) cov[bs ^ Blist[k]]++;
    }
    uint32_t *tabuS = calloc(NM, 4); uint64_t *tabuC = calloc(n, 8); /* iteration until which the item is tabu */
    /* exactness of the mod 2^64 transforms needs N * N * max weight < 2^63 */
    uint32_t wcap = 2 * r >= 60 ? 1 : (uint32_t)(1ULL << (60 - 2 * r < 20 ? 60 - 2 * r : 20));
    double t0 = now(); uint64_t it = 0; uint32_t bestunc = N; double lastrep = t0;
    printf("start n=%d R=%d r=%d s=%d |B|=%u (V=%s) size=%llu\n", n, R, r, ns, nB, "", (unsigned long long)((uint64_t)ns << (n - r)));
    fflush(stdout);
    while (now() - t0 < secs) {
        it++;
        if (LOADYIELD > 0 && (it & 255) == 0) { double la[1]; if (getloadavg(la, 1) == 1 && la[0] > LOADYIELD) sleep(5); }
        uint32_t unc = 0; uint64_t wsum = 0;
        for (uint32_t y = 0; y < N; y++) if (cov[y] == 0) { unc++; wsum += w[y]; }
        if (unc < bestunc) { bestunc = unc; if (PARTMAX && unc <= (uint32_t)PARTMAX) write_partial(prefix, unc); }
        if (unc == 0) {
            uint64_t M = (uint64_t)ns << (n - r);
            printf("COVERED M = %llu (s=%d) it=%llu t=%.1f\n", (unsigned long long)M, ns, (unsigned long long)it, now() - t0); fflush(stdout);
            write_code(prefix);
            if (stopsize && M <= stopsize) break;
            memcpy(lastcols, cols, sizeof cols); memcpy(lastS, S, 4 * (size_t)ns); lastns = ns; lastr = r; tprog = now();
            /* drop the element with least loss */
            int bi = 0; uint64_t bl = UINT64_MAX;
            for (int i = 0; i < ns; i++) { uint64_t l = 0; for (uint32_t k = 0; k < nB; k++) if (cov[S[i] ^ Blist[k]] == 1) l++;
                if (l < bl) { bl = l; bi = i; } }
            uint32_t v = S[bi]; for (uint32_t k = 0; k < nB; k++) cov[v ^ Blist[k]]--; inS[v] = 0; S[bi] = S[--ns];
            bestunc = N; continue;
        }
        if (lastns > 0 && now() - tprog > STALL && lastr < RMAX) {
            /* lift the last covering to lastr + 1 rows and drop the least harmful element */
            r = lastr + 1; N = 1u << r; uint32_t nr;
            do { for (int j = 0; j < n; j++) cols[j] = lastcols[j] | (uint32_t)((rnd() & 1) << lastr); nr = rank_of(cols, n); } while ((int)nr < r);
            memset(inS, 0, N); ns = 0;
            for (int i = 0; i < lastns; i++) { S[ns++] = lastS[i]; S[ns++] = lastS[i] | (1u << lastr); }
            for (int i = 0; i < ns; i++) inS[S[i]] = 1;
            rebuild_ball();
            for (uint32_t y = 0; y < N; y++) { w[y] = 1; tabuS[y] = 0; } for (int j = 0; j < n; j++) tabuC[j] = 0;
            wcap = 2 * r >= 60 ? 1 : (uint32_t)(1ULL << (60 - 2 * r < 20 ? 60 - 2 * r : 20));
            printf("LIFT to r=%d s=%d (size %llu, covered)\n", r, ns, (unsigned long long)((uint64_t)ns << (n - r))); fflush(stdout);
            lastns = -1; tprog = now(); bestunc = N; continue;
        }
        if (now() - lastrep > 30) { printf("t=%.0f it=%llu s=%d unc=%u best=%u\n", now() - t0, (unsigned long long)it, ns, unc, bestunc); fflush(stdout); lastrep = now(); }
        /* (a) S move: removal candidates (all if SALL, else the least weighted loss), best addition by convolution */
        int bi = -1; int64_t bestS = INT64_MAX; uint32_t bestSadd = 0; int ties = 0;
        {
            static uint64_t *loss = 0; if (!loss) loss = malloc(8 * (size_t)NM);
            uint64_t bl = UINT64_MAX; int cand = -1, tl = 0;
            for (int i = 0; i < ns; i++) { uint64_t l = 0;
                for (uint32_t k = 0; k < nB; k++) { uint32_t y = S[i] ^ Blist[k]; if (cov[y] == 1) l += w[y]; }
                loss[i] = l;
                if (tabuS[S[i]] > it) continue;
                if (l < bl) { bl = l; cand = i; tl = 1; } else if (l == bl && rnd() % (++tl) == 0) cand = i; }
            for (int i = 0; i < ns; i++) {
                if (tabuS[S[i]] > it) continue;
                if (!SALL && i != cand) continue;
                uint32_t v = S[i];
                for (uint32_t k = 0; k < nB; k++) cov[v ^ Blist[k]]--;
                for (uint32_t y = 0; y < N; y++) fa[y] = cov[y] == 0 ? w[y] : 0;
                wht(fa); for (uint32_t y = 0; y < N; y++) fa[y] *= fB[y]; wht(fa);
                for (uint32_t y = 0; y < N; y++) { if (inS[y] || tabuS[y] > it) continue; int64_t val = (int64_t)wsum + (int64_t)loss[i] - (int64_t)(fa[y] >> r);
                    if (val < bestS) { bestS = val; bestSadd = y; bi = i; ties = 1; } else if (val == bestS && rnd() % (++ties) == 0) { bestSadd = y; bi = i; } }
                for (uint32_t k = 0; k < nB; k++) cov[v ^ Blist[k]]++;
            }
        }
        /* (b) column moves on KCOL sampled columns */
        int64_t bestC = INT64_MAX; int bestj = -1; uint32_t besth = 0;
        for (int kk = 0; kk < KCOL; kk++) {
            int j = KCOL >= n ? kk % n : (int)(rnd() % n); if (kk >= n) break; if (tabuC[j] > it) continue;
            bfs(S, ns, j, dtmp);
            uint64_t W0 = 0;
            for (uint32_t y = 0; y < N; y++) { if (dtmp[y] > R) { fa[y] = w[y]; W0 += w[y]; } else fa[y] = 0; fb[y] = dtmp[y] <= R - 1; }
            wht(fa); wht(fb); for (uint32_t y = 0; y < N; y++) fa[y] *= fb[y]; wht(fa);
            uint32_t tmp = cols[j]; cols[j] = 0; int rk_others = rank_of(cols, n); cols[j] = tmp;
            ties = 0;
            for (uint32_t h = 1; h < N; h++) {
                if (h == cols[j]) continue;
                int64_t val = (int64_t)W0 - (int64_t)(fa[h] >> r);
                if (val > bestC) continue;
                if (rk_others < r && in_span_without(j, h)) continue;
                if (val < bestC) { bestC = val; bestj = j; besth = h; ties = 1; } else if (rnd() % (++ties) == 0) { bestj = j; besth = h; }
            }
        }
        if (bestC < bestS && bestj >= 0) {
            tabuC[bestj] = it + TABU; cols[bestj] = besth; rebuild_ball();
        } else if (bi >= 0) {
            uint32_t v = S[bi]; for (uint32_t k = 0; k < nB; k++) cov[v ^ Blist[k]]--; inS[v] = 0; tabuS[v] = it + TABU;
            S[bi] = bestSadd; inS[bestSadd] = 1; tabuS[bestSadd] = it + TABU; for (uint32_t k = 0; k < nB; k++) cov[bestSadd ^ Blist[k]]++;
        }
        /* weights: WMODE 0 every iteration; 1 only when the move did not lower the plain uncovered count */
        uint32_t maxw = 0, unc2 = 0;
        if (WMODE == 1) { for (uint32_t y = 0; y < N; y++) unc2 += cov[y] == 0; }
        if (WMODE == 2) { for (uint32_t y = 0; y < N; y++) { if (cov[y] == 0) { w[y]++; if (w[y] > maxw) maxw = w[y]; } else w[y] = 1; } }
        else if (WMODE == 0 || unc2 >= unc)
        for (uint32_t y = 0; y < N; y++) if (cov[y] == 0) { w[y]++; if (w[y] > maxw) maxw = w[y]; }
        if (maxw > wcap) for (uint32_t y = 0; y < N; y++) w[y] = (w[y] + 1) / 2;
    }
    printf("end it=%llu t=%.1f s=%d bestunc=%u\n", (unsigned long long)it, now() - t0, ns, bestunc);
    return 0;
}
