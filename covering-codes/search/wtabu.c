/* wtabu.c: word-level weighted tabu search for binary covering codes, with descent (D3 step 16, 12 Dec 2026).
   State: a set C of M distinct words in F_2^n; cov[x] = #codewords within distance R of x.
   Move (Ostergard-style): pick a random uncovered x; for every codeword c with d(c,x) = R+1 and every coordinate i
   where c and x differ, consider c -> c ^ e_i (now d = R, x becomes covered). Score = weighted newly covered minus
   weighted newly uncovered, computed exactly from the two shells (z of weight R avoiding i). Best non-tabu move is
   made (ties random). Every uncovered point's weight grows by 1 per iteration (escapes local minima).
   Descent: when nothing is uncovered, the code is written (OUT_M<M>.txt) and the codeword with the fewest uniquely
   covered points is removed (M -> M-1); search continues until the time limit.
   Start: START file (one word per line); DEL=k removes k words greedily first (fewest unique points each time).
   usage: wtabu n R START SECONDS SEED OUTPREFIX   env: DEL (0), TABU (tenure, 10), WMODE (0 count, 1 bump weights at local minima [default], 2 bump every iteration), STOPM (stop once M <= STOPM) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, R; static uint32_t N;
static uint16_t *cov; static uint32_t *w;
static int32_t *idx;            /* idx[x] = codeword index or -1 */
static uint32_t *C; static int M;
static uint32_t *unc; static int32_t *upos; static int nunc;
static uint32_t *ball; static int nball;     /* all z with wt <= R */
static uint32_t *shell[32]; static int nshell; /* shell[i] = z with wt == R and bit i clear */
static uint32_t *far; static int nfar;       /* z with wt == R+1 */
static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline void uadd(uint32_t x) { upos[x] = nunc; unc[nunc++] = x; }
static inline void udel(uint32_t x) { int p = upos[x]; uint32_t y = unc[--nunc]; unc[p] = y; upos[y] = p; upos[x] = -1; }
static void addw(uint32_t c) { for (int k = 0; k < nball; k++) { uint32_t y = c ^ ball[k]; if (cov[y]++ == 0) udel(y); } }
static void remw(uint32_t c) { for (int k = 0; k < nball; k++) { uint32_t y = c ^ ball[k]; if (--cov[y] == 0) { uadd(y); } } }
static int uniq(uint32_t c) { int u = 0; for (int k = 0; k < nball; k++) if (cov[c ^ ball[k]] == 1) u++; return u; }
static void delete_best(void) {
    int bj = 0, bu = 1 << 30;
    for (int j = 0; j < M; j++) { int u = uniq(C[j]); if (u < bu || (u == bu && (rnd() & 1))) { bu = u; bj = j; } }
    remw(C[bj]); idx[C[bj]] = -1; C[bj] = C[M - 1]; idx[C[bj]] = bj; M--;
}
static void writecode(const char *pre) {
    char fn[512]; snprintf(fn, sizeof fn, "%s_M%d.txt", pre, M); FILE *f = fopen(fn, "w");
    for (int j = 0; j < M; j++) { for (int b = n - 1; b >= 0; b--) fputc('0' + ((C[j] >> b) & 1), f); fputc('\n', f); }
    fclose(f);
}
int main(int argc, char **argv) {
    if (argc != 7) { fprintf(stderr, "usage: wtabu n R START SECONDS SEED OUTPREFIX\n"); return 2; }
    n = atoi(argv[1]); R = atoi(argv[2]); double secs = atof(argv[4]); rs = strtoull(argv[5], 0, 10) * 2654435761ULL + 88172645463325252ULL;
    const char *pre = argv[6]; int del = getenv("DEL") ? atoi(getenv("DEL")) : 0;
    int wmode = getenv("WMODE") ? atoi(getenv("WMODE")) : 1; int tabu = getenv("TABU") ? atoi(getenv("TABU")) : 10; int stopm = getenv("STOPM") ? atoi(getenv("STOPM")) : 0;
    N = 1u << n;
    cov = calloc(N, 2); w = malloc(N * 4); idx = malloc(N * 4); unc = malloc(N * 4); upos = malloc(N * 4);
    uint32_t *last = calloc(N, 4); /* tabu: iteration at which a word was last vacated */
    for (uint32_t x = 0; x < N; x++) { w[x] = 1; idx[x] = -1; upos[x] = -1; }
    nball = 0; ball = malloc(N * 4); far = malloc(N * 4); nfar = 0;
    for (int i = 0; i < n; i++) { shell[i] = malloc(N * 4); }
    int ns[32] = {0};
    for (uint32_t z = 0; z < N; z++) {
        int wt = __builtin_popcount(z);
        if (wt <= R) ball[nball++] = z;
        if (wt == R + 1) far[nfar++] = z;
        if (wt == R) for (int i = 0; i < n; i++) if (!((z >> i) & 1)) shell[i][ns[i]++] = z;
    }
    nshell = ns[0];
    /* everything uncovered at start */
    nunc = 0; for (uint32_t x = 0; x < N; x++) uadd(x);
    C = malloc(N * 4); M = 0;
    FILE *f = fopen(argv[3], "r"); char buf[128];
    while (fgets(buf, sizeof buf, f)) {
        if ((int)strspn(buf, "01") != n) continue;
        uint32_t v = 0; for (int b = 0; b < n; b++) v = (v << 1) | (buf[b] - '0');
        if (idx[v] >= 0) continue; idx[v] = M; C[M++] = v; addw(v);
    }
    fclose(f);
    printf("START n=%d R=%d M=%d uncovered=%d del=%d\n", n, R, M, nunc, del);
    for (int k = 0; k < del; k++) delete_best();
    printf("AFTER DELETE M=%d uncovered=%d\n", M, nunc); fflush(stdout);
    int bestM = 1 << 30, bestunc = 1 << 30; clock_t t0 = clock(); long long it = 0;
    while (1) {
        if (nunc == 0) {
            double t = (double)(clock() - t0) / CLOCKS_PER_SEC;
            printf("COVERED M = %d it=%lld t=%.1f\n", M, it, t); fflush(stdout);
            writecode(pre); if (M < bestM) bestM = M;
            if (M <= stopm) break;
            delete_best(); bestunc = 1 << 30; continue;
        }
        if ((it & 1023) == 0) {
            double t = (double)(clock() - t0) / CLOCKS_PER_SEC; if (t > secs) break;
            if ((it & ((1 << 20) - 1)) == 0) { printf("it=%lld M=%d unc=%d bestunc=%d t=%.0f\n", it, M, nunc, bestunc, t); fflush(stdout); }
        }
        if (nunc < bestunc) bestunc = nunc;
        it++;
        uint32_t x = unc[rnd() % nunc];
        long long bs = -(1LL << 60); int bj = -1; uint32_t bto = 0; int nb = 0;
        for (int k = 0; k < nfar; k++) {
            int32_t j = idx[x ^ far[k]]; if (j < 0) continue;
            uint32_t c = C[j], d = c ^ x;
            for (int i = 0; i < n; i++) if ((d >> i) & 1) {
                uint32_t to = c ^ (1u << i);
                if (idx[to] >= 0) continue;
                if (last[to] && it - last[to] < (uint32_t)tabu) continue;
                long long s = 0; uint32_t *sh = shell[i];
                for (int k2 = 0; k2 < nshell; k2++) {
                    uint32_t g = to ^ sh[k2]; if (cov[g] == 0) s += wmode ? w[g] : 1;
                    uint32_t l = c ^ sh[k2]; if (cov[l] == 1) s -= wmode ? w[l] : 1;
                }
                if (s > bs) { bs = s; bj = j; bto = to; nb = 1; }
                else if (s == bs && (rnd() % (++nb)) == 0) { bj = j; bto = to; }
            }
        }
        if (bj >= 0) {
            uint32_t c = C[bj]; remw(c); idx[c] = -1; last[c] = (uint32_t)it; C[bj] = bto; idx[bto] = bj; addw(bto);
        }
        if (wmode == 2 || (wmode == 1 && bs <= 0)) for (int k = 0; k < nunc; k++) w[unc[k]]++;
    }
    { long long bad = 0, u0 = 0; uint16_t *c2 = calloc(N, 2);
      for (int j = 0; j < M; j++) for (int k = 0; k < nball; k++) c2[C[j] ^ ball[k]]++;
      for (uint32_t y = 0; y < N; y++) { if (c2[y] != cov[y]) bad++; if (!c2[y]) u0++; }
      printf("SELFCHECK cov_mismatch=%lld uncovered_recount=%lld nunc=%d\n", bad, u0, nunc); }
    printf("END M_last=%d best_covered_M=%d uncovered_now=%d it=%lld\n", M, bestM == (1 << 30) ? -1 : bestM, nunc, it);
    return 0;
}
