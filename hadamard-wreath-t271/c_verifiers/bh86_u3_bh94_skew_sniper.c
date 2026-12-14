/*
 * bh86_u3_bh94_skew_sniper.c
 * Targeted Wave-2B Exact Z[zeta_6] Sniper driven by the new Character-Twist Obstruction Theorem:
 *   - Theorem proved: For BH(86,6), any nontrivial character twist chi: U_d -> <zeta_6>
 *     forces r_A = A[0] (N(r_A)=1) => N(r_B) = 85 = 5*17 (not an Eisenstein norm) -> IMPOSSIBLE.
 *     Hence ONLY U_3-invariant (cA=0, cB=0) is feasible!
 *   - Conversely, for BH(94,6), 94 - 1 = 93 = 3*31 = N(4 + 7*zeta_6) IS an Eisenstein norm,
 *     so U_2-skew-antisymmetric A[-x] = -A[x] (N(r_A)=1) + U_2-sym B (N(r_B)=93) IS FEASIBLE!
 *
 * 16-thread O(m)-incremental SA with 1-orbit & 2-orbit moves + norm-pair guidance:
 *   - Part 1 (150s): BH(86,6) U_3-invariant (cA=0, cB=0), all 6 norm pairs + unconstrained norm
 *   - Part 2 (60s):  BH(94,6) U_2-skew A (A[-x]=-A[x], N=1) + U_2-sym B (N=93)
 *
 * Build: gcc -O3 -march=native -pthread -o bh86_u3_bh94_skew_sniper bh86_u3_bh94_skew_sniper.c -lm
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static int mod_pow(int base, int exp, int mod) {
    long long r = 1, b = base % mod;
    while (exp > 0) {
        if (exp & 1) r = (r * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return (int)r;
}

static const int64_t Z6_A[6] = {1, 0, -1, -1, 0, 1};
static const int64_t Z6_B[6] = {0, 1, 1, 0, -1, -1};
static int8_t DIFF_A[6][6], DIFF_B[6][6];

static void init_z6(void) {
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++) {
            int d = (i - j + 6) % 6;
            DIFF_A[i][j] = (int8_t)Z6_A[d];
            DIFF_B[i][j] = (int8_t)Z6_B[d];
        }
}

static inline int64_t eis_norm(int64_t a, int64_t b) { return a*a + a*b + b*b; }

static int verify_two_circ_bh6(int m, const uint8_t *A, const uint8_t *B) {
    int n = 2 * m;
    uint8_t *H = (uint8_t *)malloc((size_t)n * (size_t)n);
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            int dij = (j - i + m) % m, dji = (i - j + m) % m;
            H[i*n + j] = A[dij];
            H[i*n + (m+j)] = B[dij];
            H[(m+i)*n + j] = (uint8_t)((9 - B[dji]) % 6);
            H[(m+i)*n + (m+j)] = (uint8_t)((6 - A[dji]) % 6);
        }
    }
    int ok = 1;
    for (int i = 0; i < n && ok; i++) {
        for (int j = i; j < n; j++) {
            int64_t sa = 0, sb = 0;
            for (int k = 0; k < n; k++) {
                sa += DIFF_A[H[i*n+k]][H[j*n+k]];
                sb += DIFF_B[H[i*n+k]][H[j*n+k]];
            }
            if ((i == j && (sa != n || sb != 0)) || (i != j && (sa != 0 || sb != 0))) { ok = 0; break; }
        }
    }
    free(H);
    return ok;
}

/* =========================================================================
 * Part 1: Ultra-Fast U_3-Invariant BH(86,6) on 7 Representative Shifts!
 * Because A and B are U_3-invariant, PAF(u*s) == PAF(s), so we ONLY track
 * the 7 representative shifts s_0..s_6 (one per +-U_3 orbit)!
 * That makes EVERY move 3x faster AND energy E7 = sum_{r=0}^6 N(PAF(s_r))
 * (exact total E21 = 3 * E7; best so far was E7 = 3, i.e., E21 = 9)!
 * ========================================================================= */
static int g_u3_orb[14][3];
static int g_u3_reps[7];

static void init_u3_43(void) {
    int u3 = mod_pow(3, 14, 43);
    int vis[43] = {0}, no = 0;
    for (int x = 1; x < 43; x++) {
        if (vis[x]) continue;
        int y = (x * u3) % 43, z = (y * u3) % 43;
        g_u3_orb[no][0] = x; g_u3_orb[no][1] = y; g_u3_orb[no][2] = z;
        vis[x] = vis[y] = vis[z] = 1;
        no++;
    }
    /* 7 representative shifts mod +-U_3 */
    int svis[43] = {0}, nr = 0;
    for (int s = 1; s <= 21; s++) {
        if (svis[s]) continue;
        g_u3_reps[nr++] = s;
        int cur = s;
        for (int k = 0; k < 3; k++) {
            svis[cur] = 1;
            svis[43 - cur] = 1;
            cur = (cur * u3) % 43;
        }
    }
}

static inline void upd7_single(uint8_t *arr, int pos, uint8_t nv, int32_t pa[7], int32_t pb[7]) {
    uint8_t ov = arr[pos];
    if (ov == nv) return;
    for (int r = 0; r < 7; r++) {
        int s = g_u3_reps[r];
        int fwd = pos + s; if (fwd >= 43) fwd -= 43;
        int bwd = pos - s; if (bwd < 0) bwd += 43;
        uint8_t vf = arr[fwd], vb = arr[bwd];
        pa[r] += (DIFF_A[nv][vf] - DIFF_A[ov][vf]) + (DIFF_A[vb][nv] - DIFF_A[vb][ov]);
        pb[r] += (DIFF_B[nv][vf] - DIFF_B[ov][vf]) + (DIFF_B[vb][nv] - DIFF_B[vb][ov]);
    }
    arr[pos] = nv;
}

typedef struct {
    int tid;
    int64_t tNA, tNB; /* 0 = no norm penalty */
    double budget;
    volatile int *stop;
    uint64_t steps;
    int64_t best_E7;
    int hit;
    uint8_t sol_A[43], sol_B[43];
} U3Worker;

static void *u3_sniper_fn(void *arg) {
    U3Worker *w = (U3Worker *)arg;
    double t0 = wall_sec();
    uint64_t rng = 0x1122334455667788ULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL);
    #define U3RNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    w->steps = 0; w->best_E7 = 1000000000LL; w->hit = 0;
    uint8_t A[43], B[43], oA[14], oB[14];
    int32_t pa[7], pb[7];

    while (!(*w->stop) && wall_sec() - t0 < w->budget) {
        A[0] = 0; B[0] = 0;
        for (int o = 0; o < 14; o++) {
            oA[o] = (uint8_t)(U3RNG() % 6);
            oB[o] = (uint8_t)(U3RNG() % 6);
            for (int k = 0; k < 3; k++) {
                A[g_u3_orb[o][k]] = oA[o];
                B[g_u3_orb[o][k]] = oB[o];
            }
        }
        for (int r = 0; r < 7; r++) {
            int s = g_u3_reps[r];
            int32_t sa = 0, sb = 0;
            for (int x = 0; x < 43; x++) {
                int y = x + s; if (y >= 43) y -= 43;
                sa += DIFF_A[A[x]][A[y]] + DIFF_A[B[x]][B[y]];
                sb += DIFF_B[A[x]][A[y]] + DIFF_B[B[x]][B[y]];
            }
            pa[r] = sa; pb[r] = sb;
        }
        int64_t rAa = 1, rAb = 0, rBa = 1, rBb = 0;
        for (int o = 0; o < 14; o++) {
            rAa += 3 * Z6_A[oA[o]]; rAb += 3 * Z6_B[oA[o]];
            rBa += 3 * Z6_A[oB[o]]; rBb += 3 * Z6_B[oB[o]];
        }
        int64_t E7 = 0;
        for (int r = 0; r < 7; r++) E7 += eis_norm(pa[r], pb[r]);
        int64_t pen = (w->tNA > 0) ? (llabs(eis_norm(rAa, rAb) - w->tNA) + llabs(eis_norm(rBa, rBb) - w->tNB)) / 3 : 0;
        int64_t obj = E7 + pen;

        double T_start = 14.0 + 4.0 * (w->tid & 3);
        double T_end = 0.15 + 0.08 * (w->tid % 3);
        int max_steps = 400000;
        double decay = pow(T_end / T_start, 1.0 / (double)(max_steps / 512));
        double temp = T_start;

        for (int step = 0; step < max_steps; step++) {
            if ((step & 4095) == 0 && (*w->stop || wall_sec() - t0 >= w->budget)) break;
            w->steps++;

            uint64_t rv = U3RNG();
            int two_move = ((rv & 3) == 0); /* 25% simultaneous 2-orbit moves! */
            int b1 = (int)((rv >> 2) & 1), o1 = (int)((rv >> 3) % 14);
            uint8_t *arr1 = b1 ? B : A;
            uint8_t *oarr1 = b1 ? oB : oA;
            uint8_t ov1 = oarr1[o1];
            uint8_t nv1 = (uint8_t)((ov1 + 1 + ((rv >> 8) % 5)) % 6);

            int b2 = -1, o2 = -1;
            uint8_t ov2 = 0, nv2 = 0;
            uint8_t *arr2 = NULL, *oarr2 = NULL;
            if (two_move) {
                b2 = (int)((rv >> 12) & 1);
                o2 = (int)((rv >> 13) % 14);
                if (b2 == b1 && o2 == o1) two_move = 0;
                else {
                    arr2 = b2 ? B : A; oarr2 = b2 ? oB : oA;
                    ov2 = oarr2[o2];
                    nv2 = (uint8_t)((ov2 + 1 + ((rv >> 18) % 5)) % 6);
                }
            }

            for (int k = 0; k < 3; k++) upd7_single(arr1, g_u3_orb[o1][k], nv1, pa, pb);
            if (two_move) {
                for (int k = 0; k < 3; k++) upd7_single(arr2, g_u3_orb[o2][k], nv2, pa, pb);
            }

            int64_t nrAa = rAa, nrAb = rAb, nrBa = rBa, nrBb = rBb;
            if (b1 == 0) { nrAa += 3*(Z6_A[nv1]-Z6_A[ov1]); nrAb += 3*(Z6_B[nv1]-Z6_B[ov1]); }
            else         { nrBa += 3*(Z6_A[nv1]-Z6_A[ov1]); nrBb += 3*(Z6_B[nv1]-Z6_B[ov1]); }
            if (two_move) {
                if (b2 == 0) { nrAa += 3*(Z6_A[nv2]-Z6_A[ov2]); nrAb += 3*(Z6_B[nv2]-Z6_B[ov2]); }
                else         { nrBa += 3*(Z6_A[nv2]-Z6_A[ov2]); nrBb += 3*(Z6_B[nv2]-Z6_B[ov2]); }
            }

            int64_t nE7 = 0;
            for (int r = 0; r < 7; r++) nE7 += eis_norm(pa[r], pb[r]);
            int64_t npen = (w->tNA > 0) ? (llabs(eis_norm(nrAa, nrAb) - w->tNA) + llabs(eis_norm(nrBa, nrBb) - w->tNB)) / 3 : 0;
            int64_t nobj = nE7 + npen;
            int64_t dobj = nobj - obj;

            if (dobj <= 0 || ((double)(U3RNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dobj / temp)) {
                obj = nobj; E7 = nE7;
                rAa = nrAa; rAb = nrAb; rBa = nrBa; rBb = nrBb;
                oarr1[o1] = nv1;
                if (two_move) oarr2[o2] = nv2;
                if (nE7 < w->best_E7) w->best_E7 = nE7;
                if (nE7 == 0) {
                    if (verify_two_circ_bh6(43, A, B)) {
                        w->hit = 1;
                        memcpy(w->sol_A, A, 43); memcpy(w->sol_B, B, 43);
                        *w->stop = 1;
                        return NULL;
                    }
                }
            } else {
                if (two_move) {
                    for (int k = 2; k >= 0; k--) upd7_single(arr2, g_u3_orb[o2][k], ov2, pa, pb);
                }
                for (int k = 2; k >= 0; k--) upd7_single(arr1, g_u3_orb[o1][k], ov1, pa, pb);
            }
            if ((step & 511) == 511) temp *= decay;
        }
    }
    return NULL;
}

/* =========================================================================
 * Part 2: BH(94, 6) U_2-Skew A (A[-x] = -A[x], N(r_A)=1) + U_2-Sym B (N=93)
 * ========================================================================= */
static inline void upd47_single(uint8_t *arr, int pos, uint8_t nv, int32_t pa[24], int32_t pb[24]) {
    uint8_t ov = arr[pos];
    if (ov == nv) return;
    for (int s = 1; s <= 23; s++) {
        int fwd = pos + s; if (fwd >= 47) fwd -= 47;
        int bwd = pos - s; if (bwd < 0) bwd += 47;
        uint8_t vf = arr[fwd], vb = arr[bwd];
        pa[s] += (DIFF_A[nv][vf] - DIFF_A[ov][vf]) + (DIFF_A[vb][nv] - DIFF_A[vb][ov]);
        pb[s] += (DIFF_B[nv][vf] - DIFF_B[ov][vf]) + (DIFF_B[vb][nv] - DIFF_B[vb][ov]);
    }
    arr[pos] = nv;
}

typedef struct {
    int tid;
    double budget;
    volatile int *stop;
    uint64_t steps;
    int64_t best_E;
    int hit;
    uint8_t sol_A[47], sol_B[47];
} Skew94Worker;

static void *skew94_fn(void *arg) {
    Skew94Worker *w = (Skew94Worker *)arg;
    double t0 = wall_sec();
    uint64_t rng = 0xabcdef0123456789ULL ^ ((uint64_t)(w->tid + 1) * 0xbf58476d1ce4e5b9ULL);
    #define SKRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)
    w->steps = 0; w->best_E = 1000000000LL; w->hit = 0;

    uint8_t A[47], B[47];
    int32_t pa[24], pb[24];
    while (!(*w->stop) && wall_sec() - t0 < w->budget) {
        A[0] = 0; B[0] = 0;
        for (int j = 1; j <= 23; j++) {
            uint8_t va = (uint8_t)(SKRNG() % 6);
            A[j] = va; A[47 - j] = (uint8_t)((va + 3) % 6); /* -A[j] */
            uint8_t vb = (uint8_t)(SKRNG() % 6);
            B[j] = B[47 - j] = vb;
        }
        for (int s = 1; s <= 23; s++) {
            int32_t sa = 0, sb = 0;
            for (int x = 0; x < 47; x++) {
                int y = x + s; if (y >= 47) y -= 47;
                sa += DIFF_A[A[x]][A[y]] + DIFF_A[B[x]][B[y]];
                sb += DIFF_B[A[x]][A[y]] + DIFF_B[B[x]][B[y]];
            }
            pa[s] = sa; pb[s] = sb;
        }
        int64_t rBa = 0, rBb = 0;
        for (int x = 0; x < 47; x++) { rBa += Z6_A[B[x]]; rBb += Z6_B[B[x]]; }
        int64_t E = 0;
        for (int s = 1; s <= 23; s++) E += eis_norm(pa[s], pb[s]);
        int64_t obj = E + llabs(eis_norm(rBa, rBb) - 93);

        double T_start = 42.0 + 8.0 * (w->tid & 3), T_end = 0.4;
        int max_steps = 250000;
        double decay = pow(T_end / T_start, 1.0 / (double)(max_steps / 512));
        double temp = T_start;

        for (int step = 0; step < max_steps; step++) {
            if ((step & 2047) == 0 && (*w->stop || wall_sec() - t0 >= w->budget)) break;
            w->steps++;
            int blk = (int)(SKRNG() & 1);
            int orb = 1 + (int)(SKRNG() % 23);
            uint8_t *arr = blk ? B : A;
            uint8_t o1 = arr[orb], o2 = arr[47 - orb];
            uint8_t n1 = (uint8_t)((o1 + 1 + SKRNG() % 5) % 6);
            uint8_t n2 = blk ? n1 : (uint8_t)((n1 + 3) % 6);
            upd47_single(arr, orb, n1, pa, pb);
            upd47_single(arr, 47 - orb, n2, pa, pb);
            int64_t nrBa = rBa, nrBb = rBb;
            if (blk) {
                nrBa += 2 * (Z6_A[n1] - Z6_A[o1]);
                nrBb += 2 * (Z6_B[n1] - Z6_B[o1]);
            }
            int64_t nE = 0;
            for (int s = 1; s <= 23; s++) nE += eis_norm(pa[s], pb[s]);
            int64_t nobj = nE + llabs(eis_norm(nrBa, nrBb) - 93);
            int64_t dobj = nobj - obj;
            if (dobj <= 0 || ((double)(SKRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dobj / temp)) {
                obj = nobj; E = nE; rBa = nrBa; rBb = nrBb;
                if (nE < w->best_E) w->best_E = nE;
                if (nE == 0 && verify_two_circ_bh6(47, A, B)) {
                    w->hit = 1; memcpy(w->sol_A, A, 47); memcpy(w->sol_B, B, 47);
                    *w->stop = 1; return NULL;
                }
            } else {
                upd47_single(arr, 47 - orb, o2, pa, pb);
                upd47_single(arr, orb, o1, pa, pb);
            }
            if ((step & 511) == 511) temp *= decay;
        }
    }
    return NULL;
}

static void write_u8(FILE *f, const uint8_t *a, int n) {
    fputc('[', f);
    for (int i = 0; i < n; i++) { if (i) fputc(',', f); fprintf(f, "%u", (unsigned)a[i]); }
    fputc(']', f);
}

int main(int argc, char **argv) {
    const char *out = (argc > 1) ? argv[1]
        : "certificates/bh86_94_wave2b_snipe.json";
    init_z6();
    init_u3_43();

    /* Part 1: 16-thread BH(86,6) U_3-invariant (c=0) sniper (150s) */
    const int64_t pairs86[6][2] = {{7,79},{13,73},{19,67},{25,61},{37,49},{43,43}};
    volatile int stop1 = 0;
    U3Worker w1[16]; pthread_t th1[16];
    double t0 = wall_sec();
    for (int i = 0; i < 16; i++) {
        memset(&w1[i], 0, sizeof(w1[i]));
        w1[i].tid = i;
        if (i < 12) { w1[i].tNA = pairs86[i % 6][0]; w1[i].tNB = pairs86[i % 6][1]; }
        else { w1[i].tNA = 0; w1[i].tNB = 0; }
        w1[i].budget = 150.0; w1[i].stop = &stop1;
        pthread_create(&th1[i], NULL, u3_sniper_fn, &w1[i]);
    }
    uint64_t steps1 = 0; int64_t best_E7 = 1000000000LL; int hit1 = 0;
    uint8_t sA86[43] = {0}, sB86[43] = {0};
    for (int i = 0; i < 16; i++) {
        pthread_join(th1[i], NULL);
        steps1 += w1[i].steps;
        if (w1[i].best_E7 < best_E7) best_E7 = w1[i].best_E7;
        if (w1[i].hit && !hit1) { hit1 = 1; memcpy(sA86, w1[i].sol_A, 43); memcpy(sB86, w1[i].sol_B, 43); }
    }
    double sec1 = wall_sec() - t0;
    fprintf(stderr, "[BH86 U_3 (c=0) SNIPER] %.2fs, steps=%llu, best_E7=%lld (E21=%lld), hit=%d\n",
            sec1, (unsigned long long)steps1, (long long)best_E7, (long long)(3 * best_E7), hit1);

    /* Part 2: 16-thread BH(94,6) U_2-skew A + U_2-sym B (N=1,93) sniper (60s) */
    volatile int stop2 = 0;
    Skew94Worker w2[16]; pthread_t th2[16];
    t0 = wall_sec();
    for (int i = 0; i < 16; i++) {
        memset(&w2[i], 0, sizeof(w2[i]));
        w2[i].tid = i; w2[i].budget = 60.0; w2[i].stop = &stop2;
        pthread_create(&th2[i], NULL, skew94_fn, &w2[i]);
    }
    uint64_t steps2 = 0; int64_t best_E94 = 1000000000LL; int hit2 = 0;
    uint8_t sA94[47] = {0}, sB94[47] = {0};
    for (int i = 0; i < 16; i++) {
        pthread_join(th2[i], NULL);
        steps2 += w2[i].steps;
        if (w2[i].best_E < best_E94) best_E94 = w2[i].best_E;
        if (w2[i].hit && !hit2) { hit2 = 1; memcpy(sA94, w2[i].sol_A, 47); memcpy(sB94, w2[i].sol_B, 47); }
    }
    double sec2 = wall_sec() - t0;
    fprintf(stderr, "[BH94 U_2-skew(A)+sym(B) (1,93) SNIPER] %.2fs, steps=%llu, best_E=%lld, hit=%d\n",
            sec2, (unsigned long long)steps2, (long long)best_E94, hit2);

    FILE *f = fopen(out, "w");
    fprintf(f, "{\n  \"bh86_u3_c0_sniper\": {\"sec\": %.3f, \"steps\": %llu, \"best_E7\": %lld, \"best_E21\": %lld, \"hit\": %s",
            sec1, (unsigned long long)steps1, (long long)best_E7, (long long)(3*best_E7), hit1 ? "true" : "false");
    if (hit1) {
        fprintf(f, ", \"A\": "); write_u8(f, sA86, 43);
        fprintf(f, ", \"B\": "); write_u8(f, sB86, 43);
    }
    fprintf(f, "},\n  \"bh94_skew_sym_sniper\": {\"sec\": %.3f, \"steps\": %llu, \"best_E\": %lld, \"hit\": %s",
            sec2, (unsigned long long)steps2, (long long)best_E94, hit2 ? "true" : "false");
    if (hit2) {
        fprintf(f, ", \"A\": "); write_u8(f, sA94, 47);
        fprintf(f, ", \"B\": "); write_u8(f, sB94, 47);
    }
    fprintf(f, "}\n}\n");
    fclose(f);
    return 0;
}
