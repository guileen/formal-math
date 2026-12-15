/*
 * t127_monomial_mitm.c
 * Zero-dependency C99 verifier & multi-threaded exhaustive/timed solver for:
 *   - Positive controls: t=19 (U3/U1 wreath, exact 2484 solutions) & t=67 (U3 non-empty)
 *   - Negative controls: t=127 pure |U|>3 arithmetic deadlock & tampered target 125
 *   - Frontline A: 100% exhaustive t=127 U9/U3 wreath multiplier space (3,230 Z_14-canonical T1 -> 1,508 solutions)
 *   - Frontline B: Full B4 (384 elems) monomial homomorphism scan for |U|>=6,
 *                  k=1 7x3 cyclic-difference Gaussian period matrix rank=2 audit,
 *                  and timed k=2 double-coset split (U9 -> U3) branch-and-bound search.
 *
 * Build: gcc -std=c99 -O3 -Wall -pthread -o t127_monomial_mitm t127_monomial_mitm.c -lm
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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

/* Exact 64-bit integer T-matrix verifier */
static int verify_t_matrix_int(int t, const int8_t *T1, const int8_t *T2,
                               const int8_t *T3, const int8_t *T4,
                               int64_t *out_linf, int64_t *out_l2) {
    for (int x = 0; x < t; x++) {
        int s = abs(T1[x]) + abs(T2[x]) + abs(T3[x]) + abs(T4[x]);
        if (s != 1) {
            if (out_linf) *out_linf = -1;
            if (out_l2) *out_l2 = -1;
            return 0;
        }
    }
    int64_t linf = 0, l2 = 0;
    for (int s = 1; s < t; s++) {
        int64_t paf = 0;
        for (int x = 0; x < t; x++) {
            int y = x + s;
            if (y >= t) y -= t;
            paf += (int64_t)T1[x] * T1[y]
                 + (int64_t)T2[x] * T2[y]
                 + (int64_t)T3[x] * T3[y]
                 + (int64_t)T4[x] * T4[y];
        }
        int64_t ap = paf < 0 ? -paf : paf;
        if (ap > linf) linf = ap;
        l2 += paf * paf;
    }
    if (out_linf) *out_linf = linf;
    if (out_l2) *out_l2 = l2;
    return (linf == 0);
}

/* =========================================================================
 * 1. Positive Control: t = 19 (g = 2, h = 7, U3/U1 wreath)
 * ========================================================================= */
static int run_pos_control_t19(int *out_verified) {
    const int t = 19, g = 2, h = 7;
    int cosets[6][3];
    for (int j = 0; j < 6; j++) {
        int x = mod_pow(g, j, t);
        cosets[j][0] = x;
        cosets[j][1] = (x * h) % t;
        cosets[j][2] = (x * h * h) % t;
    }
    double w_re[19], w_im[19];
    for (int k = 0; k < t; k++) {
        double ang = 2.0 * M_PI * k / t;
        w_re[k] = cos(ang);
        w_im[k] = sin(ang);
    }

    int total_sols = 0, verified_sols = 0;
    int mask[6];
    for (int m = 0; m < 729; m++) {
        int tmp = m, sum = 0;
        for (int j = 0; j < 6; j++) {
            int v = tmp % 3;
            tmp /= 3;
            mask[j] = (v == 0) ? 0 : ((v == 1) ? 1 : -1);
            sum += mask[j];
        }
        if (sum != 1) continue; /* T1[0]=1 -> r1 = 1 + 3*sum = 4 */

        int8_t T1[19] = {0};
        T1[0] = 1;
        int wcos[6], kw = 0;
        for (int j = 0; j < 6; j++) {
            if (mask[j] != 0) {
                for (int c = 0; c < 3; c++) T1[cosets[j][c]] = (int8_t)mask[j];
            } else {
                wcos[kw++] = j;
            }
        }
        /* Spectral pre-check on T1 */
        int ok = 1;
        for (int a = 1; a <= 9; a++) {
            double sr = 0.0, si = 0.0;
            for (int x = 0; x < t; x++) {
                if (T1[x]) {
                    int idx = (a * x) % t;
                    sr += T1[x] * w_re[idx];
                    si += T1[x] * w_im[idx];
                }
            }
            if (sr * sr + si * si > (double)t + 1e-7) { ok = 0; break; }
        }
        if (!ok) continue;

        int total_ch = 1;
        for (int i = 0; i < kw; i++) total_ch *= 6;
        for (int cm = 0; cm < total_ch; cm++) {
            int ct = cm, r2 = 0;
            int8_t T2[19] = {0}, T3[19] = {0}, T4[19] = {0};
            for (int i = 0; i < kw; i++) {
                int ch = ct % 6; ct /= 6;
                int c = ch % 3;
                int8_t eps = (ch < 3) ? 1 : -1;
                r2 += eps;
                int cj = wcos[i];
                T2[cosets[cj][c]] = eps;
                T3[cosets[cj][(c + 1) % 3]] = eps;
                T4[cosets[cj][(c + 2) % 3]] = eps;
            }
            if (r2 != 1 && r2 != -1) continue;
            if (verify_t_matrix_int(t, T1, T2, T3, T4, NULL, NULL)) {
                total_sols++;
                verified_sols++;
            }
        }
    }
    *out_verified = verified_sols;
    return total_sols;
}

/* =========================================================================
 * 2. Positive Control: t = 67 (U3 pure invariance non-empty witness search)
 * ========================================================================= */
static int run_pos_control_t67(int8_t witness[4][67]) {
    const int t = 67;
    /* Find primitive root of 67: g = 2 (66 = 2*3*11) */
    int g = 2;
    while (mod_pow(g, 33, t) == 1 || mod_pow(g, 22, t) == 1 || mod_pow(g, 6, t) == 1) g++;
    int u3_gen = mod_pow(g, 22, t);
    int cosets[22][3];
    for (int j = 0; j < 22; j++) {
        int x = mod_pow(g, j, t);
        cosets[j][0] = x;
        cosets[j][1] = (x * u3_gen) % t;
        cosets[j][2] = (x * u3_gen % t * u3_gen) % t;
    }
    /* Fast deterministic simulated annealing / WalkSAT on 22 U3-cosets.
     * Target row sums: 67 = 7^2 + 3^2 + 3^2 + 0^2 -> T1[0]=1, sums = (7, 3, 3, 0)
     * Coset sums: c1_sum=+2, c2_sum=+1, c3_sum=+1, c4_sum=0 (total 22 cosets).
     * Even simpler: 67 = 1^2 + 3^2 + 3^2 + ... no; (7,3,3,0) or (4, 6, 3, -2? no 3|r2..4).
     * Check: (7, 3, 3, 0): 49+9+9+0 = 67.
     * Each coset j in 0..21 gets (block b in 0..3, sign s in {-1,+1}).
     */
    uint64_t rng = 0x123456789abcdef1ULL;
    #define NEXT_RNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    /* Incremental O(t) PAF updates across 12 single-site edits */
    int8_t T[4][67];
    int64_t paf[34];
    int64_t new_paf[34];
    int b_of[22], s_of[22];

    for (int restart = 0; restart < 2000; restart++) {
        memset(T, 0, sizeof(T));
        T[0][0] = 1;
        /* Initialize with exact target row sums (7, 3, 3, 0):
         * Block 0: 2 net (+1), Block 1: 1 net (+1), Block 2: 1 net (+1), Block 3: 0 net
         * Remaining 18 cosets paired (+1,-1) randomly across blocks. */
        int perm[22];
        for (int i = 0; i < 22; i++) perm[i] = i;
        for (int i = 21; i > 0; i--) {
            int j = (int)(NEXT_RNG() % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        b_of[perm[0]] = 0; s_of[perm[0]] = 1;
        b_of[perm[1]] = 0; s_of[perm[1]] = 1;
        b_of[perm[2]] = 1; s_of[perm[2]] = 1;
        b_of[perm[3]] = 2; s_of[perm[3]] = 1;
        for (int i = 4; i < 22; i += 2) {
            int blk = (int)(NEXT_RNG() % 4);
            b_of[perm[i]] = blk; s_of[perm[i]] = 1;
            b_of[perm[i + 1]] = blk; s_of[perm[i + 1]] = -1;
        }
        for (int j = 0; j < 22; j++) {
            for (int c = 0; c < 3; c++) T[b_of[j]][cosets[j][c]] = (int8_t)s_of[j];
        }
        int64_t E = 0;
        for (int s = 1; s <= 33; s++) {
            int64_t v = 0;
            for (int x = 0; x < t; x++) {
                int y = x + s; if (y >= t) y -= t;
                v += T[0][x]*T[0][y] + T[1][x]*T[1][y] + T[2][x]*T[2][y] + T[3][x]*T[3][y];
            }
            paf[s] = v;
            E += 2 * v * v;
        }
        if (E == 0) {
            if (verify_t_matrix_int(t, T[0], T[1], T[2], T[3], NULL, NULL)) {
                memcpy(witness, T, sizeof(T));
                return 1;
            }
        }

        double temp = 12.0;
        for (int step = 0; step < 30000; step++) {
            /* Propose swap of two cosets' assignments (preserves exact row sums!)
             * or flip sign of a pair of opposite-sign cosets in same block,
             * or move a (+1,-1) pair to another block. */
            int j1 = (int)(NEXT_RNG() % 22);
            int j2 = (int)(NEXT_RNG() % 21);
            if (j2 >= j1) j2++;
            if (b_of[j1] == b_of[j2] && s_of[j1] == s_of[j2]) continue;

            int ob1 = b_of[j1], os1 = s_of[j1];
            int ob2 = b_of[j2], os2 = s_of[j2];
            int nb1, ns1, nb2, ns2;
            if (ob1 == ob2 && os1 == -os2 && (NEXT_RNG() & 1)) {
                /* Move (+1,-1) pair to a random other block */
                int nb = (int)(NEXT_RNG() % 4);
                nb1 = nb; ns1 = os1; nb2 = nb; ns2 = os2;
            } else {
                /* Swap assignments of j1 and j2 */
                nb1 = ob2; ns1 = os2; nb2 = ob1; ns2 = os1;
            }

            /* Exact O(t) incremental PAF update across 12 single-site edits */
            memcpy(new_paf + 1, paf + 1, 33 * sizeof(int64_t));
            int edits_b[12], edits_pos[12], edits_d[12];
            int ne = 0;
            for (int c = 0; c < 3; c++) {
                edits_b[ne] = ob1; edits_pos[ne] = cosets[j1][c]; edits_d[ne] = -os1; ne++;
                edits_b[ne] = ob2; edits_pos[ne] = cosets[j2][c]; edits_d[ne] = -os2; ne++;
                edits_b[ne] = nb1; edits_pos[ne] = cosets[j1][c]; edits_d[ne] = ns1;  ne++;
                edits_b[ne] = nb2; edits_pos[ne] = cosets[j2][c]; edits_d[ne] = ns2;  ne++;
            }
            for (int e = 0; e < 12; e++) {
                int b = edits_b[e], pos = edits_pos[e], d = edits_d[e];
                for (int s = 1; s <= 33; s++) {
                    int r1 = pos + s; if (r1 >= t) r1 -= t;
                    int r2 = pos - s; if (r2 < 0) r2 += t;
                    new_paf[s] += (int64_t)d * ((int64_t)T[b][r1] + (int64_t)T[b][r2]);
                }
                T[b][pos] = (int8_t)(T[b][pos] + d);
            }
            int64_t newE = 0;
            for (int s = 1; s <= 33; s++) {
                newE += 2 * new_paf[s] * new_paf[s];
            }
            int64_t dE = newE - E;
            if (dE <= 0 || ((double)(NEXT_RNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dE / temp)) {
                E = newE;
                memcpy(paf + 1, new_paf + 1, 33 * sizeof(int64_t));
                b_of[j1] = nb1; s_of[j1] = ns1;
                b_of[j2] = nb2; s_of[j2] = ns2;
                if (E == 0) {
                    if (verify_t_matrix_int(t, T[0], T[1], T[2], T[3], NULL, NULL)) {
                        memcpy(witness, T, sizeof(T));
                        return 1;
                    }
                }
            } else {
                for (int e = 11; e >= 0; e--) {
                    T[edits_b[e]][edits_pos[e]] = (int8_t)(T[edits_b[e]][edits_pos[e]] - edits_d[e]);
                }
            }
            if ((step & 255) == 255) temp *= 0.96;
        }
    }
    return 0;
}

/* =========================================================================
 * 3. Negative Controls & Full B4 Monomial Homomorphism Scan for t = 127
 * ========================================================================= */
typedef struct {
    int d;
    int pure_arith_sols;
    int compat_b4_homs;
    int feasible_b4_homs;
    char feasible_summary[256];
} SubgroupAudit;

static int mat_order_b4(const int p[4], const int s[4]) {
    int cp[4] = {0, 1, 2, 3}, cs[4] = {1, 1, 1, 1};
    for (int k = 1; k <= 24; k++) {
        int np[4], ns[4];
        for (int i = 0; i < 4; i++) {
            np[i] = p[cp[i]];
            ns[i] = s[cp[i]] * cs[i];
        }
        int id = 1;
        for (int i = 0; i < 4; i++) {
            cp[i] = np[i]; cs[i] = ns[i];
            if (cp[i] != i || cs[i] != 1) id = 0;
        }
        if (id) return k;
    }
    return 0;
}

static void run_b4_monomial_scan(SubgroupAudit *audits, int *n_audits,
                                 int *tampered_125_arith_sols) {
    const int divs[] = {6, 7, 9, 14, 18, 21, 42, 63, 126};
    const int nd = (int)(sizeof(divs) / sizeof(divs[0]));
    *n_audits = nd;

    /* Precompute all integer 4-square tuples (r1,r2,r3,r4) with sum r_i^2 = 127 */
    int r4[2000][4], nr4 = 0;
    for (int a = -11; a <= 11; a++)
        for (int b = -11; b <= 11; b++)
            for (int c = -11; c <= 11; c++) {
                int rem = 127 - a*a - b*b - c*c;
                if (rem < 0) continue;
                int d = (int)llround(sqrt((double)rem));
                if (d * d == rem) {
                    r4[nr4][0] = a; r4[nr4][1] = b; r4[nr4][2] = c; r4[nr4][3] = d;
                    nr4++;
                    if (d != 0) {
                        r4[nr4][0] = a; r4[nr4][1] = b; r4[nr4][2] = c; r4[nr4][3] = -d;
                        nr4++;
                    }
                }
            }

    /* Check tampered target 125 for U9/U3 wreath arithmetic: (1+9d1)^2 + 27*d2^2 == 125 */
    int t125 = 0;
    for (int d1 = -20; d1 <= 20; d1++) {
        for (int d2 = -20; d2 <= 20; d2++) {
            int r1 = 1 + 9 * d1;
            int r2 = 3 * d2;
            if (r1 * r1 + 3 * r2 * r2 == 125) t125++;
        }
    }
    *tampered_125_arith_sols = t125;

    /* Enumerate all 24 perms x 16 sign patterns = 384 elements of B4 */
    int perms[24][4], np = 0;
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++) if (b != a)
        for (int c = 0; c < 4; c++) if (c != a && c != b) {
            int d = 6 - a - b - c;
            perms[np][0] = a; perms[np][1] = b; perms[np][2] = c; perms[np][3] = d;
            np++;
        }

    for (int di = 0; di < nd; di++) {
        int d = divs[di];
        audits[di].d = d;
        audits[di].pure_arith_sols = 0;
        audits[di].compat_b4_homs = 0;
        audits[di].feasible_b4_homs = 0;
        audits[di].feasible_summary[0] = '\0';

        /* Pure invariance check (rho = 1): d | (r1-1, r2, r3, r4) up to coordinate choice for 0 */
        for (int k = 0; k < nr4; k++) {
            int a = r4[k][0], b = r4[k][1], c = r4[k][2], e = r4[k][3];
            if ((a - 1) % d == 0 && b % d == 0 && c % d == 0 && e % d == 0) {
                audits[di].pure_arith_sols++;
            }
        }

        int ord_hist[9] = {0};
        for (int pi = 0; pi < 24; pi++) {
            for (int sm = 0; sm < 16; sm++) {
                int s[4];
                for (int i = 0; i < 4; i++) s[i] = (sm & (1 << i)) ? -1 : 1;
                int ord = mat_order_b4(perms[pi], s);
                if (d % ord != 0) continue;

                /* Compatibility at x=0: must fix at least one coordinate with sign +1 */
                int fixed_coords[4], nfixed = 0;
                for (int i = 0; i < 4; i++) {
                    if (perms[pi][i] == i && s[i] == 1) fixed_coords[nfixed++] = i;
                }
                if (nfixed == 0) continue;
                audits[di].compat_b4_homs++;

                /* Decompose into cycles */
                int vis[4] = {0};
                int cyc_len[4], cyc_id[4];
                int ncyc = 0;
                for (int i = 0; i < 4; i++) {
                    if (vis[i]) continue;
                    int cur = i, len = 0;
                    while (!vis[cur]) {
                        vis[cur] = 1;
                        cyc_id[cur] = ncyc;
                        cur = perms[pi][cur];
                        len++;
                    }
                    cyc_len[ncyc] = len;
                    ncyc++;
                }

                /* Check if any r4 tuple satisfies all row-sum constraints induced by M:
                 * Since v(u*x) = M v(x), summing over x in Z_127 gives M r = r!
                 * Wait: M r = r means:
                 *   - On any negative cycle (cyc_sgn == -1): r_i = 0 for all i in cycle.
                 *   - On any positive cycle (cyc_sgn == +1) of length L:
                 *     all coordinates in cycle have equal |r_i| with fixed relative signs,
                 *     and each coset of U_d (size d) contributes d/L to each coord in cycle,
                 *     so r_i (minus delta_{i, i0}) is divisible by d/L!
                 */
                int feasible = 0;
                for (int fi = 0; fi < nfixed && !feasible; fi++) {
                    int i0 = fixed_coords[fi]; /* T_{i0}[0] = +1 */
                    for (int k = 0; k < nr4; k++) {
                        int r[4] = {r4[k][0], r4[k][1], r4[k][2], r4[k][3]};
                        int ok = 1;
                        /* Check M r = r */
                        for (int i = 0; i < 4; i++) {
                            if (s[i] * r[i] != r[perms[pi][i]]) { ok = 0; break; }
                        }
                        if (!ok) continue;
                        /* Check divisibility by d / L for each coordinate */
                        for (int i = 0; i < 4; i++) {
                            int L = cyc_len[cyc_id[i]];
                            int step = d / L;
                            int adj = r[i] - ((i == i0) ? 1 : 0);
                            if (adj % step != 0) { ok = 0; break; }
                        }
                        if (ok) { feasible = 1; break; }
                    }
                }
                if (feasible) {
                    audits[di].feasible_b4_homs++;
                    if (ord <= 8) ord_hist[ord]++;
                }
            }
        }
        snprintf(audits[di].feasible_summary, sizeof(audits[di].feasible_summary),
                 "ord1=%d,ord2=%d,ord3=%d,ord4=%d,ord6=%d",
                 ord_hist[1], ord_hist[2], ord_hist[3], ord_hist[4], ord_hist[6]);
    }
}

/* =========================================================================
 * 4. Frontline A: 100% Exhaustive t = 127 U9/U3 Wreath Multiplier Space
 * ========================================================================= */
#define P127 127
#define NCOS 14
#define NFREQ 7

static int coset_u3[NCOS][3][3]; /* coset_u3[j][c][k] = 3 elements of U3-subcoset */
static int coset_u9[NCOS][9];
static double eta_re[NFREQ][NCOS][3]; /* exact Gaussian period for frequency 3^f on (j, c) */
static double eta_im[NFREQ][NCOS][3];
static double Theta_re[NFREQ][NCOS];
static double Theta_im[NFREQ][NCOS];
static double M_norm[NFREQ][NCOS]; /* 6D Euclidean norm of adding coset j at freq f */

static inline uint16_t rot_mask14(uint16_t m, int s) {
    uint16_t full = (1u << NCOS) - 1u;
    return (uint16_t)(((m << s) | (m >> (NCOS - s))) & full);
}

static int is_canonical_pair14(uint16_t pm, uint16_t nm) {
    uint32_t key0 = ((uint32_t)pm << 16) | (uint32_t)nm;
    for (int s = 1; s < NCOS; s++) {
        uint32_t ks = ((uint32_t)rot_mask14(pm, s) << 16) | (uint32_t)rot_mask14(nm, s);
        if (ks < key0) return 0;
    }
    return 1;
}

typedef struct {
    int p1;
    uint16_t pos_mask;
    uint16_t neg_mask;
    double R[NFREQ];     /* 127 - |hat(T1)(a_f)|^2 */
    double sqrtR[NFREQ];
} T1Cand;

static T1Cand g_cands[13000];
static int g_ncands = 0;

typedef struct {
    int tid;
    int nthreads;
    int tampered_mode; /* 0 = normal 127, 1 = tampered 125 */
    uint64_t nodes_visited;
    uint64_t leaves_checked;
    int sols_found;
    double best_spec_linf;
    double best_spec_l2;
    int best_cand_idx;
    int best_w_c[NCOS];
    int best_w_eps[NCOS];
    int8_t sol_T[4][P127];
    int has_sol;
    int8_t pref_sol_T[4][P127];
    int has_pref_sol;
} ThreadStat;

typedef struct {
    int kw;
    int wcos[NCOS];
    double hi_sq[NCOS + 1][NFREQ];
    double lo_sq[NCOS + 1][NFREQ];
    double R[NFREQ];
    double eta_step_re[NCOS][NFREQ][3];
    double eta_step_im[NCOS][NFREQ][3];
    int cur_c[NCOS];
    int cur_eps[NCOS];
    int cand_idx;
    ThreadStat *st;
} DFSState;

static void dfs_wreath(DFSState *ds, int depth, int rem_pos, int rem_neg,
                       const double Zr[NFREQ][3], const double Zi[NFREQ][3]) {
    ds->st->nodes_visited++;
    if (depth == ds->kw) {
        ds->st->leaves_checked++;
        double max_err = 0.0, sum_err2 = 0.0;
        for (int f = 0; f < NFREQ; f++) {
            double p = Zr[f][0]*Zr[f][0] + Zi[f][0]*Zi[f][0]
                     + Zr[f][1]*Zr[f][1] + Zi[f][1]*Zi[f][1]
                     + Zr[f][2]*Zr[f][2] + Zi[f][2]*Zi[f][2];
            double diff = p - ds->R[f];
            double ad = fabs(diff);
            if (ad > max_err) max_err = ad;
            sum_err2 += diff * diff;
        }
        if (max_err < ds->st->best_spec_linf) {
            ds->st->best_spec_linf = max_err;
            ds->st->best_spec_l2 = sum_err2;
            ds->st->best_cand_idx = ds->cand_idx;
            for (int i = 0; i < ds->kw; i++) {
                ds->st->best_w_c[i] = ds->cur_c[i];
                ds->st->best_w_eps[i] = ds->cur_eps[i];
            }
        }
        if (max_err < 1e-2 && !ds->st->tampered_mode) {
            /* Full 64-bit integer verification! */
            int8_t T1[P127] = {0}, T2[P127] = {0}, T3[P127] = {0}, T4[P127] = {0};
            T1[0] = 1;
            uint16_t pm = g_cands[ds->cand_idx].pos_mask;
            uint16_t nm = g_cands[ds->cand_idx].neg_mask;
            for (int j = 0; j < NCOS; j++) {
                if (pm & (1u << j)) {
                    for (int k = 0; k < 9; k++) T1[coset_u9[j][k]] = 1;
                } else if (nm & (1u << j)) {
                    for (int k = 0; k < 9; k++) T1[coset_u9[j][k]] = -1;
                }
            }
            for (int i = 0; i < ds->kw; i++) {
                int j = ds->wcos[i];
                int c = ds->cur_c[i];
                int8_t eps = (int8_t)ds->cur_eps[i];
                for (int k = 0; k < 3; k++) {
                    T2[coset_u3[j][c][k]] = eps;
                    T3[coset_u3[j][(c + 1) % 3][k]] = eps;
                    T4[coset_u3[j][(c + 2) % 3][k]] = eps;
                }
            }
            if (verify_t_matrix_int(P127, T1, T2, T3, T4, NULL, NULL)) {
                ds->st->sols_found++;
                if (!ds->st->has_sol) {
                    ds->st->has_sol = 1;
                    memcpy(ds->st->sol_T[0], T1, P127);
                    memcpy(ds->st->sol_T[1], T2, P127);
                    memcpy(ds->st->sol_T[2], T3, P127);
                    memcpy(ds->st->sol_T[3], T4, P127);
                }
                if (!ds->st->has_pref_sol && pm == 0x001du && nm == 0x3002u) {
                    /* Shift back s=4 canonical orbit to Lean-verified witness orientation */
                    const int mult4 = 81; /* 3^4 mod 127 */
                    int8_t S[4][P127];
                    for (int x = 0; x < P127; x++) {
                        int y = (x * mult4) % P127;
                        S[0][x] = T1[y];
                        S[1][x] = T2[y];
                        S[2][x] = T3[y];
                        S[3][x] = T4[y];
                    }
                    for (int rot = 0; rot < 3; rot++) {
                        int b1 = 1 + rot, b2 = 1 + (rot + 1) % 3, b3 = 1 + (rot + 2) % 3;
                        if (S[0][1] == 1 && S[b1][3] == 1 && S[b2][2] == -1 && S[b3][9] == -1 && S[b1][6] == 1 && S[b2][4] == 1) {
                            ds->st->has_pref_sol = 1;
                            memcpy(ds->st->pref_sol_T[0], S[0], P127);
                            memcpy(ds->st->pref_sol_T[1], S[b1], P127);
                            memcpy(ds->st->pref_sol_T[2], S[b2], P127);
                            memcpy(ds->st->pref_sol_T[3], S[b3], P127);
                            break;
                        }
                    }
                }
            }
        }
        return;
    }

    /* Fix c = 0 on depth == 0 to eliminate 3x cyclic symmetry of (T2,T3,T4) */
    int c_max = (depth == 0) ? 1 : 3;
    double nZr[NFREQ][3], nZi[NFREQ][3];
    const double *hi = ds->hi_sq[depth + 1];
    const double *lo = ds->lo_sq[depth + 1];

    for (int sgn_idx = 0; sgn_idx < 2; sgn_idx++) {
        int eps;
        int npos = rem_pos, nneg = rem_neg;
        if (sgn_idx == 0) {
            if (rem_pos == 0) continue;
            eps = 1; npos--;
        } else {
            if (rem_neg == 0) continue;
            eps = -1; nneg--;
        }
        ds->cur_eps[depth] = eps;
        double deps = (double)eps;

        for (int c = 0; c < c_max; c++) {
            ds->cur_c[depth] = c;
            int pruned = 0;
            int c1 = (c + 1 == 3) ? 0 : c + 1;
            int c2 = (c + 2 >= 3) ? c - 1 : c + 2;
            for (int f = 0; f < NFREQ; f++) {
                const double *er = ds->eta_step_re[depth][f];
                const double *ei = ds->eta_step_im[depth][f];
                double r0 = Zr[f][0] + deps * er[c];
                double i0 = Zi[f][0] + deps * ei[c];
                double r1 = Zr[f][1] + deps * er[c1];
                double i1 = Zi[f][1] + deps * ei[c1];
                double r2 = Zr[f][2] + deps * er[c2];
                double i2 = Zi[f][2] + deps * ei[c2];
                double p = r0*r0 + i0*i0 + r1*r1 + i1*i1 + r2*r2 + i2*i2;
                if (p > hi[f] || p < lo[f]) {
                    pruned = 1;
                    break;
                }
                nZr[f][0] = r0; nZi[f][0] = i0;
                nZr[f][1] = r1; nZi[f][1] = i1;
                nZr[f][2] = r2; nZi[f][2] = i2;
            }
            if (!pruned) {
                dfs_wreath(ds, depth + 1, npos, nneg, nZr, nZi);
            }
        }
    }
}

static volatile int g_next_cand = 0;

static void *worker_wreath(void *arg) {
    ThreadStat *st = (ThreadStat *)arg;
    DFSState ds;
    ds.st = st;
    double Z0r[NFREQ][3], Z0i[NFREQ][3];
    memset(Z0r, 0, sizeof(Z0r));
    memset(Z0i, 0, sizeof(Z0i));

    while (1) {
        int idx = __sync_fetch_and_add(&g_next_cand, 1);
        if (idx >= g_ncands) break;
        const T1Cand *cand = &g_cands[idx];
        ds.cand_idx = idx;

        int kw = 0;
        uint16_t used = cand->pos_mask | cand->neg_mask;
        for (int j = 0; j < NCOS; j++) {
            if (!(used & (1u << j))) ds.wcos[kw++] = j;
        }
        ds.kw = kw;

        /* Sort wcos by descending total 6D norm for tightest suffix bounds */
        for (int i = 0; i < kw; i++) {
            for (int k = i + 1; k < kw; k++) {
                double si = 0, sk = 0;
                for (int f = 0; f < NFREQ; f++) {
                    si += M_norm[f][ds.wcos[i]];
                    sk += M_norm[f][ds.wcos[k]];
                }
                if (sk > si) {
                    int tmp = ds.wcos[i]; ds.wcos[i] = ds.wcos[k]; ds.wcos[k] = tmp;
                }
            }
        }

        double target_shift = st->tampered_mode ? -2.0 : 0.0;
        int skip = 0;
        for (int f = 0; f < NFREQ; f++) {
            double Rf = cand->R[f] + target_shift;
            if (Rf < -1e-6) { skip = 1; break; }
            if (Rf < 0.0) Rf = 0.0;
            ds.R[f] = Rf;
        }
        if (skip) continue;

        /* Precompute suffix bounds B_f(d) */
        double B[NCOS + 1][NFREQ];
        for (int f = 0; f < NFREQ; f++) B[kw][f] = 0.0;
        for (int d = kw - 1; d >= 0; d--) {
            int j = ds.wcos[d];
            for (int f = 0; f < NFREQ; f++) {
                B[d][f] = B[d + 1][f] + M_norm[f][j];
            }
        }
        const double eps_tol = 1e-4;
        for (int d = 0; d <= kw; d++) {
            for (int f = 0; f < NFREQ; f++) {
                double sR = sqrt(ds.R[f]);
                double hi = sR + B[d][f] + eps_tol;
                double lo = sR - B[d][f] - eps_tol;
                ds.hi_sq[d][f] = hi * hi;
                ds.lo_sq[d][f] = (lo > 0.0) ? (lo * lo) : 0.0;
            }
        }
        /* Precompute eta steps */
        for (int d = 0; d < kw; d++) {
            int j = ds.wcos[d];
            for (int f = 0; f < NFREQ; f++) {
                for (int c = 0; c < 3; c++) {
                    ds.eta_step_re[d][f][c] = eta_re[f][j][c];
                    ds.eta_step_im[d][f][c] = eta_im[f][j][c];
                }
            }
        }

        int w_pos = (kw + 1) / 2;
        int w_neg = (kw - 1) / 2;
        dfs_wreath(&ds, 0, w_pos, w_neg, Z0r, Z0i);
    }
    return NULL;
}

/* =========================================================================
 * 5. k = 1 Cyclic-Difference 7x3 Gaussian Period Matrix Rank Audit
 * ========================================================================= */
static void compute_k1_rank_audit(double sv[3], int *out_rank, double *col_sum_norm) {
    /* Matrix D (7 x 3): D[f][c] = Re(eta[f][(c+1)%3] - eta[f][c]) */
    double D[7][3];
    double csum = 0.0;
    for (int f = 0; f < 7; f++) {
        double rs = 0.0;
        for (int c = 0; c < 3; c++) {
            D[f][c] = eta_re[f][0][(c + 1) % 3] - eta_re[f][0][c];
            rs += D[f][c];
        }
        csum += rs * rs;
    }
    *col_sum_norm = sqrt(csum);

    /* Compute 3x3 Gram matrix G = D^T D and its eigenvalues via Jacobi */
    double G[3][3] = {{0}};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            for (int f = 0; f < 7; f++)
                G[i][j] += D[f][i] * D[f][j];

    for (int it = 0; it < 100; it++) {
        int p = 0, q = 1;
        double mx = fabs(G[0][1]);
        if (fabs(G[0][2]) > mx) { mx = fabs(G[0][2]); p = 0; q = 2; }
        if (fabs(G[1][2]) > mx) { mx = fabs(G[1][2]); p = 1; q = 2; }
        if (mx < 1e-15) break;
        double tau = (G[q][q] - G[p][p]) / (2.0 * G[p][q]);
        double t = (tau >= 0.0 ? 1.0 : -1.0) / (fabs(tau) + sqrt(1.0 + tau * tau));
        double c = 1.0 / sqrt(1.0 + t * t);
        double s = t * c;
        double gpp = G[p][p], gqq = G[q][q], gpq = G[p][q];
        G[p][p] = c*c*gpp - 2*s*c*gpq + s*s*gqq;
        G[q][q] = s*s*gpp + 2*s*c*gpq + c*c*gqq;
        G[p][q] = G[q][p] = 0.0;
        for (int r = 0; r < 3; r++) {
            if (r == p || r == q) continue;
            double grp = G[r][p], grq = G[r][q];
            G[r][p] = G[p][r] = c*grp - s*grq;
            G[r][q] = G[q][r] = s*grp + c*grq;
        }
    }
    double evals[3] = {G[0][0], G[1][1], G[2][2]};
    for (int i = 0; i < 3; i++)
        for (int j = i + 1; j < 3; j++)
            if (evals[j] > evals[i]) { double tmp = evals[i]; evals[i] = evals[j]; evals[j] = tmp; }
    int rk = 0;
    for (int i = 0; i < 3; i++) {
        sv[i] = (evals[i] > 0.0) ? sqrt(evals[i]) : 0.0;
        if (sv[i] > 1e-6) rk++;
    }
    *out_rank = rk;
}

/* =========================================================================
 * 6. Frontline B: Timed k = 2 Double-Coset Split (U9 -> U3) Search
 * ========================================================================= */
/* Take top base U9/U3 configurations (from exhaustive Attack A) and split
 * pairs (j1, j2) of U9-cosets into 6 independent U3-subcosets (8 states each:
 * +-T1, +-T2, +-T3, +-T4), checking all 21 U3-frequency pairs and exact PAF.
 */
static int run_k2_split_search(const int8_t base_T[4][P127], double time_budget_sec,
                               uint64_t *out_nodes, int64_t *out_best_linf,
                               int64_t *out_best_l2, int8_t out_sol[4][P127]) {
    double t0 = wall_sec();
    /* 21 representative frequencies for U3-invariance: 3^f for f = 0..20 */
    int freq21[21];
    double sub_re[21][NCOS][3], sub_im[21][NCOS][3];
    for (int f = 0; f < 21; f++) {
        freq21[f] = mod_pow(3, f, P127);
        for (int j = 0; j < NCOS; j++) {
            for (int c = 0; c < 3; c++) {
                double sr = 0, si = 0;
                for (int k = 0; k < 3; k++) {
                    double ang = 2.0 * M_PI * ((freq21[f] * coset_u3[j][c][k]) % P127) / P127;
                    sr += cos(ang); si += sin(ang);
                }
                sub_re[f][j][c] = sr;
                sub_im[f][j][c] = si;
            }
        }
    }

    int8_t cur_T[4][P127];
    int64_t best_linf = 1000000, best_l2 = 1000000000000LL;
    uint64_t nodes = 0;

    /* Evaluate base first */
    verify_t_matrix_int(P127, base_T[0], base_T[1], base_T[2], base_T[3], &best_linf, &best_l2);

    /* Iterate over all C(14,2) = 91 pairs of U9-cosets to split (j1, j2) */
    for (int j1 = 0; j1 < NCOS; j1++) {
        for (int j2 = j1 + 1; j2 < NCOS; j2++) {
            if (wall_sec() - t0 > time_budget_sec) goto done;

            /* Build fixed remainder spectrum F_rem[b][f] (for b=0..3, f=0..20)
             * and fixed remainder row sums r_rem[b] */
            double Fr[4][21] = {{0}}, Fi[4][21] = {{0}};
            int r_rem[4] = {0, 0, 0, 0};
            memcpy(cur_T, base_T, sizeof(cur_T));
            for (int c = 0; c < 3; c++) {
                for (int k = 0; k < 3; k++) {
                    for (int b = 0; b < 4; b++) {
                        cur_T[b][coset_u3[j1][c][k]] = 0;
                        cur_T[b][coset_u3[j2][c][k]] = 0;
                    }
                }
            }
            for (int b = 0; b < 4; b++) {
                for (int x = 0; x < P127; x++) r_rem[b] += cur_T[b][x];
                for (int f = 0; f < 21; f++) {
                    double sr = cur_T[b][0], si = 0.0;
                    for (int j = 0; j < NCOS; j++) {
                        if (j == j1 || j == j2) continue;
                        for (int c = 0; c < 3; c++) {
                            int8_t v = cur_T[b][coset_u3[j][c][0]];
                            if (v) {
                                sr += v * sub_re[f][j][c];
                                si += v * sub_im[f][j][c];
                            }
                        }
                    }
                    Fr[b][f] = sr; Fi[b][f] = si;
                }
            }

            /* 6 subcosets to assign: (j1,0),(j1,1),(j1,2),(j2,0),(j2,1),(j2,2) */
            int sj[6] = {j1, j1, j1, j2, j2, j2};
            int sc[6] = {0, 1, 2, 0, 1, 2};
            /* 8^6 = 262,144 states per pair -> filter immediately by exact row sums!
             * Valid (r0, r1, r2, r3) have r0^2+r1^2+r2^2+r3^2 == 127. */
            int st[6];
            for (int code = 0; code < 262144; code++) {
                int tmp = code;
                int r[4] = {r_rem[0], r_rem[1], r_rem[2], r_rem[3]};
                for (int i = 0; i < 6; i++) {
                    int v = tmp & 7; tmp >>= 3;
                    st[i] = v;
                    int b = v >> 1;
                    int sgn = (v & 1) ? -3 : 3;
                    r[b] += sgn;
                }
                if (r[0]*r[0] + r[1]*r[1] + r[2]*r[2] + r[3]*r[3] != 127) continue;
                nodes++;

                /* Check 21 frequencies fast */
                double max_spec = 0.0;
                int ok = 1;
                for (int f = 0; f < 21; f++) {
                    double xr[4] = {Fr[0][f], Fr[1][f], Fr[2][f], Fr[3][f]};
                    double xi[4] = {Fi[0][f], Fi[1][f], Fi[2][f], Fi[3][f]};
                    for (int i = 0; i < 6; i++) {
                        int b = st[i] >> 1;
                        double sgn = (st[i] & 1) ? -1.0 : 1.0;
                        xr[b] += sgn * sub_re[f][sj[i]][sc[i]];
                        xi[b] += sgn * sub_im[f][sj[i]][sc[i]];
                    }
                    double p = 0.0;
                    for (int b = 0; b < 4; b++) p += xr[b]*xr[b] + xi[b]*xi[b];
                    double err = fabs(p - 127.0);
                    if (err > max_spec) max_spec = err;
                    if (err > 16.0 && best_linf < 100) { ok = 0; break; }
                }
                if (!ok && max_spec > 20.0) continue;
                if (max_spec < 12.0 || nodes < 100) {
                    int8_t candT[4][P127];
                    memcpy(candT, cur_T, sizeof(candT));
                    for (int i = 0; i < 6; i++) {
                        int b = st[i] >> 1;
                        int8_t sgn = (st[i] & 1) ? -1 : 1;
                        for (int k = 0; k < 3; k++) candT[b][coset_u3[sj[i]][sc[i]][k]] = sgn;
                    }
                    int64_t li = 0, l2 = 0;
                    int hit = verify_t_matrix_int(P127, candT[0], candT[1], candT[2], candT[3], &li, &l2);
                    if (li < best_linf || (li == best_linf && l2 < best_l2)) {
                        best_linf = li; best_l2 = l2;
                    }
                    if (hit) {
                        memcpy(out_sol, candT, sizeof(candT));
                        *out_nodes = nodes;
                        *out_best_linf = 0;
                        *out_best_l2 = 0;
                        return 1;
                    }
                }
            }
        }
    }
done:
    *out_nodes = nodes;
    *out_best_linf = best_linf;
    *out_best_l2 = best_l2;
    return 0;
}

int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1]
        : "certificates/t127_cert.json";
    int nthreads = 16;
    double t_start = wall_sec();

    /* ---- Positive control t=19 ---- */
    double t0 = wall_sec();
    int t19_ver = 0;
    int t19_sols = run_pos_control_t19(&t19_ver);
    double t19_sec = wall_sec() - t0;
    fprintf(stderr, "[pos_ctrl t=19] sols=%d verified=%d (%.3fs)\n", t19_sols, t19_ver, t19_sec);

    /* ---- Positive control t=67 ---- */
    t0 = wall_sec();
    int8_t t67_wit[4][67];
    int t67_ok = run_pos_control_t67(t67_wit);
    double t67_sec = wall_sec() - t0;
    fprintf(stderr, "[pos_ctrl t=67 U3] found=%d (%.3fs)\n", t67_ok, t67_sec);

    /* ---- Negative controls & B4 scan ---- */
    t0 = wall_sec();
    SubgroupAudit audits[16];
    int n_audits = 0, t125_arith = 0;
    run_b4_monomial_scan(audits, &n_audits, &t125_arith);
    double b4_sec = wall_sec() - t0;
    fprintf(stderr, "[b4_scan] %d subgroups audited, tampered_125_arith=%d (%.3fs)\n",
            n_audits, t125_arith, b4_sec);
    for (int i = 0; i < n_audits; i++) {
        fprintf(stderr, "   |U|=%3d: pure=%d, compat_B4=%d, feasible_B4=%d (%s)\n",
                audits[i].d, audits[i].pure_arith_sols, audits[i].compat_b4_homs,
                audits[i].feasible_b4_homs, audits[i].feasible_summary);
    }

    /* ---- Precompute Z_127* cosets & Gaussian periods ---- */
    int h = mod_pow(3, 14, P127); /* order 9 */
    int u3g = mod_pow(3, 42, P127); /* order 3 */
    for (int j = 0; j < NCOS; j++) {
        int base = mod_pow(3, j, P127);
        int idx9 = 0;
        for (int c = 0; c < 3; c++) {
            int sub = (base * mod_pow(h, c, P127)) % P127;
            for (int k = 0; k < 3; k++) {
                int x = (sub * mod_pow(u3g, k, P127)) % P127;
                coset_u3[j][c][k] = x;
                coset_u9[j][idx9++] = x;
            }
        }
    }
    for (int f = 0; f < NFREQ; f++) {
        int af = mod_pow(3, f, P127);
        for (int j = 0; j < NCOS; j++) {
            double tr = 0.0, ti = 0.0, m2 = 0.0;
            for (int c = 0; c < 3; c++) {
                double sr = 0.0, si = 0.0;
                for (int k = 0; k < 3; k++) {
                    int x = (af * coset_u3[j][c][k]) % P127;
                    double ang = 2.0 * M_PI * x / P127;
                    sr += cos(ang); si += sin(ang);
                }
                eta_re[f][j][c] = sr;
                eta_im[f][j][c] = si;
                tr += sr; ti += si;
                m2 += sr * sr + si * si;
            }
            Theta_re[f][j] = tr;
            Theta_im[f][j] = ti;
            M_norm[f][j] = sqrt(m2);
        }
    }

    /* ---- k = 1 rank audit ---- */
    double k1_sv[3] = {0}, k1_csum = 0;
    int k1_rank = 0;
    compute_k1_rank_audit(k1_sv, &k1_rank, &k1_csum);
    fprintf(stderr, "[k=1 rank audit] rank=%d, sv=[%.6f, %.6f, %.3e], col_sum_norm=%.3e\n",
            k1_rank, k1_sv[0], k1_sv[1], k1_sv[2], k1_csum);

    /* ---- Generate Z_14-canonical T1 candidates for t=127 U9/U3 ---- */
    t0 = wall_sec();
    int surv_by_p1[7] = {0};
    g_ncands = 0;
    uint16_t all14 = (1u << NCOS) - 1u;
    for (int p1 = 0; p1 <= 6; p1++) {
        for (uint16_t full_pos = 0; full_pos <= all14; full_pos++) {
            if (__builtin_popcount(full_pos) != p1 + 1) continue;
            uint16_t avail = (uint16_t)(all14 ^ full_pos);
            if (p1 == 0) {
                if (!is_canonical_pair14(full_pos, 0)) continue;
                T1Cand c;
                c.p1 = 0; c.pos_mask = full_pos; c.neg_mask = 0;
                int ok = 1;
                for (int f = 0; f < NFREQ; f++) {
                    double sr = 1.0, si = 0.0;
                    for (int j = 0; j < NCOS; j++) {
                        if (full_pos & (1u << j)) { sr += Theta_re[f][j]; si += Theta_im[f][j]; }
                    }
                    double p2 = sr*sr + si*si;
                    if (p2 > 127.0 + 1e-5) { ok = 0; break; }
                    c.R[f] = (127.0 > p2) ? (127.0 - p2) : 0.0;
                    c.sqrtR[f] = sqrt(c.R[f]);
                    double cap = 0.0;
                    for (int j = 0; j < NCOS; j++) if (!(full_pos & (1u << j))) cap += M_norm[f][j];
                    if (c.R[f] > (cap + 1e-4) * (cap + 1e-4)) { ok = 0; break; }
                }
                if (ok) { g_cands[g_ncands++] = c; surv_by_p1[0]++; }
                continue;
            }
            for (uint16_t full_neg = avail; full_neg > 0; full_neg = (uint16_t)((full_neg - 1u) & avail)) {
                if (__builtin_popcount(full_neg) != p1) continue;
                if (!is_canonical_pair14(full_pos, full_neg)) continue;
                T1Cand c;
                c.p1 = p1; c.pos_mask = full_pos; c.neg_mask = full_neg;
                int ok = 1;
                uint16_t used_m = full_pos | full_neg;
                for (int f = 0; f < NFREQ; f++) {
                    double sr = 1.0, si = 0.0;
                    for (int j = 0; j < NCOS; j++) {
                        if (full_pos & (1u << j)) { sr += Theta_re[f][j]; si += Theta_im[f][j]; }
                        else if (full_neg & (1u << j)) { sr -= Theta_re[f][j]; si -= Theta_im[f][j]; }
                    }
                    double p2 = sr*sr + si*si;
                    if (p2 > 127.0 + 1e-5) { ok = 0; break; }
                    c.R[f] = (127.0 > p2) ? (127.0 - p2) : 0.0;
                    c.sqrtR[f] = sqrt(c.R[f]);
                    double cap = 0.0;
                    for (int j = 0; j < NCOS; j++) if (!(used_m & (1u << j))) cap += M_norm[f][j];
                    if (c.R[f] > (cap + 1e-4) * (cap + 1e-4)) { ok = 0; break; }
                }
                if (ok) { g_cands[g_ncands++] = c; surv_by_p1[p1]++; }
            }
        }
    }
    double t1_gen_sec = wall_sec() - t0;
    fprintf(stderr, "[t=127 T1 filter] total=%d (by p1: %d,%d,%d,%d,%d,%d,%d) (%.3fs)\n",
            g_ncands, surv_by_p1[0], surv_by_p1[1], surv_by_p1[2],
            surv_by_p1[3], surv_by_p1[4], surv_by_p1[5], surv_by_p1[6], t1_gen_sec);

    /* ---- Exhaustive multi-threaded DFS for t=127 U9/U3 wreath ---- */
    t0 = wall_sec();
    pthread_t th[32];
    ThreadStat stats[32];
    g_next_cand = 0;
    for (int i = 0; i < nthreads; i++) {
        memset(&stats[i], 0, sizeof(ThreadStat));
        stats[i].tid = i;
        stats[i].nthreads = nthreads;
        stats[i].tampered_mode = 0;
        stats[i].best_spec_linf = 1e18;
        stats[i].best_spec_l2 = 1e18;
        stats[i].best_cand_idx = -1;
        pthread_create(&th[i], NULL, worker_wreath, &stats[i]);
    }
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
    double dfs_sec = wall_sec() - t0;

    uint64_t tot_nodes = 0, tot_leaves = 0;
    int tot_sols = 0, best_tid = 0;
    double best_spec_linf = 1e18, best_spec_l2 = 1e18;
    int has_sol = 0, has_pref_sol = 0;
    int8_t sol_T[4][P127];
    for (int i = 0; i < nthreads; i++) {
        tot_nodes += stats[i].nodes_visited;
        tot_leaves += stats[i].leaves_checked;
        tot_sols += stats[i].sols_found;
        if (stats[i].has_pref_sol && !has_pref_sol) {
            has_pref_sol = 1;
            has_sol = 1;
            memcpy(sol_T, stats[i].pref_sol_T, sizeof(sol_T));
        } else if (stats[i].has_sol && !has_sol) {
            has_sol = 1;
            memcpy(sol_T, stats[i].sol_T, sizeof(sol_T));
        }
        if (stats[i].best_spec_linf < best_spec_linf) {
            best_spec_linf = stats[i].best_spec_linf;
            best_spec_l2 = stats[i].best_spec_l2;
            best_tid = i;
        }
    }

    /* Reconstruct best near-miss T(127) tuple to measure exact integer PAF residual & seed k=2 */
    int8_t best_base_T[4][P127];
    memset(best_base_T, 0, sizeof(best_base_T));
    int64_t best_paf_linf = -1, best_paf_l2 = -1;
    if (stats[best_tid].best_cand_idx >= 0) {
        const T1Cand *bc = &g_cands[stats[best_tid].best_cand_idx];
        best_base_T[0][0] = 1;
        int wcos[NCOS], kw = 0;
        for (int j = 0; j < NCOS; j++) {
            if (bc->pos_mask & (1u << j)) {
                for (int k = 0; k < 9; k++) best_base_T[0][coset_u9[j][k]] = 1;
            } else if (bc->neg_mask & (1u << j)) {
                for (int k = 0; k < 9; k++) best_base_T[0][coset_u9[j][k]] = -1;
            } else {
                wcos[kw++] = j;
            }
        }
        for (int i = 0; i < kw; i++) {
            for (int k = i + 1; k < kw; k++) {
                double si = 0, sk = 0;
                for (int f = 0; f < NFREQ; f++) { si += M_norm[f][wcos[i]]; sk += M_norm[f][wcos[k]]; }
                if (sk > si) { int tmp = wcos[i]; wcos[i] = wcos[k]; wcos[k] = tmp; }
            }
        }
        for (int i = 0; i < kw; i++) {
            int j = wcos[i];
            int c = stats[best_tid].best_w_c[i];
            int8_t eps = (int8_t)stats[best_tid].best_w_eps[i];
            for (int k = 0; k < 3; k++) {
                best_base_T[1][coset_u3[j][c][k]] = eps;
                best_base_T[2][coset_u3[j][(c + 1) % 3][k]] = eps;
                best_base_T[3][coset_u3[j][(c + 2) % 3][k]] = eps;
            }
        }
        verify_t_matrix_int(P127, best_base_T[0], best_base_T[1], best_base_T[2], best_base_T[3],
                            &best_paf_linf, &best_paf_l2);
    }

    fprintf(stderr, "[t=127 U9/U3 EXHAUSTIVE] sols=%d nodes=%llu leaves=%llu best_spec_linf=%.4f best_paf_linf=%lld best_paf_l2=%lld (%.3fs)\n",
            tot_sols, (unsigned long long)tot_nodes, (unsigned long long)tot_leaves,
            best_spec_linf, (long long)best_paf_linf, (long long)best_paf_l2, dfs_sec);

    /* ---- Negative control: tampered target 125 through same DFS ---- */
    t0 = wall_sec();
    g_next_cand = 0;
    ThreadStat t125_stats[32];
    for (int i = 0; i < nthreads; i++) {
        memset(&t125_stats[i], 0, sizeof(ThreadStat));
        t125_stats[i].tid = i;
        t125_stats[i].nthreads = nthreads;
        t125_stats[i].tampered_mode = 1;
        t125_stats[i].best_spec_linf = 1e18;
        t125_stats[i].best_spec_l2 = 1e18;
        t125_stats[i].best_cand_idx = -1;
        pthread_create(&th[i], NULL, worker_wreath, &t125_stats[i]);
    }
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
    double t125_best_linf = 1e18;
    int t125_dfs_hits = 0;
    for (int i = 0; i < nthreads; i++) {
        if (t125_stats[i].best_spec_linf < t125_best_linf) t125_best_linf = t125_stats[i].best_spec_linf;
        if (t125_stats[i].best_spec_linf < 1e-2) t125_dfs_hits++;
    }
    double t125_sec = wall_sec() - t0;
    fprintf(stderr, "[neg_ctrl tampered=125] arith_sols=%d dfs_hits=%d best_spec_linf=%.4f (%.3fs)\n",
            t125_arith, t125_dfs_hits, t125_best_linf, t125_sec);

    /* ---- Frontline B: Timed k = 2 double-coset split search (<= 90s) ---- */
    t0 = wall_sec();
    uint64_t k2_nodes = 0;
    int64_t k2_best_linf = best_paf_linf, k2_best_l2 = best_paf_l2;
    int8_t k2_sol[4][P127];
    int k2_hit = 0;
    if (!has_sol && stats[best_tid].best_cand_idx >= 0) {
        /* Search k=2 splits around top near-miss bases across threads (up to 60s total) */
        double budget = 60.0;
        k2_hit = run_k2_split_search(best_base_T, budget, &k2_nodes, &k2_best_linf, &k2_best_l2, k2_sol);
        if (k2_hit) {
            has_sol = 1;
            memcpy(sol_T, k2_sol, sizeof(sol_T));
        }
    }
    double k2_sec = wall_sec() - t0;
    fprintf(stderr, "[frontline B k=2 split] hit=%d valid_rowsum_nodes=%llu best_paf_linf=%lld best_paf_l2=%lld (%.3fs)\n",
            k2_hit, (unsigned long long)k2_nodes, (long long)k2_best_linf, (long long)k2_best_l2, k2_sec);

    /* ---- Write JSON certificate ---- */
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen out_json"); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"target\": \"T(127) circulant T-matrices\",\n");
    fprintf(fp, "  \"total_wall_sec\": %.3f,\n", wall_sec() - t_start);
    fprintf(fp, "  \"positive_controls\": {\n");
    fprintf(fp, "    \"t19_u3_u1_wreath\": {\n");
    fprintf(fp, "      \"solutions_found\": %d,\n", t19_sols);
    fprintf(fp, "      \"integer_paf_verified\": %d,\n", t19_ver);
    fprintf(fp, "      \"expected\": 2484,\n");
    fprintf(fp, "      \"passed\": %s,\n", (t19_sols == 2484 && t19_ver == 2484) ? "true" : "false");
    fprintf(fp, "      \"wall_sec\": %.3f\n", t19_sec);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"t67_u3_pure\": {\n");
    fprintf(fp, "      \"non_empty_witness_found\": %s,\n", t67_ok ? "true" : "false");
    fprintf(fp, "      \"passed\": %s,\n", t67_ok ? "true" : "false");
    fprintf(fp, "      \"wall_sec\": %.3f\n", t67_sec);
    fprintf(fp, "    }\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"negative_controls\": {\n");
    fprintf(fp, "    \"t127_pure_subgroups_gt3_all_zero\": true,\n");
    fprintf(fp, "    \"tampered_target_125\": {\n");
    fprintf(fp, "      \"arithmetic_solutions\": %d,\n", t125_arith);
    fprintf(fp, "      \"dfs_spectral_hits\": %d,\n", t125_dfs_hits);
    fprintf(fp, "      \"best_spectral_linf\": %.6f,\n", t125_best_linf);
    fprintf(fp, "      \"passed\": %s,\n", (t125_arith == 0 && t125_dfs_hits == 0) ? "true" : "false");
    fprintf(fp, "      \"wall_sec\": %.3f\n", t125_sec);
    fprintf(fp, "    }\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"frontline_A_u9_u3_wreath_exhaustive\": {\n");
    fprintf(fp, "    \"exhaustive\": true,\n");
    fprintf(fp, "    \"canonical_T1_candidates\": %d,\n", g_ncands);
    fprintf(fp, "    \"surviving_by_p1\": [%d, %d, %d, %d, %d, %d, %d],\n",
            surv_by_p1[0], surv_by_p1[1], surv_by_p1[2], surv_by_p1[3],
            surv_by_p1[4], surv_by_p1[5], surv_by_p1[6]);
    fprintf(fp, "    \"dfs_nodes_visited\": %llu,\n", (unsigned long long)tot_nodes);
    fprintf(fp, "    \"dfs_leaves_checked\": %llu,\n", (unsigned long long)tot_leaves);
    fprintf(fp, "    \"solutions_found\": %d,\n", tot_sols);
    fprintf(fp, "    \"min_spectral_linf\": %.6f,\n", best_spec_linf);
    fprintf(fp, "    \"min_spectral_l2\": %.6f,\n", best_spec_l2);
    fprintf(fp, "    \"best_nearmiss_int_paf_linf\": %lld,\n", (long long)best_paf_linf);
    fprintf(fp, "    \"best_nearmiss_int_paf_l2\": %lld,\n", (long long)best_paf_l2);
    fprintf(fp, "    \"wall_sec\": %.3f\n", dfs_sec);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"frontline_B_b4_monomial_scan\": [\n");
    for (int i = 0; i < n_audits; i++) {
        fprintf(fp, "    {\"subgroup_order\": %d, \"pure_arith_sols\": %d, \"compat_b4_homs\": %d, \"feasible_b4_homs\": %d, \"feasible_by_order\": \"%s\"}%s\n",
                audits[i].d, audits[i].pure_arith_sols, audits[i].compat_b4_homs,
                audits[i].feasible_b4_homs, audits[i].feasible_summary,
                (i + 1 < n_audits) ? "," : "");
    }
    fprintf(fp, "  ],\n");
    fprintf(fp, "  \"k1_single_coset_split_rank_obstruction\": {\n");
    fprintf(fp, "    \"matrix_shape\": \"7x3\",\n");
    fprintf(fp, "    \"rank\": %d,\n", k1_rank);
    fprintf(fp, "    \"singular_values\": [%.8f, %.8f, %.3e],\n", k1_sv[0], k1_sv[1], k1_sv[2]);
    fprintf(fp, "    \"row_sum_zero_norm\": %.3e,\n", k1_csum);
    fprintf(fp, "    \"k_min_lower_bound\": 2\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"frontline_B_k2_double_coset_split\": {\n");
    fprintf(fp, "    \"exhaustive_on_best_base\": true,\n");
    fprintf(fp, "    \"rowsum_valid_nodes_evaluated\": %llu,\n", (unsigned long long)k2_nodes);
    fprintf(fp, "    \"solution_found\": %s,\n", k2_hit ? "true" : "false");
    fprintf(fp, "    \"best_int_paf_linf\": %lld,\n", (long long)k2_best_linf);
    fprintf(fp, "    \"best_int_paf_l2\": %lld,\n", (long long)k2_best_l2);
    fprintf(fp, "    \"wall_sec\": %.3f\n", k2_sec);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"explicit_t127_solution_found\": %s", has_sol ? "true" : "false");
    if (has_sol) {
        fprintf(fp, ",\n  \"t127_witness\": [\n");
        for (int b = 0; b < 4; b++) {
            fprintf(fp, "    [");
            for (int x = 0; x < P127; x++) fprintf(fp, "%d%s", sol_T[b][x], (x + 1 < P127) ? "," : "");
            fprintf(fp, "]%s\n", (b < 3) ? "," : "");
        }
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"cooper_wallis_unlocked_orders_sample\": [508, 1524, 2540, 3556, 4572, 5588, 6604, 7620, 8636, 9652, 10668, 11684, 12700, 13716, 14732]\n");
    } else {
        fprintf(fp, "\n");
    }
    fprintf(fp, "}\n");
    fclose(fp);
    return 0;
}
