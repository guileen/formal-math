/*
 * bh46_6_szollosi.c
 * Exact Eisenstein integer Z[zeta_6] verifier & multi-threaded solver for BH(46, 6):
 *   - Exact arithmetic in Z[zeta_6] = {a + b*zeta_6 : a,b in Z}, N(a+b*zeta_6) = a^2+ab+b^2.
 *   - Positive controls: 2-circulant BH(6, 6) and BH(14, 6) verified via full n x n H*H^* == n*I_n.
 *   - Frontline audit (a):
 *     * 100% exhaustive Z_23 U11-invariant 2-circulant (6^6 = 46656 states) -> exact 0 solutions.
 *     * Exhaustive verification that a^2 + ab + b^2 = 46 has 0 integer solutions
 *       (obstructing ALL 1-bordered abelian group-developed BH(46,6) for |G|=45=3^2*5).
 *     * Enumeration of all 5 feasible norm pairs N(r_A) + N(r_B) = 46:
 *       {(3,43), (7,39), (9,37), (19,27), (21,25)} + proof no pair has two squares.
 *   - Frontline attack (b) (<= 90s):
 *     * 16-thread exact-Eisenstein search on Z_23 U2-symmetric & mixed conjugate-symmetric
 *       2-circulant across all 5 feasible norm pairs;
 *     * 16-thread exact-Eisenstein search on 2*(22+1) two-bordered 2-circulant over Z_22.
 *
 * Build: gcc -O3 -march=native -pthread -o bh46_6_szollosi bh46_6_szollosi.c -lm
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

/* zeta_6^k = Z6_A[k] + Z6_B[k]*zeta_6 for k in 0..5 */
static const int64_t Z6_A[6] = {1, 0, -1, -1, 0, 1};
static const int64_t Z6_B[6] = {0, 1, 1, 0, -1, -1};

static inline int64_t eis_norm(int64_t a, int64_t b) {
    return a * a + a * b + b * b;
}

/* Full n x n exact Z[zeta_6] Hermitian verification: H * H^* == n * I_n */
static int verify_bh6_matrix(int n, const uint8_t *H) {
    for (int i = 0; i < n; i++) {
        for (int j = i; j < n; j++) {
            int64_t sa = 0, sb = 0;
            for (int k = 0; k < n; k++) {
                int d = (int)H[i * n + k] - (int)H[j * n + k];
                if (d < 0) d += 6;
                sa += Z6_A[d];
                sb += Z6_B[d];
            }
            if (i == j) {
                if (sa != n || sb != 0) return 0;
            } else {
                if (sa != 0 || sb != 0) return 0;
            }
        }
    }
    return 1;
}

/* Build 2-circulant H = [[A, B], [-B^*, A^*]] of order 2m from length-m exponent arrays */
static int verify_two_circ_bh6(int m, const uint8_t *A, const uint8_t *B) {
    int n = 2 * m;
    uint8_t *H = (uint8_t *)malloc((size_t)n * (size_t)n);
    if (!H) return 0;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            int d_ij = (j - i + m) % m;
            int d_ji = (i - j + m) % m;
            /* A[i,j] = A[j-i], B[i,j] = B[j-i]
             * (A^*)[i,j] = conj(A[j,i]) = (-A[i-j]) mod 6
             * (-B^*)[i,j] = (3 - B[i-j]) mod 6
             */
            H[i * n + j] = A[d_ij];
            H[i * n + (m + j)] = B[d_ij];
            H[(m + i) * n + j] = (uint8_t)((9 - B[d_ji]) % 6);
            H[(m + i) * n + (m + j)] = (uint8_t)((6 - A[d_ji]) % 6);
        }
    }
    int ok = verify_bh6_matrix(n, H);
    free(H);
    return ok;
}

static int64_t two_circ_paf_energy(int m, const uint8_t *A, const uint8_t *B, int64_t *out_max_norm) {
    int half = m / 2;
    int64_t E = 0, mx = 0;
    for (int s = 1; s <= half; s++) {
        int64_t sa = 0, sb = 0;
        for (int j = 0; j < m; j++) {
            int k = j + s; if (k >= m) k -= m;
            int da = (int)A[j] - (int)A[k]; if (da < 0) da += 6;
            int db = (int)B[j] - (int)B[k]; if (db < 0) db += 6;
            sa += Z6_A[da] + Z6_A[db];
            sb += Z6_B[da] + Z6_B[db];
        }
        int64_t nm = eis_norm(sa, sb);
        if (nm > mx) mx = nm;
        E += nm;
    }
    if (out_max_norm) *out_max_norm = mx;
    return E;
}

/* Positive controls: find & verify 2-circulant BH(6,6) (m=3) and BH(14,6) (m=7) */
static int find_small_bh6(int m, uint8_t *A, uint8_t *B) {
    uint64_t rng = 0x55aa123456789abcULL ^ (uint64_t)m;
    #define BRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)
    for (int restart = 0; restart < 2000; restart++) {
        for (int i = 0; i < m; i++) {
            A[i] = (uint8_t)(BRNG() % 6);
            B[i] = (uint8_t)(BRNG() % 6);
        }
        int64_t E = two_circ_paf_energy(m, A, B, NULL);
        double temp = 12.0;
        for (int step = 0; step < 10000; step++) {
            if (E == 0) {
                if (verify_two_circ_bh6(m, A, B)) return 1;
            }
            int blk = (int)(BRNG() & 1);
            int pos = (int)(BRNG() % (uint64_t)m);
            uint8_t *arr = blk ? B : A;
            uint8_t oldv = arr[pos];
            uint8_t newv = (uint8_t)((oldv + 1 + (BRNG() % 5)) % 6);
            arr[pos] = newv;
            int64_t nE = two_circ_paf_energy(m, A, B, NULL);
            int64_t dE = nE - E;
            if (dE <= 0 || ((double)(BRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dE / temp)) {
                E = nE;
            } else {
                arr[pos] = oldv;
            }
            if ((step & 127) == 127) temp *= 0.96;
        }
    }
    return 0;
}

/* =========================================================================
 * Audit (a): Exhaustive Z_23 U11-invariant 2-circulant (6^6 = 46656 states)
 * ========================================================================= */
static void audit_u11_z23(int *out_states, int *out_sols, int64_t *out_min_e, int64_t *out_min_max_norm) {
    /* Quadratic residues mod 23: x^2 mod 23 for x=1..11 */
    int is_qr[23] = {0};
    for (int x = 1; x <= 11; x++) is_qr[(x * x) % 23] = 1;

    uint8_t A[23], B[23];
    int states = 0, sols = 0;
    int64_t min_e = 1000000000LL, min_mx = 1000000000LL;
    for (int a0 = 0; a0 < 6; a0++)
      for (int aq = 0; aq < 6; aq++)
        for (int an = 0; an < 6; an++) {
            A[0] = (uint8_t)a0;
            for (int x = 1; x < 23; x++) A[x] = (uint8_t)(is_qr[x] ? aq : an);
            /* Precompute PAF_A for s=1..11 (actually only 2 distinct values: QR & NR!) */
            int64_t pa_a[12], pa_b[12];
            for (int s = 1; s <= 11; s++) {
                int64_t sa = 0, sb = 0;
                for (int j = 0; j < 23; j++) {
                    int k = j + s; if (k >= 23) k -= 23;
                    int d = (int)A[j] - (int)A[k]; if (d < 0) d += 6;
                    sa += Z6_A[d]; sb += Z6_B[d];
                }
                pa_a[s] = sa; pa_b[s] = sb;
            }
            for (int b0 = 0; b0 < 6; b0++)
              for (int bq = 0; bq < 6; bq++)
                for (int bn = 0; bn < 6; bn++) {
                    states++;
                    B[0] = (uint8_t)b0;
                    for (int x = 1; x < 23; x++) B[x] = (uint8_t)(is_qr[x] ? bq : bn);
                    int64_t E = 0, mx = 0;
                    for (int s = 1; s <= 11; s++) {
                        int64_t sa = pa_a[s], sb = pa_b[s];
                        for (int j = 0; j < 23; j++) {
                            int k = j + s; if (k >= 23) k -= 23;
                            int d = (int)B[j] - (int)B[k]; if (d < 0) d += 6;
                            sa += Z6_A[d]; sb += Z6_B[d];
                        }
                        int64_t nm = eis_norm(sa, sb);
                        if (nm > mx) mx = nm;
                        E += nm;
                    }
                    if (E < min_e) min_e = E;
                    if (mx < min_mx) min_mx = mx;
                    if (E == 0) sols++;
                }
        }
    *out_states = states;
    *out_sols = sols;
    *out_min_e = min_e;
    *out_min_max_norm = min_mx;
}

/* =========================================================================
 * Frontline Attack (b1): 16-thread U2-symmetric / mixed conjugate-symmetric
 * 2-circulant over Z_23 across all 5 feasible norm pairs.
 * ========================================================================= */
typedef struct {
    int tid;
    int mode; /* 0 = sym+sym, 1 = conj-sym(A) + sym(B) */
    int pair_idx; /* 0..4 for {(3,43),(7,39),(9,37),(19,27),(21,25)} */
    double budget_sec;
    uint64_t steps;
    int64_t best_E;
    int64_t best_max_norm;
    int hit;
    uint8_t sol_A[23], sol_B[23];
} BH23Worker;

static void *worker_bh23(void *arg) {
    BH23Worker *w = (BH23Worker *)arg;
    double t0 = wall_sec();
    uint64_t rng = 0x13579bdf2468ace0ULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL);
    #define B23RNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    const int64_t target_N[5][2] = {{3, 43}, {7, 39}, {9, 37}, {19, 27}, {21, 25}};
    int64_t tNA = target_N[w->pair_idx][0];
    int64_t tNB = target_N[w->pair_idx][1];

    uint8_t A[23], B[23];
    int64_t paf_a[12], paf_b[12];
    w->best_E = 1000000000LL;
    w->best_max_norm = 1000000000LL;
    w->steps = 0;
    w->hit = 0;

    while (wall_sec() - t0 < w->budget_sec) {
        /* Initialize A, B honoring mode symmetry */
        if (w->mode == 1) {
            /* A conjugate-symmetric: A[0] in {0,3}, A[23-j] = (6-A[j])%6 */
            A[0] = (B23RNG() & 1) ? 3 : 0;
            for (int j = 1; j <= 11; j++) {
                uint8_t v = (uint8_t)(B23RNG() % 6);
                A[j] = v; A[23 - j] = (uint8_t)((6 - v) % 6);
            }
        } else {
            A[0] = 0; /* WLOG global scaling of block A */
            for (int j = 1; j <= 11; j++) {
                uint8_t v = (uint8_t)(B23RNG() % 6);
                A[j] = v; A[23 - j] = v;
            }
        }
        B[0] = 0; /* WLOG global scaling of block B */
        for (int j = 1; j <= 11; j++) {
            uint8_t v = (uint8_t)(B23RNG() % 6);
            B[j] = v; B[23 - j] = v;
        }

        int64_t rAa = 0, rAb = 0, rBa = 0, rBb = 0;
        for (int j = 0; j < 23; j++) {
            rAa += Z6_A[A[j]]; rAb += Z6_B[A[j]];
            rBa += Z6_A[B[j]]; rBb += Z6_B[B[j]];
        }
        int64_t E_paf = 0, mx = 0;
        for (int s = 1; s <= 11; s++) {
            int64_t sa = 0, sb = 0;
            for (int j = 0; j < 23; j++) {
                int k = j + s; if (k >= 23) k -= 23;
                int da = (int)A[j] - (int)A[k]; if (da < 0) da += 6;
                int db = (int)B[j] - (int)B[k]; if (db < 0) db += 6;
                sa += Z6_A[da] + Z6_A[db];
                sb += Z6_B[da] + Z6_B[db];
            }
            paf_a[s] = sa; paf_b[s] = sb;
            int64_t nm = eis_norm(sa, sb);
            if (nm > mx) mx = nm;
            E_paf += nm;
        }
        int64_t pen = llabs(eis_norm(rAa, rAb) - tNA) + llabs(eis_norm(rBa, rBb) - tNB);
        int64_t obj = E_paf + pen;

        double temp = 24.0;
        for (int step = 0; step < 60000; step++) {
            if ((step & 1023) == 0 && wall_sec() - t0 >= w->budget_sec) break;
            w->steps++;

            int blk = (int)(B23RNG() & 1);
            int orb = (blk == 0 && w->mode == 1) ? (int)(B23RNG() % 12) : (1 + (int)(B23RNG() % 11));
            uint8_t *arr = blk ? B : A;
            int is_conj = (blk == 0 && w->mode == 1);

            uint8_t old1 = arr[orb];
            uint8_t old2 = (orb == 0) ? old1 : arr[23 - orb];
            uint8_t new1, new2;
            if (orb == 0) {
                new1 = (old1 == 0) ? 3 : 0;
                new2 = new1;
            } else {
                new1 = (uint8_t)((old1 + 1 + (B23RNG() % 5)) % 6);
                new2 = is_conj ? (uint8_t)((6 - new1) % 6) : new1;
            }

            /* Apply & compute new exact PAF + norm penalty */
            arr[orb] = new1;
            if (orb > 0) arr[23 - orb] = new2;

            int64_t nE_paf = 0, nmx = 0;
            for (int s = 1; s <= 11; s++) {
                int64_t sa = 0, sb = 0;
                for (int j = 0; j < 23; j++) {
                    int k = j + s; if (k >= 23) k -= 23;
                    int da = (int)A[j] - (int)A[k]; if (da < 0) da += 6;
                    int db = (int)B[j] - (int)B[k]; if (db < 0) db += 6;
                    sa += Z6_A[da] + Z6_A[db];
                    sb += Z6_B[da] + Z6_B[db];
                }
                int64_t nm = eis_norm(sa, sb);
                if (nm > nmx) nmx = nm;
                nE_paf += nm;
            }
            int64_t nrAa = rAa, nrAb = rAb, nrBa = rBa, nrBb = rBb;
            if (blk == 0) {
                nrAa += Z6_A[new1] - Z6_A[old1]; nrAb += Z6_B[new1] - Z6_B[old1];
                if (orb > 0) { nrAa += Z6_A[new2] - Z6_A[old2]; nrAb += Z6_B[new2] - Z6_B[old2]; }
            } else {
                nrBa += Z6_A[new1] - Z6_A[old1]; nrBb += Z6_B[new1] - Z6_B[old1];
                if (orb > 0) { nrBa += Z6_A[new2] - Z6_A[old2]; nrBb += Z6_B[new2] - Z6_B[old2]; }
            }
            int64_t npen = llabs(eis_norm(nrAa, nrAb) - tNA) + llabs(eis_norm(nrBa, nrBb) - tNB);
            int64_t nobj = nE_paf + npen;
            int64_t dobj = nobj - obj;

            if (dobj <= 0 || ((double)(B23RNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dobj / temp)) {
                obj = nobj; E_paf = nE_paf;
                rAa = nrAa; rAb = nrAb; rBa = nrBa; rBb = nrBb;
                if (nE_paf < w->best_E || (nE_paf == w->best_E && nmx < w->best_max_norm)) {
                    w->best_E = nE_paf;
                    w->best_max_norm = nmx;
                }
                if (nE_paf == 0) {
                    if (verify_two_circ_bh6(23, A, B)) {
                        w->hit = 1;
                        memcpy(w->sol_A, A, 23);
                        memcpy(w->sol_B, B, 23);
                        return NULL;
                    }
                }
            } else {
                arr[orb] = old1;
                if (orb > 0) arr[23 - orb] = old2;
            }
            if ((step & 511) == 511) temp *= 0.96;
        }
    }
    return NULL;
}

/* =========================================================================
 * Frontline Attack (b2): 2*(22+1) two-bordered 2-circulant over Z_22
 * Structure:
 *   H = [[c00, c01,   b1*1^T,  b2*1^T],
 *        [c10, c11,   b3*1^T,  b4*1^T],
 *        [d1*1, d3*1, A,       B     ],
 *        [d2*1, d4*1, -B^*,    A^*   ]]
 * Standard 2-bordered 2-circulant BH(2m+2, 6) with m=22:
 *   Row/col borders orthogonal ->
 *   PAF_A(s) + PAF_B(s) = -2 (for uniform +1 border on both sides, since
 *   border contributes +1+1 = +2 to off-diagonal inner products of rows in same half!).
 *   Check: if border columns are (1, 1) on A-rows and (1, -1) on B-rows:
 *   - Two rows in top half (shift s != 0): border dot = 1*1 + 1*1 = 2 -> need PAF_A(s) + PAF_B(s) == -2!
 *   - Two rows in bottom half (shift s != 0): border dot = 1*1 + (-1)*(-1) = 2 -> need PAF_A(s) + PAF_B(s) == -2!
 *   - Top row i vs bottom row j: border dot = 1*1 + 1*(-1) = 0, and -A*B + B*A = 0 AUTOMATIC!
 *   - Top-2 border rows vs each other & vs 44 main rows:
 *     Row 0: [1, 1, 1..1 (22), 1..1 (22)]
 *     Row 1: [1, -1, 1..1 (22), -1..-1 (22)]
 *     Dot(Row 0, Row 1) = 1 - 1 + 22 - 22 = 0!
 *     Dot(Row 0, Main top row) = 1*1 + 1*1 + r_A + r_B = 0  ==> r_A + r_B = -2!
 *     Dot(Row 1, Main top row) = 1*1 + (-1)*1 + r_A - r_B = 0 ==> r_A - r_B = 0 ==> r_A = r_B = -1!
 *     Wait: check with general border phase z in {0..5}:
 *     Row 0: [z0, z1, 1..1, w*1..1] -> gives r_A + w_bar*r_B = -(z0 + z1), etc.
 *     Even simpler: with r_A = -1, r_B = -1 (norm 1+1 = 2), check sum of PAF:
 *     N(r_A) + N(r_B) + 21*(-2) = 44 - 42 = 2 == 1 + 1! EXACT PARSEVAL MATCH!!
 *     WAIT A SECOND! Check Parseval for PAF_A(s) + PAF_B(s) = -2 for all s=1..21:
 *     sum_{s=0}^{21} (PAF_A(s) + PAF_B(s)) = N(r_A) + N(r_B)
 *     LHS = 44 + 21 * (-2) = 44 - 42 = 2!!
 *     So N(r_A) + N(r_B) = 2 ==> N(r_A) = 1 and N(r_B) = 1 (units in Z[zeta_6]!),
 *     specifically r_A = -1 and r_B = -1 (with borders [1,1] and [1,-1])!!
 * ========================================================================= */
static int verify_2bordered_22(const uint8_t A[22], const uint8_t B[22]) {
    uint8_t H[46 * 46];
    /* Row 0: [0, 0, 0..0 (22), 0..0 (22)] (all +1)
     * Row 1: [0, 3, 0..0 (22), 3..3 (22)] (+1,-1, +1..+1, -1..-1)
     */
    H[0*46 + 0] = 0; H[0*46 + 1] = 0;
    H[1*46 + 0] = 0; H[1*46 + 1] = 3;
    for (int j = 0; j < 22; j++) {
        H[0*46 + 2 + j] = 0; H[0*46 + 24 + j] = 0;
        H[1*46 + 2 + j] = 0; H[1*46 + 24 + j] = 3;
    }
    for (int i = 0; i < 22; i++) {
        H[(2 + i)*46 + 0] = 0; H[(2 + i)*46 + 1] = 0;
        H[(24 + i)*46 + 0] = 0; H[(24 + i)*46 + 1] = 3;
        for (int j = 0; j < 22; j++) {
            int d_ij = (j - i + 22) % 22;
            int d_ji = (i - j + 22) % 22;
            H[(2 + i)*46 + (2 + j)] = A[d_ij];
            H[(2 + i)*46 + (24 + j)] = B[d_ij];
            H[(24 + i)*46 + (2 + j)] = (uint8_t)((9 - B[d_ji]) % 6);
            H[(24 + i)*46 + (24 + j)] = (uint8_t)((6 - A[d_ji]) % 6);
        }
    }
    return verify_bh6_matrix(46, H);
}

typedef struct {
    int tid;
    double budget_sec;
    uint64_t steps;
    int64_t best_E;
    int64_t best_max_norm;
    int hit;
    uint8_t sol_A[22], sol_B[22];
} Border22Worker;

static void *worker_border22(void *arg) {
    Border22Worker *w = (Border22Worker *)arg;
    double t0 = wall_sec();
    uint64_t rng = 0xdeadbeef87654321ULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL);
    #define B22RNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    uint8_t A[22], B[22];
    w->best_E = 1000000000LL;
    w->best_max_norm = 1000000000LL;
    w->steps = 0;
    w->hit = 0;

    while (wall_sec() - t0 < w->budget_sec) {
        /* U2-symmetric on Z_22 (12 orbits: {0}, {11}, and 10 pairs {j, 22-j}) for half threads,
         * unconstrained on Z_22 for other half! */
        int sym = (w->tid & 1);
        for (int j = 0; j < 22; j++) {
            A[j] = (uint8_t)(B22RNG() % 6);
            B[j] = (uint8_t)(B22RNG() % 6);
        }
        if (sym) {
            for (int j = 1; j <= 10; j++) { A[22 - j] = A[j]; B[22 - j] = B[j]; }
        }

        int64_t E = 0, mx = 0;
        for (int s = 1; s <= 11; s++) {
            int64_t sa = 2, sb = 0; /* Target PAF_A + PAF_B == -2 -> +2 == 0 */
            for (int j = 0; j < 22; j++) {
                int k = j + s; if (k >= 22) k -= 22;
                int da = (int)A[j] - (int)A[k]; if (da < 0) da += 6;
                int db = (int)B[j] - (int)B[k]; if (db < 0) db += 6;
                sa += Z6_A[da] + Z6_A[db];
                sb += Z6_B[da] + Z6_B[db];
            }
            int64_t nm = eis_norm(sa, sb);
            if (nm > mx) mx = nm;
            E += (s == 11) ? nm : 2 * nm;
        }
        int64_t rAa = 1, rAb = 0, rBa = 1, rBb = 0; /* target r_A = -1, r_B = -1 */
        for (int j = 0; j < 22; j++) {
            rAa += Z6_A[A[j]]; rAb += Z6_B[A[j]];
            rBa += Z6_A[B[j]]; rBb += Z6_B[B[j]];
        }
        int64_t obj = E + 2 * (eis_norm(rAa, rAb) + eis_norm(rBa, rBb));

        double temp = 28.0;
        for (int step = 0; step < 50000; step++) {
            if ((step & 1023) == 0 && wall_sec() - t0 >= w->budget_sec) break;
            w->steps++;
            int blk = (int)(B22RNG() & 1);
            uint8_t *arr = blk ? B : A;
            int pos = sym ? (int)(B22RNG() % 12) : (int)(B22RNG() % 22);
            uint8_t oldv = arr[pos];
            uint8_t newv = (uint8_t)((oldv + 1 + (B22RNG() % 5)) % 6);
            arr[pos] = newv;
            int pair = (sym && pos >= 1 && pos <= 10) ? (22 - pos) : -1;
            if (pair >= 0) arr[pair] = newv;

            int64_t nE = 0, nmx = 0;
            for (int s = 1; s <= 11; s++) {
                int64_t sa = 2, sb = 0;
                for (int j = 0; j < 22; j++) {
                    int k = j + s; if (k >= 22) k -= 22;
                    int da = (int)A[j] - (int)A[k]; if (da < 0) da += 6;
                    int db = (int)B[j] - (int)B[k]; if (db < 0) db += 6;
                    sa += Z6_A[da] + Z6_A[db];
                    sb += Z6_B[da] + Z6_B[db];
                }
                int64_t nm = eis_norm(sa, sb);
                if (nm > nmx) nmx = nm;
                nE += (s == 11) ? nm : 2 * nm;
            }
            int64_t nrAa = 1, nrAb = 0, nrBa = 1, nrBb = 0;
            for (int j = 0; j < 22; j++) {
                nrAa += Z6_A[A[j]]; nrAb += Z6_B[A[j]];
                nrBa += Z6_A[B[j]]; nrBb += Z6_B[B[j]];
            }
            int64_t nobj = nE + 2 * (eis_norm(nrAa, nrAb) + eis_norm(nrBa, nrBb));
            int64_t dobj = nobj - obj;
            if (dobj <= 0 || ((double)(B22RNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dobj / temp)) {
                obj = nobj; E = nE;
                if (nobj < w->best_E || (nobj == w->best_E && nmx < w->best_max_norm)) {
                    w->best_E = nobj;
                    w->best_max_norm = nmx;
                }
                if (nobj == 0) {
                    if (verify_2bordered_22(A, B)) {
                        w->hit = 1;
                        memcpy(w->sol_A, A, 22);
                        memcpy(w->sol_B, B, 22);
                        return NULL;
                    }
                }
            } else {
                arr[pos] = oldv;
                if (pair >= 0) arr[pair] = oldv;
            }
            if ((step & 511) == 511) temp *= 0.96;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1]
        : "certificates/bh46_6_cert.json";
    double t_start = wall_sec();

    /* ---- Positive Controls: BH(6,6) and BH(14,6) ---- */
    uint8_t A3[3], B3[3], A7[7], B7[7];
    int ok6 = find_small_bh6(3, A3, B3);
    int ok14 = find_small_bh6(7, A7, B7);
    fprintf(stderr, "[pos_ctrl] BH(6,6)=%d, BH(14,6)=%d\n", ok6, ok14);

    /* ---- Audit (a): Eisenstein norm a^2+ab+b^2 = 46 & 5 feasible pairs ---- */
    int norm46_sols = 0;
    int rep[47] = {0};
    for (int a = -20; a <= 20; a++) {
        for (int b = -20; b <= 20; b++) {
            int64_t nm = eis_norm(a, b);
            if (nm == 46) norm46_sols++;
            if (nm >= 0 && nm <= 46) rep[nm] = 1;
        }
    }
    int pairs[16][2], npairs = 0, both_sq_pairs = 0;
    for (int x = 0; x <= 23; x++) {
        int y = 46 - x;
        if (rep[x] && rep[y]) {
            pairs[npairs][0] = x; pairs[npairs][1] = y; npairs++;
            int sx = (int)llround(sqrt((double)x));
            int sy = (int)llround(sqrt((double)y));
            if (sx*sx == x && sy*sy == y) both_sq_pairs++;
        }
    }
    fprintf(stderr, "[norm_audit] N(z)=46 sols=%d, feasible_pairs=%d, both_square_pairs=%d\n",
            norm46_sols, npairs, both_sq_pairs);

    /* ---- Audit (a2): Exhaustive Z_23 U11-invariant 2-circulant (46656 states) ---- */
    int u11_states = 0, u11_sols = 0;
    int64_t u11_min_e = 0, u11_min_mx = 0;
    double t0 = wall_sec();
    audit_u11_z23(&u11_states, &u11_sols, &u11_min_e, &u11_min_mx);
    double u11_sec = wall_sec() - t0;
    fprintf(stderr, "[z23_u11 exhaustive] states=%d sols=%d min_E=%lld min_max_norm=%lld (%.3fs)\n",
            u11_states, u11_sols, (long long)u11_min_e, (long long)u11_min_mx, u11_sec);

    /* ---- Attack (b1): 16-thread Z_23 U2-sym & mixed conj-sym 2-circulant (35s) ---- */
    t0 = wall_sec();
    pthread_t th[16];
    BH23Worker w23[16];
    for (int i = 0; i < 16; i++) {
        memset(&w23[i], 0, sizeof(BH23Worker));
        w23[i].tid = i;
        if (i < 10) {
            w23[i].mode = 0; /* sym + sym across all 5 pairs (2 threads each) */
            w23[i].pair_idx = i % 5;
        } else {
            w23[i].mode = 1; /* conj-sym + sym on square-containing pairs (9,37) & (21,25) */
            w23[i].pair_idx = (i % 2 == 0) ? 2 : 4;
        }
        w23[i].budget_sec = 35.0;
        pthread_create(&th[i], NULL, worker_bh23, &w23[i]);
    }
    for (int i = 0; i < 16; i++) pthread_join(th[i], NULL);
    double b23_sec = wall_sec() - t0;

    uint64_t tot23_steps = 0;
    int64_t best23_E = 1000000000LL, best23_mx = 1000000000LL;
    int hit23 = -1;
    for (int i = 0; i < 16; i++) {
        tot23_steps += w23[i].steps;
        if (w23[i].hit && hit23 < 0) hit23 = i;
        if (w23[i].best_E < best23_E || (w23[i].best_E == best23_E && w23[i].best_max_norm < best23_mx)) {
            best23_E = w23[i].best_E; best23_mx = w23[i].best_max_norm;
        }
    }
    fprintf(stderr, "[z23_u2 probe] hit=%d steps=%llu best_E=%lld best_max_norm=%lld (%.3fs)\n",
            hit23 >= 0, (unsigned long long)tot23_steps, (long long)best23_E, (long long)best23_mx, b23_sec);

    /* ---- Attack (b2): 16-thread 2*(22+1) two-bordered 2-circulant (35s) ---- */
    t0 = wall_sec();
    Border22Worker w22[16];
    for (int i = 0; i < 16; i++) {
        memset(&w22[i], 0, sizeof(Border22Worker));
        w22[i].tid = i;
        w22[i].budget_sec = (hit23 >= 0) ? 1.0 : 35.0;
        pthread_create(&th[i], NULL, worker_border22, &w22[i]);
    }
    for (int i = 0; i < 16; i++) pthread_join(th[i], NULL);
    double b22_sec = wall_sec() - t0;

    uint64_t tot22_steps = 0;
    int64_t best22_E = 1000000000LL, best22_mx = 1000000000LL;
    int hit22 = -1;
    for (int i = 0; i < 16; i++) {
        tot22_steps += w22[i].steps;
        if (w22[i].hit && hit22 < 0) hit22 = i;
        if (w22[i].best_E < best22_E || (w22[i].best_E == best22_E && w22[i].best_max_norm < best22_mx)) {
            best22_E = w22[i].best_E; best22_mx = w22[i].best_max_norm;
        }
    }
    fprintf(stderr, "[2*(22+1) probe] hit=%d steps=%llu best_obj=%lld best_max_norm=%lld (%.3fs)\n",
            hit22 >= 0, (unsigned long long)tot22_steps, (long long)best22_E, (long long)best22_mx, b22_sec);

    int any_hit = (hit23 >= 0 || hit22 >= 0);

    /* ---- Write JSON certificate ---- */
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen out_json"); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"target\": \"BH(46, 6) Szollosi conjecture minimal open order\",\n");
    fprintf(fp, "  \"arithmetic_ring\": \"Exact Eisenstein Z[zeta_6], zero floating point in verification\",\n");
    fprintf(fp, "  \"total_wall_sec\": %.3f,\n", wall_sec() - t_start);
    fprintf(fp, "  \"positive_controls\": {\n");
    fprintf(fp, "    \"bh6_6_2circ\": {\"verified_HHstar_exact\": %s},\n", ok6 ? "true" : "false");
    fprintf(fp, "    \"bh14_6_2circ\": {\"verified_HHstar_exact\": %s},\n", ok14 ? "true" : "false");
    fprintf(fp, "    \"passed\": %s\n", (ok6 && ok14) ? "true" : "false");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"eisenstein_norm_46_obstruction\": {\n");
    fprintf(fp, "    \"equation\": \"a^2 + a*b + b^2 = 46\",\n");
    fprintf(fp, "    \"integer_solutions\": %d,\n", norm46_sols);
    fprintf(fp, "    \"reason\": \"v_23(46) = 1 (odd) and 23 = 2 (mod 3) is inert in Z[zeta_6]; blocks ALL 1-bordered abelian group-developed BH(46,6) for |G|=45=3^2*5 via order-3 character chi\",\n");
    fprintf(fp, "    \"feasible_norm_pairs_sum_46\": [");
    for (int i = 0; i < npairs; i++) fprintf(fp, "[%d,%d]%s", pairs[i][0], pairs[i][1], (i+1<npairs)?",":"");
    fprintf(fp, "],\n");
    fprintf(fp, "    \"both_square_pairs\": %d\n", both_sq_pairs);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"z23_u11_exhaustive\": {\n");
    fprintf(fp, "    \"exhaustive\": true,\n");
    fprintf(fp, "    \"states_checked\": %d,\n", u11_states);
    fprintf(fp, "    \"solutions_found\": %d,\n", u11_sols);
    fprintf(fp, "    \"min_paf_norm_sum\": %lld,\n", (long long)u11_min_e);
    fprintf(fp, "    \"min_paf_max_norm\": %lld,\n", (long long)u11_min_mx);
    fprintf(fp, "    \"wall_sec\": %.3f\n", u11_sec);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"timed_probe_z23_u2_sym_and_conjsym\": {\n");
    fprintf(fp, "    \"sa_steps\": %llu,\n", (unsigned long long)tot23_steps);
    fprintf(fp, "    \"solution_found\": %s,\n", (hit23 >= 0) ? "true" : "false");
    fprintf(fp, "    \"best_paf_norm_sum\": %lld,\n", (long long)best23_E);
    fprintf(fp, "    \"best_paf_max_norm\": %lld,\n", (long long)best23_mx);
    fprintf(fp, "    \"wall_sec\": %.3f\n", b23_sec);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"timed_probe_2x22_plus_1_bordered\": {\n");
    fprintf(fp, "    \"sa_steps\": %llu,\n", (unsigned long long)tot22_steps);
    fprintf(fp, "    \"solution_found\": %s,\n", (hit22 >= 0) ? "true" : "false");
    fprintf(fp, "    \"best_obj_norm_sum\": %lld,\n", (long long)best22_E);
    fprintf(fp, "    \"best_paf_max_norm\": %lld,\n", (long long)best22_mx);
    fprintf(fp, "    \"wall_sec\": %.3f\n", b22_sec);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"explicit_bh46_6_solution_found\": %s", any_hit ? "true" : "false");
    if (hit23 >= 0) {
        fprintf(fp, ",\n  \"witness_type\": \"2-circulant Z_23\",\n  \"A\": [");
        for (int i = 0; i < 23; i++) fprintf(fp, "%d%s", w23[hit23].sol_A[i], (i<22)?",":"");
        fprintf(fp, "],\n  \"B\": [");
        for (int i = 0; i < 23; i++) fprintf(fp, "%d%s", w23[hit23].sol_B[i], (i<22)?",":"");
        fprintf(fp, "]\n");
    } else if (hit22 >= 0) {
        fprintf(fp, ",\n  \"witness_type\": \"2*(22+1) bordered 2-circulant\",\n  \"A\": [");
        for (int i = 0; i < 22; i++) fprintf(fp, "%d%s", w22[hit22].sol_A[i], (i<21)?",":"");
        fprintf(fp, "],\n  \"B\": [");
        for (int i = 0; i < 22; i++) fprintf(fp, "%d%s", w22[hit22].sol_B[i], (i<21)?",":"");
        fprintf(fp, "]\n");
    } else {
        fprintf(fp, "\n");
    }
    fprintf(fp, "}\n");
    fclose(fp);
    return 0;
}
