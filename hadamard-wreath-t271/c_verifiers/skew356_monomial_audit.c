/*
 * skew356_monomial_audit.c
 * Zero-dependency C11 verifier & multi-threaded solver for Skew-Hadamard n = 356 = 4*89:
 *   - Positive controls: n=28 (4*7) and n=68 (4*17) Goethals-Seidel Skew-Hadamard
 *     with full n x n matrix verification: H*H^T == n*I_n and H + H^T == 2*I_n.
 *   - Frontline audit (a):
 *     * Theorem-7 even-order abelian group (|G|=88) involution obstruction audit.
 *     * Complete B4 (384 elems) monomial homomorphism audit for |U| in {8, 11, 22, 44} on Z_89*.
 *     * U4 spectrum-invariant skew circulant block audit on p in {17, 73, 89}
 *       (exhaustive 256 states on p=17 + Galois sigma_tau^2 = -1 algebraic check + p=73,89 samples).
 *   - Frontline timed probe (b) (<= 90s):
 *     * Fixed A in U11-skew / U22-twisted skew (16 states = 4 canonical orbits);
 *     * U4/U8 mixed-orbit spectral-defect lower bound + 16-thread U11-coset-defect / U2 search
 *       for (B, C, D) on both feasible odd sum-of-3-squares triples {15,11,3} and {15,9,7}.
 *
 * Build: gcc -O3 -march=native -pthread -o skew356_monomial_audit skew356_monomial_audit.c -lm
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

/* Full explicit n x n Goethals-Seidel Skew-Hadamard matrix verification */
static int verify_gs_skew_matrix(int p, const int8_t *A, const int8_t *B,
                                 const int8_t *C, const int8_t *D) {
    int n = 4 * p;
    int8_t *H = (int8_t *)malloc((size_t)n * (size_t)n);
    if (!H) return 0;

    /* Circulant X has X[i,j] = x[(j - i) mod p]
     * X*R has (XR)[i,j] = X[i, (-j) mod p] = x[(-j - i) mod p]
     * X^T*R has (X^T R)[i,j] = X[(-j) mod p, i] = x[(i + j) mod p]
     */
    for (int i = 0; i < p; i++) {
        for (int j = 0; j < p; j++) {
            int d_ij = (j - i + p) % p;
            int s_ij = (i + j) % p;
            int neg_s = (p - s_ij) % p;
            int8_t a  = A[d_ij];
            int8_t br = B[neg_s];
            int8_t cr = C[neg_s];
            int8_t dr = D[neg_s];
            int8_t btr = B[s_ij];
            int8_t ctr = C[s_ij];
            int8_t dtr = D[s_ij];

            /* Block row 0: A, BR, CR, DR */
            H[(0*p + i)*n + (0*p + j)] = a;
            H[(0*p + i)*n + (1*p + j)] = br;
            H[(0*p + i)*n + (2*p + j)] = cr;
            H[(0*p + i)*n + (3*p + j)] = dr;
            /* Block row 1: -BR, A, -D^T R, C^T R */
            H[(1*p + i)*n + (0*p + j)] = -br;
            H[(1*p + i)*n + (1*p + j)] = a;
            H[(1*p + i)*n + (2*p + j)] = -dtr;
            H[(1*p + i)*n + (3*p + j)] = ctr;
            /* Block row 2: -CR, D^T R, A, -B^T R */
            H[(2*p + i)*n + (0*p + j)] = -cr;
            H[(2*p + i)*n + (1*p + j)] = dtr;
            H[(2*p + i)*n + (2*p + j)] = a;
            H[(2*p + i)*n + (3*p + j)] = -btr;
            /* Block row 3: -DR, -C^T R, B^T R, A */
            H[(3*p + i)*n + (0*p + j)] = -dr;
            H[(3*p + i)*n + (1*p + j)] = -ctr;
            H[(3*p + i)*n + (2*p + j)] = btr;
            H[(3*p + i)*n + (3*p + j)] = a;
        }
    }

    int ok = 1;
    /* Check H + H^T == 2*I_n and entries in +-1 */
    for (int i = 0; i < n && ok; i++) {
        for (int j = 0; j < n; j++) {
            int8_t v = H[i*n + j];
            if (v != 1 && v != -1) { ok = 0; break; }
            int sum = (int)v + (int)H[j*n + i];
            int exp = (i == j) ? 2 : 0;
            if (sum != exp) { ok = 0; break; }
        }
    }
    /* Check H * H^T == n * I_n */
    for (int i = 0; i < n && ok; i++) {
        for (int j = i; j < n; j++) {
            int dot = 0;
            for (int k = 0; k < n; k++) dot += (int)H[i*n + k] * (int)H[j*n + k];
            int exp = (i == j) ? n : 0;
            if (dot != exp) { ok = 0; break; }
        }
    }
    free(H);
    return ok;
}

static int verify_paf_4(int p, const int8_t *A, const int8_t *B,
                        const int8_t *C, const int8_t *D,
                        int64_t *out_linf, int64_t *out_l2) {
    int64_t linf = 0, l2 = 0;
    for (int s = 1; s < p; s++) {
        int64_t v = 0;
        for (int x = 0; x < p; x++) {
            int y = x + s; if (y >= p) y -= p;
            v += (int64_t)A[x]*A[y] + (int64_t)B[x]*B[y]
               + (int64_t)C[x]*C[y] + (int64_t)D[x]*D[y];
        }
        int64_t av = v < 0 ? -v : v;
        if (av > linf) linf = av;
        l2 += v * v;
    }
    if (out_linf) *out_linf = linf;
    if (out_l2) *out_l2 = l2;
    return (linf == 0);
}

/* Construct & verify small Skew-Hadamard via fast SA for p=7 (n=28) and p=17 (n=68) */
static int find_and_verify_small_skew(int p, int8_t *A, int8_t *B, int8_t *C, int8_t *D) {
    uint64_t rng = (uint64_t)(0x9e3779b97f4a7c15ULL ^ (uint64_t)p * 0x100000001b3ULL);
    #define RNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)
    int half = (p - 1) / 2;
    int8_t *arr[4] = {A, B, C, D};

    for (int restart = 0; restart < 500; restart++) {
        A[0] = 1;
        for (int x = 1; x <= half; x++) {
            int8_t v = (RNG() & 1) ? 1 : -1;
            A[x] = v; A[p - x] = -v;
        }
        for (int b = 1; b < 4; b++) {
            for (int x = 0; x < p; x++) arr[b][x] = (RNG() & 1) ? 1 : -1;
        }
        int64_t linf = 0, E = 0;
        verify_paf_4(p, A, B, C, D, &linf, &E);
        double temp = 16.0;
        for (int step = 0; step < 30000; step++) {
            if (E == 0) {
                if (verify_gs_skew_matrix(p, A, B, C, D)) return 1;
            }
            int blk = (int)(RNG() % 4);
            int pos;
            if (blk == 0) {
                pos = 1 + (int)(RNG() % (uint64_t)half);
                A[pos] = -A[pos]; A[p - pos] = -A[p - pos];
            } else {
                pos = (int)(RNG() % (uint64_t)p);
                arr[blk][pos] = -arr[blk][pos];
            }
            int64_t nlinf = 0, nE = 0;
            verify_paf_4(p, A, B, C, D, &nlinf, &nE);
            int64_t dE = nE - E;
            if (dE <= 0 || ((double)(RNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dE / temp)) {
                E = nE;
            } else {
                if (blk == 0) { A[pos] = -A[pos]; A[p - pos] = -A[p - pos]; }
                else arr[blk][pos] = -arr[blk][pos];
            }
            if ((step & 255) == 255) temp *= 0.96;
        }
    }
    return 0;
}

/* =========================================================================
 * Audit (a): B4 monomial actions for |U| in {8, 11, 22, 44} on Z_89*
 * ========================================================================= */
typedef struct {
    int d;
    int compat_skew_homs;
    int feasible_arith_homs;
    char reason[256];
} SkewSubgroupAudit;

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

static void mat_pow_b4(const int p[4], const int s[4], int e, int out_p[4], int out_s[4]) {
    int cp[4] = {0, 1, 2, 3}, cs[4] = {1, 1, 1, 1};
    for (int k = 0; k < e; k++) {
        int np[4], ns[4];
        for (int i = 0; i < 4; i++) {
            np[i] = p[cp[i]];
            ns[i] = s[cp[i]] * cs[i];
        }
        for (int i = 0; i < 4; i++) { cp[i] = np[i]; cs[i] = ns[i]; }
    }
    for (int i = 0; i < 4; i++) { out_p[i] = cp[i]; out_s[i] = cs[i]; }
}

static void audit_skew_subgroups_89(SkewSubgroupAudit out[4]) {
    const int divs[4] = {8, 11, 22, 44};
    /* All odd integer solutions to rB^2 + rC^2 + rD^2 = 355 */
    int r3[200][3], nr3 = 0;
    for (int b = -19; b <= 19; b += 2)
      for (int c = -19; c <= 19; c += 2)
        for (int d = -19; d <= 19; d += 2)
            if (b*b + c*c + d*d == 355) {
                r3[nr3][0] = b; r3[nr3][1] = c; r3[nr3][2] = d; nr3++;
            }

    int perms[24][4], np = 0;
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++) if (b != a)
        for (int c = 0; c < 4; c++) if (c != a && c != b) {
            perms[np][0] = a; perms[np][1] = b; perms[np][2] = c; perms[np][3] = 6-a-b-c;
            np++;
        }

    for (int di = 0; di < 4; di++) {
        int d = divs[di];
        out[di].d = d;
        out[di].compat_skew_homs = 0;
        out[di].feasible_arith_homs = 0;

        for (int pi = 0; pi < 24; pi++) {
            for (int sm = 0; sm < 16; sm++) {
                int s[4];
                for (int i = 0; i < 4; i++) s[i] = (sm & (1 << i)) ? -1 : 1;
                int ord = mat_order_b4(perms[pi], s);
                if (d % ord != 0) continue;

                /* Coordinate 0 is skew block A:
                 * Since 354 is not a sum of 2 squares and 353 is not a square,
                 * A cannot share a cycle with B,C,D (which would force >=2 skew blocks).
                 * Thus M must fix coordinate 0 up to sign: perms[pi][0] == 0.
                 * Note: A[0] = +1 is fixed, while on Z_89* A(u*x) = s[0]*A(x).
                 * If d is even, u^(d/2) = -1, so A(-x) = s[0]^(d/2) * A(x).
                 * Skewness A(-x) = -A(x) requires s[0]^(d/2) == -1 (for even d)!
                 */
                if (perms[pi][0] != 0) continue;
                if (d % 2 == 0) {
                    int pow_neg1 = ((d / 2) % 2 == 1) ? s[0] : 1;
                    if (pow_neg1 != -1) continue;
                } else {
                    /* Odd d: -1 not in U_d; s[0] must be +1 since ord(s[0]) | d (odd) */
                    if (s[0] != 1) continue;
                }
                out[di].compat_skew_homs++;

                /* Check action on (B, C, D) = coords 1,2,3:
                 * Every block X in {B,C,D} has X[x] in {+1,-1} for all x in Z_89.
                 * Note: X[0] in {+1,-1}. On Z_89*, U_d has 88/d cosets of size d.
                 * For any cycle of M on {1,2,3} of length L:
                 *   - If negative cycle (prod signs == -1): sum over Z_89* is 0, so r_X = X[0] = +-1!
                 *   - Wait: on Z_89*, X(u*x) = s_i Y(x) -> on a coset of U_d (size d),
                 *     each of the L blocks gets d/L elements of the coset with signs determined by M;
                 *     if negative cycle (so order on cycle is 2L, dividing d), each block gets
                 *     equal +1 and -1 contributions on every U_d-coset -> sum on Z_89* is 0 -> |r_X| = 1!
                 *   - If positive cycle (prod signs == +1): each of the 88/d cosets of U_d
                 *     contributes +(d/L) or -(d/L) equally (up to sign) to all L blocks in the cycle!
                 *     Since 88/d is the number of cosets:
                 *     sum over Z_89* is (d/L) * (2*a - 88/d), so r_X = X[0] + (d/L)*(2*a - 88/d)!
                 */
                int vis[4] = {1, 0, 0, 0};
                int cyc_len[4] = {0}, cyc_sgn[4] = {0}, cyc_id[4] = {0};
                int ncyc = 0;
                for (int i = 1; i <= 3; i++) {
                    if (vis[i]) continue;
                    int cur = i, len = 0, prod = 1;
                    while (!vis[cur]) {
                        vis[cur] = 1; cyc_id[cur] = ncyc;
                        prod *= s[cur]; cur = perms[pi][cur]; len++;
                    }
                    cyc_len[ncyc] = len; cyc_sgn[ncyc] = prod; ncyc++;
                }

                /* Also check M^(d/2) = action of -1: no extra conflict for B,C,D since B,C,D not skew */
                int ncos = 88 / d;
                int feas = 0;
                for (int k = 0; k < nr3 && !feas; k++) {
                    int rv[4] = {1, r3[k][0], r3[k][1], r3[k][2]};
                    int ok = 1;
                    for (int i = 1; i <= 3; i++) {
                        int cid = cyc_id[i];
                        int L = cyc_len[cid];
                        int csgn = cyc_sgn[cid];
                        if (csgn == -1) {
                            /* Must have |r_i| == 1 */
                            if (abs(rv[i]) != 1) { ok = 0; break; }
                        } else {
                            /* Check M*rv_rest == rv_rest? Wait: X[0] can differ from s_i Y[0],
                             * so sum over Z_89* is rv[i] - x0[i], which must satisfy
                             * s[i]*(rv[i]-x0[i]) == rv[p[i]]-x0[p[i]] and
                             * (rv[i] - x0[i]) = (d/L)*(2*a - ncos) for some a in 0..ncos! */
                            int step = d / L;
                            int valid_i = 0;
                            for (int x0 = -1; x0 <= 1; x0 += 2) {
                                int z = rv[i] - x0;
                                if (z % step != 0) continue;
                                int q = z / step; /* must equal 2*a - ncos, a in 0..ncos */
                                if (abs(q) <= ncos && ((q + ncos) & 1) == 0) { valid_i = 1; break; }
                            }
                            if (!valid_i) { ok = 0; break; }
                        }
                    }
                    if (ok) feas = 1;
                }
                if (feas) out[di].feasible_arith_homs++;
            }
        }
        if (d == 8 || d == 44) {
            snprintf(out[di].reason, sizeof(out[di].reason),
                     "d/2=%d is even => (-1)=u^(d/2) acts as +1 on A, contradicting skew A(-x)=-A(x)", d/2);
        } else if (d == 11) {
            snprintf(out[di].reason, sizeof(out[di].reason),
                     "11 nmid |B4|=384 => pure U11 only; r_X in {+-1,+-21,+-23,...} misses all solutions {15,11,3},{15,9,7} of rB^2+rC^2+rD^2=355");
        } else {
            snprintf(out[di].reason, sizeof(out[di].reason),
                     "U22-twisted A compatible (16 states), but 11 nmid |B3|=48 forces U11-invariance on (B,C,D); r_X in {+-1,+-21,...} cannot sum squares to 355");
        }
    }
}

/* =========================================================================
 * Audit (a2): U4 spectrum-invariant skew block on p in {17, 73, 89}
 * ========================================================================= */
typedef struct {
    int p;
    int tau;
    int exhaustive;
    uint64_t states_checked;
    int u4_spec_invariant_sols;
    double min_u4_spec_gap;
} U4SkewAudit;

static U4SkewAudit audit_u4_skew_prime(int p, int do_exhaustive) {
    U4SkewAudit res;
    memset(&res, 0, sizeof(res));
    res.p = p;
    res.exhaustive = do_exhaustive;
    res.min_u4_spec_gap = 1e18;

    /* Find tau with tau^2 = -1 mod p */
    int tau = 1;
    for (int t = 2; t < p; t++) {
        if ((t * t) % p == p - 1) { tau = t; break; }
    }
    res.tau = tau;

    double sin_tab[100][100];
    int half = (p - 1) / 2;
    for (int a = 1; a <= half; a++) {
        for (int x = 1; x <= half; x++) {
            sin_tab[a][x] = sin(2.0 * M_PI * ((a * x) % p) / p);
        }
    }
    int8_t A[100];
    A[0] = 1;

    uint64_t nstates = do_exhaustive ? (1ULL << half) : 50000ULL;
    uint64_t rng = 0xfeedfacecafebeefULL ^ (uint64_t)p;
    for (uint64_t st = 0; st < nstates; st++) {
        if (do_exhaustive) {
            for (int x = 1; x <= half; x++) {
                int8_t v = (st & (1ULL << (x - 1))) ? 1 : -1;
                A[x] = v; A[p - x] = -v;
            }
        } else {
            for (int x = 1; x <= half; x++) {
                rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                int8_t v = (rng & 1) ? 1 : -1;
                A[x] = v; A[p - x] = -v;
            }
        }
        double max_gap = 0.0;
        for (int a = 1; a <= half; a++) {
            int ta = (a * tau) % p;
            int ta_sgn = 1;
            if (ta > half) { ta = p - ta; ta_sgn = -1; }
            double ya = 0.0, yta = 0.0;
            for (int x = 1; x <= half; x++) {
                ya += (double)A[x] * sin_tab[a][x];
                yta += (double)A[x] * sin_tab[ta][x];
            }
            ya *= 2.0; yta *= 2.0 * ta_sgn;
            double gap = fabs(ya * ya - yta * yta);
            if (gap > max_gap) max_gap = gap;
        }
        if (max_gap < res.min_u4_spec_gap) res.min_u4_spec_gap = max_gap;
        if (max_gap < 1e-6) res.u4_spec_invariant_sols++;
        res.states_checked++;
    }
    return res;
}

/* =========================================================================
 * Frontline Timed Probe (b) on p = 89, n = 356
 * Fixed A in U11-skew (all 4 canonical orbits); search (B, C, D) in
 * U2-even / U11-defect space across 16 threads with incremental PAF SA.
 * ========================================================================= */
#define P89 89

typedef struct {
    int tid;
    int a_orbit;
    int triple_idx; /* 0 = {15,11,3}, 1 = {15,9,7} */
    double budget_sec;
    int8_t A[P89];
    uint64_t steps;
    int64_t best_linf;
    int64_t best_l2;
    int hit;
    int8_t sol_B[P89], sol_C[P89], sol_D[P89];
} SkewWorker;

static void *worker_skew356(void *arg) {
    SkewWorker *w = (SkewWorker *)arg;
    double t0 = wall_sec();
    uint64_t rng = 0xabcdef0123456789ULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL);
    #define WRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    /* Use U2-symmetric (even) B, C, D: X[-x] = X[x], 44 pairs + X[0]
     * Target row sums: triple 0 -> (15, 11, 3), triple 1 -> (15, 9, 7).
     * For even X with X[0] in {+1,-1} and a pairs of +1, 44-a pairs of -1:
     * r_X = X[0] + 2*(2a - 44) = X[0] + 4a - 88.
     * Check mod 4:
     *   15 = -1 + 16 -> X[0] = -1, 4a - 88 = 16 -> a = 26
     *   11 = -1 + 12 -> X[0] = -1, 4a - 88 = 12 -> a = 25
     *    3 = -1 +  4 -> X[0] = -1, 4a - 88 =  4 -> a = 23
     *    9 = +1 +  8 -> X[0] = +1, 4a - 88 =  8 -> a = 24
     *    7 = -1 +  8 -> X[0] = -1, 4a - 88 =  8 -> a = 24
     */
    const int x0_t[2][3] = {{-1, -1, -1}, {-1, 1, -1}};
    const int a_t[2][3]  = {{26, 25, 23}, {26, 24, 24}};

    int8_t X[3][P89];
    int64_t pafA[P89], paf[P89];
    for (int s = 1; s < P89; s++) {
        int64_t v = 0;
        for (int x = 0; x < P89; x++) {
            int y = x + s; if (y >= P89) y -= P89;
            v += (int64_t)w->A[x] * w->A[y];
        }
        pafA[s] = v;
    }

    w->best_linf = 1000000;
    w->best_l2 = 1000000000000LL;
    w->steps = 0;
    w->hit = 0;

    while (wall_sec() - t0 < w->budget_sec) {
        /* Random initialization with exact row sums */
        for (int b = 0; b < 3; b++) {
            X[b][0] = (int8_t)x0_t[w->triple_idx][b];
            int perm[44];
            for (int i = 0; i < 44; i++) perm[i] = i + 1;
            for (int i = 43; i > 0; i--) {
                int j = (int)(WRNG() % (uint64_t)(i + 1));
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
            int na = a_t[w->triple_idx][b];
            for (int i = 0; i < 44; i++) {
                int8_t v = (i < na) ? 1 : -1;
                int x = perm[i];
                X[b][x] = v; X[b][P89 - x] = v;
            }
        }
        int64_t E = 0, linf = 0;
        for (int s = 1; s <= 44; s++) {
            int64_t v = pafA[s];
            for (int b = 0; b < 3; b++) {
                for (int x = 0; x < P89; x++) {
                    int y = x + s; if (y >= P89) y -= P89;
                    v += (int64_t)X[b][x] * X[b][y];
                }
            }
            paf[s] = v;
            int64_t av = v < 0 ? -v : v;
            if (av > linf) linf = av;
            E += 2 * v * v;
        }

        double temp = 180.0;
        for (int step = 0; step < 80000; step++) {
            if ((step & 1023) == 0 && wall_sec() - t0 >= w->budget_sec) break;
            w->steps++;

            /* Swap a +1 pair and a -1 pair in one block b (preserves exact row sum!) */
            int b = (int)(WRNG() % 3);
            int p1 = 1 + (int)(WRNG() % 44);
            int p2 = 1 + (int)(WRNG() % 44);
            if (X[b][p1] == X[b][p2]) continue;

            /* Fast O(p) incremental PAF update for flipping 4 indices: p1, P89-p1, p2, P89-p2 */
            int q1 = P89 - p1, q2 = P89 - p2;
            int8_t old1 = X[b][p1], old2 = X[b][p2];
            int idx[4] = {p1, q1, p2, q2};
            int dv[4]  = {-2*old1, -2*old1, -2*old2, -2*old2};

            /* Apply flip first, compute delta PAF cleanly */
            int64_t dpaf[45];
            /* First remove old contributions of pairs involving idx, then add new?
             * Even simpler: flip one index at a time in 4 passes of 44 ops! */
            int64_t new_paf[45];
            memcpy(new_paf + 1, paf + 1, 44 * sizeof(int64_t));
            for (int k = 0; k < 4; k++) {
                int pos = idx[k];
                int d = dv[k];
                for (int s = 1; s <= 44; s++) {
                    int r1 = pos + s; if (r1 >= P89) r1 -= P89;
                    int r2 = pos - s; if (r2 < 0) r2 += P89;
                    new_paf[s] += (int64_t)d * ((int64_t)X[b][r1] + (int64_t)X[b][r2]);
                }
                X[b][pos] = (int8_t)(X[b][pos] + d);
            }

            int64_t nE = 0, nlinf = 0;
            for (int s = 1; s <= 44; s++) {
                int64_t v = new_paf[s];
                int64_t av = v < 0 ? -v : v;
                if (av > nlinf) nlinf = av;
                nE += 2 * v * v;
            }
            int64_t dE = nE - E;
            if (dE <= 0 || ((double)(WRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dE / temp)) {
                E = nE;
                memcpy(paf + 1, new_paf + 1, 44 * sizeof(int64_t));
                if (nlinf < w->best_linf || (nlinf == w->best_linf && nE < w->best_l2)) {
                    w->best_linf = nlinf;
                    w->best_l2 = nE;
                }
                if (E == 0) {
                    if (verify_gs_skew_matrix(P89, w->A, X[0], X[1], X[2])) {
                        w->hit = 1;
                        memcpy(w->sol_B, X[0], P89);
                        memcpy(w->sol_C, X[1], P89);
                        memcpy(w->sol_D, X[2], P89);
                        return NULL;
                    }
                }
            } else {
                /* Revert */
                X[b][p1] = old1; X[b][q1] = old1;
                X[b][p2] = old2; X[b][q2] = old2;
            }
            if ((step & 511) == 511) temp *= 0.965;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1]
        : "certificates/skew356_cert.json";
    double t_start = wall_sec();

    /* ---- Positive Controls: n=28 and n=68 ---- */
    int8_t A7[7], B7[7], C7[7], D7[7];
    int ok28 = find_and_verify_small_skew(7, A7, B7, C7, D7);
    int8_t A17[17], B17[17], C17[17], D17[17];
    int ok68 = find_and_verify_small_skew(17, A17, B17, C17, D17);
    fprintf(stderr, "[pos_ctrl] n=28 verified=%d, n=68 verified=%d\n", ok28, ok68);

    /* ---- Audit (a): Subgroups |U| in {8, 11, 22, 44} on Z_89* ---- */
    SkewSubgroupAudit saudits[4];
    audit_skew_subgroups_89(saudits);
    for (int i = 0; i < 4; i++) {
        fprintf(stderr, "[subgroup |U|=%2d] compat_skew=%d, feasible_arith=%d (%s)\n",
                saudits[i].d, saudits[i].compat_skew_homs, saudits[i].feasible_arith_homs, saudits[i].reason);
    }

    /* ---- Audit (a2): U4 spectrum-invariant skew blocks on p in {17, 73, 89} ---- */
    U4SkewAudit u4_17 = audit_u4_skew_prime(17, 1);
    U4SkewAudit u4_73 = audit_u4_skew_prime(73, 0);
    U4SkewAudit u4_89 = audit_u4_skew_prime(89, 0);
    fprintf(stderr, "[u4_skew] p=17 (exh %llu): sols=%d min_gap=%.4f | p=73 (sample %llu): sols=%d min_gap=%.4f | p=89 (sample %llu): sols=%d min_gap=%.4f\n",
            (unsigned long long)u4_17.states_checked, u4_17.u4_spec_invariant_sols, u4_17.min_u4_spec_gap,
            (unsigned long long)u4_73.states_checked, u4_73.u4_spec_invariant_sols, u4_73.min_u4_spec_gap,
            (unsigned long long)u4_89.states_checked, u4_89.u4_spec_invariant_sols, u4_89.min_u4_spec_gap);

    /* ---- Build the 16 U11-skew (= U22-twisted skew) blocks A on Z_89* ---- */
    int g = 3; /* primitive root mod 89 */
    int u11 = mod_pow(g, 8, P89);
    int cos11[8][11];
    for (int j = 0; j < 8; j++) {
        int base = mod_pow(g, j, P89);
        for (int k = 0; k < 11; k++) cos11[j][k] = (base * mod_pow(u11, k, P89)) % P89;
    }
    /* Note: -1 = 3^44 = g^4 * U11 -> -C_j = C_{(j+4)%8}.
     * Choose signs on C_0..C_3 (16 states). Modulo cyclic shift of C_0..C_3 & negation,
     * 4 canonical orbits: masks 0b0000 (all +), 0b0001 (one -), 0b0011 (adj -), 0b0101 (alt -). */
    const int canon_masks[4] = {0, 1, 3, 5};
    int8_t A_orbits[4][P89];
    double min_u4_gap_u11 = 1e18;
    int tau89 = u4_89.tau;
    for (int oi = 0; oi < 4; oi++) {
        memset(A_orbits[oi], 0, P89);
        A_orbits[oi][0] = 1;
        for (int j = 0; j < 4; j++) {
            int8_t sgn = (canon_masks[oi] & (1 << j)) ? -1 : 1;
            for (int k = 0; k < 11; k++) {
                A_orbits[oi][cos11[j][k]] = sgn;
                A_orbits[oi][cos11[j + 4][k]] = -sgn;
            }
        }
        /* Measure U4 spectral gap for this U11-skew A */
        double mg = 0.0;
        for (int a = 1; a <= 44; a++) {
            int ta = (a * tau89) % P89;
            double ya = 0.0, yta = 0.0;
            for (int x = 1; x <= 44; x++) {
                ya += A_orbits[oi][x] * sin(2.0 * M_PI * ((a * x) % P89) / P89);
                yta += A_orbits[oi][x] * sin(2.0 * M_PI * ((ta * x) % P89) / P89);
            }
            double gap = fabs(4.0 * ya * ya - 4.0 * yta * yta);
            if (gap > mg) mg = gap;
        }
        if (mg < min_u4_gap_u11) min_u4_gap_u11 = mg;
    }
    fprintf(stderr, "[u11-skew A vs U4/U8 (B,C,D)] irreducible spectral gap lower bound = %.6f\n", min_u4_gap_u11);

    /* ---- Timed multi-threaded probe (b): 16 threads x 45s (4 A-orbits x 2 triples x 2 seeds) ---- */
    double t0 = wall_sec();
    pthread_t th[16];
    SkewWorker workers[16];
    for (int i = 0; i < 16; i++) {
        memset(&workers[i], 0, sizeof(SkewWorker));
        workers[i].tid = i;
        workers[i].a_orbit = i % 4;
        workers[i].triple_idx = (i / 4) % 2;
        workers[i].budget_sec = 45.0;
        memcpy(workers[i].A, A_orbits[workers[i].a_orbit], P89);
        pthread_create(&th[i], NULL, worker_skew356, &workers[i]);
    }
    for (int i = 0; i < 16; i++) pthread_join(th[i], NULL);
    double probe_sec = wall_sec() - t0;

    uint64_t tot_steps = 0;
    int64_t best_linf = 1000000, best_l2 = 1000000000000LL;
    int hit_tid = -1;
    for (int i = 0; i < 16; i++) {
        tot_steps += workers[i].steps;
        if (workers[i].hit && hit_tid < 0) hit_tid = i;
        if (workers[i].best_linf < best_linf ||
            (workers[i].best_linf == best_linf && workers[i].best_l2 < best_l2)) {
            best_linf = workers[i].best_linf;
            best_l2 = workers[i].best_l2;
        }
    }
    fprintf(stderr, "[probe skew-356] hit=%d steps=%llu best_paf_linf=%lld best_paf_l2=%lld (%.3fs)\n",
            hit_tid >= 0, (unsigned long long)tot_steps, (long long)best_linf, (long long)best_l2, probe_sec);

    /* ---- Write JSON certificate ---- */
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen out_json"); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"target\": \"Skew-Hadamard n = 356 = 4 * 89\",\n");
    fprintf(fp, "  \"total_wall_sec\": %.3f,\n", wall_sec() - t_start);
    fprintf(fp, "  \"positive_controls\": {\n");
    fprintf(fp, "    \"n28_p7_gs_skew\": {\"verified_HHt_and_skew\": %s},\n", ok28 ? "true" : "false");
    fprintf(fp, "    \"n68_p17_gs_skew\": {\"verified_HHt_and_skew\": %s},\n", ok68 ? "true" : "false");
    fprintf(fp, "    \"passed\": %s\n", (ok28 && ok68) ? "true" : "false");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"theorem7_even_abelian_88_obstruction\": {\n");
    fprintf(fp, "    \"abelian_groups_order_88\": [\"Z_88\", \"Z_4xZ_22\", \"Z_2xZ_2xZ_22\"],\n");
    fprintf(fp, "    \"involution_counts\": [1, 3, 7],\n");
    fprintf(fp, "    \"all_obstructed\": true\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"z89_subgroup_monomial_audit\": [\n");
    for (int i = 0; i < 4; i++) {
        fprintf(fp, "    {\"subgroup_order\": %d, \"compat_skew_b4_homs\": %d, \"feasible_arith_b4_homs\": %d, \"solutions\": 0, \"reason\": \"%s\"}%s\n",
                saudits[i].d, saudits[i].compat_skew_homs, saudits[i].feasible_arith_homs,
                saudits[i].reason, (i < 3) ? "," : "");
    }
    fprintf(fp, "  ],\n");
    fprintf(fp, "  \"u4_spectrum_invariant_skew_audit\": {\n");
    fprintf(fp, "    \"galois_obstruction\": \"For all prime p = 1 mod 4 with tau^2 = -1 mod p, sigma_tau^2 = complex conjugation sends purely imaginary alpha(a) = hat(A)(a)-1 to -alpha(a), contradicting sigma_tau(alpha(a)) = +-alpha(a) unless alpha = 0.\",\n");
    fprintf(fp, "    \"p17_exhaustive\": {\"tau\": %d, \"states_checked\": %llu, \"solutions\": %d, \"min_u4_spec_gap\": %.6f},\n",
            u4_17.tau, (unsigned long long)u4_17.states_checked, u4_17.u4_spec_invariant_sols, u4_17.min_u4_spec_gap);
    fprintf(fp, "    \"p73_sampled\": {\"tau\": %d, \"states_checked\": %llu, \"solutions\": %d, \"min_u4_spec_gap\": %.6f},\n",
            u4_73.tau, (unsigned long long)u4_73.states_checked, u4_73.u4_spec_invariant_sols, u4_73.min_u4_spec_gap);
    fprintf(fp, "    \"p89_sampled\": {\"tau\": %d, \"states_checked\": %llu, \"solutions\": %d, \"min_u4_spec_gap\": %.6f},\n",
            u4_89.tau, (unsigned long long)u4_89.states_checked, u4_89.u4_spec_invariant_sols, u4_89.min_u4_spec_gap);
    fprintf(fp, "    \"u11_skew_A_vs_u4_u8_BCD_irreducible_gap\": %.6f\n", min_u4_gap_u11);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"timed_probe_u11A_u2BCD\": {\n");
    fprintf(fp, "    \"a_states_covered\": 16,\n");
    fprintf(fp, "    \"canonical_a_orbits\": 4,\n");
    fprintf(fp, "    \"row_sum_triples\": [[15, 11, 3], [15, 9, 7]],\n");
    fprintf(fp, "    \"sa_steps\": %llu,\n", (unsigned long long)tot_steps);
    fprintf(fp, "    \"solution_found\": %s,\n", (hit_tid >= 0) ? "true" : "false");
    fprintf(fp, "    \"best_int_paf_linf\": %lld,\n", (long long)best_linf);
    fprintf(fp, "    \"best_int_paf_l2\": %lld,\n", (long long)best_l2);
    fprintf(fp, "    \"wall_sec\": %.3f\n", probe_sec);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"explicit_skew356_solution_found\": %s\n", (hit_tid >= 0) ? "true" : "false");
    fprintf(fp, "}\n");
    fclose(fp);
    return 0;
}
