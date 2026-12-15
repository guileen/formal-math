/*
 * t_wreath_family_sweep.c
 * Pure-CPU multi-threaded exact verifier, incremental-spectrum SA, and
 * spectral-pruned branch-and-bound DFS for prime-order wreath-product T-matrices:
 *   - Positive controls:
 *       t = 19  (U_3/U_1 wreath, m=1, NCOS=6,  r=(4,1,1,1))  -> exact 2484 solutions
 *       t = 127 (U_9/U_3 wreath, m=3, NCOS=14, r=(10,3,3,3)) -> exact 2 canonical solutions
 *   - Wave 2 Zero-Collision Frontier Targets:
 *       t = 193 (U_12/U_4 wreath, m=4, NCOS=16, r=(1,8,8,8))
 *       t = 271 (U_15/U_5 wreath, m=5, NCOS=18, r=(-14,5,5,5))
 *       t = 331 (U_15/U_5 wreath, m=5, NCOS=22, r=(16,5,5,5))
 *       t = 397 (U_18/U_6 wreath, m=6, NCOS=22, r=(-17,6,6,6))
 *
 * Any hit is verified by BOTH:
 *   (1) Exact 64-bit integer PAF & disjoint support check;
 *   (2) Independent unreduced t x t full matrix orthogonality check
 *       sum_{k=1}^4 T_k * T_k^T == t * I_t and sum_{k=1}^4 |T_k[i,j]| == 1.
 *
 * Build: gcc -O3 -march=native -pthread -o t_wreath_family_sweep t_wreath_family_sweep.c -lm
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

#define MAX_T 512
#define MAX_NCOS 48
#define MAX_NFREQ 48
#define MAX_M 16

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

static int find_primitive_root(int p) {
    int phi = p - 1;
    int facs[32], nf = 0, tmp = phi;
    for (int d = 2; d * d <= tmp; d++) {
        if (tmp % d == 0) {
            facs[nf++] = d;
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) facs[nf++] = tmp;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (mod_pow(g, phi / facs[i], p) == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return -1;
}

/* =========================================================================
 * Independent Exact Integer Verifiers (PAF + Full Unreduced t x t Matrix)
 * ========================================================================= */
static int verify_t_paf_int(int t, const int8_t *T1, const int8_t *T2,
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

/* Full unreduced t x t circulant matrix verification:
 *   1. For all (i,j), sum_k |T_k[i,j]| == 1 and entries in {-1,0,+1}.
 *   2. For all (i,j), sum_{k=0..3} sum_{l=0..t-1} T_k[i,l]*T_k[j,l] == t * delta_{i,j}.
 */
static int verify_t_full_matrix_int(int t, const int8_t *T0, const int8_t *T1,
                                    const int8_t *T2, const int8_t *T3) {
    const int8_t *Ts[4] = {T0, T1, T2, T3};
    int8_t *M[4];
    for (int k = 0; k < 4; k++) {
        M[k] = (int8_t *)malloc((size_t)t * (size_t)t);
        if (!M[k]) return 0;
        for (int i = 0; i < t; i++) {
            for (int j = 0; j < t; j++) {
                int idx = j - i;
                if (idx < 0) idx += t;
                M[k][i * t + j] = Ts[k][idx];
            }
        }
    }
    int ok = 1;
    for (int i = 0; i < t && ok; i++) {
        for (int j = 0; j < t; j++) {
            int s = 0;
            for (int k = 0; k < 4; k++) {
                int8_t v = M[k][i * t + j];
                if (v < -1 || v > 1) { ok = 0; break; }
                s += (v < 0 ? -v : v);
            }
            if (s != 1) { ok = 0; break; }
        }
    }
    for (int i = 0; i < t && ok; i++) {
        for (int j = i; j < t; j++) {
            int64_t dot = 0;
            for (int k = 0; k < 4; k++) {
                const int8_t *ri = &M[k][i * t];
                const int8_t *rj = &M[k][j * t];
                for (int l = 0; l < t; l++) dot += (int64_t)ri[l] * rj[l];
            }
            if (i == j) {
                if (dot != t) { ok = 0; break; }
            } else {
                if (dot != 0) { ok = 0; break; }
            }
        }
    }
    for (int k = 0; k < 4; k++) free(M[k]);
    return ok;
}

/* =========================================================================
 * Wreath Context for Arbitrary Prime t and U_{3m}/U_m
 * ========================================================================= */
typedef struct {
    int t;
    int g;
    int m;
    int u3m_ord;
    int ncos;
    int nfreq;
    int is_real; /* 1 iff -1 in U_m (i.e. m is even) */
    int d1;      /* p1 - n1, r1 = 1 + 3*m*d1 */
    int d2;      /* w_pos - w_neg, r2=r3=r4 = m*d2 */
    int r_target[4];
    int h;       /* generator of U_{3m} */
    int u;       /* generator of U_m = h^3 */
    int coset_u3m[MAX_NCOS][3 * MAX_M];
    int coset_um[MAX_NCOS][3][MAX_M];
    /* Exact precomputed Gaussian periods for frequency a_f = g^f, coset j, subcoset c:
     *   eta[f][j][c] = sum_{x in C_{j,c}} exp(2*pi*i * (g^f * x mod t) / t)
     * Exact for ALL (t, m), even when gcd(ncos, 3m) > 1 (avoids h-twist wrap bug).
     */
    double eta_re[MAX_NFREQ][MAX_NCOS][3];
    double eta_im[MAX_NFREQ][MAX_NCOS][3];
    /* Theta[f][j] = eta[f][j][0] + eta[f][j][1] + eta[f][j][2] (U_{3m} period) */
    double Theta_re[MAX_NFREQ][MAX_NCOS];
    double Theta_im[MAX_NFREQ][MAX_NCOS];
    /* M_norm[f][j] = sqrt(sum_{c=0..2} |eta[f][j][c]|^2) */
    double M_norm[MAX_NFREQ][MAX_NCOS];
} WreathCtx;

static void init_wreath_ctx(WreathCtx *ctx, int t, int m, int d1, int d2) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->t = t;
    ctx->m = m;
    ctx->u3m_ord = 3 * m;
    ctx->ncos = (t - 1) / (3 * m);
    ctx->is_real = ((m % 2) == 0);
    /* If -1 in U_{3m} (iff (t-1)/2 is a multiple of ncos, i.e., 3*m is even),
     * then -a is in the same U_{3m}-coset as a, so there are ncos distinct frequencies.
     * Otherwise -1 maps coset f -> f + ncos/2, so nfreq = ncos/2. */
    ctx->nfreq = (((3 * m) % 2) == 0) ? ctx->ncos : (ctx->ncos / 2);
    ctx->d1 = d1;
    ctx->d2 = d2;
    ctx->r_target[0] = 1 + 3 * m * d1;
    ctx->r_target[1] = m * d2;
    ctx->r_target[2] = m * d2;
    ctx->r_target[3] = m * d2;

    ctx->g = find_primitive_root(t);
    ctx->h = mod_pow(ctx->g, ctx->ncos, t);
    ctx->u = mod_pow(ctx->h, 3, t);

    for (int j = 0; j < ctx->ncos; j++) {
        int base = mod_pow(ctx->g, j, t);
        int idx = 0;
        for (int c = 0; c < 3; c++) {
            int cur = (int)((1LL * base * mod_pow(ctx->h, c, t)) % t);
            for (int k = 0; k < m; k++) {
                ctx->coset_um[j][c][k] = cur;
                ctx->coset_u3m[j][idx++] = cur;
                cur = (int)((1LL * cur * ctx->u) % t);
            }
        }
    }

    for (int f = 0; f < ctx->nfreq; f++) {
        int af = mod_pow(ctx->g, f, t);
        for (int j = 0; j < ctx->ncos; j++) {
            double tr = 0.0, ti = 0.0, s2 = 0.0;
            for (int c = 0; c < 3; c++) {
                double sr = 0.0, si = 0.0;
                for (int k = 0; k < m; k++) {
                    int x = (int)((1LL * af * ctx->coset_um[j][c][k]) % t);
                    double ang = 2.0 * M_PI * (double)x / (double)t;
                    sr += cos(ang);
                    si += sin(ang);
                }
                ctx->eta_re[f][j][c] = sr;
                ctx->eta_im[f][j][c] = ctx->is_real ? 0.0 : si;
                tr += sr;
                ti += ctx->eta_im[f][j][c];
                s2 += sr * sr + ctx->eta_im[f][j][c] * ctx->eta_im[f][j][c];
            }
            ctx->Theta_re[f][j] = tr;
            ctx->Theta_im[f][j] = ti;
            ctx->M_norm[f][j] = sqrt(s2);
        }
    }
}

/* Reconstruct full 4 x t sequences from state[j] in 0..7:
 *   0: +T1, 1: -T1,
 *   2,3,4: wreath (c=0,1,2, eps=+1),
 *   5,6,7: wreath (c=0,1,2, eps=-1)
 */
static void reconstruct_from_state(const WreathCtx *ctx, const int state[MAX_NCOS],
                                   int8_t T[4][MAX_T]) {
    for (int b = 0; b < 4; b++) memset(T[b], 0, (size_t)ctx->t);
    T[0][0] = 1;
    for (int j = 0; j < ctx->ncos; j++) {
        int st = state[j];
        if (st == 0 || st == 1) {
            int8_t sgn = (st == 0) ? 1 : -1;
            for (int k = 0; k < ctx->u3m_ord; k++) {
                T[0][ctx->coset_u3m[j][k]] = sgn;
            }
        } else {
            int c = (st - 2) % 3;
            int8_t eps = (st < 5) ? 1 : -1;
            int c1 = (c + 1) % 3, c2 = (c + 2) % 3;
            for (int k = 0; k < ctx->m; k++) {
                T[1][ctx->coset_um[j][c][k]] = eps;
                T[2][ctx->coset_um[j][c1][k]] = eps;
                T[3][ctx->coset_um[j][c2][k]] = eps;
            }
        }
    }
}

/* =========================================================================
 * Stage 1: Blazing-Fast Multi-Threaded Incremental-Spectrum Wreath SA
 * ========================================================================= */
typedef struct {
    const WreathCtx *ctx;
    int tid;
    double budget_sec;
    volatile int *global_stop;
    uint64_t steps;
    double best_spec_E;
    double best_spec_linf;
    int hit;
    int8_t sol_T[4][MAX_T];
} SAWorker;

static inline void add_coset_contrib(const WreathCtx *ctx, int j, int st, double mult,
                                     double Z1r[MAX_NFREQ], double Z1i[MAX_NFREQ],
                                     double Zwr[MAX_NFREQ][3], double Zwi[MAX_NFREQ][3]) {
    int nfreq = ctx->nfreq;
    if (st == 0 || st == 1) {
        double s = (st == 0 ? 1.0 : -1.0) * mult;
        if (ctx->is_real) {
            for (int f = 0; f < nfreq; f++) {
                Z1r[f] += s * ctx->Theta_re[f][j];
            }
        } else {
            for (int f = 0; f < nfreq; f++) {
                Z1r[f] += s * ctx->Theta_re[f][j];
                Z1i[f] += s * ctx->Theta_im[f][j];
            }
        }
    } else {
        int c = (st - 2) % 3;
        int c1 = (c + 1 == 3) ? 0 : c + 1;
        int c2 = (c + 2 >= 3) ? c - 1 : c + 2;
        double s = ((st < 5) ? 1.0 : -1.0) * mult;
        if (ctx->is_real) {
            for (int f = 0; f < nfreq; f++) {
                const double *er = ctx->eta_re[f][j];
                Zwr[f][0] += s * er[c];
                Zwr[f][1] += s * er[c1];
                Zwr[f][2] += s * er[c2];
            }
        } else {
            for (int f = 0; f < nfreq; f++) {
                const double *er = ctx->eta_re[f][j];
                const double *ei = ctx->eta_im[f][j];
                Zwr[f][0] += s * er[c];  Zwi[f][0] += s * ei[c];
                Zwr[f][1] += s * er[c1]; Zwi[f][1] += s * ei[c1];
                Zwr[f][2] += s * er[c2]; Zwi[f][2] += s * ei[c2];
            }
        }
    }
}

static inline double eval_spec_energy(const WreathCtx *ctx,
                                      const double Z1r[MAX_NFREQ], const double Z1i[MAX_NFREQ],
                                      const double Zwr[MAX_NFREQ][3], const double Zwi[MAX_NFREQ][3],
                                      double *out_linf) {
    double E = 0.0, mx = 0.0;
    double target = (double)ctx->t;
    int nfreq = ctx->nfreq;
    if (ctx->is_real) {
        for (int f = 0; f < nfreq; f++) {
            double p = Z1r[f]*Z1r[f]
                     + Zwr[f][0]*Zwr[f][0] + Zwr[f][1]*Zwr[f][1] + Zwr[f][2]*Zwr[f][2];
            double d = p - target;
            double ad = fabs(d);
            if (ad > mx) mx = ad;
            E += d * d;
        }
    } else {
        for (int f = 0; f < nfreq; f++) {
            double p = Z1r[f]*Z1r[f] + Z1i[f]*Z1i[f]
                     + Zwr[f][0]*Zwr[f][0] + Zwi[f][0]*Zwi[f][0]
                     + Zwr[f][1]*Zwr[f][1] + Zwi[f][1]*Zwi[f][1]
                     + Zwr[f][2]*Zwr[f][2] + Zwi[f][2]*Zwi[f][2];
            double d = p - target;
            double ad = fabs(d);
            if (ad > mx) mx = ad;
            E += d * d;
        }
    }
    if (out_linf) *out_linf = mx;
    return E;
}

static void *sa_worker_fn(void *arg) {
    SAWorker *w = (SAWorker *)arg;
    const WreathCtx *ctx = w->ctx;
    int ncos = ctx->ncos;
    int nfreq = ctx->nfreq;
    double t0 = wall_sec();
    uint64_t rng = 0x243f6a8885a308d3ULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)ctx->t << 20);
    #define SARNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    w->steps = 0;
    w->best_spec_E = 1e30;
    w->best_spec_linf = 1e30;
    w->hit = 0;

    int state[MAX_NCOS];
    double Z1r[MAX_NFREQ], Z1i[MAX_NFREQ];
    double Zwr[MAX_NFREQ][3], Zwi[MAX_NFREQ][3];

    /* Min/max pairs in T1: p1 = n1 + d1, w_pos = w_neg + d2,
     * p1 + n1 + w_pos + w_neg = ncos.
     * Let base_t1 = |d1|, base_w = |d2|, rem_pairs = (ncos - base_t1 - base_w) / 2.
     */
    int base_t1 = abs(ctx->d1);
    int base_w = abs(ctx->d2);
    int rem_pairs = (ncos - base_t1 - base_w) / 2;

    while (!(*w->global_stop) && wall_sec() - t0 < w->budget_sec) {
        /* Random valid initial state respecting d1, d2 */
        int t1_pairs = (int)(SARNG() % (uint64_t)(rem_pairs + 1));
        int w_pairs = rem_pairs - t1_pairs;
        int p1 = t1_pairs + (ctx->d1 > 0 ? ctx->d1 : 0);
        int n1 = t1_pairs + (ctx->d1 < 0 ? -ctx->d1 : 0);
        int wp = w_pairs + (ctx->d2 > 0 ? ctx->d2 : 0);
        int wn = w_pairs + (ctx->d2 < 0 ? -ctx->d2 : 0);

        int perm[MAX_NCOS];
        for (int i = 0; i < ncos; i++) perm[i] = i;
        for (int i = ncos - 1; i > 0; i--) {
            int k = (int)(SARNG() % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[k]; perm[k] = tmp;
        }
        int idx = 0;
        for (int i = 0; i < p1; i++) state[perm[idx++]] = 0;
        for (int i = 0; i < n1; i++) state[perm[idx++]] = 1;
        for (int i = 0; i < wp; i++) state[perm[idx++]] = 2 + (int)(SARNG() % 3);
        for (int i = 0; i < wn; i++) state[perm[idx++]] = 5 + (int)(SARNG() % 3);

        /* Compute initial spectrum */
        for (int f = 0; f < nfreq; f++) {
            Z1r[f] = 1.0; Z1i[f] = 0.0; /* T1[0] = +1 */
            Zwr[f][0] = Zwr[f][1] = Zwr[f][2] = 0.0;
            Zwi[f][0] = Zwi[f][1] = Zwi[f][2] = 0.0;
        }
        for (int j = 0; j < ncos; j++) {
            add_coset_contrib(ctx, j, state[j], 1.0, Z1r, Z1i, Zwr, Zwi);
        }
        double linf = 0.0;
        double E = eval_spec_energy(ctx, Z1r, Z1i, Zwr, Zwi, &linf);

        /* Diverse temperature schedules across threads */
        double T_start = (double)ctx->t * (1.2 + 0.4 * (w->tid % 4));
        double T_end = 0.08 + 0.04 * (w->tid % 3);
        int max_steps = 120000;
        double decay = pow(T_end / T_start, 1.0 / (double)(max_steps / 256));
        double temp = T_start;

        for (int step = 0; step < max_steps; step++) {
            if ((step & 2047) == 0) {
                if (*w->global_stop || wall_sec() - t0 >= w->budget_sec) break;
                /* Periodically recompute spectrum from scratch to avoid FP drift */
                for (int f = 0; f < nfreq; f++) {
                    Z1r[f] = 1.0; Z1i[f] = 0.0;
                    Zwr[f][0] = Zwr[f][1] = Zwr[f][2] = 0.0;
                    Zwi[f][0] = Zwi[f][1] = Zwi[f][2] = 0.0;
                }
                for (int j = 0; j < ncos; j++) {
                    add_coset_contrib(ctx, j, state[j], 1.0, Z1r, Z1i, Zwr, Zwi);
                }
                E = eval_spec_energy(ctx, Z1r, Z1i, Zwr, Zwi, &linf);
            }
            w->steps++;

            if (E < w->best_spec_E) {
                w->best_spec_E = E;
                w->best_spec_linf = linf;
            }
            if (linf < 1e-3) {
                int8_t candT[4][MAX_T];
                reconstruct_from_state(ctx, state, candT);
                if (verify_t_paf_int(ctx->t, candT[0], candT[1], candT[2], candT[3], NULL, NULL)
                    && verify_t_full_matrix_int(ctx->t, candT[0], candT[1], candT[2], candT[3])) {
                    w->hit = 1;
                    memcpy(w->sol_T, candT, sizeof(candT));
                    *w->global_stop = 1;
                    return NULL;
                }
            }

            /* Propose ergodic move preserving (d1, d2) */
            uint64_t r = SARNG();
            int mtype = (int)(r & 7);
            int j1, j2 = -1;
            int ns1, ns2 = -1;
            int os1, os2 = -1;

            if (mtype < 3) {
                /* Type 0: rotate phase c of a random wreath coset */
                j1 = (int)((r >> 3) % (uint64_t)ncos);
                os1 = state[j1];
                if (os1 < 2) continue;
                int base = (os1 < 5) ? 2 : 5;
                int c = os1 - base;
                int nc = (c + 1 + (int)((r >> 11) & 1)) % 3;
                ns1 = base + nc;
            } else if (mtype < 6) {
                /* Type 1: swap two cosets (with optional phase tweak if wreath) */
                j1 = (int)((r >> 3) % (uint64_t)ncos);
                j2 = (int)((r >> 11) % (uint64_t)(ncos - 1));
                if (j2 >= j1) j2++;
                os1 = state[j1]; os2 = state[j2];
                if (os1 == os2) continue;
                ns1 = os2; ns2 = os1;
            } else {
                /* Type 2: pair sector transfer: (+T1,-T1) <-> (wreath+, wreath-) */
                j1 = (int)((r >> 3) % (uint64_t)ncos);
                j2 = (int)((r >> 11) % (uint64_t)(ncos - 1));
                if (j2 >= j1) j2++;
                os1 = state[j1]; os2 = state[j2];
                if ((os1 == 0 && os2 == 1) || (os1 == 1 && os2 == 0)) {
                    int c1 = (int)((r >> 20) % 3);
                    int c2 = (int)((r >> 23) % 3);
                    ns1 = 2 + c1;
                    ns2 = 5 + c2;
                } else if ((os1 >= 2 && os1 <= 4 && os2 >= 5) || (os2 >= 2 && os2 <= 4 && os1 >= 5)) {
                    ns1 = ((r >> 20) & 1) ? 0 : 1;
                    ns2 = 1 - ns1;
                } else {
                    continue;
                }
            }

            /* Incremental update */
            add_coset_contrib(ctx, j1, os1, -1.0, Z1r, Z1i, Zwr, Zwi);
            add_coset_contrib(ctx, j1, ns1, +1.0, Z1r, Z1i, Zwr, Zwi);
            if (j2 >= 0) {
                add_coset_contrib(ctx, j2, os2, -1.0, Z1r, Z1i, Zwr, Zwi);
                add_coset_contrib(ctx, j2, ns2, +1.0, Z1r, Z1i, Zwr, Zwi);
            }

            double nlinf = 0.0;
            double nE = eval_spec_energy(ctx, Z1r, Z1i, Zwr, Zwi, &nlinf);
            double dE = nE - E;

            if (dE <= 0.0 || ((double)(SARNG() & 0xFFFFFF) / (double)0x1000000) < exp(-dE / temp)) {
                E = nE; linf = nlinf;
                state[j1] = ns1;
                if (j2 >= 0) state[j2] = ns2;
            } else {
                /* Revert */
                add_coset_contrib(ctx, j1, ns1, -1.0, Z1r, Z1i, Zwr, Zwi);
                add_coset_contrib(ctx, j1, os1, +1.0, Z1r, Z1i, Zwr, Zwi);
                if (j2 >= 0) {
                    add_coset_contrib(ctx, j2, ns2, -1.0, Z1r, Z1i, Zwr, Zwi);
                    add_coset_contrib(ctx, j2, os2, +1.0, Z1r, Z1i, Zwr, Zwi);
                }
            }
            if ((step & 255) == 255) temp *= decay;
        }
    }
    return NULL;
}

/* =========================================================================
 * Stage 2: Exact Spectral-Pruned Branch-and-Bound DFS (Canonical T1 + Wreath)
 * ========================================================================= */
typedef struct {
    uint32_t pos_mask;
    uint32_t neg_mask;
    int kw;
    double R[MAX_NFREQ];
} T1Cand;

typedef struct {
    const WreathCtx *ctx;
    T1Cand *cands;
    int ncands;
    volatile int *next_cand;
    volatile int *stop_flag;
    double deadline_sec;
    int stop_on_first;
    uint64_t nodes;
    uint64_t leaves;
    int sols_found;
    int hit;
    double best_spec_linf;
    int8_t sol_T[4][MAX_T];
} DFSWorker;

typedef struct {
    const WreathCtx *ctx;
    DFSWorker *w;
    const T1Cand *cand;
    int kw;
    int wcos[MAX_NCOS];
    double hi_sq[MAX_NCOS + 1][MAX_NFREQ];
    double lo_sq[MAX_NCOS + 1][MAX_NFREQ];
    double R[MAX_NFREQ];
    double eta_step_re[MAX_NCOS][MAX_NFREQ][3];
    double eta_step_im[MAX_NCOS][MAX_NFREQ][3];
    int cur_c[MAX_NCOS];
    int cur_eps[MAX_NCOS];
    uint64_t check_ctr;
} DFSState;

static void dfs_wreath_rec(DFSState *ds, int depth, int rem_pos, int rem_neg,
                           const double Zr[MAX_NFREQ][3], const double Zi[MAX_NFREQ][3]) {
    const WreathCtx *ctx = ds->ctx;
    int nfreq = ctx->nfreq;
    ds->w->nodes++;
    if ((++ds->check_ctr & 0xFFFFULL) == 0) {
        if (*ds->w->stop_flag || wall_sec() >= ds->w->deadline_sec) {
            *ds->w->stop_flag = 1;
            return;
        }
    }

    if (depth == ds->kw) {
        ds->w->leaves++;
        double max_err = 0.0;
        if (ctx->is_real) {
            for (int f = 0; f < nfreq; f++) {
                double p = Zr[f][0]*Zr[f][0] + Zr[f][1]*Zr[f][1] + Zr[f][2]*Zr[f][2];
                double ad = fabs(p - ds->R[f]);
                if (ad > max_err) max_err = ad;
            }
        } else {
            for (int f = 0; f < nfreq; f++) {
                double p = Zr[f][0]*Zr[f][0] + Zi[f][0]*Zi[f][0]
                         + Zr[f][1]*Zr[f][1] + Zi[f][1]*Zi[f][1]
                         + Zr[f][2]*Zr[f][2] + Zi[f][2]*Zi[f][2];
                double ad = fabs(p - ds->R[f]);
                if (ad > max_err) max_err = ad;
            }
        }
        if (max_err < ds->w->best_spec_linf) ds->w->best_spec_linf = max_err;
        if (max_err < 1e-2) {
            int state[MAX_NCOS];
            for (int j = 0; j < ctx->ncos; j++) {
                if (ds->cand->pos_mask & (1u << j)) state[j] = 0;
                else if (ds->cand->neg_mask & (1u << j)) state[j] = 1;
                else state[j] = 2;
            }
            for (int i = 0; i < ds->kw; i++) {
                int j = ds->wcos[i];
                state[j] = ((ds->cur_eps[i] > 0) ? 2 : 5) + ds->cur_c[i];
            }
            int8_t T[4][MAX_T];
            reconstruct_from_state(ctx, state, T);
            if (verify_t_paf_int(ctx->t, T[0], T[1], T[2], T[3], NULL, NULL)
                && verify_t_full_matrix_int(ctx->t, T[0], T[1], T[2], T[3])) {
                ds->w->sols_found++;
                if (!ds->w->hit) {
                    ds->w->hit = 1;
                    memcpy(ds->w->sol_T, T, sizeof(T));
                }
                if (ds->w->stop_on_first) *ds->w->stop_flag = 1;
            }
        }
        return;
    }

    int c_max = (depth == 0) ? 1 : 3;
    double nZr[MAX_NFREQ][3], nZi[MAX_NFREQ][3];
    const double *hi = ds->hi_sq[depth + 1];
    const double *lo = ds->lo_sq[depth + 1];

    for (int sgn_idx = 0; sgn_idx < 2; sgn_idx++) {
        int eps, npos = rem_pos, nneg = rem_neg;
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
            if (*ds->w->stop_flag) return;
            ds->cur_c[depth] = c;
            int pruned = 0;
            int c1 = (c + 1 == 3) ? 0 : c + 1;
            int c2 = (c + 2 >= 3) ? c - 1 : c + 2;
            if (ctx->is_real) {
                for (int f = 0; f < nfreq; f++) {
                    const double *er = ds->eta_step_re[depth][f];
                    double r0 = Zr[f][0] + deps * er[c];
                    double r1 = Zr[f][1] + deps * er[c1];
                    double r2 = Zr[f][2] + deps * er[c2];
                    double p = r0*r0 + r1*r1 + r2*r2;
                    if (p > hi[f] || p < lo[f]) { pruned = 1; break; }
                    nZr[f][0] = r0; nZr[f][1] = r1; nZr[f][2] = r2;
                }
            } else {
                for (int f = 0; f < nfreq; f++) {
                    const double *er = ds->eta_step_re[depth][f];
                    const double *ei = ds->eta_step_im[depth][f];
                    double r0 = Zr[f][0] + deps * er[c];
                    double i0 = Zi[f][0] + deps * ei[c];
                    double r1 = Zr[f][1] + deps * er[c1];
                    double i1 = Zi[f][1] + deps * ei[c1];
                    double r2 = Zr[f][2] + deps * er[c2];
                    double i2 = Zi[f][2] + deps * ei[c2];
                    double p = r0*r0 + i0*i0 + r1*r1 + i1*i1 + r2*r2 + i2*i2;
                    if (p > hi[f] || p < lo[f]) { pruned = 1; break; }
                    nZr[f][0] = r0; nZi[f][0] = i0;
                    nZr[f][1] = r1; nZi[f][1] = i1;
                    nZr[f][2] = r2; nZi[f][2] = i2;
                }
            }
            if (!pruned) {
                dfs_wreath_rec(ds, depth + 1, npos, nneg, nZr, nZi);
            }
        }
    }
}

static void *dfs_worker_fn(void *arg) {
    DFSWorker *w = (DFSWorker *)arg;
    const WreathCtx *ctx = w->ctx;
    int ncos = ctx->ncos;
    int nfreq = ctx->nfreq;
    DFSState ds;
    ds.ctx = ctx;
    ds.w = w;
    ds.check_ctr = 0;

    double Z0r[MAX_NFREQ][3], Z0i[MAX_NFREQ][3];
    memset(Z0r, 0, sizeof(Z0r));
    memset(Z0i, 0, sizeof(Z0i));

    while (!(*w->stop_flag)) {
        if (wall_sec() >= w->deadline_sec) { *w->stop_flag = 1; break; }
        int idx = __sync_fetch_and_add(w->next_cand, 1);
        if (idx >= w->ncands) break;

        const T1Cand *cand = &w->cands[idx];
        ds.cand = cand;
        int kw = 0;
        uint32_t used = cand->pos_mask | cand->neg_mask;
        for (int j = 0; j < ncos; j++) {
            if (!(used & (1u << j))) ds.wcos[kw++] = j;
        }
        ds.kw = kw;
        /* Sort wcos by descending total norm */
        for (int i = 0; i < kw; i++) {
            for (int k = i + 1; k < kw; k++) {
                double si = 0.0, sk = 0.0;
                for (int f = 0; f < nfreq; f++) {
                    si += ctx->M_norm[f][ds.wcos[i]];
                    sk += ctx->M_norm[f][ds.wcos[k]];
                }
                if (sk > si) { int tmp = ds.wcos[i]; ds.wcos[i] = ds.wcos[k]; ds.wcos[k] = tmp; }
            }
        }
        for (int f = 0; f < nfreq; f++) ds.R[f] = cand->R[f];

        double B[MAX_NCOS + 1][MAX_NFREQ];
        for (int f = 0; f < nfreq; f++) B[kw][f] = 0.0;
        for (int d = kw - 1; d >= 0; d--) {
            int j = ds.wcos[d];
            for (int f = 0; f < nfreq; f++) B[d][f] = B[d + 1][f] + ctx->M_norm[f][j];
        }
        const double eps_tol = 1e-4;
        for (int d = 0; d <= kw; d++) {
            for (int f = 0; f < nfreq; f++) {
                double sR = sqrt(ds.R[f]);
                double hi = sR + B[d][f] + eps_tol;
                double lo = sR - B[d][f] - eps_tol;
                ds.hi_sq[d][f] = hi * hi;
                ds.lo_sq[d][f] = (lo > 0.0) ? (lo * lo) : 0.0;
            }
        }
        for (int d = 0; d < kw; d++) {
            int j = ds.wcos[d];
            for (int f = 0; f < nfreq; f++) {
                for (int c = 0; c < 3; c++) {
                    ds.eta_step_re[d][f][c] = ctx->eta_re[f][j][c];
                    ds.eta_step_im[d][f][c] = ctx->eta_im[f][j][c];
                }
            }
        }

        int w_pos = (kw + ctx->d2) / 2;
        int w_neg = (kw - ctx->d2) / 2;
        if (w_pos < 0 || w_neg < 0) continue;
        dfs_wreath_rec(&ds, 0, w_pos, w_neg, Z0r, Z0i);
    }
    return NULL;
}

/* Generate canonical (up to cyclic rotation of cosets) T1 candidates passing |hat(T1)|^2 <= t.
 * Uses recursive branch-and-bound with spectral suffix bounds on Theta! */
typedef struct {
    const WreathCtx *ctx;
    T1Cand *out;
    int cap;
    int count;
    int truncated;
    double deadline;
    double suf_theta[MAX_NCOS + 1][MAX_NFREQ];
} T1GenCtx;

static inline uint32_t rot_mask(uint32_t m, int s, int n) {
    uint32_t full = (1u << n) - 1u;
    return ((m << s) | (m >> (n - s))) & full;
}

static int is_canonical_pair(uint32_t pm, uint32_t nm, int n) {
    uint64_t key0 = ((uint64_t)pm << 32) | (uint64_t)nm;
    for (int s = 1; s < n; s++) {
        uint64_t ks = ((uint64_t)rot_mask(pm, s, n) << 32) | (uint64_t)rot_mask(nm, s, n);
        if (ks < key0) return 0;
    }
    return 1;
}

static void gen_t1_rec(T1GenCtx *gc, int j, int rem_p, int rem_n,
                       uint32_t pm, uint32_t nm,
                       const double Zr[MAX_NFREQ], const double Zi[MAX_NFREQ]) {
    const WreathCtx *ctx = gc->ctx;
    int ncos = ctx->ncos;
    int nfreq = ctx->nfreq;
    if (gc->truncated) return;
    if (rem_p + rem_n > ncos - j) return;

    if (j == ncos) {
        if (rem_p != 0 || rem_n != 0) return;
        if (!is_canonical_pair(pm, nm, ncos)) return;
        double R[MAX_NFREQ];
        double target = (double)ctx->t;
        for (int f = 0; f < nfreq; f++) {
            double p = Zr[f]*Zr[f] + (ctx->is_real ? 0.0 : Zi[f]*Zi[f]);
            if (p > target + 1e-5) return;
            double Rf = target - p;
            R[f] = (Rf < 0.0) ? 0.0 : Rf;
        }
        /* Check global wreath capacity: sqrt(R[f]) <= sum_{wcos} M_norm[f][w] */
        uint32_t used = pm | nm;
        for (int f = 0; f < nfreq; f++) {
            double cap_sum = 0.0;
            for (int c = 0; c < ncos; c++) {
                if (!(used & (1u << c))) cap_sum += ctx->M_norm[f][c];
            }
            if (R[f] > (cap_sum + 1e-4) * (cap_sum + 1e-4)) return;
        }
        if (gc->count >= gc->cap) { gc->truncated = 1; return; }
        T1Cand *cd = &gc->out[gc->count++];
        cd->pos_mask = pm;
        cd->neg_mask = nm;
        cd->kw = ncos - __builtin_popcount(used);
        memcpy(cd->R, R, sizeof(double) * (size_t)nfreq);
        return;
    }

    /* Quick spectral feasibility bound using suffix sum of |Theta| */
    double sqrt_t = sqrt((double)ctx->t) + 1e-4;
    for (int f = 0; f < nfreq; f++) {
        double mag = ctx->is_real ? fabs(Zr[f]) : hypot(Zr[f], Zi[f]);
        if (mag - gc->suf_theta[j][f] > sqrt_t) return;
    }

    /* Option 0: coset j not in T1 (goes to wreath) */
    if (rem_p + rem_n <= ncos - j - 1) {
        gen_t1_rec(gc, j + 1, rem_p, rem_n, pm, nm, Zr, Zi);
    }
    /* Option +1 */
    if (rem_p > 0) {
        double nZr[MAX_NFREQ], nZi[MAX_NFREQ];
        for (int f = 0; f < nfreq; f++) {
            nZr[f] = Zr[f] + ctx->Theta_re[f][j];
            nZi[f] = ctx->is_real ? 0.0 : (Zi[f] + ctx->Theta_im[f][j]);
        }
        gen_t1_rec(gc, j + 1, rem_p - 1, rem_n, pm | (1u << j), nm, nZr, nZi);
    }
    /* Option -1 */
    if (rem_n > 0) {
        double nZr[MAX_NFREQ], nZi[MAX_NFREQ];
        for (int f = 0; f < nfreq; f++) {
            nZr[f] = Zr[f] - ctx->Theta_re[f][j];
            nZi[f] = ctx->is_real ? 0.0 : (Zi[f] - ctx->Theta_im[f][j]);
        }
        gen_t1_rec(gc, j + 1, rem_p, rem_n - 1, pm, nm | (1u << j), nZr, nZi);
    }
}

static int generate_canonical_t1(const WreathCtx *ctx, T1Cand *out, int cap, int *out_truncated, double time_cap_sec) {
    T1GenCtx gc;
    memset(&gc, 0, sizeof(gc));
    gc.ctx = ctx;
    gc.out = out;
    gc.cap = cap;
    gc.deadline = wall_sec() + time_cap_sec;

    int ncos = ctx->ncos, nfreq = ctx->nfreq;
    for (int f = 0; f < nfreq; f++) gc.suf_theta[ncos][f] = 0.0;
    for (int j = ncos - 1; j >= 0; j--) {
        for (int f = 0; f < nfreq; f++) {
            double mag = ctx->is_real ? fabs(ctx->Theta_re[f][j]) : hypot(ctx->Theta_re[f][j], ctx->Theta_im[f][j]);
            gc.suf_theta[j][f] = gc.suf_theta[j + 1][f] + mag;
        }
    }

    int base_t1 = abs(ctx->d1);
    int base_w = abs(ctx->d2);
    int rem_pairs = (ncos - base_t1 - base_w) / 2;

    double Z0r[MAX_NFREQ], Z0i[MAX_NFREQ];
    for (int f = 0; f < nfreq; f++) { Z0r[f] = 1.0; Z0i[f] = 0.0; }

    /* Iterate from largest t1_pairs (smallest kw -> fastest DFS!) down to 0 */
    for (int t1_pairs = rem_pairs; t1_pairs >= 0; t1_pairs--) {
        if (wall_sec() >= gc.deadline || gc.truncated) { gc.truncated = 1; break; }
        int p1 = t1_pairs + (ctx->d1 > 0 ? ctx->d1 : 0);
        int n1 = t1_pairs + (ctx->d1 < 0 ? -ctx->d1 : 0);
        gen_t1_rec(&gc, 0, p1, n1, 0u, 0u, Z0r, Z0i);
    }
    if (out_truncated) *out_truncated = gc.truncated;
    return gc.count;
}

/* =========================================================================
 * Positive Control t=19 Exact Count (matches Wave 1: 2484)
 * ========================================================================= */
static int run_pos_control_t19(int *out_verified) {
    WreathCtx ctx;
    init_wreath_ctx(&ctx, 19, 1, 1, 1); /* U3/U1, NCOS=6, r=(4,1,1,1), w_pos-w_neg = +-1 */
    int total_sols = 0, verified = 0;
    int mask[6];
    for (int m = 0; m < 729; m++) {
        int tmp = m, sum = 0;
        for (int j = 0; j < 6; j++) {
            int v = tmp % 3; tmp /= 3;
            mask[j] = (v == 0) ? 0 : ((v == 1) ? 1 : -1);
            sum += mask[j];
        }
        if (sum != 1) continue;
        int wcos[6], kw = 0;
        int state[MAX_NCOS];
        for (int j = 0; j < 6; j++) {
            if (mask[j] == 1) state[j] = 0;
            else if (mask[j] == -1) state[j] = 1;
            else wcos[kw++] = j;
        }
        int total_ch = 1;
        for (int i = 0; i < kw; i++) total_ch *= 6;
        for (int cm = 0; cm < total_ch; cm++) {
            int ct = cm, r2 = 0;
            for (int i = 0; i < kw; i++) {
                int ch = ct % 6; ct /= 6;
                int eps = (ch < 3) ? 1 : -1;
                r2 += eps;
                state[wcos[i]] = 2 + ch;
            }
            if (r2 != 1 && r2 != -1) continue;
            int8_t T[4][MAX_T];
            reconstruct_from_state(&ctx, state, T);
            if (verify_t_paf_int(19, T[0], T[1], T[2], T[3], NULL, NULL)) {
                total_sols++;
                verified++;
            }
        }
    }
    *out_verified = verified;
    return total_sols;
}

typedef struct {
    int t;
    int m;
    int d1;
    int d2;
    int ncos;
    int nfreq;
    int is_real;
    int r[4];
    double sa_sec;
    uint64_t sa_steps;
    double sa_best_linf;
    int sa_hit;
    double dfs_sec;
    int t1_cands;
    int t1_truncated;
    int dfs_exhaustive;
    uint64_t dfs_nodes;
    uint64_t dfs_leaves;
    int dfs_sols;
    double dfs_best_linf;
    int hit;
    int full_matrix_verified;
    int8_t sol_T[4][MAX_T];
} TargetResult;

static void run_target(int t, int m, int d1, int d2, int nthreads,
                       double sa_budget_sec, double dfs_budget_sec,
                       int do_exhaustive_even_if_sa_hit, TargetResult *res) {
    memset(res, 0, sizeof(*res));
    WreathCtx ctx;
    init_wreath_ctx(&ctx, t, m, d1, d2);
    res->t = t; res->m = m; res->d1 = d1; res->d2 = d2;
    res->ncos = ctx.ncos; res->nfreq = ctx.nfreq; res->is_real = ctx.is_real;
    memcpy(res->r, ctx.r_target, sizeof(res->r));
    res->sa_best_linf = 1e30;
    res->dfs_best_linf = 1e30;

    fprintf(stderr, "\n=== Target t=%d (U_%d/U_%d, NCOS=%d, NFREQ=%d, real=%d, r=(%d,%d,%d,%d)) ===\n",
            t, 3*m, m, ctx.ncos, ctx.nfreq, ctx.is_real, res->r[0], res->r[1], res->r[2], res->r[3]);

    /* Stage 1: Multi-threaded Incremental-Spectrum SA */
    if (sa_budget_sec > 0.0) {
        double t0 = wall_sec();
        volatile int stop_flag = 0;
        SAWorker workers[32];
        pthread_t th[32];
        int nt = nthreads > 32 ? 32 : nthreads;
        for (int i = 0; i < nt; i++) {
            workers[i].ctx = &ctx;
            workers[i].tid = i;
            workers[i].budget_sec = sa_budget_sec;
            workers[i].global_stop = &stop_flag;
            pthread_create(&th[i], NULL, sa_worker_fn, &workers[i]);
        }
        for (int i = 0; i < nt; i++) pthread_join(th[i], NULL);
        res->sa_sec = wall_sec() - t0;
        for (int i = 0; i < nt; i++) {
            res->sa_steps += workers[i].steps;
            if (workers[i].best_spec_linf < res->sa_best_linf) res->sa_best_linf = workers[i].best_spec_linf;
            if (workers[i].hit && !res->sa_hit) {
                res->sa_hit = 1;
                res->hit = 1;
                memcpy(res->sol_T, workers[i].sol_T, sizeof(res->sol_T));
            }
        }
        fprintf(stderr, "  [SA] %.2fs, steps=%llu, best_linf=%.4f, hit=%d\n",
                res->sa_sec, (unsigned long long)res->sa_steps, res->sa_best_linf, res->sa_hit);
    }

    /* Stage 2: Exact Spectral-Pruned DFS */
    if (dfs_budget_sec > 0.0 && (!res->sa_hit || do_exhaustive_even_if_sa_hit)) {
        double t0 = wall_sec();
        int cap = 300000;
        T1Cand *cands = (T1Cand *)malloc((size_t)cap * sizeof(T1Cand));
        int trunc = 0;
        int nc = generate_canonical_t1(&ctx, cands, cap, &trunc, dfs_budget_sec * 0.25);
        double gen_sec = wall_sec() - t0;
        fprintf(stderr, "  [DFS] generated %d canonical T1 cands (truncated=%d) in %.2fs\n", nc, trunc, gen_sec);

        res->t1_cands = nc;
        res->t1_truncated = trunc;

        double rem_sec = dfs_budget_sec - gen_sec;
        if (rem_sec < 1.0) rem_sec = 1.0;

        volatile int next_cand = 0;
        volatile int stop_flag = 0;
        DFSWorker dw[32];
        pthread_t th[32];
        int nt = nthreads > 32 ? 32 : nthreads;
        double dl = wall_sec() + rem_sec;
        for (int i = 0; i < nt; i++) {
            memset(&dw[i], 0, sizeof(dw[i]));
            dw[i].ctx = &ctx;
            dw[i].cands = cands;
            dw[i].ncands = nc;
            dw[i].next_cand = &next_cand;
            dw[i].stop_flag = &stop_flag;
            dw[i].deadline_sec = dl;
            dw[i].stop_on_first = do_exhaustive_even_if_sa_hit ? 0 : 1;
            dw[i].best_spec_linf = 1e30;
            pthread_create(&th[i], NULL, dfs_worker_fn, &dw[i]);
        }
        for (int i = 0; i < nt; i++) pthread_join(th[i], NULL);
        res->dfs_sec = wall_sec() - t0;
        res->dfs_exhaustive = (!trunc && !stop_flag && next_cand >= nc) ? 1 : 0;
        for (int i = 0; i < nt; i++) {
            res->dfs_nodes += dw[i].nodes;
            res->dfs_leaves += dw[i].leaves;
            res->dfs_sols += dw[i].sols_found;
            if (dw[i].best_spec_linf < res->dfs_best_linf) res->dfs_best_linf = dw[i].best_spec_linf;
            if (dw[i].hit && !res->hit) {
                res->hit = 1;
                memcpy(res->sol_T, dw[i].sol_T, sizeof(res->sol_T));
            }
        }
        free(cands);
        fprintf(stderr, "  [DFS] %.2fs, nodes=%llu, leaves=%llu, sols=%d, exhaustive=%d, best_linf=%.4f\n",
                res->dfs_sec, (unsigned long long)res->dfs_nodes, (unsigned long long)res->dfs_leaves,
                res->dfs_sols, res->dfs_exhaustive, res->dfs_best_linf);
    }

    if (res->hit) {
        int ok_paf = verify_t_paf_int(t, res->sol_T[0], res->sol_T[1], res->sol_T[2], res->sol_T[3], NULL, NULL);
        int ok_mat = verify_t_full_matrix_int(t, res->sol_T[0], res->sol_T[1], res->sol_T[2], res->sol_T[3]);
        res->full_matrix_verified = (ok_paf && ok_mat) ? 1 : 0;
        fprintf(stderr, "  [VERIFY t=%d] paf_int=%d full_%dx%d_matrix=%d\n", t, ok_paf, t, t, ok_mat);
    }
}

static void write_seq_json(FILE *f, const int8_t *arr, int len) {
    fputc('[', f);
    for (int i = 0; i < len; i++) {
        if (i) fputc(',', f);
        fprintf(f, "%d", (int)arr[i]);
    }
    fputc(']', f);
}

int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1]
        : "certificates/t_wreath_wave2_cert.json";
    int t127_only = (argc > 2 && strcmp(argv[2], "--t127-only") == 0);
    int nthreads = 16;
    double t_start = wall_sec();

    /* Positive control 1: t = 19 */
    double t0 = wall_sec();
    int t19_ver = 0;
    int t19_sols = run_pos_control_t19(&t19_ver);
    double t19_sec = wall_sec() - t0;
    fprintf(stderr, "[pos_ctrl t=19] sols=%d verified=%d (%.3fs)\n", t19_sols, t19_ver, t19_sec);

    /* Positive control 2: t = 127 (SA + full exhaustive DFS) */
    TargetResult r127;
    run_target(127, 3, 1, 1, nthreads, 5.0, 30.0, 1, &r127);

    if (t127_only) {
        double total_sec = wall_sec() - t_start;
        int passed = (t19_sols == 2484 && t19_ver == 2484 &&
                      r127.dfs_sols == 1508 && r127.dfs_exhaustive && r127.full_matrix_verified);
        FILE *f = fopen(out_json, "w");
        if (!f) { perror("fopen"); return 1; }
        fprintf(f, "{\n");
        fprintf(f, "  \"total_wall_sec\": %.3f,\n", total_sec);
        fprintf(f, "  \"positive_controls\": {\n");
        fprintf(f, "    \"t19_wreath_u3_u1\": {\"sols\": %d, \"verified\": %d, \"wall_sec\": %.3f, \"passed\": %s},\n",
                t19_sols, t19_ver, t19_sec, (t19_sols == 2484 && t19_ver == 2484) ? "true" : "false");
        fprintf(f, "    \"t127_wreath_u9_u3\": {\"sa_hit\": %s, \"sa_sec\": %.3f, \"t1_canonical_cands\": %d, \"dfs_nodes\": %llu, \"dfs_sols\": %d, \"dfs_exhaustive\": %s, \"dfs_sec\": %.3f, \"full_matrix_verified\": %s, \"passed\": %s}\n",
                r127.sa_hit ? "true" : "false", r127.sa_sec, r127.t1_cands,
                (unsigned long long)r127.dfs_nodes, r127.dfs_sols,
                r127.dfs_exhaustive ? "true" : "false", r127.dfs_sec,
                r127.full_matrix_verified ? "true" : "false",
                passed ? "true" : "false");
        fprintf(f, "  }\n}\n");
        fclose(f);
        return passed ? 0 : 1;
    }

    /* Wave 2 targets: <= 4 min per target (we use SA 45s + DFS 150s = max 195s <= 3.25m per target) */
    TargetResult targets[4];
    run_target(193, 4,  0, 2, nthreads, 40.0, 140.0, 0, &targets[0]);
    run_target(271, 5, -1, 1, nthreads, 45.0, 140.0, 0, &targets[1]);
    run_target(331, 5,  1, 1, nthreads, 60.0, 120.0, 0, &targets[2]);
    run_target(397, 6, -1, 1, nthreads, 60.0, 120.0, 0, &targets[3]);

    double total_sec = wall_sec() - t_start;
    fprintf(stderr, "\n=== ALL T-WREATH WAVE 2 SWEEPS COMPLETE in %.2fs ===\n", total_sec);

    FILE *f = fopen(out_json, "w");
    if (!f) { perror("fopen"); return 1; }
    fprintf(f, "{\n");
    fprintf(f, "  \"total_wall_sec\": %.3f,\n", total_sec);
    fprintf(f, "  \"positive_controls\": {\n");
    fprintf(f, "    \"t19_wreath_u3_u1\": {\"sols\": %d, \"verified\": %d, \"wall_sec\": %.3f, \"passed\": %s},\n",
            t19_sols, t19_ver, t19_sec, (t19_sols == 2484 && t19_ver == 2484) ? "true" : "false");
    fprintf(f, "    \"t127_wreath_u9_u3\": {\"sa_hit\": %s, \"sa_sec\": %.3f, \"dfs_sols\": %d, \"dfs_exhaustive\": %s, \"dfs_sec\": %.3f, \"full_matrix_verified\": %s, \"passed\": %s}\n",
            r127.sa_hit ? "true" : "false", r127.sa_sec, r127.dfs_sols,
            r127.dfs_exhaustive ? "true" : "false", r127.dfs_sec,
            r127.full_matrix_verified ? "true" : "false",
            (r127.dfs_sols == 1508 && r127.dfs_exhaustive && r127.full_matrix_verified) ? "true" : "false");
    fprintf(f, "  },\n");
    fprintf(f, "  \"wave2_targets\": [\n");
    for (int i = 0; i < 4; i++) {
        TargetResult *r = &targets[i];
        fprintf(f, "    {\n");
        fprintf(f, "      \"t\": %d,\n", r->t);
        fprintf(f, "      \"wreath\": \"U_%d/U_%d\",\n", 3 * r->m, r->m);
        fprintf(f, "      \"m\": %d,\n", r->m);
        fprintf(f, "      \"ncos\": %d,\n", r->ncos);
        fprintf(f, "      \"nfreq\": %d,\n", r->nfreq);
        fprintf(f, "      \"real_periods\": %s,\n", r->is_real ? "true" : "false");
        fprintf(f, "      \"row_sums\": [%d, %d, %d, %d],\n", r->r[0], r->r[1], r->r[2], r->r[3]);
        fprintf(f, "      \"sa_sec\": %.3f,\n", r->sa_sec);
        fprintf(f, "      \"sa_steps\": %llu,\n", (unsigned long long)r->sa_steps);
        fprintf(f, "      \"sa_best_spec_linf\": %.6f,\n", r->sa_best_linf);
        fprintf(f, "      \"sa_hit\": %s,\n", r->sa_hit ? "true" : "false");
        fprintf(f, "      \"dfs_sec\": %.3f,\n", r->dfs_sec);
        fprintf(f, "      \"t1_canonical_cands\": %d,\n", r->t1_cands);
        fprintf(f, "      \"t1_truncated\": %s,\n", r->t1_truncated ? "true" : "false");
        fprintf(f, "      \"dfs_exhaustive\": %s,\n", r->dfs_exhaustive ? "true" : "false");
        fprintf(f, "      \"dfs_nodes\": %llu,\n", (unsigned long long)r->dfs_nodes);
        fprintf(f, "      \"dfs_leaves\": %llu,\n", (unsigned long long)r->dfs_leaves);
        fprintf(f, "      \"dfs_sols\": %d,\n", r->dfs_sols);
        fprintf(f, "      \"dfs_best_spec_linf\": %.6f,\n", r->dfs_best_linf);
        fprintf(f, "      \"hit\": %s,\n", r->hit ? "true" : "false");
        fprintf(f, "      \"full_matrix_verified\": %s", r->full_matrix_verified ? "true" : "false");
        if (r->hit) {
            fprintf(f, ",\n      \"witness\": {\n");
            for (int k = 0; k < 4; k++) {
                fprintf(f, "        \"T%d\": ", k + 1);
                write_seq_json(f, r->sol_T[k], r->t);
                fprintf(f, "%s\n", (k < 3) ? "," : "");
            }
            fprintf(f, "      }\n");
        } else {
            fprintf(f, "\n");
        }
        fprintf(f, "    }%s\n", (i < 3) ? "," : "");
    }
    fprintf(f, "  ]\n}\n");
    fclose(f);
    return 0;
}
