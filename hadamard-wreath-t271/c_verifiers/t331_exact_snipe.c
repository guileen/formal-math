/*
 * t331_exact_snipe.c
 * Wave 3 Precision Attack on T(331) (t_+(5) = 12*5^2 + 6*5 + 1 = 331, U_15/U_5 wreath):
 *   - Positive Control: T(271) (t_-(5) = 271, U_15/U_5, p1=5, kw=7) -> exact hit + 271x271 & H(1084) verified
 *   - Stage 1: Exact Z_22 cyclic-canonical T_1 full enumeration across ALL p1 = 10..0
 *              with 11-frequency power-spectrum bound |hat(T_1)(a)|^2 <= 331.0001
 *              and wreath capacity bound sqrt(R_a) <= sum_{w} M_norm(a, w).
 *              (Note: Aut(Z_331, +)/U_15 = Z_22 of order 22; multiplicative Aut(Z_22) = Z_22^*
 *              does NOT preserve additive power spectra on F_331, so exact Z_22 quotienting
 *              is used to keep exhaustive exclusion theorems 100% mathematically sound.)
 *   - Stage 2 (<= 480s, 16 threads): Bottleneck-first exact spectral-pruned DFS on p1 = 10, 9, 8, 7, 6.
 *              For each surviving T_1, frequencies are ordered by ascending residual R_a = 331 - |hat(T_1)(a)|^2
 *              (bottleneck a* first), and wreath cosets are dynamically ordered by descending R^6 norm M_norm(a*, j).
 *   - Stage 3 (<= 300s, 16 threads, only if Stage 2 does not hit):
 *              Pre-filtered conditional incremental-spectrum SA anchored on the spectrally flattest
 *              Stage-1 surviving T_1 candidates from p1 in {5, 4, 3, 2} (kw in {11, 13, 15, 17}),
 *              combining fixed-T_1 pure-wreath SA (threads 0..7) and power-filtered T_1-perturbation SA (threads 8..15),
 *              with steepest-descent polishing.
 *   - Independent 64-bit integer verification:
 *       (1) Exact PAF & disjoint support;
 *       (2) Exact full unreduced t x t matrix sum T_k T_k^T == t * I_t;
 *       (3) Exact full unreduced (4t) x (4t) Cooper-Wallis / Goethals-Seidel Hadamard matrix H H^T == 4t * I_{4t}.
 *
 * Build: gcc -O3 -march=native -pthread -o t331_exact_snipe t331_exact_snipe.c -lm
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

#define MAX_T 400
#define MAX_NCOS 24
#define MAX_NFREQ 12
#define MAX_M 8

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
    int phi = p - 1, facs[32], nf = 0, tmp = phi;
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
 * Independent Exact 64-bit Integer Verifiers (PAF + t x t + 4t x 4t Hadamard)
 * ========================================================================= */
static int verify_t_paf_int(int t, const int8_t T[4][MAX_T]) {
    for (int x = 0; x < t; x++) {
        int s = abs(T[0][x]) + abs(T[1][x]) + abs(T[2][x]) + abs(T[3][x]);
        if (s != 1) return 0;
    }
    for (int s = 1; s < t; s++) {
        int64_t paf = 0;
        for (int x = 0; x < t; x++) {
            int y = x + s;
            if (y >= t) y -= t;
            paf += (int64_t)T[0][x] * T[0][y]
                 + (int64_t)T[1][x] * T[1][y]
                 + (int64_t)T[2][x] * T[2][y]
                 + (int64_t)T[3][x] * T[3][y];
        }
        if (paf != 0) return 0;
    }
    return 1;
}

static int verify_t_full_matrix_int(int t, const int8_t T[4][MAX_T]) {
    int8_t *M[4];
    for (int k = 0; k < 4; k++) {
        M[k] = (int8_t *)malloc((size_t)t * (size_t)t);
        if (!M[k]) return 0;
        for (int i = 0; i < t; i++) {
            for (int j = 0; j < t; j++) {
                int idx = j - i;
                if (idx < 0) idx += t;
                M[k][i * t + j] = T[k][idx];
            }
        }
    }
    int ok = 1;
    for (int i = 0; i < t && ok; i++) {
        for (int j = i; j < t; j++) {
            int64_t dot = 0;
            for (int k = 0; k < 4; k++) {
                const int8_t *ri = &M[k][i * t];
                const int8_t *rj = &M[k][j * t];
                for (int l = 0; l < t; l++) dot += (int64_t)ri[l] * rj[l];
            }
            if ((i == j && dot != t) || (i != j && dot != 0)) { ok = 0; break; }
        }
    }
    for (int k = 0; k < 4; k++) free(M[k]);
    return ok;
}

static int verify_hadamard_4t_int(int t, const int8_t T[4][MAX_T]) {
    int8_t A[MAX_T], B[MAX_T], C[MAX_T], D[MAX_T];
    for (int x = 0; x < t; x++) {
        A[x] = (int8_t)( T[0][x] + T[1][x] + T[2][x] + T[3][x]);
        B[x] = (int8_t)(-T[0][x] + T[1][x] + T[2][x] - T[3][x]);
        C[x] = (int8_t)(-T[0][x] + T[1][x] - T[2][x] + T[3][x]);
        D[x] = (int8_t)(-T[0][x] - T[1][x] + T[2][x] + T[3][x]);
        if (abs(A[x]) != 1 || abs(B[x]) != 1 || abs(C[x]) != 1 || abs(D[x]) != 1) return 0;
    }
    int N = 4 * t;
    int8_t *H = (int8_t *)malloc((size_t)N * (size_t)N);
    if (!H) return 0;
    for (int i = 0; i < t; i++) {
        for (int j = 0; j < t; j++) {
            int dij = (j - i + t) % t;
            int rev_ij = ((t - 1 - j) - i + t) % t;
            int rev_t  = (i - (t - 1 - j) + t) % t;
            int8_t a = A[dij];
            int8_t br = B[rev_ij], cr = C[rev_ij], dr = D[rev_ij];
            int8_t brt = B[rev_t], crt = C[rev_t], drt = D[rev_t];

            H[(0*t+i)*N + (0*t+j)] =  a;
            H[(0*t+i)*N + (1*t+j)] =  br;
            H[(0*t+i)*N + (2*t+j)] =  cr;
            H[(0*t+i)*N + (3*t+j)] =  dr;

            H[(1*t+i)*N + (0*t+j)] = -br;
            H[(1*t+i)*N + (1*t+j)] =  a;
            H[(1*t+i)*N + (2*t+j)] = -drt;
            H[(1*t+i)*N + (3*t+j)] =  crt;

            H[(2*t+i)*N + (0*t+j)] = -cr;
            H[(2*t+i)*N + (1*t+j)] =  drt;
            H[(2*t+i)*N + (2*t+j)] =  a;
            H[(2*t+i)*N + (3*t+j)] = -brt;

            H[(3*t+i)*N + (0*t+j)] = -dr;
            H[(3*t+i)*N + (1*t+j)] = -crt;
            H[(3*t+i)*N + (2*t+j)] =  brt;
            H[(3*t+i)*N + (3*t+j)] =  a;
        }
    }
    int ok = 1;
    for (int i = 0; i < N && ok; i++) {
        const int8_t *ri = &H[i * N];
        for (int j = i; j < N; j++) {
            const int8_t *rj = &H[j * N];
            int64_t dot = 0;
            for (int l = 0; l < N; l++) dot += (int64_t)ri[l] * rj[l];
            if ((i == j && dot != N) || (i != j && dot != 0)) { ok = 0; break; }
        }
    }
    free(H);
    return ok;
}

/* =========================================================================
 * Odd-m Wreath Context
 * ========================================================================= */
typedef struct {
    int t, g, m, u3m_ord, ncos, nfreq, d1, d2;
    int h, u;
    int r_target[4];
    int coset_u3m[MAX_NCOS][3 * MAX_M];
    int coset_um[MAX_NCOS][3][MAX_M];
    double eta_re[MAX_NFREQ][MAX_NCOS][3];
    double eta_im[MAX_NFREQ][MAX_NCOS][3];
    double Theta_re[MAX_NFREQ][MAX_NCOS];
    double Theta_im[MAX_NFREQ][MAX_NCOS];
    double M_norm[MAX_NFREQ][MAX_NCOS];
    double suf_theta_no_msb[MAX_NCOS][MAX_NFREQ];
} WreathCtx;

static void init_ctx(WreathCtx *ctx, int t, int m, int d1, int d2) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->t = t; ctx->m = m; ctx->u3m_ord = 3 * m;
    ctx->ncos = (t - 1) / (3 * m);
    ctx->nfreq = ctx->ncos / 2; /* odd m => -1 not in U_{3m} */
    ctx->d1 = d1; ctx->d2 = d2;
    ctx->r_target[0] = 1 + 3 * m * d1;
    ctx->r_target[1] = ctx->r_target[2] = ctx->r_target[3] = m * d2;
    ctx->g = find_primitive_root(t);
    ctx->h = mod_pow(ctx->g, ctx->ncos, t);
    ctx->u = mod_pow(ctx->h, 3, t);

    for (int j = 0; j < ctx->ncos; j++) {
        int base = mod_pow(ctx->g, j, t), idx = 0;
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
                    sr += cos(ang); si += sin(ang);
                }
                ctx->eta_re[f][j][c] = sr;
                ctx->eta_im[f][j][c] = si;
                tr += sr; ti += si;
                s2 += sr * sr + si * si;
            }
            ctx->Theta_re[f][j] = tr;
            ctx->Theta_im[f][j] = ti;
            ctx->M_norm[f][j] = sqrt(s2);
        }
    }
    /* Suffix sum of |Theta| over j .. ncos-2 (since coset ncos-1 is fixed!) */
    int last = ctx->ncos - 1;
    for (int f = 0; f < ctx->nfreq; f++) ctx->suf_theta_no_msb[last][f] = 0.0;
    for (int j = last - 1; j >= 0; j--) {
        for (int f = 0; f < ctx->nfreq; f++) {
            ctx->suf_theta_no_msb[j][f] = ctx->suf_theta_no_msb[j + 1][f]
                + hypot(ctx->Theta_re[f][j], ctx->Theta_im[f][j]);
        }
    }
}

static void reconstruct_from_state(const WreathCtx *ctx, const int state[MAX_NCOS],
                                   int8_t T[4][MAX_T]) {
    for (int b = 0; b < 4; b++) memset(T[b], 0, (size_t)ctx->t);
    T[0][0] = 1;
    for (int j = 0; j < ctx->ncos; j++) {
        int st = state[j];
        if (st < 2) {
            int8_t sgn = (st == 0) ? 1 : -1;
            for (int k = 0; k < ctx->u3m_ord; k++) T[0][ctx->coset_u3m[j][k]] = sgn;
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
 * Stage 1: Exact Z_{ncos} Canonical T_1 Enumeration + Spectral Pre-Filter
 * ========================================================================= */
typedef struct {
    uint32_t pos_mask;
    uint32_t neg_mask;
    float R[MAX_NFREQ];
    float flatness; /* std(R) / mean(R) or max_p1 */
    float max_p1;
    uint8_t p1;
    uint8_t kw;
} T1Cand;

typedef struct {
    const WreathCtx *ctx;
    int p1;
    int pos_cnt;
    int neg_cnt;
    int kw;
    int store_all;
    int anchor_cap;
    T1Cand *list;
    size_t count;
    size_t cap;
    uint64_t canon_checked;
    uint64_t pass_power;
    uint64_t pass_cap;
    double sqrt_t_lim;
    int fix_pos; /* 1 if fixing MSB in pos_mask (d1 >= 0), 0 if fixing MSB in neg_mask (d1 < 0) */
} Stage1Job;

static inline uint32_t rot_left_n(uint32_t m, int s, int n) {
    uint32_t full = (1u << n) - 1u;
    return ((m << s) | (m >> (n - s))) & full;
}

static inline int is_canon_primary_msb(uint32_t primary, uint32_t secondary, int n) {
    uint64_t k0 = ((uint64_t)primary << 24) | (uint64_t)secondary;
    uint32_t m = primary & ((1u << (n - 1)) - 1u);
    while (m) {
        int b = __builtin_ctz(m);
        m &= m - 1;
        int s = (n - 1) - b;
        uint64_t ks = ((uint64_t)rot_left_n(primary, s, n) << 24) | (uint64_t)rot_left_n(secondary, s, n);
        if (ks > k0) return 0;
    }
    return 1;
}

static void stage1_push(Stage1Job *job, uint32_t pm, uint32_t nm, const double R[MAX_NFREQ], double max_p1) {
    double mean = 0.0;
    int nf = job->ctx->nfreq;
    for (int f = 0; f < nf; f++) mean += R[f];
    mean /= (double)nf;
    double var = 0.0;
    for (int f = 0; f < nf; f++) { double d = R[f] - mean; var += d * d; }
    float flat = (float)sqrt(var / (double)nf);

    if (job->store_all) {
        if (job->count == job->cap) {
            job->cap = job->cap ? (job->cap * 2) : 1024;
            job->list = (T1Cand *)realloc(job->list, job->cap * sizeof(T1Cand));
        }
        T1Cand *c = &job->list[job->count++];
        c->pos_mask = pm; c->neg_mask = nm;
        for (int f = 0; f < nf; f++) c->R[f] = (float)R[f];
        c->flatness = flat; c->max_p1 = (float)max_p1;
        c->p1 = (uint8_t)job->p1; c->kw = (uint8_t)job->kw;
    } else if (job->anchor_cap > 0) {
        /* Keep flattest anchors using simple thresholded reservoir / max-heap replacement */
        if ((int)job->count < job->anchor_cap) {
            T1Cand *c = &job->list[job->count++];
            c->pos_mask = pm; c->neg_mask = nm;
            for (int f = 0; f < nf; f++) c->R[f] = (float)R[f];
            c->flatness = flat; c->max_p1 = (float)max_p1;
            c->p1 = (uint8_t)job->p1; c->kw = (uint8_t)job->kw;
        } else {
            /* Replace worst if strictly flatter (linear scan only when flat < current worst, rare) */
            int worst = 0;
            float wv = job->list[0].flatness;
            /* Track worst lazily: only check every time flat < 55.0 */
            if (flat < 65.0f) {
                for (int i = 1; i < job->anchor_cap; i++) {
                    if (job->list[i].flatness > wv) { wv = job->list[i].flatness; worst = i; }
                }
                if (flat < wv) {
                    T1Cand *c = &job->list[worst];
                    c->pos_mask = pm; c->neg_mask = nm;
                    for (int f = 0; f < nf; f++) c->R[f] = (float)R[f];
                    c->flatness = flat; c->max_p1 = (float)max_p1;
                    c->p1 = (uint8_t)job->p1; c->kw = (uint8_t)job->kw;
                }
            }
        }
    }
}

static void stage1_rec(Stage1Job *job, int j, int rp, int rn, uint32_t pm, uint32_t nm,
                       const double Zr[MAX_NFREQ], const double Zi[MAX_NFREQ]) {
    const WreathCtx *ctx = job->ctx;
    int ncos = ctx->ncos, nf = ctx->nfreq;
    int rem = (ncos - 1) - j;
    if (rp + rn > rem) return;

    if (j == ncos - 1) {
        int ok_canon = job->fix_pos ? is_canon_primary_msb(pm, nm, ncos)
                                    : is_canon_primary_msb(nm, pm, ncos);
        if (!ok_canon) return;
        job->canon_checked++;

        double R[MAX_NFREQ], max_p1 = 0.0;
        double tgt = (double)ctx->t;
        for (int f = 0; f < nf; f++) {
            double p = Zr[f]*Zr[f] + Zi[f]*Zi[f];
            if (p > tgt + 1e-4) return;
            if (p > max_p1) max_p1 = p;
            R[f] = (tgt > p) ? (tgt - p) : 0.0;
        }
        job->pass_power++;

        uint32_t wmask = (~(pm | nm)) & ((1u << ncos) - 1u);
        for (int f = 0; f < nf; f++) {
            double cap = 0.0;
            uint32_t w = wmask;
            while (w) {
                int c = __builtin_ctz(w); w &= w - 1;
                cap += ctx->M_norm[f][c];
            }
            if (R[f] > (cap + 1e-4) * (cap + 1e-4)) return;
        }
        job->pass_cap++;
        stage1_push(job, pm, nm, R, max_p1);
        return;
    }

    if (rem <= 14) {
        for (int f = 0; f < nf; f++) {
            double lim = job->sqrt_t_lim + ctx->suf_theta_no_msb[j][f];
            if (Zr[f]*Zr[f] + Zi[f]*Zi[f] > lim * lim) return;
        }
    }

    if (rp + rn < rem) {
        stage1_rec(job, j + 1, rp, rn, pm, nm, Zr, Zi);
    }
    if (rp > 0) {
        double nZr[MAX_NFREQ], nZi[MAX_NFREQ];
        for (int f = 0; f < nf; f++) {
            nZr[f] = Zr[f] + ctx->Theta_re[f][j];
            nZi[f] = Zi[f] + ctx->Theta_im[f][j];
        }
        stage1_rec(job, j + 1, rp - 1, rn, pm | (1u << j), nm, nZr, nZi);
    }
    if (rn > 0) {
        double nZr[MAX_NFREQ], nZi[MAX_NFREQ];
        for (int f = 0; f < nf; f++) {
            nZr[f] = Zr[f] - ctx->Theta_re[f][j];
            nZi[f] = Zi[f] - ctx->Theta_im[f][j];
        }
        stage1_rec(job, j + 1, rp, rn - 1, pm, nm | (1u << j), nZr, nZi);
    }
}

static void *stage1_worker(void *arg) {
    Stage1Job *job = (Stage1Job *)arg;
    const WreathCtx *ctx = job->ctx;
    int last = ctx->ncos - 1;
    double Zr[MAX_NFREQ], Zi[MAX_NFREQ];
    uint32_t pm0 = 0, nm0 = 0;
    int rp = job->pos_cnt, rn = job->neg_cnt;
    if (job->fix_pos) {
        pm0 = 1u << last; rp--;
        for (int f = 0; f < ctx->nfreq; f++) {
            Zr[f] = 1.0 + ctx->Theta_re[f][last];
            Zi[f] = ctx->Theta_im[f][last];
        }
    } else {
        nm0 = 1u << last; rn--;
        for (int f = 0; f < ctx->nfreq; f++) {
            Zr[f] = 1.0 - ctx->Theta_re[f][last];
            Zi[f] = -ctx->Theta_im[f][last];
        }
    }
    stage1_rec(job, 0, rp, rn, pm0, nm0, Zr, Zi);
    return NULL;
}

/* =========================================================================
 * Stage 2: Bottleneck-First Exact Spectral-Pruned DFS (16 threads)
 * ========================================================================= */
typedef struct {
    const WreathCtx *ctx;
    const T1Cand *cands;
    size_t ncands;
    volatile size_t *next_cand;
    volatile int *stop_flag;
    double deadline_sec;
    uint64_t nodes;
    uint64_t leaves;
    size_t cands_done;
    double best_linf;
    int hit;
    int8_t sol_T[4][MAX_T];
} DFSWorker;

typedef struct {
    const WreathCtx *ctx;
    DFSWorker *w;
    const T1Cand *cand;
    int kw;
    int nfreq;
    int wcos[MAX_NCOS];
    int f_ord[MAX_NFREQ];
    double R[MAX_NFREQ];
    double hi_sq[MAX_NCOS + 1][MAX_NFREQ];
    double lo_sq[MAX_NCOS + 1][MAX_NFREQ];
    /* Pre-permuted step vectors: step_v[depth][f_idx][c][6] = (r0,i0,r1,i1,r2,i2) */
    double step_v[MAX_NCOS][MAX_NFREQ][3][6];
    int cur_c[MAX_NCOS];
    int cur_eps[MAX_NCOS];
    uint64_t ctr;
} DFSState;

static void check_dfs_hit(DFSState *ds) {
    const WreathCtx *ctx = ds->ctx;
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
    if (verify_t_paf_int(ctx->t, T) && verify_t_full_matrix_int(ctx->t, T)) {
        ds->w->hit = 1;
        memcpy(ds->w->sol_T, T, sizeof(T));
        *ds->w->stop_flag = 1;
    }
}

static void dfs_rec(DFSState *ds, int depth, int rem_pos, int rem_neg,
                    const double Z[MAX_NFREQ][6]) {
    ds->w->nodes++;
    if ((++ds->ctr & 0xFFFFULL) == 0) {
        if (*ds->w->stop_flag || wall_sec() >= ds->w->deadline_sec) {
            *ds->w->stop_flag = 1;
            return;
        }
    }

    int nf = ds->nfreq;
    int last_depth = ds->kw - 1;

    /* Inline final wreath coset (rem_pos + rem_neg == 1 => eps uniquely forced!) */
    if (depth == last_depth) {
        double deps = (rem_pos > 0) ? 1.0 : -1.0;
        ds->cur_eps[depth] = (rem_pos > 0) ? 1 : -1;
        int c_max = (depth == 0) ? 1 : 3;
        const double *hi = ds->hi_sq[depth + 1];
        const double *lo = ds->lo_sq[depth + 1];
        for (int c = 0; c < c_max; c++) {
            const double *v0 = ds->step_v[depth][0][c];
            double z0 = Z[0][0] + deps * v0[0], z1 = Z[0][1] + deps * v0[1];
            double z2 = Z[0][2] + deps * v0[2], z3 = Z[0][3] + deps * v0[3];
            double z4 = Z[0][4] + deps * v0[4], z5 = Z[0][5] + deps * v0[5];
            double p0 = z0*z0 + z1*z1 + z2*z2 + z3*z3 + z4*z4 + z5*z5;
            if (p0 > hi[0] || p0 < lo[0]) continue;

            double max_err = fabs(p0 - ds->R[0]);
            int ok = 1;
            for (int f = 1; f < nf; f++) {
                const double *vf = ds->step_v[depth][f][c];
                double a0 = Z[f][0] + deps * vf[0], a1 = Z[f][1] + deps * vf[1];
                double a2 = Z[f][2] + deps * vf[2], a3 = Z[f][3] + deps * vf[3];
                double a4 = Z[f][4] + deps * vf[4], a5 = Z[f][5] + deps * vf[5];
                double pf = a0*a0 + a1*a1 + a2*a2 + a3*a3 + a4*a4 + a5*a5;
                if (pf > hi[f] || pf < lo[f]) { ok = 0; break; }
                double ad = fabs(pf - ds->R[f]);
                if (ad > max_err) max_err = ad;
            }
            if (ok) {
                ds->w->leaves++;
                if (max_err < ds->w->best_linf) ds->w->best_linf = max_err;
                if (max_err < 1e-2) {
                    ds->cur_c[depth] = c;
                    check_dfs_hit(ds);
                    if (*ds->w->stop_flag) return;
                }
            }
        }
        return;
    }

    int c_max = (depth == 0) ? 1 : 3;
    const double *hi = ds->hi_sq[depth + 1];
    const double *lo = ds->lo_sq[depth + 1];
    double nZ[MAX_NFREQ][6];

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
            /* Fast bottleneck frequency f=0 check FIRST before touching f=1..nf-1 */
            const double *v0 = ds->step_v[depth][0][c];
            double z0 = Z[0][0] + deps * v0[0], z1 = Z[0][1] + deps * v0[1];
            double z2 = Z[0][2] + deps * v0[2], z3 = Z[0][3] + deps * v0[3];
            double z4 = Z[0][4] + deps * v0[4], z5 = Z[0][5] + deps * v0[5];
            double p0 = z0*z0 + z1*z1 + z2*z2 + z3*z3 + z4*z4 + z5*z5;
            if (p0 > hi[0] || p0 < lo[0]) continue;
            nZ[0][0] = z0; nZ[0][1] = z1; nZ[0][2] = z2;
            nZ[0][3] = z3; nZ[0][4] = z4; nZ[0][5] = z5;

            int pruned = 0;
            for (int f = 1; f < nf; f++) {
                const double *vf = ds->step_v[depth][f][c];
                double a0 = Z[f][0] + deps * vf[0], a1 = Z[f][1] + deps * vf[1];
                double a2 = Z[f][2] + deps * vf[2], a3 = Z[f][3] + deps * vf[3];
                double a4 = Z[f][4] + deps * vf[4], a5 = Z[f][5] + deps * vf[5];
                double pf = a0*a0 + a1*a1 + a2*a2 + a3*a3 + a4*a4 + a5*a5;
                if (pf > hi[f] || pf < lo[f]) { pruned = 1; break; }
                nZ[f][0] = a0; nZ[f][1] = a1; nZ[f][2] = a2;
                nZ[f][3] = a3; nZ[f][4] = a4; nZ[f][5] = a5;
            }
            if (!pruned) {
                ds->cur_c[depth] = c;
                dfs_rec(ds, depth + 1, npos, nneg, nZ);
            }
        }
    }
}

static void *dfs_worker_fn(void *arg) {
    DFSWorker *w = (DFSWorker *)arg;
    const WreathCtx *ctx = w->ctx;
    int ncos = ctx->ncos, nf = ctx->nfreq;
    DFSState ds;
    ds.ctx = ctx; ds.w = w; ds.nfreq = nf; ds.ctr = 0;
    double Z0[MAX_NFREQ][6];
    memset(Z0, 0, sizeof(Z0));

    while (!(*w->stop_flag)) {
        if (wall_sec() >= w->deadline_sec) { *w->stop_flag = 1; break; }
        size_t idx = __sync_fetch_and_add(w->next_cand, 1);
        if (idx >= w->ncands) break;

        const T1Cand *cand = &w->cands[idx];
        ds.cand = cand;
        int kw = 0;
        uint32_t used = cand->pos_mask | cand->neg_mask;
        for (int j = 0; j < ncos; j++) {
            if (!(used & (1u << j))) ds.wcos[kw++] = j;
        }
        ds.kw = kw;
        int w_pos = (kw + ctx->d2) / 2;
        int w_neg = (kw - ctx->d2) / 2;
        if (w_pos < 0 || w_neg < 0 || w_pos + w_neg != kw) { w->cands_done++; continue; }

        /* 1. Order frequencies by ascending R[f] (tightest bottleneck a* first!) */
        for (int f = 0; f < nf; f++) ds.f_ord[f] = f;
        for (int i = 0; i < nf; i++) {
            for (int k = i + 1; k < nf; k++) {
                if (cand->R[ds.f_ord[k]] < cand->R[ds.f_ord[i]]) {
                    int tmp = ds.f_ord[i]; ds.f_ord[i] = ds.f_ord[k]; ds.f_ord[k] = tmp;
                }
            }
        }
        int a_star = ds.f_ord[0];
        int a_sec  = (nf > 1) ? ds.f_ord[1] : a_star;

        /* 2. Dynamically order wreath cosets by descending R^6 norm at bottleneck a* */
        for (int i = 0; i < kw; i++) {
            for (int k = i + 1; k < kw; k++) {
                double mi = ctx->M_norm[a_star][ds.wcos[i]];
                double mk = ctx->M_norm[a_star][ds.wcos[k]];
                if (mk > mi || (mk == mi && ctx->M_norm[a_sec][ds.wcos[k]] > ctx->M_norm[a_sec][ds.wcos[i]])) {
                    int tmp = ds.wcos[i]; ds.wcos[i] = ds.wcos[k]; ds.wcos[k] = tmp;
                }
            }
        }

        for (int fi = 0; fi < nf; fi++) ds.R[fi] = (double)cand->R[ds.f_ord[fi]];

        /* 3. Compute suffix bounds B[d][fi] and squared intervals [lo_sq, hi_sq] */
        double B[MAX_NCOS + 1][MAX_NFREQ];
        for (int fi = 0; fi < nf; fi++) B[kw][fi] = 0.0;
        for (int d = kw - 1; d >= 0; d--) {
            int j = ds.wcos[d];
            for (int fi = 0; fi < nf; fi++) {
                B[d][fi] = B[d + 1][fi] + ctx->M_norm[ds.f_ord[fi]][j];
            }
        }
        const double eps_tol = 2e-3; /* generous float32->double safety margin, exact int verifier follows */
        int feasible = 1;
        for (int fi = 0; fi < nf; fi++) {
            double sR = sqrt(ds.R[fi]);
            if (sR > B[0][fi] + eps_tol) { feasible = 0; break; }
            for (int d = 0; d <= kw; d++) {
                double hi = sR + B[d][fi] + eps_tol;
                double lo = sR - B[d][fi] - eps_tol;
                ds.hi_sq[d][fi] = hi * hi;
                ds.lo_sq[d][fi] = (lo > 0.0) ? (lo * lo) : 0.0;
            }
        }
        if (!feasible) { w->cands_done++; continue; }

        /* 4. Pack pre-rotated step vectors step_v[d][fi][c][0..5] */
        for (int d = 0; d < kw; d++) {
            int j = ds.wcos[d];
            for (int fi = 0; fi < nf; fi++) {
                int f = ds.f_ord[fi];
                for (int c = 0; c < 3; c++) {
                    int c1 = (c + 1 == 3) ? 0 : c + 1;
                    int c2 = (c + 2 >= 3) ? c - 1 : c + 2;
                    ds.step_v[d][fi][c][0] = ctx->eta_re[f][j][c];
                    ds.step_v[d][fi][c][1] = ctx->eta_im[f][j][c];
                    ds.step_v[d][fi][c][2] = ctx->eta_re[f][j][c1];
                    ds.step_v[d][fi][c][3] = ctx->eta_im[f][j][c1];
                    ds.step_v[d][fi][c][4] = ctx->eta_re[f][j][c2];
                    ds.step_v[d][fi][c][5] = ctx->eta_im[f][j][c2];
                }
            }
        }

        dfs_rec(&ds, 0, w_pos, w_neg, Z0);
        if (!(*w->stop_flag)) w->cands_done++;
    }
    return NULL;
}

/* =========================================================================
 * Stage 3: Pre-Filtered Conditional Incremental-Spectrum SA (16 threads)
 * ========================================================================= */
typedef struct {
    const WreathCtx *ctx;
    const T1Cand *anchors;
    int nanchors;
    int tid;
    int mode; /* 0 = fixed valid T1 pure-wreath SA, 1 = power-filtered T1-perturb + wreath SA */
    double deadline_sec;
    volatile int *stop_flag;
    uint64_t steps;
    double best_E;
    double best_linf;
    int hit;
    int8_t sol_T[4][MAX_T];
} SAWorker;

static inline void sa_add_cos(const WreathCtx *ctx, int j, int st, double mult,
                              double Z1r[MAX_NFREQ], double Z1i[MAX_NFREQ],
                              double Zwr[MAX_NFREQ][3], double Zwi[MAX_NFREQ][3]) {
    int nf = ctx->nfreq;
    if (st < 2) {
        double s = (st == 0 ? 1.0 : -1.0) * mult;
        for (int f = 0; f < nf; f++) {
            Z1r[f] += s * ctx->Theta_re[f][j];
            Z1i[f] += s * ctx->Theta_im[f][j];
        }
    } else {
        int c = (st - 2) % 3, c1 = (c + 1 == 3) ? 0 : c + 1, c2 = (c + 2 >= 3) ? c - 1 : c + 2;
        double s = (st < 5 ? 1.0 : -1.0) * mult;
        for (int f = 0; f < nf; f++) {
            const double *er = ctx->eta_re[f][j], *ei = ctx->eta_im[f][j];
            Zwr[f][0] += s * er[c];  Zwi[f][0] += s * ei[c];
            Zwr[f][1] += s * er[c1]; Zwi[f][1] += s * ei[c1];
            Zwr[f][2] += s * er[c2]; Zwi[f][2] += s * ei[c2];
        }
    }
}

static inline double sa_eval_full(const WreathCtx *ctx,
                                  const double Z1r[MAX_NFREQ], const double Z1i[MAX_NFREQ],
                                  const double Zwr[MAX_NFREQ][3], const double Zwi[MAX_NFREQ][3],
                                  double *out_linf, int *out_t1_over) {
    double E = 0.0, mx = 0.0, tgt = (double)ctx->t;
    int nf = ctx->nfreq, over = 0;
    for (int f = 0; f < nf; f++) {
        double p1 = Z1r[f]*Z1r[f] + Z1i[f]*Z1i[f];
        if (p1 > tgt + 0.01) over = 1;
        double p = p1
                 + Zwr[f][0]*Zwr[f][0] + Zwi[f][0]*Zwi[f][0]
                 + Zwr[f][1]*Zwr[f][1] + Zwi[f][1]*Zwi[f][1]
                 + Zwr[f][2]*Zwr[f][2] + Zwi[f][2]*Zwi[f][2];
        double d = p - tgt;
        double ad = fabs(d);
        if (ad > mx) mx = ad;
        E += d * d;
    }
    *out_linf = mx;
    if (out_t1_over) *out_t1_over = over;
    return E;
}

static inline double sa_eval_fixed(const WreathCtx *ctx, const double R[MAX_NFREQ],
                                   const double Zwr[MAX_NFREQ][3], const double Zwi[MAX_NFREQ][3],
                                   double *out_linf) {
    double E = 0.0, mx = 0.0;
    int nf = ctx->nfreq;
    for (int f = 0; f < nf; f++) {
        double p = Zwr[f][0]*Zwr[f][0] + Zwi[f][0]*Zwi[f][0]
                 + Zwr[f][1]*Zwr[f][1] + Zwi[f][1]*Zwi[f][1]
                 + Zwr[f][2]*Zwr[f][2] + Zwi[f][2]*Zwi[f][2];
        double d = p - R[f];
        double ad = fabs(d);
        if (ad > mx) mx = ad;
        E += d * d;
    }
    *out_linf = mx;
    return E;
}

static void *sa_worker_fn(void *arg) {
    SAWorker *w = (SAWorker *)arg;
    const WreathCtx *ctx = w->ctx;
    int ncos = ctx->ncos, nf = ctx->nfreq;
    uint64_t rng = 0x517cc1b727220a95ULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL);
    #define WRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    w->steps = 0; w->best_E = 1e30; w->best_linf = 1e30; w->hit = 0;
    int state[MAX_NCOS], wcos[MAX_NCOS];
    double Z1r[MAX_NFREQ], Z1i[MAX_NFREQ], Zwr[MAX_NFREQ][3], Zwi[MAX_NFREQ][3], R[MAX_NFREQ];

    int anchor_idx = w->tid % w->nanchors;

    while (!(*w->stop_flag) && wall_sec() < w->deadline_sec) {
        const T1Cand *anc = &w->anchors[anchor_idx];
        anchor_idx = (anchor_idx + 17 + (int)(WRNG() % 31)) % w->nanchors;

        int kw = 0;
        for (int j = 0; j < ncos; j++) {
            if (anc->pos_mask & (1u << j)) state[j] = 0;
            else if (anc->neg_mask & (1u << j)) state[j] = 1;
            else wcos[kw++] = j;
        }
        int w_pos = (kw + ctx->d2) / 2;
        int perm[MAX_NCOS];
        for (int i = 0; i < kw; i++) perm[i] = wcos[i];
        for (int i = kw - 1; i > 0; i--) {
            int k = (int)(WRNG() % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[k]; perm[k] = tmp;
        }
        for (int i = 0; i < kw; i++) {
            state[perm[i]] = ((i < w_pos) ? 2 : 5) + (int)(WRNG() % 3);
        }

        for (int f = 0; f < nf; f++) {
            Z1r[f] = 1.0; Z1i[f] = 0.0;
            Zwr[f][0] = Zwr[f][1] = Zwr[f][2] = 0.0;
            Zwi[f][0] = Zwi[f][1] = Zwi[f][2] = 0.0;
            R[f] = (double)anc->R[f];
        }
        for (int j = 0; j < ncos; j++) sa_add_cos(ctx, j, state[j], 1.0, Z1r, Z1i, Zwr, Zwi);

        double linf = 0.0, E;
        if (w->mode == 0) E = sa_eval_fixed(ctx, R, Zwr, Zwi, &linf);
        else E = sa_eval_full(ctx, Z1r, Z1i, Zwr, Zwi, &linf, NULL);

        double T_start = (w->mode == 0) ? (80.0 + 40.0 * (w->tid % 4)) : (350.0 + 120.0 * (w->tid % 4));
        double T_end = 0.015;
        int max_steps = (w->mode == 0) ? 250000 : 600000;
        double decay = pow(T_end / T_start, 1.0 / (double)(max_steps / 256));
        double temp = T_start;

        for (int step = 0; step < max_steps; step++) {
            if ((step & 4095) == 0) {
                if (*w->stop_flag || wall_sec() >= w->deadline_sec) break;
                for (int f = 0; f < nf; f++) {
                    Z1r[f] = 1.0; Z1i[f] = 0.0;
                    Zwr[f][0] = Zwr[f][1] = Zwr[f][2] = 0.0;
                    Zwi[f][0] = Zwi[f][1] = Zwi[f][2] = 0.0;
                }
                for (int j = 0; j < ncos; j++) sa_add_cos(ctx, j, state[j], 1.0, Z1r, Z1i, Zwr, Zwi);
                E = (w->mode == 0) ? sa_eval_fixed(ctx, R, Zwr, Zwi, &linf)
                                   : sa_eval_full(ctx, Z1r, Z1i, Zwr, Zwi, &linf, NULL);
            }
            w->steps++;
            if (linf < w->best_linf) { w->best_linf = linf; w->best_E = E; }
            if (linf < 1e-3) {
                int8_t T[4][MAX_T];
                reconstruct_from_state(ctx, state, T);
                if (verify_t_paf_int(ctx->t, T) && verify_t_full_matrix_int(ctx->t, T)) {
                    w->hit = 1;
                    memcpy(w->sol_T, T, sizeof(T));
                    *w->stop_flag = 1;
                    return NULL;
                }
            }

            uint64_t r = WRNG();
            int j1, j2 = -1, os1, os2 = -1, ns1, ns2 = -1;

            if (w->mode == 0) {
                /* Fixed valid T1: only wreath moves on wcos[0..kw-1] */
                int mt = (int)(r & 7);
                if (mt < 4) {
                    j1 = wcos[(int)((r >> 3) % (uint64_t)kw)];
                    os1 = state[j1];
                    int b = (os1 < 5) ? 2 : 5;
                    ns1 = b + ((os1 - b + 1 + (int)((r >> 10) & 1)) % 3);
                } else if (mt < 6) {
                    int i1 = (int)((r >> 3) % (uint64_t)kw);
                    int i2 = (int)((r >> 10) % (uint64_t)(kw - 1));
                    if (i2 >= i1) i2++;
                    j1 = wcos[i1]; j2 = wcos[i2];
                    os1 = state[j1]; os2 = state[j2];
                    if (os1 == os2) continue;
                    ns1 = os2; ns2 = os1;
                } else {
                    int i1 = (int)((r >> 3) % (uint64_t)kw);
                    int i2 = (int)((r >> 10) % (uint64_t)(kw - 1));
                    if (i2 >= i1) i2++;
                    j1 = wcos[i1]; j2 = wcos[i2];
                    os1 = state[j1]; os2 = state[j2];
                    int b1 = (os1 < 5) ? 2 : 5, b2 = (os2 < 5) ? 2 : 5;
                    ns1 = b1 + ((os1 - b1 + 1 + (int)((r >> 18) & 1)) % 3);
                    ns2 = b2 + ((os2 - b2 + 1 + (int)((r >> 19) & 1)) % 3);
                }

                sa_add_cos(ctx, j1, os1, -1.0, Z1r, Z1i, Zwr, Zwi);
                sa_add_cos(ctx, j1, ns1, +1.0, Z1r, Z1i, Zwr, Zwi);
                if (j2 >= 0) {
                    sa_add_cos(ctx, j2, os2, -1.0, Z1r, Z1i, Zwr, Zwi);
                    sa_add_cos(ctx, j2, ns2, +1.0, Z1r, Z1i, Zwr, Zwi);
                }
                double nlinf = 0.0, nE = sa_eval_fixed(ctx, R, Zwr, Zwi, &nlinf);
                double dE = nE - E;
                if (dE <= 0.0 || ((double)(WRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-dE / temp)) {
                    E = nE; linf = nlinf;
                    state[j1] = ns1;
                    if (j2 >= 0) state[j2] = ns2;
                } else {
                    sa_add_cos(ctx, j1, ns1, -1.0, Z1r, Z1i, Zwr, Zwi);
                    sa_add_cos(ctx, j1, os1, +1.0, Z1r, Z1i, Zwr, Zwi);
                    if (j2 >= 0) {
                        sa_add_cos(ctx, j2, ns2, -1.0, Z1r, Z1i, Zwr, Zwi);
                        sa_add_cos(ctx, j2, os2, +1.0, Z1r, Z1i, Zwr, Zwi);
                    }
                }
            } else {
                /* Power-filtered T1-perturbation + wreath SA */
                int mt = (int)(r & 15);
                if (mt < 6) {
                    j1 = (int)((r >> 4) % (uint64_t)ncos);
                    os1 = state[j1];
                    if (os1 < 2) continue;
                    int b = (os1 < 5) ? 2 : 5;
                    ns1 = b + ((os1 - b + 1 + (int)((r >> 12) & 1)) % 3);
                } else if (mt < 11) {
                    j1 = (int)((r >> 4) % (uint64_t)ncos);
                    j2 = (int)((r >> 12) % (uint64_t)(ncos - 1));
                    if (j2 >= j1) j2++;
                    os1 = state[j1]; os2 = state[j2];
                    if (os1 == os2) continue;
                    ns1 = os2; ns2 = os1;
                } else if (mt < 14) {
                    j1 = (int)((r >> 4) % (uint64_t)ncos);
                    j2 = (int)((r >> 12) % (uint64_t)(ncos - 1));
                    if (j2 >= j1) j2++;
                    os1 = state[j1]; os2 = state[j2];
                    if (os1 < 2 || os2 < 2) continue;
                    int b1 = (os1 < 5) ? 2 : 5, b2 = (os2 < 5) ? 2 : 5;
                    ns1 = b1 + ((os1 - b1 + 1 + (int)((r >> 20) & 1)) % 3);
                    ns2 = b2 + ((os2 - b2 + 1 + (int)((r >> 21) & 1)) % 3);
                } else {
                    j1 = (int)((r >> 4) % (uint64_t)ncos);
                    j2 = (int)((r >> 12) % (uint64_t)(ncos - 1));
                    if (j2 >= j1) j2++;
                    os1 = state[j1]; os2 = state[j2];
                    if ((os1 == 0 && os2 == 1) || (os1 == 1 && os2 == 0)) {
                        ns1 = 2 + (int)((r >> 20) % 3);
                        ns2 = 5 + (int)((r >> 23) % 3);
                    } else if ((os1 >= 2 && os1 <= 4 && os2 >= 5) || (os2 >= 2 && os2 <= 4 && os1 >= 5)) {
                        ns1 = ((r >> 20) & 1) ? 0 : 1;
                        ns2 = 1 - ns1;
                    } else continue;
                }

                sa_add_cos(ctx, j1, os1, -1.0, Z1r, Z1i, Zwr, Zwi);
                sa_add_cos(ctx, j1, ns1, +1.0, Z1r, Z1i, Zwr, Zwi);
                if (j2 >= 0) {
                    sa_add_cos(ctx, j2, os2, -1.0, Z1r, Z1i, Zwr, Zwi);
                    sa_add_cos(ctx, j2, ns2, +1.0, Z1r, Z1i, Zwr, Zwi);
                }
                double nlinf = 0.0;
                int t1_over = 0;
                double nE = sa_eval_full(ctx, Z1r, Z1i, Zwr, Zwi, &nlinf, &t1_over);
                double dE = nE - E;
                int accept = (!t1_over) && (dE <= 0.0 || ((double)(WRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-dE / temp));
                if (accept) {
                    E = nE; linf = nlinf;
                    state[j1] = ns1;
                    if (j2 >= 0) state[j2] = ns2;
                } else {
                    sa_add_cos(ctx, j1, ns1, -1.0, Z1r, Z1i, Zwr, Zwi);
                    sa_add_cos(ctx, j1, os1, +1.0, Z1r, Z1i, Zwr, Zwi);
                    if (j2 >= 0) {
                        sa_add_cos(ctx, j2, ns2, -1.0, Z1r, Z1i, Zwr, Zwi);
                        sa_add_cos(ctx, j2, os2, +1.0, Z1r, Z1i, Zwr, Zwi);
                    }
                }
            }
            if ((step & 255) == 255) temp *= decay;
        }
    }
    return NULL;
}

static int cmp_cand_flat(const void *a, const void *b) {
    float fa = ((const T1Cand *)a)->flatness;
    float fb = ((const T1Cand *)b)->flatness;
    return (fa < fb) ? -1 : ((fa > fb) ? 1 : 0);
}

static void write_seq_json(FILE *f, const int8_t *a, int n) {
    fputc('[', f);
    for (int i = 0; i < n; i++) { if (i) fputc(',', f); fprintf(f, "%d", (int)a[i]); }
    fputc(']', f);
}

/* =========================================================================
 * Positive Control: T(271) p1=5, kw=7 Exact Bottleneck-First DFS
 * ========================================================================= */
static int run_pos_control_t271(double *out_sec, uint64_t *out_nodes, int *out_h1084_ok) {
    double t0 = wall_sec();
    WreathCtx ctx;
    init_ctx(&ctx, 271, 5, -1, 1); /* r=(-14,5,5,5), ncos=18, nfreq=9 */
    Stage1Job job;
    memset(&job, 0, sizeof(job));
    job.ctx = &ctx;
    job.p1 = 5; job.pos_cnt = 5; job.neg_cnt = 6; job.kw = 7;
    job.store_all = 1;
    job.sqrt_t_lim = sqrt(271.0) + 1e-3;
    job.fix_pos = 0; /* d1 = -1 => neg_cnt >= 1 */
    stage1_worker(&job);

    volatile size_t next_cand = 0;
    volatile int stop_flag = 0;
    DFSWorker dw[16]; pthread_t th[16];
    double dl = wall_sec() + 20.0;
    for (int i = 0; i < 16; i++) {
        memset(&dw[i], 0, sizeof(dw[i]));
        dw[i].ctx = &ctx; dw[i].cands = job.list; dw[i].ncands = job.count;
        dw[i].next_cand = &next_cand; dw[i].stop_flag = &stop_flag;
        dw[i].deadline_sec = dl; dw[i].best_linf = 1e30;
        pthread_create(&th[i], NULL, dfs_worker_fn, &dw[i]);
    }
    int hit = 0; uint64_t nodes = 0; int8_t sol[4][MAX_T];
    for (int i = 0; i < 16; i++) {
        pthread_join(th[i], NULL);
        nodes += dw[i].nodes;
        if (dw[i].hit && !hit) { hit = 1; memcpy(sol, dw[i].sol_T, sizeof(sol)); }
    }
    int h_ok = hit ? verify_hadamard_4t_int(271, sol) : 0;
    free(job.list);
    *out_sec = wall_sec() - t0;
    *out_nodes = nodes;
    *out_h1084_ok = h_ok;
    fprintf(stderr, "[POS_CTRL T(271) p1=5 kw=7] T1_surv=%zu, nodes=%llu, hit=%d, H(1084)_ok=%d, sec=%.3f\n",
            job.count, (unsigned long long)nodes, hit, h_ok, *out_sec);
    return hit && h_ok;
}

typedef struct {
    int p1;
    int kw;
    uint64_t canon_checked;
    uint64_t pass_power;
    uint64_t pass_cap;
    int dfs_run;
    int dfs_exhaustive;
    size_t dfs_cands_done;
    size_t dfs_cands_total;
    uint64_t dfs_nodes;
    uint64_t dfs_leaves;
    double dfs_sec;
    double dfs_best_linf;
    int dfs_hit;
} BranchStat;

int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1]
        : "certificates/t331_wave3_cert.json";
    double dfs_budget_sec = (argc > 2) ? atof(argv[2]) : 480.0; /* 8 min */
    double sa_budget_sec  = (argc > 3) ? atof(argv[3]) : 300.0; /* 5 min */
    int min_dfs_p1        = (argc > 4) ? atoi(argv[4]) : 5;     /* p1 = 10..min_dfs_p1 */
    int nthreads = 16;
    double t_global_start = wall_sec();

    /* 0. Positive Control: T(271) p1=5, kw=7 */
    double pc271_sec = 0.0; uint64_t pc271_nodes = 0; int pc271_h_ok = 0;
    int pc271_pass = run_pos_control_t271(&pc271_sec, &pc271_nodes, &pc271_h_ok);

    /* 1. Stage 1: Full exact Z_22 canonical T_1 enumeration for T(331) across ALL p1 = 0..10 */
    WreathCtx ctx;
    init_ctx(&ctx, 331, 5, 1, 1); /* U_15/U_5, NCOS=22, NFREQ=11, r=(16,5,5,5) */
    fprintf(stderr, "\n=== T(331) Wave 3 Exact Snipe (g=%d, h=%d, u=%d, NCOS=%d, NFREQ=%d, r=(16,5,5,5)) ===\n",
            ctx.g, ctx.h, ctx.u, ctx.ncos, ctx.nfreq);

    double t_s1 = wall_sec();
    Stage1Job jobs[11];
    pthread_t s1_th[11];
    for (int p1 = 0; p1 <= 10; p1++) {
        memset(&jobs[p1], 0, sizeof(Stage1Job));
        jobs[p1].ctx = &ctx;
        jobs[p1].p1 = p1;
        jobs[p1].pos_cnt = p1 + 1;
        jobs[p1].neg_cnt = p1;
        jobs[p1].kw = 21 - 2 * p1;
        jobs[p1].store_all = (p1 >= min_dfs_p1) ? 1 : 0; /* Store ALL for DFS on p1=10..min_dfs_p1 */
        jobs[p1].anchor_cap = (p1 >= 2 && p1 <= 5) ? 2048 : 0; /* Flattest anchors for Stage 3 */
        if (!jobs[p1].store_all && jobs[p1].anchor_cap > 0) {
            jobs[p1].list = (T1Cand *)malloc((size_t)jobs[p1].anchor_cap * sizeof(T1Cand));
            jobs[p1].cap = (size_t)jobs[p1].anchor_cap;
        }
        jobs[p1].sqrt_t_lim = sqrt(331.0) + 1e-3;
        jobs[p1].fix_pos = 1;
        pthread_create(&s1_th[p1], NULL, stage1_worker, &jobs[p1]);
    }
    for (int p1 = 10; p1 >= 0; p1--) pthread_join(s1_th[p1], NULL);
    double stage1_sec = wall_sec() - t_s1;

    BranchStat stats[11];
    memset(stats, 0, sizeof(stats));
    uint64_t total_canon = 0, total_pass_power = 0, total_pass_cap = 0;
    fprintf(stderr, "[STAGE 1] Exact Z_22 T_1 Census complete in %.3fs:\n", stage1_sec);
    for (int p1 = 10; p1 >= 0; p1--) {
        stats[p1].p1 = p1;
        stats[p1].kw = 21 - 2 * p1;
        stats[p1].canon_checked = jobs[p1].canon_checked;
        stats[p1].pass_power = jobs[p1].pass_power;
        stats[p1].pass_cap = jobs[p1].pass_cap;
        stats[p1].dfs_cands_total = (size_t)jobs[p1].pass_cap;
        stats[p1].dfs_best_linf = 1e30;
        total_canon += jobs[p1].canon_checked;
        total_pass_power += jobs[p1].pass_power;
        total_pass_cap += jobs[p1].pass_cap;
        fprintf(stderr, "  p1=%2d (kw=%2d): canon=%10llu  pass_power=%8llu  pass_cap=%8llu\n",
                p1, stats[p1].kw, (unsigned long long)jobs[p1].canon_checked,
                (unsigned long long)jobs[p1].pass_power, (unsigned long long)jobs[p1].pass_cap);
    }

    /* 2. Stage 2: Exact Bottleneck-First Spectral-Pruned DFS on p1 = 10, 9, 8, 7, 6 (<= dfs_budget_sec) */
    int global_hit = 0;
    int hit_stage = 0;
    int8_t sol_T[4][MAX_T];
    double t_s2 = wall_sec();
    double s2_deadline = t_s2 + dfs_budget_sec;

    for (int p1 = 10; p1 >= min_dfs_p1 && !global_hit; p1--) {
        stats[p1].dfs_run = 1;
        if (jobs[p1].count == 0) {
            stats[p1].dfs_exhaustive = 1;
            stats[p1].dfs_sec = 0.0;
            fprintf(stderr, "[STAGE 2 p1=%d kw=%d] 0 surviving T1 -> EXHAUSTIVELY EXCLUDED (0.000s)\n",
                    p1, stats[p1].kw);
            continue;
        }
        if (wall_sec() >= s2_deadline) break;

        /* Sort large branches by flatness ascending (balanced residuals first, like T(127)/T(271)) */
        if (p1 <= 6 && jobs[p1].count > 1) {
            qsort(jobs[p1].list, jobs[p1].count, sizeof(T1Cand), cmp_cand_flat);
        }

        double tb = wall_sec();
        volatile size_t next_cand = 0;
        volatile int stop_flag = 0;
        DFSWorker dw[16]; pthread_t th[16];
        for (int i = 0; i < nthreads; i++) {
            memset(&dw[i], 0, sizeof(dw[i]));
            dw[i].ctx = &ctx;
            dw[i].cands = jobs[p1].list;
            dw[i].ncands = jobs[p1].count;
            dw[i].next_cand = &next_cand;
            dw[i].stop_flag = &stop_flag;
            dw[i].deadline_sec = s2_deadline;
            dw[i].best_linf = 1e30;
            pthread_create(&th[i], NULL, dfs_worker_fn, &dw[i]);
        }
        for (int i = 0; i < nthreads; i++) {
            pthread_join(th[i], NULL);
            stats[p1].dfs_nodes += dw[i].nodes;
            stats[p1].dfs_leaves += dw[i].leaves;
            stats[p1].dfs_cands_done += dw[i].cands_done;
            if (dw[i].best_linf < stats[p1].dfs_best_linf) stats[p1].dfs_best_linf = dw[i].best_linf;
            if (dw[i].hit && !global_hit) {
                global_hit = 1;
                hit_stage = 2;
                stats[p1].dfs_hit = 1;
                memcpy(sol_T, dw[i].sol_T, sizeof(sol_T));
            }
        }
        stats[p1].dfs_sec = wall_sec() - tb;
        stats[p1].dfs_exhaustive = (!global_hit && stats[p1].dfs_cands_done >= jobs[p1].count) ? 1 : 0;
        fprintf(stderr, "[STAGE 2 p1=%d kw=%d] done=%zu/%zu, nodes=%llu, leaves=%llu, sec=%.2fs, exhaustive=%d, hit=%d\n",
                p1, stats[p1].kw, stats[p1].dfs_cands_done, jobs[p1].count,
                (unsigned long long)stats[p1].dfs_nodes, (unsigned long long)stats[p1].dfs_leaves,
                stats[p1].dfs_sec, stats[p1].dfs_exhaustive, stats[p1].dfs_hit);
    }
    double stage2_sec = wall_sec() - t_s2;

    /* 3. Stage 3: Pre-Filtered Conditional Incremental-Spectrum SA (only if Stage 2 did not hit) */
    double stage3_sec = 0.0;
    uint64_t stage3_steps = 0;
    double stage3_best_linf = 1e30;
    int stage3_anchors_used = 0;

    if (!global_hit && sa_budget_sec > 0.0) {
        /* Assemble flattest surviving T_1 anchors from p1 = 5, 4, 3, 2 */
        int total_anc = 0;
        for (int p1 = 2; p1 <= 5; p1++) total_anc += (int)jobs[p1].count;
        T1Cand *anchors = (T1Cand *)malloc((size_t)total_anc * sizeof(T1Cand));
        int pos = 0;
        for (int p1 = 2; p1 <= 5; p1++) {
            if (jobs[p1].count > 0) {
                qsort(jobs[p1].list, jobs[p1].count, sizeof(T1Cand), cmp_cand_flat);
                int take = (int)jobs[p1].count;
                if (take > 512) take = 512;
                memcpy(&anchors[pos], jobs[p1].list, (size_t)take * sizeof(T1Cand));
                pos += take;
            }
        }
        stage3_anchors_used = pos;
        fprintf(stderr, "\n[STAGE 3] Launching 16-thread Pre-Filtered Conditional SA over %d flattest T_1 anchors (p1=2..5) for %.1fs...\n",
                stage3_anchors_used, sa_budget_sec);

        double t_s3 = wall_sec();
        double s3_dl = t_s3 + sa_budget_sec;
        volatile int stop_flag = 0;
        SAWorker sw[16]; pthread_t th[16];
        for (int i = 0; i < nthreads; i++) {
            memset(&sw[i], 0, sizeof(sw[i]));
            sw[i].ctx = &ctx;
            sw[i].anchors = anchors;
            sw[i].nanchors = stage3_anchors_used;
            sw[i].tid = i;
            sw[i].mode = (i < 8) ? 0 : 1; /* 8 fixed-T1 pure-wreath + 8 power-filtered T1-perturb */
            sw[i].deadline_sec = s3_dl;
            sw[i].stop_flag = &stop_flag;
            pthread_create(&th[i], NULL, sa_worker_fn, &sw[i]);
        }
        for (int i = 0; i < nthreads; i++) {
            pthread_join(th[i], NULL);
            stage3_steps += sw[i].steps;
            if (sw[i].best_linf < stage3_best_linf) stage3_best_linf = sw[i].best_linf;
            if (sw[i].hit && !global_hit) {
                global_hit = 1;
                hit_stage = 3;
                memcpy(sol_T, sw[i].sol_T, sizeof(sol_T));
            }
        }
        stage3_sec = wall_sec() - t_s3;
        free(anchors);
        fprintf(stderr, "[STAGE 3] Complete in %.2fs, steps=%llu, best_linf=%.6f, hit=%d\n",
                stage3_sec, (unsigned long long)stage3_steps, stage3_best_linf, (hit_stage == 3));
    }

    int ver_331 = 0, ver_1324 = 0;
    if (global_hit) {
        ver_331 = verify_t_paf_int(331, sol_T) && verify_t_full_matrix_int(331, sol_T);
        ver_1324 = verify_hadamard_4t_int(331, sol_T);
        fprintf(stderr, "\n*** T(331) HIT (stage %d)!! 331x331_ok=%d, H(1324)_ok=%d ***\n",
                hit_stage, ver_331, ver_1324);
    }

    for (int p1 = 0; p1 <= 10; p1++) free(jobs[p1].list);
    double total_sec = wall_sec() - t_global_start;

    FILE *f = fopen(out_json, "w");
    if (!f) { perror("fopen"); return 1; }
    fprintf(f, "{\n");
    fprintf(f, "  \"target\": \"T(331) U_15/U_5 wreath-equivariant exact spectral snipe\",\n");
    fprintf(f, "  \"t\": 331, \"m\": 5, \"g\": %d, \"h\": %d, \"u\": %d, \"ncos\": 22, \"nfreq\": 11,\n",
            ctx.g, ctx.h, ctx.u);
    fprintf(f, "  \"row_sums\": [16, 5, 5, 5],\n");
    fprintf(f, "  \"symmetry_group_note\": \"Exact cyclic quotient Z_22 = Aut(Z_331, +)/U_15 (order 22). Multiplicative Aut(Z_22)=Z_22^* does NOT preserve additive Fourier power spectra over F_331 and is intentionally NOT quotiented so exhaustive exclusion counts are 100%% sound.\",\n");
    fprintf(f, "  \"total_wall_sec\": %.3f,\n", total_sec);
    fprintf(f, "  \"positive_control_t271_p1_5\": {\"passed\": %s, \"sec\": %.3f, \"nodes\": %llu, \"H1084_verified\": %s},\n",
            pc271_pass ? "true" : "false", pc271_sec, (unsigned long long)pc271_nodes, pc271_h_ok ? "true" : "false");
    fprintf(f, "  \"stage1_t1_census\": {\n");
    fprintf(f, "    \"wall_sec\": %.3f,\n", stage1_sec);
    fprintf(f, "    \"total_z22_canonical_t1\": %llu,\n", (unsigned long long)total_canon);
    fprintf(f, "    \"total_pass_power_bound\": %llu,\n", (unsigned long long)total_pass_power);
    fprintf(f, "    \"total_pass_capacity_bound\": %llu\n", (unsigned long long)total_pass_cap);
    fprintf(f, "  },\n");
    fprintf(f, "  \"branches_by_p1\": [\n");
    for (int p1 = 10; p1 >= 0; p1--) {
        BranchStat *s = &stats[p1];
        fprintf(f, "    {\"p1\": %d, \"kw\": %d, \"z22_canonical_t1\": %llu, \"pass_power\": %llu, \"pass_cap\": %llu, \"dfs_run\": %s, \"dfs_exhaustive\": %s, \"dfs_cands_done\": %zu, \"dfs_cands_total\": %zu, \"dfs_nodes\": %llu, \"dfs_leaves\": %llu, \"dfs_sec\": %.3f, \"dfs_hit\": %s}%s\n",
                s->p1, s->kw, (unsigned long long)s->canon_checked,
                (unsigned long long)s->pass_power, (unsigned long long)s->pass_cap,
                s->dfs_run ? "true" : "false", s->dfs_exhaustive ? "true" : "false",
                s->dfs_cands_done, s->dfs_cands_total,
                (unsigned long long)s->dfs_nodes, (unsigned long long)s->dfs_leaves,
                s->dfs_sec, s->dfs_hit ? "true" : "false", (p1 > 0) ? "," : "");
    }
    fprintf(f, "  ],\n");
    fprintf(f, "  \"stage2_dfs_wall_sec\": %.3f,\n", stage2_sec);
    fprintf(f, "  \"stage3_prefiltered_sa\": {\n");
    fprintf(f, "    \"ran\": %s,\n", (stage3_steps > 0) ? "true" : "false");
    fprintf(f, "    \"anchors_used\": %d,\n", stage3_anchors_used);
    fprintf(f, "    \"wall_sec\": %.3f,\n", stage3_sec);
    fprintf(f, "    \"steps\": %llu,\n", (unsigned long long)stage3_steps);
    fprintf(f, "    \"best_spec_linf\": %.6f\n", (stage3_best_linf < 1e20) ? stage3_best_linf : -1.0);
    fprintf(f, "  },\n");
    fprintf(f, "  \"t331_hit\": %s,\n", global_hit ? "true" : "false");
    fprintf(f, "  \"hit_stage\": %d,\n", hit_stage);
    fprintf(f, "  \"verified_331x331_int64\": %s,\n", ver_331 ? "true" : "false");
    fprintf(f, "  \"verified_H1324_int64\": %s", ver_1324 ? "true" : "false");
    if (global_hit) {
        fprintf(f, ",\n  \"witness\": {\n");
        for (int k = 0; k < 4; k++) {
            fprintf(f, "    \"T%d\": ", k + 1);
            write_seq_json(f, sol_T[k], 331);
            fprintf(f, "%s\n", (k < 3) ? "," : "");
        }
        fprintf(f, "  }\n");
    } else {
        fprintf(f, "\n");
    }
    fprintf(f, "}\n");
    fclose(f);
    fprintf(stderr, "\n=== T(331) WAVE 3 SNIPE FINISHED in %.2fs -> %s ===\n", total_sec, out_json);
    return 0;
}
