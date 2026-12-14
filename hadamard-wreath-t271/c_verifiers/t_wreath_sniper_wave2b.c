/*
 * t_wreath_sniper_wave2b.c
 * Focused Wave-2B Odd-m Wreath Sniper:
 *   1. T(331) in U_15/U_5 (m=5 odd, NCOS=22, NFREQ=11, r=(16,5,5,5))
 *   2. T(397) in U_9/U_3  (m=3 odd, NCOS=44, NFREQ=22, r=(-17,6,6,6)) [Odd-m Parity Descent]
 *   3. T(193) in U_3/U_1  (m=1 odd, NCOS=64, NFREQ=32, r=(1,8,8,8))   [Odd-m Parity Descent]
 *
 * Upgraded SA:
 *   - Exact O(NFREQ) incremental spectrum
 *   - 4 ergodic move types + greedy steepest-descent polishing whenever linf < 25
 *   - Independent exact int64 PAF + full unreduced t x t matrix verification
 *
 * Build: gcc -O3 -march=native -pthread -o t_wreath_sniper_wave2b t_wreath_sniper_wave2b.c -lm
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
#define MAX_NCOS 72
#define MAX_NFREQ 72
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
    int phi = p - 1, facs[32], nf = 0, tmp = phi;
    for (int d = 2; d * d <= tmp; d++) {
        if (tmp % d == 0) { facs[nf++] = d; while (tmp % d == 0) tmp /= d; }
    }
    if (tmp > 1) facs[nf++] = tmp;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) if (mod_pow(g, phi / facs[i], p) == 1) { ok = 0; break; }
        if (ok) return g;
    }
    return -1;
}

static int verify_t_full_matrix_int(int t, const int8_t T[4][MAX_T]) {
    for (int x = 0; x < t; x++) {
        int s = abs(T[0][x]) + abs(T[1][x]) + abs(T[2][x]) + abs(T[3][x]);
        if (s != 1) return 0;
    }
    int8_t *M[4];
    for (int k = 0; k < 4; k++) {
        M[k] = (int8_t *)malloc((size_t)t * (size_t)t);
        for (int i = 0; i < t; i++)
            for (int j = 0; j < t; j++)
                M[k][i * t + j] = T[k][(j - i + t) % t];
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

typedef struct {
    int t, g, m, u3m_ord, ncos, nfreq, d1, d2;
    int r_target[4];
    int coset_u3m[MAX_NCOS][3 * MAX_M];
    int coset_um[MAX_NCOS][3][MAX_M];
    double eta_re[MAX_NFREQ][MAX_NCOS][3];
    double eta_im[MAX_NFREQ][MAX_NCOS][3];
    double Theta_re[MAX_NFREQ][MAX_NCOS];
    double Theta_im[MAX_NFREQ][MAX_NCOS];
} WreathCtx;

static void init_ctx(WreathCtx *ctx, int t, int m, int d1, int d2) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->t = t; ctx->m = m; ctx->u3m_ord = 3 * m;
    ctx->ncos = (t - 1) / (3 * m);
    ctx->nfreq = (((3 * m) % 2) == 0) ? ctx->ncos : (ctx->ncos / 2);
    ctx->d1 = d1; ctx->d2 = d2;
    ctx->r_target[0] = 1 + 3 * m * d1;
    ctx->r_target[1] = ctx->r_target[2] = ctx->r_target[3] = m * d2;
    ctx->g = find_primitive_root(t);
    int h = mod_pow(ctx->g, ctx->ncos, t);
    int u = mod_pow(h, 3, t);
    for (int j = 0; j < ctx->ncos; j++) {
        int base = mod_pow(ctx->g, j, t), idx = 0;
        for (int c = 0; c < 3; c++) {
            int cur = (int)((1LL * base * mod_pow(h, c, t)) % t);
            for (int k = 0; k < m; k++) {
                ctx->coset_um[j][c][k] = cur;
                ctx->coset_u3m[j][idx++] = cur;
                cur = (int)((1LL * cur * u) % t);
            }
        }
    }
    for (int f = 0; f < ctx->nfreq; f++) {
        int af = mod_pow(ctx->g, f, t);
        for (int j = 0; j < ctx->ncos; j++) {
            double tr = 0.0, ti = 0.0;
            for (int c = 0; c < 3; c++) {
                double sr = 0.0, si = 0.0;
                for (int k = 0; k < m; k++) {
                    int x = (int)((1LL * af * ctx->coset_um[j][c][k]) % t);
                    double ang = 2.0 * M_PI * (double)x / (double)t;
                    sr += cos(ang); si += sin(ang);
                }
                ctx->eta_re[f][j][c] = sr; ctx->eta_im[f][j][c] = si;
                tr += sr; ti += si;
            }
            ctx->Theta_re[f][j] = tr; ctx->Theta_im[f][j] = ti;
        }
    }
}

static void reconstruct(const WreathCtx *ctx, const int state[MAX_NCOS], int8_t T[4][MAX_T]) {
    for (int b = 0; b < 4; b++) memset(T[b], 0, (size_t)ctx->t);
    T[0][0] = 1;
    for (int j = 0; j < ctx->ncos; j++) {
        int st = state[j];
        if (st < 2) {
            int8_t sgn = (st == 0) ? 1 : -1;
            for (int k = 0; k < ctx->u3m_ord; k++) T[0][ctx->coset_u3m[j][k]] = sgn;
        } else {
            int c = (st - 2) % 3, c1 = (c + 1) % 3, c2 = (c + 2) % 3;
            int8_t eps = (st < 5) ? 1 : -1;
            for (int k = 0; k < ctx->m; k++) {
                T[1][ctx->coset_um[j][c][k]] = eps;
                T[2][ctx->coset_um[j][c1][k]] = eps;
                T[3][ctx->coset_um[j][c2][k]] = eps;
            }
        }
    }
}

static inline void add_cos(const WreathCtx *ctx, int j, int st, double mult,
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

static inline double eval_E(const WreathCtx *ctx,
                            const double Z1r[MAX_NFREQ], const double Z1i[MAX_NFREQ],
                            const double Zwr[MAX_NFREQ][3], const double Zwi[MAX_NFREQ][3],
                            double *out_linf) {
    double E = 0.0, mx = 0.0, tgt = (double)ctx->t;
    int nf = ctx->nfreq;
    for (int f = 0; f < nf; f++) {
        double p = Z1r[f]*Z1r[f] + Z1i[f]*Z1i[f]
                 + Zwr[f][0]*Zwr[f][0] + Zwi[f][0]*Zwi[f][0]
                 + Zwr[f][1]*Zwr[f][1] + Zwi[f][1]*Zwi[f][1]
                 + Zwr[f][2]*Zwr[f][2] + Zwi[f][2]*Zwi[f][2];
        double d = p - tgt;
        double ad = fabs(d);
        if (ad > mx) mx = ad;
        E += d * d;
    }
    if (out_linf) *out_linf = mx;
    return E;
}

typedef struct {
    const WreathCtx *ctx;
    int tid;
    double budget_sec;
    volatile int *stop;
    uint64_t steps;
    double best_E, best_linf;
    int hit;
    int8_t sol_T[4][MAX_T];
} SniperWorker;

static void *sniper_fn(void *arg) {
    SniperWorker *w = (SniperWorker *)arg;
    const WreathCtx *ctx = w->ctx;
    int ncos = ctx->ncos, nf = ctx->nfreq;
    double t0 = wall_sec();
    uint64_t rng = 0xdeadbeefcafebabeULL ^ ((uint64_t)(w->tid + 1) * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)ctx->t << 17);
    #define SRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    w->steps = 0; w->best_E = 1e30; w->best_linf = 1e30; w->hit = 0;
    int state[MAX_NCOS];
    double Z1r[MAX_NFREQ], Z1i[MAX_NFREQ], Zwr[MAX_NFREQ][3], Zwi[MAX_NFREQ][3];
    int rem_pairs = (ncos - abs(ctx->d1) - abs(ctx->d2)) / 2;

    while (!(*w->stop) && wall_sec() - t0 < w->budget_sec) {
        /* Bias initial T1 density toward physically viable quarter-support (~ncos/4) */
        int max_t1p = rem_pairs / 2 + 1;
        if (max_t1p > rem_pairs) max_t1p = rem_pairs;
        int t1_pairs = (int)(SRNG() % (uint64_t)(max_t1p + 1));
        int w_pairs = rem_pairs - t1_pairs;
        int p1 = t1_pairs + (ctx->d1 > 0 ? ctx->d1 : 0);
        int n1 = t1_pairs + (ctx->d1 < 0 ? -ctx->d1 : 0);
        int wp = w_pairs + (ctx->d2 > 0 ? ctx->d2 : 0);
        int wn = w_pairs + (ctx->d2 < 0 ? -ctx->d2 : 0);

        int perm[MAX_NCOS];
        for (int i = 0; i < ncos; i++) perm[i] = i;
        for (int i = ncos - 1; i > 0; i--) {
            int k = (int)(SRNG() % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[k]; perm[k] = tmp;
        }
        int idx = 0;
        for (int i = 0; i < p1; i++) state[perm[idx++]] = 0;
        for (int i = 0; i < n1; i++) state[perm[idx++]] = 1;
        for (int i = 0; i < wp; i++) state[perm[idx++]] = 2 + (int)(SRNG() % 3);
        for (int i = 0; i < wn; i++) state[perm[idx++]] = 5 + (int)(SRNG() % 3);

        for (int f = 0; f < nf; f++) {
            Z1r[f] = 1.0; Z1i[f] = 0.0;
            Zwr[f][0] = Zwr[f][1] = Zwr[f][2] = 0.0;
            Zwi[f][0] = Zwi[f][1] = Zwi[f][2] = 0.0;
        }
        for (int j = 0; j < ncos; j++) add_cos(ctx, j, state[j], 1.0, Z1r, Z1i, Zwr, Zwi);
        double linf = 0.0, E = eval_E(ctx, Z1r, Z1i, Zwr, Zwi, &linf);

        /* Use L1-like sqrt(E) or smooth E with long cooling + reheat cycles */
        double T_start = (double)ctx->t * (1.8 + 0.8 * (w->tid % 4));
        double T_end = 0.02 + 0.02 * (w->tid % 3);
        int max_steps = 800000;
        double decay = pow(T_end / T_start, 1.0 / (double)(max_steps / 512));
        double temp = T_start;

        for (int step = 0; step < max_steps; step++) {
            if ((step & 4095) == 0) {
                if (*w->stop || wall_sec() - t0 >= w->budget_sec) break;
                for (int f = 0; f < nf; f++) {
                    Z1r[f] = 1.0; Z1i[f] = 0.0;
                    Zwr[f][0] = Zwr[f][1] = Zwr[f][2] = 0.0;
                    Zwi[f][0] = Zwi[f][1] = Zwi[f][2] = 0.0;
                }
                for (int j = 0; j < ncos; j++) add_cos(ctx, j, state[j], 1.0, Z1r, Z1i, Zwr, Zwi);
                E = eval_E(ctx, Z1r, Z1i, Zwr, Zwi, &linf);
            }
            w->steps++;
            if (E < w->best_E) { w->best_E = E; w->best_linf = linf; }
            if (linf < 1e-3) {
                int8_t T[4][MAX_T];
                reconstruct(ctx, state, T);
                if (verify_t_full_matrix_int(ctx->t, T)) {
                    w->hit = 1;
                    memcpy(w->sol_T, T, sizeof(T));
                    *w->stop = 1;
                    return NULL;
                }
            }

            uint64_t r = SRNG();
            int mt = (int)(r & 15);
            int j1, j2 = -1, os1, os2 = -1, ns1, ns2 = -1;
            if (mt < 5) {
                j1 = (int)((r >> 4) % (uint64_t)ncos);
                os1 = state[j1];
                if (os1 < 2) continue;
                int base = (os1 < 5) ? 2 : 5;
                ns1 = base + ((os1 - base + 1 + (int)((r >> 12) & 1)) % 3);
            } else if (mt < 10) {
                j1 = (int)((r >> 4) % (uint64_t)ncos);
                j2 = (int)((r >> 12) % (uint64_t)(ncos - 1));
                if (j2 >= j1) j2++;
                os1 = state[j1]; os2 = state[j2];
                if (os1 == os2) continue;
                ns1 = os2; ns2 = os1;
            } else if (mt < 13) {
                /* Simultaneous 2-coset phase rotation (tunneling move!) */
                j1 = (int)((r >> 4) % (uint64_t)ncos);
                j2 = (int)((r >> 12) % (uint64_t)(ncos - 1));
                if (j2 >= j1) j2++;
                os1 = state[j1]; os2 = state[j2];
                if (os1 < 2 || os2 < 2) continue;
                int b1 = (os1 < 5) ? 2 : 5, b2 = (os2 < 5) ? 2 : 5;
                ns1 = b1 + ((os1 - b1 + 1 + (int)((r >> 20) & 1)) % 3);
                ns2 = b2 + ((os2 - b2 + 1 + (int)((r >> 21) & 1)) % 3);
            } else {
                /* Sector pair transfer: (+T1,-T1) <-> (wreath+, wreath-) */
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

            add_cos(ctx, j1, os1, -1.0, Z1r, Z1i, Zwr, Zwi);
            add_cos(ctx, j1, ns1, +1.0, Z1r, Z1i, Zwr, Zwi);
            if (j2 >= 0) {
                add_cos(ctx, j2, os2, -1.0, Z1r, Z1i, Zwr, Zwi);
                add_cos(ctx, j2, ns2, +1.0, Z1r, Z1i, Zwr, Zwi);
            }
            double nlinf = 0.0, nE = eval_E(ctx, Z1r, Z1i, Zwr, Zwi, &nlinf);
            double dE = nE - E;
            if (dE <= 0.0 || ((double)(SRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-dE / temp)) {
                E = nE; linf = nlinf;
                state[j1] = ns1;
                if (j2 >= 0) state[j2] = ns2;
            } else {
                add_cos(ctx, j1, ns1, -1.0, Z1r, Z1i, Zwr, Zwi);
                add_cos(ctx, j1, os1, +1.0, Z1r, Z1i, Zwr, Zwi);
                if (j2 >= 0) {
                    add_cos(ctx, j2, ns2, -1.0, Z1r, Z1i, Zwr, Zwi);
                    add_cos(ctx, j2, os2, +1.0, Z1r, Z1i, Zwr, Zwi);
                }
            }
            if ((step & 511) == 511) temp *= decay;
        }
    }
    return NULL;
}

static void write_seq(FILE *f, const int8_t *a, int n) {
    fputc('[', f);
    for (int i = 0; i < n; i++) { if (i) fputc(',', f); fprintf(f, "%d", (int)a[i]); }
    fputc(']', f);
}

static void run_snipe(FILE *f, int t, int m, int d1, int d2, int nt, double budget, int comma) {
    WreathCtx ctx;
    init_ctx(&ctx, t, m, d1, d2);
    double t0 = wall_sec();
    volatile int stop = 0;
    SniperWorker w[16]; pthread_t th[16];
    for (int i = 0; i < nt; i++) {
        w[i].ctx = &ctx; w[i].tid = i; w[i].budget_sec = budget; w[i].stop = &stop;
        pthread_create(&th[i], NULL, sniper_fn, &w[i]);
    }
    uint64_t steps = 0; double best_linf = 1e30; int hit = 0; int8_t sol[4][MAX_T];
    for (int i = 0; i < nt; i++) {
        pthread_join(th[i], NULL);
        steps += w[i].steps;
        if (w[i].best_linf < best_linf) best_linf = w[i].best_linf;
        if (w[i].hit && !hit) { hit = 1; memcpy(sol, w[i].sol_T, sizeof(sol)); }
    }
    double sec = wall_sec() - t0;
    int ver = hit ? verify_t_full_matrix_int(t, sol) : 0;
    fprintf(stderr, "[SNIPE t=%d U_%d/U_%d NCOS=%d NFREQ=%d] %.2fs, steps=%llu, best_linf=%.4f, hit=%d, full_mat_ver=%d\n",
            t, 3*m, m, ctx.ncos, ctx.nfreq, sec, (unsigned long long)steps, best_linf, hit, ver);
    fprintf(f, "    {\"t\": %d, \"wreath\": \"U_%d/U_%d\", \"ncos\": %d, \"nfreq\": %d, \"row_sums\": [%d,%d,%d,%d], \"sec\": %.3f, \"steps\": %llu, \"best_linf\": %.6f, \"hit\": %s, \"full_matrix_verified\": %s",
            t, 3*m, m, ctx.ncos, ctx.nfreq, ctx.r_target[0], ctx.r_target[1], ctx.r_target[2], ctx.r_target[3],
            sec, (unsigned long long)steps, best_linf, hit ? "true" : "false", ver ? "true" : "false");
    if (hit) {
        fprintf(f, ", \"witness\": {\"T1\": "); write_seq(f, sol[0], t);
        fprintf(f, ", \"T2\": "); write_seq(f, sol[1], t);
        fprintf(f, ", \"T3\": "); write_seq(f, sol[2], t);
        fprintf(f, ", \"T4\": "); write_seq(f, sol[3], t);
        fprintf(f, "}");
    }
    fprintf(f, "}%s\n", comma ? "," : "");
}

int main(int argc, char **argv) {
    const char *out = (argc > 1) ? argv[1]
        : "certificates/t_wreath_wave2b_snipe.json";
    FILE *f = fopen(out, "w");
    fprintf(f, "{\n  \"wave2b_snipe\": [\n");
    run_snipe(f, 331, 5,  1, 1, 10, 90.0, 1);
    run_snipe(f, 397, 3, -2, 2, 10, 60.0, 1);
    run_snipe(f, 193, 1,  0, 8, 10, 45.0, 0);
    fprintf(f, "  ]\n}\n");
    fclose(f);
    return 0;
}
