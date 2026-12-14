#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

/*
 * Fast C99 pricer for subspaces W subset F_5^n (length n <= 16, dim d <= 6).
 * Minimizes sum_{0 != x in span(B)} cost[wt(x)] using greedy construction +
 * 1-vector basis-swap and single-coordinate mutation hill-climbing over F_5^n.
 */

static inline uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static inline void add_mul_f5(const uint8_t *a, const uint8_t *b, uint8_t coeff, uint8_t *out, int n) {
    for (int i = 0; i < n; i++) {
        uint8_t s = (uint8_t)(a[i] + b[i] * coeff);
        out[i] = (uint8_t)(s % 5);
    }
}

static inline int weight_f5(const uint8_t *a, int n) {
    int w = 0;
    for (int i = 0; i < n; i++) w += (a[i] != 0);
    return w;
}

static inline int eq_f5(const uint8_t *a, const uint8_t *b, int n) {
    return memcmp(a, b, (size_t)n) == 0;
}

static void random_vec_weight(uint8_t *v, int n, int w, uint64_t *rng) {
    memset(v, 0, (size_t)n);
    int idx[20];
    for (int i = 0; i < n; i++) idx[i] = i;
    for (int i = 0; i < w; i++) {
        int j = i + (int)(xorshift64(rng) % (uint64_t)(n - i));
        int tmp = idx[i]; idx[i] = idx[j]; idx[j] = tmp;
        v[idx[i]] = (uint8_t)(1 + (xorshift64(rng) & 3ULL));
    }
}

static double build_span_excl(const uint8_t *basis, int dim, int excl, int n,
                              const double *cost, uint8_t *sub_span, int *out_sz) {
    memset(sub_span, 0, (size_t)n);
    int sz = 1;
    double tot = 0.0;
    for (int r = 0; r < dim; r++) {
        if (r == excl) continue;
        const uint8_t *b = basis + r * n;
        for (int s = 0; s < sz; s++) {
            const uint8_t *u = sub_span + s * n;
            for (int c = 1; c <= 4; c++) {
                uint8_t *dst = sub_span + (c * sz + s) * n;
                add_mul_f5(u, b, (uint8_t)c, dst, n);
                tot += cost[weight_f5(dst, n)];
            }
        }
        sz *= 5;
    }
    *out_sz = sz;
    return tot;
}

double price_f5_subspace(
    int n,
    int dim,
    const double *cost,
    const int *good_weights,
    int n_good,
    int n_trials,
    int n_cand_per_step,
    uint64_t seed,
    uint8_t *out_basis
) {
    if (n <= 0 || n > 16 || dim <= 0 || dim > 6) return 1e300;
    uint64_t rng = seed ? seed : 987654321ULL;

    int max_span = 1;
    for (int i = 0; i < dim; i++) max_span *= 5;

    uint8_t *span = (uint8_t *)malloc((size_t)max_span * (size_t)n);
    uint8_t *sub_span = (uint8_t *)malloc((size_t)(max_span / 5 + 1) * (size_t)n);
    uint8_t *basis = (uint8_t *)malloc((size_t)dim * (size_t)n);
    uint8_t *best_basis = (uint8_t *)malloc((size_t)dim * (size_t)n);
    if (!span || !sub_span || !basis || !best_basis) {
        free(span); free(sub_span); free(basis); free(best_basis);
        return 1e300;
    }

    uint8_t cand[20], best_v[20], tmp[20];
    uint8_t cand_m[5][20];
    double best_total = 1e300;

    for (int trial = 0; trial < n_trials; trial++) {
        memset(span, 0, (size_t)n);
        int cur_sz = 1;
        double cur_total = 0.0;
        int ok = 1;

        for (int step = 0; step < dim; step++) {
            double best_add = 1e300;
            int found = 0;

            for (int c = 0; c < n_cand_per_step; c++) {
                int w;
                if (n_good > 0 && (c % 5 != 4)) {
                    w = good_weights[xorshift64(&rng) % (uint64_t)n_good];
                } else {
                    w = 1 + (int)(xorshift64(&rng) % (uint64_t)n);
                }
                random_vec_weight(cand, n, w, &rng);

                int dup = 0;
                for (int s = 0; s < cur_sz; s++) {
                    if (eq_f5(span + s * n, cand, n)) { dup = 1; break; }
                }
                if (dup) continue;

                for (int k = 1; k <= 4; k++) {
                    for (int i = 0; i < n; i++) cand_m[k][i] = (uint8_t)((cand[i] * k) % 5);
                }

                double add_c = 0.0;
                for (int s = 0; s < cur_sz; s++) {
                    const uint8_t *u = span + s * n;
                    for (int k = 1; k <= 4; k++) {
                        int wt = 0;
                        const uint8_t *cm = cand_m[k];
                        for (int i = 0; i < n; i++) {
                            uint8_t sv = (uint8_t)(u[i] + cm[i]);
                            if (sv >= 5) sv -= 5;
                            wt += (sv != 0);
                        }
                        add_c += cost[wt];
                    }
                    if (add_c >= best_add) break;
                }
                if (add_c < best_add) {
                    best_add = add_c;
                    memcpy(best_v, cand, (size_t)n);
                    found = 1;
                }
            }

            if (!found) { ok = 0; break; }
            memcpy(basis + step * n, best_v, (size_t)n);
            for (int s = 0; s < cur_sz; s++) {
                const uint8_t *u = span + s * n;
                for (int k = 1; k <= 4; k++) {
                    add_mul_f5(u, best_v, (uint8_t)k, span + (k * cur_sz + s) * n, n);
                }
            }
            cur_sz *= 5;
            cur_total += best_add;
        }

        if (!ok) continue;

        /* 1-vector basis-swap + single-coordinate mutation hill-climbing */
        if (dim >= 2 && (cur_total < best_total * 1.15 || trial < 6)) {
            int swap_cands = (n_cand_per_step > 24) ? 24 : n_cand_per_step;
            int max_passes = (dim <= 4) ? 2 : 1;
            for (int pass = 0; pass < max_passes; pass++) {
                int improved = 0;
                for (int r = 0; r < dim; r++) {
                    int sub_sz = 1;
                    double sub_tot = build_span_excl(basis, dim, r, n, cost, sub_span, &sub_sz);
                    double cur_rem = cur_total - sub_tot;
                    double best_rem = cur_rem - 1e-12;
                    int swapped = 0;

                    for (int c = 0; c < swap_cands; c++) {
                        int w;
                        if (n_good > 0 && (c % 4 != 3)) {
                            w = good_weights[xorshift64(&rng) % (uint64_t)n_good];
                        } else {
                            w = 1 + (int)(xorshift64(&rng) % (uint64_t)n);
                        }
                        random_vec_weight(cand, n, w, &rng);
                        int dup = 0;
                        for (int s = 0; s < sub_sz; s++) {
                            if (eq_f5(sub_span + s * n, cand, n)) { dup = 1; break; }
                        }
                        if (dup) continue;

                        for (int k = 1; k <= 4; k++) {
                            for (int i = 0; i < n; i++) cand_m[k][i] = (uint8_t)((cand[i] * k) % 5);
                        }
                        double add_c = 0.0;
                        for (int s = 0; s < sub_sz; s++) {
                            const uint8_t *u = sub_span + s * n;
                            for (int k = 1; k <= 4; k++) {
                                int wt = 0;
                                const uint8_t *cm = cand_m[k];
                                for (int i = 0; i < n; i++) {
                                    uint8_t sv = (uint8_t)(u[i] + cm[i]);
                                    if (sv >= 5) sv -= 5;
                                    wt += (sv != 0);
                                }
                                add_c += cost[wt];
                            }
                            if (add_c >= best_rem) break;
                        }
                        if (add_c < best_rem) {
                            best_rem = add_c;
                            memcpy(best_v, cand, (size_t)n);
                            swapped = 1;
                        }
                    }

                    /* Single-coordinate mutations of basis[r] */
                    const uint8_t *orig = basis + r * n;
                    for (int pos = 0; pos < n; pos++) {
                        for (int dv = 1; dv <= 4; dv++) {
                            memcpy(cand, orig, (size_t)n);
                            cand[pos] = (uint8_t)((cand[pos] + dv) % 5);
                            int dup = 0;
                            for (int s = 0; s < sub_sz; s++) {
                                if (eq_f5(sub_span + s * n, cand, n)) { dup = 1; break; }
                            }
                            if (dup) continue;

                            for (int k = 1; k <= 4; k++) {
                                for (int i = 0; i < n; i++) cand_m[k][i] = (uint8_t)((cand[i] * k) % 5);
                            }
                            double add_c = 0.0;
                            for (int s = 0; s < sub_sz; s++) {
                                const uint8_t *u = sub_span + s * n;
                                for (int k = 1; k <= 4; k++) {
                                    int wt = 0;
                                    const uint8_t *cm = cand_m[k];
                                    for (int i = 0; i < n; i++) {
                                        uint8_t sv = (uint8_t)(u[i] + cm[i]);
                                        if (sv >= 5) sv -= 5;
                                        wt += (sv != 0);
                                    }
                                    add_c += cost[wt];
                                }
                                if (add_c >= best_rem) break;
                            }
                            if (add_c < best_rem) {
                                best_rem = add_c;
                                memcpy(best_v, cand, (size_t)n);
                                swapped = 1;
                            }
                        }
                    }

                    if (swapped) {
                        memcpy(basis + r * n, best_v, (size_t)n);
                        cur_total = sub_tot + best_rem;
                        improved = 1;
                    }
                }
                if (!improved) break;
            }
        }

        if (cur_total < best_total) {
            best_total = cur_total;
            memcpy(best_basis, basis, (size_t)dim * (size_t)n);
        }
    }

    if (best_total < 1e299) {
        memcpy(out_basis, best_basis, (size_t)dim * (size_t)n);
    }

    (void)tmp;
    free(span);
    free(sub_span);
    free(basis);
    free(best_basis);
    return best_total;
}
