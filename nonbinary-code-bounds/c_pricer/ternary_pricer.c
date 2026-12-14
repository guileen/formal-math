#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

/*
 * Upgraded C99 pricer for subspaces W subset F_3^n (length n <= 20, dim d <= 7).
 * Minimizes sum_{0 != x in span(B)} cost[wt(x)] using greedy construction +
 * 1-vector basis-swap local search hill-climbing over F_3^n.
 */

static inline uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static inline void add_f3(const uint8_t *a, const uint8_t *b, uint8_t *out, int n) {
    for (int i = 0; i < n; i++) {
        uint8_t s = a[i] + b[i];
        out[i] = (s >= 3) ? (s - 3) : s;
    }
}

static inline void add2_f3(const uint8_t *a, const uint8_t *b, uint8_t *out, int n) {
    for (int i = 0; i < n; i++) {
        uint8_t s = a[i] + b[i] + b[i];
        out[i] = (s >= 6) ? (s - 6) : ((s >= 3) ? (s - 3) : s);
    }
}

static inline int weight_f3(const uint8_t *a, int n) {
    int w = 0;
    for (int i = 0; i < n; i++) w += (a[i] != 0);
    return w;
}

static inline int eq_f3(const uint8_t *a, const uint8_t *b, int n) {
    return memcmp(a, b, (size_t)n) == 0;
}

static void random_vec_weight(uint8_t *v, int n, int w, uint64_t *rng) {
    memset(v, 0, (size_t)n);
    int idx[24];
    for (int i = 0; i < n; i++) idx[i] = i;
    for (int i = 0; i < w; i++) {
        int j = i + (int)(xorshift64(rng) % (uint64_t)(n - i));
        int tmp = idx[i]; idx[i] = idx[j]; idx[j] = tmp;
        v[idx[i]] = (uint8_t)(1 + (xorshift64(rng) & 1ULL));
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
            uint8_t *p1 = sub_span + (sz + s) * n;
            uint8_t *p2 = sub_span + (2 * sz + s) * n;
            add_f3(u, b, p1, n);
            add2_f3(u, b, p2, n);
            tot += cost[weight_f3(p1, n)] + cost[weight_f3(p2, n)];
        }
        sz *= 3;
    }
    *out_sz = sz;
    return tot;
}

double price_f3_subspace(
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
    if (n <= 0 || n > 20 || dim <= 0 || dim > 7) return 1e300;
    uint64_t rng = seed ? seed : 123456789ULL;

    int max_span = 1;
    for (int i = 0; i < dim; i++) max_span *= 3;

    uint8_t *span = (uint8_t *)malloc((size_t)max_span * (size_t)n);
    uint8_t *sub_span = (uint8_t *)malloc((size_t)(max_span / 3 + 1) * (size_t)n);
    uint8_t *basis = (uint8_t *)malloc((size_t)dim * (size_t)n);
    uint8_t *best_basis = (uint8_t *)malloc((size_t)dim * (size_t)n);
    uint8_t cand[24], best_v[24], tmp1[24], tmp2[24];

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
                    if (eq_f3(span + s * n, cand, n)) { dup = 1; break; }
                }
                if (dup) continue;

                double add_c = 0.0;
                for (int s = 0; s < cur_sz; s++) {
                    const uint8_t *u = span + s * n;
                    add_f3(u, cand, tmp1, n);
                    add2_f3(u, cand, tmp2, n);
                    add_c += cost[weight_f3(tmp1, n)] + cost[weight_f3(tmp2, n)];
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
                add_f3(u, best_v, span + (cur_sz + s) * n, n);
                add2_f3(u, best_v, span + (2 * cur_sz + s) * n, n);
            }
            cur_sz *= 3;
            cur_total += best_add;
        }

        if (!ok) continue;

        /* 1-vector basis-swap hill-climbing refinement (up to 2 passes) */
        if (dim >= 2 && (cur_total < best_total * 1.15 || trial < 8)) {
            int swap_cands = (n_cand_per_step > 30) ? 30 : n_cand_per_step;
            for (int pass = 0; pass < 2; pass++) {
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
                            if (eq_f3(sub_span + s * n, cand, n)) { dup = 1; break; }
                        }
                        if (dup) continue;

                        double add_c = 0.0;
                        for (int s = 0; s < sub_sz; s++) {
                            const uint8_t *u = sub_span + s * n;
                            add_f3(u, cand, tmp1, n);
                            add2_f3(u, cand, tmp2, n);
                            add_c += cost[weight_f3(tmp1, n)] + cost[weight_f3(tmp2, n)];
                            if (add_c >= best_rem) break;
                        }
                        if (add_c < best_rem) {
                            best_rem = add_c;
                            memcpy(best_v, cand, (size_t)n);
                            swapped = 1;
                        }
                    }

                    /* Also try single-coordinate mutations of basis[r] */
                    const uint8_t *orig = basis + r * n;
                    for (int pos = 0; pos < n; pos++) {
                        for (int dv = 1; dv <= 2; dv++) {
                            memcpy(cand, orig, (size_t)n);
                            cand[pos] = (uint8_t)((cand[pos] + dv) % 3);
                            int dup = 0;
                            for (int s = 0; s < sub_sz; s++) {
                                if (eq_f3(sub_span + s * n, cand, n)) { dup = 1; break; }
                            }
                            if (dup) continue;
                            double add_c = 0.0;
                            for (int s = 0; s < sub_sz; s++) {
                                const uint8_t *u = sub_span + s * n;
                                add_f3(u, cand, tmp1, n);
                                add2_f3(u, cand, tmp2, n);
                                add_c += cost[weight_f3(tmp1, n)] + cost[weight_f3(tmp2, n)];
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

    free(span);
    free(sub_span);
    free(basis);
    free(best_basis);
    return best_total;
}
