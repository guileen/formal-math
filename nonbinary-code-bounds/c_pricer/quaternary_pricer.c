#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

/*
 * Fast C99 pricer for additive F_2-subgroups W <= (Z_2^2)^n (n <= 16, F_2-dim m <= 12).
 * Each vector in (Z_2^2)^n is packed in a uint32_t (2 bits per coordinate: 00, 01, 10, 11).
 * Group addition is XOR! Hamming weight is number of nonzero 2-bit pairs.
 */

static inline uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static inline int weight_f4(uint32_t v) {
    uint32_t nz = (v | (v >> 1)) & 0x55555555U;
    return __builtin_popcount(nz);
}

static uint32_t random_vec_weight_f4(int n, int w, uint64_t *rng) {
    int idx[16];
    for (int i = 0; i < n; i++) idx[i] = i;
    uint32_t v = 0;
    for (int i = 0; i < w; i++) {
        int j = i + (int)(xorshift64(rng) % (uint64_t)(n - i));
        int tmp = idx[i]; idx[i] = idx[j]; idx[j] = tmp;
        uint32_t sym = (uint32_t)(1 + (xorshift64(rng) % 3ULL));
        v |= (sym << (2 * idx[i]));
    }
    return v;
}

static double build_span_excl_f4(const uint32_t *basis, int dim, int excl,
                                 const double *cost, uint32_t *sub_span, int *out_sz) {
    sub_span[0] = 0;
    int sz = 1;
    double tot = 0.0;
    for (int r = 0; r < dim; r++) {
        if (r == excl) continue;
        uint32_t b = basis[r];
        for (int s = 0; s < sz; s++) {
            uint32_t u = sub_span[s] ^ b;
            sub_span[sz + s] = u;
            tot += cost[weight_f4(u)];
        }
        sz <<= 1;
    }
    *out_sz = sz;
    return tot;
}

double price_f4_subgroup(
    int n,
    int dim_f2,
    const double *cost,
    const int *good_weights,
    int n_good,
    int n_trials,
    int n_cand_per_step,
    uint64_t seed,
    uint32_t *out_basis
) {
    if (n <= 0 || n > 16 || dim_f2 <= 0 || dim_f2 > 12) return 1e300;
    uint64_t rng = seed ? seed : 987654321ULL;

    int max_span = 1 << dim_f2;
    uint32_t *span = (uint32_t *)malloc((size_t)max_span * sizeof(uint32_t));
    uint32_t *sub_span = (uint32_t *)malloc((size_t)(max_span >> 1 | 1) * sizeof(uint32_t));
    uint32_t basis[16], best_basis[16];

    double best_total = 1e300;

    for (int trial = 0; trial < n_trials; trial++) {
        span[0] = 0;
        int cur_sz = 1;
        double cur_total = 0.0;
        int ok = 1;

        for (int step = 0; step < dim_f2; step++) {
            double best_add = 1e300;
            uint32_t best_v = 0;
            int found = 0;

            for (int c = 0; c < n_cand_per_step; c++) {
                int w;
                if (n_good > 0 && (c % 5 != 4)) {
                    w = good_weights[xorshift64(&rng) % (uint64_t)n_good];
                } else {
                    w = 1 + (int)(xorshift64(&rng) % (uint64_t)n);
                }
                uint32_t cand = random_vec_weight_f4(n, w, &rng);
                int dup = 0;
                for (int s = 0; s < cur_sz; s++) {
                    if (span[s] == cand) { dup = 1; break; }
                }
                if (dup) continue;

                double add_c = 0.0;
                for (int s = 0; s < cur_sz; s++) {
                    add_c += cost[weight_f4(span[s] ^ cand)];
                    if (add_c >= best_add) break;
                }
                if (add_c < best_add) {
                    best_add = add_c;
                    best_v = cand;
                    found = 1;
                }
            }

            if (!found) { ok = 0; break; }
            basis[step] = best_v;
            for (int s = 0; s < cur_sz; s++) {
                span[cur_sz + s] = span[s] ^ best_v;
            }
            cur_sz <<= 1;
            cur_total += best_add;
        }

        if (!ok) continue;

        /* 1-vector basis-swap + single-coordinate mutation hill-climbing */
        if (dim_f2 >= 2 && (cur_total < best_total * 1.15 || trial < 8)) {
            int swap_cands = (n_cand_per_step > 24) ? 24 : n_cand_per_step;
            for (int pass = 0; pass < 2; pass++) {
                int improved = 0;
                for (int r = 0; r < dim_f2; r++) {
                    int sub_sz = 1;
                    double sub_tot = build_span_excl_f4(basis, dim_f2, r, cost, sub_span, &sub_sz);
                    double best_rem = (cur_total - sub_tot) - 1e-12;
                    uint32_t best_v = basis[r];
                    int swapped = 0;

                    for (int c = 0; c < swap_cands; c++) {
                        int w = (n_good > 0 && (c % 4 != 3))
                                ? good_weights[xorshift64(&rng) % (uint64_t)n_good]
                                : (1 + (int)(xorshift64(&rng) % (uint64_t)n));
                        uint32_t cand = random_vec_weight_f4(n, w, &rng);
                        int dup = 0;
                        for (int s = 0; s < sub_sz; s++) {
                            if (sub_span[s] == cand) { dup = 1; break; }
                        }
                        if (dup) continue;
                        double add_c = 0.0;
                        for (int s = 0; s < sub_sz; s++) {
                            add_c += cost[weight_f4(sub_span[s] ^ cand)];
                            if (add_c >= best_rem) break;
                        }
                        if (add_c < best_rem) {
                            best_rem = add_c;
                            best_v = cand;
                            swapped = 1;
                        }
                    }

                    uint32_t orig = basis[r];
                    for (int pos = 0; pos < n; pos++) {
                        for (uint32_t dv = 1; dv <= 3; dv++) {
                            uint32_t cand = orig ^ (dv << (2 * pos));
                            int dup = 0;
                            for (int s = 0; s < sub_sz; s++) {
                                if (sub_span[s] == cand) { dup = 1; break; }
                            }
                            if (dup) continue;
                            double add_c = 0.0;
                            for (int s = 0; s < sub_sz; s++) {
                                add_c += cost[weight_f4(sub_span[s] ^ cand)];
                                if (add_c >= best_rem) break;
                            }
                            if (add_c < best_rem) {
                                best_rem = add_c;
                                best_v = cand;
                                swapped = 1;
                            }
                        }
                    }

                    if (swapped) {
                        basis[r] = best_v;
                        cur_total = sub_tot + best_rem;
                        improved = 1;
                    }
                }
                if (!improved) break;
            }
        }

        if (cur_total < best_total) {
            best_total = cur_total;
            memcpy(best_basis, basis, (size_t)dim_f2 * sizeof(uint32_t));
        }
    }

    if (best_total < 1e299) {
        memcpy(out_basis, best_basis, (size_t)dim_f2 * sizeof(uint32_t));
    }

    free(span);
    free(sub_span);
    return best_total;
}
