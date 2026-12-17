/*
 * Conway 99-Graph srg(99, 14, 1, 2) Involution Solver (v6_warp_persistent)
 * Order-2 automorphism sector (f = 1, m = 49, e_int = 7), 42x42 coupled (S, D_out) system.
 *
 * Architecture:
 *   Pillar A: Single 14.20 MiB rank-sorted MasterTable_C (930,336 rows) + MasterTable_B
 *             pullback via g_iso[k][pk] and per-R_0 hoisted row-pool bucketing.
 *   Pillar B: Zero-DFS Dual-pk 40-orbit P-graph matching filter (Degree-0, Degree-1,
 *             Twin-2 Hall, Odd-Component parity) + Bridge-First {m_plus, m_minus} abort.
 *   Pillar C: 1 Warp (32 lanes) = 1 Pair zero-syncthreads persistent megakernel with
 *             register-bitset (uint64_t) Depth 1..9 MRV + AC-3 DFS and lossless spill fallback.
 *   Pillar D: Hardness-Sorted R_0 orbit permutation (easiest -> hardest) and 64 Equal-Work Shards.
 *
 * Multi-arch clean compile (0 warnings on sm_80, sm_89, sm_120):
 *   nvcc -O3 -arch=sm_120 --fmad=false --prec-div=true --prec-sqrt=true \
 *        -Xcompiler "-Wall -Wextra -pthread" c99_p2_k22_v6_warp_persistent.cu -o c99_p2_k22_v6
 */

#include <cuda_runtime.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CUDA_CHECK(call) do { \
    cudaError_t _e = (call); \
    if (_e != cudaSuccess) { \
        fprintf(stderr, "CUDA FATAL %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(_e)); \
        exit(99); \
    } \
} while (0)

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* =========================== Host & Constant Mathematical Tables =========================== */

static int g_r[42], g_s[42], g_eps[42];
static int g_pair_to_idx[7][7][2];
static int g_edge_idx[7][7];
static int g_B_sym[7][42];
static int g_B_anti[7][42];
static int g_target_M[42][42];
static int g_target_D[42][42];
static uint8_t g_pair_type[42][42]; /* 0=same, 1=TypeA(k^1), 2=TypeB(share 1), 3=TypeC(disjoint) */
static uint32_t g_f16_masks[105];
static int g_n_f16 = 0;

__constant__ uint32_t d_f16_masks[105];
__constant__ uint8_t d_g_r[42];
__constant__ uint8_t d_g_s[42];
__constant__ uint8_t d_g_eps[42];
__constant__ int8_t d_g_target_M[42][42];
__constant__ int8_t d_g_target_D[42][42];
__constant__ uint8_t d_g_pair_type[42][42];
__constant__ uint64_t d_disjoint_mask[42];
__constant__ uint64_t d_non_typeA_mask[42];

static void init_tables(void) {
    memset(g_B_sym, 0, sizeof(g_B_sym));
    memset(g_B_anti, 0, sizeof(g_B_anti));
    memset(g_edge_idx, -1, sizeof(g_edge_idx));
    int idx = 0, eidx = 0;
    for (int r = 0; r < 7; r++) {
        for (int s = r + 1; s < 7; s++) {
            g_edge_idx[r][s] = eidx; g_edge_idx[s][r] = eidx; eidx++;
            for (int e = 0; e < 2; e++) {
                g_r[idx] = r; g_s[idx] = s; g_eps[idx] = e;
                g_pair_to_idx[r][s][e] = idx; g_pair_to_idx[s][r][e] = idx;
                g_B_sym[r][idx] = 1; g_B_sym[s][idx] = 1;
                g_B_anti[r][idx] = 1; g_B_anti[s][idx] = (e == 0) ? 1 : -1;
                idx++;
            }
        }
    }
    uint8_t hr[42], hs[42], he[42];
    int8_t htm[42][42], htd[42][42];
    uint64_t h_disj[42], h_nonA[42];
    for (int i = 0; i < 42; i++) {
        hr[i] = (uint8_t)g_r[i]; hs[i] = (uint8_t)g_s[i]; he[i] = (uint8_t)g_eps[i];
        h_disj[i] = 0ULL;
        h_nonA[i] = 0ULL;
        for (int j = 0; j < 42; j++) {
            int bs = 0, ba = 0;
            for (int t = 0; t < 7; t++) {
                bs += g_B_sym[t][i] * g_B_sym[t][j];
                ba += g_B_anti[t][i] * g_B_anti[t][j];
            }
            g_target_M[i][j] = (i == j ? 12 : 0) + 4 - bs;
            g_target_D[i][j] = (i == j ? 12 : 0) - ba;
            htm[i][j] = (int8_t)g_target_M[i][j];
            htd[i][j] = (int8_t)g_target_D[i][j];
            if (i == j) g_pair_type[i][j] = 0;
            else if (j == (i ^ 1)) g_pair_type[i][j] = 1;
            else if (bs == 1) g_pair_type[i][j] = 2;
            else g_pair_type[i][j] = 3;
            if (g_pair_type[i][j] == 3) h_disj[i] |= (1ULL << j);
            if (i != j && g_pair_type[i][j] != 1) h_nonA[i] |= (1ULL << j);
        }
    }
    g_n_f16 = 0;
    uint32_t all21 = (1U << 21) - 1U;
    for (int v0 = 0; v0 < 7; v0++) {
        for (int v1 = 0; v1 < 7; v1++) {
            if (v1 == v0) continue;
            for (int v2 = v1 + 1; v2 < 7; v2++) {
                if (v2 == v0) continue;
                uint32_t comp = (1U << g_edge_idx[v1][v2]);
                for (int u = 0; u < 7; u++)
                    if (u != v0 && u != v1 && u != v2) comp |= (1U << g_edge_idx[v0][u]);
                g_f16_masks[g_n_f16++] = all21 ^ comp;
            }
        }
    }
    CUDA_CHECK(cudaMemcpyToSymbol(d_f16_masks, g_f16_masks, sizeof(g_f16_masks)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_g_r, hr, sizeof(hr)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_g_s, hs, sizeof(hs)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_g_eps, he, sizeof(he)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_g_target_M, htm, sizeof(htm)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_g_target_D, htd, sizeof(htd)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_g_pair_type, g_pair_type, sizeof(g_pair_type)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_disjoint_mask, h_disj, sizeof(h_disj)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_non_typeA_mask, h_nonA, sizeof(h_nonA)));
}

static inline int forb16_violated_host(uint32_t typeA_mask) {
    int pc = __builtin_popcount(typeA_mask);
    if (pc > 18) return 1;
    if (pc < 16) return 0;
    for (int i = 0; i < g_n_f16; i++)
        if ((typeA_mask & g_f16_masks[i]) == g_f16_masks[i]) return 1;
    return 0;
}

static int verify_forb16_and_pos_control(void) {
    int adj[9][9] = {{0}};
    for (int u = 0; u < 9; u++)
        for (int v = 0; v < 9; v++)
            if (u != v && (u / 3 == v / 3 || u % 3 == v % 3)) adj[u][v] = 1;
    const int orb[3][2] = {{1, 3}, {2, 6}, {5, 7}};
    int D[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            D[i][j] = adj[orb[i][0]][orb[j][0]] - adj[orb[i][0]][orb[j][1]];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            int d2 = 0;
            for (int k = 0; k < 3; k++) d2 += D[i][k] * D[k][j];
            if (d2 + D[i][j] != (i == j ? 2 : 0)) return 0;
        }
    if (g_n_f16 != 105) return 0;
    for (int i = 0; i < 105; i++) {
        if (__builtin_popcount(g_f16_masks[i]) != 16) return 0;
        for (int j = i + 1; j < 105; j++) if (g_f16_masks[i] == g_f16_masks[j]) return 0;
    }
    uint32_t all21 = (1U << 21) - 1U;
    if (!forb16_violated_host(all21)) return 0;
    for (int a = 0; a < 21; a++) {
        if (!forb16_violated_host(all21 ^ (1U << a))) return 0;
        for (int b = a + 1; b < 21; b++)
            if (!forb16_violated_host(all21 ^ (1U << a) ^ (1U << b))) return 0;
    }
    return 1;
}

/* =========================== Host Row & Symmetry Primitives =========================== */

typedef struct { uint64_t pos, neg; } TernRow;
typedef struct { TernRow *data; int len, cap; } RowList;

static void rl_push(RowList *rl, uint64_t pos, uint64_t neg) {
    if (rl->len >= rl->cap) {
        rl->cap = rl->cap ? rl->cap * 2 : 4096;
        rl->data = (TernRow *)realloc(rl->data, (size_t)rl->cap * sizeof(TernRow));
    }
    rl->data[rl->len].pos = pos; rl->data[rl->len].neg = neg; rl->len++;
}

typedef struct { uint8_t img[42], sgn[42]; } SymOp;

static void build_sym_op(const int perm[7], int flip_mask, SymOp *op) {
    for (int k = 0; k < 42; k++) {
        int r = g_r[k], s = g_s[k], e = g_eps[k], rp = perm[r], sp = perm[s];
        int fr = (flip_mask >> r) & 1, fs = ((flip_mask >> s) & 1) ^ e;
        int nr, ns, ne, sg;
        if (rp < sp) { nr = rp; ns = sp; if (fr == 0) { ne = fs; sg = 0; } else { ne = fs ^ 1; sg = 1; } }
        else { nr = sp; ns = rp; if (fs == 0) { ne = fr; sg = 0; } else { ne = fr ^ 1; sg = 1; } }
        op->img[k] = (uint8_t)g_pair_to_idx[nr][ns][ne]; op->sgn[k] = (uint8_t)sg;
    }
}

static SymOp invert_sym_op(const SymOp *op) {
    SymOp inv;
    for (int c = 0; c < 42; c++) {
        inv.img[op->img[c]] = (uint8_t)c;
        inv.sgn[op->img[c]] = op->sgn[c];
    }
    return inv;
}

static SymOp make_swap_op(int p0) {
    SymOp op;
    int perm[7] = {0, 1, 2, 3, 4, 5, 6};
    if (p0 == 1) build_sym_op(perm, 2, &op);
    else if (p0 == g_pair_to_idx[0][2][0]) { perm[1] = 2; perm[2] = 1; build_sym_op(perm, 0, &op); }
    else { perm[0] = 2; perm[2] = 0; perm[1] = 3; perm[3] = 1; build_sym_op(perm, 0, &op); }
    return op;
}

static int cmp_row(TernRow a, TernRow b) {
    if (a.pos != b.pos) return (a.pos < b.pos) ? -1 : 1;
    if (a.neg != b.neg) return (a.neg < b.neg) ? -1 : 1;
    return 0;
}
static int qsort_cmp_row(const void *pa, const void *pb) {
    return cmp_row(*(const TernRow *)pa, *(const TernRow *)pb);
}

static TernRow apply_sym_row(TernRow row, const SymOp *op, int base_orbit) {
    uint64_t np = 0, nn = 0, p = row.pos, n = row.neg;
    int base_sgn = op->sgn[base_orbit];
    while (p) {
        int k = __builtin_ctzll(p); p &= p - 1;
        if ((op->sgn[k] ^ base_sgn) == 0) np |= (1ULL << op->img[k]); else nn |= (1ULL << op->img[k]);
    }
    while (n) {
        int k = __builtin_ctzll(n); n &= n - 1;
        if ((op->sgn[k] ^ base_sgn) == 0) nn |= (1ULL << op->img[k]); else np |= (1ULL << op->img[k]);
    }
    TernRow res = {np, nn}; return res;
}

static void gen_row_for_orbit_dfs(
    int row_idx, int col, int used, int p0,
    int need_deg[7], int bal[7], int rem_deg[7],
    uint64_t pos, uint64_t neg, RowList *out
) {
    if (used == 10) {
        for (int t = 0; t < 7; t++) if (need_deg[t] != 0 || bal[t] != 0) return;
        rl_push(out, pos, neg); return;
    }
    if (col >= 42 || 42 - col < 10 - used) return;
    for (int t = 0; t < 7; t++) {
        int a = bal[t] < 0 ? -bal[t] : bal[t];
        if (a > need_deg[t] || need_deg[t] > rem_deg[t]) return;
    }
    int r = g_r[col], s = g_s[col], bs = (g_eps[col] == 0) ? 1 : -1;
    rem_deg[r]--; rem_deg[s]--;
    gen_row_for_orbit_dfs(row_idx, col + 1, used, p0, need_deg, bal, rem_deg, pos, neg, out);
    if (col != row_idx && col != p0 && need_deg[r] > 0 && need_deg[s] > 0) {
        need_deg[r]--; need_deg[s]--;
        bal[r] += 1; bal[s] += bs;
        gen_row_for_orbit_dfs(row_idx, col + 1, used + 1, p0, need_deg, bal, rem_deg, pos | (1ULL << col), neg, out);
        bal[r] -= 2; bal[s] -= 2 * bs;
        gen_row_for_orbit_dfs(row_idx, col + 1, used + 1, p0, need_deg, bal, rem_deg, pos, neg | (1ULL << col), out);
        bal[r] += 1; bal[s] += bs;
        need_deg[r]++; need_deg[s]++;
    }
    rem_deg[r]++; rem_deg[s]++;
}

static void gen_stab_rec(int idx, int cur[7], int used, int p0, SymOp **ops, int *nops, int *cap) {
    if (idx == 7) {
        for (int fm = 0; fm < 128; fm++) {
            if (((fm >> 0) & 1) != ((fm >> 1) & 1)) continue;
            SymOp op; build_sym_op(cur, fm, &op);
            if (op.img[0] == 0 && op.img[p0] == (uint8_t)p0) {
                if (*nops >= *cap) { *cap = *cap ? (*cap) * 2 : 512; *ops = (SymOp *)realloc(*ops, (size_t)(*cap) * sizeof(SymOp)); }
                (*ops)[(*nops)++] = op;
            }
        }
        return;
    }
    for (int v = 0; v < 7; v++) {
        if ((used >> v) & 1) continue;
        if (idx < 2 && v >= 2) continue;
        if (idx >= 2 && v < 2) continue;
        cur[idx] = v; gen_stab_rec(idx + 1, cur, used | (1 << v), p0, ops, nops, cap);
    }
}

typedef struct { TernRow *rows; int count, stab_order, raw_count; SymOp *ops; } CanonResult;

/* =========================== Pillar 2A: Rank-Sorted MasterTables (Type C & Type B) =========================== */

typedef struct {
    int p0;
    CanonResult canon;        /* canonical rows in ORIGINAL lex order [0..count-1] */
    int *perm_to_orig;        /* rank -> orig_oid (identity or hardness-sorted pi_hard) */
    int *orig_to_rank;        /* orig_oid -> rank */
    int *h_rank_off;          /* [count+1], prefix offsets into sorted Master */
    uint64_t *h_master_pos;   /* [n_raw] sorted ascending by rank */
    uint64_t *h_master_neg;   /* [n_raw] sorted ascending by rank */
    uint64_t *h_rp0_pos;      /* [n_raw] swapped rows sorted ascending by rank */
    uint64_t *h_rp0_neg;      /* [n_raw] swapped rows sorted ascending by rank */
    int n_raw;

    SymOp map_to_0p[42][42];
    SymOp inv_map[42][42];

    /* GPU copies */
    uint64_t *d_master_pos, *d_master_neg;
    uint64_t *d_rp0_pos, *d_rp0_neg;
    uint8_t *d_map_img, *d_map_sgn; /* [42*42*42] */
    uint8_t *d_inv_img, *d_inv_sgn; /* [42*42*42] */
} MasterTable;

static void build_iso_maps_typeC(SymOp map_to[42][42], SymOp inv_map[42][42]) {
    memset(map_to, 0, sizeof(SymOp) * 42 * 42);
    memset(inv_map, 0, sizeof(SymOp) * 42 * 42);
    int pC = g_pair_to_idx[2][3][0];
    int cnt = 0;
    for (int k = 0; k < 42; k++) {
        for (int pk = 0; pk < 42; pk++) {
            if (g_pair_type[k][pk] != 3) continue;
            int perm[7] = {-1, -1, -1, -1, -1, -1, -1};
            perm[g_r[k]] = 0; perm[g_s[k]] = 1; perm[g_r[pk]] = 2; perm[g_s[pk]] = 3;
            int nxt = 4;
            for (int v = 0; v < 7; v++) if (perm[v] == -1) perm[v] = nxt++;
            int fm = 0;
            if (g_eps[k] == 1) fm |= (1 << g_s[k]);
            if (g_eps[pk] == 1) fm |= (1 << g_s[pk]);
            build_sym_op(perm, fm, &map_to[k][pk]);
            inv_map[k][pk] = invert_sym_op(&map_to[k][pk]);
            if (map_to[k][pk].img[k] != 0 || map_to[k][pk].img[pk] != (uint8_t)pC) {
                fprintf(stderr, "FATAL: Type-C iso map failed for (%d,%d)\n", k, pk);
                exit(91);
            }
            cnt++;
        }
    }
    if (cnt != 840) { fprintf(stderr, "FATAL: Type-C iso count %d != 840\n", cnt); exit(91); }
}

static void build_iso_maps_typeB(SymOp map_to[42][42], SymOp inv_map[42][42]) {
    memset(map_to, 0, sizeof(SymOp) * 42 * 42);
    memset(inv_map, 0, sizeof(SymOp) * 42 * 42);
    int pB = g_pair_to_idx[0][2][0];
    int cnt = 0;
    for (int k = 0; k < 42; k++) {
        for (int pk = 0; pk < 42; pk++) {
            if (g_pair_type[k][pk] != 2) continue;
            int rk = g_r[k], sk = g_s[k], rp = g_r[pk], sp = g_s[pk];
            int v_sh = -1, v_k = -1, v_p = -1;
            if (rk == rp) { v_sh = rk; v_k = sk; v_p = sp; }
            else if (rk == sp) { v_sh = rk; v_k = sk; v_p = rp; }
            else if (sk == rp) { v_sh = sk; v_k = rk; v_p = sp; }
            else { v_sh = sk; v_k = rk; v_p = rp; }
            int perm[7] = {-1, -1, -1, -1, -1, -1, -1};
            perm[v_sh] = 0; perm[v_k] = 1; perm[v_p] = 2;
            int nxt = 3;
            for (int v = 0; v < 7; v++) if (perm[v] == -1) perm[v] = nxt++;
            int fm = 0;
            if (g_eps[k] == 1) fm |= (1 << v_k);
            if (g_eps[pk] == 1) fm |= (1 << v_p);
            build_sym_op(perm, fm, &map_to[k][pk]);
            inv_map[k][pk] = invert_sym_op(&map_to[k][pk]);
            if (map_to[k][pk].img[k] != 0 || map_to[k][pk].img[pk] != (uint8_t)pB) {
                fprintf(stderr, "FATAL: Type-B iso map failed for (%d,%d)\n", k, pk);
                exit(91);
            }
            cnt++;
        }
    }
    if (cnt != 840) { fprintf(stderr, "FATAL: Type-B iso count %d != 840\n", cnt); exit(91); }
}

static void verify_iso_bijection(const SymOp map_to[42][42], const SymOp inv_map[42][42], uint8_t req_type) {
    TernRow sample = { (1ULL << 5) | (1ULL << 17) | (1ULL << 31), (1ULL << 9) | (1ULL << 28) };
    for (int k = 0; k < 42; k++) {
        for (int pk = 0; pk < 42; pk++) {
            if (g_pair_type[k][pk] != req_type) continue;
            TernRow fwd = apply_sym_row(sample, &inv_map[k][pk], 0);
            TernRow bck = apply_sym_row(fwd, &map_to[k][pk], k);
            if (bck.pos != sample.pos || bck.neg != sample.neg) {
                fprintf(stderr, "FATAL: iso bijection check failed (%d,%d)\n", k, pk);
                exit(91);
            }
        }
    }
}

static void build_iso_maps_typeA(SymOp map_to[42][42], SymOp inv_map[42][42]) {
    memset(map_to, 0, sizeof(SymOp) * 42 * 42);
    memset(inv_map, 0, sizeof(SymOp) * 42 * 42);
    int cnt = 0;
    for (int k = 0; k < 42; k++) {
        int pk = k ^ 1;
        int perm[7] = {-1, -1, -1, -1, -1, -1, -1};
        perm[g_r[k]] = 0; perm[g_s[k]] = 1;
        int nxt = 2;
        for (int v = 0; v < 7; v++) if (perm[v] == -1) perm[v] = nxt++;
        int fm = (g_eps[k] == 1) ? (1 << g_s[k]) : 0;
        build_sym_op(perm, fm, &map_to[k][pk]);
        inv_map[k][pk] = invert_sym_op(&map_to[k][pk]);
        if (map_to[k][pk].img[k] != 0 || map_to[k][pk].img[pk] != 1) {
            fprintf(stderr, "FATAL: Type-A iso map failed for (%d,%d)\n", k, pk);
            exit(91);
        }
        cnt++;
    }
    if (cnt != 42) { fprintf(stderr, "FATAL: Type-A iso count %d != 42\n", cnt); exit(91); }
}

static void init_master_table(MasterTable *mt, int p0, const int *custom_perm_to_orig) {
    memset(mt, 0, sizeof(*mt));
    mt->p0 = p0;
    int mtype = (p0 == 1) ? 0 : ((p0 == g_pair_to_idx[0][2][0]) ? 1 : 2);
    if (mtype == 2) {
        build_iso_maps_typeC(mt->map_to_0p, mt->inv_map);
        verify_iso_bijection(mt->map_to_0p, mt->inv_map, 3);
    } else if (mtype == 1) {
        build_iso_maps_typeB(mt->map_to_0p, mt->inv_map);
        verify_iso_bijection(mt->map_to_0p, mt->inv_map, 2);
    } else {
        build_iso_maps_typeA(mt->map_to_0p, mt->inv_map);
        verify_iso_bijection(mt->map_to_0p, mt->inv_map, 1);
    }

    int need[7] = {2, 2, 4, 4, 4, 4, 4};
    need[g_r[p0]] -= 2; need[g_s[p0]] -= 2;
    int bal[7] = {0}, rem[7] = {0};
    for (int k = 0; k < 42; k++) { rem[g_r[k]]++; rem[g_s[k]]++; }
    RowList raw = {NULL, 0, 0};
    gen_row_for_orbit_dfs(0, 0, 0, p0, need, bal, rem, 0ULL, 0ULL, &raw);
    SymOp *ops = NULL; int nops = 0, cap = 0, cur[7];
    gen_stab_rec(0, cur, 0, p0, &ops, &nops, &cap);

    TernRow *mins = (TernRow *)malloc((size_t)raw.len * sizeof(TernRow));
    for (int i = 0; i < raw.len; i++) {
        TernRow best = raw.data[i];
        for (int g = 0; g < nops; g++) {
            TernRow img = apply_sym_row(raw.data[i], &ops[g], 0);
            if (cmp_row(img, best) < 0) best = img;
        }
        mins[i] = best;
    }
    TernRow *sorted = (TernRow *)malloc((size_t)raw.len * sizeof(TernRow));
    memcpy(sorted, mins, (size_t)raw.len * sizeof(TernRow));
    qsort(sorted, (size_t)raw.len, sizeof(TernRow), qsort_cmp_row);
    int uniq = 0;
    for (int i = 0; i < raw.len; i++)
        if (i == 0 || cmp_row(sorted[i], sorted[i - 1]) != 0) sorted[uniq++] = sorted[i];

    mt->canon.rows = sorted;
    mt->canon.count = uniq;
    mt->canon.stab_order = nops;
    mt->canon.raw_count = raw.len;
    mt->canon.ops = ops;
    mt->n_raw = raw.len;

    mt->perm_to_orig = (int *)malloc((size_t)uniq * sizeof(int));
    mt->orig_to_rank = (int *)malloc((size_t)uniq * sizeof(int));
    if (custom_perm_to_orig) {
        uint8_t *seen = (uint8_t *)calloc((size_t)uniq, 1);
        for (int r = 0; r < uniq; r++) {
            int oi = custom_perm_to_orig[r];
            if (oi < 0 || oi >= uniq || seen[oi]) {
                fprintf(stderr, "FATAL: invalid custom permutation at r=%d -> oi=%d\n", r, oi);
                exit(90);
            }
            seen[oi] = 1;
            mt->perm_to_orig[r] = oi;
            mt->orig_to_rank[oi] = r;
        }
        free(seen);
    } else {
        for (int r = 0; r < uniq; r++) { mt->perm_to_orig[r] = r; mt->orig_to_rank[r] = r; }
    }

    int *row_rank = (int *)malloc((size_t)raw.len * sizeof(int));
    int *rcnt = (int *)calloc((size_t)uniq, sizeof(int));
    for (int i = 0; i < raw.len; i++) {
        int lo = 0, hi = uniq - 1, orig_id = -1;
        while (lo <= hi) {
            int mid = (lo + hi) >> 1;
            int c = cmp_row(sorted[mid], mins[i]);
            if (c == 0) { orig_id = mid; break; }
            if (c < 0) lo = mid + 1; else hi = mid - 1;
        }
        int rk = mt->orig_to_rank[orig_id];
        row_rank[i] = rk;
        rcnt[rk]++;
    }

    mt->h_rank_off = (int *)malloc((size_t)(uniq + 1) * sizeof(int));
    int acc = 0;
    for (int r = 0; r < uniq; r++) { mt->h_rank_off[r] = acc; acc += rcnt[r]; }
    mt->h_rank_off[uniq] = acc;

    int *wcur = (int *)malloc((size_t)uniq * sizeof(int));
    memcpy(wcur, mt->h_rank_off, (size_t)uniq * sizeof(int));

    mt->h_master_pos = (uint64_t *)malloc((size_t)raw.len * sizeof(uint64_t));
    mt->h_master_neg = (uint64_t *)malloc((size_t)raw.len * sizeof(uint64_t));
    mt->h_rp0_pos = (uint64_t *)malloc((size_t)raw.len * sizeof(uint64_t));
    mt->h_rp0_neg = (uint64_t *)malloc((size_t)raw.len * sizeof(uint64_t));

    SymOp sw = make_swap_op(p0);
    for (int i = 0; i < raw.len; i++) {
        int dst = wcur[row_rank[i]]++;
        mt->h_master_pos[dst] = raw.data[i].pos;
        mt->h_master_neg[dst] = raw.data[i].neg;
        TernRow sr = apply_sym_row(raw.data[i], &sw, 0);
        mt->h_rp0_pos[dst] = sr.pos;
        mt->h_rp0_neg[dst] = sr.neg;
    }
    free(wcur); free(rcnt); free(row_rank); free(mins); free(raw.data);

    uint8_t *h_mimg = (uint8_t *)calloc(42 * 42 * 42, 1);
    uint8_t *h_msgn = (uint8_t *)calloc(42 * 42 * 42, 1);
    uint8_t *h_iimg = (uint8_t *)calloc(42 * 42 * 42, 1);
    uint8_t *h_isgn = (uint8_t *)calloc(42 * 42 * 42, 1);
    uint8_t req_t = (mtype == 2) ? 3 : ((mtype == 1) ? 2 : 1);
    for (int k = 0; k < 42; k++) {
        for (int pk = 0; pk < 42; pk++) {
            if (g_pair_type[k][pk] != req_t) continue;
            int base = (k * 42 + pk) * 42;
            memcpy(h_mimg + base, mt->map_to_0p[k][pk].img, 42);
            memcpy(h_msgn + base, mt->map_to_0p[k][pk].sgn, 42);
            memcpy(h_iimg + base, mt->inv_map[k][pk].img, 42);
            memcpy(h_isgn + base, mt->inv_map[k][pk].sgn, 42);
        }
    }

    CUDA_CHECK(cudaMalloc(&mt->d_master_pos, (size_t)mt->n_raw * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&mt->d_master_neg, (size_t)mt->n_raw * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&mt->d_rp0_pos, (size_t)mt->n_raw * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&mt->d_rp0_neg, (size_t)mt->n_raw * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&mt->d_map_img, 42 * 42 * 42));
    CUDA_CHECK(cudaMalloc(&mt->d_map_sgn, 42 * 42 * 42));
    CUDA_CHECK(cudaMalloc(&mt->d_inv_img, 42 * 42 * 42));
    CUDA_CHECK(cudaMalloc(&mt->d_inv_sgn, 42 * 42 * 42));

    CUDA_CHECK(cudaMemcpy(mt->d_master_pos, mt->h_master_pos, (size_t)mt->n_raw * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_master_neg, mt->h_master_neg, (size_t)mt->n_raw * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_rp0_pos, mt->h_rp0_pos, (size_t)mt->n_raw * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_rp0_neg, mt->h_rp0_neg, (size_t)mt->n_raw * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_map_img, h_mimg, 42 * 42 * 42, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_map_sgn, h_msgn, 42 * 42 * 42, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_inv_img, h_iimg, 42 * 42 * 42, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(mt->d_inv_sgn, h_isgn, 42 * 42 * 42, cudaMemcpyHostToDevice));
    free(h_mimg); free(h_msgn); free(h_iimg); free(h_isgn);
}

static void free_master_table(MasterTable *mt) {
    free(mt->canon.rows); free(mt->canon.ops);
    free(mt->perm_to_orig); free(mt->orig_to_rank); free(mt->h_rank_off);
    free(mt->h_master_pos); free(mt->h_master_neg);
    free(mt->h_rp0_pos); free(mt->h_rp0_neg);
    cudaFree(mt->d_master_pos); cudaFree(mt->d_master_neg);
    cudaFree(mt->d_rp0_pos); cudaFree(mt->d_rp0_neg);
    cudaFree(mt->d_map_img); cudaFree(mt->d_map_sgn);
    cudaFree(mt->d_inv_img); cudaFree(mt->d_inv_sgn);
    memset(mt, 0, sizeof(*mt));
}

/* =========================== Row-0 Allow Masks & GPU rp0 Filter =========================== */

static int alg_feasible_d1k_with_pk(TernRow r0, int p0, int k, int d1k, int pure_typeC, int forbid_typeA) {
    uint64_t e0 = r0.pos | r0.neg;
    int d0k = ((r0.pos >> k) & 1ULL) ? 1 : (((r0.neg >> k) & 1ULL) ? -1 : 0);
    int m0k = (d0k != 0) ? 1 : 0, m1k = (d1k != 0) ? 1 : 0;
    int tm1_max = g_target_M[k][p0] - m1k - (m0k ? 2 : 0);
    int td1 = g_target_D[k][p0] - d1k;
    if (tm1_max < 0 || abs(td1) > tm1_max || (((tm1_max - td1) & 1) != 0)) return 0;
    int tm0_max = g_target_M[k][0] - m0k - (m1k ? 2 : 0);
    int td0 = g_target_D[k][0] - d0k;
    if (tm0_max < 0 || abs(td0) > tm0_max || (((tm0_max - td0) & 1) != 0)) return 0;
    int base_need[7] = {4, 4, 4, 4, 4, 4, 4};
    base_need[g_r[k]] = 2; base_need[g_s[k]] = 2;
    int init_bal[7] = {0};
    if (m0k) { base_need[0]--; base_need[1]--; init_bal[0] += d0k; init_bal[1] += d0k; }
    if (m1k) {
        base_need[g_r[p0]]--; base_need[g_s[p0]]--;
        init_bal[g_r[p0]] += d1k; init_bal[g_s[p0]] += d1k * ((g_eps[p0] == 0) ? 1 : -1);
    }
    for (int pk = 0; pk < 42; pk++) {
        if (pk == 0 || pk == p0 || pk == k) continue;
        if (pure_typeC && g_pair_type[k][pk] != 3) continue;
        if (forbid_typeA && g_pair_type[k][pk] == 1) continue;
        int tm0 = tm0_max - (((e0 >> pk) & 1ULL) ? 2 : 0);
        if (tm0 < abs(td0)) continue;
        int need[7]; memcpy(need, base_need, sizeof(need));
        need[g_r[pk]] -= 2; need[g_s[pk]] -= 2;
        int ok = 1;
        for (int t = 0; t < 7; t++) if (need[t] < abs(init_bal[t])) { ok = 0; break; }
        if (ok) return 1;
    }
    return 0;
}

static void compute_allow_rp0_masks(
    TernRow r0, int p0, int pure_typeC, int forbid_typeA, uint8_t allow[42],
    uint64_t *forb_zero, uint64_t *forb_pos, uint64_t *forb_neg
) {
    const int vals[3] = {0, 1, -1};
    uint64_t fz = 0, fp = 0, fn = 0;
    int is_typeB = (p0 == g_pair_to_idx[0][2][0]);
    for (int k = 0; k < 42; k++) {
        if (k == 0 || k == p0 || (is_typeB && (k == 12 || k == 13))) {
            allow[k] = 1U; fp |= (1ULL << k); fn |= (1ULL << k);
            continue;
        }
        uint8_t m = 0;
        for (int vi = 0; vi < 3; vi++)
            if (alg_feasible_d1k_with_pk(r0, p0, k, vals[vi], pure_typeC, forbid_typeA)) m |= (uint8_t)(1U << vi);
        allow[k] = m;
        if (!(m & 1U)) fz |= (1ULL << k);
        if (!(m & 2U)) fp |= (1ULL << k);
        if (!(m & 4U)) fn |= (1ULL << k);
    }
    if (forb_zero) *forb_zero = fz;
    if (forb_pos) *forb_pos = fp;
    if (forb_neg) *forb_neg = fn;
}

__global__ void kernel_v6_filter_rp0(
    const uint64_t * __restrict__ all_rp0_pos,
    const uint64_t * __restrict__ all_rp0_neg,
    int slice_start, int slice_end,
    uint64_t r0_pos, uint64_t r0_neg,
    int req_m, int req_same,
    uint64_t forb_zero, uint64_t forb_pos, uint64_t forb_neg,
    const SymOp * __restrict__ stab_ops, int n_stab, int p0,
    uint64_t * __restrict__ out_pos,
    uint64_t * __restrict__ out_neg,
    int out_cap,
    int * __restrict__ out_cnt
) {
    int idx = slice_start + (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int lane = (int)threadIdx.x & 31;
    uint64_t r0_e = r0_pos | r0_neg;

    int pass = 0;
    uint64_t p1 = 0, n1 = 0;
    if (idx < slice_end) {
        p1 = all_rp0_pos[idx];
        n1 = all_rp0_neg[idx];
        uint64_t e1 = p1 | n1;
        if ((p1 & forb_pos) == 0ULL && (n1 & forb_neg) == 0ULL && ((~e1) & forb_zero) == 0ULL) {
            if (__popcll(r0_e & e1) == req_m && __popcll((r0_pos & p1) | (r0_neg & n1)) == req_same) {
                pass = 1;
                if (n_stab > 1) {
                    for (int si = 0; si < n_stab; si++) {
                        const SymOp *op = &stab_ops[si];
                        uint8_t bs = op->sgn[p0];
                        uint64_t np = 0, nn = 0, tp = p1, tn = n1;
                        while (tp) {
                            int k = __ffsll((long long)tp) - 1; tp &= tp - 1;
                            if ((op->sgn[k] ^ bs) == 0) np |= (1ULL << op->img[k]); else nn |= (1ULL << op->img[k]);
                        }
                        while (tn) {
                            int k = __ffsll((long long)tn) - 1; tn &= tn - 1;
                            if ((op->sgn[k] ^ bs) == 0) nn |= (1ULL << op->img[k]); else np |= (1ULL << op->img[k]);
                        }
                        if (np < p1 || (np == p1 && nn < n1)) { pass = 0; break; }
                    }
                }
            }
        }
    }
    unsigned int ballot = __ballot_sync(0xFFFFFFFFU, pass);
    int wcnt = __popc(ballot);
    int base = 0;
    if (lane == 0 && wcnt > 0) base = atomicAdd(out_cnt, wcnt);
    base = __shfl_sync(0xFFFFFFFFU, base, 0);
    if (pass) {
        int rank = __popc(ballot & ((1U << lane) - 1U));
        int dst = base + rank;
        if (dst < out_cap) { out_pos[dst] = p1; out_neg[dst] = n1; }
    }
}

/* =========================== Pillar 2A: Per-R0 Hoisted Row-Pool Kernels =========================== */

typedef struct {
    uint8_t k, pk, mtype, pad; /* mtype: 0=TypeA, 1=TypeB, 2=TypeC */
} HoistTask;

typedef struct {
    const uint64_t *pos[3];
    const uint64_t *neg[3];
    int start[3];
    int end[3];
    const uint8_t *map_img[3];
    const uint8_t *map_sgn[3];
    const uint8_t *inv_img[3];
    const uint8_t *inv_sgn[3];
} MasterDevSet;

__device__ __forceinline__ int hoist_row_match(
    uint64_t pm, uint64_t nm,
    uint64_t r0_tp, uint64_t r0_tn, uint64_t r0_te,
    int u0, int req_u0_mode, /* 0=zero, 1=pos, 2=neg */
    int u_p0, int sgn_p0,
    int ok0, int tm0_0, int ns0,
    int ok1, int tm0_1, int ns1,
    int *out_d1_code
) {
    uint64_t em = pm | nm;
    if (req_u0_mode == 0) {
        if ((em >> u0) & 1ULL) return 0;
    } else if (req_u0_mode == 1) {
        if (!((pm >> u0) & 1ULL)) return 0;
    } else {
        if (!((nm >> u0) & 1ULL)) return 0;
    }
    int d1c = 0;
    if ((em >> u_p0) & 1ULL) {
        int bp = (int)((pm >> u_p0) & 1ULL);
        d1c = (bp ^ sgn_p0) ? 1 : 2;
    }
    int mb = __popcll(em & r0_te);
    if (d1c == 0) {
        if (!ok0 || mb != tm0_0) return 0;
        if (__popcll((pm & r0_tp) | (nm & r0_tn)) != ns0) return 0;
    } else {
        if (!ok1 || mb != tm0_1) return 0;
        if (__popcll((pm & r0_tp) | (nm & r0_tn)) != ns1) return 0;
    }
    *out_d1_code = d1c;
    return 1;
}

__global__ void kernel_v6_hoist_count(
    const HoistTask * __restrict__ tasks, int n_tasks,
    int p0, uint64_t r0_pos, uint64_t r0_neg,
    MasterDevSet mset,
    int * __restrict__ bkt_len,       /* [42*42*3] */
    uint8_t * __restrict__ feas_r0    /* [42*42] */
) {
    int bid = (int)blockIdx.x;
    if (bid >= n_tasks) return;
    HoistTask tk = tasks[bid];
    int k = (int)tk.k, pk = (int)tk.pk, mt = (int)tk.mtype;

    const uint64_t *m_pos = mset.pos[mt];
    const uint64_t *m_neg = mset.neg[mt];
    int s_start = mset.start[mt];
    int s_end = mset.end[mt];
    const uint8_t *m_img = mset.map_img[mt] + (k * 42 + pk) * 42;
    const uint8_t *m_sgn = mset.map_sgn[mt] + (k * 42 + pk) * 42;

    __shared__ uint64_t s_r0_tp, s_r0_tn;
    __shared__ int s_u0, s_req_u0, s_up0, s_sgnp0;
    __shared__ int s_ok0, s_tm0_0, s_ns0, s_ok1, s_tm0_1, s_ns1, s_in_r0;
    __shared__ int s_cnt[3];

    if (threadIdx.x == 0) {
        uint64_t e0 = r0_pos | r0_neg;
        int d0k = ((r0_pos >> k) & 1ULL) ? 1 : (((r0_neg >> k) & 1ULL) ? -1 : 0);
        int m0k = (d0k != 0);
        int e0_pk = (int)((e0 >> pk) & 1ULL);
        int tm0_0 = (int)d_g_target_M[k][0] - m0k - 2 * e0_pk;
        int tm0_1 = tm0_0 - 2;
        int td0 = (int)d_g_target_D[k][0] - d0k;
        int atd0 = td0 < 0 ? -td0 : td0;
        s_ok0 = (tm0_0 >= atd0 && ((tm0_0 - td0) & 1) == 0) ? 1 : 0;
        s_tm0_0 = tm0_0; s_ns0 = (tm0_0 + td0) >> 1;
        s_ok1 = (tm0_1 >= atd0 && ((tm0_1 - td0) & 1) == 0) ? 1 : 0;
        s_tm0_1 = tm0_1; s_ns1 = (tm0_1 + td0) >> 1;
        s_in_r0 = m0k;

        uint8_t bs = m_sgn[k];
        s_u0 = (int)m_img[0];
        int sgn0 = (int)(m_sgn[0] ^ bs);
        if (d0k == 0) s_req_u0 = 0;
        else s_req_u0 = (((d0k == 1) ? 1 : 0) ^ sgn0) ? 1 : 2;
        s_up0 = (int)m_img[p0];
        s_sgnp0 = (int)(m_sgn[p0] ^ bs);

        uint64_t tp = 0ULL, tn = 0ULL, rp = r0_pos, rn = r0_neg;
        while (rp) {
            int c = __ffsll((long long)rp) - 1; rp &= rp - 1;
            if ((m_sgn[c] ^ bs) == 0) tp |= (1ULL << m_img[c]); else tn |= (1ULL << m_img[c]);
        }
        while (rn) {
            int c = __ffsll((long long)rn) - 1; rn &= rn - 1;
            if ((m_sgn[c] ^ bs) == 0) tn |= (1ULL << m_img[c]); else tp |= (1ULL << m_img[c]);
        }
        s_r0_tp = tp; s_r0_tn = tn;
        s_cnt[0] = 0; s_cnt[1] = 0; s_cnt[2] = 0;
    }
    __syncthreads();

    if (!s_ok0 && !s_ok1) return;
    uint64_t r0_tp = s_r0_tp, r0_tn = s_r0_tn, r0_te = r0_tp | r0_tn;
    int u0 = s_u0, req_u0 = s_req_u0, up0 = s_up0, sgnp0 = s_sgnp0;
    int ok0 = s_ok0, tm0_0 = s_tm0_0, ns0 = s_ns0;
    int ok1 = s_ok1, tm0_1 = s_tm0_1, ns1 = s_ns1;

    int lc0 = 0, lc1 = 0, lc2 = 0;
    for (int i = s_start + (int)threadIdx.x; i < s_end; i += (int)blockDim.x) {
        int d1c = 0;
        if (hoist_row_match(m_pos[i], m_neg[i], r0_tp, r0_tn, r0_te,
                            u0, req_u0, up0, sgnp0, ok0, tm0_0, ns0, ok1, tm0_1, ns1, &d1c)) {
            if (d1c == 0) lc0++;
            else if (d1c == 1) lc1++;
            else lc2++;
        }
    }
    if (lc0) atomicAdd(&s_cnt[0], lc0);
    if (lc1) atomicAdd(&s_cnt[1], lc1);
    if (lc2) atomicAdd(&s_cnt[2], lc2);
    __syncthreads();

    if (threadIdx.x == 0) {
        uint8_t fm = 0;
        if (s_cnt[0] > 0) fm |= 1U;
        if (s_cnt[1] > 0) fm |= 2U;
        if (s_cnt[2] > 0) fm |= 4U;
        feas_r0[k * 42 + pk] = fm;
        int b3 = (k * 42 + pk) * 3;
        bkt_len[b3 + 0] = s_in_r0 ? s_cnt[0] : 0; /* Only store d1=0 bucket if k in supp(r0)! */
        bkt_len[b3 + 1] = s_cnt[1];
        bkt_len[b3 + 2] = s_cnt[2];
    }
}

__global__ void kernel_v6_hoist_fill(
    const HoistTask * __restrict__ tasks, int n_tasks,
    int p0, uint64_t r0_pos, uint64_t r0_neg,
    MasterDevSet mset,
    const int * __restrict__ bkt_off, /* [42*42*3] */
    const int * __restrict__ bkt_len, /* [42*42*3] */
    uint64_t * __restrict__ pool_pos,
    uint64_t * __restrict__ pool_neg
) {
    int bid = (int)blockIdx.x;
    if (bid >= n_tasks) return;
    HoistTask tk = tasks[bid];
    int k = (int)tk.k, pk = (int)tk.pk, mt = (int)tk.mtype;
    int b3 = (k * 42 + pk) * 3;
    int l0 = bkt_len[b3 + 0], l1 = bkt_len[b3 + 1], l2 = bkt_len[b3 + 2];
    if (l0 + l1 + l2 == 0) return;

    const uint64_t *m_pos = mset.pos[mt];
    const uint64_t *m_neg = mset.neg[mt];
    int s_start = mset.start[mt];
    int s_end = mset.end[mt];
    const uint8_t *m_img = mset.map_img[mt] + (k * 42 + pk) * 42;
    const uint8_t *m_sgn = mset.map_sgn[mt] + (k * 42 + pk) * 42;
    const uint8_t *i_img = mset.inv_img[mt] + (k * 42 + pk) * 42;
    const uint8_t *i_sgn = mset.inv_sgn[mt] + (k * 42 + pk) * 42;

    __shared__ uint64_t s_r0_tp, s_r0_tn;
    __shared__ uint8_t s_iimg[42], s_isgn[42], s_ibs;
    __shared__ int s_u0, s_req_u0, s_up0, s_sgnp0;
    __shared__ int s_ok0, s_tm0_0, s_ns0, s_ok1, s_tm0_1, s_ns1, s_store0;
    __shared__ int s_cur[3];

    if (threadIdx.x < 42) {
        s_iimg[threadIdx.x] = i_img[threadIdx.x];
        s_isgn[threadIdx.x] = i_sgn[threadIdx.x];
    }
    if (threadIdx.x == 0) {
        s_ibs = i_sgn[0];
        uint64_t e0 = r0_pos | r0_neg;
        int d0k = ((r0_pos >> k) & 1ULL) ? 1 : (((r0_neg >> k) & 1ULL) ? -1 : 0);
        int m0k = (d0k != 0);
        int e0_pk = (int)((e0 >> pk) & 1ULL);
        int tm0_0 = (int)d_g_target_M[k][0] - m0k - 2 * e0_pk;
        int tm0_1 = tm0_0 - 2;
        int td0 = (int)d_g_target_D[k][0] - d0k;
        int atd0 = td0 < 0 ? -td0 : td0;
        s_ok0 = (l0 > 0 && tm0_0 >= atd0 && ((tm0_0 - td0) & 1) == 0) ? 1 : 0;
        s_tm0_0 = tm0_0; s_ns0 = (tm0_0 + td0) >> 1;
        s_ok1 = ((l1 + l2 > 0) && tm0_1 >= atd0 && ((tm0_1 - td0) & 1) == 0) ? 1 : 0;
        s_tm0_1 = tm0_1; s_ns1 = (tm0_1 + td0) >> 1;
        s_store0 = (l0 > 0) ? 1 : 0;

        uint8_t bs = m_sgn[k];
        s_u0 = (int)m_img[0];
        int sgn0 = (int)(m_sgn[0] ^ bs);
        if (d0k == 0) s_req_u0 = 0;
        else s_req_u0 = (((d0k == 1) ? 1 : 0) ^ sgn0) ? 1 : 2;
        s_up0 = (int)m_img[p0];
        s_sgnp0 = (int)(m_sgn[p0] ^ bs);

        uint64_t tp = 0ULL, tn = 0ULL, rp = r0_pos, rn = r0_neg;
        while (rp) {
            int c = __ffsll((long long)rp) - 1; rp &= rp - 1;
            if ((m_sgn[c] ^ bs) == 0) tp |= (1ULL << m_img[c]); else tn |= (1ULL << m_img[c]);
        }
        while (rn) {
            int c = __ffsll((long long)rn) - 1; rn &= rn - 1;
            if ((m_sgn[c] ^ bs) == 0) tn |= (1ULL << m_img[c]); else tp |= (1ULL << m_img[c]);
        }
        s_r0_tp = tp; s_r0_tn = tn;
        s_cur[0] = bkt_off[b3 + 0];
        s_cur[1] = bkt_off[b3 + 1];
        s_cur[2] = bkt_off[b3 + 2];
    }
    __syncthreads();

    uint64_t r0_tp = s_r0_tp, r0_tn = s_r0_tn, r0_te = r0_tp | r0_tn;
    int u0 = s_u0, req_u0 = s_req_u0, up0 = s_up0, sgnp0 = s_sgnp0;
    int ok0 = s_ok0, tm0_0 = s_tm0_0, ns0 = s_ns0;
    int ok1 = s_ok1, tm0_1 = s_tm0_1, ns1 = s_ns1, store0 = s_store0;
    uint8_t ibs = s_ibs;

    for (int i = s_start + (int)threadIdx.x; i < s_end; i += (int)blockDim.x) {
        uint64_t pm = m_pos[i], nm = m_neg[i];
        int d1c = 0;
        if (hoist_row_match(pm, nm, r0_tp, r0_tn, r0_te,
                            u0, req_u0, up0, sgnp0, ok0, tm0_0, ns0, ok1, tm0_1, ns1, &d1c)) {
            if (d1c == 0 && !store0) continue;
            uint64_t gp = 0ULL, gn = 0ULL, tp = pm, tn = nm;
            while (tp) {
                int u = __ffsll((long long)tp) - 1; tp &= tp - 1;
                if ((s_isgn[u] ^ ibs) == 0) gp |= (1ULL << s_iimg[u]); else gn |= (1ULL << s_iimg[u]);
            }
            while (tn) {
                int u = __ffsll((long long)tn) - 1; tn &= tn - 1;
                if ((s_isgn[u] ^ ibs) == 0) gn |= (1ULL << s_iimg[u]); else gp |= (1ULL << s_iimg[u]);
            }
            int dst = atomicAdd(&s_cur[d1c], 1);
            pool_pos[dst] = gp;
            pool_neg[dst] = gn;
        }
    }
}

/* =========================== Shared Device Primitives & Pillar 2B P-Graph Filter =========================== */

typedef struct {
    unsigned long long pairs_total;
    unsigned long long pgraph_kills;
    unsigned long long bridge_kills;
    unsigned long long empty_slot_kills;
    unsigned long long pairs_dfs;
    unsigned long long dfs_nodes;
    unsigned long long fc_aborts;
    unsigned long long forb16_prunes;
    unsigned long long depth_hits[11];
    unsigned int solutions;
    unsigned int max_depth;
    unsigned int spill_overflow;
    unsigned int cand_overflow;
} V6GPUStats;

#define V6_MAX_SOL_RECS 16

typedef struct {
    int pair_idx;
    int p0;
    uint64_t r0_pos, r0_neg;
    uint64_t rp0_pos, rp0_neg;
    int k10[10];
    int pk10[10];
    uint64_t row_pos[10];
    uint64_t row_neg[10];
} V6SolRecord;

__device__ __forceinline__ int rows_compat_m_first_v6(
    uint64_t p1, uint64_t n1, uint64_t e1, uint32_t pk1,
    uint64_t p2, uint64_t n2, uint64_t e2, uint32_t pk2,
    int tm, int td
) {
    int mb = __popcll(e1 & e2);
    int tm_adj = tm - (int)(((e1 >> pk2) & 1ULL) << 1) - (int)(((e2 >> pk1) & 1ULL) << 1);
    if (mb != tm_adj) return 0;
    int sum = mb + td;
    if (sum < 0 || (sum & 1) != 0) return 0;
    return (__popcll((p1 & p2) | (n1 & n2)) == (sum >> 1));
}

__device__ __forceinline__ int forb16_violated_v6(uint32_t typeA_mask) {
    int pc = __popc(typeA_mask);
    if (pc > 18) return 1;
    if (pc < 16) return 0;
    for (int i = 0; i < 105; i++) {
        uint32_t m = d_f16_masks[i];
        if ((typeA_mask & m) == m) return 1;
    }
    return 0;
}

__device__ __forceinline__ uint32_t entry_code_v6(uint64_t pos, uint64_t neg, uint8_t pk, int col) {
    if (pk == (uint8_t)col) return 3U;
    if ((pos >> col) & 1ULL) return 1U;
    if ((neg >> col) & 1ULL) return 2U;
    return 0U;
}

__device__ __forceinline__ int closed_form_rp0_ok(
    int k, int pk, int p0,
    int m0k, int m1k, int d1k, int e1_pk
) {
    int tm1 = (int)d_g_target_M[k][p0] - m1k - (m0k << 1) - (e1_pk << 1);
    int td1 = (int)d_g_target_D[k][p0] - d1k;
    int atd1 = td1 < 0 ? -td1 : td1;
    int ub_a = 10 - m1k - e1_pk;
    int ub_b = 10 - m0k - m1k;
    int ub = (ub_a < ub_b) ? ub_a : ub_b;
    return (tm1 >= atd1 && tm1 <= ub && ((tm1 - td1) & 1) == 0);
}

/* Pillar 2B: Dual-pk 40-Orbit P-Graph Matching Filter (0 DFS, 0 false negatives!)
 * Builds symmetric adj_P[42] and runs Degree-0 / Degree-1 / Twin-2 Hall / Odd-Component parity.
 * Returns 1 if a perfect matching on V_40 may exist (leaving pruned adj_P[42] intact), 0 if impossible. */
__device__ __forceinline__ int warp_pgraph_filter(
    int lane, int p0, int pure_typeC, int forbid_typeA,
    uint64_t r0_e, uint64_t rp0_pos, uint64_t rp0_neg, uint64_t e1,
    const uint8_t * __restrict__ feas_r0,
    uint64_t *s_adjP
) {
    uint64_t v40_mask = ((1ULL << 42) - 1ULL) ^ (1ULL << 0) ^ (1ULL << p0);
    /* Cooperative build of directed adjacency rows (lanes 0..31 handle k in 2 passes) */
    for (int base = 0; base < 42; base += 32) {
        int k = base + lane;
        if (k < 42) {
            uint64_t adj = 0ULL;
            if (k != 0 && k != p0) {
                int m0k = (int)((r0_e >> k) & 1ULL);
                int m1k = (int)((e1 >> k) & 1ULL);
                int d1k = ((rp0_pos >> k) & 1ULL) ? 1 : (((rp0_neg >> k) & 1ULL) ? -1 : 0);
                int d1c_k = (d1k == 0) ? 0 : ((d1k == 1) ? 1 : 2);
                uint64_t cand_pk = (pure_typeC ? d_disjoint_mask[k] : (forbid_typeA ? d_non_typeA_mask[k] : v40_mask)) & v40_mask;
                cand_pk &= ~(1ULL << k);
                while (cand_pk) {
                    int pk = __ffsll((long long)cand_pk) - 1;
                    cand_pk &= cand_pk - 1;
                    if (!((feas_r0[k * 42 + pk] >> d1c_k) & 1U)) continue;
                    int e1_pk = (int)((e1 >> pk) & 1ULL);
                    if (!closed_form_rp0_ok(k, pk, p0, m0k, m1k, d1k, e1_pk)) continue;
                    int d1pk = ((rp0_pos >> pk) & 1ULL) ? 1 : (((rp0_neg >> pk) & 1ULL) ? -1 : 0);
                    int d1c_p = (d1pk == 0) ? 0 : ((d1pk == 1) ? 1 : 2);
                    if (!((feas_r0[pk * 42 + k] >> d1c_p) & 1U)) continue;
                    int m0p = (int)((r0_e >> pk) & 1ULL);
                    if (!closed_form_rp0_ok(pk, k, p0, m0p, e1_pk, d1pk, m1k)) continue;
                    adj |= (1ULL << pk);
                }
            }
            s_adjP[k] = adj;
        }
    }
    __syncwarp();

    /* Iterative propagation in lane 0 (40 vertices, pure 64-bit register ops, <0.2 us!) */
    int alive = 1;
    if (lane == 0) {
        uint64_t unmatched = v40_mask;
        int changed = 1;
        while (changed && alive) {
            changed = 0;
            /* 1. Degree-0 & Degree-1 forced-edge cascade */
            uint64_t scan = unmatched;
            while (scan) {
                int v = __ffsll((long long)scan) - 1;
                scan &= scan - 1;
                if (!((unmatched >> v) & 1ULL)) continue;
                uint64_t nb = s_adjP[v] & unmatched;
                s_adjP[v] = nb;
                int deg = __popcll(nb);
                if (deg == 0) { alive = 0; break; }
                if (deg == 1) {
                    int u = __ffsll((long long)nb) - 1;
                    if (!((unmatched >> u) & 1ULL) || !((s_adjP[u] >> v) & 1ULL)) { alive = 0; break; }
                    s_adjP[v] = (1ULL << u);
                    s_adjP[u] = (1ULL << v);
                    uint64_t rm = (1ULL << v) | (1ULL << u);
                    unmatched &= ~rm;
                    uint64_t wmask = unmatched;
                    while (wmask) {
                        int w = __ffsll((long long)wmask) - 1; wmask &= wmask - 1;
                        s_adjP[w] &= ~rm;
                    }
                    changed = 1;
                }
            }
            if (!alive || changed) continue;

            /* 2. Twin-2 Hall propagation: two unmatched vertices sharing identical 2-element neighborhood */
            uint8_t deg2_v[40];
            uint64_t deg2_m[40];
            int n2 = 0;
            scan = unmatched;
            while (scan) {
                int v = __ffsll((long long)scan) - 1; scan &= scan - 1;
                if (__popcll(s_adjP[v]) == 2) {
                    deg2_v[n2] = (uint8_t)v;
                    deg2_m[n2] = s_adjP[v];
                    n2++;
                }
            }
            for (int a = 0; a < n2 && alive && !changed; a++) {
                uint64_t m2 = deg2_m[a];
                int v1 = (int)deg2_v[a];
                if (!((unmatched >> v1) & 1ULL)) continue;
                for (int b = a + 1; b < n2; b++) {
                    if (deg2_m[b] != m2) continue;
                    int v2 = (int)deg2_v[b];
                    if (!((unmatched >> v2) & 1ULL)) continue;
                    /* Check v1, v2 not adjacent to each other (i.e. neither in m2) */
                    if ((m2 & ((1ULL << v1) | (1ULL << v2))) != 0ULL) continue;
                    int u1 = __ffsll((long long)m2) - 1;
                    int u2 = __ffsll((long long)(m2 & (m2 - 1ULL))) - 1;
                    if (!((unmatched >> u1) & 1ULL) || !((unmatched >> u2) & 1ULL)) { alive = 0; break; }
                    uint64_t vpair = (1ULL << v1) | (1ULL << v2);
                    uint64_t rm4 = vpair | m2;
                    s_adjP[v1] = m2; s_adjP[v2] = m2;
                    s_adjP[u1] = vpair; s_adjP[u2] = vpair;
                    unmatched &= ~rm4;
                    uint64_t wmask = unmatched;
                    while (wmask) {
                        int w = __ffsll((long long)wmask) - 1; wmask &= wmask - 1;
                        s_adjP[w] &= ~rm4;
                    }
                    changed = 1;
                    break;
                }
            }
        }
        /* 3. Odd connected-component parity check on remaining unmatched vertices */
        if (alive && unmatched != 0ULL) {
            uint64_t rem = unmatched;
            while (rem) {
                int start = __ffsll((long long)rem) - 1;
                uint64_t comp = 1ULL << start;
                uint64_t frontier = comp;
                while (frontier) {
                    int v = __ffsll((long long)frontier) - 1;
                    frontier &= frontier - 1;
                    uint64_t nxt = (s_adjP[v] & rem) & ~comp;
                    comp |= nxt;
                    frontier |= nxt;
                }
                if (__popcll(comp) & 1) { alive = 0; break; }
                rem &= ~comp;
            }
        }
    }
    alive = __shfl_sync(0xFFFFFFFFU, alive, 0);
    __syncwarp();
    return alive;
}

/* =========================== Pillar 2C: 2-Stage Zero-Syncthreads Persistent Megakernel =========================== */
/* Stage 1 (kernel_v6_warp_filter_and_pack): 1 Warp (32 lanes) = 1 Pair -> P-graph + Bridge-First + Contiguous Lazy-e Pack
 * Stage 2 (kernel_v6_register_bitset_dfs):  1,960 Warps (28 warps/SM), 1 Warp = 1 d0 -> Zero-straggler lazy-e Register-Bitset DFS */

#define V6_THREADS        128
#define V6_WARPS          4
#define V6_SM_IDX_WARP    384      /* 384*4B = 1536B/warp -> ~11.9 KiB/blk -> 7 blks/SM (83.3 KiB < 100 KiB SM120!) */
#define V6_SPILL_WARP     65536    /* 256 KiB global spill/warp -> ~512 MiB for 1,960 warps */
#define V6_MAX_SLOTS      19       /* Type C: 18 union slots; Type B: 19 union slots */
#define V6_BATCH_MAX      256
#define V6_FLAT_ROW_CAP   16000000 /* 16M * 28B = 448 MiB contiguous SoA arena */
#define V6_TASK_CAP       2000000  /* 2M * 8B = 16 MiB */

typedef struct {
    int alive;
    int orig_pair_idx;
    int p0;
    uint64_t rp0_pos, rp0_neg;
    int k10[10];
    int d0_off;
    int d0_len;
    int bkt_off[10][4];
    int bkt_len[10][4];
    int8_t tM[10][10][4];
    int8_t tD[10][10][4];
} V6PairMeta;

typedef struct {
    int pair_slot;
    int d0_idx;
} V6D0Task;

typedef struct {
    uint64_t mask[10];
    uint64_t used_pk_mask;
    uint32_t typeA_mask;
    uint8_t orig_slot[10];
    uint8_t ord[9];
    uint8_t chosen_ci;
} V6BitFrame;

typedef struct {
    uint32_t *cand_ptr[10];
    uint64_t used_pk_mask;
    uint32_t typeA_mask;
    uint16_t cand_len[10];
    uint16_t cur_ci;
    uint16_t my_cnt;
    uint16_t saved_sm_top;
    uint32_t saved_sp_top;
    uint8_t orig_slot[10];
    uint8_t ord[9];
    uint32_t chosen_gidx;
} V6GenFrame;

typedef union {
    V6BitFrame bit;
    V6GenFrame gen;
} V6FrameUnion;

/* Stage 1: 1 Warp (32 lanes) = 1 Pair -> Dual-pk 40-orbit P-graph + Bridge-First + Contiguous Lazy-e SoA Pack (ZERO __syncthreads!) */
__global__ void kernel_v6_warp_filter_and_pack(
    int p0, uint64_t r0_pos, uint64_t r0_neg,
    int pure_typeC, int forbid_typeA, int use_pgraph, int use_union_slots, int skip_dfs,
    const uint64_t * __restrict__ rp0_list_pos,
    const uint64_t * __restrict__ rp0_list_neg,
    int batch_base, int batch_n,
    const uint64_t * __restrict__ pool_pos,
    const uint64_t * __restrict__ pool_neg,
    const int * __restrict__ bkt_off,      /* [42*42*3] */
    const int * __restrict__ bkt_len,      /* [42*42*3] */
    const uint8_t * __restrict__ feas_r0,  /* [42*42] */
    V6PairMeta * __restrict__ pmeta,       /* [batch_n] */
    uint64_t * __restrict__ flat_e,
    uint64_t * __restrict__ flat_pos,
    uint64_t * __restrict__ flat_neg,
    uint32_t * __restrict__ flat_packed,
    int flat_cap,
    int * __restrict__ flat_cursor,
    V6D0Task * __restrict__ tasks,
    int task_cap,
    int * __restrict__ task_cursor,
    int * __restrict__ pair_cursor,
    unsigned int * __restrict__ overflow_flag,
    uint8_t * __restrict__ kill_reason,
    V6GPUStats * __restrict__ stats
) {
    int tid = (int)threadIdx.x;
    int warp_in_blk = tid >> 5;
    int lane = tid & 31;

    __shared__ uint64_t s_adjP[V6_WARPS][42];
    uint64_t *adjP = s_adjP[warp_in_blk];

    uint64_t r0_e = r0_pos | r0_neg;
    uint64_t v40_mask = ((1ULL << 42) - 1ULL) ^ (1ULL << 0) ^ (1ULL << p0);
    unsigned int rank_mask = (1U << lane) - 1U;

    unsigned long long loc_pairs = 0, loc_pg_k = 0, loc_br_k = 0, loc_em_k = 0, loc_dfs_p = 0;

    while (1) {
        int b = 0;
        if (lane == 0) b = atomicAdd(pair_cursor, 1);
        b = __shfl_sync(0xFFFFFFFFU, b, 0);
        if (b >= batch_n) break;

        int pair_idx = batch_base + b;
        loc_pairs++;
        if (lane == 0) pmeta[b].alive = 0;

        uint64_t rp0_pos = __ldg(rp0_list_pos + pair_idx);
        uint64_t rp0_neg = __ldg(rp0_list_neg + pair_idx);
        uint64_t e1 = rp0_pos | rp0_neg;

        /* Step 1: Pillar 2B Dual-pk 40-orbit P-graph filter */
        if (use_pgraph) {
            if (!warp_pgraph_filter(lane, p0, pure_typeC, forbid_typeA, r0_e, rp0_pos, rp0_neg, e1, feas_r0, adjP)) {
                loc_pg_k++;
                if (lane == 0 && kill_reason) kill_reason[pair_idx] = 1;
                continue;
            }
        }

        /* Step 2: Bridge-First slot extraction (e0 & e1 FIRST!) */
        int slot_k[V6_MAX_SLOTS];
        int n_bridge = 0, n_slots = 0;
        {
            uint64_t br = r0_e & e1;
            while (br) { int c = __ffsll((long long)br) - 1; br &= br - 1; slot_k[n_slots++] = c; n_bridge++; }
            uint64_t r0_only = r0_e & ~e1;
            while (r0_only) { int c = __ffsll((long long)r0_only) - 1; r0_only &= r0_only - 1; slot_k[n_slots++] = c; }
            if (use_union_slots) {
                uint64_t r1_only = e1 & ~r0_e;
                while (r1_only) { int c = __ffsll((long long)r1_only) - 1; r1_only &= r1_only - 1; slot_k[n_slots++] = c; }
            }
        }

        /* Step 3: Pass 1 — Bridge-First + All-Slot Exact Count against rp0 (0 memory writes!) */
        int slot_cnt[V6_MAX_SLOTS];
        uint64_t slot_live_pk[V6_MAX_SLOTS];
        int dead_kind = 0;
        for (int i = 0; i < n_slots; i++) {
            int k = slot_k[i];
            int m0k = (int)((r0_e >> k) & 1ULL);
            int d1k = ((rp0_pos >> k) & 1ULL) ? 1 : (((rp0_neg >> k) & 1ULL) ? -1 : 0);
            int m1k = (d1k != 0);
            int d1c = (d1k == 0) ? 0 : ((d1k == 1) ? 1 : 2);
            int td1 = (int)d_g_target_D[k][p0] - d1k;

            uint64_t pkm = use_pgraph ? adjP[k] : ((pure_typeC ? d_disjoint_mask[k] : (forbid_typeA ? d_non_typeA_mask[k] : v40_mask)) & v40_mask & ~(1ULL << k));
            uint64_t live_pk = 0ULL;
            int tot_c = 0;
            while (pkm) {
                int pk = __ffsll((long long)pkm) - 1; pkm &= pkm - 1;
                int e1_pk = (int)((e1 >> pk) & 1ULL);
                int tm1 = (int)d_g_target_M[k][p0] - m1k - (m0k << 1) - (e1_pk << 1);
                int sum = tm1 + td1;
                if (tm1 < 0 || sum < 0 || (sum & 1) != 0) continue;
                int need_same1 = sum >> 1;
                int b3 = (k * 42 + pk) * 3 + d1c;
                int blen = __ldg(bkt_len + b3);
                if (blen == 0) continue;
                int boff = __ldg(bkt_off + b3);
                int pk_c = 0;
                for (int base = 0; base < blen; base += 32) {
                    int j = base + lane;
                    int pass = 0;
                    if (j < blen) {
                        uint64_t p = __ldg(pool_pos + boff + j);
                        uint64_t n = __ldg(pool_neg + boff + j);
                        if (__popcll((p | n) & e1) == tm1)
                            pass = (__popcll((p & rp0_pos) | (n & rp0_neg)) == need_same1);
                    }
                    pk_c += __popc(__ballot_sync(0xFFFFFFFFU, pass));
                }
                if (pk_c > 0) { live_pk |= (1ULL << pk); tot_c += pk_c; }
            }
            slot_cnt[i] = tot_c;
            slot_live_pk[i] = live_pk;
            if (tot_c == 0) {
                dead_kind = (i < n_bridge) ? 2 : 3;
                break;
            }
        }
        if (dead_kind == 2) {
            loc_br_k++;
            if (lane == 0 && kill_reason) kill_reason[pair_idx] = 2;
            continue;
        }
        if (dead_kind == 3) {
            loc_em_k++;
            if (lane == 0 && kill_reason) kill_reason[pair_idx] = 3;
            continue;
        }
        if (skip_dfs) {
            loc_dfs_p++;
            if (lane == 0 && kill_reason) kill_reason[pair_idx] = 0;
            continue;
        }

        /* Step 4: Select Best-10-of-18/19 */
        int ord[V6_MAX_SLOTS];
        for (int i = 0; i < n_slots; i++) ord[i] = i;
        for (int i = 1; i < n_slots; i++) {
            int ko = ord[i], kc = slot_cnt[ko], j = i - 1;
            while (j >= 0 && slot_cnt[ord[j]] > kc) { ord[j + 1] = ord[j]; j--; }
            ord[j + 1] = ko;
        }
        int k10[10], total_10 = 0;
        for (int s = 0; s < 10; s++) {
            k10[s] = slot_k[ord[s]];
            total_10 += slot_cnt[ord[s]];
        }
        int d0_len = slot_cnt[ord[0]];

        /* Atomically reserve contiguous flat_e/pos/neg/packed + d0 tasks */
        int fbase = 0, tbase = 0, ovf = 0;
        if (lane == 0) {
            fbase = atomicAdd(flat_cursor, total_10);
            tbase = atomicAdd(task_cursor, d0_len);
            if (fbase + total_10 > flat_cap || tbase + d0_len > task_cap) {
                atomicOr(overflow_flag, 1U);
                ovf = 1;
            }
        }
        ovf = __shfl_sync(0xFFFFFFFFU, ovf, 0);
        if (ovf) break;
        fbase = __shfl_sync(0xFFFFFFFFU, fbase, 0);
        tbase = __shfl_sync(0xFFFFFFFFU, tbase, 0);

        V6PairMeta *pm = &pmeta[b];
        if (lane == 0) {
            pm->orig_pair_idx = pair_idx;
            pm->p0 = p0;
            pm->rp0_pos = rp0_pos;
            pm->rp0_neg = rp0_neg;
            for (int s = 0; s < 10; s++) pm->k10[s] = k10[s];
            pm->d0_off = fbase;
            pm->d0_len = d0_len;
        }
        if (lane < 10) {
            static const int ec_mij[4] = {0, 1, 1, 2};
            static const int ec_dij[4] = {0, 1, -1, 0};
            int s1 = lane, k1 = k10[s1];
            for (int s2 = 0; s2 < 10; s2++) {
                int k2 = k10[s2];
                for (int ec = 0; ec < 4; ec++) {
                    pm->tM[s1][s2][ec] = (int8_t)((int)d_g_target_M[k1][k2] - ec_mij[ec]);
                    pm->tD[s1][s2][ec] = (int8_t)((int)d_g_target_D[k1][k2] - ec_dij[ec]);
                }
            }
        }

        /* Step 5: Materialize contiguous SoA (flat_e, flat_pos, flat_neg, flat_packed) + 4-way bucket slots 1..9 */
        int fcur = fbase;
        for (int s = 0; s < 10; s++) {
            int orig_i = ord[s];
            int k = k10[s];
            int m0k = (int)((r0_e >> k) & 1ULL);
            int d1k = ((rp0_pos >> k) & 1ULL) ? 1 : (((rp0_neg >> k) & 1ULL) ? -1 : 0);
            int m1k = (d1k != 0);
            int d1c = (d1k == 0) ? 0 : ((d1k == 1) ? 1 : 2);
            int td1 = (int)d_g_target_D[k][p0] - d1k;
            uint32_t pid_bits = ((uint32_t)(k >> 1) & 31U) << 26;

            if (s == 0) {
                uint64_t pkm = slot_live_pk[orig_i];
                while (pkm) {
                    int pk = __ffsll((long long)pkm) - 1; pkm &= pkm - 1;
                    int e1_pk = (int)((e1 >> pk) & 1ULL);
                    int tm1 = (int)d_g_target_M[k][p0] - m1k - (m0k << 1) - (e1_pk << 1);
                    int need_same1 = (tm1 + td1) >> 1;
                    int b3 = (k * 42 + pk) * 3 + d1c;
                    int boff = __ldg(bkt_off + b3), blen = __ldg(bkt_len + b3);
                    uint32_t pk_meta = (((uint32_t)pk & 63U) << 20) | pid_bits | ((pk == (k ^ 1)) ? (1U << 31) : 0U);
                    for (int base = 0; base < blen; base += 32) {
                        int j = base + lane, pass = 0;
                        uint64_t p = 0, n = 0, ev = 0; uint32_t pkd = 0;
                        if (j < blen) {
                            p = __ldg(pool_pos + boff + j);
                            n = __ldg(pool_neg + boff + j);
                            ev = p | n;
                            if (__popcll(ev & e1) == tm1 && __popcll((p & rp0_pos) | (n & rp0_neg)) == need_same1) {
                                pass = 1;
                                uint32_t sec = 0;
                                for (int t = 0; t < 10; t++) sec |= (entry_code_v6(p, n, (uint8_t)pk, k10[t]) << (2 * t));
                                pkd = (sec & 0xFFFFFU) | pk_meta;
                            }
                        }
                        unsigned int bal = __ballot_sync(0xFFFFFFFFU, pass);
                        if (pass) {
                            int dst = fcur + __popc(bal & rank_mask);
                            flat_e[dst] = ev; flat_pos[dst] = p; flat_neg[dst] = n; flat_packed[dst] = pkd;
                        }
                        fcur += __popc(bal);
                    }
                }
            } else {
                int k0 = k10[0];
                for (int ec_tgt = 0; ec_tgt < 4; ec_tgt++) {
                    int bo_s = fcur;
                    uint64_t pkm = slot_live_pk[orig_i];
                    while (pkm) {
                        int pk = __ffsll((long long)pkm) - 1; pkm &= pkm - 1;
                        if (ec_tgt == 3 && pk != k0) continue;
                        if (ec_tgt != 3 && pk == k0) continue;
                        int e1_pk = (int)((e1 >> pk) & 1ULL);
                        int tm1 = (int)d_g_target_M[k][p0] - m1k - (m0k << 1) - (e1_pk << 1);
                        int need_same1 = (tm1 + td1) >> 1;
                        int b3 = (k * 42 + pk) * 3 + d1c;
                        int boff = __ldg(bkt_off + b3), blen = __ldg(bkt_len + b3);
                        uint32_t pk_meta = (((uint32_t)pk & 63U) << 20) | pid_bits | ((pk == (k ^ 1)) ? (1U << 31) : 0U);
                        for (int base = 0; base < blen; base += 32) {
                            int j = base + lane, pass = 0;
                            uint64_t p = 0, n = 0, ev = 0; uint32_t pkd = 0;
                            if (j < blen) {
                                p = __ldg(pool_pos + boff + j);
                                n = __ldg(pool_neg + boff + j);
                                uint32_t ec0 = entry_code_v6(p, n, (uint8_t)pk, k0);
                                if (ec0 == (uint32_t)ec_tgt) {
                                    ev = p | n;
                                    if (__popcll(ev & e1) == tm1 && __popcll((p & rp0_pos) | (n & rp0_neg)) == need_same1) {
                                        pass = 1;
                                        uint32_t sec = ec0;
                                        for (int t = 1; t < 10; t++) sec |= (entry_code_v6(p, n, (uint8_t)pk, k10[t]) << (2 * t));
                                        pkd = (sec & 0xFFFFFU) | pk_meta;
                                    }
                                }
                            }
                            unsigned int bal = __ballot_sync(0xFFFFFFFFU, pass);
                            if (pass) {
                                int dst = fcur + __popc(bal & rank_mask);
                                flat_e[dst] = ev; flat_pos[dst] = p; flat_neg[dst] = n; flat_packed[dst] = pkd;
                            }
                            fcur += __popc(bal);
                        }
                    }
                    if (lane == 0) {
                        pm->bkt_off[s][ec_tgt] = bo_s;
                        pm->bkt_len[s][ec_tgt] = fcur - bo_s;
                    }
                }
            }
        }
        /* Emit d0 tasks cooperatively across 32 lanes */
        for (int j = lane; j < d0_len; j += 32) {
            tasks[tbase + j].pair_slot = b;
            tasks[tbase + j].d0_idx = j;
        }
        if (lane == 0) {
            pm->alive = 1;
            if (kill_reason) kill_reason[pair_idx] = 0;
        }
        loc_dfs_p++;
    }

    if (lane == 0) {
        if (loc_pairs) atomicAdd(&stats->pairs_total, loc_pairs);
        if (loc_pg_k) atomicAdd(&stats->pgraph_kills, loc_pg_k);
        if (loc_br_k) atomicAdd(&stats->bridge_kills, loc_br_k);
        if (loc_em_k) atomicAdd(&stats->empty_slot_kills, loc_em_k);
        if (loc_dfs_p) atomicAdd(&stats->pairs_dfs, loc_dfs_p);
    }
}

/* =========================== Stage 2: 1,960-Warp Coalesced Lazy-e Register-Bitset DFS =========================== */

__device__ __forceinline__ int lazy_bit_has_any_compat(
    int lane,
    const uint64_t * __restrict__ fe, const uint64_t * __restrict__ fp,
    const uint64_t * __restrict__ fn, const uint32_t * __restrict__ fpk,
    const int8_t (*tM)[10][4], const int8_t (*tD)[10][4],
    int orig_a, const uint32_t *idx_a, uint64_t mask_a,
    int orig_b, const uint32_t *idx_b, uint64_t mask_b
) {
    int sh_b = 2 * orig_b, sh_a = 2 * orig_a;
    uint64_t eb0 = 0, pb0 = 0, nb0 = 0, eb1 = 0, pb1 = 0, nb1 = 0;
    uint32_t ecb0 = 0, pkb0 = 64, ecb1 = 0, pkb1 = 64;
    int vb0 = (int)((mask_b >> lane) & 1ULL);
    if (vb0) {
        uint32_t gb = idx_b[lane];
        eb0 = __ldg(fe + gb); pb0 = __ldg(fp + gb); nb0 = __ldg(fn + gb);
        uint32_t pkdb = __ldg(fpk + gb);
        ecb0 = (pkdb >> sh_a) & 3U; pkb0 = (pkdb >> 20) & 63U;
    }
    int vb1 = (int)((mask_b >> (lane + 32)) & 1ULL);
    if (vb1) {
        uint32_t gb = idx_b[lane + 32];
        eb1 = __ldg(fe + gb); pb1 = __ldg(fp + gb); nb1 = __ldg(fn + gb);
        uint32_t pkdb = __ldg(fpk + gb);
        ecb1 = (pkdb >> sh_a) & 3U; pkb1 = (pkdb >> 20) & 63U;
    }
    uint64_t ma = mask_a;
    while (ma) {
        int ia = __ffsll((long long)ma) - 1; ma &= ma - 1;
        uint32_t ga = idx_a[ia];
        uint64_t ea = __ldg(fe + ga), pa = __ldg(fp + ga), na = __ldg(fn + ga);
        uint32_t pkda = __ldg(fpk + ga);
        uint32_t pka = (pkda >> 20) & 63U, eca = (pkda >> sh_b) & 3U;
        int tm = (int)tM[orig_a][orig_b][eca], td = (int)tD[orig_a][orig_b][eca];
        int hit = (vb0 && ecb0 == eca && pkb0 != pka) ? rows_compat_m_first_v6(pa, na, ea, pka, pb0, nb0, eb0, pkb0, tm, td) : 0;
        if (!hit && vb1 && ecb1 == eca && pkb1 != pka)
            hit = rows_compat_m_first_v6(pa, na, ea, pka, pb1, nb1, eb1, pkb1, tm, td);
        if (__any_sync(0xFFFFFFFFU, hit)) return 1;
    }
    return 0;
}

__device__ __forceinline__ uint64_t lazy_bit_prune_support(
    int lane,
    const uint64_t * __restrict__ fe, const uint64_t * __restrict__ fp,
    const uint64_t * __restrict__ fn, const uint32_t * __restrict__ fpk,
    const int8_t (*tM)[10][4], const int8_t (*tD)[10][4],
    int orig_a, const uint32_t *idx_a, uint64_t mask_a,
    int orig_b, const uint32_t *idx_b, uint64_t mask_b
) {
    int sh_b = 2 * orig_b, sh_a = 2 * orig_a;
    uint64_t eb0 = 0, pb0 = 0, nb0 = 0, eb1 = 0, pb1 = 0, nb1 = 0;
    uint32_t ecb0 = 0, pkb0 = 64, ecb1 = 0, pkb1 = 64;
    int vb0 = (int)((mask_b >> lane) & 1ULL);
    if (vb0) {
        uint32_t gb = idx_b[lane];
        eb0 = __ldg(fe + gb); pb0 = __ldg(fp + gb); nb0 = __ldg(fn + gb);
        uint32_t pkdb = __ldg(fpk + gb);
        ecb0 = (pkdb >> sh_a) & 3U; pkb0 = (pkdb >> 20) & 63U;
    }
    int vb1 = (int)((mask_b >> (lane + 32)) & 1ULL);
    if (vb1) {
        uint32_t gb = idx_b[lane + 32];
        eb1 = __ldg(fe + gb); pb1 = __ldg(fp + gb); nb1 = __ldg(fn + gb);
        uint32_t pkdb = __ldg(fpk + gb);
        ecb1 = (pkdb >> sh_a) & 3U; pkb1 = (pkdb >> 20) & 63U;
    }
    uint64_t out_mask = 0ULL;
    uint64_t ma = mask_a;
    while (ma) {
        int ia = __ffsll((long long)ma) - 1; ma &= ma - 1;
        uint32_t ga = idx_a[ia];
        uint64_t ea = __ldg(fe + ga), pa = __ldg(fp + ga), na = __ldg(fn + ga);
        uint32_t pkda = __ldg(fpk + ga);
        uint32_t pka = (pkda >> 20) & 63U, eca = (pkda >> sh_b) & 3U;
        int tm = (int)tM[orig_a][orig_b][eca], td = (int)tD[orig_a][orig_b][eca];
        int hit = (vb0 && ecb0 == eca && pkb0 != pka) ? rows_compat_m_first_v6(pa, na, ea, pka, pb0, nb0, eb0, pkb0, tm, td) : 0;
        if (!hit && vb1 && ecb1 == eca && pkb1 != pka)
            hit = rows_compat_m_first_v6(pa, na, ea, pka, pb1, nb1, eb1, pkb1, tm, td);
        if (__any_sync(0xFFFFFFFFU, hit)) out_mask |= (1ULL << ia);
    }
    return out_mask;
}

__device__ __forceinline__ uint64_t lazy_bit_filter_mask(
    int lane,
    const uint64_t * __restrict__ fe, const uint64_t * __restrict__ fp,
    const uint64_t * __restrict__ fn, const uint32_t * __restrict__ fpk,
    const uint32_t *src_idx, uint64_t src_mask,
    int cur_shift, uint32_t req_ec,
    uint64_t r_pos, uint64_t r_neg, uint64_t r_e, uint32_t r_pk,
    uint64_t used_pk_mask, int tm, int td
) {
    int pass0 = 0;
    if ((src_mask >> lane) & 1ULL) {
        uint32_t g = src_idx[lane];
        uint32_t pkd2 = __ldg(fpk + g);
        if (((pkd2 >> cur_shift) & 3U) == req_ec) {
            uint32_t pk2 = (pkd2 >> 20) & 63U;
            if (!((used_pk_mask >> pk2) & 1ULL)) {
                uint64_t e2 = __ldg(fe + g);
                int mb = __popcll(r_e & e2);
                int tm_adj = tm - (int)(((r_e >> pk2) & 1ULL) << 1) - (int)(((e2 >> r_pk) & 1ULL) << 1);
                if (mb == tm_adj) {
                    int sum = mb + td;
                    if (sum >= 0 && ((sum & 1) == 0))
                        pass0 = (__popcll((r_pos & __ldg(fp + g)) | (r_neg & __ldg(fn + g))) == (sum >> 1));
                }
            }
        }
    }
    uint64_t lo = (uint64_t)__ballot_sync(0xFFFFFFFFU, pass0);
    uint64_t hi = 0ULL;
    if (src_mask >> 32) {
        int pass1 = 0;
        if ((src_mask >> (lane + 32)) & 1ULL) {
            uint32_t g = src_idx[lane + 32];
            uint32_t pkd2 = __ldg(fpk + g);
            if (((pkd2 >> cur_shift) & 3U) == req_ec) {
                uint32_t pk2 = (pkd2 >> 20) & 63U;
                if (!((used_pk_mask >> pk2) & 1ULL)) {
                    uint64_t e2 = __ldg(fe + g);
                    int mb = __popcll(r_e & e2);
                    int tm_adj = tm - (int)(((r_e >> pk2) & 1ULL) << 1) - (int)(((e2 >> r_pk) & 1ULL) << 1);
                    if (mb == tm_adj) {
                        int sum = mb + td;
                        if (sum >= 0 && ((sum & 1) == 0))
                            pass1 = (__popcll((r_pos & __ldg(fp + g)) | (r_neg & __ldg(fn + g))) == (sum >> 1));
                    }
                }
            }
        }
        hi = (uint64_t)__ballot_sync(0xFFFFFFFFU, pass1);
    }
    return lo | (hi << 32);
}

__device__ __forceinline__ int lazy_gen_filter_indices(
    int lane,
    const uint64_t * __restrict__ fe, const uint64_t * __restrict__ fp,
    const uint64_t * __restrict__ fn, const uint32_t * __restrict__ fpk,
    const uint32_t *src_idx, int src_base_off, int src_len,
    int ec_checked, int cur_shift, uint32_t req_ec,
    uint64_t r_pos, uint64_t r_neg, uint64_t r_e, uint32_t r_pk,
    uint64_t used_pk_mask, int tm, int td,
    uint32_t *dst_idx, int dst_cap, int *overflow_flag
) {
    int out = 0;
    unsigned int rank_mask = (1U << lane) - 1U;
    for (int base = 0; base < src_len; base += 32) {
        int j = base + lane;
        int pass = 0;
        uint32_t g_idx = 0;
        if (j < src_len) {
            g_idx = src_idx ? src_idx[j] : (uint32_t)(src_base_off + j);
            uint32_t pkd2 = __ldg(fpk + g_idx);
            if (ec_checked || (((pkd2 >> cur_shift) & 3U) == req_ec)) {
                uint32_t pk2 = (pkd2 >> 20) & 63U;
                if (!((used_pk_mask >> pk2) & 1ULL)) {
                    uint64_t e2 = __ldg(fe + g_idx);
                    int mb = __popcll(r_e & e2);
                    int tm_adj = tm - (int)(((r_e >> pk2) & 1ULL) << 1) - (int)(((e2 >> r_pk) & 1ULL) << 1);
                    if (mb == tm_adj) {
                        int sum = mb + td;
                        if (sum >= 0 && ((sum & 1) == 0))
                            pass = (__popcll((r_pos & __ldg(fp + g_idx)) | (r_neg & __ldg(fn + g_idx))) == (sum >> 1));
                    }
                }
            }
        }
        unsigned int ballot = __ballot_sync(0xFFFFFFFFU, pass);
        int wcnt = __popc(ballot);
        if (out + wcnt > dst_cap) {
            if (lane == 0) *overflow_flag = 1;
        } else if (pass) {
            int rank = __popc(ballot & rank_mask);
            dst_idx[out + rank] = g_idx;
        }
        out += wcnt;
    }
    __syncwarp();
    return out;
}

__device__ __forceinline__ int lazy_gen_has_any_compat(
    int lane,
    const uint64_t * __restrict__ fe, const uint64_t * __restrict__ fp,
    const uint64_t * __restrict__ fn, const uint32_t * __restrict__ fpk,
    const int8_t (*tM)[10][4], const int8_t (*tD)[10][4],
    int orig_a, const uint32_t *idx_a, int na,
    int orig_b, const uint32_t *idx_b, int nb
) {
    int sh_b = 2 * orig_b, sh_a = 2 * orig_a;
    for (int ia = 0; ia < na; ia++) {
        uint32_t ga = idx_a[ia];
        uint64_t ea = __ldg(fe + ga), pa = __ldg(fp + ga), na_ = __ldg(fn + ga);
        uint32_t pkda = __ldg(fpk + ga);
        uint32_t pka = (pkda >> 20) & 63U, eca = (pkda >> sh_b) & 3U;
        int tm = (int)tM[orig_a][orig_b][eca], td = (int)tD[orig_a][orig_b][eca];
        for (int base = 0; base < nb; base += 32) {
            int ib = base + lane, hit = 0;
            if (ib < nb) {
                uint32_t gb = idx_b[ib];
                uint32_t pkdb = __ldg(fpk + gb);
                if (((pkdb >> sh_a) & 3U) == eca) {
                    uint32_t pkb = (pkdb >> 20) & 63U;
                    if (pkb != pka) {
                        uint64_t eb = __ldg(fe + gb);
                        int mb = __popcll(ea & eb);
                        int tm_adj = tm - (int)(((ea >> pkb) & 1ULL) << 1) - (int)(((eb >> pka) & 1ULL) << 1);
                        if (mb == tm_adj) {
                            int sum = mb + td;
                            if (sum >= 0 && ((sum & 1) == 0))
                                hit = (__popcll((pa & __ldg(fp + gb)) | (na_ & __ldg(fn + gb))) == (sum >> 1));
                        }
                    }
                }
            }
            if (__any_sync(0xFFFFFFFFU, hit)) return 1;
        }
    }
    return 0;
}

__device__ __forceinline__ int lazy_gen_prune_support(
    int lane,
    const uint64_t * __restrict__ fe, const uint64_t * __restrict__ fp,
    const uint64_t * __restrict__ fn, const uint32_t * __restrict__ fpk,
    const int8_t (*tM)[10][4], const int8_t (*tD)[10][4],
    int orig_a, uint32_t *idx_a, int na,
    int orig_b, const uint32_t *idx_b, int nb
) {
    int sh_b = 2 * orig_b, sh_a = 2 * orig_a;
    int out = 0;
    for (int ia = 0; ia < na; ia++) {
        uint32_t ga = idx_a[ia];
        uint64_t ea = __ldg(fe + ga), pa = __ldg(fp + ga), na_ = __ldg(fn + ga);
        uint32_t pkda = __ldg(fpk + ga);
        uint32_t pka = (pkda >> 20) & 63U, eca = (pkda >> sh_b) & 3U;
        int tm = (int)tM[orig_a][orig_b][eca], td = (int)tD[orig_a][orig_b][eca];
        int ok = 0;
        for (int base = 0; base < nb; base += 32) {
            int ib = base + lane, hit = 0;
            if (ib < nb) {
                uint32_t gb = idx_b[ib];
                uint32_t pkdb = __ldg(fpk + gb);
                if (((pkdb >> sh_a) & 3U) == eca) {
                    uint32_t pkb = (pkdb >> 20) & 63U;
                    if (pkb != pka) {
                        uint64_t eb = __ldg(fe + gb);
                        int mb = __popcll(ea & eb);
                        int tm_adj = tm - (int)(((ea >> pkb) & 1ULL) << 1) - (int)(((eb >> pka) & 1ULL) << 1);
                        if (mb == tm_adj) {
                            int sum = mb + td;
                            if (sum >= 0 && ((sum & 1) == 0))
                                hit = (__popcll((pa & __ldg(fp + gb)) | (na_ & __ldg(fn + gb))) == (sum >> 1));
                        }
                    }
                }
            }
            if (__any_sync(0xFFFFFFFFU, hit)) { ok = 1; break; }
        }
        if (ok) {
            if (lane == 0 && out != ia) idx_a[out] = ga;
            out++;
        }
    }
    __syncwarp();
    return out;
}

__global__ void __launch_bounds__(128, 7) kernel_v6_register_bitset_dfs(
    uint64_t r0_pos, uint64_t r0_neg,
    const uint64_t * __restrict__ flat_e,
    const uint64_t * __restrict__ flat_pos,
    const uint64_t * __restrict__ flat_neg,
    const uint32_t * __restrict__ flat_packed,
    const V6PairMeta * __restrict__ pmeta,
    const V6D0Task * __restrict__ tasks,
    int total_tasks,
    int * __restrict__ task_cursor,
    uint32_t * __restrict__ g_spill_all,
    V6SolRecord * __restrict__ sol_recs,
    unsigned int * __restrict__ sol_cnt,
    V6GPUStats * __restrict__ stats
) {
    int tid = (int)threadIdx.x;
    int warp_in_blk = tid >> 5;
    int lane = tid & 31;
    int global_warp = (int)blockIdx.x * V6_WARPS + warp_in_blk;

    __shared__ uint32_t s_pool[V6_WARPS][V6_SM_IDX_WARP];
    __shared__ V6FrameUnion s_frames[V6_WARPS][9];

    uint32_t *sm_pool = s_pool[warp_in_blk];
    uint32_t *sp_pool = g_spill_all + (size_t)global_warp * (size_t)V6_SPILL_WARP;
    V6FrameUnion *frames = s_frames[warp_in_blk];

    unsigned long long loc_nodes = 0, loc_fc = 0, loc_f16 = 0;
    unsigned long long loc_dh[11];
    for (int d = 0; d <= 10; d++) loc_dh[d] = 0;
    unsigned int loc_sols = 0, loc_max_d = 0;
    int loc_spill_ovf = 0;

    while (1) {
        int task_id = 0;
        if (lane == 0) task_id = atomicAdd(task_cursor, 1);
        task_id = __shfl_sync(0xFFFFFFFFU, task_id, 0);
        if (task_id >= total_tasks) break;

        V6D0Task tk = tasks[task_id];
        const V6PairMeta *pm = &pmeta[tk.pair_slot];
        if (!pm->alive) continue;

        loc_nodes++;
        loc_dh[0]++;
        uint32_t r0_gidx = (uint32_t)(pm->d0_off + tk.d0_idx);
        uint64_t d0_e = __ldg(flat_e + r0_gidx);
        uint64_t d0_pos = __ldg(flat_pos + r0_gidx);
        uint64_t d0_neg = __ldg(flat_neg + r0_gidx);
        uint32_t d0_pkd = __ldg(flat_packed + r0_gidx);
        uint32_t d0_pk = (d0_pkd >> 20) & 63U;
        uint32_t d0_pid = (d0_pkd >> 26) & 31U;
        uint32_t d0_isA = (d0_pkd >> 31) & 1U;

        uint64_t base_pk_mask = (1ULL << 0) | (1ULL << pm->p0);
        if ((base_pk_mask >> d0_pk) & 1ULL) continue;
        uint64_t used_pk0 = base_pk_mask | (1ULL << d0_pk);
        uint32_t typeA0 = ((pm->p0 == 1) ? 1U : 0U) | (d0_isA ? (1U << d0_pid) : 0U);
        if (forb16_violated_v6(typeA0)) { loc_f16++; continue; }

        int ord_s[9], ord_sz[9], ok = 1;
        for (int i = 0; i < 9; i++) {
            int s = i + 1;
            uint32_t req_ec = (d0_pkd >> (2 * s)) & 3U;
            int bc = pm->bkt_len[s][req_ec];
            if (bc == 0) { ok = 0; loc_fc++; break; }
            ord_s[i] = s; ord_sz[i] = bc;
        }
        if (!ok) continue;
        for (int i = 1; i < 9; i++) {
            int ks = ord_s[i], kz = ord_sz[i], j = i - 1;
            while (j >= 0 && ord_sz[j] > kz) { ord_s[j + 1] = ord_s[j]; ord_sz[j + 1] = ord_sz[j]; j--; }
            ord_s[j + 1] = ks; ord_sz[j + 1] = kz;
        }

        int sm_top = 0, sp_top = 0;
        uint32_t *d1_ptr[10];
        int d1_len[10];
        int max_d1 = 0;
        for (int i = 0; i < 9; i++) {
            int s = ord_s[i];
            uint32_t req_ec = (d0_pkd >> (2 * s)) & 3U;
            int src_off = pm->bkt_off[s][req_ec];
            int src_len = pm->bkt_len[s][req_ec];
            int tm = (int)pm->tM[0][s][req_ec];
            int td = (int)pm->tD[0][s][req_ec];

            uint32_t *dst; int cap, use_sm = 0;
            if (sm_top + src_len <= V6_SM_IDX_WARP) { dst = sm_pool + sm_top; cap = V6_SM_IDX_WARP - sm_top; use_sm = 1; }
            else { dst = sp_pool + sp_top; cap = V6_SPILL_WARP - sp_top; }
            int ovf = 0;
            int cnt_s = lazy_gen_filter_indices(
                lane, flat_e, flat_pos, flat_neg, flat_packed,
                NULL, src_off, src_len, 1, 0, req_ec,
                d0_pos, d0_neg, d0_e, d0_pk, used_pk0, tm, td,
                dst, cap, &ovf
            );
            if (__any_sync(0xFFFFFFFFU, ovf)) { loc_spill_ovf = 1; ok = 0; break; }
            if (cnt_s == 0) { ok = 0; break; }
            if (use_sm) sm_top += cnt_s; else sp_top += cnt_s;
            d1_ptr[s] = dst; d1_len[s] = cnt_s;
            if (cnt_s > max_d1) max_d1 = cnt_s;

            if (i == 1) {
                int s0 = ord_s[0], s1 = ord_s[1];
                if (d1_len[s0] * d1_len[s1] <= 128) {
                    if (!lazy_gen_has_any_compat(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                 s0, d1_ptr[s0], d1_len[s0], s1, d1_ptr[s1], d1_len[s1])) {
                        ok = 0; loc_fc++; break;
                    }
                }
            }
        }
        if (!ok) continue;

        loc_dh[1]++;
        if (1U > loc_max_d) loc_max_d = 1U;

        if (max_d1 <= 64) {
            /* ========== FAST PATH: Zero-Memory-Write Register-Bitset Depth 1..9 DFS ========== */
            int fidx = 0;
            if (lane == 0) {
                V6BitFrame *f0 = &frames[0].bit;
                f0->orig_slot[0] = 0; f0->mask[0] = 0ULL;
                for (int s = 1; s < 10; s++) {
                    f0->orig_slot[s] = (uint8_t)s;
                    f0->mask[s] = (d1_len[s] == 64) ? ~0ULL : ((1ULL << d1_len[s]) - 1ULL);
                }
                f0->used_pk_mask = used_pk0;
                f0->typeA_mask = typeA0;
                int bs = 1, bc = d1_len[1];
                for (int s = 2; s < 10; s++) if (d1_len[s] < bc) { bc = d1_len[s]; bs = s; }
                if (bs != 1) {
                    uint8_t to = f0->orig_slot[1]; f0->orig_slot[1] = f0->orig_slot[bs]; f0->orig_slot[bs] = to;
                    uint64_t tm_ = f0->mask[1]; f0->mask[1] = f0->mask[bs]; f0->mask[bs] = tm_;
                }
                int osz[8];
                for (int i = 0; i < 8; i++) { f0->ord[i] = (uint8_t)(2 + i); osz[i] = __popcll(f0->mask[2 + i]); }
                for (int i = 1; i < 8; i++) {
                    uint8_t ks = f0->ord[i]; int kz = osz[i], j = i - 1;
                    while (j >= 0 && osz[j] > kz) { f0->ord[j + 1] = f0->ord[j]; osz[j + 1] = osz[j]; j--; }
                    f0->ord[j + 1] = ks; osz[j + 1] = kz;
                }
                f0->chosen_ci = 0;
            }
            __syncwarp();

            while (fidx >= 0) {
                int depth = fidx + 1;
                V6BitFrame *fr = &frames[fidx].bit;
                int ci = -1;
                if (lane == 0) {
                    uint64_t my_m = fr->mask[depth];
                    if (my_m != 0ULL) {
                        ci = __ffsll((long long)my_m) - 1;
                        fr->mask[depth] = my_m & (my_m - 1ULL);
                        fr->chosen_ci = (uint8_t)ci;
                    }
                }
                ci = __shfl_sync(0xFFFFFFFFU, ci, 0);
                if (ci < 0) { fidx--; continue; }

                loc_nodes++;
                int cur_orig = fr->orig_slot[depth];
                uint32_t rg = d1_ptr[cur_orig][ci];
                uint64_t r_e = __ldg(flat_e + rg);
                uint64_t r_pos = __ldg(flat_pos + rg);
                uint64_t r_neg = __ldg(flat_neg + rg);
                uint32_t r_pkd = __ldg(flat_packed + rg);
                uint32_t r_pk = (r_pkd >> 20) & 63U;
                uint32_t r_pid = (r_pkd >> 26) & 31U;
                uint32_t r_isA = (r_pkd >> 31) & 1U;

                if ((fr->used_pk_mask >> r_pk) & 1ULL) continue;
                uint32_t ntA = fr->typeA_mask | (r_isA ? (1U << r_pid) : 0U);
                if (forb16_violated_v6(ntA)) { loc_f16++; continue; }

                if (depth == 9) {
                    loc_dh[10]++;
                    if (10U > loc_max_d) loc_max_d = 10U;
                    loc_sols++;
                    if (lane == 0 && sol_recs && sol_cnt) {
                        unsigned int si = atomicAdd(sol_cnt, 1U);
                        if (si < V6_MAX_SOL_RECS) {
                            V6SolRecord *sr = &sol_recs[si];
                            sr->pair_idx = pm->orig_pair_idx; sr->p0 = pm->p0;
                            sr->r0_pos = r0_pos; sr->r0_neg = r0_neg;
                            sr->rp0_pos = pm->rp0_pos; sr->rp0_neg = pm->rp0_neg;
                            for (int s = 0; s < 10; s++) sr->k10[s] = pm->k10[s];
                            sr->pk10[0] = (int)d0_pk; sr->row_pos[0] = d0_pos; sr->row_neg[0] = d0_neg;
                            for (int fi = 0; fi <= 8; fi++) {
                                int os = frames[fi].bit.orig_slot[fi + 1];
                                uint32_t gg = d1_ptr[os][frames[fi].bit.chosen_ci];
                                sr->pk10[os] = (int)((flat_packed[gg] >> 20) & 63U);
                                sr->row_pos[os] = flat_pos[gg];
                                sr->row_neg[os] = flat_neg[gg];
                            }
                        }
                    }
                    continue;
                }

                int cur_shift = 2 * cur_orig;
                int n_rem = 10 - (depth + 1);
                uint64_t npk = fr->used_pk_mask | (1ULL << r_pk);
                uint64_t nxt_m[10];
                int nxt_pc[10];
                int child_ok = 1;

                for (int i = 0; i < n_rem; i++) {
                    int s = fr->ord[i];
                    int s_orig = fr->orig_slot[s];
                    uint32_t req_ec = (r_pkd >> (2 * s_orig)) & 3U;
                    int tm = (int)pm->tM[cur_orig][s_orig][req_ec];
                    int td = (int)pm->tD[cur_orig][s_orig][req_ec];
                    uint64_t nm = lazy_bit_filter_mask(
                        lane, flat_e, flat_pos, flat_neg, flat_packed,
                        d1_ptr[s_orig], fr->mask[s], cur_shift, req_ec,
                        r_pos, r_neg, r_e, r_pk, npk, tm, td
                    );
                    if (nm == 0ULL) { child_ok = 0; break; }
                    nxt_m[s] = nm;
                    nxt_pc[s] = __popcll(nm);

                    if (i == 1 && depth <= 4) {
                        int s0 = fr->ord[0], s1 = fr->ord[1];
                        if (nxt_pc[s0] * nxt_pc[s1] <= 128) {
                            if (!lazy_bit_has_any_compat(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                         fr->orig_slot[s0], d1_ptr[fr->orig_slot[s0]], nxt_m[s0],
                                                         fr->orig_slot[s1], d1_ptr[fr->orig_slot[s1]], nxt_m[s1])) {
                                child_ok = 0; loc_fc++; break;
                            }
                        }
                    }
                }

                if (child_ok && n_rem >= 2 && depth <= 3) {
                    int m0 = depth + 1, m1 = depth + 2;
                    if (nxt_pc[m1] < nxt_pc[m0]) { int t = m0; m0 = m1; m1 = t; }
                    int m2 = -1;
                    for (int s = depth + 3; s < 10; s++) {
                        int c = nxt_pc[s];
                        if (c < nxt_pc[m0]) { m2 = m1; m1 = m0; m0 = s; }
                        else if (c < nxt_pc[m1]) { m2 = m1; m1 = s; }
                        else if (m2 < 0 || c < nxt_pc[m2]) { m2 = s; }
                    }
                    if (nxt_pc[m0] <= 24 && nxt_pc[m1] <= 48) {
                        uint64_t km = lazy_bit_prune_support(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                             fr->orig_slot[m0], d1_ptr[fr->orig_slot[m0]], nxt_m[m0],
                                                             fr->orig_slot[m1], d1_ptr[fr->orig_slot[m1]], nxt_m[m1]);
                        nxt_m[m0] = km; nxt_pc[m0] = __popcll(km);
                        if (km == 0ULL) { child_ok = 0; loc_fc++; }
                        else {
                            if (m2 >= 0 && nxt_pc[m0] <= 8 && nxt_pc[m2] <= 32) {
                                km = lazy_bit_prune_support(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                            fr->orig_slot[m0], d1_ptr[fr->orig_slot[m0]], nxt_m[m0],
                                                            fr->orig_slot[m2], d1_ptr[fr->orig_slot[m2]], nxt_m[m2]);
                                nxt_m[m0] = km; nxt_pc[m0] = __popcll(km);
                                if (km == 0ULL) { child_ok = 0; loc_fc++; }
                            }
                            if (child_ok && nxt_pc[m0] == 1) {
                                for (int s = depth + 1; s < 10; s++) {
                                    if (s == m0 || s == m1) continue;
                                    if (!lazy_bit_has_any_compat(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                                 fr->orig_slot[m0], d1_ptr[fr->orig_slot[m0]], nxt_m[m0],
                                                                 fr->orig_slot[s], d1_ptr[fr->orig_slot[s]], nxt_m[s])) {
                                        child_ok = 0; loc_fc++; break;
                                    }
                                }
                            }
                        }
                    }
                }

                if (child_ok) {
                    int ndepth = depth + 1, nfidx = fidx + 1;
                    if (lane == 0) {
                        V6BitFrame *nfr = &frames[nfidx].bit;
                        for (int s = 0; s < 10; s++) nfr->orig_slot[s] = fr->orig_slot[s];
                        for (int s = ndepth; s < 10; s++) nfr->mask[s] = nxt_m[s];
                        nfr->used_pk_mask = npk; nfr->typeA_mask = ntA;
                        int bs = ndepth, bc = nxt_pc[ndepth];
                        for (int s = ndepth + 1; s < 10; s++) if (nxt_pc[s] < bc) { bc = nxt_pc[s]; bs = s; }
                        if (bs != ndepth) {
                            uint8_t to = nfr->orig_slot[ndepth]; nfr->orig_slot[ndepth] = nfr->orig_slot[bs]; nfr->orig_slot[bs] = to;
                            uint64_t tm_ = nfr->mask[ndepth]; nfr->mask[ndepth] = nfr->mask[bs]; nfr->mask[bs] = tm_;
                        }
                        int nr = 10 - (ndepth + 1);
                        int oszn[8];
                        for (int i = 0; i < nr; i++) { nfr->ord[i] = (uint8_t)(ndepth + 1 + i); oszn[i] = __popcll(nfr->mask[ndepth + 1 + i]); }
                        for (int i = 1; i < nr; i++) {
                            uint8_t ks = nfr->ord[i]; int kz = oszn[i], j = i - 1;
                            while (j >= 0 && oszn[j] > kz) { nfr->ord[j + 1] = nfr->ord[j]; oszn[j + 1] = oszn[j]; j--; }
                            nfr->ord[j + 1] = ks; oszn[j + 1] = kz;
                        }
                        nfr->chosen_ci = 0;
                    }
                    __syncwarp();
                    fidx = nfidx;
                    loc_dh[ndepth]++;
                    if ((unsigned int)ndepth > loc_max_d) loc_max_d = (unsigned int)ndepth;
                }
            }
        } else {
            /* ========== GENERAL FALLBACK PATH (max_d1 > 64) ========== */
            int fidx = 0;
            if (lane == 0) {
                V6GenFrame *f0 = &frames[0].gen;
                f0->orig_slot[0] = 0;
                for (int s = 1; s < 10; s++) {
                    f0->orig_slot[s] = (uint8_t)s;
                    f0->cand_ptr[s] = d1_ptr[s];
                    f0->cand_len[s] = (uint16_t)d1_len[s];
                }
                f0->used_pk_mask = used_pk0; f0->typeA_mask = typeA0;
                f0->saved_sm_top = (uint16_t)sm_top; f0->saved_sp_top = (uint32_t)sp_top;
                int bs = 1, bc = d1_len[1];
                for (int s = 2; s < 10; s++) if (d1_len[s] < bc) { bc = d1_len[s]; bs = s; }
                if (bs != 1) {
                    uint8_t to = f0->orig_slot[1]; f0->orig_slot[1] = f0->orig_slot[bs]; f0->orig_slot[bs] = to;
                    uint32_t *tp = f0->cand_ptr[1]; f0->cand_ptr[1] = f0->cand_ptr[bs]; f0->cand_ptr[bs] = tp;
                    uint16_t tl = f0->cand_len[1]; f0->cand_len[1] = f0->cand_len[bs]; f0->cand_len[bs] = tl;
                }
                int osz[8];
                for (int i = 0; i < 8; i++) { f0->ord[i] = (uint8_t)(2 + i); osz[i] = f0->cand_len[2 + i]; }
                for (int i = 1; i < 8; i++) {
                    uint8_t ks = f0->ord[i]; int kz = osz[i], j = i - 1;
                    while (j >= 0 && osz[j] > kz) { f0->ord[j + 1] = f0->ord[j]; osz[j + 1] = osz[j]; j--; }
                    f0->ord[j + 1] = ks; osz[j + 1] = kz;
                }
                f0->cur_ci = 0; f0->my_cnt = (uint16_t)bc; f0->chosen_gidx = 0;
            }
            __syncwarp();

            while (fidx >= 0) {
                int depth = fidx + 1;
                V6GenFrame *fr = &frames[fidx].gen;
                int ci = -1;
                if (lane == 0) {
                    int cur = fr->cur_ci;
                    if (cur < fr->my_cnt) {
                        ci = cur;
                        fr->cur_ci = (uint16_t)(cur + 1);
                        fr->chosen_gidx = fr->cand_ptr[depth][cur];
                    }
                }
                ci = __shfl_sync(0xFFFFFFFFU, ci, 0);
                if (ci < 0) { fidx--; continue; }

                loc_nodes++;
                uint32_t rg = fr->cand_ptr[depth][ci];
                uint64_t r_e = __ldg(flat_e + rg);
                uint64_t r_pos = __ldg(flat_pos + rg);
                uint64_t r_neg = __ldg(flat_neg + rg);
                uint32_t r_pkd = __ldg(flat_packed + rg);
                uint32_t r_pk = (r_pkd >> 20) & 63U;
                uint32_t r_pid = (r_pkd >> 26) & 31U;
                uint32_t r_isA = (r_pkd >> 31) & 1U;

                if ((fr->used_pk_mask >> r_pk) & 1ULL) continue;
                uint32_t ntA = fr->typeA_mask | (r_isA ? (1U << r_pid) : 0U);
                if (forb16_violated_v6(ntA)) { loc_f16++; continue; }

                if (depth == 9) {
                    loc_dh[10]++;
                    if (10U > loc_max_d) loc_max_d = 10U;
                    loc_sols++;
                    if (lane == 0 && sol_recs && sol_cnt) {
                        unsigned int si = atomicAdd(sol_cnt, 1U);
                        if (si < V6_MAX_SOL_RECS) {
                            V6SolRecord *sr = &sol_recs[si];
                            sr->pair_idx = pm->orig_pair_idx; sr->p0 = pm->p0;
                            sr->r0_pos = r0_pos; sr->r0_neg = r0_neg;
                            sr->rp0_pos = pm->rp0_pos; sr->rp0_neg = pm->rp0_neg;
                            for (int s = 0; s < 10; s++) sr->k10[s] = pm->k10[s];
                            sr->pk10[0] = (int)d0_pk; sr->row_pos[0] = d0_pos; sr->row_neg[0] = d0_neg;
                            for (int fi = 0; fi <= 8; fi++) {
                                int os = frames[fi].gen.orig_slot[fi + 1];
                                uint32_t gg = frames[fi].gen.chosen_gidx;
                                sr->pk10[os] = (int)((flat_packed[gg] >> 20) & 63U);
                                sr->row_pos[os] = flat_pos[gg];
                                sr->row_neg[os] = flat_neg[gg];
                            }
                        }
                    }
                    continue;
                }

                int cur_orig = fr->orig_slot[depth];
                int cur_shift = 2 * cur_orig;
                int n_rem = 10 - (depth + 1);
                uint64_t npk = fr->used_pk_mask | (1ULL << r_pk);
                int cur_sm = fr->saved_sm_top;
                int cur_sp = fr->saved_sp_top;
                uint32_t *nxt_ptr[10];
                int nxt_len[10];
                int child_ok = 1;

                for (int i = 0; i < n_rem; i++) {
                    int s = fr->ord[i];
                    int s_orig = fr->orig_slot[s];
                    uint32_t req_ec = (r_pkd >> (2 * s_orig)) & 3U;
                    int tm = (int)pm->tM[cur_orig][s_orig][req_ec];
                    int td = (int)pm->tD[cur_orig][s_orig][req_ec];
                    int slen = fr->cand_len[s];
                    uint32_t *dst; int cap, use_sm = 0;
                    if (cur_sm + slen <= V6_SM_IDX_WARP) { dst = sm_pool + cur_sm; cap = V6_SM_IDX_WARP - cur_sm; use_sm = 1; }
                    else { dst = sp_pool + cur_sp; cap = V6_SPILL_WARP - cur_sp; }
                    int ovf = 0;
                    int cnt_s = lazy_gen_filter_indices(
                        lane, flat_e, flat_pos, flat_neg, flat_packed,
                        fr->cand_ptr[s], 0, slen, 0, cur_shift, req_ec,
                        r_pos, r_neg, r_e, r_pk, npk, tm, td,
                        dst, cap, &ovf
                    );
                    if (__any_sync(0xFFFFFFFFU, ovf)) { loc_spill_ovf = 1; child_ok = 0; break; }
                    if (cnt_s == 0) { child_ok = 0; break; }
                    if (use_sm) cur_sm += cnt_s; else cur_sp += cnt_s;
                    nxt_ptr[s] = dst; nxt_len[s] = cnt_s;

                    if (i == 1 && depth <= 4) {
                        int s0 = fr->ord[0], s1 = fr->ord[1];
                        if (nxt_len[s0] * nxt_len[s1] <= 128) {
                            if (!lazy_gen_has_any_compat(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                         fr->orig_slot[s0], nxt_ptr[s0], nxt_len[s0],
                                                         fr->orig_slot[s1], nxt_ptr[s1], nxt_len[s1])) {
                                child_ok = 0; loc_fc++; break;
                            }
                        }
                    }
                }

                if (child_ok && n_rem >= 2 && depth <= 3) {
                    int m0 = depth + 1, m1 = depth + 2;
                    if (nxt_len[m1] < nxt_len[m0]) { int t = m0; m0 = m1; m1 = t; }
                    int m2 = -1;
                    for (int s = depth + 3; s < 10; s++) {
                        int c = nxt_len[s];
                        if (c < nxt_len[m0]) { m2 = m1; m1 = m0; m0 = s; }
                        else if (c < nxt_len[m1]) { m2 = m1; m1 = s; }
                        else if (m2 < 0 || c < nxt_len[m2]) { m2 = s; }
                    }
                    if (nxt_len[m0] <= 24 && nxt_len[m1] <= 48) {
                        int kept = lazy_gen_prune_support(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                          fr->orig_slot[m0], nxt_ptr[m0], nxt_len[m0],
                                                          fr->orig_slot[m1], nxt_ptr[m1], nxt_len[m1]);
                        nxt_len[m0] = kept;
                        if (kept == 0) { child_ok = 0; loc_fc++; }
                        else {
                            if (m2 >= 0 && kept <= 8 && nxt_len[m2] <= 32) {
                                kept = lazy_gen_prune_support(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                              fr->orig_slot[m0], nxt_ptr[m0], nxt_len[m0],
                                                              fr->orig_slot[m2], nxt_ptr[m2], nxt_len[m2]);
                                nxt_len[m0] = kept;
                                if (kept == 0) { child_ok = 0; loc_fc++; }
                            }
                            if (child_ok && kept == 1) {
                                for (int s = depth + 1; s < 10; s++) {
                                    if (s == m0 || s == m1) continue;
                                    if (!lazy_gen_has_any_compat(lane, flat_e, flat_pos, flat_neg, flat_packed, pm->tM, pm->tD,
                                                                 fr->orig_slot[m0], nxt_ptr[m0], nxt_len[m0],
                                                                 fr->orig_slot[s], nxt_ptr[s], nxt_len[s])) {
                                        child_ok = 0; loc_fc++; break;
                                    }
                                }
                            }
                        }
                    }
                }

                if (child_ok) {
                    int ndepth = depth + 1, nfidx = fidx + 1;
                    if (lane == 0) {
                        V6GenFrame *nfr = &frames[nfidx].gen;
                        for (int s = 0; s < 10; s++) nfr->orig_slot[s] = fr->orig_slot[s];
                        for (int s = ndepth; s < 10; s++) {
                            nfr->cand_ptr[s] = nxt_ptr[s];
                            nfr->cand_len[s] = (uint16_t)nxt_len[s];
                        }
                        nfr->used_pk_mask = npk; nfr->typeA_mask = ntA;
                        nfr->saved_sm_top = (uint16_t)cur_sm; nfr->saved_sp_top = (uint32_t)cur_sp;
                        int bs = ndepth, bc = nfr->cand_len[ndepth];
                        for (int s = ndepth + 1; s < 10; s++) if (nfr->cand_len[s] < bc) { bc = nfr->cand_len[s]; bs = s; }
                        if (bs != ndepth) {
                            uint8_t to = nfr->orig_slot[ndepth]; nfr->orig_slot[ndepth] = nfr->orig_slot[bs]; nfr->orig_slot[bs] = to;
                            uint32_t *tp = nfr->cand_ptr[ndepth]; nfr->cand_ptr[ndepth] = nfr->cand_ptr[bs]; nfr->cand_ptr[bs] = tp;
                            uint16_t tl = nfr->cand_len[ndepth]; nfr->cand_len[ndepth] = nfr->cand_len[bs]; nfr->cand_len[bs] = tl;
                        }
                        int nr = 10 - (ndepth + 1);
                        int oszn[8];
                        for (int i = 0; i < nr; i++) { nfr->ord[i] = (uint8_t)(ndepth + 1 + i); oszn[i] = nfr->cand_len[ndepth + 1 + i]; }
                        for (int i = 1; i < nr; i++) {
                            uint8_t ks = nfr->ord[i]; int kz = oszn[i], j = i - 1;
                            while (j >= 0 && oszn[j] > kz) { nfr->ord[j + 1] = nfr->ord[j]; oszn[j + 1] = oszn[j]; j--; }
                            nfr->ord[j + 1] = ks; oszn[j + 1] = kz;
                        }
                        nfr->cur_ci = 0; nfr->my_cnt = (uint16_t)bc; nfr->chosen_gidx = 0;
                    }
                    __syncwarp();
                    fidx = nfidx;
                    loc_dh[ndepth]++;
                    if ((unsigned int)ndepth > loc_max_d) loc_max_d = (unsigned int)ndepth;
                }
            }
        }
    }

    if (lane == 0) {
        if (loc_nodes) atomicAdd(&stats->dfs_nodes, loc_nodes);
        if (loc_fc) atomicAdd(&stats->fc_aborts, loc_fc);
        if (loc_f16) atomicAdd(&stats->forb16_prunes, loc_f16);
        for (int d = 0; d <= 10; d++) if (loc_dh[d]) atomicAdd(&stats->depth_hits[d], loc_dh[d]);
        if (loc_sols) atomicAdd(&stats->solutions, loc_sols);
        if (loc_max_d) atomicMax(&stats->max_depth, loc_max_d);
        if (loc_spill_ovf) atomicOr(&stats->spill_overflow, 1U);
    }
}

/* Gate 2b helper: test P-graph filter standalone on synthetic 42-orbit consistent matching */
__global__ void kernel_v6_pgraph_gate2_check(
    int p0, uint64_t r0_e, uint64_t rp0_pos, uint64_t rp0_neg,
    const uint8_t * __restrict__ feas_r0, int * __restrict__ out_pass
) {
    if (blockIdx.x != 0 || threadIdx.x >= 32) return;
    __shared__ uint64_t s_adjP[42];
    int ok = warp_pgraph_filter((int)threadIdx.x, p0, 1, 1, r0_e, rp0_pos, rp0_neg, rp0_pos | rp0_neg, feas_r0, s_adjP);
    if (threadIdx.x == 0) *out_pass = ok;
}

/* =========================== Persistent V6 Engine =========================== */

#define V6_POOL_CAP       24000000 /* 24M * 16B = 384 MiB hoisted pool */
#define V6_RP0_OUT_CAP    120000

typedef struct {
    int grid_blocks;
    int total_warps;

    /* rp0 filter buffers */
    SymOp *d_stab_ops;
    uint64_t *d_rp0_out_pos, *d_rp0_out_neg;
    int *d_rp0_out_cnt;

    /* Per-R0 hoisted row pool */
    HoistTask *d_htasks;
    int *d_bkt_len;
    int *d_bkt_off;
    uint8_t *d_feas_r0;
    uint64_t *d_pool_pos;
    uint64_t *d_pool_neg;

    /* Stage 1 + Stage 2 flat contiguous lazy-e arena */
    V6PairMeta *d_pmeta;
    uint64_t *d_flat_e, *d_flat_pos, *d_flat_neg;
    uint32_t *d_flat_packed;
    int *d_flat_cursor;
    V6D0Task *d_tasks;
    int *d_task_cursor;
    int *d_dfs_cursor;
    int *d_pair_cursor;
    uint32_t *d_spill_all;
    unsigned int *d_ovf_flag;
    uint8_t *d_kill_reason;
    V6SolRecord *d_sol_recs;
    unsigned int *d_sol_cnt;
    V6GPUStats *d_stats;

    int h_bkt_len[42 * 42 * 3];
    int h_bkt_off[42 * 42 * 3];
    size_t peak_vram_bytes;
} V6Engine;

static void v6_record_vram(V6Engine *e) {
    size_t free_b = 0, tot_b = 0;
    if (cudaMemGetInfo(&free_b, &tot_b) == cudaSuccess) {
        size_t used = tot_b - free_b;
        if (used > e->peak_vram_bytes) e->peak_vram_bytes = used;
    }
}

static void v6_engine_init(V6Engine *e, int sm_count) {
    memset(e, 0, sizeof(*e));
    int blks = sm_count * 7;
    if (blks < 64) blks = 64;
    if (blks > 560) blks = 560;
    e->grid_blocks = blks;
    e->total_warps = blks * V6_WARPS;

    CUDA_CHECK(cudaMalloc(&e->d_stab_ops, 512 * sizeof(SymOp)));
    CUDA_CHECK(cudaMalloc(&e->d_rp0_out_pos, V6_RP0_OUT_CAP * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&e->d_rp0_out_neg, V6_RP0_OUT_CAP * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&e->d_rp0_out_cnt, sizeof(int)));

    CUDA_CHECK(cudaMalloc(&e->d_htasks, 42 * 42 * sizeof(HoistTask)));
    CUDA_CHECK(cudaMalloc(&e->d_bkt_len, 42 * 42 * 3 * sizeof(int)));
    CUDA_CHECK(cudaMalloc(&e->d_bkt_off, 42 * 42 * 3 * sizeof(int)));
    CUDA_CHECK(cudaMalloc(&e->d_feas_r0, 42 * 42 * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&e->d_pool_pos, (size_t)V6_POOL_CAP * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&e->d_pool_neg, (size_t)V6_POOL_CAP * sizeof(uint64_t)));

    CUDA_CHECK(cudaMalloc(&e->d_pmeta, V6_BATCH_MAX * sizeof(V6PairMeta)));
    CUDA_CHECK(cudaMalloc(&e->d_flat_e, (size_t)V6_FLAT_ROW_CAP * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&e->d_flat_pos, (size_t)V6_FLAT_ROW_CAP * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&e->d_flat_neg, (size_t)V6_FLAT_ROW_CAP * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&e->d_flat_packed, (size_t)V6_FLAT_ROW_CAP * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&e->d_flat_cursor, sizeof(int)));
    CUDA_CHECK(cudaMalloc(&e->d_tasks, (size_t)V6_TASK_CAP * sizeof(V6D0Task)));
    CUDA_CHECK(cudaMalloc(&e->d_task_cursor, sizeof(int)));
    CUDA_CHECK(cudaMalloc(&e->d_dfs_cursor, sizeof(int)));
    CUDA_CHECK(cudaMalloc(&e->d_pair_cursor, sizeof(int)));
    CUDA_CHECK(cudaMalloc(&e->d_spill_all, (size_t)e->total_warps * V6_SPILL_WARP * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&e->d_ovf_flag, sizeof(unsigned int)));
    CUDA_CHECK(cudaMalloc(&e->d_kill_reason, V6_RP0_OUT_CAP * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&e->d_sol_recs, V6_MAX_SOL_RECS * sizeof(V6SolRecord)));
    CUDA_CHECK(cudaMalloc(&e->d_sol_cnt, sizeof(unsigned int)));
    CUDA_CHECK(cudaMalloc(&e->d_stats, sizeof(V6GPUStats)));
    v6_record_vram(e);
}

static void v6_engine_free(V6Engine *e) {
    cudaFree(e->d_stab_ops); cudaFree(e->d_rp0_out_pos); cudaFree(e->d_rp0_out_neg); cudaFree(e->d_rp0_out_cnt);
    cudaFree(e->d_htasks); cudaFree(e->d_bkt_len); cudaFree(e->d_bkt_off); cudaFree(e->d_feas_r0);
    cudaFree(e->d_pool_pos); cudaFree(e->d_pool_neg);
    cudaFree(e->d_pmeta); cudaFree(e->d_flat_e); cudaFree(e->d_flat_pos); cudaFree(e->d_flat_neg); cudaFree(e->d_flat_packed);
    cudaFree(e->d_flat_cursor); cudaFree(e->d_tasks); cudaFree(e->d_task_cursor); cudaFree(e->d_dfs_cursor);
    cudaFree(e->d_pair_cursor); cudaFree(e->d_spill_all); cudaFree(e->d_ovf_flag); cudaFree(e->d_kill_reason);
    cudaFree(e->d_sol_recs); cudaFree(e->d_sol_cnt); cudaFree(e->d_stats);
    memset(e, 0, sizeof(*e));
}

static int v6_hoist_orbit_pool(
    V6Engine *e, int p0, TernRow r0,
    int pure_typeC, int forbid_typeA,
    const MasterTable *mtA, int min_rank_A,
    const MasterTable *mtB, int min_rank_B,
    const MasterTable *mtC, int min_rank_C,
    double *out_hoist_s
) {
    double t0 = now_sec();
    HoistTask htasks[42 * 42];
    int nt = 0;
    for (int k = 0; k < 42; k++) {
        if (k == 0 || k == p0) continue;
        for (int pk = 0; pk < 42; pk++) {
            if (pk == 0 || pk == p0 || pk == k) continue;
            uint8_t pt = g_pair_type[k][pk];
            if (pure_typeC && pt != 3) continue;
            if (forbid_typeA && pt == 1) continue;
            htasks[nt].k = (uint8_t)k;
            htasks[nt].pk = (uint8_t)pk;
            htasks[nt].mtype = (pt == 1) ? 0 : ((pt == 2) ? 1 : 2);
            htasks[nt].pad = 0;
            nt++;
        }
    }

    MasterDevSet mset;
    memset(&mset, 0, sizeof(mset));
    if (mtA) {
        mset.pos[0] = mtA->d_master_pos; mset.neg[0] = mtA->d_master_neg;
        mset.start[0] = (min_rank_A > 0) ? mtA->h_rank_off[min_rank_A] : 0;
        mset.end[0] = mtA->n_raw;
        mset.map_img[0] = mtA->d_map_img; mset.map_sgn[0] = mtA->d_map_sgn;
        mset.inv_img[0] = mtA->d_inv_img; mset.inv_sgn[0] = mtA->d_inv_sgn;
    }
    if (mtB) {
        mset.pos[1] = mtB->d_master_pos; mset.neg[1] = mtB->d_master_neg;
        mset.start[1] = (min_rank_B > 0) ? mtB->h_rank_off[min_rank_B] : 0;
        mset.end[1] = mtB->n_raw;
        mset.map_img[1] = mtB->d_map_img; mset.map_sgn[1] = mtB->d_map_sgn;
        mset.inv_img[1] = mtB->d_inv_img; mset.inv_sgn[1] = mtB->d_inv_sgn;
    }
    if (mtC) {
        mset.pos[2] = mtC->d_master_pos; mset.neg[2] = mtC->d_master_neg;
        mset.start[2] = (min_rank_C > 0) ? mtC->h_rank_off[min_rank_C] : 0;
        mset.end[2] = mtC->n_raw;
        mset.map_img[2] = mtC->d_map_img; mset.map_sgn[2] = mtC->d_map_sgn;
        mset.inv_img[2] = mtC->d_inv_img; mset.inv_sgn[2] = mtC->d_inv_sgn;
    }

    CUDA_CHECK(cudaMemset(e->d_bkt_len, 0, 42 * 42 * 3 * sizeof(int)));
    CUDA_CHECK(cudaMemset(e->d_feas_r0, 0, 42 * 42 * sizeof(uint8_t)));
    CUDA_CHECK(cudaMemcpy(e->d_htasks, htasks, (size_t)nt * sizeof(HoistTask), cudaMemcpyHostToDevice));

    kernel_v6_hoist_count<<<nt, 256>>>(
        e->d_htasks, nt, p0, r0.pos, r0.neg, mset, e->d_bkt_len, e->d_feas_r0
    );
    CUDA_CHECK(cudaGetLastError());
    CUDA_CHECK(cudaMemcpy(e->h_bkt_len, e->d_bkt_len, 42 * 42 * 3 * sizeof(int), cudaMemcpyDeviceToHost));

    int acc = 0;
    for (int i = 0; i < 42 * 42 * 3; i++) {
        e->h_bkt_off[i] = acc;
        acc += e->h_bkt_len[i];
    }
    if (acc > V6_POOL_CAP) {
        fprintf(stderr, "FATAL: hoisted pool rows %d exceeded V6_POOL_CAP (%d)!\n", acc, V6_POOL_CAP);
        exit(93);
    }
    CUDA_CHECK(cudaMemcpy(e->d_bkt_off, e->h_bkt_off, 42 * 42 * 3 * sizeof(int), cudaMemcpyHostToDevice));
    if (acc > 0) {
        kernel_v6_hoist_fill<<<nt, 256>>>(
            e->d_htasks, nt, p0, r0.pos, r0.neg, mset,
            e->d_bkt_off, e->d_bkt_len, e->d_pool_pos, e->d_pool_neg
        );
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaDeviceSynchronize());
    }
    if (out_hoist_s) *out_hoist_s += (now_sec() - t0);
    return acc;
}

static int v6_filter_rp0_orbit(
    V6Engine *e, const MasterTable *mt, int rank_idx,
    int pure_typeC, int forbid_typeA, int use_min_rank, int use_stab_canon,
    double *out_filter_s
) {
    double t0 = now_sec();
    int orig_oi = mt->perm_to_orig[rank_idx];
    TernRow r0 = mt->canon.rows[orig_oi];
    int p0 = mt->p0;

    uint8_t allow[42];
    uint64_t fz = 0, fp = 0, fn = 0;
    compute_allow_rp0_masks(r0, p0, pure_typeC, forbid_typeA, allow, &fz, &fp, &fn);

    SymOp h_stab[512];
    int ns = 0;
    if (use_stab_canon) {
        for (int g = 0; g < mt->canon.stab_order; g++) {
            if (cmp_row(apply_sym_row(r0, &mt->canon.ops[g], 0), r0) == 0 && ns < 512)
                h_stab[ns++] = mt->canon.ops[g];
        }
        if (ns > 1) CUDA_CHECK(cudaMemcpy(e->d_stab_ops, h_stab, (size_t)ns * sizeof(SymOp), cudaMemcpyHostToDevice));
    }

    int slice_start = use_min_rank ? mt->h_rank_off[rank_idx] : 0;
    int slice_end = mt->n_raw;
    int req_m = g_target_M[0][p0] - 2;
    int req_d = g_target_D[0][p0];
    int req_same = (req_m + req_d) >> 1;

    int zero = 0;
    CUDA_CHECK(cudaMemcpy(e->d_rp0_out_cnt, &zero, sizeof(int), cudaMemcpyHostToDevice));
    int n_scan = slice_end - slice_start;
    if (n_scan > 0) {
        int blks = (n_scan + 255) / 256;
        kernel_v6_filter_rp0<<<blks, 256>>>(
            mt->d_rp0_pos, mt->d_rp0_neg, slice_start, slice_end,
            r0.pos, r0.neg, req_m, req_same, fz, fp, fn,
            e->d_stab_ops, use_stab_canon ? ns : 1, p0,
            e->d_rp0_out_pos, e->d_rp0_out_neg, V6_RP0_OUT_CAP, e->d_rp0_out_cnt
        );
        CUDA_CHECK(cudaGetLastError());
    }
    int cnt = 0;
    CUDA_CHECK(cudaMemcpy(&cnt, e->d_rp0_out_cnt, sizeof(int), cudaMemcpyDeviceToHost));
    if (cnt > V6_RP0_OUT_CAP) {
        fprintf(stderr, "FATAL: rp0 count %d exceeded V6_RP0_OUT_CAP (%d)!\n", cnt, V6_RP0_OUT_CAP);
        exit(92);
    }
    if (out_filter_s) *out_filter_s += (now_sec() - t0);
    return cnt;
}

/* Batched 2-stage solver: record_kills == 0 normal, 1 record kills + DFS, 2 record kills ONLY (skip_dfs=1!) */
static V6GPUStats v6_solve_rp0_slice(
    V6Engine *e, int p0, TernRow r0,
    const uint64_t *d_rp0_pos, const uint64_t *d_rp0_neg, int n_pairs,
    int pure_typeC, int forbid_typeA, int use_pgraph, int use_union_slots,
    int record_kills, double *out_solve_s
) {
    V6GPUStats tot;
    memset(&tot, 0, sizeof(tot));
    if (n_pairs <= 0) return tot;

    double t0 = now_sec();
    int skip_dfs = (record_kills == 2) ? 1 : 0;
    int pos = 0;
    int cur_batch = V6_BATCH_MAX;

    while (pos < n_pairs) {
        int bn = n_pairs - pos;
        if (bn > cur_batch) bn = cur_batch;

        int zero = 0; unsigned int uzero = 0;
        CUDA_CHECK(cudaMemcpy(e->d_flat_cursor, &zero, sizeof(int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(e->d_task_cursor, &zero, sizeof(int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(e->d_dfs_cursor, &zero, sizeof(int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(e->d_pair_cursor, &zero, sizeof(int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(e->d_ovf_flag, &uzero, sizeof(unsigned int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(e->d_sol_cnt, &uzero, sizeof(unsigned int), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(e->d_stats, 0, sizeof(V6GPUStats)));

        int pack_blks = (bn + V6_WARPS - 1) / V6_WARPS;
        if (pack_blks > 140) pack_blks = 140;
        if (pack_blks < 1) pack_blks = 1;

        kernel_v6_warp_filter_and_pack<<<pack_blks, V6_THREADS>>>(
            p0, r0.pos, r0.neg, pure_typeC, forbid_typeA, use_pgraph, use_union_slots, skip_dfs,
            d_rp0_pos, d_rp0_neg, pos, bn,
            e->d_pool_pos, e->d_pool_neg, e->d_bkt_off, e->d_bkt_len, e->d_feas_r0,
            e->d_pmeta, e->d_flat_e, e->d_flat_pos, e->d_flat_neg, e->d_flat_packed,
            V6_FLAT_ROW_CAP, e->d_flat_cursor, e->d_tasks, V6_TASK_CAP, e->d_task_cursor,
            e->d_pair_cursor, e->d_ovf_flag,
            (record_kills > 0) ? e->d_kill_reason : NULL, e->d_stats
        );
        CUDA_CHECK(cudaGetLastError());

        unsigned int h_ovf = 0;
        CUDA_CHECK(cudaMemcpy(&h_ovf, e->d_ovf_flag, sizeof(unsigned int), cudaMemcpyDeviceToHost));
        if (h_ovf) {
            if (cur_batch > 1) { cur_batch >>= 1; continue; }
            fprintf(stderr, "FATAL: single pair exceeded V6_FLAT_ROW_CAP or V6_TASK_CAP!\n");
            exit(94);
        }

        int h_ntasks = 0;
        if (!skip_dfs) {
            CUDA_CHECK(cudaMemcpy(&h_ntasks, e->d_task_cursor, sizeof(int), cudaMemcpyDeviceToHost));
            if (h_ntasks > 0) {
                int dfs_grid = e->grid_blocks;
                int need_blks = (h_ntasks + V6_WARPS - 1) / V6_WARPS;
                if (need_blks < dfs_grid) dfs_grid = need_blks;
                if (dfs_grid < 1) dfs_grid = 1;
                kernel_v6_register_bitset_dfs<<<dfs_grid, V6_THREADS>>>(
                    r0.pos, r0.neg,
                    e->d_flat_e, e->d_flat_pos, e->d_flat_neg, e->d_flat_packed,
                    e->d_pmeta, e->d_tasks, h_ntasks, e->d_dfs_cursor,
                    e->d_spill_all, e->d_sol_recs, e->d_sol_cnt, e->d_stats
                );
                CUDA_CHECK(cudaGetLastError());
            }
        }

        V6GPUStats st;
        CUDA_CHECK(cudaMemcpy(&st, e->d_stats, sizeof(V6GPUStats), cudaMemcpyDeviceToHost));
        if (st.spill_overflow) {
            fprintf(stderr, "FATAL: V6_SPILL_WARP exceeded!\n");
            exit(94);
        }
        tot.pairs_total += st.pairs_total;
        tot.pgraph_kills += st.pgraph_kills;
        tot.bridge_kills += st.bridge_kills;
        tot.empty_slot_kills += st.empty_slot_kills;
        tot.pairs_dfs += st.pairs_dfs;
        tot.dfs_nodes += st.dfs_nodes;
        tot.fc_aborts += st.fc_aborts;
        tot.forb16_prunes += st.forb16_prunes;
        for (int d = 0; d <= 10; d++) tot.depth_hits[d] += st.depth_hits[d];
        tot.solutions += st.solutions;
        if (st.max_depth > tot.max_depth) tot.max_depth = st.max_depth;

        if (st.solutions > 0) {
            unsigned int nsol = 0;
            CUDA_CHECK(cudaMemcpy(&nsol, e->d_sol_cnt, sizeof(unsigned int), cudaMemcpyDeviceToHost));
            if (nsol > V6_MAX_SOL_RECS) nsol = V6_MAX_SOL_RECS;
            V6SolRecord h_recs[V6_MAX_SOL_RECS];
            CUDA_CHECK(cudaMemcpy(h_recs, e->d_sol_recs, (size_t)nsol * sizeof(V6SolRecord), cudaMemcpyDeviceToHost));
            for (unsigned int i = 0; i < nsol; i++) {
                printf("!!! SOLUTION FOUND (12-row) pair_idx=%d p0=%d r0=(%llx,%llx) rp0=(%llx,%llx) !!!\n",
                       h_recs[i].pair_idx, h_recs[i].p0,
                       (unsigned long long)h_recs[i].r0_pos, (unsigned long long)h_recs[i].r0_neg,
                       (unsigned long long)h_recs[i].rp0_pos, (unsigned long long)h_recs[i].rp0_neg);
            }
            fflush(stdout);
        }
        pos += bn;
    }

    if (out_solve_s) *out_solve_s += (now_sec() - t0);
    v6_record_vram(e);
    return tot;
}

/* Host partner enumerator (exact match with Wave-5/6 for 29/29 Gate 3a differential audit) */
typedef struct { int p0, max_out; uint64_t pos0, neg0, e0; int tm, td; const uint8_t *allow; RowList *out; } PECTX;
static void pe_dfs(PECTX *c, int col, int used, int need[7], int bal[7], int rem[7], int m, int d, int re0, uint64_t pos, uint64_t neg) {
    if (c->max_out > 0 && c->out->len >= c->max_out) return;
    if (m > c->tm || m + re0 < c->tm || abs(c->td - d) > c->tm - m) return;
    if (used == 10) {
        if (m != c->tm || d != c->td) return;
        for (int t = 0; t < 7; t++) if (need[t] != 0 || bal[t] != 0) return;
        rl_push(c->out, pos, neg); return;
    }
    if (col >= 42 || 42 - col < 10 - used) return;
    for (int t = 0; t < 7; t++) { int a = bal[t] < 0 ? -bal[t] : bal[t]; if (a > need[t] || need[t] > rem[t]) return; }
    int in0 = (int)((c->e0 >> col) & 1ULL), s0 = in0 ? (((c->pos0 >> col) & 1ULL) ? 1 : -1) : 0;
    int r = g_r[col], s = g_s[col], bs = (g_eps[col] == 0) ? 1 : -1;
    rem[r]--; rem[s]--;
    uint8_t al = (c->allow && col != 0 && col != c->p0) ? c->allow[col] : 7U;
    if (al & 1U) pe_dfs(c, col + 1, used, need, bal, rem, m, d, re0 - in0, pos, neg);
    if (col != 0 && col != c->p0 && need[r] > 0 && need[s] > 0) {
        if (al & 2U) {
            need[r]--; need[s]--; bal[r] += 1; bal[s] += bs;
            pe_dfs(c, col + 1, used + 1, need, bal, rem, m + in0, d + s0, re0 - in0, pos | (1ULL << col), neg);
            bal[r] -= 1; bal[s] -= bs; need[r]++; need[s]++;
        }
        if (al & 4U) {
            need[r]--; need[s]--; bal[r] -= 1; bal[s] -= bs;
            pe_dfs(c, col + 1, used + 1, need, bal, rem, m + in0, d - s0, re0 - in0, pos, neg | (1ULL << col));
            bal[r] += 1; bal[s] += bs; need[r]++; need[s]++;
        }
    }
    rem[r]++; rem[s]++;
}
static void enum_partner_rows_ex(TernRow r0, int p0, int max_out, const uint8_t *allow, RowList *out) {
    int need[7] = {4, 4, 4, 4, 4, 4, 4};
    need[g_r[p0]] = 2; need[g_s[p0]] = 2; need[0] -= 2; need[1] -= 2;
    int bal[7] = {0}, rem[7] = {0};
    for (int c = 0; c < 42; c++) { rem[g_r[c]]++; rem[g_s[c]]++; }
    PECTX ctx = {p0, max_out, r0.pos, r0.neg, r0.pos | r0.neg, g_target_M[0][p0] - 2, g_target_D[0][p0], allow, out};
    pe_dfs(&ctx, 0, 0, need, bal, rem, 0, 0, 10, 0ULL, 0ULL);
}

/* Gate 2: Synthetic 42x42 Positive Injection (tests both partial 10-row AND full 21-matching P-graph!) */
static int test_synthetic_42x42_gate2(V6Engine *e, int test_pgraph) {
    int pC = g_pair_to_idx[2][3][0];
    if (test_pgraph) {
        uint8_t h_feas[42 * 42];
        memset(h_feas, 0, sizeof(h_feas));
        for (int k = 0; k < 42; k++)
            for (int pk = 0; pk < 42; pk++)
                if (g_pair_type[k][pk] == 3) h_feas[k * 42 + pk] = 7U;
        int *d_pg_ok = NULL, h_pg = 0;
        CUDA_CHECK(cudaMalloc(&d_pg_ok, sizeof(int)));
        CUDA_CHECK(cudaMemcpy(e->d_feas_r0, h_feas, sizeof(h_feas), cudaMemcpyHostToDevice));
        kernel_v6_pgraph_gate2_check<<<1, 32>>>(pC, 0ULL, 0ULL, 0ULL, e->d_feas_r0, d_pg_ok);
        CUDA_CHECK(cudaGetLastError());
        CUDA_CHECK(cudaMemcpy(&h_pg, d_pg_ok, sizeof(int), cudaMemcpyDeviceToHost));
        cudaFree(d_pg_ok);
        if (!h_pg) return 0;
    }

    V6PairMeta pm;
    memset(&pm, 0, sizeof(pm));
    pm.alive = 1; pm.p0 = pC;
    for (int s = 0; s < 10; s++) pm.k10[s] = 2 + s;
    uint64_t h_e[650], h_p[650], h_n[650];
    uint32_t h_pk[650];
    int cursor = 0;
    pm.d0_off = 0; pm.d0_len = 65;
    for (int j = 0; j < 65; j++) {
        uint64_t p = (j == 37) ? (1ULL << 30) : ((1ULL << 30) | (1ULL << (2 + (j % 10))));
        uint64_t n = (j == 37) ? 0ULL : (1ULL << (12 + (j % 7)));
        uint8_t pk = (j == 37) ? 12 : (uint8_t)(12 + ((j + 1) % 10));
        uint32_t sec = (j == 37) ? 0U : (uint32_t)(j & 3);
        h_e[cursor] = p | n; h_p[cursor] = p; h_n[cursor] = n;
        h_pk[cursor] = (sec & 0xFFFFFU) | ((uint32_t)pk << 20) | (1U << 26);
        cursor++;
    }
    for (int s = 1; s < 10; s++) {
        uint64_t sp[65], sn[65]; uint32_t spk[65];
        int cnt[4] = {0, 0, 0, 0};
        for (int j = 0; j < 65; j++) {
            uint64_t p = (j == 37) ? (1ULL << (30 + s)) : ((1ULL << 30) | (1ULL << (2 + (j % 10))));
            uint64_t n = (j == 37) ? 0ULL : (1ULL << (12 + (j % 7)));
            uint8_t pk = (j == 37) ? (uint8_t)(12 + s) : (uint8_t)(12 + ((s + j + 1) % 10));
            uint32_t sec = (j == 37) ? 0U : (uint32_t)(j & 3);
            sp[j] = p; sn[j] = n;
            spk[j] = (sec & 0xFFFFFU) | ((uint32_t)pk << 20) | ((uint32_t)((2 + s) >> 1) << 26);
            cnt[sec & 3U]++;
        }
        int cw[4];
        for (int c = 0; c < 4; c++) { pm.bkt_off[s][c] = cursor; pm.bkt_len[s][c] = cnt[c]; cw[c] = cursor; cursor += cnt[c]; }
        for (int j = 0; j < 65; j++) {
            int ec = (int)(spk[j] & 3U);
            int d = cw[ec]++;
            h_e[d] = sp[j] | sn[j]; h_p[d] = sp[j]; h_n[d] = sn[j]; h_pk[d] = spk[j];
        }
    }
    V6D0Task h_tk[65];
    for (int j = 0; j < 65; j++) { h_tk[j].pair_slot = 0; h_tk[j].d0_idx = j; }
    int zero = 0;
    CUDA_CHECK(cudaMemcpy(e->d_pmeta, &pm, sizeof(pm), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(e->d_flat_e, h_e, (size_t)cursor * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(e->d_flat_pos, h_p, (size_t)cursor * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(e->d_flat_neg, h_n, (size_t)cursor * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(e->d_flat_packed, h_pk, (size_t)cursor * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(e->d_tasks, h_tk, 65 * sizeof(V6D0Task), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(e->d_dfs_cursor, &zero, sizeof(int), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(e->d_stats, 0, sizeof(V6GPUStats)));

    kernel_v6_register_bitset_dfs<<<17, V6_THREADS>>>(
        0ULL, 0ULL, e->d_flat_e, e->d_flat_pos, e->d_flat_neg, e->d_flat_packed,
        e->d_pmeta, e->d_tasks, 65, e->d_dfs_cursor, e->d_spill_all, NULL, NULL, e->d_stats
    );
    CUDA_CHECK(cudaGetLastError());
    V6GPUStats st;
    CUDA_CHECK(cudaMemcpy(&st, e->d_stats, sizeof(V6GPUStats), cudaMemcpyDeviceToHost));
    return (st.solutions >= 1 && st.max_depth == 10 && st.spill_overflow == 0);
}

static int load_perm_file(const char *path, int expected_n, int *out_perm) {
    if (strcmp(path, "identity") == 0) {
        for (int i = 0; i < expected_n; i++) out_perm[i] = i;
        return 1;
    }
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    int cnt = 0;
    while (cnt < expected_n && fscanf(fp, "%d", &out_perm[cnt]) == 1) cnt++;
    fclose(fp);
    return (cnt == expected_n);
}

/* =========================== Main CLI =========================== */

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr,
            "Usage:\n"
            "  %s --verify <out_audit.json> <out_killed_pairs.txt>\n"
            "  %s --census <samples_per_orbit> <out_census.json>\n"
            "  %s --close-typeB <out_jsonl> <out_summary.json>\n"
            "  %s --bench-typeC <perm_file_or_identity> <out_bench.json>\n"
            "  %s --run-typeC-shard <perm_file_or_identity> <shard_id> <r_start> <r_end> <out_shard_json>\n",
            argv[0], argv[0], argv[0], argv[0], argv[0]);
        return 1;
    }

    init_tables();
    if (!verify_forb16_and_pos_control()) {
        fprintf(stderr, "FATAL: Gate 1 srg(9,4,1,2) or F16 verification failed!\n");
        return 2;
    }

    int pA = g_pair_to_idx[0][1][1];
    int pB = g_pair_to_idx[0][2][0];
    int pC = g_pair_to_idx[2][3][0];

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    V6Engine eng;
    v6_engine_init(&eng, prop.multiProcessorCount);

    /* Load optional Type-C permutation for --bench-typeC or --run-typeC-shard */
    int *perm_C = NULL;
    if ((strcmp(argv[1], "--bench-typeC") == 0 || strcmp(argv[1], "--run-typeC-shard") == 0) && argc >= 3) {
        perm_C = (int *)malloc(2581 * sizeof(int));
        if (!load_perm_file(argv[2], 2581, perm_C)) {
            fprintf(stderr, "FATAL: cannot load 2581-orbit permutation from %s\n", argv[2]);
            free(perm_C); v6_engine_free(&eng); return 3;
        }
    }

    double ti0 = now_sec();
    MasterTable mtC;
    init_master_table(&mtC, pC, perm_C);
    if (perm_C) free(perm_C);
    double ti_c = now_sec() - ti0;
    v6_record_vram(&eng);
    printf("GPU: %s (SM %d.%d, %d SMs, grid=%d blks / %d warps) | MasterC init %.2fs (n_raw=%d, orbits=%d, peak_vram=%.1f MiB)\n",
           prop.name, prop.major, prop.minor, prop.multiProcessorCount,
           eng.grid_blocks, eng.total_warps, ti_c, mtC.n_raw, mtC.canon.count,
           (double)eng.peak_vram_bytes / (1024.0 * 1024.0));
    fflush(stdout);

    /* ======================= MODE 1: --verify (Gates 1, 2, 3a, 3b) ======================= */
    if (strcmp(argv[1], "--verify") == 0) {
        const char *out_json = (argc >= 3) ? argv[2] : "v6_verify_raw.json";
        const char *out_killed = (argc >= 4) ? argv[3] : "v6_killed_pairs.txt";

        MasterTable mtA, mtB;
        init_master_table(&mtA, pA, NULL);
        init_master_table(&mtB, pB, NULL);
        printf("MasterA n_raw=%d orbits=%d | MasterB n_raw=%d orbits=%d\n",
               mtA.n_raw, mtA.canon.count, mtB.n_raw, mtB.canon.count);

        int g2_partial = test_synthetic_42x42_gate2(&eng, 0);
        int g2_full = test_synthetic_42x42_gate2(&eng, 1);
        printf("Gate 1 srg(9,4,1,2)+F16=OK | Gate 2a partial10=%s | Gate 2b full42_pgraph=%s\n",
               g2_partial ? "OK" : "FAIL", g2_full ? "OK" : "FAIL");
        if (!g2_partial || !g2_full) {
            free_master_table(&mtA); free_master_table(&mtB); free_master_table(&mtC); v6_engine_free(&eng);
            return 4;
        }

        /* Verify GPU rp0 filter count vs CPU across 8 stratified Type-C orbits */
        int rp0_exact = 0;
        for (int si = 0; si < 8; si++) {
            int oi = (si * (mtC.canon.count - 1)) / 7;
            TernRow r0 = mtC.canon.rows[oi];
            uint8_t allow[42];
            compute_allow_rp0_masks(r0, pC, 0, 0, allow, NULL, NULL, NULL);
            RowList cpu_rp = {NULL, 0, 0};
            enum_partner_rows_ex(r0, pC, 0, allow, &cpu_rp);
            int gpu_cnt = v6_filter_rp0_orbit(&eng, &mtC, oi, 0, 0, 0, 0, NULL);
            if (gpu_cnt == cpu_rp.len) rp0_exact++;
            else fprintf(stderr, "RP0 MISMATCH oi=%d: cpu=%d gpu=%d\n", oi, cpu_rp.len, gpu_cnt);
            free(cpu_rp.data);
        }
        printf("GPU vs CPU rp0 filter exact count: %d/8\n", rp0_exact);

        /* Gate 3a: Exact 25 full-exhaustive Type-B (9) + Type-C (16) pairs matching Wave-5/6 29-pair audit!
         * (with identical flags: pure_typeC=0, forbid_typeA=0, min_rank=0, use_pgraph=0, use_union_slots=0) */
        FILE *fp = fopen(out_json, "w");
        fprintf(fp, "{\n  \"gpu_name\": \"%s\",\n  \"sm\": \"%d.%d\",\n  \"sms\": %d,\n",
                prop.name, prop.major, prop.minor, prop.multiProcessorCount);
        fprintf(fp, "  \"gate1_srg9_f16\": true,\n  \"gate2a_synthetic_partial10\": true,\n  \"gate2b_synthetic_full42_pgraph\": true,\n");
        fprintf(fp, "  \"gpu_rp0_filter_exact_matches\": %d,\n  \"gpu_rp0_filter_tested\": 8,\n", rp0_exact);
        fprintf(fp, "  \"masterA_raw\": %d,\n  \"masterB_raw\": %d,\n  \"masterC_raw\": %d,\n", mtA.n_raw, mtB.n_raw, mtC.n_raw);
        fprintf(fp, "  \"validation_pairs\": [\n");

        int first = 1;
        uint64_t *d_one_p = NULL, *d_one_n = NULL;
        CUDA_CHECK(cudaMalloc(&d_one_p, sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_one_n, sizeof(uint64_t)));

        /* Type B: oi = 0..7 + 33 (9 pairs, FULL exhaustive!) */
        int b_ids[9] = {0, 1, 2, 3, 4, 5, 6, 7, 33};
        for (int bi = 0; bi < 9; bi++) {
            int oi = b_ids[bi];
            TernRow r0 = mtB.canon.rows[oi];
            RowList pr_list = {NULL, 0, 0};
            enum_partner_rows_ex(r0, pB, 1, NULL, &pr_list);
            TernRow rp0 = pr_list.data[0];
            free(pr_list.data);

            int dead = 0;
            uint64_t m12_13 = (1ULL << 12) | (1ULL << 13);
            V6GPUStats st; memset(&st, 0, sizeof(st));
            double hs = 0.0, ss = 0.0;
            if (((r0.pos | r0.neg) & m12_13) || ((rp0.pos | rp0.neg) & m12_13)) {
                dead = 1;
            } else {
                v6_hoist_orbit_pool(&eng, pB, r0, 0, 0, &mtA, 0, &mtB, 0, &mtC, 0, &hs);
                CUDA_CHECK(cudaMemcpy(d_one_p, &rp0.pos, sizeof(uint64_t), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMemcpy(d_one_n, &rp0.neg, sizeof(uint64_t), cudaMemcpyHostToDevice));
                st = v6_solve_rp0_slice(&eng, pB, r0, d_one_p, d_one_n, 1, 0, 0, 0, 0, 0, &ss);
                if (st.pairs_dfs == 0) dead = 1;
            }
            printf("VERIFY-v6 TypeB oi=%2d: dead=%d d0=%llu nodes=%llu sols=%u maxd=%u hoist=%.3fs solve=%.4fs\n",
                   oi, dead, st.depth_hits[0], st.dfs_nodes, st.solutions, st.max_depth, hs, ss);
            fflush(stdout);
            fprintf(fp, "%s    {\"type\":\"TypeB\",\"id\":%d,\"dead_at_k0\":%s,\"r0_proc\":%llu,\"dfs_nodes\":%llu,\"solutions\":%u,\"max_depth\":%u,\"hoist_s\":%.5f,\"solve_s\":%.5f}",
                    first ? "" : ",\n", oi, dead ? "true" : "false", st.depth_hits[0], st.dfs_nodes, st.solutions, st.max_depth, hs, ss);
            first = 0;
        }

        /* Type C: oi = 0..15 (16 pairs, FULL exhaustive!) */
        for (int oi = 0; oi < 16; oi++) {
            TernRow r0 = mtC.canon.rows[oi];
            RowList pr_list = {NULL, 0, 0};
            enum_partner_rows_ex(r0, pC, 1, NULL, &pr_list);
            TernRow rp0 = pr_list.data[0];
            free(pr_list.data);

            double hs = 0.0, ss = 0.0;
            v6_hoist_orbit_pool(&eng, pC, r0, 0, 0, &mtA, 0, &mtB, 0, &mtC, 0, &hs);
            CUDA_CHECK(cudaMemcpy(d_one_p, &rp0.pos, sizeof(uint64_t), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_one_n, &rp0.neg, sizeof(uint64_t), cudaMemcpyHostToDevice));
            V6GPUStats st = v6_solve_rp0_slice(&eng, pC, r0, d_one_p, d_one_n, 1, 0, 0, 0, 0, 0, &ss);
            int dead = (st.pairs_dfs == 0) ? 1 : 0;
            printf("VERIFY-v6 TypeC oi=%2d: dead=%d d0=%llu nodes=%llu sols=%u maxd=%u hoist=%.3fs solve=%.4fs\n",
                   oi, dead, st.depth_hits[0], st.dfs_nodes, st.solutions, st.max_depth, hs, ss);
            fflush(stdout);
            fprintf(fp, ",\n    {\"type\":\"TypeC\",\"id\":%d,\"dead_at_k0\":%s,\"r0_proc\":%llu,\"dfs_nodes\":%llu,\"solutions\":%u,\"max_depth\":%u,\"hoist_s\":%.5f,\"solve_s\":%.5f}",
                    oi, dead ? "true" : "false", st.depth_hits[0], st.dfs_nodes, st.solutions, st.max_depth, hs, ss);
        }
        cudaFree(d_one_p); cudaFree(d_one_n);

        /* Gate 3b: Harvest >= 64 (target 96) real Pure-Type-C pairs killed at 0 DFS by P-graph / Bridge-First! */
        int probe_orbs[6] = {200, 700, 1200, 1650, 2100, 2450};
        FILE *kf = fopen(out_killed, "w");
        int n_killed_exported = 0;
        int n_pg_exported = 0, n_br_exported = 0;
        uint64_t *h_rp_p = (uint64_t *)malloc(256 * sizeof(uint64_t));
        uint64_t *h_rp_n = (uint64_t *)malloc(256 * sizeof(uint64_t));
        uint8_t *h_kr = (uint8_t *)malloc(256 * sizeof(uint8_t));
        for (int pi = 0; pi < 6; pi++) {
            int oi = probe_orbs[pi];
            TernRow r0 = mtC.canon.rows[oi];
            int nf = v6_filter_rp0_orbit(&eng, &mtC, oi, 1, 1, 1, 1, NULL);
            int take = (nf < 256) ? nf : 256;
            if (take <= 0) continue;
            v6_hoist_orbit_pool(&eng, pC, r0, 1, 1, NULL, 0, NULL, 0, &mtC, oi, NULL);
            V6GPUStats st = v6_solve_rp0_slice(&eng, pC, r0, eng.d_rp0_out_pos, eng.d_rp0_out_neg, take, 1, 1, 1, 1, 1, NULL);
            CUDA_CHECK(cudaMemcpy(h_rp_p, eng.d_rp0_out_pos, (size_t)take * sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h_rp_n, eng.d_rp0_out_neg, (size_t)take * sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h_kr, eng.d_kill_reason, (size_t)take * sizeof(uint8_t), cudaMemcpyDeviceToHost));
            int taken_here = 0;
            for (int j = 0; j < take && taken_here < 16; j++) {
                if (h_kr[j] == 1 || h_kr[j] == 2) {
                    fprintf(kf, "%d %llx %llx %llx %llx %d\n",
                            oi, (unsigned long long)r0.pos, (unsigned long long)r0.neg,
                            (unsigned long long)h_rp_p[j], (unsigned long long)h_rp_n[j], (int)h_kr[j]);
                    taken_here++; n_killed_exported++;
                    if (h_kr[j] == 1) n_pg_exported++; else n_br_exported++;
                }
            }
            printf("Gate3b harvest oi=%4d (take=%d): pg_kills=%llu br_kills=%llu em_kills=%llu dfs_pairs=%llu exported=%d\n",
                   oi, take, st.pgraph_kills, st.bridge_kills, st.empty_slot_kills, st.pairs_dfs, taken_here);
        }
        fclose(kf); free(h_rp_p); free(h_rp_n); free(h_kr);

        fprintf(fp, "\n  ],\n  \"killed_pairs_exported\": %d,\n  \"killed_pgraph_exported\": %d,\n  \"killed_bridge_exported\": %d,\n  \"peak_vram_mib\": %.2f\n}\n",
                n_killed_exported, n_pg_exported, n_br_exported, (double)eng.peak_vram_bytes / (1024.0 * 1024.0));
        fclose(fp);
        free_master_table(&mtA); free_master_table(&mtB); free_master_table(&mtC); v6_engine_free(&eng);
        return (rp0_exact == 8) ? 0 : 5;
    }

    /* ======================= MODE 1B: --harvest-killed (fast >=96 Gate 3b killed-pair harvest) ======================= */
    if (strcmp(argv[1], "--harvest-killed") == 0) {
        const char *out_killed = (argc >= 3) ? argv[2] : "v6_killed_pairs.txt";
        FILE *kf = fopen(out_killed, "w");
        int n_exp = 0, n_pg = 0, n_br = 0;
        uint64_t *h_rp_p = (uint64_t *)malloc(512 * sizeof(uint64_t));
        uint64_t *h_rp_n = (uint64_t *)malloc(512 * sizeof(uint64_t));
        uint8_t *h_kr = (uint8_t *)malloc(512 * sizeof(uint8_t));
        for (int si = 0; si < 32 && n_exp < 128; si++) {
            int oi = 100 + (si * (mtC.canon.count - 120)) / 31;
            TernRow r0 = mtC.canon.rows[oi];
            int nf = v6_filter_rp0_orbit(&eng, &mtC, oi, 1, 1, 1, 1, NULL);
            int take = (nf < 512) ? nf : 512;
            if (take <= 0) continue;
            v6_hoist_orbit_pool(&eng, pC, r0, 1, 1, NULL, 0, NULL, 0, &mtC, oi, NULL);
            V6GPUStats st = v6_solve_rp0_slice(&eng, pC, r0, eng.d_rp0_out_pos, eng.d_rp0_out_neg, take, 1, 1, 1, 1, 2, NULL);
            CUDA_CHECK(cudaMemcpy(h_rp_p, eng.d_rp0_out_pos, (size_t)take * sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h_rp_n, eng.d_rp0_out_neg, (size_t)take * sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h_kr, eng.d_kill_reason, (size_t)take * sizeof(uint8_t), cudaMemcpyDeviceToHost));
            int here = 0;
            for (int j = 0; j < take && here < 12 && n_exp < 128; j++) {
                if (h_kr[j] == 1 || h_kr[j] == 2) {
                    fprintf(kf, "%d %llx %llx %llx %llx %d\n",
                            oi, (unsigned long long)r0.pos, (unsigned long long)r0.neg,
                            (unsigned long long)h_rp_p[j], (unsigned long long)h_rp_n[j], (int)h_kr[j]);
                    here++; n_exp++;
                    if (h_kr[j] == 1) n_pg++; else n_br++;
                }
            }
            if (here > 0) {
                printf("Harvest oi=%4d (take=%d): pg=%llu br=%llu em=%llu -> exported=%d (cum=%d)\n",
                       oi, take, st.pgraph_kills, st.bridge_kills, st.empty_slot_kills, here, n_exp);
                fflush(stdout);
            }
        }
        fclose(kf); free(h_rp_p); free(h_rp_n); free(h_kr);
        printf("HARVEST COMPLETE: total=%d (pgraph=%d bridge=%d)\n", n_exp, n_pg, n_br);
        free_master_table(&mtC); v6_engine_free(&eng);
        return (n_exp >= 64) ? 0 : 6;
    }

    /* ======================= MODE 2: --census (Pillar 2D <60s GPU Complexity Census) ======================= */
    if (strcmp(argv[1], "--census") == 0) {
        int samples_per_orb = (argc >= 3) ? atoi(argv[2]) : 16;
        if (samples_per_orb < 16) samples_per_orb = 16;
        const char *out_json = (argc >= 4) ? argv[3] : "v6_hardness_census.json";

        double tc0 = now_sec();
        FILE *fp = fopen(out_json, "w");
        fprintf(fp, "{\n  \"samples_per_orbit\": %d,\n  \"num_orbits\": %d,\n  \"orbits\": [\n",
                samples_per_orb, mtC.canon.count);

        /* Measure intrinsic per-orbit hardness at min_rank = 0 (unbiased across all 2,581 orbits!)
         * plus exact unfiltered swap-canonical rp0 count at min_rank = 0 (half of raw surviving pairs) */
        uint64_t *d_samp_p = NULL, *d_samp_n = NULL;
        CUDA_CHECK(cudaMalloc(&d_samp_p, (size_t)samples_per_orb * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_samp_n, (size_t)samples_per_orb * sizeof(uint64_t)));
        uint64_t *h_all_p = (uint64_t *)malloc(V6_RP0_OUT_CAP * sizeof(uint64_t));
        uint64_t *h_all_n = (uint64_t *)malloc(V6_RP0_OUT_CAP * sizeof(uint64_t));
        uint64_t *h_sp = (uint64_t *)malloc((size_t)samples_per_orb * sizeof(uint64_t));
        uint64_t *h_sn = (uint64_t *)malloc((size_t)samples_per_orb * sizeof(uint64_t));

        for (int oi = 0; oi < mtC.canon.count; oi++) {
            TernRow r0 = mtC.canon.rows[oi];
            double fs = 0.0, hs = 0.0, ss = 0.0;
            /* Unbiased min_rank=0 rp0 count & pool so hardness score is permutation-independent! */
            int nf = v6_filter_rp0_orbit(&eng, &mtC, oi, 1, 1, 0, 1, &fs);
            int take = (nf < samples_per_orb) ? nf : samples_per_orb;
            V6GPUStats st; memset(&st, 0, sizeof(st));
            if (take > 0) {
                CUDA_CHECK(cudaMemcpy(h_all_p, eng.d_rp0_out_pos, (size_t)nf * sizeof(uint64_t), cudaMemcpyDeviceToHost));
                CUDA_CHECK(cudaMemcpy(h_all_n, eng.d_rp0_out_neg, (size_t)nf * sizeof(uint64_t), cudaMemcpyDeviceToHost));
                for (int j = 0; j < take; j++) {
                    int idx = (int)(((long long)j * (long long)nf) / (long long)take);
                    h_sp[j] = h_all_p[idx]; h_sn[j] = h_all_n[idx];
                }
                CUDA_CHECK(cudaMemcpy(d_samp_p, h_sp, (size_t)take * sizeof(uint64_t), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMemcpy(d_samp_n, h_sn, (size_t)take * sizeof(uint64_t), cudaMemcpyHostToDevice));
                v6_hoist_orbit_pool(&eng, pC, r0, 1, 1, NULL, 0, NULL, 0, &mtC, 0, &hs);
                st = v6_solve_rp0_slice(&eng, pC, r0, d_samp_p, d_samp_n, take, 1, 1, 1, 1, 0, &ss);
            }
            double avg_nodes = (take > 0) ? ((double)st.dfs_nodes / (double)take) : 0.0;
            double est_work = (double)nf * (avg_nodes + 100.0);
            fprintf(fp, "%s    {\"oi\":%d,\"rp0_unfiltered\":%d,\"sampled\":%d,\"pgraph_kills\":%llu,\"bridge_kills\":%llu,\"empty_kills\":%llu,\"dfs_nodes\":%llu,\"avg_nodes\":%.2f,\"est_work\":%.1f,\"sols\":%u}",
                    (oi == 0) ? "" : ",\n", oi, nf, take, st.pgraph_kills, st.bridge_kills, st.empty_slot_kills,
                    st.dfs_nodes, avg_nodes, est_work, st.solutions);
            if ((oi + 1) % 256 == 0 || oi == mtC.canon.count - 1) {
                printf("Census %4d/%4d (elapsed=%.1fs) oi=%d nf=%d avg_nodes=%.0f\n",
                       oi + 1, mtC.canon.count, now_sec() - tc0, oi, nf, avg_nodes);
                fflush(stdout);
            }
        }
        fprintf(fp, "\n  ],\n  \"elapsed_s\": %.3f,\n  \"peak_vram_mib\": %.2f\n}\n",
                now_sec() - tc0, (double)eng.peak_vram_bytes / (1024.0 * 1024.0));
        fclose(fp);
        cudaFree(d_samp_p); cudaFree(d_samp_n);
        free(h_all_p); free(h_all_n); free(h_sp); free(h_sn);
        free_master_table(&mtC); v6_engine_free(&eng);
        return 0;
    }

    /* ======================= MODE 3: --close-typeB / --close-typeB-range (Station 3 Exhaustive Closure) ======================= */
    if (strcmp(argv[1], "--close-typeB") == 0 || strcmp(argv[1], "--close-typeB-range") == 0) {
        int is_range = (strcmp(argv[1], "--close-typeB-range") == 0);
        int oi_start = is_range ? atoi(argv[2]) : 0;
        int oi_end = is_range ? atoi(argv[3]) : 427;
        const char *out_jsonl = is_range ? ((argc >= 5) ? argv[4] : "p2_typeB_range.jsonl") : ((argc >= 3) ? argv[2] : "p2_typeB_complete_352orbits.jsonl");
        const char *out_sum = is_range ? ((argc >= 6) ? argv[5] : "p2_typeB_range_summary.json") : ((argc >= 4) ? argv[3] : "p2_typeB_closure_summary.json");

        MasterTable mtB;
        init_master_table(&mtB, pB, NULL);
        if (oi_start < 0) oi_start = 0;
        if (oi_end >= mtB.canon.count) oi_end = mtB.canon.count - 1;
        printf("Station 3 Type-B Exhaustive Closure (n_A=0, orb_rank_B>=R0_B): range=%d..%d / %d raw_B=%d\n",
               oi_start, oi_end, mtB.canon.count, mtB.n_raw);
        fflush(stdout);

        FILE *jf = fopen(out_jsonl, "w");
        double tb0 = now_sec();
        int orbs_pigeonhole = 0, orbs_gpu = 0;
        unsigned long long tot_pairs = 0, tot_pg = 0, tot_br = 0, tot_em = 0, tot_dfs_p = 0, tot_nodes = 0;
        unsigned long long tot_dh[11] = {0};
        unsigned int tot_sols = 0, max_d = 0;
        double tot_filt_s = 0.0, tot_hoist_s = 0.0, tot_solve_s = 0.0;

        for (int oi = oi_start; oi <= oi_end; oi++) {
            TernRow r0 = mtB.canon.rows[oi];
            uint64_t e0 = r0.pos | r0.neg;
            if (((e0 >> 12) & 1ULL) || ((e0 >> 13) & 1ULL)) {
                orbs_pigeonhole++;
                fprintf(jf, "{\"orbit_id\":%d,\"status\":\"pigeonhole_Erest_killed\",\"pairs\":0,\"dfs_nodes\":0,\"solutions\":0}\n", oi);
                continue;
            }
            orbs_gpu++;
            double fs = 0.0, hs = 0.0, ss = 0.0;
            /* Filter rp0 with n_A=0, orb_rank_B >= oi, Stab(r0) canon, and e1 bit 12/13 forbidden */
            int nf = v6_filter_rp0_orbit(&eng, &mtB, oi, 0, 1, 1, 1, &fs);
            tot_filt_s += fs;
            V6GPUStats st; memset(&st, 0, sizeof(st));
            if (nf > 0) {
                /* Hoist per-orbit pool: Type-A forbidden (n_A=0), Type-B restricted to rank >= oi, Type-C unrestricted! */
                v6_hoist_orbit_pool(&eng, pB, r0, 0, 1, NULL, 0, &mtB, oi, &mtC, 0, &hs);
                tot_hoist_s += hs;
                st = v6_solve_rp0_slice(&eng, pB, r0, eng.d_rp0_out_pos, eng.d_rp0_out_neg, nf, 0, 1, 1, 1, 0, &ss);
                tot_solve_s += ss;
            }
            tot_pairs += (unsigned long long)nf;
            tot_pg += st.pgraph_kills; tot_br += st.bridge_kills; tot_em += st.empty_slot_kills;
            tot_dfs_p += st.pairs_dfs; tot_nodes += st.dfs_nodes; tot_sols += st.solutions;
            if (st.max_depth > max_d) max_d = st.max_depth;
            for (int d = 0; d <= 10; d++) tot_dh[d] += st.depth_hits[d];

            fprintf(jf, "{\"orbit_id\":%d,\"status\":\"gpu_closed\",\"pairs\":%d,\"pgraph_kills\":%llu,\"bridge_kills\":%llu,\"empty_kills\":%llu,\"pairs_dfs\":%llu,\"dfs_nodes\":%llu,\"max_depth\":%u,\"solutions\":%u,\"hoist_s\":%.4f,\"solve_s\":%.4f}\n",
                    oi, nf, st.pgraph_kills, st.bridge_kills, st.empty_slot_kills, st.pairs_dfs, st.dfs_nodes,
                    st.max_depth, st.solutions, hs, ss);
            fflush(jf);
            if (orbs_gpu % 32 == 0 || oi == mtB.canon.count - 1) {
                printf("[TypeB %3d/352] oi=%3d pairs=%4d (cum=%llu) pg=%llu br=%llu em=%llu nodes=%llu (%.1fM/s) sols=%u wall=%.1fs\n",
                       orbs_gpu, oi, nf, tot_pairs, tot_pg, tot_br, tot_em, tot_nodes,
                       (tot_solve_s > 1e-6 ? (double)tot_nodes / tot_solve_s / 1e6 : 0.0),
                       tot_sols, now_sec() - tb0);
                fflush(stdout);
            }
        }
        fclose(jf);
        double wall = now_sec() - tb0;
        printf("STATION 3 TYPE-B COMPLETE: %d+%d=%d/428 orbits | pairs=%llu | pg_kills=%llu br_kills=%llu em_kills=%llu | nodes=%llu | sols=%u | wall=%.2fs (%.2f min) | peak_vram=%.1f MiB\n",
               orbs_pigeonhole, orbs_gpu, orbs_pigeonhole + orbs_gpu, tot_pairs, tot_pg, tot_br, tot_em,
               tot_nodes, tot_sols, wall, wall / 60.0, (double)eng.peak_vram_bytes / (1024.0 * 1024.0));

        FILE *sf = fopen(out_sum, "w");
        fprintf(sf,
                "{\n"
                "  \"sector\": \"TypeB\",\n"
                "  \"gpu_name\": \"%s\",\n"
                "  \"orbits_total\": %d,\n"
                "  \"orbits_pigeonhole_Erest\": %d,\n"
                "  \"orbits_gpu_closed\": %d,\n"
                "  \"pairs_closed_total\": %llu,\n"
                "  \"pgraph_kills\": %llu,\n"
                "  \"bridge_kills\": %llu,\n"
                "  \"empty_slot_kills\": %llu,\n"
                "  \"pairs_entered_dfs\": %llu,\n"
                "  \"dfs_nodes_total\": %llu,\n"
                "  \"max_depth_reached\": %u,\n"
                "  \"solutions_12row\": %u,\n"
                "  \"depth_hits_total\": [%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu],\n"
                "  \"rp0_filter_s\": %.3f,\n"
                "  \"hoist_s\": %.3f,\n"
                "  \"solve_s\": %.3f,\n"
                "  \"wall_s\": %.3f,\n"
                "  \"peak_vram_mib\": %.2f,\n"
                "  \"exhaustive_nB_eq_0_proved\": %s\n"
                "}\n",
                prop.name, mtB.canon.count, orbs_pigeonhole, orbs_gpu, tot_pairs,
                tot_pg, tot_br, tot_em, tot_dfs_p, tot_nodes, max_d, tot_sols,
                tot_dh[0], tot_dh[1], tot_dh[2], tot_dh[3], tot_dh[4], tot_dh[5],
                tot_dh[6], tot_dh[7], tot_dh[8], tot_dh[9], tot_dh[10],
                tot_filt_s, tot_hoist_s, tot_solve_s, wall,
                (double)eng.peak_vram_bytes / (1024.0 * 1024.0),
                (orbs_pigeonhole == 76 && orbs_gpu == 352 && tot_sols == 0) ? "true" : "false");
        fclose(sf);
        free_master_table(&mtB); free_master_table(&mtC); v6_engine_free(&eng);
        return (tot_sols == 0) ? 0 : 10;
    }

    /* ======================= MODE 4: --bench-typeC (Station 4 Unbiased 24-Orbit Calibration) ======================= */
    if (strcmp(argv[1], "--bench-typeC") == 0) {
        const char *perm_arg = (argc >= 3) ? argv[2] : "identity";
        const char *out_json = (argc >= 4) ? argv[3] : "p2_v6_pure_typeC_benchmark.json";
        int N_ORBS = 24;
        int PAIRS_PER_ORB = 256;

        double filt_s = 0.0, hoist_s = 0.0, solve_s = 0.0;
        double w_time_sum = 0.0, w_nodes_sum = 0.0, w_pg_sum = 0.0, w_br_sum = 0.0, w_em_sum = 0.0;
        long long total_nf_sum = 0;
        unsigned long long s_pairs = 0, s_pg = 0, s_br = 0, s_em = 0, s_dfs_p = 0, s_nodes = 0;
        unsigned int s_sols = 0, s_maxd = 0;

        for (int si = 0; si < N_ORBS; si++) {
            int r = (si * (mtC.canon.count - 1)) / (N_ORBS - 1);
            int oi = mtC.perm_to_orig[r];
            TernRow r0 = mtC.canon.rows[oi];
            double fs = 0.0, hs = 0.0, ss = 0.0;
            int nf = v6_filter_rp0_orbit(&eng, &mtC, r, 1, 1, 1, 1, &fs);
            filt_s += fs;
            total_nf_sum += nf;
            int take = (nf < PAIRS_PER_ORB) ? nf : PAIRS_PER_ORB;
            V6GPUStats st; memset(&st, 0, sizeof(st));
            if (take > 0) {
                v6_hoist_orbit_pool(&eng, pC, r0, 1, 1, NULL, 0, NULL, 0, &mtC, r, &hs);
                hoist_s += hs;
                st = v6_solve_rp0_slice(&eng, pC, r0, eng.d_rp0_out_pos, eng.d_rp0_out_neg, take, 1, 1, 1, 1, 0, &ss);
                solve_s += ss;
                double orb_time_est = fs + hs + ss * ((double)nf / (double)take);
                w_time_sum += orb_time_est;
                w_nodes_sum += (double)nf * ((double)st.dfs_nodes / (double)take);
                w_pg_sum += (double)nf * ((double)st.pgraph_kills / (double)take);
                w_br_sum += (double)nf * ((double)st.bridge_kills / (double)take);
                w_em_sum += (double)nf * ((double)st.empty_slot_kills / (double)take);
            }
            s_pairs += st.pairs_total; s_pg += st.pgraph_kills; s_br += st.bridge_kills;
            s_em += st.empty_slot_kills; s_dfs_p += st.pairs_dfs; s_nodes += st.dfs_nodes;
            s_sols += st.solutions;
            if (st.max_depth > s_maxd) s_maxd = st.max_depth;
            if (si % 4 == 0 || si == N_ORBS - 1) {
                printf("Bench %2d/%2d r=%4d (oi=%4d) nf=%5d take=%3d | pg=%llu br=%llu em=%llu dfs_p=%llu nodes=%llu | hoist=%.4fs solve=%.4fs\n",
                       si + 1, N_ORBS, r, oi, nf, take, st.pgraph_kills, st.bridge_kills, st.empty_slot_kills,
                       st.pairs_dfs, st.dfs_nodes, hs, ss);
                fflush(stdout);
            }
        }
        double orb_scale = (double)mtC.canon.count / (double)N_ORBS;
        double est_total_pairs = (double)total_nf_sum * orb_scale;
        double proj_hours = (w_time_sum * orb_scale) / 3600.0;
        double w_avg_nodes = (total_nf_sum > 0) ? (w_nodes_sum / (double)total_nf_sum) : 0.0;
        double pg_pct = (total_nf_sum > 0) ? (100.0 * w_pg_sum / (double)total_nf_sum) : 0.0;
        double br_pct = (total_nf_sum > 0) ? (100.0 * w_br_sum / (double)total_nf_sum) : 0.0;
        double em_pct = (total_nf_sum > 0) ? (100.0 * w_em_sum / (double)total_nf_sum) : 0.0;
        double nodes_per_s = (solve_s > 1e-6) ? ((double)s_nodes / solve_s) : 0.0;
        double e2e_pps = (w_time_sum > 1e-6) ? ((double)total_nf_sum / w_time_sum) : 0.0;

        printf("V6 PURE TYPE-C 24-ORBIT BENCHMARK (%s):\n"
               "  est_total_pairs=%.2fM | P-graph kill=%.2f%% | Bridge kill=%.2f%% | Empty18 kill=%.2f%%\n"
               "  w_avg_nodes/pair=%.1f (vs Wave-6 281,098 -> %.2fx node cut!)\n"
               "  sustained=%.1fM nodes/s | E2E=%.1f pairs/s | T_C_v6_hours = %.3f h!\n",
               perm_arg, est_total_pairs / 1e6, pg_pct, br_pct, em_pct,
               w_avg_nodes, (w_avg_nodes > 1.0 ? 281098.0 / w_avg_nodes : 999.0),
               nodes_per_s / 1e6, e2e_pps, proj_hours);

        FILE *fp = fopen(out_json, "w");
        fprintf(fp,
                "{\n"
                "  \"gpu_name\": \"%s\",\n"
                "  \"sm\": \"%d.%d\",\n"
                "  \"sms\": %d,\n"
                "  \"perm_mode\": \"%s\",\n"
                "  \"stratified_orbits\": %d,\n"
                "  \"pairs_benchmarked\": %llu,\n"
                "  \"est_total_surviving_pairs\": %.0f,\n"
                "  \"pgraph_kill_pct\": %.3f,\n"
                "  \"bridge_kill_pct\": %.3f,\n"
                "  \"empty18_kill_pct\": %.3f,\n"
                "  \"total_zero_dfs_kill_pct\": %.3f,\n"
                "  \"weighted_avg_nodes_per_pair\": %.2f,\n"
                "  \"wave6_baseline_nodes_per_pair\": 281098.0,\n"
                "  \"node_compression_vs_wave6\": %.3f,\n"
                "  \"sustained_dfs_nodes_per_sec\": %.1f,\n"
                "  \"e2e_pairs_per_sec\": %.2f,\n"
                "  \"T_C_v6_hours\": %.4f,\n"
                "  \"solutions\": %u,\n"
                "  \"max_depth\": %u,\n"
                "  \"sample_rp0_filter_s\": %.4f,\n"
                "  \"sample_hoist_s\": %.4f,\n"
                "  \"sample_solve_s\": %.4f,\n"
                "  \"peak_vram_mib\": %.2f\n"
                "}\n",
                prop.name, prop.major, prop.minor, prop.multiProcessorCount, perm_arg,
                N_ORBS, s_pairs, est_total_pairs, pg_pct, br_pct, em_pct, pg_pct + br_pct + em_pct,
                w_avg_nodes, (w_avg_nodes > 1.0 ? 281098.0 / w_avg_nodes : 999.0),
                nodes_per_s, e2e_pps, proj_hours, s_sols, s_maxd,
                filt_s, hoist_s, solve_s, (double)eng.peak_vram_bytes / (1024.0 * 1024.0));
        fclose(fp);
        free_master_table(&mtC); v6_engine_free(&eng);
        return (s_sols == 0) ? 0 : 10;
    }

    /* ======================= MODE 5: --run-typeC-shard (Station 4 Equal-Work Shard Runner) ======================= */
    if (strcmp(argv[1], "--run-typeC-shard") == 0) {
        if (argc < 7) {
            fprintf(stderr, "Usage: %s --run-typeC-shard <perm_txt> <shard_id> <r_start> <r_end> <out_shard_json>\n", argv[0]);
            free_master_table(&mtC); v6_engine_free(&eng); return 1;
        }
        int shard_id = atoi(argv[3]);
        int r_start = atoi(argv[4]);
        int r_end = atoi(argv[5]);
        const char *out_json = argv[6];
        if (r_start < 0) r_start = 0;
        if (r_end >= mtC.canon.count) r_end = mtC.canon.count - 1;

        double ts0 = now_sec();
        double filt_s = 0.0, hoist_s = 0.0, solve_s = 0.0;
        unsigned long long tot_pairs = 0, tot_pg = 0, tot_br = 0, tot_em = 0, tot_dfs_p = 0, tot_nodes = 0;
        unsigned long long tot_dh[11] = {0};
        unsigned int tot_sols = 0, max_d = 0;
        int n_orbs = r_end - r_start + 1;

        for (int r = r_start; r <= r_end; r++) {
            int oi = mtC.perm_to_orig[r];
            TernRow r0 = mtC.canon.rows[oi];
            int nf = v6_filter_rp0_orbit(&eng, &mtC, r, 1, 1, 1, 1, &filt_s);
            if (nf <= 0) continue;
            v6_hoist_orbit_pool(&eng, pC, r0, 1, 1, NULL, 0, NULL, 0, &mtC, r, &hoist_s);
            V6GPUStats st = v6_solve_rp0_slice(&eng, pC, r0, eng.d_rp0_out_pos, eng.d_rp0_out_neg, nf, 1, 1, 1, 1, 0, &solve_s);
            tot_pairs += (unsigned long long)nf;
            tot_pg += st.pgraph_kills; tot_br += st.bridge_kills; tot_em += st.empty_slot_kills;
            tot_dfs_p += st.pairs_dfs; tot_nodes += st.dfs_nodes; tot_sols += st.solutions;
            if (st.max_depth > max_d) max_d = st.max_depth;
            for (int d = 0; d <= 10; d++) tot_dh[d] += st.depth_hits[d];
        }
        double wall = now_sec() - ts0;
        printf("[Shard %02d] ranks %d..%d (%d orbs): pairs=%llu pg=%llu br=%llu em=%llu dfs_p=%llu nodes=%llu sols=%u maxd=%u wall=%.2fs (%.1f p/s)\n",
               shard_id, r_start, r_end, n_orbs, tot_pairs, tot_pg, tot_br, tot_em, tot_dfs_p, tot_nodes,
               tot_sols, max_d, wall, (wall > 1e-6 ? (double)tot_pairs / wall : 0.0));
        fflush(stdout);

        FILE *fp = fopen(out_json, "w");
        fprintf(fp,
                "{\n"
                "  \"shard_id\": %d,\n"
                "  \"rank_start\": %d,\n"
                "  \"rank_end\": %d,\n"
                "  \"orbits_closed\": %d,\n"
                "  \"pairs_total\": %llu,\n"
                "  \"pgraph_kills\": %llu,\n"
                "  \"bridge_kills\": %llu,\n"
                "  \"empty_slot_kills\": %llu,\n"
                "  \"pairs_entered_dfs\": %llu,\n"
                "  \"dfs_nodes\": %llu,\n"
                "  \"max_depth\": %u,\n"
                "  \"solutions\": %u,\n"
                "  \"depth_hits\": [%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu],\n"
                "  \"rp0_filter_s\": %.3f,\n"
                "  \"hoist_s\": %.3f,\n"
                "  \"solve_s\": %.3f,\n"
                "  \"elapsed_s\": %.3f,\n"
                "  \"peak_vram_mib\": %.2f,\n"
                "  \"gpu_name\": \"%s\"\n"
                "}\n",
                shard_id, r_start, r_end, n_orbs, tot_pairs, tot_pg, tot_br, tot_em, tot_dfs_p,
                tot_nodes, max_d, tot_sols,
                tot_dh[0], tot_dh[1], tot_dh[2], tot_dh[3], tot_dh[4], tot_dh[5],
                tot_dh[6], tot_dh[7], tot_dh[8], tot_dh[9], tot_dh[10],
                filt_s, hoist_s, solve_s, wall, (double)eng.peak_vram_bytes / (1024.0 * 1024.0), prop.name);
        fclose(fp);
        free_master_table(&mtC); v6_engine_free(&eng);
        return (tot_sols == 0) ? 0 : 10;
    }

    free_master_table(&mtC); v6_engine_free(&eng);
    fprintf(stderr, "Unknown mode: %s\n", argv[1]);
    return 1;
}
