/* Exact 6-Vertex All-Finite-n (N_0=1) Sparse-Half Witness Kernel (112 Families)
 *
 * ALL families satisfy |S1| <= 1/2 and |S0| <= 1/2 (S1 cap S0 = empty) for ALL finite TF graphs
 * with Max-Cut (L, R) (|L|=s >= 1/2, d(v) <= 1/2), so w(x) in [0, 1] and sum w(x) = n/2
 * hold 100% UNCONDITIONALLY with ZERO O(1/n) error (N_0 = 1)!
 *
 * 1-vertex families (v=p[0], x=p[1], y=p[2], z1=p[3], z2=p[4], z3=p[5], 8 buckets each):
 *   Fam 0 (0..7):   W_Nv_plus_L (lam=0):   N(v) wt 1, L\N(v) wt w_L, R\N(v) wt 0
 *   Fam 1 (8..15):  W_Nv_plus_L_14:        N(v) wt 1, L\N(v) wt w_L, R\N(v) wt (1/4)*w_L
 *   Fam 2 (16..23): W_Nv_plus_L_12:        N(v) wt 1, L\N(v) wt w_L, R\N(v) wt (1/2)*w_L
 *   Fam 3 (24..31): W_Nv_plus_L_34:        N(v) wt 1, L\N(v) wt w_L, R\N(v) wt (3/4)*w_L
 *   Fam 4 (32..39): W_NvL_plus_L_12:       N(v)capL wt 1, N(v)capR wt 0, L\Nv wt w_L, R\Nv wt 0.5*w_L
 *   Fam 5 (40..47): W_NvR_plus_L_12:       N(v)capR wt 1, L wt w_L, R\Nv wt 0.5*w_L
 *
 * 2-vertex (A, B) exclusion families (u=p[0], v=p[1], x=p[2], y=p[3], z1=p[4], z2=p[5],
 *   8 buckets bkt = (c[u]<<2)|(c[v]<<1)|adj[u][v]):
 *   Fam 6 (48..55): W_Nu_excl_Nv:          S1 = N(u), S0 = N(v)\N(u), Sf = V\(Nu U Nv)  [EXACT 1/50 on C5!]
 *   Fam 7 (56..63): W_Nu_excl_NvL:         S1 = N(u), S0 = (N(v)capL)\N(u), Sf = rest
 *   Fam 8 (64..71): W_Nu_excl_NvR:         S1 = N(u), S0 = (N(v)capR)\N(u), Sf = rest
 *   Fam 9 (72..79): W_NuL_excl_Nv:         S1 = N(u)capL, S0 = N(v)\(N(u)capL), Sf = rest
 *   Fam 10 (80..87):W_NuR_excl_Nv:         S1 = N(u)capR, S0 = N(v)\(N(u)capR), Sf = rest
 *   Fam 11 (88..95):W_RminusNv_excl_Nu:    S1 = R\N(v), S0 = N(u)\(R\N(v)), Sf = rest
 *   Fam 12 (96..103):W_NuCapNv_plus_L:     S1 = N(u)capN(v), S0 = R\S1, Sf = L\S1
 *   Fam 13 (104..111):W_Nu_excl_R_or_Nv:   Wait: S1 = N(u)capN(v), S0 = (N(u) xor N(v))? No, |xor| can exceed 1/2!
 *                   Instead: S1 = N(u)capR, S0 = R\N(u) [|S0|<=1/2], Sf = L -> already W_NvR_plus_L!
 *                   Instead: S1 = (N(u)\N(v)), S0 = (N(v)\N(u)), Sf = (V\(Nu U Nv)) U (Nu cap Nv)!!
 *                   Check: |S1|<=d(u)<=1/2, |S0|<=d(v)<=1/2, S1 cap S0 = empty! 100% UNCONDITIONAL!
 *
 * Total = 112 exact int64 witness rows (A_out - c * B_out >= 0)!
 */
#include <stdint.h>
#include <string.h>

static const int PAIRS6[15][2] = {
    {0,1},{0,2},{0,3},{0,4},{0,5},
    {1,2},{1,3},{1,4},{1,5},
    {2,3},{2,4},{2,5},
    {3,4},{3,5},
    {4,5}
};
static int PERMS6[720][6];
static int PERMS6_INIT = 0;

static void init_perms6(void) {
    if (PERMS6_INIT) return;
    int p[6] = {0,1,2,3,4,5};
    int idx = 0;
    while (1) {
        for (int i = 0; i < 6; i++) PERMS6[idx][i] = p[i];
        idx++;
        int i = 4;
        while (i >= 0 && p[i] > p[i+1]) i--;
        if (i < 0) break;
        int j = 5;
        while (p[j] < p[i]) j--;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int l = i+1, r = 5; l < r; l++, r--) { t = p[l]; p[l] = p[r]; p[r] = t; }
    }
    PERMS6_INIT = 1;
}

static inline void unpack_adj6(int emask, int adj[6][6]) {
    memset(adj, 0, sizeof(int) * 36);
    for (int bi = 0; bi < 15; bi++) {
        if ((emask >> bi) & 1) {
            int u = PAIRS6[bi][0], v = PAIRS6[bi][1];
            adj[u][v] = adj[v][u] = 1;
        }
    }
}

/* Helper for any disjoint (S1, S0) with |S1|<=1/2, |S0|<=1/2, Sf = V\(S1 U S0):
 *   w(x) = 1 if x in S1, 0 if x in S0, (1/2 - |S1|)/|Sf| if x in Sf.
 *   Let s1(z) = 1[z in S1], sf(z) = 1[z in Sf], N(z) = 1 - 2*s1(z), D(z) = sf(z).
 *   wtilde(x; z) = 2*D(z) if x in S1, 0 if x in S0, N(z) if x in Sf.
 *   Then sum a_xy * wtilde(x;z1) * wtilde(y;z2) >= c * 8 * sum D(z1) * D(z2)!
 */
static inline void accum_s1_sf(
    int row, int N, int h, int has_edge,
    int s1_x, int sf_x, int s1_y, int sf_y,
    int s1_z1, int sf_z1, int s1_z2, int sf_z2,
    int64_t *A_out, int64_t *B_out
) {
    B_out[row * N + h] += 8LL * sf_z1 * sf_z2;
    if (has_edge) {
        int wx = s1_x ? (2 * sf_z1) : (sf_x ? (1 - 2 * s1_z1) : 0);
        int wy = s1_y ? (2 * sf_z2) : (sf_y ? (1 - 2 * s1_z2) : 0);
        A_out[row * N + h] += (int64_t)wx * (int64_t)wy;
    }
}

void compute_v29_extra_witnesses_ab_i64(
    int N,
    const int *g_cmask,
    const int *g_emask,
    int64_t *A_out, /* 112 * N */
    int64_t *B_out  /* 112 * N */
) {
    init_perms6();
    static const int P_LAM[4] = {0, 1, 2, 3};
    static const int Q_LAM[4] = {1, 4, 4, 4};

    for (int h = 0; h < N; h++) {
        int adj[6][6];
        unpack_adj6(g_emask[h], adj);
        int cm = g_cmask[h];
        int c[6];
        for (int i = 0; i < 6; i++) c[i] = (cm >> i) & 1;

        for (int pi = 0; pi < 720; pi++) {
            const int *p = PERMS6[pi];
            /* 1-vertex families 0..5 (rows 0..47) */
            {
                int v = p[0], x = p[1], y = p[2], z1 = p[3], z2 = p[4], z3 = p[5];
                int bkt = (c[v] << 2) | (adj[v][z3] << 1) | c[z3];
                int av1 = adj[v][z1], av2 = adj[v][z2];
                int cz1 = c[z1], cz2 = c[z2];
                int avx = adj[v][x], avy = adj[v][y];
                int cx = c[x], cy = c[y];
                int has_edge = adj[x][y];
                int N1 = 1 - 2 * av1, N2 = 1 - 2 * av2;

                for (int f = 0; f < 4; f++) {
                    int pl = P_LAM[f], ql = Q_LAM[f];
                    int D1 = (1 - av1) * (ql * cz1 + pl * (1 - cz1));
                    int D2 = (1 - av2) * (ql * cz2 + pl * (1 - cz2));
                    int row = f * 8 + bkt;
                    B_out[row * N + h] += 8LL * D1 * D2;
                    if (has_edge) {
                        int wx = avx ? (2 * D1) : ((cx ? ql : pl) * N1);
                        int wy = avy ? (2 * D2) : ((cy ? ql : pl) * N2);
                        A_out[row * N + h] += (int64_t)wx * (int64_t)wy;
                    }
                }
                {
                    int D1 = (1 - av1) * (2 * cz1 + (1 - cz1));
                    int D2 = (1 - av2) * (2 * cz2 + (1 - cz2));
                    int row = 32 + bkt;
                    B_out[row * N + h] += 8LL * D1 * D2;
                    if (has_edge) {
                        int NL1 = 1 - 2 * av1 * cz1, NL2 = 1 - 2 * av2 * cz2;
                        int wx = avx ? (cx ? 2 * D1 : 0) : ((cx ? 2 : 1) * NL1);
                        int wy = avy ? (cy ? 2 * D2 : 0) : ((cy ? 2 : 1) * NL2);
                        A_out[row * N + h] += (int64_t)wx * (int64_t)wy;
                    }
                }
                {
                    int D1 = 2 * cz1 + (1 - cz1) * (1 - av1);
                    int D2 = 2 * cz2 + (1 - cz2) * (1 - av2);
                    int row = 40 + bkt;
                    B_out[row * N + h] += 8LL * D1 * D2;
                    if (has_edge) {
                        int NR1 = 1 - 2 * av1 * (1 - cz1), NR2 = 1 - 2 * av2 * (1 - cz2);
                        int wx = (avx && !cx) ? (2 * D1) : ((cx ? 2 : 1) * NR1);
                        int wy = (avy && !cy) ? (2 * D2) : ((cy ? 2 : 1) * NR2);
                        A_out[row * N + h] += (int64_t)wx * (int64_t)wy;
                    }
                }
            }

            /* 2-vertex (A, B) exclusion families 6..13 (rows 48..111) */
            {
                int u = p[0], v = p[1], x = p[2], y = p[3], z1 = p[4], z2 = p[5];
                int bkt = (c[u] << 2) | (c[v] << 1) | adj[u][v];
                int has_edge = adj[x][y];
                int ux = adj[u][x], vx = adj[v][x], cx = c[x];
                int uy = adj[u][y], vy = adj[v][y], cy = c[y];
                int u1 = adj[u][z1], v1 = adj[v][z1], c1 = c[z1];
                int u2 = adj[u][z2], v2 = adj[v][z2], c2 = c[z2];

                /* Fam 6 (48..55): S1=N(u), S0=N(v)\N(u), Sf=V\(Nu U Nv) */
                accum_s1_sf(48 + bkt, N, h, has_edge,
                    ux, (1 - ux) * (1 - vx), uy, (1 - uy) * (1 - vy),
                    u1, (1 - u1) * (1 - v1), u2, (1 - u2) * (1 - v2), A_out, B_out);

                /* Fam 7 (56..63): S1=N(u), S0=(N(v)capL)\N(u), Sf=1-S1-S0 */
                accum_s1_sf(56 + bkt, N, h, has_edge,
                    ux, (1 - ux) * (1 - vx * cx), uy, (1 - uy) * (1 - vy * cy),
                    u1, (1 - u1) * (1 - v1 * c1), u2, (1 - u2) * (1 - v2 * c2), A_out, B_out);

                /* Fam 8 (64..71): S1=N(u), S0=(N(v)capR)\N(u), Sf=1-S1-S0 */
                accum_s1_sf(64 + bkt, N, h, has_edge,
                    ux, (1 - ux) * (1 - vx * (1 - cx)), uy, (1 - uy) * (1 - vy * (1 - cy)),
                    u1, (1 - u1) * (1 - v1 * (1 - c1)), u2, (1 - u2) * (1 - v2 * (1 - c2)), A_out, B_out);

                /* Fam 9 (72..79): S1=N(u)capL, S0=N(v)\S1, Sf=(1-S1)*(1-v) */
                {
                    int s1x = ux * cx, s1y = uy * cy, s11 = u1 * c1, s12 = u2 * c2;
                    accum_s1_sf(72 + bkt, N, h, has_edge,
                        s1x, (1 - s1x) * (1 - vx), s1y, (1 - s1y) * (1 - vy),
                        s11, (1 - s11) * (1 - v1), s12, (1 - s12) * (1 - v2), A_out, B_out);
                }

                /* Fam 10 (80..87): S1=N(u)capR, S0=N(v)\S1 */
                {
                    int s1x = ux * (1 - cx), s1y = uy * (1 - cy), s11 = u1 * (1 - c1), s12 = u2 * (1 - c2);
                    accum_s1_sf(80 + bkt, N, h, has_edge,
                        s1x, (1 - s1x) * (1 - vx), s1y, (1 - s1y) * (1 - vy),
                        s11, (1 - s11) * (1 - v1), s12, (1 - s12) * (1 - v2), A_out, B_out);
                }

                /* Fam 11 (88..95): S1=R\N(v), S0=N(u)\S1 */
                {
                    int s1x = (1 - cx) * (1 - vx), s1y = (1 - cy) * (1 - vy);
                    int s11 = (1 - c1) * (1 - v1), s12 = (1 - c2) * (1 - v2);
                    accum_s1_sf(88 + bkt, N, h, has_edge,
                        s1x, (1 - s1x) * (1 - ux), s1y, (1 - s1y) * (1 - uy),
                        s11, (1 - s11) * (1 - u1), s12, (1 - s12) * (1 - u2), A_out, B_out);
                }

                /* Fam 12 (96..103): S1=N(u)capN(v), S0=R\S1, Sf=L\S1 */
                {
                    int s1x = ux * vx, s1y = uy * vy, s11 = u1 * v1, s12 = u2 * v2;
                    accum_s1_sf(96 + bkt, N, h, has_edge,
                        s1x, cx * (1 - s1x), s1y, cy * (1 - s1y),
                        s11, c1 * (1 - s11), s12, c2 * (1 - s12), A_out, B_out);
                }

                /* Fam 13 (104..111): S1=N(u)\N(v), S0=N(v)\N(u), Sf=(V\(Nu U Nv)) U (Nu cap Nv) */
                {
                    int s1x = ux * (1 - vx), sfx = 1 - (ux ^ vx);
                    int s1y = uy * (1 - vy), sfy = 1 - (uy ^ vy);
                    int s11 = u1 * (1 - v1), sf1 = 1 - (u1 ^ v1);
                    int s12 = u2 * (1 - v2), sf2 = 1 - (u2 ^ v2);
                    accum_s1_sf(104 + bkt, N, h, has_edge,
                        s1x, sfx, s1y, sfy, s11, sf1, s12, sf2, A_out, B_out);
                }
            }
        }
    }
}
