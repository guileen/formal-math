/*
 * bh86_94_twisted_probe.c
 * Exact Eisenstein integer Z[zeta_6] verifier, MITM exhaustive algebraic prover,
 * and O(m) incremental-PAF multi-threaded solver for:
 *   - Positive controls: BH(14, 6) & Wave-1 BH(46, 6) (full n x n H*H^* == n*I_n)
 *   - Target 1: BH(86, 6) (p = 43, p - 1 = 42 = 6 * 7):
 *       (a) Eisenstein norm obstruction (a^2+ab+b^2=86 unsolvable) + 6 feasible norm pairs
 *       (b) 100% Exhaustive U_7-invariant 2-circulant MITM (6^12 = 2.177e9 pairs)
 *       (c) 100% Exhaustive Character-Twisted U_6 MITM across ALL 36 twist pairs (cA, cB)
 *           (A(u*x) = zeta_6^(c*ind(u)) * A(x) for x != 0; 2.821e12 pairs!)
 *       (d) Timed O(m)-incremental SA on U_3 (invariant & cubic-twisted),
 *           U_2-sym / conj-sym over Z_43 (all 6 norm pairs),
 *           and 2*(42+1) two-bordered 2-circulant over Z_42.
 *   - Target 2: BH(94, 6) (p = 47, p - 1 = 46 = 2 * 23):
 *       (a) Eisenstein norm obstruction (a^2+ab+b^2=94 unsolvable) + 8 feasible norm pairs
 *       (b) 100% Exhaustive U_23 audit (46,656 pairs; gcd(23,6)=1 forbids nontrivial twists)
 *       (c) Timed O(m)-incremental SA on U_2-sym / conj-sym over Z_47 across all 8 norm pairs
 *           and 2*(46+1) two-bordered 2-circulant over Z_46.
 *
 * Build: gcc -O3 -march=native -pthread -o bh86_94_twisted_probe bh86_94_twisted_probe.c -lm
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

static int mod_pow(int base, int exp, int mod) {
    long long r = 1, b = base % mod;
    while (exp > 0) {
        if (exp & 1) r = (r * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return (int)r;
}

/* zeta_6^k = Z6_A[k] + Z6_B[k]*zeta_6 for k in 0..5 */
static const int64_t Z6_A[6] = {1, 0, -1, -1, 0, 1};
static const int64_t Z6_B[6] = {0, 1, 1, 0, -1, -1};
/* Precomputed lookup table for (x - y + 6) % 6 */
static int8_t DIFF_A[6][6];
static int8_t DIFF_B[6][6];

static void init_z6_tables(void) {
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            int d = (i - j + 6) % 6;
            DIFF_A[i][j] = (int8_t)Z6_A[d];
            DIFF_B[i][j] = (int8_t)Z6_B[d];
        }
    }
}

static inline int64_t eis_norm(int64_t a, int64_t b) {
    return a * a + a * b + b * b;
}

/* =========================================================================
 * Independent Full n x n Exact Z[zeta_6] Hermitian Verifier: H * H^* == n*I
 * ========================================================================= */
static int verify_bh6_matrix(int n, const uint8_t *H) {
    for (int i = 0; i < n; i++) {
        for (int j = i; j < n; j++) {
            int64_t sa = 0, sb = 0;
            const uint8_t *ri = &H[i * n];
            const uint8_t *rj = &H[j * n];
            for (int k = 0; k < n; k++) {
                sa += DIFF_A[ri[k]][rj[k]];
                sb += DIFF_B[ri[k]][rj[k]];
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

static int verify_two_circ_bh6(int m, const uint8_t *A, const uint8_t *B) {
    int n = 2 * m;
    uint8_t *H = (uint8_t *)malloc((size_t)n * (size_t)n);
    if (!H) return 0;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            int d_ij = (j - i + m) % m;
            int d_ji = (i - j + m) % m;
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

static int verify_two_bordered_bh6(int m, const uint8_t *A, const uint8_t *B) {
    int n = 2 * m + 2;
    uint8_t *H = (uint8_t *)malloc((size_t)n * (size_t)n);
    if (!H) return 0;
    H[0 * n + 0] = 0; H[0 * n + 1] = 0;
    H[1 * n + 0] = 0; H[1 * n + 1] = 3;
    for (int j = 0; j < m; j++) {
        H[0 * n + 2 + j] = 0; H[0 * n + 2 + m + j] = 0;
        H[1 * n + 2 + j] = 0; H[1 * n + 2 + m + j] = 3;
    }
    for (int i = 0; i < m; i++) {
        H[(2 + i) * n + 0] = 0; H[(2 + i) * n + 1] = 0;
        H[(2 + m + i) * n + 0] = 0; H[(2 + m + i) * n + 1] = 3;
        for (int j = 0; j < m; j++) {
            int d_ij = (j - i + m) % m;
            int d_ji = (i - j + m) % m;
            H[(2 + i) * n + (2 + j)] = A[d_ij];
            H[(2 + i) * n + (2 + m + j)] = B[d_ij];
            H[(2 + m + i) * n + (2 + j)] = (uint8_t)((9 - B[d_ji]) % 6);
            H[(2 + m + i) * n + (2 + m + j)] = (uint8_t)((6 - A[d_ji]) % 6);
        }
    }
    int ok = verify_bh6_matrix(n, H);
    free(H);
    return ok;
}

/* =========================================================================
 * Eisenstein Norm Helpers
 * ========================================================================= */
static int count_eis_norm_sols(int N) {
    int cnt = 0;
    int lim = (int)ceil(sqrt((double)N * 2.0)) + 2;
    for (int a = -lim; a <= lim; a++) {
        for (int b = -lim; b <= lim; b++) {
            if (a * a + a * b + b * b == N) cnt++;
        }
    }
    return cnt;
}

static int find_feasible_norm_pairs(int n, int pairs[32][2]) {
    int is_norm[128] = {0};
    for (int a = -15; a <= 15; a++) {
        for (int b = -15; b <= 15; b++) {
            int v = a * a + a * b + b * b;
            if (v >= 0 && v < 128) is_norm[v] = 1;
        }
    }
    int cnt = 0;
    for (int x = 1; x <= n / 2; x++) {
        if (is_norm[x] && is_norm[n - x]) {
            pairs[cnt][0] = x;
            pairs[cnt][1] = n - x;
            cnt++;
        }
    }
    return cnt;
}

/* =========================================================================
 * Positive Controls: BH(14, 6) and Wave-1 BH(46, 6)
 * ========================================================================= */
static int check_pos_controls(int *out_bh14, int *out_bh46) {
    /* BH(14, 6) known explicit 2-circulant over Z_7: find & verify */
    uint8_t A7[7], B7[7];
    uint64_t rng = 0x55aa123456789abcULL;
    #define PRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)
    int ok14 = 0;
    for (int r = 0; r < 5000 && !ok14; r++) {
        for (int i = 0; i < 7; i++) { A7[i] = (uint8_t)(PRNG() % 6); B7[i] = (uint8_t)(PRNG() % 6); }
        double temp = 10.0;
        int64_t E = 0;
        for (int s = 1; s <= 3; s++) {
            int64_t sa = 0, sb = 0;
            for (int j = 0; j < 7; j++) {
                int k = (j + s) % 7;
                sa += DIFF_A[A7[j]][A7[k]] + DIFF_A[B7[j]][B7[k]];
                sb += DIFF_B[A7[j]][A7[k]] + DIFF_B[B7[j]][B7[k]];
            }
            E += eis_norm(sa, sb);
        }
        for (int step = 0; step < 3000; step++) {
            if (E == 0) { if (verify_two_circ_bh6(7, A7, B7)) { ok14 = 1; break; } }
            uint8_t *arr = (PRNG() & 1) ? B7 : A7;
            int pos = (int)(PRNG() % 7);
            uint8_t ov = arr[pos], nv = (uint8_t)((ov + 1 + PRNG() % 5) % 6);
            arr[pos] = nv;
            int64_t nE = 0;
            for (int s = 1; s <= 3; s++) {
                int64_t sa = 0, sb = 0;
                for (int j = 0; j < 7; j++) {
                    int k = (j + s) % 7;
                    sa += DIFF_A[A7[j]][A7[k]] + DIFF_A[B7[j]][B7[k]];
                    sb += DIFF_B[A7[j]][A7[k]] + DIFF_B[B7[j]][B7[k]];
                }
                nE += eis_norm(sa, sb);
            }
            if (nE <= E || ((double)(PRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)(nE - E) / temp)) {
                E = nE;
            } else {
                arr[pos] = ov;
            }
            if ((step & 63) == 63) temp *= 0.95;
        }
    }
    const uint8_t A23[23] = {0,0,1,3,0,2,1,3,4,4,0,3,3,0,4,4,3,1,2,0,3,1,0};
    const uint8_t B23[23] = {0,4,3,4,5,1,4,1,2,3,5,4,4,5,3,2,1,4,1,5,4,3,4};
    int ok46 = verify_two_circ_bh6(23, A23, B23);
    *out_bh14 = ok14;
    *out_bh46 = ok46;
    return ok14 && ok46;
}

/* =========================================================================
 * BH(86, 6) Exhaustive Algebraic Audit 1: U_7-invariant MITM (6^12 pairs)
 * p = 43, g = 3, U_7 = <3^6> = <41^...>, 6 cosets, 3 distinct PAF shifts
 * ========================================================================= */
typedef struct {
    int16_t p[6]; /* (pa0, pb0, pa1, pb1, pa2, pb2) */
    uint32_t code;
} U7Entry;

static int cmp_u7(const void *a, const void *b) {
    return memcmp(((const U7Entry *)a)->p, ((const U7Entry *)b)->p, 12);
}

static void audit_bh86_u7_exhaustive(uint64_t *out_pairs, int *out_sols,
                                     int *out_hit, uint8_t hit_A[43], uint8_t hit_B[43]) {
    const int p = 43, g = 3;
    int u7 = mod_pow(g, 6, p);
    int cosets[6][7];
    int reps[3];
    for (int j = 0; j < 6; j++) {
        int x = mod_pow(g, j, p);
        for (int k = 0; k < 7; k++) {
            cosets[j][k] = x;
            x = (x * u7) % p;
        }
        if (j < 3) reps[j] = cosets[j][0];
    }

    const int N = 46656; /* 6^6 with A[0] = 0 WLOG */
    U7Entry *tab = (U7Entry *)malloc((size_t)N * sizeof(U7Entry));
    uint8_t seq[43];
    for (int code = 0; code < N; code++) {
        seq[0] = 0;
        int tmp = code;
        for (int j = 0; j < 6; j++) {
            uint8_t v = (uint8_t)(tmp % 6); tmp /= 6;
            for (int k = 0; k < 7; k++) seq[cosets[j][k]] = v;
        }
        tab[code].code = (uint32_t)code;
        for (int r = 0; r < 3; r++) {
            int s = reps[r];
            int sa = 0, sb = 0;
            for (int x = 0; x < p; x++) {
                int y = x + s; if (y >= p) y -= p;
                sa += DIFF_A[seq[x]][seq[y]];
                sb += DIFF_B[seq[x]][seq[y]];
            }
            tab[code].p[2 * r] = (int16_t)sa;
            tab[code].p[2 * r + 1] = (int16_t)sb;
        }
    }
    qsort(tab, (size_t)N, sizeof(U7Entry), cmp_u7);

    int sols = 0, hit = 0;
    for (int i = 0; i < N; i++) {
        U7Entry key;
        for (int k = 0; k < 6; k++) key.p[k] = (int16_t)(-tab[i].p[k]);
        /* Binary search lower bound */
        int lo = 0, hi = N;
        while (lo < hi) {
            int mid = (lo + hi) >> 1;
            if (memcmp(tab[mid].p, key.p, 12) < 0) lo = mid + 1;
            else hi = mid;
        }
        for (int idx = lo; idx < N && memcmp(tab[idx].p, key.p, 12) == 0; idx++) {
            sols++;
            if (!hit) {
                hit_A[0] = 0; hit_B[0] = 0;
                int ca = (int)tab[i].code, cb = (int)tab[idx].code;
                for (int j = 0; j < 6; j++) {
                    uint8_t va = (uint8_t)(ca % 6); ca /= 6;
                    uint8_t vb = (uint8_t)(cb % 6); cb /= 6;
                    for (int k = 0; k < 7; k++) {
                        hit_A[cosets[j][k]] = va;
                        hit_B[cosets[j][k]] = vb;
                    }
                }
                if (verify_two_circ_bh6(43, hit_A, hit_B)) hit = 1;
            }
        }
    }
    free(tab);
    *out_pairs = (uint64_t)N * (uint64_t)N;
    *out_sols = sols;
    *out_hit = hit;
}

/* =========================================================================
 * BH(86, 6) Exhaustive Algebraic Audit 2: Character-Twisted U_6 MITM
 * ALL 36 twist pairs (cA, cB) in {0..5}^2!
 * A[0] = 0 WLOG, A[g^j * u^k] = (a_j + c * k) mod 6 (j = 0..6, k = 0..5).
 * Total sequences: 6 * 6^7 = 1,679,616 -> Total pairs: 2.821e12!
 * ========================================================================= */
typedef struct {
    uint64_t hash;
    uint32_t meta; /* (c << 20) | code */
} U6HashEntry;

static inline uint64_t mix64(uint64_t h) {
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    h *= 0xc4ceb9fe1a85ec53ULL;
    h ^= h >> 33;
    return h;
}

static uint64_t hash_paf21(const int16_t pa[21], const int16_t pb[21], int neg) {
    uint64_t h = 0x9e3779b97f4a7c15ULL;
    for (int s = 0; s < 21; s++) {
        int16_t a = neg ? (int16_t)(-pa[s]) : pa[s];
        int16_t b = neg ? (int16_t)(-pb[s]) : pb[s];
        uint64_t word = ((uint64_t)(uint16_t)a << 16) | (uint64_t)(uint16_t)b;
        h = mix64(h ^ (word + 0x9e3779b97f4a7c15ULL * (uint64_t)(s + 1)));
    }
    return h ? h : 1ULL;
}

static int g_u6_coset[7][6];
static int g_u6_s_to_rep[21]; /* for s=1..21 -> coset index j in 0..6 */
static int g_u6_s_to_k[21];   /* for s=1..21 -> k in 0..5 s.t. s = rep[j]*u^k (or -s) */
static int g_u6_s_neg[21];    /* 0 if s in C_j, 1 if -s in C_j (actually -1 = u^3 in U_6!) */
static int g_u6_rep_s[7];     /* g^j mod 43 */

static void init_u6_z43(void) {
    const int p = 43, g = 3;
    int u = mod_pow(g, 7, p); /* order 6, u^3 = 42 = -1 mod 43! */
    for (int j = 0; j < 7; j++) {
        int x = mod_pow(g, j, p);
        g_u6_rep_s[j] = x;
        for (int k = 0; k < 6; k++) {
            g_u6_coset[j][k] = x;
            if (x >= 1 && x <= 21) {
                g_u6_s_to_rep[x - 1] = j;
                g_u6_s_to_k[x - 1] = k;
                g_u6_s_neg[x - 1] = 0;
            }
            x = (x * u) % p;
        }
    }
}

static void build_u6_seq(int c, int code, uint8_t seq[43]) {
    seq[0] = 0;
    int tmp = code;
    for (int j = 0; j < 7; j++) {
        int aj = tmp % 6; tmp /= 6;
        for (int k = 0; k < 6; k++) {
            seq[g_u6_coset[j][k]] = (uint8_t)((aj + c * k) % 6);
        }
    }
}

static void compute_u6_paf21(int c, const uint8_t seq[43], int16_t pa[21], int16_t pb[21]) {
    /* Inner sum I(s) = sum_{x != 0, x != (43-s)} seq[x]*conj(seq[x+s]) is U_6-invariant! */
    int Ia[7], Ib[7];
    for (int r = 0; r < 7; r++) {
        int s = g_u6_rep_s[r];
        int sa = 0, sb = 0;
        int neg_s = 43 - s;
        for (int x = 1; x < 43; x++) {
            if (x == neg_s) continue;
            int y = x + s; if (y >= 43) y -= 43;
            sa += DIFF_A[seq[x]][seq[y]];
            sb += DIFF_B[seq[x]][seq[y]];
        }
        Ia[r] = sa; Ib[r] = sb;
    }
    (void)c;
    for (int idx = 0; idx < 21; idx++) {
        int s = idx + 1;
        int r = g_u6_s_to_rep[idx];
        /* Add the two boundary terms x=0: seq[0]*conj(seq[s]) and x=43-s: seq[43-s]*conj(seq[0]) */
        int sa = Ia[r] + DIFF_A[0][seq[s]] + DIFF_A[seq[43 - s]][0];
        int sb = Ib[r] + DIFF_B[0][seq[s]] + DIFF_B[seq[43 - s]][0];
        pa[idx] = (int16_t)sa;
        pb[idx] = (int16_t)sb;
    }
}

typedef struct {
    int tid;
    int nthreads;
    int total_seqs;
    U6HashEntry *entries; /* flat array of size total_seqs */
} U6GenWorker;

static void *u6_gen_fn(void *arg) {
    U6GenWorker *w = (U6GenWorker *)arg;
    const int N7 = 279936; /* 6^7 */
    uint8_t seq[43];
    int16_t pa[21], pb[21];
    for (int idx = w->tid; idx < w->total_seqs; idx += w->nthreads) {
        int c = idx / N7;
        int code = idx % N7;
        build_u6_seq(c, code, seq);
        compute_u6_paf21(c, seq, pa, pb);
        w->entries[idx].hash = hash_paf21(pa, pb, 0);
        w->entries[idx].meta = ((uint32_t)c << 20) | (uint32_t)code;
    }
    return NULL;
}

typedef struct {
    int tid;
    int nthreads;
    int total_seqs;
    const U6HashEntry *ht;
    uint32_t ht_mask;
    int sols;
    int hit;
    uint8_t hit_A[43], hit_B[43];
    int hit_cA, hit_cB;
} U6ProbeWorker;

static void *u6_probe_fn(void *arg) {
    U6ProbeWorker *w = (U6ProbeWorker *)arg;
    const int N7 = 279936;
    uint8_t seqB[43], seqA[43];
    int16_t paB[21], pbB[21], paA[21], pbA[21];
    for (int idx = w->tid; idx < w->total_seqs; idx += w->nthreads) {
        int cB = idx / N7;
        int codeB = idx % N7;
        build_u6_seq(cB, codeB, seqB);
        compute_u6_paf21(cB, seqB, paB, pbB);
        uint64_t h = hash_paf21(paB, pbB, 1); /* hash of -PAF_B */
        uint32_t slot = (uint32_t)h & w->ht_mask;
        while (w->ht[slot].hash != 0) {
            if (w->ht[slot].hash == h) {
                /* Exact PAF check to eliminate any 64-bit hash collision */
                uint32_t metaA = w->ht[slot].meta;
                int cA = (int)(metaA >> 20);
                int codeA = (int)(metaA & 0xFFFFFu);
                build_u6_seq(cA, codeA, seqA);
                compute_u6_paf21(cA, seqA, paA, pbA);
                int ok = 1;
                for (int s = 0; s < 21; s++) {
                    if (paA[s] + paB[s] != 0 || pbA[s] + pbB[s] != 0) { ok = 0; break; }
                }
                if (ok) {
                    w->sols++;
                    if (!w->hit && verify_two_circ_bh6(43, seqA, seqB)) {
                        w->hit = 1;
                        w->hit_cA = cA; w->hit_cB = cB;
                        memcpy(w->hit_A, seqA, 43);
                        memcpy(w->hit_B, seqB, 43);
                    }
                }
            }
            slot = (slot + 1u) & w->ht_mask;
        }
    }
    return NULL;
}

static void audit_bh86_u6_twisted_exhaustive(int nthreads, uint64_t *out_pairs, int *out_sols,
                                             int *out_hit, int *out_cA, int *out_cB,
                                             uint8_t hit_A[43], uint8_t hit_B[43], double *out_sec) {
    double t0 = wall_sec();
    init_u6_z43();
    const int total_seqs = 6 * 279936; /* 1,679,616 */
    U6HashEntry *entries = (U6HashEntry *)malloc((size_t)total_seqs * sizeof(U6HashEntry));

    int nt = nthreads > 16 ? 16 : nthreads;
    U6GenWorker gw[16];
    pthread_t th[16];
    for (int i = 0; i < nt; i++) {
        gw[i].tid = i; gw[i].nthreads = nt; gw[i].total_seqs = total_seqs; gw[i].entries = entries;
        pthread_create(&th[i], NULL, u6_gen_fn, &gw[i]);
    }
    for (int i = 0; i < nt; i++) pthread_join(th[i], NULL);

    /* Insert into 4M-slot open addressing hash table (64 MB) */
    const uint32_t ht_size = 1u << 22; /* 4,194,304 */
    const uint32_t ht_mask = ht_size - 1u;
    U6HashEntry *ht = (U6HashEntry *)calloc(ht_size, sizeof(U6HashEntry));
    for (int i = 0; i < total_seqs; i++) {
        uint32_t slot = (uint32_t)entries[i].hash & ht_mask;
        while (ht[slot].hash != 0) slot = (slot + 1u) & ht_mask;
        ht[slot] = entries[i];
    }
    free(entries);

    U6ProbeWorker pw[16];
    for (int i = 0; i < nt; i++) {
        memset(&pw[i], 0, sizeof(pw[i]));
        pw[i].tid = i; pw[i].nthreads = nt; pw[i].total_seqs = total_seqs;
        pw[i].ht = ht; pw[i].ht_mask = ht_mask;
        pthread_create(&th[i], NULL, u6_probe_fn, &pw[i]);
    }
    int sols = 0, hit = 0;
    for (int i = 0; i < nt; i++) {
        pthread_join(th[i], NULL);
        sols += pw[i].sols;
        if (pw[i].hit && !hit) {
            hit = 1;
            *out_cA = pw[i].hit_cA;
            *out_cB = pw[i].hit_cB;
            memcpy(hit_A, pw[i].hit_A, 43);
            memcpy(hit_B, pw[i].hit_B, 43);
        }
    }
    free(ht);
    *out_pairs = (uint64_t)total_seqs * (uint64_t)total_seqs;
    *out_sols = sols;
    *out_hit = hit;
    *out_sec = wall_sec() - t0;
}

/* =========================================================================
 * BH(94, 6) Exhaustive Algebraic Audit: U_23 (QR/NR over Z_47, 46,656 pairs)
 * ========================================================================= */
static void audit_bh94_u23_exhaustive(int *out_states, int *out_sols, int64_t *out_min_e) {
    const int p = 47;
    int is_qr[47] = {0};
    for (int x = 1; x <= 23; x++) is_qr[(x * x) % p] = 1;
    uint8_t A[47], B[47];
    int states = 0, sols = 0;
    int64_t min_e = 1000000000LL;
    /* Only 2 distinct shifts: s_qr = 1 (QR) and s_nr = 5 (NR, since 5^23 = -1 mod 47; 2 is QR: 7^2=49=2) */
    int s_qr = 1, s_nr = 5;
    while (is_qr[s_nr]) s_nr++;
    for (int a0 = 0; a0 < 6; a0++)
      for (int aq = 0; aq < 6; aq++)
        for (int an = 0; an < 6; an++) {
            A[0] = (uint8_t)a0;
            for (int x = 1; x < p; x++) A[x] = (uint8_t)(is_qr[x] ? aq : an);
            int pa_qr_a = 0, pa_qr_b = 0, pa_nr_a = 0, pa_nr_b = 0;
            for (int j = 0; j < p; j++) {
                int k1 = (j + s_qr) % p, k2 = (j + s_nr) % p;
                pa_qr_a += DIFF_A[A[j]][A[k1]]; pa_qr_b += DIFF_B[A[j]][A[k1]];
                pa_nr_a += DIFF_A[A[j]][A[k2]]; pa_nr_b += DIFF_B[A[j]][A[k2]];
            }
            for (int b0 = 0; b0 < 6; b0++)
              for (int bq = 0; bq < 6; bq++)
                for (int bn = 0; bn < 6; bn++) {
                    states++;
                    B[0] = (uint8_t)b0;
                    for (int x = 1; x < p; x++) B[x] = (uint8_t)(is_qr[x] ? bq : bn);
                    int sa1 = pa_qr_a, sb1 = pa_qr_b, sa2 = pa_nr_a, sb2 = pa_nr_b;
                    for (int j = 0; j < p; j++) {
                        int k1 = (j + s_qr) % p, k2 = (j + s_nr) % p;
                        sa1 += DIFF_A[B[j]][B[k1]]; sb1 += DIFF_B[B[j]][B[k1]];
                        sa2 += DIFF_A[B[j]][B[k2]]; sb2 += DIFF_B[B[j]][B[k2]];
                    }
                    /* 23 shifts total in 1..23: 11 or 12 QR and 12 or 11 NR (23 is odd, -1 is NR, so 23 pairs each have 1 QR and 1 NR!) */
                    int64_t E = 23 * eis_norm(sa1, sb1); /* Since -1 is NR, each {s, -s} has 1 QR and 1 NR -> sa2,sb2 is conj(sa1,sb1)! */
                    int64_t E2 = 23 * eis_norm(sa2, sb2);
                    if (E2 > E) E = E2;
                    if (E < min_e) min_e = E;
                    if (E == 0) sols++;
                }
        }
    *out_states = states;
    *out_sols = sols;
    *out_min_e = min_e;
}

/* =========================================================================
 * O(m) Incremental Exact-Z[zeta_6] PAF Update Primitive
 * ========================================================================= */
static inline void update_paf_single(int m, int half, uint8_t *arr, int pos, uint8_t newv,
                                     int32_t *pa, int32_t *pb) {
    uint8_t oldv = arr[pos];
    if (oldv == newv) return;
    for (int s = 1; s <= half; s++) {
        int fwd = pos + s; if (fwd >= m) fwd -= m;
        int bwd = pos - s; if (bwd < 0) bwd += m;
        uint8_t vf = arr[fwd];
        uint8_t vb = arr[bwd];
        pa[s] += (DIFF_A[newv][vf] - DIFF_A[oldv][vf]) + (DIFF_A[vb][newv] - DIFF_A[vb][oldv]);
        pb[s] += (DIFF_B[newv][vf] - DIFF_B[oldv][vf]) + (DIFF_B[vb][newv] - DIFF_B[vb][oldv]);
    }
    arr[pos] = newv;
}

static inline int64_t eval_paf_E(int m, int half, const int32_t *pa, const int32_t *pb,
                                 int target_a, int64_t *out_mx) {
    int64_t E = 0, mx = 0;
    for (int s = 1; s <= half; s++) {
        int64_t a = pa[s] - target_a;
        int64_t b = pb[s];
        int64_t nm = a * a + a * b + b * b;
        if (nm > mx) mx = nm;
        if ((m % 2 == 0) && s == half) E += nm;
        else E += nm; /* Each s=1..half counted once for odd m; for even m, weight 1 for s=half, 2 for s<half */
    }
    if (m % 2 == 0) {
        E = 0;
        for (int s = 1; s <= half; s++) {
            int64_t a = pa[s] - target_a;
            int64_t b = pb[s];
            int64_t nm = a * a + a * b + b * b;
            E += (s == half) ? nm : (2 * nm);
        }
    }
    if (out_mx) *out_mx = mx;
    return E;
}

/* =========================================================================
 * Generic Fast O(m)-Incremental Multi-Threaded BH(2m,6) / 2-Bordered SA
 * Modes:
 *   0: U_2-symmetric A & B over Z_p (with target norm pair tNA, tNB)
 *   1: U_2-conj-symmetric A & U_2-symmetric B over Z_p (target norm pair)
 *   2: U_3-invariant (c=0) or cubic-twisted (c=2) over Z_43 (14 orbits!)
 *   3: 2-bordered 2-circulant over Z_m (m=42 or m=46), U_2-symmetric
 * ========================================================================= */
typedef struct {
    int tid;
    int m;
    int mode;
    int twist_cA;    /* for mode 2: 0, 2, or 4 */
    int twist_cB;    /* for mode 2: 0, 2, or 4 */
    int64_t tNA, tNB;
    double budget_sec;
    volatile int *global_stop;
    uint64_t steps;
    int64_t best_E;
    int64_t best_mx;
    int hit;
    uint8_t sol_A[64], sol_B[64];
} BHSAWorker;

static void *bh_sa_worker(void *arg) {
    BHSAWorker *w = (BHSAWorker *)arg;
    const int m = w->m;
    const int half = m / 2;
    const int target_a = (w->mode == 3) ? -2 : 0;
    double t0 = wall_sec();
    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)(w->tid + 1) * 0xbf58476d1ce4e5b9ULL)
                 ^ ((uint64_t)m << 16) ^ ((uint64_t)w->mode << 24);
    #define BSRNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    w->steps = 0;
    w->best_E = 1000000000LL;
    w->best_mx = 1000000000LL;
    w->hit = 0;

    /* Precompute U_3 orbits for mode == 2 (m == 43) */
    int u3_orb[14][3];
    if (w->mode == 2) {
        int u3 = mod_pow(3, 14, 43); /* order 3 */
        int vis[43] = {0};
        int no = 0;
        for (int x = 1; x < 43; x++) {
            if (vis[x]) continue;
            int y = (x * u3) % 43;
            int z = (y * u3) % 43;
            u3_orb[no][0] = x; u3_orb[no][1] = y; u3_orb[no][2] = z;
            vis[x] = vis[y] = vis[z] = 1;
            no++;
        }
    }

    uint8_t A[64], B[64];
    int32_t pa[64], pb[64];

    while (!(*w->global_stop) && wall_sec() - t0 < w->budget_sec) {
        /* Random initialization respecting symmetry */
        if (w->mode == 0) {
            A[0] = 0; B[0] = 0;
            for (int j = 1; j <= half; j++) {
                A[j] = A[m - j] = (uint8_t)(BSRNG() % 6);
                B[j] = B[m - j] = (uint8_t)(BSRNG() % 6);
            }
        } else if (w->mode == 1) {
            A[0] = (BSRNG() & 1) ? 3 : 0; B[0] = 0;
            for (int j = 1; j <= half; j++) {
                uint8_t va = (uint8_t)(BSRNG() % 6);
                A[j] = va; A[m - j] = (uint8_t)((6 - va) % 6);
                B[j] = B[m - j] = (uint8_t)(BSRNG() % 6);
            }
        } else if (w->mode == 2) {
            A[0] = 0; B[0] = 0;
            for (int o = 0; o < 14; o++) {
                uint8_t va = (uint8_t)(BSRNG() % 6);
                uint8_t vb = (uint8_t)(BSRNG() % 6);
                for (int k = 0; k < 3; k++) {
                    A[u3_orb[o][k]] = (uint8_t)((va + w->twist_cA * k) % 6);
                    B[u3_orb[o][k]] = (uint8_t)((vb + w->twist_cB * k) % 6);
                }
            }
        } else { /* mode 3: 2-bordered U_2-sym over even m */
            A[0] = (uint8_t)(BSRNG() % 6); B[0] = (uint8_t)(BSRNG() % 6);
            A[half] = (uint8_t)(BSRNG() % 6); B[half] = (uint8_t)(BSRNG() % 6);
            for (int j = 1; j < half; j++) {
                A[j] = A[m - j] = (uint8_t)(BSRNG() % 6);
                B[j] = B[m - j] = (uint8_t)(BSRNG() % 6);
            }
        }

        /* Compute initial exact PAF & row sums */
        for (int s = 1; s <= half; s++) {
            int32_t sa = 0, sb = 0;
            for (int j = 0; j < m; j++) {
                int k = j + s; if (k >= m) k -= m;
                sa += DIFF_A[A[j]][A[k]] + DIFF_A[B[j]][B[k]];
                sb += DIFF_B[A[j]][A[k]] + DIFF_B[B[j]][B[k]];
            }
            pa[s] = sa; pb[s] = sb;
        }
        int64_t rAa = 0, rAb = 0, rBa = 0, rBb = 0;
        for (int j = 0; j < m; j++) {
            rAa += Z6_A[A[j]]; rAb += Z6_B[A[j]];
            rBa += Z6_A[B[j]]; rBb += Z6_B[B[j]];
        }
        int64_t mx = 0;
        int64_t E_paf = eval_paf_E(m, half, pa, pb, target_a, &mx);
        int64_t pen = 0;
        if (w->mode == 0 || w->mode == 1) {
            pen = llabs(eis_norm(rAa, rAb) - w->tNA) + llabs(eis_norm(rBa, rBb) - w->tNB);
        } else if (w->mode == 3) {
            pen = 2 * (eis_norm(rAa + 1, rAb) + eis_norm(rBa + 1, rBb));
        }
        int64_t obj = E_paf + pen;

        double T_start = (w->mode == 2) ? 32.0 : 40.0 + 10.0 * (w->tid & 3);
        double T_end = 0.4 + 0.15 * (w->tid % 3);
        int max_steps = 250000;
        double decay = pow(T_end / T_start, 1.0 / (double)(max_steps / 512));
        double temp = T_start;

        for (int step = 0; step < max_steps; step++) {
            if ((step & 2047) == 0 && (*w->global_stop || wall_sec() - t0 >= w->budget_sec)) break;
            w->steps++;

            int blk = (int)(BSRNG() & 1);
            uint8_t *arr = blk ? B : A;
            int pos_list[3];
            uint8_t old_list[3], new_list[3];
            int npos = 0;

            if (w->mode == 0) {
                int orb = 1 + (int)(BSRNG() % (uint64_t)half);
                uint8_t ov = arr[orb];
                uint8_t nv = (uint8_t)((ov + 1 + BSRNG() % 5) % 6);
                pos_list[0] = orb; old_list[0] = ov; new_list[0] = nv;
                pos_list[1] = m - orb; old_list[1] = ov; new_list[1] = nv;
                npos = 2;
            } else if (w->mode == 1) {
                if (blk == 0) {
                    int orb = (int)(BSRNG() % (uint64_t)(half + 1));
                    if (orb == 0) {
                        uint8_t ov = arr[0], nv = (ov == 0) ? 3 : 0;
                        pos_list[0] = 0; old_list[0] = ov; new_list[0] = nv;
                        npos = 1;
                    } else {
                        uint8_t ov = arr[orb], nv = (uint8_t)((ov + 1 + BSRNG() % 5) % 6);
                        pos_list[0] = orb; old_list[0] = ov; new_list[0] = nv;
                        pos_list[1] = m - orb; old_list[1] = arr[m - orb]; new_list[1] = (uint8_t)((6 - nv) % 6);
                        npos = 2;
                    }
                } else {
                    int orb = 1 + (int)(BSRNG() % (uint64_t)half);
                    uint8_t ov = arr[orb], nv = (uint8_t)((ov + 1 + BSRNG() % 5) % 6);
                    pos_list[0] = orb; old_list[0] = ov; new_list[0] = nv;
                    pos_list[1] = m - orb; old_list[1] = ov; new_list[1] = nv;
                    npos = 2;
                }
            } else if (w->mode == 2) {
                int orb = (int)(BSRNG() % 14);
                int delta = 1 + (int)(BSRNG() % 5);
                for (int k = 0; k < 3; k++) {
                    int p0 = u3_orb[orb][k];
                    pos_list[k] = p0;
                    old_list[k] = arr[p0];
                    new_list[k] = (uint8_t)((old_list[k] + delta) % 6);
                }
                npos = 3;
            } else { /* mode 3: 2-bordered U_2-sym */
                int orb = (int)(BSRNG() % (uint64_t)(half + 1));
                uint8_t ov = arr[orb], nv = (uint8_t)((ov + 1 + BSRNG() % 5) % 6);
                if (orb == 0 || orb == half) {
                    pos_list[0] = orb; old_list[0] = ov; new_list[0] = nv;
                    npos = 1;
                } else {
                    pos_list[0] = orb; old_list[0] = ov; new_list[0] = nv;
                    pos_list[1] = m - orb; old_list[1] = ov; new_list[1] = nv;
                    npos = 2;
                }
            }

            /* Apply O(m) incremental update */
            int64_t nrAa = rAa, nrAb = rAb, nrBa = rBa, nrBb = rBb;
            for (int i = 0; i < npos; i++) {
                update_paf_single(m, half, arr, pos_list[i], new_list[i], pa, pb);
                if (blk == 0) {
                    nrAa += Z6_A[new_list[i]] - Z6_A[old_list[i]];
                    nrAb += Z6_B[new_list[i]] - Z6_B[old_list[i]];
                } else {
                    nrBa += Z6_A[new_list[i]] - Z6_A[old_list[i]];
                    nrBb += Z6_B[new_list[i]] - Z6_B[old_list[i]];
                }
            }

            int64_t nmx = 0;
            int64_t nE = eval_paf_E(m, half, pa, pb, target_a, &nmx);
            int64_t npen = 0;
            if (w->mode == 0 || w->mode == 1) {
                npen = llabs(eis_norm(nrAa, nrAb) - w->tNA) + llabs(eis_norm(nrBa, nrBb) - w->tNB);
            } else if (w->mode == 3) {
                npen = 2 * (eis_norm(nrAa + 1, nrAb) + eis_norm(nrBa + 1, nrBb));
            }
            int64_t nobj = nE + npen;
            int64_t dobj = nobj - obj;

            if (dobj <= 0 || ((double)(BSRNG() & 0xFFFFFF) / (double)0x1000000) < exp(-(double)dobj / temp)) {
                obj = nobj; E_paf = nE;
                rAa = nrAa; rAb = nrAb; rBa = nrBa; rBb = nrBb;
                int64_t score = (w->mode == 3) ? nobj : nE;
                if (score < w->best_E || (score == w->best_E && nmx < w->best_mx)) {
                    w->best_E = score;
                    w->best_mx = nmx;
                }
                if (score == 0) {
                    int ok = (w->mode == 3) ? verify_two_bordered_bh6(m, A, B)
                                            : verify_two_circ_bh6(m, A, B);
                    if (ok) {
                        w->hit = 1;
                        memcpy(w->sol_A, A, (size_t)m);
                        memcpy(w->sol_B, B, (size_t)m);
                        *w->global_stop = 1;
                        return NULL;
                    }
                }
            } else {
                /* Revert in reverse order */
                for (int i = npos - 1; i >= 0; i--) {
                    update_paf_single(m, half, arr, pos_list[i], old_list[i], pa, pb);
                }
            }
            if ((step & 511) == 511) temp *= decay;
        }
    }
    return NULL;
}

static void write_u8_arr(FILE *f, const uint8_t *a, int n) {
    fputc('[', f);
    for (int i = 0; i < n; i++) {
        if (i) fputc(',', f);
        fprintf(f, "%u", (unsigned)a[i]);
    }
    fputc(']', f);
}

int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1]
        : "certificates/bh86_94_cert.json";
    init_z6_tables();
    double t_start = wall_sec();

    /* 1. Dual positive controls */
    int ok14 = 0, ok46 = 0;
    check_pos_controls(&ok14, &ok46);
    fprintf(stderr, "[pos_ctrl] BH(14,6)=%d, BH(46,6)=%d\n", ok14, ok46);

    /* =====================================================================
     * TARGET 1: BH(86, 6) (p = 43, budget <= 6.5 min)
     * ===================================================================== */
    int norm86_sols = count_eis_norm_sols(86);
    int pairs86[32][2];
    int npairs86 = find_feasible_norm_pairs(86, pairs86);
    fprintf(stderr, "\n=== TARGET 1: BH(86, 6) (p=43) ===\n");
    fprintf(stderr, "  norm(x)=86 sols=%d, feasible 2-circ norm pairs=%d\n", norm86_sols, npairs86);

    uint64_t u7_pairs = 0; int u7_sols = 0, u7_hit = 0;
    uint8_t u7_A[43] = {0}, u7_B[43] = {0};
    double t0 = wall_sec();
    audit_bh86_u7_exhaustive(&u7_pairs, &u7_sols, &u7_hit, u7_A, u7_B);
    double u7_sec = wall_sec() - t0;
    fprintf(stderr, "  [U_7 MITM exhaustive] pairs=%llu, sols=%d, hit=%d (%.3fs)\n",
            (unsigned long long)u7_pairs, u7_sols, u7_hit, u7_sec);

    uint64_t u6_pairs = 0; int u6_sols = 0, u6_hit = 0, u6_cA = -1, u6_cB = -1;
    uint8_t u6_A[43] = {0}, u6_B[43] = {0};
    double u6_sec = 0.0;
    audit_bh86_u6_twisted_exhaustive(12, &u6_pairs, &u6_sols, &u6_hit, &u6_cA, &u6_cB, u6_A, u6_B, &u6_sec);
    fprintf(stderr, "  [U_6 36-twist MITM exhaustive] pairs=%llu, sols=%d, hit=%d (%.3fs)\n",
            (unsigned long long)u6_pairs, u6_sols, u6_hit, u6_sec);

    int bh86_hit = u7_hit || u6_hit;
    int bh86_hit_bordered = 0;
    char bh86_hit_desc[128] = "none";
    uint8_t bh86_A[64] = {0}, bh86_B[64] = {0};
    int bh86_len = 43;
    if (u7_hit) { memcpy(bh86_A, u7_A, 43); memcpy(bh86_B, u7_B, 43); snprintf(bh86_hit_desc, sizeof(bh86_hit_desc), "U_7-invariant 2-circulant Z_43"); }
    else if (u6_hit) { memcpy(bh86_A, u6_A, 43); memcpy(bh86_B, u6_B, 43); snprintf(bh86_hit_desc, sizeof(bh86_hit_desc), "U_6-twisted (cA=%d,cB=%d) 2-circulant Z_43", u6_cA, u6_cB); }

    /* Subspace d1: U_3 invariant & cubic-twisted over Z_43 (55s, 12 threads: all twist pairs) */
    uint64_t bh86_u3_steps = 0; int64_t bh86_u3_bestE = 1000000000LL;
    if (!bh86_hit) {
        const int tcA[12] = {0,0,0,0, 2,2,2,2, 0,0, 2,2};
        const int tcB[12] = {0,0,0,0, 2,2,2,2, 2,2, 4,4};
        volatile int stop = 0;
        BHSAWorker w[12]; pthread_t th[12];
        for (int i = 0; i < 12; i++) {
            memset(&w[i], 0, sizeof(w[i]));
            w[i].tid = i; w[i].m = 43; w[i].mode = 2;
            w[i].twist_cA = tcA[i]; w[i].twist_cB = tcB[i];
            w[i].budget_sec = 55.0; w[i].global_stop = &stop;
            pthread_create(&th[i], NULL, bh_sa_worker, &w[i]);
        }
        for (int i = 0; i < 12; i++) {
            pthread_join(th[i], NULL);
            bh86_u3_steps += w[i].steps;
            if (w[i].best_E < bh86_u3_bestE) bh86_u3_bestE = w[i].best_E;
            if (w[i].hit && !bh86_hit) {
                bh86_hit = 1; bh86_len = 43;
                memcpy(bh86_A, w[i].sol_A, 43); memcpy(bh86_B, w[i].sol_B, 43);
                snprintf(bh86_hit_desc, sizeof(bh86_hit_desc), "U_3 (cA=%d,cB=%d) 2-circulant Z_43", w[i].twist_cA, w[i].twist_cB);
            }
        }
        fprintf(stderr, "  [BH86 U_3 SA] steps=%llu, best_E=%lld, hit=%d\n",
                (unsigned long long)bh86_u3_steps, (long long)bh86_u3_bestE, bh86_hit);
    }

    /* Subspace d2: U_2-sym & conj-sym over Z_43 across all 6 norm pairs (120s, 12 threads) */
    uint64_t bh86_u2_steps = 0; int64_t bh86_u2_bestE = 1000000000LL;
    if (!bh86_hit) {
        volatile int stop = 0;
        BHSAWorker w[12]; pthread_t th[12];
        for (int i = 0; i < 12; i++) {
            memset(&w[i], 0, sizeof(w[i]));
            w[i].tid = i; w[i].m = 43; w[i].mode = (i < 6) ? 0 : 1;
            int pi = i % npairs86;
            w[i].tNA = pairs86[pi][0]; w[i].tNB = pairs86[pi][1];
            w[i].budget_sec = 120.0; w[i].global_stop = &stop;
            pthread_create(&th[i], NULL, bh_sa_worker, &w[i]);
        }
        for (int i = 0; i < 12; i++) {
            pthread_join(th[i], NULL);
            bh86_u2_steps += w[i].steps;
            if (w[i].best_E < bh86_u2_bestE) bh86_u2_bestE = w[i].best_E;
            if (w[i].hit && !bh86_hit) {
                bh86_hit = 1; bh86_len = 43;
                memcpy(bh86_A, w[i].sol_A, 43); memcpy(bh86_B, w[i].sol_B, 43);
                snprintf(bh86_hit_desc, sizeof(bh86_hit_desc), "U_2 (%s) Z_43 norm=(%lld,%lld)",
                         w[i].mode == 0 ? "sym+sym" : "conjsym+sym", (long long)w[i].tNA, (long long)w[i].tNB);
            }
        }
        fprintf(stderr, "  [BH86 U_2 SA] steps=%llu, best_E=%lld, hit=%d\n",
                (unsigned long long)bh86_u2_steps, (long long)bh86_u2_bestE, bh86_hit);
    }

    /* Subspace d3: 2*(42+1) two-bordered over Z_42 (75s, 12 threads) */
    uint64_t bh86_b42_steps = 0; int64_t bh86_b42_bestE = 1000000000LL;
    if (!bh86_hit) {
        volatile int stop = 0;
        BHSAWorker w[12]; pthread_t th[12];
        for (int i = 0; i < 12; i++) {
            memset(&w[i], 0, sizeof(w[i]));
            w[i].tid = i; w[i].m = 42; w[i].mode = 3;
            w[i].budget_sec = 75.0; w[i].global_stop = &stop;
            pthread_create(&th[i], NULL, bh_sa_worker, &w[i]);
        }
        for (int i = 0; i < 12; i++) {
            pthread_join(th[i], NULL);
            bh86_b42_steps += w[i].steps;
            if (w[i].best_E < bh86_b42_bestE) bh86_b42_bestE = w[i].best_E;
            if (w[i].hit && !bh86_hit) {
                bh86_hit = 1; bh86_hit_bordered = 1; bh86_len = 42;
                memcpy(bh86_A, w[i].sol_A, 42); memcpy(bh86_B, w[i].sol_B, 42);
                snprintf(bh86_hit_desc, sizeof(bh86_hit_desc), "2*(42+1) two-bordered U_2-sym Z_42");
            }
        }
        fprintf(stderr, "  [BH86 2*(42+1) SA] steps=%llu, best_E=%lld, hit=%d\n",
                (unsigned long long)bh86_b42_steps, (long long)bh86_b42_bestE, bh86_hit);
    }

    /* =====================================================================
     * TARGET 2: BH(94, 6) (p = 47, budget <= 5.5 min)
     * ===================================================================== */
    int norm94_sols = count_eis_norm_sols(94);
    int pairs94[32][2];
    int npairs94 = find_feasible_norm_pairs(94, pairs94);
    fprintf(stderr, "\n=== TARGET 2: BH(94, 6) (p=47) ===\n");
    fprintf(stderr, "  norm(x)=94 sols=%d, feasible 2-circ norm pairs=%d\n", norm94_sols, npairs94);

    int u23_states = 0, u23_sols = 0; int64_t u23_minE = 0;
    audit_bh94_u23_exhaustive(&u23_states, &u23_sols, &u23_minE);
    fprintf(stderr, "  [U_23 exhaustive] states=%d, sols=%d, min_E=%lld\n", u23_states, u23_sols, (long long)u23_minE);

    int bh94_hit = 0, bh94_hit_bordered = 0, bh94_len = 47;
    char bh94_hit_desc[128] = "none";
    uint8_t bh94_A[64] = {0}, bh94_B[64] = {0};

    /* Subspace c1: U_2-sym & conj-sym over Z_47 across all 8 feasible norm pairs (180s, 16 threads) */
    uint64_t bh94_u2_steps = 0; int64_t bh94_u2_bestE = 1000000000LL;
    {
        volatile int stop = 0;
        BHSAWorker w[16]; pthread_t th[16];
        for (int i = 0; i < 16; i++) {
            memset(&w[i], 0, sizeof(w[i]));
            w[i].tid = i; w[i].m = 47; w[i].mode = (i < 8) ? 0 : 1;
            int pi = i % npairs94;
            w[i].tNA = pairs94[pi][0]; w[i].tNB = pairs94[pi][1];
            w[i].budget_sec = 180.0; w[i].global_stop = &stop;
            pthread_create(&th[i], NULL, bh_sa_worker, &w[i]);
        }
        for (int i = 0; i < 16; i++) {
            pthread_join(th[i], NULL);
            bh94_u2_steps += w[i].steps;
            if (w[i].best_E < bh94_u2_bestE) bh94_u2_bestE = w[i].best_E;
            if (w[i].hit && !bh94_hit) {
                bh94_hit = 1; bh94_len = 47;
                memcpy(bh94_A, w[i].sol_A, 47); memcpy(bh94_B, w[i].sol_B, 47);
                snprintf(bh94_hit_desc, sizeof(bh94_hit_desc), "U_2 (%s) Z_47 norm=(%lld,%lld)",
                         w[i].mode == 0 ? "sym+sym" : "conjsym+sym", (long long)w[i].tNA, (long long)w[i].tNB);
            }
        }
        fprintf(stderr, "  [BH94 U_2 SA] steps=%llu, best_E=%lld, hit=%d\n",
                (unsigned long long)bh94_u2_steps, (long long)bh94_u2_bestE, bh94_hit);
    }

    /* Subspace c2: 2*(46+1) two-bordered over Z_46 (75s, 12 threads) */
    uint64_t bh94_b46_steps = 0; int64_t bh94_b46_bestE = 1000000000LL;
    if (!bh94_hit) {
        volatile int stop = 0;
        BHSAWorker w[12]; pthread_t th[12];
        for (int i = 0; i < 12; i++) {
            memset(&w[i], 0, sizeof(w[i]));
            w[i].tid = i; w[i].m = 46; w[i].mode = 3;
            w[i].budget_sec = 75.0; w[i].global_stop = &stop;
            pthread_create(&th[i], NULL, bh_sa_worker, &w[i]);
        }
        for (int i = 0; i < 12; i++) {
            pthread_join(th[i], NULL);
            bh94_b46_steps += w[i].steps;
            if (w[i].best_E < bh94_b46_bestE) bh94_b46_bestE = w[i].best_E;
            if (w[i].hit && !bh94_hit) {
                bh94_hit = 1; bh94_hit_bordered = 1; bh94_len = 46;
                memcpy(bh94_A, w[i].sol_A, 46); memcpy(bh94_B, w[i].sol_B, 46);
                snprintf(bh94_hit_desc, sizeof(bh94_hit_desc), "2*(46+1) two-bordered U_2-sym Z_46");
            }
        }
        fprintf(stderr, "  [BH94 2*(46+1) SA] steps=%llu, best_E=%lld, hit=%d\n",
                (unsigned long long)bh94_b46_steps, (long long)bh94_b46_bestE, bh94_hit);
    }

    int bh86_ver = 0, bh94_ver = 0;
    if (bh86_hit) {
        bh86_ver = bh86_hit_bordered ? verify_two_bordered_bh6(42, bh86_A, bh86_B)
                                     : verify_two_circ_bh6(43, bh86_A, bh86_B);
        fprintf(stderr, "  [VERIFY BH(86,6) 86x86 exact Z[zeta_6]] PASS=%d (%s)\n", bh86_ver, bh86_hit_desc);
    }
    if (bh94_hit) {
        bh94_ver = bh94_hit_bordered ? verify_two_bordered_bh6(46, bh94_A, bh94_B)
                                     : verify_two_circ_bh6(47, bh94_A, bh94_B);
        fprintf(stderr, "  [VERIFY BH(94,6) 94x94 exact Z[zeta_6]] PASS=%d (%s)\n", bh94_ver, bh94_hit_desc);
    }

    double total_sec = wall_sec() - t_start;
    fprintf(stderr, "\n=== ALL BH(86,6)/BH(94,6) PROBES COMPLETE in %.2fs ===\n", total_sec);

    FILE *f = fopen(out_json, "w");
    if (!f) { perror("fopen"); return 1; }
    fprintf(f, "{\n");
    fprintf(f, "  \"total_wall_sec\": %.3f,\n", total_sec);
    fprintf(f, "  \"positive_controls\": {\"bh14_6_verified\": %s, \"bh46_6_verified\": %s},\n",
            ok14 ? "true" : "false", ok46 ? "true" : "false");
    fprintf(f, "  \"bh86_6\": {\n");
    fprintf(f, "    \"eisenstein_norm_86_integer_solutions\": %d,\n", norm86_sols);
    fprintf(f, "    \"feasible_norm_pairs\": [");
    for (int i = 0; i < npairs86; i++) fprintf(f, "%s[%d,%d]", i ? "," : "", pairs86[i][0], pairs86[i][1]);
    fprintf(f, "],\n");
    fprintf(f, "    \"u7_exhaustive_mitm\": {\"pairs\": %llu, \"sols\": %d, \"wall_sec\": %.3f},\n",
            (unsigned long long)u7_pairs, u7_sols, u7_sec);
    fprintf(f, "    \"u6_36twist_exhaustive_mitm\": {\"pairs\": %llu, \"sols\": %d, \"wall_sec\": %.3f},\n",
            (unsigned long long)u6_pairs, u6_sols, u6_sec);
    fprintf(f, "    \"u3_sa\": {\"steps\": %llu, \"best_E\": %lld},\n",
            (unsigned long long)bh86_u3_steps, (long long)bh86_u3_bestE);
    fprintf(f, "    \"u2_sa\": {\"steps\": %llu, \"best_E\": %lld},\n",
            (unsigned long long)bh86_u2_steps, (long long)bh86_u2_bestE);
    fprintf(f, "    \"two_bordered_z42_sa\": {\"steps\": %llu, \"best_E\": %lld},\n",
            (unsigned long long)bh86_b42_steps, (long long)bh86_b42_bestE);
    fprintf(f, "    \"explicit_solution_found\": %s,\n", bh86_hit ? "true" : "false");
    fprintf(f, "    \"full_86x86_verified\": %s,\n", bh86_ver ? "true" : "false");
    fprintf(f, "    \"witness_type\": \"%s\"", bh86_hit_desc);
    if (bh86_hit) {
        fprintf(f, ",\n    \"A\": "); write_u8_arr(f, bh86_A, bh86_len);
        fprintf(f, ",\n    \"B\": "); write_u8_arr(f, bh86_B, bh86_len);
        fprintf(f, "\n");
    } else {
        fprintf(f, "\n");
    }
    fprintf(f, "  },\n");
    fprintf(f, "  \"bh94_6\": {\n");
    fprintf(f, "    \"eisenstein_norm_94_integer_solutions\": %d,\n", norm94_sols);
    fprintf(f, "    \"feasible_norm_pairs\": [");
    for (int i = 0; i < npairs94; i++) fprintf(f, "%s[%d,%d]", i ? "," : "", pairs94[i][0], pairs94[i][1]);
    fprintf(f, "],\n");
    fprintf(f, "    \"u23_exhaustive\": {\"states\": %d, \"sols\": %d, \"min_E\": %lld},\n",
            u23_states, u23_sols, (long long)u23_minE);
    fprintf(f, "    \"u2_sa\": {\"steps\": %llu, \"best_E\": %lld},\n",
            (unsigned long long)bh94_u2_steps, (long long)bh94_u2_bestE);
    fprintf(f, "    \"two_bordered_z46_sa\": {\"steps\": %llu, \"best_E\": %lld},\n",
            (unsigned long long)bh94_b46_steps, (long long)bh94_b46_bestE);
    fprintf(f, "    \"explicit_solution_found\": %s,\n", bh94_hit ? "true" : "false");
    fprintf(f, "    \"full_94x94_verified\": %s,\n", bh94_ver ? "true" : "false");
    fprintf(f, "    \"witness_type\": \"%s\"", bh94_hit_desc);
    if (bh94_hit) {
        fprintf(f, ",\n    \"A\": "); write_u8_arr(f, bh94_A, bh94_len);
        fprintf(f, ",\n    \"B\": "); write_u8_arr(f, bh94_B, bh94_len);
        fprintf(f, "\n");
    } else {
        fprintf(f, "\n");
    }
    fprintf(f, "  }\n}\n");
    fclose(f);
    return 0;
}
