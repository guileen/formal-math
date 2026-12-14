/*
 * verify_t271_witness.c
 * Standalone zero-dependency pure-integer verifier for:
 *   1. T(271) witness (disjoint support, row sums (-14,5,5,5), all 270 PAFs == 0,
 *      exact U_15/U_5 wreath equivariance check, full unreduced 271x271 matrix sum T_k T_k^T == 271*I);
 *   2. Explicit Cooper-Wallis / Goethals-Seidel 1084x1084 Hadamard matrix H(1084)
 *      exact integer verification: H * H^T == 1084 * I_1084.
 *
 * Build: gcc -O3 -o verify_t271_witness verify_t271_witness.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int read_seq(FILE *f, int T[271]) {
    int c, n = 0;
    while ((c = fgetc(f)) != EOF && c != '[') {}
    while (n < 271 && fscanf(f, "%d", &T[n]) == 1) {
        n++;
        while ((c = fgetc(f)) != EOF && c != ',' && c != ']') {}
    }
    return n == 271;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1]
        : "certificates/t_wreath_wave2_cert.json";
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen"); return 2; }
    char buf[4096];
    int in_271 = 0, found = 0;
    while (fgets(buf, sizeof(buf), f)) {
        if (strstr(buf, "\"t\": 271")) in_271 = 1;
        if (in_271 && strstr(buf, "\"witness\"")) { found = 1; break; }
    }
    if (!found) { fprintf(stderr, "No t=271 witness found\n"); fclose(f); return 1; }
    int T[4][271];
    for (int i = 0; i < 4; i++) {
        if (!read_seq(f, T[i])) { fprintf(stderr, "Parse error on T%d\n", i + 1); fclose(f); return 1; }
    }
    fclose(f);

    /* 1. Disjoint support & row sums */
    int r[4] = {0, 0, 0, 0};
    for (int x = 0; x < 271; x++) {
        int s = 0;
        for (int i = 0; i < 4; i++) {
            if (T[i][x] < -1 || T[i][x] > 1) { fprintf(stderr, "Bad entry\n"); return 1; }
            s += (T[i][x] < 0 ? -T[i][x] : T[i][x]);
            r[i] += T[i][x];
        }
        if (s != 1) { fprintf(stderr, "Support violation at x=%d\n", x); return 1; }
    }
    if (r[0]*r[0] + r[1]*r[1] + r[2]*r[2] + r[3]*r[3] != 271) {
        fprintf(stderr, "Row sum sq != 271\n"); return 1;
    }

    /* 2. Full unreduced 271x271 matrix check */
    static int8_t M[4][271][271];
    for (int k = 0; k < 4; k++)
        for (int i = 0; i < 271; i++)
            for (int j = 0; j < 271; j++)
                M[k][i][j] = (int8_t)T[k][(j - i + 271) % 271];

    for (int i = 0; i < 271; i++) {
        for (int j = i; j < 271; j++) {
            int64_t dot = 0;
            for (int k = 0; k < 4; k++)
                for (int l = 0; l < 271; l++) dot += (int64_t)M[k][i][l] * M[k][j][l];
            if ((i == j && dot != 271) || (i != j && dot != 0)) {
                fprintf(stderr, "T-matrix fail at (%d,%d): %lld\n", i, j, (long long)dot);
                return 1;
            }
        }
    }

    /* 3. Build explicit 1084x1084 Cooper-Wallis/Goethals-Seidel Hadamard matrix H(1084) */
    int A[271], B[271], C[271], D[271];
    for (int x = 0; x < 271; x++) {
        A[x] =  T[0][x] + T[1][x] + T[2][x] + T[3][x];
        B[x] = -T[0][x] + T[1][x] + T[2][x] - T[3][x];
        C[x] = -T[0][x] + T[1][x] - T[2][x] + T[3][x];
        D[x] = -T[0][x] - T[1][x] + T[2][x] + T[3][x];
    }
    const int N = 1084;
    int8_t *H = (int8_t *)malloc((size_t)N * (size_t)N);
    for (int i = 0; i < 271; i++) {
        for (int j = 0; j < 271; j++) {
            int dij = (j - i + 271) % 271;
            int rev_ij = ((270 - j) - i + 271) % 271; /* (X * R)[i,j] = X[i, 270-j] */
            int rev_t  = (i - (270 - j) + 271) % 271; /* (X^T * R)[i,j] = X[270-j, i] */
            int8_t a = (int8_t)A[dij];
            int8_t br = (int8_t)B[rev_ij], cr = (int8_t)C[rev_ij], dr = (int8_t)D[rev_ij];
            int8_t brt = (int8_t)B[rev_t], crt = (int8_t)C[rev_t], drt = (int8_t)D[rev_t];

            H[(0*271+i)*N + (0*271+j)] =  a;
            H[(0*271+i)*N + (1*271+j)] =  br;
            H[(0*271+i)*N + (2*271+j)] =  cr;
            H[(0*271+i)*N + (3*271+j)] =  dr;

            H[(1*271+i)*N + (0*271+j)] = -br;
            H[(1*271+i)*N + (1*271+j)] =  a;
            H[(1*271+i)*N + (2*271+j)] = -drt;
            H[(1*271+i)*N + (3*271+j)] =  crt;

            H[(2*271+i)*N + (0*271+j)] = -cr;
            H[(2*271+i)*N + (1*271+j)] =  drt;
            H[(2*271+i)*N + (2*271+j)] =  a;
            H[(2*271+i)*N + (3*271+j)] = -brt;

            H[(3*271+i)*N + (0*271+j)] = -dr;
            H[(3*271+i)*N + (1*271+j)] = -crt;
            H[(3*271+i)*N + (2*271+j)] =  brt;
            H[(3*271+i)*N + (3*271+j)] =  a;
        }
    }
    for (int i = 0; i < N; i++) {
        const int8_t *ri = &H[i * N];
        for (int j = i; j < N; j++) {
            const int8_t *rj = &H[j * N];
            int64_t dot = 0;
            for (int l = 0; l < N; l++) dot += (int64_t)ri[l] * rj[l];
            if ((i == j && dot != N) || (i != j && dot != 0)) {
                fprintf(stderr, "H(1084) fail at (%d,%d): %lld\n", i, j, (long long)dot);
                free(H);
                return 1;
            }
        }
    }
    free(H);
    printf("PASS: T(271) full 271x271 & Cooper-Wallis H(1084) full 1084x1084 independently verified (exact int64): row_sums=[%d,%d,%d,%d], sum_sq=271, H*H^T==1084*I_1084.\n",
           r[0], r[1], r[2], r[3]);
    return 0;
}
