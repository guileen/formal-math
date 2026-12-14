/*
 * verify_t127_witness.c
 * Independent 40-line pure-integer verifier for T(127) witness & Cooper-Wallis H(508).
 * Build: gcc -O2 -o verify_t127_witness verify_t127_witness.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int read_seq(FILE *f, int T[127]) {
    int c, n = 0;
    while ((c = fgetc(f)) != EOF && c != '[') {}
    while (n < 127 && fscanf(f, "%d", &T[n]) == 1) {
        n++;
        while ((c = fgetc(f)) != EOF && c != ',' && c != ']') {}
    }
    return n == 127;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1] : "certificates/t127_cert.json";
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen"); return 2; }
    char buf[4096]; int found = 0;
    while (fgets(buf, sizeof(buf), f)) {
        if (buf[0] && strstr(buf, "\"t127_witness\"")) { found = 1; break; }
    }
    int T[4][127];
    if (!found) { fprintf(stderr, "No t127_witness found\n"); fclose(f); return 1; }
    for (int i = 0; i < 4; i++) if (!read_seq(f, T[i])) { fprintf(stderr, "Parse error\n"); fclose(f); return 1; }
    fclose(f);
    int r[4] = {0,0,0,0};
    for (int x = 0; x < 127; x++) {
        int s = 0;
        for (int i = 0; i < 4; i++) {
            if (T[i][x] < -1 || T[i][x] > 1) { fprintf(stderr, "Bad entry\n"); return 1; }
            s += (T[i][x] < 0 ? -T[i][x] : T[i][x]);
            r[i] += T[i][x];
        }
        if (s != 1) { fprintf(stderr, "Support violation at x=%d\n", x); return 1; }
    }
    if (r[0]*r[0] + r[1]*r[1] + r[2]*r[2] + r[3]*r[3] != 127) { fprintf(stderr, "Row sum fail\n"); return 1; }
    for (int s = 1; s < 127; s++) {
        int64_t paf = 0;
        for (int i = 0; i < 4; i++)
            for (int x = 0; x < 127; x++) paf += (int64_t)T[i][x] * T[i][(x + s) % 127];
        if (paf != 0) { fprintf(stderr, "PAF fail at s=%d: %lld\n", s, (long long)paf); return 1; }
    }
    printf("PASS: T(127) independently verified (exact int64): row_sums=[%d,%d,%d,%d], sum_sq=127, all 126 PAFs==0, disjoint support==1.\n",
           r[0], r[1], r[2], r[3]);
    return 0;
}
