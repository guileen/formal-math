/*
 * verify_bh46_witness.c
 * Independent pure-integer Z[zeta_6] verifier for BH(46, 6) full 46x46 exponent matrix.
 * Build: gcc -O2 -o verify_bh46_witness verify_bh46_witness.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static const int Z6A[6] = {1, 0, -1, -1, 0, 1};
static const int Z6B[6] = {0, 1, 1, 0, -1, -1};

int main(void) {
    const int A[23] = {0,0,1,3,0,2,1,3,4,4,0,3,3,0,4,4,3,1,2,0,3,1,0};
    const int B[23] = {0,4,3,4,5,1,4,1,2,3,5,4,4,5,3,2,1,4,1,5,4,3,4};
    int H[46][46];
    for (int i = 0; i < 23; i++) {
        for (int j = 0; j < 23; j++) {
            int dij = (j - i + 23) % 23, dji = (i - j + 23) % 23;
            H[i][j] = A[dij];
            H[i][23 + j] = B[dij];
            H[23 + i][j] = (9 - B[dji]) % 6;
            H[23 + i][23 + j] = (6 - A[dji]) % 6;
        }
    }
    for (int i = 0; i < 46; i++) {
        for (int j = 0; j < 46; j++) {
            int sa = 0, sb = 0;
            for (int k = 0; k < 46; k++) {
                int d = (H[i][k] - H[j][k] + 6) % 6;
                sa += Z6A[d]; sb += Z6B[d];
            }
            if ((i == j && (sa != 46 || sb != 0)) || (i != j && (sa != 0 || sb != 0))) {
                fprintf(stderr, "FAIL at (%d,%d): (%d,%d)\n", i, j, sa, sb);
                return 1;
            }
        }
    }
    printf("PASS: BH(46,6) 46x46 matrix independently verified in exact Z[zeta_6]: H*H^* == 46*I_46.\n");
    return 0;
}
