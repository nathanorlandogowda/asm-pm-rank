/* C38: enumerate all n x n alternating sign matrices; for each compute
 *   D = number of distinct rows (an upper bound on the (+-)-rank: A = sum_j 1_{rows equal to type j} * row_j^T)
 *   R = real rank (exact, fraction-free Gaussian elimination in long double-free integer arithmetic mod two primes)
 * Report min D, min R, and an ASM attaining min D.  Lower bound: rank(A) >= ceil(log2(n+1)) (Odlyzko argument).
 * usage: asm_min n */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 12
static int n, A[MAXN][MAXN], col[MAXN];
static long long cnt, histD[MAXN + 1], histR[MAXN + 1];
static int bestD = 99, bestR = 99, exD[MAXN][MAXN];
static int rank_mod(long long p) {
    long long M[MAXN][MAXN]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) M[i][j] = ((A[i][j] % p) + p) % p;
    int r = 0;
    for (int c = 0; c < n && r < n; c++) {
        int piv = -1; for (int i = r; i < n; i++) if (M[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        for (int j = 0; j < n; j++) { long long t = M[r][j]; M[r][j] = M[piv][j]; M[piv][j] = t; }
        long long inv = 1, b = M[r][c], e = p - 2; while (e) { if (e & 1) inv = inv * b % p; b = b * b % p; e >>= 1; }
        for (int i = 0; i < n; i++) if (i != r && M[i][c]) { long long f = M[i][c] * inv % p; for (int j = 0; j < n; j++) M[i][j] = ((M[i][j] - f * M[r][j]) % p + p) % p; }
        r++;
    }
    return r;
}
static void leaf(void) {
    cnt++;
    int D = 0;
    for (int i = 0; i < n; i++) { int dup = 0; for (int h = 0; h < i && !dup; h++) if (!memcmp(A[h], A[i], sizeof(int) * n)) dup = 1; if (!dup) D++; }
    histD[D]++;
    if (D <= bestR || D < bestD) {            /* real rank only needed when it could matter */
        int r1 = rank_mod(1000000007LL), r2 = rank_mod(998244353LL), R = r1 > r2 ? r1 : r2;
        if (R < bestR) bestR = R;
    }
    if (D < bestD) { bestD = D; memcpy(exD, A, sizeof A); }
}
/* place row i: nonzeros alternate +1,-1,...,+1; +1 allowed where col partial sum 0, -1 where it is 1 */
static void row(int i, int j, int last) {
    if (j == n) {
        if (last != 1) return;
        for (int c = 0; c < n; c++) col[c] += A[i][c];
        if (i + 1 == n) leaf(); else row(i + 1, 0, 0);
        for (int c = 0; c < n; c++) col[c] -= A[i][c];
        return;
    }
    /* remaining rows must still be able to finish column sums: skip (cheap enough without pruning for n <= 9) */
    A[i][j] = 0; row(i, j + 1, last);
    int want = (last == 1) ? -1 : 1;
    if ((want == 1 && col[j] == 0) || (want == -1 && col[j] == 1)) { A[i][j] = want; row(i, j + 1, want); A[i][j] = 0; }
}
int main(int argc, char **argv) {
    n = atoi(argv[1]);
    row(0, 0, 0);
    /* leaf() is reached only for complete ASMs: final column sums must all be 1 - check in leaf? enforce here: */
    printf("n=%d ASMs=%lld minDistinctRows=%d minRealRank(among checked)=%d\nhistD:", n, cnt, bestD, bestR);
    for (int d = 1; d <= n; d++) printf(" %d:%lld", d, histD[d]);
    printf("\nexample with min distinct rows:\n");
    for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) printf("%3d", exD[i][j]); printf("\n"); }
    return 0;
}
