"""C38 general construction: for every n >= 1 an n x n ASM with exactly k = ceil(log2(n+1)) distinct rows,
hence (+-)-rank <= k; with the lower bound rank(A) >= ceil(log2(n+1)) this gives r_pm*(A_n) = ceil(log2(n+1)).

Work with the column-partial-sum chain T_0 = 0, T_1, ..., T_n = 1 (0/1 vectors, |T_i| = i); A_i = T_i - T_{i-1}.
Doubling steps from an ASM X of size m (rows x_1..x_m, columns in X's order):
  odd  N = 2m+1: rows  x_1..x_m , F , x_1..x_m   where the m+1 new columns are interleaved before/between/after
                 the m old columns, F = +1 on new columns, -1 on old columns (full alternating row).
  even N = 2m:   rows  x_1..x_m , S , x_2..x_m   where x_1 = e_p, the m new columns are interleaved around the
                 m-1 old columns other than p, S = +1 on new, -1 on old columns except 0 at p.
New columns are 0 in every copied row. Each step adds exactly one new row type.
"""
import math, sys
from fractions import Fraction

def double(X, odd):
    m = len(X)
    if odd:
        # column layout: N o N o ... o N  (m+1 new 'N', m old 'o' in X's order)
        layout = []
        for j in range(m):
            layout += [('N',), ('o', j)]
        layout.append(('N',))
        def lift(row):  # old row onto new layout
            return [row[c[1]] if c[0] == 'o' else 0 for c in layout]
        F = [1 if c[0] == 'N' else -1 for c in layout]
        rows = [lift(r) for r in X] + [F] + [lift(r) for r in X]
    else:
        p = X[0].index(1)                  # first row of an ASM is a unit vector e_p
        # old columns keep X's order; a new column precedes every old column except p, plus one at the end
        layout = []
        for j in range(m):
            if j != p:
                layout.append(('N',))
            layout.append(('o', j))
        layout.append(('N',))
        def lift(row):
            return [row[c[1]] if c[0] == 'o' else 0 for c in layout]
        S = [1 if c[0] == 'N' else (0 if c[1] == p else -1) for c in layout]
        rows = [lift(r) for r in X] + [S] + [lift(r) for r in X[1:]]
    return rows

def build(n):
    if n == 1:
        return [[1]]
    return double(build(n // 2), n % 2 == 1)

def is_asm(A):
    n = len(A)
    def ok(line):
        nz = [x for x in line if x]
        return bool(nz) and nz[0] == 1 and nz[-1] == 1 and all(nz[t] == -nz[t + 1] for t in range(len(nz) - 1))
    return all(len(r) == n for r in A) and all(ok(r) for r in A) and all(ok([A[i][j] for i in range(n)]) for j in range(n))

def exact_rank(A):
    M = [[Fraction(x) for x in r] for r in A]; n = len(M); r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    bad = 0
    for n in range(1, N + 1):
        A = build(n)
        k = math.ceil(math.log2(n + 1))
        types = {tuple(r) for r in A}
        conj = math.ceil(2 * math.sqrt(n + 1) - 2 - 1e-12)
        ok = is_asm(A) and len(types) == k
        rk = exact_rank(A) if n <= 80 else None
        if rk is not None and rk != k: ok = False
        if not ok: bad += 1
        if n <= 20 or n in (31, 63, 64, 100, 127, 128, 200) or not ok:
            print(f"n={n:4d} ASM={is_asm(A)} distinct_rows={len(types)} log2bound={k} exact_rank={rk} conjecture={conj}")
    print("failures:", bad)
