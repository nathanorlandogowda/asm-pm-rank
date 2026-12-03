# Independent exact verification of the ruler family R_k (size n = 2^k - 1):
#   R_k[i][c] = +1 if v(i)+v(c) = k-1, -1 if v(i)+v(c) > k-1, else 0   (v = 2-adic valuation, 1-indexed)
# Checks: (1) R_k is an ASM; (2) R_k = B C with B in {0,1}^{n x k}, C in {0,+-1}^{k x n}  (so rank_pm <= k);
# (3) exact rational rank = k (so rank_pm >= k, hence = k); (4) compare with ceil(2 sqrt(n+1) - 2).
from fractions import Fraction
import math
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def ruler(k):
    n=2**k-1
    return [[(1 if v2(i)+v2(c)==k-1 else (-1 if v2(i)+v2(c)>k-1 else 0)) for c in range(1,n+1)] for i in range(1,n+1)]
def is_asm(A):
    def ok(line):
        nz=[x for x in line if x]
        return len(nz)>0 and nz[0]==1 and nz[-1]==1 and all(nz[t]==-nz[t+1] for t in range(len(nz)-1))
    return all(ok(r) for r in A) and all(ok([A[i][j] for i in range(len(A))]) for j in range(len(A)))
def exact_rank(A):
    M=[[Fraction(x) for x in r] for r in A]; n=len(M); m=len(M[0]); r=0
    for c in range(m):
        p=next((i for i in range(r,n) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(n):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
for k in range(1,8):
    A=ruler(k); n=len(A)
    types=sorted({tuple(r) for r in A})
    B=[[1 if tuple(A[i])==t else 0 for t in types] for i in range(n)]
    C=[list(t) for t in types]
    prod=[[sum(B[i][t]*C[t][j] for t in range(len(types))) for j in range(n)] for i in range(n)]
    entries_ok=all(x in (0,1) for r in B for x in r) and all(x in (-1,0,1) for r in C for x in r)
    f=math.ceil(2*math.sqrt(n+1)-2-1e-12)
    print(f"k={k} n={n} ASM={is_asm(A)} BC=A:{prod==A} entries_ok={entries_ok} #types={len(types)} exact_rank={exact_rank(A) if n<=63 else 'skip'} conjectured_min={f}")
