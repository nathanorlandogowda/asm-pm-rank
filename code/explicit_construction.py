# Explicit construction (closed form): ruler R_k with rows h..h+d merged and d odd columns deleted.
import sys
def nu(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def build(n):
    k = n.bit_length()          # = ceil(log2(n+1))
    h = 1 << (k-1); N = 2*h-1; d = N-n
    def T(x, c):                # ruler column partial sum = bit_{k-1-nu(c)}(x)
        return (x >> (k-1-nu(c))) & 1
    Q = [c for c in range(2, N+1, 2) if ((d >> (k-1-nu(c))) & 1) == 0]
    K = sorted(set(range(2, N+1, 2)) | {1} | {q+1 for q in Q})
    y = [i if i < h else i + d for i in range(n+1)]
    A = [[T(y[i], c) - T(y[i-1], c) for c in K] for i in range(1, n+1)]
    # B: n x k, C: k x n with block s(c) = k-1-nu(c)
    Bm = [[((y[i] >> s) & 1) - ((y[i-1] >> s) & 1) for s in range(k)] for i in range(1, n+1)]
    Cm = [[1 if k-1-nu(c) == s else 0 for c in K] for s in range(k)]
    return A, Bm, Cm, K, k
def is_asm_literal(A):
    n=len(A)
    def ok(line):
        nz=[x for x in line if x]
        return nz and nz[0]==1 and nz[-1]==1 and all(nz[t]==-nz[t+1] for t in range(len(nz)-1)) and all(x in (-1,0,1) for x in line)
    return all(len(r)==n for r in A) and all(ok(r) for r in A) and all(ok([A[i][j] for i in range(n)]) for j in range(n))
N = int(sys.argv[1]); bad=0
for n in range(1, N+1):
    A,Bm,Cm,K,k = build(n)
    prod = [[sum(Bm[i][s]*Cm[s][j] for s in range(k)) for j in range(n)] for i in range(n)]
    ok = len(K)==n and is_asm_literal(A) and prod==A and all(x in (-1,0,1) for r in Bm+Cm for x in r) and k == (n).bit_length()
    if not ok: bad+=1; print("FAIL", n)
    if n in (1,2,3,6,7): print(n, K, A)
print("checked n=1..%d, failures:"%N, bad)
