# Enumerate all n x n ASMs (rows = differences of consecutive 0/1 column-partial-sum vectors)
# and compute exact rational rank with fraction-free Bareiss elimination.
import sys
from itertools import combinations
def rank_exact(M):
    A=[r[:] for r in M]; n=len(A); m=len(A[0]); r=0; prev=1
    for c in range(m):
        p=next((i for i in range(r,n) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for i in range(r+1,n):
            for j in range(c+1,m):
                A[i][j]=(A[i][j]*A[r][c]-A[r][j]*A[i][c])//prev
            A[i][c]=0
        prev=A[r][c]; r+=1
        if r==n: break
    return r
def is_alt(line):
    s=0
    for v in line:
        s+=v
        if s not in (0,1): return False
    return s==1
def asms(n):
    # states: column partial sums vector (0/1) with i ones after i rows
    def rec(i,T,rows):
        if i==n:
            yield rows; return
        for S in combinations(range(n),i+1):
            U=[0]*n
            for j in S: U[j]=1
            row=[U[j]-T[j] for j in range(n)]
            if is_alt(row):
                yield from rec(i+1,U,rows+[row])
    yield from rec(0,[0]*n,[])
for n in range(1,int(sys.argv[1])+1):
    cnt=0; best=None; nb=0; hist={}
    for A in asms(n):
        cnt+=1; r=rank_exact(A); hist[r]=hist.get(r,0)+1
    mn=min(hist); print(n,'ASMs',cnt,'min rank',mn,'#attaining',hist[mn],'hist',dict(sorted(hist.items())))
