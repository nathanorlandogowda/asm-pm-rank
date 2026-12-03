# C38: Brualdi–Dahl, LAA 2025 doi:10.1016/j.laa.2025.10.021, Conjecture 5.4: min over n x n ASMs of the
# (+-)-rank equals ceil(2 sqrt(n+1) - 2).  Real rank <= (+-)-rank, so first find min REAL rank of all ASMs.
import numpy as np, math, sys, itertools
def rows_for(c):
    """all ASM rows r compatible with column partial sums c (0/1 list): nonzeros alternate +1,-1,...,+1,
    r_j=+1 needs c_j=0, r_j=-1 needs c_j=1"""
    n=len(c); out=[]
    def rec(j,last,row):
        # last: sign of last nonzero (0 none yet)
        if j==n:
            if last==1: out.append(tuple(row))
            return
        row.append(0); rec(j+1,last,row); row.pop()
        want = 1 if last in (0,-1) else -1
        if (want==1 and c[j]==0) or (want==-1 and c[j]==1):
            row.append(want); rec(j+1,want,row); row.pop()
    rec(0,0,[]); return out
def asms(n):
    def rec(c,mat):
        if len(mat)==n:
            if all(x==1 for x in c): yield mat
            return
        for r in rows_for(c):
            nc=[a+b for a,b in zip(c,r)]
            yield from rec(nc,mat+[r])
    yield from rec([0]*n,[])
for n in range(1,int(sys.argv[1])+1):
    f=math.ceil(2*math.sqrt(n+1)-2-1e-12)
    cnt=0; best=None; ex=None; hist={}
    for M in asms(n):
        cnt+=1; r=np.linalg.matrix_rank(np.array(M,dtype=float)); hist[r]=hist.get(r,0)+1
        if best is None or r<best: best=r; ex=M
    print(n,'ASMs',cnt,'formula',f,'min real rank',best,'hist',dict(sorted(hist.items())),'example',ex,flush=True)
