import numpy as np
from growth import sieve
P=sieve(400000); P=P[P>=3]
N=20000
hg=((P[1:N+1]-P[:N])//2).astype(np.int64)
# B_s for every prefix s: block in row i of prefix s lies in cols [lo,top] with top<=s-1-i, contains a d at col>=first.
# For each block (lo,hi,first,i): contributes min(hi, s-1-i)-lo+1 for s-1-i>=first.  B_s = max over blocks.
# compute contributions: for s >= first+i+1, value = min(hi,s-1-i)-lo+1, increasing in s until hi+i+1.
best=np.zeros(N+2,dtype=np.int64)
row=hg.copy()
blocks=[]
for i in range(N):
    m=len(row)
    if m==0: break
    nz=np.flatnonzero(row)
    if len(nz):
        vals=row[nz]
        ch=np.flatnonzero(np.diff(vals)!=0)+1
        gs=np.concatenate(([0],ch)); ge=np.concatenate((ch,[len(vals)]))
        prev=np.where(gs>0, nz[np.maximum(gs-1,0)], -1)
        nxt=np.where(ge<len(vals), nz[np.minimum(ge,len(vals)-1)], m)
        good=np.flatnonzero(vals[gs]>=2)
        for g in good:
            lo=prev[g]+1; hi=nxt[g]-1; first=nz[gs[g]]
            for s in range(first+i+1, min(hi+i+1,N)+1):
                best[s]=max(best[s], min(hi,s-1-i)-lo+1)
    row=np.abs(np.diff(row))
B=np.maximum.accumulate(best)
H=np.maximum.accumulate(hg)
fail=[s for s in range(1,N+1) if B[s]*(H[s-1]-1) > s-1]
print("ultimo s que falla:", max(fail) if fail else None, "fallos:", len(fail))
for s in [10,20,50,100,200,500,1000,5000,20000]: print(s,"H",H[s-1],"B",B[s],"B(H-1)",B[s]*(H[s-1]-1))
