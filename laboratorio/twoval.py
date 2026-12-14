import numpy as np, sys
def maxblocks(row):
    """longest block of entries in {0,d} with d>=2 containing a d; and longest zero block"""
    n=len(row)
    nz=np.flatnonzero(row)
    if len(nz)==0: return 0,n
    gaps=np.diff(np.concatenate(([-1],nz,[n])))-1
    zmax=gaps.max()
    vals=row[nz]
    # group starts where value changes
    ch=np.flatnonzero(np.diff(vals)!=0)+1
    gs=np.concatenate(([0],ch)); ge=np.concatenate((ch,[len(vals)]))  # [gs,ge)
    prev=np.where(gs>0, nz[np.maximum(gs-1,0)], -1)
    nxt=np.where(ge<len(vals), nz[np.minimum(ge,len(vals)-1)], n)
    L=nxt-prev-1
    good=vals[gs]>=2
    dmax=L[good].max() if good.any() else 0
    return dmax,zmax
def analyze(a,depth=None):
    row=np.array(a,dtype=np.int64); depth=depth or len(a)-1
    D=Z=0; where=None
    for i in range(depth):
        d,z=maxblocks(row)
        if d>D: D=d; where=i
        Z=max(Z,z)
        row=np.abs(np.diff(row))
        if len(row)==0: break
    return D,Z,where
if __name__=="__main__":
    def primerange(a,b):
        s=np.ones(b,dtype=bool); s[:2]=False
        for p in range(2,int(b**.5)+1):
            if s[p]: s[p*p::p]=False
        return [int(x) for x in np.flatnonzero(s) if x>=a]
    for N in [500,1000,2000,4000,8000]:
        P=list(primerange(3,10**6))[:N+1]
        hg=[(q-p)//2 for p,q in zip(P,P[1:])]
        print(N, "max {0,d}-block (d>=2), max zero block, row:", analyze(hg))
