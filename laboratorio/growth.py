import numpy as np, time
from twoval import maxblocks
def sieve(b):
    s=np.ones(b,dtype=bool); s[:2]=False
    for p in range(2,int(b**.5)+1):
        if s[p]: s[p*p::p]=False
    return np.flatnonzero(s)
if __name__=="__main__":
    P=sieve(500000); P=P[P>=3]
    N=32000
    hg=((P[1:N+1]-P[:N])//2).astype(np.int64)
    # for prefixes n we need B_n = max block in triangle of first n semigaps. A block in row i of the prefix triangle
    # is a block in the full triangle that lies within columns j with j+i<=n. Track per row the blocks with their right end.
    checkpoints=[1000,2000,4000,8000,16000,32000]
    best={n:(0,None) for n in checkpoints}
    row=hg.copy()
    for i in range(N):
        if len(row)==0: break
        nz=np.flatnonzero(row); m=len(row)
        if len(nz):
            vals=row[nz]
            ch=np.flatnonzero(np.diff(vals)!=0)+1
            gs=np.concatenate(([0],ch)); ge=np.concatenate((ch,[len(vals)]))
            prev=np.where(gs>0, nz[np.maximum(gs-1,0)], -1)
            nxt=np.where(ge<len(vals), nz[np.minimum(ge,len(vals)-1)], m)
            good=vals[gs]>=2
            for g in np.flatnonzero(good):
                lo=prev[g]+1; hi=nxt[g]-1   # 0-based columns in row i; original positions lo..hi+i
                first=nz[gs[g]]; last=nz[ge[g]-1]
                for n in checkpoints:
                    # prefix triangle row i has columns 0..n-1-i
                    top=min(hi,n-1-i)
                    if top<first: continue
                    L=top-lo+1
                    if L>best[n][0]: best[n]=(L,(i,int(vals[gs[g]])))
        row=np.abs(np.diff(row))
    for n in checkpoints:
        H=int(hg[:n].max()); B=best[n][0]
        print(n,"H",H,"B",B,"at(row,d)",best[n][1],"B*(H-1)",B*(H-1),"log2 n %.1f"%np.log2(n))
