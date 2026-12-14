import numpy as np
def sieve(n):
    s=np.ones(n//2,dtype=bool); s[0]=False
    for i in range(1,int(n**.5)//2+1):
        if s[i]: p=2*i+1; s[p*p//2::p]=False
    return 2*np.flatnonzero(s)+1
P=sieve(10**8); b=(P%4==3)
print("P(repetir clase mod 4) <1e8:", round(np.mean(b[1:]==b[:-1]),5))
s=100000
row=((P[1:s+1]-P[:s])//2).astype(np.int64)
N=np.zeros(40,dtype=np.int64)
while row.max()>1:
    n=len(row); nz=np.flatnonzero(row)
    vals=row[nz]; ch=np.flatnonzero(np.diff(vals)!=0)+1
    gs=np.concatenate(([0],ch)); ge=np.concatenate((ch,[len(vals)]))
    for g0,g1 in zip(gs,ge):
        d=vals[g0]
        if d<2: continue
        lo=(nz[g0-1]+1) if g0>0 else 0; hi=(nz[g1]-1) if g1<len(vals) else n-1
        ds=nz[g0:g1]  # positions of d inside block [lo,hi]
        for k in range(1,40):
            # windows [a,a+k-1] within [lo,hi] containing at least one d
            a_lo, a_hi = lo, hi-k+1
            if a_hi<a_lo: break
            # windows containing no d: count windows inside zero gaps
            pts=np.concatenate(([lo-1],ds,[hi+1]))
            gaps=np.diff(pts)-1
            nod=np.sum(np.maximum(gaps-k+1,0))
            N[k]+= (a_hi-a_lo+1)-nod
    row=np.abs(np.diff(row))
ks=np.arange(6,19); y=np.log2(N[ks])
print("ajuste log2 N(k), k=6..18: pendiente %.3f, ordenada %.2f"%tuple(np.polyfit(ks,y,1)))
print("razones", np.round(N[7:19]/N[6:18],3))
