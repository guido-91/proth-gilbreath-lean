import numpy as np
def sieve(n):
    s=np.ones(n//2,dtype=bool); s[0]=False
    for i in range(1,int(n**.5)//2+1):
        if s[i]: p=2*i+1; s[p*p//2::p]=False
    return 2*np.flatnonzero(s)+1
P=sieve(2*10**7)
def counts(s,K=40):
    row=((P[1:s+1]-P[:s])//2).astype(np.int64)
    N=np.zeros(K,dtype=np.int64); n=0
    while len(row) and row.max()>1:
        m=len(row); nz=np.flatnonzero(row); vals=row[nz]
        ch=np.flatnonzero(np.diff(vals)!=0)+1
        gs=np.concatenate(([0],ch)); ge=np.concatenate((ch,[len(vals)]))
        for g0,g1 in zip(gs,ge):
            if vals[g0]<2: continue
            lo=(nz[g0-1]+1) if g0>0 else 0; hi=(nz[g1]-1) if g1<len(vals) else m-1
            ds=nz[g0:g1]; pts=np.concatenate(([lo-1],ds,[hi+1])); gaps=np.diff(pts)-1
            for k in range(1,K):
                tot=hi-lo-k+2
                if tot<=0: break
                N[k]+=tot-np.sum(np.maximum(gaps-k+1,0))
        row=np.abs(np.diff(row))
    return N
for s in [1000,10000,100000,1000000]:
    N=counts(s)
    ks=np.flatnonzero(N); kmax=ks.max()
    for rho_name,lr in [("1/2",1.0),("2^-0.9",0.9)]:
        C=max(N[k]*2**(lr*k)/s for k in ks)
        print(s,"B=",kmax,"rho",rho_name,"C minimo (N_s(k) <= C*s*rho^k):",round(C,1))
