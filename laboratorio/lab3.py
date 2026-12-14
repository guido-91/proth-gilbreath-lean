import numpy as np, json, time
t0=time.time()
def primes(n):
    s=np.ones(n+1,bool); s[:2]=0
    for p in range(2,int(n**.5)+1):
        if s[p]: s[p*p::p]=0
    return np.nonzero(s)[0]
P=primes(3_000_000); hg=((P[2:]-P[1:-1])//2).astype(np.int64)
res={}
# ---------- A: clústeres de diámetro w comparable a H sobre halfGaps ----------
def absorb(base, pert, maxrows):
    b=base.astype(np.int64); p=pert.astype(np.int64)
    for i in range(maxrows):
        if p.max()<=b.max(): return i
        b=np.abs(np.diff(b)); p=np.abs(np.diff(p))
    return None
rng=np.random.default_rng(5)
A=[]
for H in (200,500,1000):
    for wf in (0.1,0.5,1,2,4):
        w=max(1,int(wf*H))
        for rho in (0.1,0.5,1.0):
            for pos in (40000,90000,150000):
                maxrows=int(2.5*H+2*w+200)
                W=2*maxrows+w+20
                base=hg[pos-W//2:pos-W//2+W].copy(); pert=base.copy()
                c0=W//2-w//2
                idx=np.arange(c0,c0+w)
                k=max(1,int(round(rho*w)))
                sel=np.sort(rng.choice(idx,size=k,replace=False)) if k<w else idx
                hts=rng.integers(H//2,H+1,size=len(sel)); hts[len(sel)//2]=H
                pert[sel]=hts
                T=absorb(base,pert,maxrows)
                A.append(dict(H=H,w=w,rho=rho,pos=pos,k=len(sel),T=T))
print("A listo",time.time()-t0)
res['A']=A
# ---------- B: erosión en Exp(1) ----------
N=400000; rng=np.random.default_rng(9)
row=rng.exponential(1,N); B=[]
for i in range(0,4097):
    if i in (0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096) or i%64==0:
        q=np.quantile(row,[0.5,0.99,0.999]); B.append(dict(i=i,c=float(row.mean()),max=float(row.max()),q99=float(q[1]),q999=float(q[2])))
    row=np.abs(np.diff(row))
res['B']=B
print("B listo",time.time()-t0)
# ---------- C: un pico de altura H en fondo Exp(1): altura del exceso por fila ----------
C=[]
rng=np.random.default_rng(13)
for H in (15,20,30,40):
    for rep in range(3):
        maxrows=6000; W=2*maxrows+10
        base=rng.exponential(1,W); pert=base.copy(); pert[W//2]=H
        b,p=base,pert; trace=[]; T=None
        for i in range(maxrows):
            d=np.abs(p-b).max()
            if i%50==0: trace.append((i,float(d),float(p.max()),float(b.max())))
            if T is None and p.max()<=b.max(): T=i
            if T is not None and i>T+50: break
            b=np.abs(np.diff(b)); p=np.abs(np.diff(p))
        C.append(dict(H=H,rep=rep,T=T,trace=trace[:200]))
res['C']=C
print("C listo",time.time()-t0)
json.dump(res,open('lab3.json','w'))
