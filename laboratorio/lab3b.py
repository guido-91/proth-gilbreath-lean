import numpy as np, json
def primes(n):
    s=np.ones(n+1,bool); s[:2]=0
    for p in range(2,int(n**.5)+1):
        if s[p]: s[p*p::p]=0
    return np.nonzero(s)[0]
P=primes(3_000_000); hg=((P[2:]-P[1:-1])//2).astype(np.int64)
# densidad de unos en filas profundas de halfGaps
row=hg.copy(); dens={}
for i in range(0,2049):
    if i in (100,160,200,400,800,1200,1600,2048): dens[i]=(float((row==1).mean()), int(row.max()))
    row=np.abs(np.diff(row))
print("densidad de 1 y max por fila:",dens)
def absorb(base, pert, maxrows):
    b=base; p=pert
    for i in range(maxrows):
        if p.max()<=b.max(): return i
        b=np.abs(np.diff(b)); p=np.abs(np.diff(p))
    return None
H=500; out=[]
for name in ("meseta","alternante","rampa","rampa_doble"):
    for w in (250,500,1000,2000):
        Ts=[]
        for pos in (40000,90000,150000):
            maxrows=int(3*H+2*w+200); W=2*maxrows+w+20
            base=hg[pos-W//2:pos-W//2+W].copy(); pert=base.copy(); c0=W//2-w//2
            if name=="meseta": v=np.full(w,H)
            elif name=="alternante": v=np.where(np.arange(w)%2==0,H,0)
            elif name=="rampa": v=np.linspace(H//2,H,w).astype(np.int64)
            else: v=np.concatenate([np.linspace(H//2,H,w//2),np.linspace(H,H//2,w-w//2)]).astype(np.int64)
            pert[c0:c0+w]=v
            Ts.append(absorb(base,pert,maxrows))
        out.append((name,w,Ts))
        print(name,w,Ts,[round(t/H,2) if t else None for t in Ts])
json.dump(dict(dens=dens,adv=out),open('lab3b.json','w'))
