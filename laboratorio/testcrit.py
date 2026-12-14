import numpy as np, sys
from twoval import maxblocks
rng=np.random.default_rng(int(sys.argv[1]))
def check(a):
    rows=[np.array(a,dtype=np.int64)]
    while len(rows[-1])>1: rows.append(np.abs(np.diff(rows[-1])))
    B=max(maxblocks(r)[0] for r in rows)  # longest {0,d} block containing d>=2
    K=B+1; H=int(max(a))
    T=(K-1)*max(H-1,0)
    # first row from which everything <=1
    last=max([i for i,r in enumerate(rows) if len(r) and r.max()>1],default=-1)
    return last<T or last==-1, last+1, T, K, H
bad=0; ratio=[]
for trial in range(20000):
    n=rng.integers(5,80)
    kind=trial%5
    if kind==0: a=rng.integers(0,rng.integers(2,10),size=n)
    elif kind==1:
        a=rng.integers(0,2,size=n); a[rng.integers(0,n)]=rng.integers(2,40)
    elif kind==2:
        per=rng.integers(1,8); base=rng.integers(0,rng.integers(2,6),size=per); a=np.resize(base,n); a[rng.integers(0,n)]+=rng.integers(1,30)
    elif kind==3:
        a=rng.integers(0,2,size=n); s=rng.integers(0,n); w=rng.integers(1,10); a[s:s+w]=rng.integers(2,30)
    else:
        a=rng.choice([0,1,2,4,8,16],size=n)
    ok,last,T,K,H=check(a)
    if not ok: bad+=1; print("BAD",list(a),last,T,K,H); break
    if H>=4 and last>0: ratio.append(last/((K-1)*(H-1)))
print("bad",bad,"max ratio last/T",max(ratio),"median",np.median(ratio))
