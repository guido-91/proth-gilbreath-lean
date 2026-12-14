import numpy as np, sys
sys.argv=['x']
exec(open('dens2.py').read().split("for s in [1000")[0])
worst=(1e9,None)
for s in list(range(41,3001))+[5000,10000,30000,100000,300000,1000000]:
    N=counts(s,45)
    ratio=max(N[k]*2**k for k in range(1,45))/s**2
    if ratio>worst[0] or worst[1] is None:
        pass
    if worst[1] is None or ratio>worst[0]: worst=(ratio,s)
    if s in (41,100,1000,3000,10000,100000,1000000): print(s, "max_k N*2^k/s^2 =", round(ratio,4))
print("peor cociente:",worst)
