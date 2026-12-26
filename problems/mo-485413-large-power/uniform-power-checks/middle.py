"""Failures and min of (tr A^s-||A^s||^2) sqrt(s)/d at s=2^j between 2 and 16 d^2. Seeded; evidence only."""
import numpy as np, math, time
t0=time.time()
for d,n in ((10,3000),(20,2000),(40,800),(80,250),(160,50)):
    rng=np.random.default_rng(1000+d); J=int(math.log2(16*d*d)); f=np.zeros(J,int); m=np.full(J,9.)
    for _ in range(n):
        V=rng.standard_normal((d,d)); V/=np.linalg.norm(V,axis=0); A=np.eye(d)
        for i in range(d): A-=np.outer(V[:,i],V[:,i]@A)
        for j in range(J):
            A=A@A; q=(np.trace(A)-(A*A).sum())*2**((j+1)/2)/d
            f[j]+=q<0; m[j]=min(m[j],q)
    print("d",d,"n",n); print("  s     ",[2**(j+1) for j in range(J)]); print("  fails ",f.tolist()); print("  min   ",[float('%.2g'%x) for x in m],flush=True)
print("sec",time.time()-t0)
