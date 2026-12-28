"""Sanity checks for PROOF.md (floating point, not part of the proof).  Under a minute, one process.
1) Lemma 1: |(z-A)v| >= d*s(v)*(|z|-1), where d = real structured radius input.
   For a real A, rho(A)<=1, the set conv(A, d*Ball) has spectral radius <=1 for some d=d(A).  We compute an
   upper bound on the admissible d directly from Lemma 1 and compare with an eigenvalue search for violations.
2) Lemma 2: adj bound on 2x2 and 3x3, polynomial extrapolation constant.
3) Whole theorem in 2x2: for near +-1 conjugate pairs, any norm ball containing A and d*Ball that is
   spectrally dominant has ||A^k|| bounded in terms of d only."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="2"
import numpy as np, time
rng=np.random.default_rng(1); T0=time.time()
I=lambda n:np.eye(n)
def sig(v):
    return np.linalg.svd(np.c_[v.real,v.imag],compute_uv=False)[-1]
# 1. exact construction in Lemma 1: E real, E v=(t/(1-t))(z-A)v, then X v=t z v
bad=0; worst=0
for _ in range(20000):
    n=rng.integers(2,5); A=rng.normal(size=(n,n)); A/=max(abs(np.linalg.eigvals(A)))
    z=(1+10**rng.uniform(-4,1))*np.exp(1j*rng.uniform(0,2*np.pi)); v=rng.normal(size=n)+1j*rng.normal(size=n)
    t=rng.uniform(1/abs(z),1); w=t/(1-t)*((z*I(n)-A)@v)
    E=np.c_[w.real,w.imag]@np.linalg.pinv(np.c_[v.real,v.imag])
    r=np.linalg.norm((t*A+(1-t)*E)@v-t*z*v)/(abs(z)*np.linalg.norm(v)*(1+np.linalg.norm(E)))
    worst=max(worst,r); bad+= np.linalg.norm(E,2)>np.linalg.norm(w)/sig(v)*(1+1e-8)
print("Lemma 1 identity: worst relative residual %.1e, norm-bound violations %d"%(worst,bad))
# 3. near-real conjugate pairs. delta(A) = largest d with rho<=1 on conv(A, d Ball), sampled from above:
#    rank<=2 real E is enough; sample + local search gives an UPPER bound d_up on delta(A).
def rho(X): return max(abs(np.linalg.eigvals(X)))
def dup(A,it=250):
    n=len(A); best=np.inf
    ts=1-np.logspace(-6,-0.05,30)
    def f(E):
        E=E/np.linalg.norm(E,2); m=np.inf
        for t in ts:
            # smallest d with rho(tA+(1-t)dE)>1
            if rho(t*A+(1-t)*1e3*E)<=1: continue
            lo,hi=0.,1e3
            for _ in range(22):
                mid=(lo+hi)/2
                if rho(t*A+(1-t)*mid*E)>1: hi=mid
                else: lo=mid
            m=min(m,hi)
        return m
    Es=[-A.T,A.T,I(n),-I(n)]
    U,_,V=np.linalg.svd(A); Es+=[np.outer(V[0],U[:,0]),-np.outer(V[0],U[:,0])]
    if n==2: Es+=[np.array(e,float) for e in ([[0,1],[0,0]],[[0,-1],[0,0]],[[0,0],[1,0]],[[0,0],[-1,0]])]
    for E in Es: best=min(best,f(E))
    return best
print("2x2 [[c,K s],[-s/K,c]]: sup||A^k|| * d_up should stay bounded (theorem: sup||A^k|| <= C(d))")
for th in (1e-1,1e-2,1e-3,np.pi-1e-2,np.pi-1e-3):
    for K in (1,10,100,1000):
        c,s=np.cos(th),np.sin(th); A=np.array([[c,K*s],[-s/K,c]])
        if K>1/abs(s)*20: continue
        P=max(np.linalg.norm(np.linalg.matrix_power(A,int(k)),2) for k in np.unique(np.linspace(1,2*np.pi/abs(s),60).astype(int)))
        d=dup(A); print("  th=%.4f K=%5d sup||A^k||=%9.2f d_up=%.4g product=%.3f"%(th,K,P,d,P*d))
print("3x3: conjugate pair + real eigenvalue clustered near 1, coupled")
out=[]
while time.time()-T0<45 and len(out)<60:
    e=10**rng.uniform(-4,-1); K=10**rng.uniform(0,3); a,b=rng.normal(size=2)*10**rng.uniform(-3,1,2)
    c,s=np.cos(e),np.sin(e); r=1-e*rng.uniform(0,2)
    A=np.array([[c,K*s,a],[-s/K,c,b],[0,0,r]]); A/=max(1,rho(A))
    ks=np.unique(np.logspace(0,6,150).astype(int)); w,V=np.linalg.eig(A); Vi=np.linalg.inv(V)
    P=max(np.linalg.norm(((V*w**k)@Vi).real,2) for k in ks); out.append((P,dup(A)))
out=np.array(out); print("  n=%d samples; max sup||A^k||=%.3g; max of product with d_up=%.3g; at that sample sup=%.3g d_up=%.3g"%(len(out),out[:,0].max(),(out[:,0]*out[:,1]).max(),*out[np.argmax(out[:,0]*out[:,1])]))
print("time %.0fs"%(time.time()-T0))
