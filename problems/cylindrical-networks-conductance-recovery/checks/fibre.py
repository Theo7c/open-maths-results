"""Fibre test: all positive conductances with the same universal response on a mixed network
(random starts, least squares in log-conductance). Usage: fibre.py SEED K M STARTS"""
import sys,random,numpy as np
from scipy.optimize import least_squares
import check; check.NF=8          # 8 z-values, enough to pin the rational symbol at these sizes
sd,k,m,N=map(int,sys.argv[1:]); rng=random.Random(sd); net=check.Net(k,m,rng)
net.insert(0,0); t=0
for _ in range(60): t+=t<3 and net.swap(0,rng.randrange(len(net.p[0])))
for _ in range(60): t+=t<4 and net.swap(0,rng.randrange(len(net.p[0])))
x0=np.log([e[3] for e in net.edges]); core=net.core
def f(x):
    for e,v in zip(net.edges,np.exp(x)): e[3]=float(v)
    return net.symbol()
T=f(x0); r=lambda x:(lambda d:np.r_[d.real.ravel(),d.imag.ravel()])(f(np.clip(x,-9,9))-T)
J=least_squares(r,x0,max_nfev=1).jac; sv=np.linalg.svd(J,compute_uv=0)
np.random.seed(sd); sols=[]
for _ in range(N):
    s=least_squares(r,x0+np.random.normal(0,1.2,len(x0)),xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=80)
    if abs(s.fun).max()<1e-9 and not any(abs(s.x-y).max()<1e-4 for y in sols): sols.append(s.x)
out=max(abs(y[core:]-x0[core:]).max() for y in sols)
def radii(y): return sorted(round(float(sum(y[2*k*j+1:2*k*(j+1):2]-y[2*k*j:2*k*(j+1):2])),5) for j in range(m))
print(dict(k=k,m=m,edges=len(x0),core=core,hist=net.hist,sv_ratio=float('%.2g'%(sv[-1]/sv[0])),solutions=len(sols),max_change_noncore=float('%.1g'%out),radii_sets={tuple(radii(y)) for y in sols}))
