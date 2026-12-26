"""L(l1): lower bound of V(u0,l1)/|K| over all inertia-position K (min h=1 at u0, K in sqrt(10/3)B, |y.u0|<=1).
U(l2): upper bound of V(u1,l2)/|K| over all inertia-position K (max h=1 at u1, K in B, K contains sqrt(3/10)B and +-u1).
LP proposes (T,a); exact Fractions verify on z-cells x p-cells.  usage: taucert.py L 0.516 | U 0.7"""
import sys, numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
if not __debug__: raise SystemExit("assertions must be active")
mode=sys.argv[1]; l=F(sys.argv[2]); sg=1 if mode=="L" else -1
PMAX=F(18258,10000); PMIN=F(5477,10000)   # 1.8258^2>10/3 ; .5477^2<3/10
assert PMAX**2>F(10,3) and PMIN**2<F(3,10)
def rng(z0,z1):            # p range for |z| in [z0,z1]
    if mode=="L": return F(1),(min(PMAX,1/z0) if z0>0 else PMAX)
    return PMIN,F(1)
def propose(N=150,J=30):
    A=[];b=[]
    for i in range(N):
        z=(i+.5)/N; lo,hi=map(float,rng(F(2*i+1,2*N),F(2*i+1,2*N)))
        for p in list(np.linspace(lo,hi,J))+[min(max(float(l)/z,lo),hi)]:
            k=.5*max(p**3-(float(l)/z)**3,0)/3; row=np.zeros(N+2)
            # sg*(k - T p^3/3 + a P2 p^5/5) >= t_i
            row[0]=sg*p**3/3; row[1]=-sg*(1.5*z*z-.5)*p**5/5; row[2+i]=1; A.append(row); b.append(sg*k)
    r=linprog(np.r_[-sg,0,np.zeros(N)],A_ub=np.array(A),b_ub=b,A_eq=[np.r_[0,0,np.ones(N)]],b_eq=[0],bounds=[(None,None)]*(N+2),method="highs")
    return r.x[0],r.x[1]
def check(T,a,N=1000,J=200):
    """exact: lower bound of sum over z cells of min_p sg*(k-T p^3/3+a P2 p^5/5)"""
    assert T>=0
    S=1<<40; dn=lambda q:F((q.numerator*S)//q.denominator,S); tot=F(0)
    for i in range(N):
        z0,z1=F(i,N),F(i+1,N); lo,hi=rng(z0,z1); best=None
        P=[dn(lo+(hi-lo)*F(j,J)) for j in range(J)]+[hi]; P[0]=min(P[0],lo)
        c0,c1=sorted((a*(3*z0*z0-1)/2,a*(3*z1*z1-1)/2))
        if sg<0: c0,c1=-c1,-c0
        for p0,p1 in zip(P,P[1:]):
            # combine k and T-term on pieces: k=(p^3-(l/z)^3)_+/6
            if sg>0:   # lower bd: k>=max(0,(p^3-(l/z0)^3)/6); minus T p^3/3
                v=-T*p1**3/3
                if z0>0 and p0*z0>=l: v=max(v,min((F(1,6)-T/3)*p**3 for p in (p0,p1))-(l/z0)**3/6)
            else:      # lower bd of T p^3/3 - k, k<=max(0,(p^3-(l/z1)^3)/6)
                v=T*p0**3/3
                if p1*z1>l: v=min(v,min((T/3-F(1,6))*p**3 for p in (p0,p1))+(l/z1)**3/6)
            v+=min(c0*p0**5,c0*p1**5)/5; best=v if best is None else min(best,v)
        tot+=dn(best)
    return tot/N
T,a=propose(); print(mode,l,"LP value T=%.5f a=%.4f"%(T,a),"ball %.5f"%((1-float(l))**2*(2+float(l))/4),flush=True)
aa=F(round(a*10**6),10**6)
for d in (F(1,1000),F(2,1000),F(3,1000),F(5,1000)):
    TT=F(round(T*10**4),10**4)-sg*d; s=check(TT,aa); print("  exact check T=",float(TT),"slack %.6f"%float(s),"PROVED" if s>0 else "no",flush=True)
    if s>0: break
