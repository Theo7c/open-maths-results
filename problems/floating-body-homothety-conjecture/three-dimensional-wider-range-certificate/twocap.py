"""Two-cap test (T). Copy of john-contact-work/cert.py with exact cosine tables, tighter assertion and a D-range argument. Verification is integer/Fraction only (function `verify`);
floating point (LP) is used only to propose the quadratic form Q.
usage: python cert.py lam_lo lam_hi   (integers, units 1/1000)"""
import sys, time, os
from fractions import Fraction as Fr
from math import isqrt
import numpy as np, numba as nb
from math import factorial
if not __debug__: raise SystemExit("assertions must be active")
S=1<<20
NZ=int(os.environ.get("NZ","256")); NP=2*NZ   # sphere cells: z in [0,1], phi in [0,pi]; NZ a power of 2
assert NZ<=512 and S%NZ==0
NA=1440                            # alpha grid: multiples of (pi/2)/NA
def fl(q): return q.numerator//q.denominator
def ce(q): return -((-q.numerator)//q.denominator)
PL,PH=Fr(314159265358979,10**14),Fr(314159265358980,10**14)
def cosb(q):                       # exact integer bounds of S*cos(pi*q), 0<=q<=1, by Taylor sums ending in -/+ terms
    lo2,hi2=(PL*q)**2,(PH*q)**2; T=lambda x2,n:sum((-1)**m*x2**m/factorial(2*m) for m in range(n))
    return fl(S*T(hi2,14)),ce(S*T(lo2,13))
def costab(N,span):                # floor/ceil of S*cos(span*pi*j/N), j=0..N
    v=[cosb(span*Fr(j,N)) for j in range(N+1)]
    return tuple(np.array([x[e] for x in v],np.int64) for e in (0,1))
CP=costab(NP,Fr(1)); CA=costab(NA,Fr(1,2))
ZE=np.array([j*S//NZ for j in range(NZ+1)],np.int64)              # exact
QE_lo=np.array([isqrt(S*S-int(z)**2) for z in ZE],np.int64)
QE_hi=np.array([isqrt(S*S-int(z)**2-1)+1 if z<S else 0 for z in ZE],np.int64)

@nb.njit(cache=True)
def imul(a0,a1,b0,b1):             # interval product, scale S, outward
    p=(a0*b0,a0*b1,a1*b0,a1*b1)
    return min(p)>>20, -((-max(p))>>20)
@nb.njit(cache=True)
def total(ZE,Ql,Qh,Cl,Ch,ca,sa,extra,A,B,C,K,a,b,rl,rlo2,rhi2,wt):
    # returns sum over sphere cells and shells of wt*[bracket]_+ (scale S * 2^16)
    m=len(a); tot=0; H=1<<19; nz=len(ZE)-1; nf=len(Cl)-1
    for i in range(nz):
        z0,z1=ZE[i],ZE[i+1]; q0,q1=Ql[i+1],Qh[i]
        zz0,zz1=(z0*z0)>>20, -((-z1*z1)>>20)
        for j in range(nf):
            x0,x1=imul(q0,q1,Cl[j+1],Ch[j])
            if x0>=0: xx0,xx1=(x0*x0)>>20,-((-x1*x1)>>20)
            elif x1<=0: xx0,xx1=(x1*x1)>>20,-((-x0*x0)>>20)
            else: xx0,xx1=0,-((-max(x0*x0,x1*x1))>>20)
            xz=imul(x0,x1,z0,z1)
            Qm=K+imul(A,A,xx0,xx1)[1]+imul(B,B,zz0,zz1)[1]+imul(C,C,xz[0],xz[1])[1]
            s=0
            for e in range(2):     # two end angles of the alpha cell
                u=imul(ca[e,0],ca[e,1],z0,z1); v=imul(sa[e,0],sa[e,1],x0,x1)
                s=max(s,u[1]+v[1],-(u[0]+v[0]))
            s+=extra
            for l in range(m):
                if ((z0*rl[l])>>20)>S: break          # cell outside |y.u0|<=1 on this shell
                k=0
                if s>=a[l]: k+=H
                if z0>=b[l]: k-=H
                if Qm>0: k+=-((-Qm*rhi2[l])>>20)
                else:    k+=-((-Qm*rlo2[l])>>20)
                if k>0: tot+=k*wt[l]
    return tot
def shells(D1): return 1 if D1<=Fr(26,25) else 2 if D1<=Fr(11,10) else 4 if D1<=Fr(5,4) else 6 if D1<=Fr(3,2) else 8
def verify(l0,l1,D0,D1,i0,i1,q):
    """True => no solution with lam in [l0,l1], max h/min h in [D0,D1] (D>1), alpha in cell [i0,i1]."""
    A,B,C,K=q                      # Q=K+A x^2+B z^2+C xz, trace-free: 3K+A+B=0
    assert 3*K+A+B==0 and max(map(abs,(A,B,C)))<=4*S+3 and abs(K)<=3*S
    assert 1<=D0<=D1<=2
    m=shells(D1); a=[];b=[];rl=[];r2l=[];r2h=[];wt=[]; rhs=Fr(0)
    for i in range(m):
        t0,t1=Fr(i,m),Fr(i+1,m)
        R0=1+t0*(D0-1); R1=1+t1*(D1-1)
        a.append(fl(S*l0*D0/(1+t1*(D0-1)))); b.append(ce(S*l1/R0))
        rl.append(fl(S*R0)); r2l.append(fl(S*R0*R0)); r2h.append(ce(S*R1*R1)); wt.append(ce((1<<16)*R1*R1/m))
        rhs+=max(Fr(0),min(l*(1-l*l*R1*R1) for l in (l0,l1)))/m
    ca=np.array([[CA[0][i],CA[1][i]] for i in (i0,i1)],np.int64)
    sa=np.array([[CA[0][NA-i],CA[1][NA-i]] for i in (i0,i1)],np.int64)
    da=Fr(i1-i0,NA)*Fr(1571,1000)  # > cell width (pi/2<1.571)
    ex=ce(S*da*da/8)+2
    arr=lambda v:np.array([int(x) for x in v],np.int64)
    tot=int(total(ZE,QE_lo,QE_hi,CP[0],CP[1],ca,sa,ex,A,B,C,K,*map(arr,(a,b,rl,r2l,r2h,wt))))
    lhs=Fr(4*tot,NZ*NP*S*(1<<16))
    return float((rhs-lhs)/rhs)    if rhs>lhs else float((rhs-lhs)/rhs) if rhs>0 else -9.
# ---------- proposals (floating point) ----------
from scipy.optimize import linprog
import scipy.sparse as sp
LG=int(os.environ.get("LG","14")); _z=(np.arange(LG)+.5)/LG; _f=(np.arange(2*LG)+.5)*np.pi/(2*LG)
_Z,_F=[g.ravel() for g in np.meshgrid(_z,_f,indexing="ij")]; _X=np.sqrt(1-_Z**2)*np.cos(_F)
memo={}
def propose(l,D,al):
    key=(round(l,4),round(D,4),round(al,4))
    if key in memo: return memo[key]
    m=1 if D<1.05 else 3; n=len(_Z); F=np.c_[_X**2-1/3,_Z**2-1/3,_X*_Z]
    s1=abs(np.cos(al)*_Z+np.sin(al)*_X); As=[];bs=[];c=[]
    sm=lambda v:np.clip(.5+v/.05,0,1)      # slight smoothing
    for i in range(m):
        r=1+(i+.5)/m*(D-1); ok=(_Z*r<=1)
        k=.5*sm(s1-l*D/r)-.5*sm(_Z-l/r); k=np.where(ok,k,-99)
        e=sp.lil_matrix((n,m*n)); e.setdiag(-1,k=i*n)
        G=F*r*r*ok[:,None]
        As.append(sp.hstack([sp.csr_matrix(G),e.tocsr()])); bs.append(-k); c.append(np.full(n,r*r))
    r=linprog(np.r_[0,0,0,np.concatenate(c)],A_ub=sp.vstack(As).tocsr(),b_ub=np.concatenate(bs),
              bounds=[(-4,4)]*3+[(0,None)]*(m*n),method="highs")
    a,b,cc=r.x[:3]; A=3*round(a*S/3);B=3*round(b*S/3)
    memo[key]=(A,B,int(round(cc*S)),-(A+B)//3); return memo[key]
def near(l,D,al):                  # shared coarse node
    gD=[1.01,1.04,1.08,1.13,1.2,1.3,1.4,1.5,1.62,1.75]
    d=min(gD,key=lambda g:abs(g-D)); h=np.radians(4)
    return propose(round(l/.01)*.01,d,max(1,round(al/h))*h)
stats=[0,9.,0]
def cover(l0,l1,D0,D1,i0,i1,dep=0):
    if Fr(int(CA[0][i1]),S)*D0>1: return []     # cos(alpha)*D>1 on the whole cell: impossible
    l,D,al=float(l0+l1)/2,float(D0+D1)/2,(i0+i1)/2/NA*np.pi/2
    best=-9
    for pr in (near,propose):
        v=verify(l0,l1,D0,D1,i0,i1,pr(l,D,al)); best=max(best,v); stats[2]+=1
        if v>0: stats[0]+=1; stats[1]=min(stats[1],v); return []
        if v<-.6: break
    if dep>=MAXD or time.time()-T0>LIMIT: return [(float(l0),float(l1),float(D0),float(D1),i0*90/NA,i1*90/NA,round(best,3))]
    out=[]
    # split the direction with the largest threshold shift
    sh=[float(l1-l0)*1.5,float(D1-D0)*l,(i1-i0)/NA*1.57]
    k=int(np.argmax(sh))
    if k==2 and i1-i0<2: k=int(np.argmax(sh[:2]))
    if k==0: h=(l0+l1)/2; P=[(l0,h,D0,D1,i0,i1),(h,l1,D0,D1,i0,i1)]
    elif k==1: h=(D0+D1)/2; P=[(l0,l1,D0,h,i0,i1),(l0,l1,h,D1,i0,i1)]
    else: h=(i0+i1)//2; P=[(l0,l1,D0,D1,i0,h),(l0,l1,D0,D1,h,i1)]
    for p in P: out+=cover(*p,dep+1)
    return out
T0=time.time(); MAXD=9; LIMIT=float(os.environ.get("LIMIT","50"))
if __name__=="__main__":           # twocap.py l0 l1 (1/1000) Dlo (1/200): covers D in [Dlo, 1.83]
    l0,l1,dl=map(int,sys.argv[1:4]); assert 0<l0<l1<1000 and 200<=dl<366; g=[dl]
    while g[-1]<366: g.append(min(366,g[-1]+max(4,(g[-1]-190)//6)))
    bad=[]
    for x,y in zip(g,g[1:]):
        for i in range(0,NA,32): bad+=cover(Fr(l0,1000),Fr(l1,1000),Fr(x,200),Fr(y,200),i,i+32)
        if len(bad)>40: break
    print(f"lam [{l0},{l1}]/1000 D [{dl},366]/200:","COVERED" if not bad else f"NOT COVERED ({len(bad)})","accepted",stats[0],"least margin %.5f"%stats[1],"NZ",NZ,"time %.0f"%(time.time()-T0),bad[:2])
