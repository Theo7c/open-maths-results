"""Certificate for the one-sided weighted criterion (W), cube group, lambda-cells below 1/sqrt3.
 python wcheck.py nY sub nU levels iters  DEN  a:b a:b ...     (lambda-cells [a/DEN, b/DEN])
FLOATING POINT IS USED ONLY to propose weights w and cell centres (function propose, function centre). A proposed w is rounded to
integers and accepted only by verify(), which uses integers and fractions with outward rounding.
Units: lengths and dot products 2^-30 ; areas 2^-22 ; weights 2^-10 ; shell weights 2^-18."""
import sys,time,itertools
import numpy as np,numba as nb
from fractions import Fraction as Fr
from math import isqrt
M=1<<15;SA=1<<22;SW=1<<10;SR=1<<18;WMAX=8192
Q_,F_,D_=1000000,707107,577350                     # corners (Q,0,0),(F,F,0),(D,D,D) lie on the edges of the chamber x>=y>=z>=0
PL,PU=Fr(314159265358979,10**14),Fr(314159265358980,10**14)
RN=[Fr(x,1000) for x in(1000,1015,1035,1060,1090,1125,1165,1210,1270,1340,1430,1550,1733)];J=len(RN)-1;assert RN[-1]**2>3
fl=lambda x:x.numerator//x.denominator
ce=lambda x:-((-x.numerator)//x.denominator)
dot=lambda a,b:a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
# ---- cells: (N, three index pairs); the corner (i,j) of the N-grid is the point below. A cell is the cone over a flat triangle.
def corner(N,p): i,j=p;return ((N-i-j)*Q_+i*F_+j*D_,i*F_+j*D_,j*D_)
def grid(N):
    o=[]
    for i in range(N):
        for j in range(N-i):
            o.append((N,((i,j),(i+1,j),(i,j+1))))
            if i+j<N-1:o.append((N,((i+1,j),(i+1,j+1),(i,j+1))))
    return o
def split(c):                                       # the four half-size triangles, in the 2N-grid
    N,(a,b,d)=c;s=lambda p,q:(p[0]+q[0],p[1]+q[1]);ab,bd,ad=s(a,b),s(b,d),s(a,d);t=lambda p:(2*p[0],2*p[1])
    return [(2*N,(t(a),ab,ad)),(2*N,(ab,t(b),bd)),(2*N,(ad,bd,t(d))),(2*N,(ab,bd,ad))]
def centre(T):                                      # any integer vector near the cell is allowed
    v=[np.array(P,float)/np.sqrt(dot(P,P)) for P in T];n=np.cross(v[1]-v[0],v[2]-v[0]);n/=np.linalg.norm(n);n*=np.sign(n@v[0])
    c=sum(v);c/=np.linalg.norm(c);R=lambda x:max(np.linalg.norm(p-x) for p in v)
    return tuple(int(x) for x in np.rint((n if R(n)<R(c) else c)*M))
def geom(cells,area):                               # integer centres C, radii >= 2^30 |v-C/M| on the cell, areas >= 2^22*48*(solid angle)
    C=[];r=[];A=[]
    for N,t in cells:
        T=[corner(N,p) for p in t];c=centre(T);cc=dot(c,c);assert abs(cc-M*M)<=8*M        # |C/M| <= 1+2^-13
        lo=[isqrt(dot(P,P)<<40) for P in T];m=0                                             # lo <= 2^20|P| < lo+1
        for P,n in zip(T,lo):                                                               # max distance is at a corner (all s>0)
            s=dot(P,c);assert s>0;m=max(m,(1<<60)+(cc<<30)-(s<<81)//(M*(n+1)))
        C.append(c);r.append(isqrt(m)+1)
        if area:                                                                            # angle = 2 atan(det/den) <= 2 det/den
            a,b,d=T;x=[b[1]*d[2]-b[2]*d[1],b[2]*d[0]-b[0]*d[2],b[0]*d[1]-b[1]*d[0]];det=dot(a,x);assert det>0
            den=lo[0]*lo[1]*lo[2]+((dot(a,b)*lo[2]+dot(b,d)*lo[0]+dot(a,d)*lo[1])<<40);A.append((96*SA*det<<60)//den+1)
    return np.array(C,np.int64),np.array(r,np.int64),np.array(A,np.int64)
infl=lambda r:r+(r>>13)+1                           # factor 1+2^-13 for the length of the other centre
PM=np.array(list(itertools.permutations(range(3))),np.int64)
@nb.njit(parallel=True,cache=True)
def upper(Y,eY,Z,eZ,AZ,own,n,th,PM):                # T[j,i,o] = sum_{z in o} AZ * #{g mod +-1 : |gY.Z|+e >= th_j},  th descending
    ny=len(Y);J=len(th);T=np.zeros((J,ny,n),np.int32)
    for i in nb.prange(ny):
        c=np.zeros((J,n),np.int64)
        for z in range(len(Z)):
            e=eY[i]+eZ[z];o=own[z];w=AZ[z]
            for p in range(6):
                A=Y[i,PM[p,0]]*Z[z,0];B=Y[i,PM[p,1]]*Z[z,1];C=Y[i,PM[p,2]]*Z[z,2]
                for q in (A+B+C,A+B-C,A-B+C,A-B-C):
                    q=abs(q)+e
                    if q<th[J-1]:continue
                    j=0
                    while th[j]>q:j+=1
                    c[j,o]+=w
        for j in range(J):
            if j>0:c[j]+=c[j-1]
            for o in range(n):T[j,i,o]=c[j,o]
    return T
@nb.njit(parallel=True,cache=True)
def lower(U,eU,Y,eY,th,PM):                         # K[j,i,u] = #{g mod +-1 : |gY.U|-e >= th_j} ;  mx = max|gY.U| - e
    nu=len(U);ny=len(Y);J=len(th);K=np.zeros((J,ny,nu),np.int8);mx=np.zeros((ny,nu),np.int64)
    for i in nb.prange(ny):
        c=np.zeros(J,np.int64)
        for u in range(nu):
            c[:]=0;m=0;e=eY[i]+eU[u]
            for p in range(6):
                A=U[u,PM[p,0]]*Y[i,0];B=U[u,PM[p,1]]*Y[i,1];C=U[u,PM[p,2]]*Y[i,2]
                for q in (A+B+C,A+B-C,A-B+C,A-B-C):
                    q=abs(q)-e;m=max(m,q)
                    if q<th[J-1]:continue
                    j=0
                    while th[j]>q:j+=1
                    c[j]+=1
            s=0
            for j in range(J):s+=c[j];K[j,i,u]=s
            mx[i,u]=m
    return K,mx
class Mesh:
    def __init__(s,nY,sub):
        yc=grid(nY);zc=yc;own=list(range(len(yc)))
        for _ in range(sub):own=[o for o in own for _ in range(4)];zc=[k for c in zc for k in split(c)]
        s.n=len(yc);s.Y,s.eY,_=geom(yc,False);s.Z,r,s.AZ=geom(zc,True);s.eZ=infl(r);s.own=np.array(own)
        s.A=np.zeros(s.n,np.int64);np.add.at(s.A,s.own,s.AZ)
        E=int(s.A.sum())-fl(4*PL*SA);assert E>=0 and 24*int(s.A.max())<2**31;s.E=E             # total excess of the area bounds (units 2^-22)
    def lam(s,a,b):
        assert 0<a<b and b*RN[-1]<=1;s.a,s.b=a,b;one=1<<30
        s.T=upper(s.Y,s.eY,s.Z,s.eZ,s.AZ,s.own,s.n,np.array([fl(one*a/r) for r in RN[1:]]),PM)
        s.thK=np.array([ce(one*b/r) for r in RN[:-1]]);s.lim=[ce(one/r) for r in RN[:-1]]
        R3=[(q**3-p**3)/3 for p,q in zip(RN,RN[1:])];s.Rl=[fl(SR*x) for x in R3];s.Ru=[ce(SR*x) for x in R3]
        area=lambda l,p,q:l*((q-p)-l*l*(q**3-p**3)/3)              # (1/pi) int_p^q pi l(1-l^2r^2)dr, concave in l
        c=0;s.C=[]
        for p,q in zip(RN,RN[1:]):c+=min(area(a,p,q),area(b,p,q));s.C.append(fl(PL*c*48*SA*SR))
        s.Tf=[s.T[j].astype(np.float32)*np.float32(float(R3[j])/SA/48) for j in range(J)]
    def dirs(s,cells):
        U,r,_=geom(cells,False);s.K,mx=lower(U,infl(r),s.Y,s.eY,s.thK,PM);s.need=np.array([mx<=l for l in s.lim])
def propose(s,iters,tmax,marg=1.5e-3,shift=.02):    # untrusted floating point: monotone iteration for w, one column per direction cell
    f=np.float32;A=(s.A/SA).astype(f);n=s.K.shape[2];act=np.arange(n);w=np.ones((s.n,n),f);out=w.copy();t0=time.time()
    K=np.array([s.K[j]*f(s.Rl[j]/SR/48) for j in range(J)]);N=s.need;CC=np.array([c/48/SA/SR for c in s.C],f)
    for k in range(iters):
        Q=A@w;cum=0;m=np.full(w.shape,-np.inf,f)
        for j in range(J):cum=cum+s.Tf[j]@w-K[j]*Q;m=np.where(N[j],np.maximum(m,cum/CC[j]),m)
        d=m-w;wm=Q/f(4*np.pi);ok=d.max(0)/wm<-marg;out[:,act]=w/wm
        w=w+np.maximum(d+f(shift)*wm,0);w/=(A@w)/f(4*np.pi)
        if ok.any():q=~ok;act=act[q];w=w[:,q];K=K[:,:,q];N=N[:,:,q]
        if len(act)==0 or time.time()-t0>tmax:break
    return np.clip(np.rint(out*SW),1,WMAX).astype(np.int64)
def verify(s,w):                                    # exact. returns per direction cell: accepted?, and the least relative slack (for information)
    assert w.dtype==np.int64 and w.min()>=1 and w.max()<=WMAX
    assert 24*int(s.A.sum())*WMAX<2**53             # so every number in the float64 matrix product below is an exact integer
    W=s.A@w-s.E*w.max(0);assert W.min()>0           # 2^32 * int w >= W
    bound=24*int(s.A.sum())*WMAX;assert 2*bound*sum(s.Ru)<2**63 and max(s.C)*WMAX<2**63
    cum=np.zeros(w.shape,np.int64);ok=np.ones(w.shape[1],bool);sl=np.full(w.shape[1],9.);wf=w.astype(np.float64);rng=np.random.default_rng(1)
    for j in range(J):
        X=(s.T[j].astype(np.float64)@wf).astype(np.int64)
        v=rng.integers(0,64,w.shape[1]);assert (s.T[j].astype(np.int64)@(w@v)==X@v).all()   # integer test of the BLAS product
        X-=s.K[j].astype(np.int64)*W
        cum+=np.where(X>0,X*s.Ru[j],X*s.Rl[j])
        rhs=s.C[j]*w;bad=s.need[j]&(cum>=rhs);ok&=~bad.any(0)
        sl=np.minimum(sl,np.where(s.need[j],1-cum/rhs,9.).min(0))
    return ok,sl
if __name__=="__main__":
    nY,sub,nU,lev,it,DEN=map(int,sys.argv[1:7]);t0=time.time();s=Mesh(nY,sub);allok=True
    print('Y %d Z %d radii %.4f %.4f'%(s.n,len(s.Z),s.eY.max()/2**30,s.eZ.max()/2**30),'%.0fs'%(time.time()-t0),flush=True)
    for ab in sys.argv[7:]:
        a,b=(Fr(int(x),DEN) for x in ab.split(':'));s.lam(a,b);cells=grid(nU);h=[];slack=9.
        for L in range(lev):
            s.dirs(cells);ok,sl=verify(s,propose(s,it,90));h.append('%d/%d'%(ok.sum(),len(cells)))
            if ok.any():slack=min(slack,sl[ok].min())
            cells=[c for c,o in zip(cells,ok) if not o]
            if not cells:break
            cells=[k for c in cells for k in split(c)]
        good=not cells;allok&=good
        print('lambda in [%s/%d,%s/%d]'%(ab.split(':')[0],DEN,ab.split(':')[1],DEN),'PROVED' if good else 'OPEN','accepted per level',*h,'least slack %.5f'%slack,'%.0fs'%(time.time()-t0),flush=True)
    print('ALL PROVED' if allok else 'NOT ALL PROVED')
