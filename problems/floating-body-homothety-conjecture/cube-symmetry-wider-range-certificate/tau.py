"""Exact lower bound for t/|K|:  python tau.py L KAPPA nq NU NY   proves  lambda <= L  =>  t/|K| > KAPPA  (cube group), or says NOT PROVED.
Integers, fractions and numpy integer arrays only, except that cell centres are proposed in floating point (any centre is allowed).
For lambda<=L: t >= V(u,L h(u)) for u=u0,u1, and for constant kappa, per q-cell one of two lower bounds must be positive (v2 note, section 4)."""
import sys,itertools
import numpy as np
from fractions import Fraction as Fr
from math import isqrt
M=1<<15; S=40; ONE=1<<S; B=1<<10           # centres = Y/M ; reals rounded to multiples of 2^-40 ; kappa = K/(48 B)
Q,F,Dd=1000000,707107,577350               # mesh corners (Q,0,0),(F,F,0),(Dd,Dd,Dd): exactly on the walls of the chamber x>=y>=z>=0
fl=lambda x:x.numerator//x.denominator
ce=lambda x:-((-x.numerator)//x.denominator)
def sq_up(x):                               # Fraction >= sqrt(x), x a Fraction >= 0
    n=ce(x*(1<<100));r=isqrt(n);return Fr(r if r*r==n else r+1,1<<50)
def sq_lo(x): return Fr(isqrt(fl(x*(1<<100))),1<<50)
def pi_bounds():                            # Machin, alternating series
    def at(n):
        s=Fr(0);lo=hi=None
        for k in range(30):
            s+=Fr((-1)**k,(2*k+1)*n**(2*k+1))
            if k%2:lo=s
            else:hi=s
        return lo,hi
    a,b=at(5),at(239);return 4*(4*a[0]-b[1]),4*(4*a[1]-b[0])
PL,PU=pi_bounds(); assert PL>Fr(314159265,10**8) and PU<Fr(314159266,10**8)
dot=lambda a,b:a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def det(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def mesh(N):                                # flat triangles; their cones tile the chamber
    P=lambda i,j:((N-i-j)*Q+i*F+j*Dd,i*F+j*Dd,j*Dd);T=[]
    for i in range(N):
        for j in range(N-i):
            T.append((P(i,j),P(i+1,j),P(i,j+1)))
            if i+j<N-1:T.append((P(i+1,j),P(i+1,j+1),P(i,j+1)))
    return T
def norm(P,c={}):                           # lower, upper bound of |P|
    if P not in c:c[P]=(sq_lo(Fr(dot(P,P))),sq_up(Fr(dot(P,P))))
    return c[P]
def area48(T):                              # integer >= 2^40 * 48 * solid angle : angle = 2 atan(x) <= 2x
    a,b,c=T;d=det(a,b,c);assert d>0
    na,nb_,nc=(norm(x)[0] for x in T)
    return ce(96*ONE*Fr(d)/(na*nb_*nc+dot(a,b)*nc+dot(b,c)*na+dot(a,c)*nb_))
def rad(T,C):                               # integer >= 2^40 * max_{v in spherical triangle} |v - C/M| (attained at a vertex)
    m=0
    for P in T:
        s=dot(P,C);assert s>0
        m=max(m,1+Fr(dot(C,C),M*M)-Fr(2*s,M)/norm(P)[1])
    return ce(ONE*sq_up(m))
GH=[]                                       # 24 signed permutations, one from each pair {g,-g}
for p in itertools.permutations(range(3)):
    for s in ((1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)):GH.append((p,s))
class Geo:
    def __init__(g,NU,NY,U,Y):
        TU,TY=mesh(NU),mesh(NY);assert len(TU)==len(U) and len(TY)==len(Y)
        Ul=[tuple(map(int,u)) for u in U];Yl=[tuple(map(int,y)) for y in Y]
        assert max(max(map(abs,x)) for x in Ul+Yl)<=M+1
        for C in Ul+Yl: assert abs(dot(C,C)-M*M)<=8*M          # so |C/M|<=1+2^-12, and dot products stay below 2^31
        # reference directions: u_c = U/|U|.  |u_c-U/M| = ||U|/M-1|
        eU=max(max(norm(C)[1]/M-1,1-norm(C)[0]/M) for C in Ul)
        g.eta=[rad(T,C)+ce(ONE*eU*(1+Fr(1,4096))) for T,C in zip(TY,Yl)]
        # angular radius of U-cells about u_c: chord ch <= rad + eU ; angle = 2 asin(ch/2) <= ch(1+ch^2)
        ch=max(Fr(rad(T,C),ONE) for T,C in zip(TU,Ul))+eU;assert ch<Fr(1,2)
        g.delta=ch*(1+ch*ch)
        g.a=np.array([area48(T) for T in TY],dtype=np.int64);tot=int(g.a.sum())
        assert tot>=4*PL*ONE and tot<=4*PU*ONE*(1+Fr(1,10**6))
        Ya=np.array(Yl,dtype=np.int32);Ua=np.array(Ul,dtype=np.int32)
        g.X=np.zeros((len(Ul),24,len(Yl)),np.int32)          # |gY.U|, exact; |.|>=t covers g and -g because t>0
        for i,(p,s) in enumerate(GH):
            for k in range(3): g.X[:,i,:]+=np.outer(Ua[:,p[k]],Ya[:,k]*s[k])
        np.abs(g.X,out=g.X)
        g.nY=len(Yl);g.cc={}
    def count(g,s,side):                    # side=+1: c/48 >= k_{u_c,s} on each Y-cell; side=-1: c/48 <= k_{u_c,s}
        if (s,side) not in g.cc:
            MM=M*M
            t=[fl(MM*(s-Fr(e,ONE))) if side>0 else ce(MM*(s+Fr(e,ONE))) for e in g.eta]
            assert min(t)>0;t=np.array(t,dtype=np.int64);assert t.max()<2**31-1;t=t.astype(np.int32)
            c=np.zeros((len(g.X),g.nY),np.int8)
            for i in range(len(c)): np.add.reduce((g.X[i]>=t).view(np.int8),axis=0,dtype=np.int8,out=c[i])
            g.cc[s,side]=c
        return g.cc[s,side]
    def pos(g,s,side,num,den):              # Fraction >= max_{all u} int (side*(k_{u,s}-num/(48 den)))_+
        d=g.count(s,side).astype(np.int32)*np.int32(den)-num
        if side<0:d=-d
        np.maximum(d,0,out=d);assert int(d.max())*(int(g.a.sum())+1)<2**63
        return Fr(int(np.einsum('ij,j->i',d,g.a).max()),48*den*ONE)+2*g.delta*sq_up(1-s*s)
v=lambda s:(1-s)**2*(2+s)/3 if s<1 else Fr(0)   # cap volume / pi
def rnd(x,up,SD): return Fr(ce(x*SD) if up else fl(x*SD),SD)
E3=lambda x0,x1,qb:((1+x1*(qb-1))**3-(1+x0*(qb-1))**3)/3
QEND=Fr(17321,10000);assert QEND**2>3
def centres(N):
    T=np.array(mesh(N),float);T/=np.linalg.norm(T,axis=2,keepdims=True)
    n=np.cross(T[:,1]-T[:,0],T[:,2]-T[:,0]);n/=np.linalg.norm(n,axis=1)[:,None];c=T.mean(1);c/=np.linalg.norm(c,axis=1)[:,None]
    R=lambda x:np.linalg.norm(T-x[:,None],axis=2).max(1);return np.rint(np.where((R(n)<R(c))[:,None],n,c)*M).astype(np.int64)
if __name__=="__main__":
    l,k=Fr(sys.argv[1]),Fr(sys.argv[2]);nq,NU,NY=map(int,sys.argv[3:6]);g=Geo(NU,NY,centres(NU),centres(NY));SD=200;memo={}
    def P(s):
        if s>=1:return 4*PU*k
        if s not in memo:f=48*k;memo[s]=min(4*PU*k,g.pos(s,-1,np.int32(f.numerator),f.denominator))
        return memo[s]
    qs=[1+(QEND-1)*Fr(i,nq) for i in range(nq+1)];xs=[Fr(j,12) for j in range(13)];w=None
    cell=lambda f,qb:sum(f(x0,x1)*E3(x0,x1,qb) for x0,x1 in zip(xs,xs[1:]))
    for qa,qb in zip(qs,qs[1:]):
        f1=PL*v(l)-4*PU*k/3-cell(lambda x0,x1:P(rnd(l/(1+x0*(qa-1)),1,SD)),qb)
        f0=PL*v(l*qb)-4*PU*k/3-cell(lambda x0,x1:P(min(Fr(1),rnd(l*qb/(1+x0*(qb-1)),1,SD))),qb)
        m=max(f0,f1)
        if w is None or m<w[0]:w=(m,qa)
    print('lambda<=%s => t/|K| > %s :'%(l,k),'PROVED' if w[0]>0 else 'NOT PROVED','worst bound %d/1000000 at q-cell from %.3f'%(fl(w[0]*10**6),float(w[1])))
