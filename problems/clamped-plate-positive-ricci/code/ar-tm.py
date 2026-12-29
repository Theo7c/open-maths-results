"""Job AR: vectorised Taylor models. A model is sum_m c_m x^m (|x_i|<=1, total degree<=d) + [-r,r]; c are doubles (shape (...,nm)), r>=0.
Every operation adds a bound of its own rounding error to r: a coefficient of a product has at most nm terms, so its error is at most g*Sa*Sb with g=(nm+4)2^-53 (S=sum|c|);
all r-computations are inflated by (1+1e-10). A failed operation gives r=inf, which no test accepts."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import elem, numpy as np, itertools      # elem: every np.exp and np.log is checked at its own arguments (repair after REVIEW-OUTSIDE-5)
np.seterr(all='ignore'); U=2.0**-52; INF=1+1e-10; TINY=1e-290
def ipow(x,k):          # x^k, k>=0 an integer, by multiplication only: relative error <=(k-1)*2^-53*(1+tiny) (as in w-lib.py); the library pow is not trusted
    r=1.
    while k:
        if k&1: r=r*x
        k>>=1
        if k: x=x*x
    return r
class Alg:
    def __init__(s,nv,d):
        s.nv,s.d=nv,d; M=[m for m in itertools.product(range(d+1),repeat=nv) if sum(m)<=d]; M.sort(key=lambda m:(sum(m),tuple(-x for x in m))); s.M=M; s.nm=len(M); s.ix={m:i for i,m in enumerate(M)}; s.dg=np.array([sum(m) for m in M]); p=[]
        for i,a in enumerate(M):
            for j,b in enumerate(M):
                if s.dg[i]+s.dg[j]<=d: p.append((s.ix[tuple(x+y for x,y in zip(a,b))],i,j))
        p.sort(); p=np.array(p); s.I,s.J=p[:,1],p[:,2]; s.st=np.flatnonzero(np.r_[True,p[1:,0]!=p[:-1,0]]); s.g=(s.nm+4)*2.0**-53; s.ds=np.array([np.flatnonzero(s.dg==k)[0] for k in range(d+1)])
    def const(s,v,r=0.): v=np.asarray(v,float); c=np.zeros(v.shape+(s.nm,)); c[...,0]=v; return TM(s,c,np.broadcast_to(np.asarray(r,float),v.shape).copy())
    def var(s,i,mid,rad): t=s.const(mid); e=[0]*s.nv; e[i]=1; t.c[...,s.ix[tuple(e)]]=rad; return t
    def ball(s,lo,hi): lo,hi=np.broadcast_arrays(np.asarray(lo,float),np.asarray(hi,float)); m=(lo+hi)/2; return s.const(m,np.maximum(hi-m,m-lo)*INF+U*abs(m)+TINY)
class TM:
    __slots__=('A','c','r'); __array_ufunc__=None
    def __init__(s,A,c,r): s.A,s.c,s.r=A,c,r
    def S(s): return abs(s.c).sum(-1)*INF
    def __getitem__(s,i): return TM(s.A,s.c[i],s.r[i])
    def __add__(s,o):
        if not isinstance(o,TM):
            c=s.c+0.; c=np.broadcast_to(c,np.broadcast_shapes(c.shape,np.shape(o)+(1,))).copy(); c[...,0]+=o; return TM(s.A,c,(s.r+U*(abs(c[...,0])+abs(np.asarray(o,float))))*INF)
        return TM(s.A,s.c+o.c,(s.r+o.r+U*(s.S()+o.S()))*INF)
    __radd__=__add__
    def __neg__(s): return TM(s.A,-s.c,s.r)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,TM): o=np.asarray(o,float); return TM(s.A,s.c*o[...,None],(s.r*abs(o)+U*s.S()*abs(o))*INF+TINY)
        A=s.A; c=np.add.reduceat(s.c[...,A.I]*o.c[...,A.J],A.st,axis=-1); a,b=abs(s.c),abs(o.c); a,b=np.add.reduceat(a,A.ds,axis=-1),np.add.reduceat(b,A.ds,axis=-1); Sa,Sb=a.sum(-1),b.sum(-1)
        cb=np.cumsum(b[...,::-1],-1)[...,::-1]; tr=0.                                            # truncated part: degree p of a times degrees > d-p of b
        for p in range(1,A.d+1): tr=tr+a[...,p]*cb[...,A.d-p+1]
        return TM(A,c,(tr+Sa*o.r+Sb*s.r+s.r*o.r+A.g*Sa*Sb)*INF+TINY)
    __rmul__=__mul__
    def sq(s): return s*s
    def _nil(s): c0=s.c[...,0]; c=s.c.copy(); c[...,0]=0; return c0,TM(s.A,c,s.r)
    def _ser(s,c0i,co,rem,f0=None):                                  # sum co[i] h^i, h=(s-c0)*c0i ; rem(q): bound of the rest, q>=|h|
        c0,h=s._nil(); h=h*c0i if c0i is not None else h; q=(h.S()+h.r)*INF; t=s.A.const(np.full(c0.shape,float(co[-1])))
        for a in co[-2::-1]: t=t*h+float(a)
        t.r=(t.r+rem(q))*INF; return t,c0,q
    def inv(s):
        c0=s.c[...,0]; i=1/c0; d=s.A.d+1; t,_,q=s._ser(i,[(-1.)**k for k in range(d+1)],lambda q:np.where(q<1,ipow(q,d+1)/(1-q),np.inf)); t=t*i
        t.r=np.where(q<.999,(t.r+6*U*abs(i)/ipow(1-q,2))*INF,np.inf); return t        # rounding of 1/c0, counted in h and outside
    def __truediv__(s,o): return s*o.inv() if isinstance(o,TM) else s.divc(o)
    def divc(s,o): o=np.asarray(o,float); t=s*(1/o); t.r=(t.r+2*U*(t.S()))*INF; return t
    def __rtruediv__(s,o): return s.inv()*o
    def exp(s):
        d=s.A.d+3; f=[1.]
        for k in range(1,d+1): f.append(f[-1]/k)
        t,c0,q=s._ser(None,f,lambda q:np.where(q<1,ipow(q,d+1)*2*f[-1]/d+1e-14,np.inf)); t=t*np.exp(c0); t.r=(t.r+1e-14*t.S())*INF; return t
    def log(s):
        c0=s.c[...,0]; i=1/c0; d=s.A.d+2; t,_,q=s._ser(i,[0.]+[(-1.)**(k+1)/k for k in range(1,d+1)],lambda q:np.where(q<1,ipow(q,d+1)/(1-q),np.inf)); l=np.log(c0); t=t+l
        t.r=np.where((c0>0)&(q<.999),(t.r+1e-14*(1+abs(l))+8*U/ipow(1-q,2))*INF,np.inf); return t
    def sqrt(s):
        c0=s.c[...,0]; i=1/c0; d=s.A.d+2; b=[1.]
        for k in range(1,d+1): b.append(b[-1]*(1.5-k)/k)
        t,_,q=s._ser(i,b,lambda q:np.where(q<1,ipow(q,d+1)/(1-q),np.inf)); r=np.sqrt(c0); t=t*r; t.r=np.where((c0>0)&(q<.999),(t.r+1e-14*r/(1-q))*INF,np.inf); return t
    def rng(s): q=s.S()-abs(s.c[...,0])+s.r; e=q*INF+4*U*s.S(); return s.c[...,0]-e,s.c[...,0]+e
    def sub(s,G):                                                    # ranges on the subgrid G (list of transform matrices): arrays (...,len(G))
        T,_=G; c=np.einsum('...i,gij->...gj',s.c,T); a=abs(c); p0=c[...,0]; ev=s.A.ev; pos=c[...,ev]; Sa=a.sum(-1)-abs(p0)
        up=Sa-a[...,ev].sum(-1)+np.maximum(pos,0).sum(-1); dn=Sa-a[...,ev].sum(-1)+np.maximum(-pos,0).sum(-1); e=(s.r+1e-12*s.S())[...,None]*INF; return p0-dn*INF-e,p0+up*INF+e
def grid(A,ns):                                                      # cut variable i into ns[i] parts: x_i=c+h u ; T[g][old][new]
    A.ev=np.array([i for i,m in enumerate(A.M) if i and all(x%2==0 for x in m)]); from math import comb
    T=[]; B=[]
    for g in itertools.product(*[range(k) for k in ns]):
        ce=[(2*q+1)/k-1 for q,k in zip(g,ns)]; h=[1/k for k in ns]; t=np.zeros((A.nm,A.nm))
        for i,m in enumerate(A.M):
            for l in itertools.product(*[range(x+1) for x in m]):
                v=1.
                for x,y,c,w in zip(m,l,ce,h): v*=comb(x,y)*ipow(c,x-y)*ipow(w,y)
                t[i,A.ix[l]]+=v
        T.append(t); B.append(g)
    return np.array(T),B
def antider(t,hw):                                                   # int_{x0=-1}^{x0} t d(coordinate), coordinate=mid+hw*x0, hw a model or number; variable 0
    A=t.A; c=np.zeros_like(t.c); r=t.r*2; ex=0.
    for i,m in enumerate(A.M):
        n=(m[0]+1,)+m[1:]; v=t.c[...,i]/(m[0]+1); z=(0,)+m[1:]
        if n in A.ix: c[...,A.ix[n]]+=v
        else: ex=ex+abs(v)
        c[...,A.ix[z]]-=v*(-1.)**(m[0]+1)
    return TM(A,c,(r+ex+8*A.d*U*t.S())*INF)*hw
def at1(t,x=1.):                                                     # x0 -> +-1
    A=t.A; c=np.zeros_like(t.c)
    for i,m in enumerate(A.M): c[...,A.ix[(0,)+m[1:]]]+=t.c[...,i]*x**m[0]
    return TM(A,c,(t.r+2*A.d*U*t.S())*INF)
def avg0(t):                                                         # coordinate e=(x0+1)/2 in [0,1]: (1/e) int_0^e t de  (first cell only)
    A=t.A; from math import comb; d=A.d; X2E=np.zeros((d+1,d+1)); E2X=np.zeros((d+1,d+1))
    for k in range(d+1):
        for l in range(k+1): X2E[k,l]=comb(k,l)*2.**l*(-1.)**(k-l); E2X[k,l]=comb(k,l)*2.**-k
    T=X2E@np.diag([1/(k+1) for k in range(d+1)])@E2X; N=float(abs(X2E).sum(1).max()); c=np.zeros_like(t.c)
    for i,m in enumerate(A.M):
        for l in range(m[0]+1): c[...,A.ix[(l,)+m[1:]]]+=t.c[...,i]*T[m[0],l]
    return TM(A,c,(t.r+64*N*U*t.S())*INF)
