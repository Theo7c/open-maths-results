"""Vectorised rigorous interval arithmetic + forward jets. Assumes only IEEE-754 double + - * / sqrt (round to nearest).
Every result is widened by 4e-16|r|+1e-300, which exceeds the rounding error of the operation and of the widening."""
import numpy as np
from fractions import Fraction
U=4e-16; TT=1e-300
def dn(r): return r-(np.abs(r)*U+TT)
def up(r): return r+(np.abs(r)*U+TT)
class Iv:
    __slots__=('lo','hi'); __array_ufunc__=None
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(s,o):
        if isinstance(o,J): return NotImplemented
        o=iv(o); return Iv(dn(s.lo+o.lo),up(s.hi+o.hi))
    __radd__=__add__
    def __neg__(s): return Iv(-s.hi,-s.lo)
    def __sub__(s,o): return NotImplemented if isinstance(o,J) else s+(-iv(o))
    def __rsub__(s,o): return iv(o)+(-s)
    def __mul__(s,o):
        if isinstance(o,J): return NotImplemented
        o=iv(o); p,q,r,t=s.lo*o.lo,s.lo*o.hi,s.hi*o.lo,s.hi*o.hi
        return Iv(dn(np.minimum(np.minimum(p,q),np.minimum(r,t))),up(np.maximum(np.maximum(p,q),np.maximum(r,t))))
    __rmul__=__mul__
    def inv(s):
        assert np.all(s.lo>0); return Iv(dn(1/s.hi),up(1/s.lo))
    def __truediv__(s,o): return NotImplemented if isinstance(o,J) else s*iv(o).inv()
    def __rtruediv__(s,o): return iv(o)*s.inv()
    def sq(s):
        a,b=np.abs(s.lo),np.abs(s.hi); m=np.where((s.lo<=0)&(s.hi>=0),0.,np.minimum(a,b)); M=np.maximum(a,b)
        return Iv(np.maximum(dn(m*m),0),up(M*M))
    def sqrt(s):
        assert np.all(s.lo>=0); return Iv(np.maximum(dn(np.sqrt(s.lo)),0),up(np.sqrt(s.hi)))
    def __getitem__(s,i): return Iv(s.lo[i],s.hi[i])
def iv(x):
    if isinstance(x,Iv): return x
    if isinstance(x,Fraction): f=float(x); return Iv(dn(np.float64(f)),up(np.float64(f)))
    return Iv(np.asarray(x,float))
PI=Iv(np.float64(3.1415926535897931),np.float64(3.1415926535897936)); R2=iv(2.).sqrt()
def _pt(series,x,terms): # alternating series sum_k (-1)^k c_k (x^2)^k at points, remainder<=next term (terms decrease for x<=2.4)
    x2=iv(x).sq(); c=[iv(Fraction(1,series(k))) if series(k)>0 else iv(0.) for k in range(terms+1)]
    r=iv(np.zeros_like(x))
    for k in range(terms-1,-1,-1): r=r*x2*(-1.) + c[k] if k<terms-1 else c[k]+iv(np.zeros_like(x))
    p=iv(np.ones_like(x))
    for _ in range(terms): p=p*x2
    e=(p*c[terms]).hi; return Iv(dn(r.lo-e),up(r.hi+e))
import math
F=math.factorial
def sinp(x): return iv(x)*_pt(lambda k:F(2*k+1),x,14)   # |x|<=2.4
def cosp(x): return _pt(lambda k:F(2*k),x,14)
def _hull(*L): return Iv(np.minimum.reduce([i.lo for i in L]),np.maximum.reduce([i.hi for i in L]))
def isin(x): # x in [0,2.4]
    a,b=sinp(x.lo),sinp(x.hi); h=_hull(a,b); return Iv(np.maximum(h.lo,-1),np.where((x.lo<=1.5707963267948968)&(x.hi>=1.5707963267948963),1.,np.minimum(h.hi,1)))
def icos(x): a,b=cosp(x.hi),cosp(x.lo); return Iv(np.maximum(a.lo,-1),np.minimum(b.hi,1))  # decreasing on [0,pi]
def iasin(x): # x in [0,0.75]; float guess verified by rigorous sine
    a=np.maximum(np.arcsin(x.lo)-1e-14,0); b=np.arcsin(np.minimum(x.hi,1))+1e-14
    assert np.all((sinp(a).hi<=x.lo)|(a==0)) and np.all(sinp(b).lo>=x.hi); return Iv(a,b)
# sinc and derivatives on [0,1]: sinc decreasing, sinc' decreasing (sinc''<0), sinc'' increasing (sinc'''>=0) there
def _der(x,d):
    xx=iv(x); r=iv(np.zeros_like(x)); 
    for k in range(13,-1,-1):
        n=2*k-d
        if n<0: continue
        co=1
        for j in range(d): co*=2*k-j
        t=iv(Fraction((-1)**k*co,F(2*k+1)))
        for _ in range(n): t=t*xx
        r=r+t
    return Iv(dn(r.lo-1e-25),up(r.hi+1e-25)) # tail k>=14: < 2*28*27/29! <1e-25
def isinc(x,d=0):
    assert np.all(x.hi<=1); a,b=_der(x.lo,d),_der(x.hi,d); return _hull(a,b)
class J:
    """order 1: comps [v,g0,g1,g2]; order 2: [v,g0,g1,h00,h01,h11]. data Iv of shape (C,N)"""
    __slots__=('d',)
    def __init__(s,d): s.d=d
    @property
    def C(s): return s.d.lo.shape[0]
    def __add__(s,o):
        if isinstance(o,J): return J(s.d+o.d)
        o=iv(o); lo,hi=s.d.lo.copy(),s.d.hi.copy(); t=Iv(lo[0],hi[0])+o; lo[0],hi[0]=t.lo,t.hi; return J(Iv(lo,hi))
    __radd__=__add__
    def __neg__(s): return J(-s.d)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,J): return J(s.d*iv(o))
        a,b=s.d,o.d; L=np.empty_like(a.lo); H=np.empty_like(L)
        def put(i,t): L[i],H[i]=t.lo,t.hi
        put(0,a[0]*b[0])
        if s.C==1: return J(Iv(L,H))
        k=slice(1,4) if s.C==4 else slice(1,3)
        put(k,a[0]*b[k]+a[k]*b[0])
        if s.C==6:
            put(3,a[0]*b[3]+a[3]*b[0]+(a[1]*b[1])*2.); put(5,a[0]*b[5]+a[5]*b[0]+(a[2]*b[2])*2.)
            put(4,a[0]*b[4]+a[4]*b[0]+a[1]*b[2]+a[2]*b[1])
        return J(Iv(L,H))
    __rmul__=__mul__
    def fn(s,f0,f1,f2):
        a=s.d; L=np.empty_like(a.lo); H=np.empty_like(L)
        def put(i,t): L[i],H[i]=t.lo,t.hi
        put(0,f0)
        if s.C>1:
            k=slice(1,4) if s.C==4 else slice(1,3); put(k,f1*a[k])
        if s.C==6:
            f2=f2(); put(3,f1*a[3]+f2*a[1].sq()); put(5,f1*a[5]+f2*a[2].sq()); put(4,f1*a[4]+f2*(a[1]*a[2]))
        return J(Iv(L,H))
    def sq(s):
        v=s.d[0]; return s.fn(v.sq(),v*2.,lambda:iv(2.))
    def sqrt(s): r=s.d[0].sqrt(); return s.fn(r,0.5/r if s.C>1 else None,lambda:-0.25/(r*s.d[0]))
    def inv(s): r=s.d[0].inv(); r2=r.sq(); return s.fn(r,-r2,lambda:(r2*r)*2.)
    def __truediv__(s,o): return s*o.inv() if isinstance(o,J) else s*iv(o).inv()
    def sin(s): S=isin(s.d[0]); return s.fn(S,icos(s.d[0]),lambda:-S)
    def cos(s): c=icos(s.d[0]); return s.fn(c,-isin(s.d[0]),lambda:-c)
    def sinc(s): v=s.d[0]; return s.fn(isinc(v),isinc(v,1) if s.C>1 else None,lambda:isinc(v,2))
    def asin(s):
        v=s.d[0]; r=iasin(v)
        if s.C==1: return s.fn(r,None,None)
        w=(1.-v.sq()).sqrt().inv(); return s.fn(r,w,lambda:v*w.sq()*w)
def var(lo,hi,i,C):
    L=np.zeros((C,len(lo))); H=np.zeros((C,len(lo))); L[0],H[0]=lo,hi
    if C>1 and not (C==6 and i==2): L[1+i]=H[1+i]=1.
    return J(Iv(L,H))
