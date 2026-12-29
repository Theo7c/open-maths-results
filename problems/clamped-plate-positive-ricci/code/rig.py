"""Directed interval arithmetic on numpy doubles, for the certificates (rigour pass after REVIEW-OUTSIDE-6; ../../RIGOUR-INVENTORY.md, section 2).
Assumed: IEEE 754 doubles, + - * / sqrt correctly rounded to nearest (numpy ufuncs on float64). Nothing else: no library exp, log, power or sum order.
R1. If z=fl(x op y) is finite, the exact value lies in [nextafter(z,-inf), nextafter(z,inf)] (the rounding error is at most half a gap). If z overflows, the end becomes max or inf: still outward.
R2. A sum of m doubles in ANY order of additions, exact value s, computed z: |z-s| <= (m-1)u/(1-(m-1)u) * sum|x|, u=2^-53 (standard induction over the summation tree; additions have no underflow error).
    The computed A=fl(sum|x|) obeys sum|x| <= A(1+1.01 m u) for m<2^40. So |z-s| <= m*2^-52*A: the factor 2 against m u A covers all second-order terms and the roundings of m*2^-52*A.
    It holds for each partial sum of a cumulative sum with m = number of its terms.
NaN: every comparison with NaN is False, and the certificates accept only on True; pos() tests finiteness."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import numpy as np
INF=np.inf
def dn(x): return np.nextafter(x,-INF)
def up(x): return np.nextafter(x,INF)
def J(x): return x if isinstance(x,I) else I(x)
class I:
    __slots__=('a','b'); __array_ufunc__=None
    def __init__(s,a,b=None): s.a=np.asarray(a,dtype=float); s.b=s.a if b is None else np.asarray(b,dtype=float)
    def __add__(s,o): o=J(o); return I(dn(s.a+o.a),up(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): o=J(o); return I(dn(s.a-o.b),up(s.b-o.a))
    def __rsub__(s,o): return J(o)-s
    def __mul__(s,o):
        o=J(o); p,q,r,t=s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b       # NaN (0*inf) is propagated by minimum/maximum
        return I(dn(np.minimum(np.minimum(p,q),np.minimum(r,t))),up(np.maximum(np.maximum(p,q),np.maximum(r,t))))
    __rmul__=__mul__
    def inv(s):
        ok=(s.a>0)|(s.b<0)
        with np.errstate(all='ignore'): return I(np.where(ok,dn(1/s.b),-INF),np.where(ok,up(1/s.a),INF))
    def __truediv__(s,o): return s*J(o).inv()
    def __rtruediv__(s,o): return J(o)*s.inv()
    def sq(s): m=s.mag(); l=np.where((s.a<=0)&(s.b>=0),0.,np.minimum(np.abs(s.a),np.abs(s.b))); return I(np.maximum(dn(l*l),0.),up(m*m))
    def sqrt(s):                                             # of the part >=0; a negative upper end gives NaN
        with np.errstate(all='ignore'): return I(np.maximum(dn(np.sqrt(np.maximum(s.a,0.))),0.),up(np.sqrt(s.b)))
    def mag(s): return np.maximum(np.abs(s.a),np.abs(s.b))
    def abs(s): return I(np.where((s.a<=0)&(s.b>=0),0.,np.minimum(np.abs(s.a),np.abs(s.b))),s.mag())
    def pos(s): return I(np.maximum(s.a,0.),np.maximum(s.b,0.))   # max(x,0)
    def __getitem__(s,i): return I(s.a[i],s.b[i])
    def __len__(s): return len(s.a)
    def rev(s): return I(s.a[::-1],s.b[::-1])
    def sum(s): z=s.cum(); return z[-1] if len(z) else I(0.)
    def cum(s):                                              # partial sums (R2)
        m=np.arange(1.,len(s.a)+1)*2.**-52
        return I(dn(np.cumsum(s.a)-up(m*np.cumsum(np.abs(s.a)))),up(np.cumsum(s.b)+up(m*np.cumsum(np.abs(s.b)))))
def cat(*x): x=[J(v) for v in x]; return I(np.concatenate([np.atleast_1d(v.a) for v in x]),np.concatenate([np.atleast_1d(v.b) for v in x]))
def imin(x,y): x,y=J(x),J(y); return I(np.minimum(x.a,y.a),np.minimum(x.b,y.b))
def imax(x,y): x,y=J(x),J(y); return I(np.maximum(x.a,y.a),np.maximum(x.b,y.b))
def fl(b):                                                   # Arb ball -> outward doubles; float() of an end is within one gap of it (rounded to nearest)
    return float(dn(dn(float(b.lower())))),float(up(up(float(b.upper()))))
