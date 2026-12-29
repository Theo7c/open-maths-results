"""Tiny outward-rounded interval arithmetic: integer endpoints scaled by 2^-P. No external libraries."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
from fractions import Fraction as Fr
from math import isqrt
P=110; ONE=1<<P
def _dn(q): return (q.numerator<<P)//q.denominator
def _up(q): return -((-q.numerator<<P)//q.denominator)
class I:
    __slots__=('a','b')
    def __init__(s,a,b): s.a,s.b=a,b
    def __add__(s,o): o=iv(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-iv(o))
    def __rsub__(s,o): return iv(o)-s
    def __mul__(s,o):
        o=iv(o); c=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return I(min(c)>>P,-((-max(c))>>P))
    __rmul__=__mul__
    def inv(s):
        assert s.a>0 or s.b<0
        return I((ONE*ONE)//s.b,-((-ONE*ONE)//s.a))
    def __truediv__(s,o): return s*iv(o).inv()
    def __rtruediv__(s,o): return iv(o)*s.inv()
    def __pow__(s,k):
        if k==0: return iv(1)
        if k%2==0 and s.a<0<s.b: m=max(-s.a,s.b); r=I(0,m)
        else: r=s
        o=r
        for _ in range(k-1): o=o*r
        return o
    def sqrt(s):
        assert s.a>=0
        r=isqrt(s.b<<P); return I(isqrt(s.a<<P),r+1)
    lo=property(lambda s:Fr(s.a,ONE)); hi=property(lambda s:Fr(s.b,ONE))
    def __repr__(s): return f"[{s.a/ONE:.12g},{s.b/ONE:.12g}]"
def iv(x,y=None):
    if isinstance(x,I): return x
    if y is None and type(x) is int: return I(x<<P,x<<P)
    x=Fr(x); y=x if y is None else Fr(y); return I(_dn(x),_up(y))
def hull(x,y): return I(min(x.a,y.a),max(x.b,y.b))
def exp(x):
    """monotone; exp of each endpoint by exp(t/2^8)^(2^8), Taylor with remainder"""
    def e(p):
        t=iv(Fr(p,ONE))*Fr(1,256); assert abs(t.a)<ONE and abs(t.b)<ONE
        s=iv(1);u=iv(1)
        for k in range(1,25): u=u*t*Fr(1,k); s=s+u
        s=s+I(-2**20,2**20)          # |t|<=1/8 here: remainder < 8^-25/25! << 2^-90
        assert max(abs(t.a),abs(t.b))<=ONE//8
        for _ in range(8): s=s*s
        return s
    return I(e(x.a).a,e(x.b).b)
def atan_small(q,N=90):              # rational 0<q<=1/2, alternating series
    s=Fr(0)
    for k in range(N): s+=Fr((-1)**k)*q**(2*k+1)/(2*k+1)
    t=q**(2*N+1)/(2*N+1); return iv(s-t,s+t)
PI=16*atan_small(Fr(1,5))-4*atan_small(Fr(1,239),20)
