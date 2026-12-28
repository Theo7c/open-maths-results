"""Certificate for ../proof.md, Lemma 5 (standard library only).

Exact rational interval arithmetic, outward rounded. Proves
  (C1) 3.8317 < j < 3.8318 for the FIRST positive zero j = j_{1,1} of J_1, and J_0(j) < 0
  (C2) J_2'(pi) < 0                    hence j'_{2,1} < pi
  (C3) B(7/5) = (7/5)J_0(j) + 2 int_0^1 J_0(jr)dr > 0,  and 2n(n+1) < j^2 at n = 5pi/7
  (C4) F(pi^2) > 9.7 on the quarter disc
Every series is a power series with rational weights; the tails are bounded explicitly.
"""
from fractions import Fraction as Q
from math import factorial as f, comb, isqrt
if not __debug__: raise SystemExit('run without -O: the checks are assert statements')
D = 10**50
class I:
    def __init__(s, a, b=None):
        b = a if b is None else b
        a, b = Q(a), Q(b); assert a <= b
        s.a = Q(a.numerator*D//a.denominator, D); s.b = Q(-((-b.numerator*D)//b.denominator), D)
    def __add__(s, o): o = iv(o); return I(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return I(-s.b, -s.a)
    def __sub__(s, o): return s + (-iv(o))
    def __rsub__(s, o): return iv(o) - s
    def __mul__(s, o):
        o = iv(o); p = [s.a*o.a, s.a*o.b, s.b*o.a, s.b*o.b]; return I(min(p), max(p))
    __rmul__ = __mul__
    def scale(s, k):              # exact rational factor, rounded only after multiplying
        k = Q(k); return I(min(k*s.a, k*s.b), max(k*s.a, k*s.b))
    def inv(s): assert s.a > 0 or s.b < 0; return I(1/s.b, 1/s.a)
    def __truediv__(s, o): return s*iv(o).inv()
    def __rtruediv__(s, o): return iv(o)*s.inv()
    def __pow__(s, n):            # only used for positive intervals
        assert s.a > 0; return I(s.a**n, s.b**n)
    def __str__(s): return '[%.12f, %.12f]' % (float(s.a), float(s.b))
def iv(x): return x if isinstance(x, I) else I(x)
def sqrt(x):
    x = iv(x); lo = isqrt(x.a.numerator*D*D//x.a.denominator); hi = isqrt(x.b.numerator*D*D//x.b.denominator)+1
    return I(Q(lo, D), Q(hi, D))
def atan_inv(n, N=60):            # arctan(1/n), alternating series: value lies between partial sums
    t = [Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(N+1)]; a = sum(t[:-1]); b = a+t[-1]
    return I(min(a, b), max(a, b))
pi = 16*atan_inv(5, 80) - 4*atan_inv(239)
N = 45
def series(x, p0, coef):
    """sum_k (-1)^k coef(k) x^(2k+p0), coef(k) > 0. Tail <= 2*first omitted term, after checking
    that the term ratios are < 1/2 there. For all six coef passed to series() the ratio
    coef(k+1)/coef(k) is decreasing in k (a rational function of k, checked by hand), so the ratio stays
    < 1/2 for every later k and the geometric bound holds. The assert re-tests the first 40 ratios."""
    x = iv(x); s = iv(0)
    for k in range(N): s = s + (x**(2*k+p0) if 2*k+p0 else iv(1)).scale((-1)**k*coef(k))
    T = [coef(k)*x.b**(2*k+p0) for k in range(N, N+41)]
    assert all(2*T[i+1] < T[i] for i in range(40))
    return s + I(-2*T[0], 2*T[0])
J = lambda n, x: series(x, n, lambda k: Q(1, f(k)*f(k+n)*2**(2*k+n)))
intJ0 = lambda x: series(x, 0, lambda k: Q(1, f(k)**2*4**k*(2*k+1)))      # int_0^1 J_0(x r) dr
wo = lambda k: Q((2**k*f(k))**2, f(2*k+1))                                # int_0^{pi/2} cos^(2k+1)
we = lambda k: Q(comb(2*k, k), 4**k)                                      # (2/pi) int_0^{pi/2} cos^(2k)

# ---- C1
jl, jh = Q(38317, 10000), Q(38318, 10000)
assert J(1, jl).a > 0 and J(1, jh).b < 0
j = I(jl, jh); m = j*j
# j is the first zero. On (0,2] the series of J_1 alternates with term ratios x^2/(4(k+1)(k+2)) <= 1/2, so
# J_1 > 0. On [2,3] J_1 > 0 by the interval cover below. On [3,3.84] J_0 < 0 by the second cover, and at a
# zero of J_1 one has J_1' = J_0 < 0, so J_1 has at most one zero there: the one in (3.8317,3.8318).
assert all(J(1, I(Q(i, 100), Q(i+1, 100))).a > 0 for i in range(200, 300))
assert all(J(0, I(Q(i, 100), Q(i+1, 100))).b < 0 for i in range(300, 384))
assert J(0, j).b < 0                      # used in Lemma 4: B(a) decreases in a
print('C1  j in', j, '  J_0(j) in', J(0, j))
# ---- C2:  J_2'(x) = J_1(x) - 2 J_2(x)/x
d = J(1, pi) - 2*J(2, pi)/pi; print("C2  J_2'(pi) in", d); assert d.b < 0
# ---- C3
B = Q(7, 5)*J(0, j) + 2*intJ0(j); n = 5*pi/7
print('C3  B(7/5) in', B, '   2n(n+1) in', 2*n*(n+1), ' j^2 in', m)
assert B.a > 0 and (2*n*(n+1)).b < m.a
# ---- C4: v = (sin pi x + sin pi y)/pi + alpha J_0(pi r), eps = e0 - M on the arc
c = pi*pi
T  = series(pi, 1, lambda k: wo(k)/f(2*k+1))                              # int sin(pi cos)
C1 = series(pi, 0, lambda k: wo(k)/f(2*k))                                # int cos cos(pi cos)
S2 = pi/2*series(2*pi, 1, lambda k: we(k+1)/f(2*k+1))                     # int cos sin(2pi cos)
C2 = pi/2*series(2*pi, 0, lambda k: we(k+1)/f(2*k))                       # int cos^2 cos(2pi cos)
def double(odd):
    """int cos cos(pi cos) * g, g = sin(pi sin) if odd else sin*cos(pi sin)."""
    s = iv(0); N2 = 30
    for a in range(N2):
        for b in range(N2):
            e = 2*a+2*b+odd
            s = s + (pi**e if e else iv(1)).scale((-1)**(a+b)*Q(f(a)*f(b), 2*f(a+b+1)*f(2*a)*f(2*b+odd)))
    # omitted terms: weights <= 1/2, and sum_k pi^k/k! < 24, tail of sum_{k>=2N2} pi^k/k! <= 2 pi^(2N2)/(2N2)!
    t = 48*2*Q(22, 7)**(2*N2)/f(2*N2)
    return s + I(-t, t)
X, Y = double(1), double(0)
M = 1 + 4*C1/pi
alpha = M/(pi*J(1, pi))
E2 = pi/2 + 4*C1 + (pi/4 + C2) + 2*Y - M*M*pi/2                           # int eps^2
Iv = 4/c + 2*alpha*intJ0(pi) + 2*T/pi + alpha*pi/2*J(0, pi)               # int_bdry v
Ive = (2*T + S2 + 2*X - 2*M*T)/pi                                         # int v eps
rho = sqrt(2) - 1; R = sqrt((1-rho)*(1-rho) + rho*rho)
K = (2/m + 2*R/j)/rho/(1 - c/m)
low = c*(Iv + Ive - K*E2)
print('C4  int v', Iv, '\n    int v eps', Ive, '\n    int eps^2', E2, '\n    K', K, '\n    F(pi^2) >=', low)
assert low.a > Q(97, 10)
print('ALL CHECKS PASS')
