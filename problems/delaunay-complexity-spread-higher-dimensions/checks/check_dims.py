"""Exact check of proof.md in dimension d (finite parameters, plain squared distances).
usage: check_dims.py d points_per_slice.  Two neighbouring slices, r = 4, every P-Q pair of a slice."""
from fractions import Fraction as F
import math, random, sys
d, cap = int(sys.argv[1]), int(sys.argv[2]); r = 4; random.seed(1)
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
d2 = lambda a, b: sum((x-y)**2 for x, y in zip(a, b))
def unit(k):                                  # rational unit vector in R^k
    s = [F(round(random.gauss(0, 1)*100), 100) for _ in range(k-1)]; n = 1+dot(s, s)
    return tuple(2*x/n for x in s) + ((n-2)/n,)
def point(T, u):                              # T = tan(t/2)
    n = 1+T*T; return tuple(r*2*T/n*x for x in u) + (r*(1-T*T)/n,)
X, pairs = [], []
for k in (0, 1):
    T = F(round(math.tan((math.pi/3+2.0*k/r)/2)*10**4), 10**4); rho = r*2*T/(1+T*T); U = []
    for _ in range(4000):
        u = unit(d-1)
        if len(U) < cap and all(rho**2*d2(u, v) >= 4 for v in U): U.append(u)
    M = len(U)//2; base = len(X)
    X += [point(T, u) for u in U[:M]]
    C = 40*r*r; e = F(1, 10**6*C**M)
    for i, u in enumerate(U[M:2*M]):
        pairs += [(len(X), base+q) for q in range(M)]; X.append(point(T*(1+e*C**(i+1)), u))
fun, need = {}, F(2)
for p, q in pairs:
    a = X[q][:-1]; rr = dot(a, a)             # m = H - c*D, scaled: D*rho = rr - <y',a>
    c = (X[q][-1]-X[p][-1])/(2*(rr-dot(X[p][:-1], a)))
    m = [X[q][-1]-x[-1]-c*(rr-dot(x[:-1], a)) for x in X]
    assert m[q] == 0 < m[p] and all(m[j] < 0 for j in range(p) if j != q)
    need = max([need]+[m[p]/-m[j] for j in range(p) if j != q]+[abs(x)/m[p] for x in m])
    fun[p, q] = tuple(c*x for x in a)+(F(-1),)
b = (2+2*math.ceil(need)).bit_length()+1; N = len(X)
eta = F(1, 1 << b*(2*N+4))
Y = [tuple((1+eta*(1 << b*(j+1)))*c for c in x) for j, x in enumerate(X)]
bad = 0
for p, q in pairs:
    A = fun[p, q]; lam = (dot(Y[p], Y[p])-dot(Y[q], Y[q]))/(dot(A, Y[p])-dot(A, Y[q]))
    c = tuple(lam*x/2 for x in A); R = d2(Y[q], c); assert d2(Y[p], c) == R
    bad += any(d2(Y[j], c) <= R for j in range(N) if j not in (p, q))
print("d", d, "points", N, "edges claimed", len(pairs), "failed", bad,
      "min dist", round(min(float(d2(a, b)) for i, a in enumerate(Y) for b in Y[:i])**.5, 3))
