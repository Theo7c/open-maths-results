"""Reviewer's own exact check (written without importing the author's code).
Full slices, finite parameters, plus surrounding grid points far outside S (dense variant).
Every same-slice pair (p,q) is tested by plain squared distances to an explicit centre."""
from fractions import Fraction as F
from itertools import product
import math, sys
r = int(sys.argv[1]); nl = int(sys.argv[2])
def rat(x, d=10**4): return F(round(x*d), d)
def s2(a, b): n = 1+a*a+b*b; return (2*a/n, 2*b/n, (n-2)/n)
def on_S(T, u):                       # T = tan(t/2), t polar angle
    n = 1+T*T; return tuple(r*2*T/n*x for x in u) + (r*(1-T*T)/n,)
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
d2 = lambda a, b: sum((x-y)**2 for x, y in zip(a, b))
X, tag, pairs = [], [], []
for k in range(nl):
    t = math.pi/3 + 2.1*k/r; T = rat(math.tan(t/2)); rho = r*2*T/(1+T*T)
    # greedy 2-separated set on the slice, exact separation test
    cand = []
    for i in range(3000):
        z = 1-(2*i+1)/3000; ph = i*2.399963229728653; m = math.sqrt((1+z)/(1-z))
        u = s2(rat(m*math.cos(ph)), rat(m*math.sin(ph)))
        if all(rho*rho*d2(u, v) >= 4 for v in cand): cand.append(u)
    h = len(cand)//2; Qs, Ps = cand[0::2][:h], cand[1::2][:h]
    qi = []
    for u in Qs: qi.append(len(X)); X.append(on_S(T, u))
    C = 40*r*r; e0 = F(1, 10**6*C**len(Ps))
    for i, u in enumerate(Ps):
        pairs += [(len(X), q) for q in qi]; X.append(on_S(T*(1+e0*C**(i+1)), u))
N = len(X); print("points on S", N, "claimed edges", len(pairs), flush=True)
assert all(dot(x, x) == r*r for x in X)
# affine functionals and the smallest W (power of 2) that the proof needs
fun = {}; need = F(2)
for p, q in pairs:
    x4 = X[q][3]; v = [c for c in X[q][:3]]; rr = dot(v, v)
    c = (x4-X[p][3])/(2*(rr-dot(X[p][:3], v)))
    A = tuple(c*y for y in v)+(F(-1),); B = c*rr-x4
    m = [dot(A, x)-B for x in X]
    assert m[q] == 0 and m[p] > 0
    for i in range(N):
        if i == q or i == p: continue
        if i < p: assert m[i] < 0; need = max(need, m[p]/-m[i])
        else: need = max(need, m[i]/m[p])
    fun[p, q] = A
b = (4*need.numerator//need.denominator).bit_length()+1
print("log2 W =", b, flush=True)
eta = F(1, 1 << (b*(2*N+4)))
Y = [tuple((1+eta*(1 << (b*j)))*c for c in x) for j, x in enumerate(X)]
g = [2*F(a) for a in range(-r, r+1)]
grid = [z for z in product(g, repeat=4) if (r+2)**2 <= dot(z, z) <= (2*r)**2] if len(sys.argv) > 3 else []
Z = Y+grid; n2 = [dot(z, z) for z in Z]
bad = 0
for p, q in pairs:
    A = fun[p, q]; lam = (n2[p]-n2[q])/(dot(A, Y[p])-dot(A, Y[q]))
    c = tuple(lam*a/2 for a in A)
    R = d2(Y[q], c); assert d2(Y[p], c) == R
    bad += not all(d2(z, c) > R for i, z in enumerate(Z) if i not in (p, q))
s = min(d2(a, b) for i, a in enumerate(X) for b in X[:i])
print("min dist on S", float(s)**.5, "extra outside points", len(grid), "FAILED", bad, "of", len(pairs))
