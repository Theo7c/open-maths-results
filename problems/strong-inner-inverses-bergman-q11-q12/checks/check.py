"""Checks for PROOF.md over F_2 (vectors are bitmasks, maps are tuples of images of basis vectors).
1. Which relations A_j, B_j fail for the step-down map y on V_{p,q}.
2. For small p != q, ALL strong inner inverses w of x: the a_p-coefficient of w(b+)."""
import itertools, sys
def ap(m, v):
    r = 0; i = 0
    while v:
        if v & 1: r ^= m[i]
        v >>= 1; i += 1
    return r
def mul(m, n): return tuple(ap(m, c) for c in n)
def powers(m, k):
    L = [tuple(1 << i for i in range(len(m)))]
    for _ in range(k): L.append(mul(m, L[-1]))
    return L
def xy(p, q):               # basis a_1..a_p, b_1..b_q, b+
    d = p + q + 1; plus = d - 1; x = [0]*d; y = [0]*d
    for h in range(p):
        x[h] = 1 << (h+1 if h < p-1 else plus)
        if h: y[h] = 1 << (h-1)
    for h in range(q):
        x[p+h] = 1 << (p+h+1 if h < q-1 else plus)
        if h: y[p+h] = 1 << (p+h-1)
    if p: y[plus] = 1 << (p-1)
    return tuple(x), tuple(y)
def fails(x, y):
    d = len(x); N = d + 2; X = powers(x, N); Y = powers(y, N); out = []
    for j in range(1, N+1):  # x^(d)=0, so every relation with j > d+1 reads 0=0
        if mul(x, mul(Y[j], X[j])) != mul(Y[j-1], X[j]): out.append(f"A{j}")
        if mul(mul(Y[j], X[j]), y) != mul(Y[j], X[j-1]): out.append(f"B{j}")
    return out
def strong(x, w, X):      # same relations as fails(), stopping at the first failure
    W = [X[0]]
    for j in range(1, len(X)):
        W.append(mul(w, W[-1])); WX = mul(W[j], X[j])
        if mul(x, WX) != mul(W[j-1], X[j]) or mul(WX, w) != mul(W[j], X[j-1]): return False
    return True
n = 0
for p in range(0, 11):
    for q in range(1, 11):
        want = [f"A{p+1}"] if p < q else [f"B{q+1}"] if p > q else []
        got = fails(*xy(p, q)); assert got == want, (p, q, got, want); n += 1
print("step-down failures as claimed for", n, "pairs (p,q), 0<=p<=10, 1<=q<=10")
assert fails((0,), (1,)) == ["B1"]; print("x=0,y=1 fails exactly B1")
for p, q in [(1,2),(2,1),(1,3),(3,1),(2,2)]:
    x, _ = xy(p, q); d = p+q+1; seen = {}; X = powers(x, d+2)
    # x w x = x fixes w on im x up to ker x; enumerate columns accordingly
    ker = [v for v in range(1 << d) if ap(x, v) == 0]
    piv = {x[i]: i for i in range(d) if x[i]}
    cols = []
    for i in range(d):
        c = 1 << i
        cols.append([(1 << piv[c]) ^ k for k in ker] if c in piv else list(range(1 << d)))
    tot = 0
    for w in itertools.product(*cols):
        if strong(x, w, X):
            tot += 1; c = w[d-1]; k = (c >> (p-1) & 1, c >> (p+q-1) & 1); seen[k] = seen.get(k, 0) + 1
    print((p, q), "strong inner inverses:", tot, "(alpha,beta) counts:", seen)
