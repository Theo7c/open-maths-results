"""Independent check of Theorem A (not needed for the proof). Pure Python, tiny (< 5 s expected).
Builds the 15-dim algebra J from the table of S and checks over Q: commutativity, unit, H_2(F) inside,
the fully linearized Jordan identity on all basis 4-tuples, and that {z1,z2}=0 while {z2,{z1,m}} != {z1,{z2,m}}.
"""
from fractions import Fraction as Fr
from itertools import product, combinations_with_replacement as cwr
half = Fr(1, 2)
Zb = ["1", "z1", "z2", "w1"]; Nb = ["m", "n2", "t"]
M = {"1": ((1, 0), (0, 1)), "e": ((1, 0), (0, 0)), "h": ((0, 1), (1, 0)), "k": ((0, 1), (-1, 0))}
def mm(a, b): return tuple(tuple(sum(a[i][l] * b[l][j] for l in (0, 1)) for j in (0, 1)) for i in (0, 1))
def lin(a, b, s, c): return tuple(tuple(c * (a[i][j] + s * b[i][j]) for j in (0, 1)) for i in (0, 1))
def coords(a):  # in basis 1,e,h,k
    d = Fr(a[1][1])
    return {x: c for x, c in {"1": d, "e": a[0][0] - d, "h": Fr(a[0][1] + a[1][0]) / 2, "k": Fr(a[0][1] - a[1][0]) / 2}.items() if c}
def dot(x, y):
    if x == "1": return {y: 1}
    if y == "1": return {x: 1}
    return {("z2", "m"): {"n2": 1}, ("m", "z2"): {"n2": 1}, ("z1", "n2"): {"t": -4}, ("n2", "z1"): {"t": -4}}.get((x, y), {})
def br(x, y):
    return {("z1", "m"): {"w1": 1}, ("m", "z1"): {"w1": -1}, ("z2", "w1"): {"t": 1}, ("w1", "z2"): {"t": -1}}.get((x, y), {})
B = [(a, z) for a in ("1", "e", "h") for z in Zb] + [("k", n) for n in Nb]
T = {}
for (a, x), (b, y) in product(B, B):
    r = {}
    for mat, s in ((lin(mm(M[a], M[b]), mm(M[b], M[a]), 1, half), dot(x, y)), (lin(mm(M[a], M[b]), mm(M[b], M[a]), -1, 1), br(x, y))):
        for p, c in coords(mat).items():
            for q, d in s.items(): r[(p, q)] = r.get((p, q), 0) + c * d
    r = {q: c for q, c in r.items() if c}
    assert all(q in B for q in r), ((a, x), (b, y), r)
    T[(a, x), (b, y)] = r
def mul(u, v):
    r = {}
    for p, c in u.items():
        for q, d in v.items():
            for s, f in T[p, q].items(): r[s] = r.get(s, 0) + c * d * f
    return {s: c for s, c in r.items() if c}
def sub(u, v):
    r = dict(u)
    for s, c in v.items(): r[s] = r.get(s, 0) - c
    return {s: c for s, c in r.items() if c}
def plus(*vs):
    r = {}
    for v in vs:
        for s, c in v.items(): r[s] = r.get(s, 0) + c
    return {s: c for s, c in r.items() if c}
def ass(x, y, z): return sub(mul(mul(x, y), z), mul(x, mul(y, z)))
E = [{b: Fr(1)} for b in B]
assert len(B) == 15
assert all(T[p, q] == T[q, p] for p in B for q in B)
assert all(T[("1", "1"), p] == {p: 1} for p in B)
bad = 0
for a, b, d in cwr(range(15), 3):          # (ab,c,d)+(ad,c,b)+(bd,c,a) = 0, symmetric in a,b,d
    for c in range(15):
        A, Bb, C, D = E[a], E[b], E[c], E[d]
        bad += bool(plus(ass(mul(A, Bb), C, D), ass(mul(A, D), C, Bb), ass(mul(Bb, D), C, A)))
print("dim", len(B), "Jordan identity failures", bad)
print("{z1,z2} =", br("z1", "z2"), " {z2,{z1,m}} =", br("z2", "w1"), " {z2,m} =", br("z2", "m"))
