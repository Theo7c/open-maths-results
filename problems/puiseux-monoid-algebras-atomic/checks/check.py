"""Exact sanity check for PROOF.md (evidence only, not part of the proof).

For f in K[M_r], factor f(Y^(q^E)) in K[Y], list ALL monic divisors phi with support in M_r,
and check for the non-monomial ones:
  (A) deg phi >= r^m, m least with l^(m+1) > w = q^e (deg f - ord f), for every prime l | p;
  (B) longest product of non-monomial elements of K[M_r] dividing f is <= floor(deg f / r^m).
Exponents x are stored as integers x*q^E; x in M_r iff it is in <p^n q^(E-n), 0<=n<=E>
(PROOF.md Lemma 1(d)).
Polynomials with more than 3000 divisors are skipped and counted. Usage: check.py a | b (two batches, <1 min each).
"""
import itertools, sys, time
from fractions import Fraction as F
from sympy import Poly, symbols, factor_list, GF, QQ, primefactors
Y = symbols('Y')
T0, LIMIT = time.time(), 50
big = []

def members(p, q, E, top):
    ok = [False]*(top+1); ok[0] = True
    gens = [p**n*q**(E-n) for n in range(E+1)]
    for i in range(1, top+1):
        ok[i] = any(i >= g and ok[i-g] for g in gens)
    return ok

def check(char, p, q, E, coeffs):          # coeffs: {integer exponent: coeff}, f in K[X], so e=0
    dom = QQ if char == 0 else GF(char)
    Q = q**E
    f = Poly({(k*Q,): c for k, c in coeffs.items()}, Y, domain=dom)
    if f.is_zero or len(f.terms()) < 2: return None
    deg = f.degree(); w = max(coeffs)-min(coeffs)
    ok = members(p, q, E, deg)
    fac = [(g, k) for g, k in f.factor_list()[1]]
    n = 1
    for _, k in fac: n *= k+1
    if n > 3000: big.append(1); return None
    divs = {}
    for ks in itertools.product(*[range(k+1) for _, k in fac]):
        g = Poly(1, Y, domain=dom)
        for (h, _), k in zip(fac, ks): g = g*h**k
        if all(ok[t[0]] for t in g.monoms()): divs[ks] = (g.degree(), len(g.terms()))
    non = [k for k, (d, t) in divs.items() if t > 1]
    if not non: return None
    mind = min(divs[k][0] for k in non)
    best = {}
    for k in sorted(divs, key=sum):        # longest chain of non-monomial elements with product k
        b = 0
        for h in non:
            if sum(h) <= sum(k) and all(x <= y for x, y in zip(h, k)):
                r = tuple(y-x for x, y in zip(h, k))
                if r in best: b = max(b, 1+best[r])
        best[k] = b
    L = max(best.values())
    for l in primefactors(p):
        m = 0
        while l**(m+1) <= w: m += 1
        bound = F(p, q)**m
        assert F(mind, Q) >= bound, ('A', char, p, q, E, coeffs, l)
        assert L <= F(deg, Q)/bound, ('B', char, p, q, E, coeffs, l)
    return F(mind, Q), L

done = {}; worst = {}
jobs = []
BATCH = {'a': [((2,3),1), ((2,3),2), ((3,4),1), ((3,4),2)], 'b': [((4,5),1), ((2,5),1), ((5,6),1), ((6,7),1)]}
for (p, q), E in BATCH[sys.argv[1]]:
    for char in (2, 3, 5, 7, 0):
        jobs.append((p, q, E, char))
skipped = []
for p, q, E, char in jobs:
    cs = range(char) if char in (2, 3) else (0, 1, -1)
    for c in itertools.product(cs, repeat=3):
        for top in (3, 4):
            if time.time()-T0 > LIMIT: skipped.append((p, q, E, char)); break
            co = {i: v for i, v in enumerate(c) if v % char} if char else {i: v for i, v in enumerate(c) if v}
            co[top] = 1
            r = check(char, p, q, E, co)
            if r:
                key = (p, q, E, char); done[key] = done.get(key, 0)+1
                a = worst.get(key, (9, 0)); worst[key] = (min(a[0], r[0]), max(a[1], r[1]))
for k, v in done.items(): print('p,q,E,char =', k, 'polys', v, 'min nonmonomial deg', worst[k][0], 'max length', worst[k][1])
print('total', sum(done.values()), 'violations 0; skipped as too big:', len(big), 'not finished:', sorted(set(skipped)), 'secs', round(time.time()-T0))
