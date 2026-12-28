"""Sanity check of the order in PROOF.md on U_2 = <a0,a1,a2> (binary tree). Not part of the proof.
Words are tuples of (i, +-1). The order is computed from the recursive definition only; the tree is
used separately (random finite-depth stand-ins for the generic a_i) to test the word problem."""
import random, sys, time
from functools import cmp_to_key, lru_cache
random.seed(7); D = 13; T0 = time.time()

def rand_aut(n):                      # a_n: supported on T_{0^n}, swaps the children of 0^n, random below
    size = 1 << D; perm = list(range(size)); half = 1 << (D - n)
    bits = [None] + [random.randint(0, 1) for _ in range(half)]; bits[1] = 1
    for x in range(half):             # leaves below 0^n are 0..half-1
        node, y = 1, 0
        for k in range(D - n - 1, -1, -1):
            b = (x >> k) & 1; y = 2 * y + (b ^ bits[node]); node = 2 * node + b
        perm[x] = y
    return perm
A = {}
for i in range(3):
    p = rand_aut(i); q = [0] * len(p)
    for x, y in enumerate(p): q[y] = x
    A[i, 1], A[i, -1] = p, q
def act(w, x):                        # left action, rightmost letter first
    for l in reversed(w): x = A[l][x]
    return x
def trivial_on_tree(w): return all(act(w, x) == x for x in range(1 << D))
def fixes_v(w, n): return act(w, 0) >> (D - n) == 0
def vertex(w, n): return act(w, 0) >> (D - n)
inv = lambda w: tuple((i, -e) for i, e in reversed(w))
def red(w):
    o = []
    for l in w:
        if o and o[-1] == (l[0], -l[1]): o.pop()
        else: o.append(l)
    return tuple(o)
drop = lambda w, n: red(l for l in w if l[0] != n)
def npart(w, n):                      # w = prod(u a_n^e u^-1) * drop(w,n)
    return [(drop(w[:k], n), l[1]) for k, l in enumerate(w) if l[0] == n]

@lru_cache(None)
def sigma(g, n):                      # position of gJ_n relative to J_n in U_{n-1}/J_n
    if n == 0: return 0
    s = sigma(drop(g, n - 1), n - 1)
    return s or signN([(u, e) for u, e in npart(g, n - 1) if fixes_v(u, n - 1)], n - 1)

def signN(f, n):                      # f in N_n = product over level-n vertices of F(Omega_v)
    c = cmp_to_key(lambda u, v: sigma(red(inv(v) + u), n))
    reps = []
    for u in sorted({u for u, _ in f}, key=c):
        if not reps or c(reps[-1]) < c(u): reps.append(u)
    rank = lambda u: next(k for k, r in enumerate(reps) if sigma(red(inv(r) + u), n) == 0)
    per = {}
    for u, e in f:
        L = per.setdefault(vertex(u, n), []); r = rank(u)
        if L and L[-1] == (r, -e): L.pop()
        else: L.append((r, e))
    per = {v: L for v, L in per.items() if L}
    if not per: return 0
    for d in range(1, 9):             # Magnus expansion up to degree d
        best = {}
        for L in per.values():
            P = {(): 1}
            for r, e in L:
                Q = dict(P)
                for m, k in P.items():
                    for j in range(1, d - len(m) + 1):
                        if e == 1 and j > 1: break
                        t = m + (r,) * j; Q[t] = Q.get(t, 0) + k * (1 if e == 1 else (-1) ** j)
                P = Q
            best.update({m: k for m, k in P.items() if len(m) == d and k})
        if best: return 1 if best[max(best)] > 0 else -1
    raise RuntimeError("degree limit")

def sign(g, n=2):
    if n < 0: return 0
    return sign(drop(g, n), n - 1) or signN(npart(g, n), n)

def rw(k): return red((random.randint(0, 2), random.choice((1, -1))) for _ in range(k))
def com(a, b): return red(a + b + inv(a) + inv(b))
def sample():
    t = random.random()
    if t < .3: return rw(random.randint(1, 8))
    if t < .8: return com(rw(random.randint(1, 4)), rw(random.randint(1, 4)))
    return com(com(rw(2), rw(2)), rw(2))
# hand relations: supports disjoint, so these commute; and one pair that must not commute
a, b = ((0, 1),), ((1, 1),)
assert sign(com(b, red(a + b + inv(a)))) == 0 and sign(com(b, red(a + a + b + inv(a) + inv(a)))) != 0
cnt = [0, 0, 0]
while time.time() - T0 < 40 and cnt[0] < 3000:
    g, h, k = sample(), sample(), rw(random.randint(1, 5)); s, t = sign(g), sign(h)
    assert sign(inv(g)) == -s
    assert sign(red(k + g + inv(k))) == s
    if s and s == t: assert sign(red(g + h)) == s; cnt[1] += 1
    if cnt[0] % 5 == 0 or s == 0: assert (s == 0) == trivial_on_tree(g), g
    cnt[2] += s == 0 and g != (); cnt[0] += 1
print("samples %d, products of same sign %d, nonempty words trivial in U_2 %d: all checks passed (%.0f s)" % (*cnt, time.time() - T0))
