"""Sanity checks for PROOF.md (binary tree). Not part of the proof. Random finite-depth stand-ins replace the generic a_n,
so condition 4 (detection) and genericity itself are NOT tested.
A: overlap claim of Section 4 and [b, t^k c t^-k] = [a_{2i-1}, t^k a_{2i} t^-k] != 1, for 3 blocks.
B: order axioms and word problem in U_2 = <t,a_1,a_2> with z_2 NOT below z_1 (the transfer step in Lemma 3)."""
import random, time
from functools import cmp_to_key, lru_cache
T0 = time.time(); random.seed(11)
# leaves = integers mod 2^D, a level-r vertex = residue mod 2^r, t = +1 (binary odometer)
def rand_below(z, l, D):
    """random automorphism supported on T_z, z a residue mod 2^l; swaps the two children of z"""
    n = D - l; bits = {}; p = list(range(1 << D))
    for h in range(1 << n):
        y = 0
        for k in range(n):
            key = (k, h & ((1 << k) - 1))
            if key not in bits: bits[key] = 1 if k == 0 else random.randint(0, 1)
            y |= (((h >> k) & 1) ^ bits[key]) << k
        p[z + (h << l)] = z + (y << l)
    return p
mul = lambda p, q: [p[x] for x in q]
def invp(p):
    q = [0] * len(p)
    for x, y in enumerate(p): q[y] = x
    return q
supp = lambda p: {x for x, y in enumerate(p) if x != y}

def partA(D=15):
    N = 1 << D; ID = list(range(N)); cones = []; ks = []; zs = []; prev = 0   # cones: sets V_p
    for i in range(1, 4):
        r = max(2 * (i + 1), prev + 1); bad = set()
        for V in cones:
            bad |= V
            for k in ks: bad |= {(x + k) % N for x in V} | {(x - k) % N for x in V}
        ok = [y for y in range(1 << r) if not any((y + (j << r)) in bad for j in range(1 << (D - r)))]
        y = random.choice(ok); k = 1 << r
        z1 = (y + (random.randint(0, 1) << r), r + 1)
        z2 = (((z1[0] - k) % (1 << (r + 1))) + (random.randint(0, 1) << (r + 1)), r + 2)
        cones.append({y + (j << r) for j in range(1 << (D - r))}); ks.append(k); zs += [z1, z2]; prev = r + 2
    a = [rand_below(z, l, D) for z, l in zs]
    b = c = ID
    for m, p in enumerate(a):
        if m % 2 == 0: b = mul(b, p)
        else: c = mul(c, p)
    sh = lambda p, k: [(p[(x - k) % N] + k) % N for x in range(N)]
    com = lambda p, q: mul(mul(p, q), mul(invp(p), invp(q)))
    cone = lambda z: {x for x in range(N) if x % (1 << z[1]) == z[0]}
    C = [cone(z) for z in zs]
    assert all(not (C[i] & C[j]) for i in range(6) for j in range(i))
    for i in range(3):
        k = ks[i]
        for p in range(3):
            S = {(x + k) % N for x in C[2 * p + 1]}
            for q in range(3):
                if p == q == i: assert S < C[2 * q]
                else: assert not (S & C[2 * q])
        g = com(b, sh(c, k))
        assert g == com(a[2 * i], sh(a[2 * i + 1], k)) and g != ID and supp(g) <= C[2 * i]
    return [l for _, l in zs]
for _ in range(8): lv = partA()
print("A: 8 random choices, 3 blocks, levels", lv, "all passed (%.0f s)" % (time.time() - T0))

D = 12; N = 1 << D; Z = {1: (0, 1), 2: (1, 3)}       # z_2 lies below t z_1, so s = t in Lemma 3
A = {(0, 1): [(x + 1) % N for x in range(N)], (0, -1): [(x - 1) % N for x in range(N)]}
for n in Z: A[n, 1] = rand_below(*Z[n], D); A[n, -1] = invp(A[n, 1])
def act(w, x):
    for l in reversed(w): x = A[l][x]
    return x
vert = lambda w, n: act(w, Z[n][0]) % (1 << Z[n][1])
fixes = lambda w, n: vert(w, n) == Z[n][0]
inv = lambda w: tuple((i, -e) for i, e in reversed(w))
def red(w):
    o = []
    for l in w:
        if o and o[-1] == (l[0], -l[1]): o.pop()
        else: o.append(l)
    return tuple(o)
drop = lambda w, n: red(l for l in w if l[0] != n)
npart = lambda w, n: [(drop(w[:k], n), l[1]) for k, l in enumerate(w) if l[0] == n]
sgn = lambda x: (x > 0) - (x < 0)
s, S = ((0, 1),), ((0, -1),)
@lru_cache(None)
def sigma(g, n):                                     # position of gJ_n relative to J_n in Omega_n
    if n == 1: return sgn(sum(e for _, e in g))
    h = red(S + g + s)                               # gJ_2 -> g s J'_1; compare with s J'_1 (left-invariant order)
    return sigma(drop(h, 1), 1) or signN([(u, e) for u, e in npart(h, 1) if fixes(u, 1)], 1)
def signN(f, n):
    c = cmp_to_key(lambda u, v: sigma(red(inv(v) + u), n)); reps = []
    for u in sorted({u for u, _ in f}, key=c):
        if not reps or c(reps[-1]) < c(u): reps.append(u)
    rank = lambda u: next(k for k, r in enumerate(reps) if sigma(red(inv(r) + u), n) == 0)
    per = {}
    for u, e in f:
        L = per.setdefault(vert(u, n), []); r = rank(u)
        if L and L[-1] == (r, -e): L.pop()
        else: L.append((r, e))
    per = {v: L for v, L in per.items() if L}
    if not per: return 0
    for d in range(1, 9):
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
        if best: return sgn(best[max(best)])
    raise RuntimeError("degree limit")
def sign(g):
    x = drop(g, 2); y = drop(x, 1)
    return sgn(sum(e for _, e in y)) or signN(npart(x, 1), 1) or signN(npart(g, 2), 2)
rw = lambda k: red((random.randint(0, 2), random.choice((1, -1))) for _ in range(k))
com = lambda a, b: red(a + b + inv(a) + inv(b))
def sample():
    r = random.random()
    if r < .3: return rw(random.randint(1, 8))
    if r < .8: return com(rw(random.randint(1, 4)), rw(random.randint(1, 4)))
    return com(com(rw(2), rw(2)), rw(2))
cnt = [0, 0, 0, 0]; T1 = time.time()
while time.time() - T1 < 25 and cnt[0] < 3000:
    g, h, k = sample(), sample(), rw(random.randint(1, 5)); x, y = sign(g), sign(h)
    assert sign(inv(g)) == -x and sign(red(k + g + inv(k))) == x
    if x and x == y: assert sign(red(g + h)) == x; cnt[1] += 1
    if cnt[0] % 5 == 0 or x == 0: assert (x == 0) == all(act(g, z) == z for z in range(N)), (g, x)
    cnt[2] += x == 0 and g != (); cnt[3] += x != 0 and drop(g, 2) == () ; cnt[0] += 1
print("B: samples %d, same-sign products %d, non-empty words trivial in U_2 %d, signs decided in N_2 %d: all passed (%.0f s)" % (*cnt, time.time() - T0))
