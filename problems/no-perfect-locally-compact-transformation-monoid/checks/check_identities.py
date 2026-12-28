"""Exhaustive finite sanity checks of the two set-theoretic steps in PROOF.md.
Maps are tuples, act on the right: (k)(f*g) = g[f[k]]. This does not test the topology."""
from itertools import product, combinations
def mul(f, g): return tuple(g[x] for x in f)
n = 4; M = list(product(range(n), repeat=n)); pts = range(n)

# Lemma 2: for Gamma with a surjection h: (Omega\Gamma) -> Gamma, and beta not in Sigma_alpha off Gamma,
# {y : yg in U and hyg in U} is {c_gamma} for the LARGEST possible U = prod Sigma_alpha.
cnt = 0
for beta, gam in product(pts, pts):
    if beta == gam: continue
    g = tuple(gam if a == gam else beta for a in pts); c = (gam,) * n
    for r in range(0, n // 2 + 1):
        for G in combinations(pts, r):
            out = [a for a in pts if a not in G]
            inU = lambda f: all(f[a] != beta for a in out)
            for h in M:
                if {h[a] for a in out} != set(G) and r: continue
                S = [y for y in M if inU(mul(y, g)) and inU(mul(mul(h, y), g))]
                if r == 0: S = [y for y in M if inU(mul(y, g))]
                assert S == [c], (beta, gam, G, h, S); cnt += 1
                if r == 0: break
print("Lemma 2 cases ok:", cnt)

# Main step: with (0)a=0, (k)a=w_k, (k)b=x_k, (x_k)g=k: (k)(b*g*a)=w_k and b*c_0*a=c_0.
cnt = 0; c0 = (0,) * n
for g in M:
    for k in range(1, n):
        for x in (p for p in pts if g[p] == k):
            for a in (m for m in M if m[0] == 0):
                b = tuple(x if j == k else 0 for j in pts)
                assert mul(mul(b, g), a)[k] == a[k]
                assert mul(mul(b, c0), a) == c0; cnt += 1
print("Main step cases ok:", cnt)
