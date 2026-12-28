"""Tiny sanity checks for proof.md (a check, not a proof). Under a few seconds, one process."""
from itertools import product
import random

# 1. Theorem A(simple): every subdirect P in G x S has P_s a union of cosets of nG. Exhaustive.
def subdirect_all(m, S, mul):
    E = [(g, s) for g in range(m) for s in S]; ix = {x: i for i, x in enumerate(E)}
    N = len(E)
    T = [[ix[((a+b) % m, mul(s, t))] for (b, t) in E] for (a, s) in E]
    out = []
    for mask in range(1, 1 << N):
        L = [i for i in range(N) if mask >> i & 1]
        if len({E[i][0] for i in L}) < m or len({E[i][1] for i in L}) < len(S): continue
        if all(mask >> T[i][j] & 1 for i in L for j in L): out.append({E[i] for i in L})
    return out
band = lambda a, b: (a[0], b[1])
B = list(product((0, 1), repeat=2))
Ps = subdirect_all(3, B, band)
assert [len(P) for P in Ps] == [12]            # n=1: only G x S
LG = lambda a, b: (a[0], (a[1]+b[1]) % 2)      # left zero(2) x Z_2, n=2
Ps2 = subdirect_all(4, B, LG)
assert Ps2 and all(((g+2) % 4, s) in P for P in Ps2 for (g, s) in P)

# 2. Constructions: closed and onto, on a window (x,y < W).
W = 5
def check(S, mul, inP):
    pts = [(c, s) for c in product(range(W), repeat=2) for s in S if inP(c, s)]
    assert {s for _, s in pts} == set(S) and {c for c, _ in pts} == set(product(range(W), repeat=2))
    for (c, s) in pts:
        for (d, t) in pts: assert inP((c[0]+d[0], c[1]+d[1]), mul(s, t))
rnd = random.Random(1)
for _ in range(4):
    D = {d for d in range(3*W) if rnd.random() < .5}
    def P22(c, s):
        k = (s[0] % 2) + (s[1] % 2)            # 2x3 band: |I| = 2, |Lambda| = 3, Lambda split as {0,2},{1}
        return k == 0 or (k == 1 and c[0] >= 1) or (k == 2 and (c[0] >= 2 or (c[0] == 1 and c[1] in D)))
    check(list(product(range(2), range(3))), band, P22)
for al in (.7, 1.3, 2.6):
    check([0, 1], lambda a, b: a*b, lambda c, s: s == 0 or c[1] > al*c[0])
print("ok", len(Ps), len(Ps2))
