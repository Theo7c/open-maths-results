"""Sanity check of the Section 6 algebra of PROOF.md over F_101, words of length <= N. Not a proof.
1. associativity of the word product on random elements;
2. formula (*) and alpha*rho = pi*sigma when alpha'*omega = 1, alpha*omega = pi, alpha'*rho = sigma.
One process, expected well under a minute."""
import itertools, random
P, N = 101, 7
L, R = "pP", "rv"            # P stands for p'
random.seed(1)

def ok(w):
    return bool(w) and all(ch not in L for ch in w[1:]) and all(ch not in R for ch in w[:-1])

def mul(a, b, test=ok, n=N):
    out = {}
    for x, cx in a.items():
        for y, cy in b.items():
            w = x + y
            if len(w) <= n and test(w):
                out[w] = (out.get(w, 0) + cx * cy) % P
    return {w: c for w, c in out.items() if c}

D_ok = lambda w: True
words = ["".join(t) for n in range(0, 5) for t in itertools.product("us", repeat=n)]
def rnd(ws, m=12): return {w: random.randrange(1, P) for w in random.sample(ws, min(m, len(ws)))}
def inv(x, n):       # inverse of a series with constant term 1
    y = {w: (-c) % P for w, c in x.items() if w}
    out, pw = {"": 1}, {"": 1}
    for _ in range(n):
        pw = mul(pw, y, D_ok, n)
        for w, c in pw.items(): out[w] = (out.get(w, 0) + c) % P
    return {w: c for w, c in out.items() if c}

E = [l + w + r for l in ("", *L) for w in words for r in ("", *R) if l + w + r]
assert all(map(ok, E))
for _ in range(200):
    a, b, c = rnd(E), rnd(E), rnd(E)
    assert mul(mul(a, b), c) == mul(a, mul(b, c))

n = 4
for _ in range(20):
    om = rnd(words); om[""] = 1
    pi = {"u" * i: random.randrange(1, P) for i in range(1, n + 1)}; pi[""] = 1
    si = {"s" * i: random.randrange(1, P) for i in range(1, n + 1)}; si[""] = 1
    al1 = inv(om, n)                       # alpha'
    al, rho = mul(pi, al1, D_ok, n), mul(om, si, D_ok, n)
    a = {"p" + w: c for w, c in al.items()} | {"P" + w: c for w, c in al1.items()}
    b = {w + "r": c for w, c in rho.items()} | {w + "v": c for w, c in om.items()}
    ab = mul(a, b, ok, n + 2)
    comp = lambda l, r: {w[1:-1]: c for w, c in ab.items() if w[0] == l and w[-1] == r}
    assert comp("P", "v") == {"": 1}
    assert comp("p", "v") == pi and comp("P", "r") == si
    assert comp("p", "r") == mul(pi, si, D_ok, n)
print("all checks passed")
