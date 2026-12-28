"""Check of Lim's Conjecture 2.16 and of the counts used in the Observation. Usage: check.py p nmax maxcr [seed]
Degrees of constituents of lambda^S are read off as eigenvalue multiplicities of a random Hermitian element of the
commutant (matrix f(x^-1 y), f(gn)=f(g)lambda(n)) on the p^|Cr|-dimensional induced module. Does not use the proof."""
import sys, itertools, numpy as np
from collections import Counter

def partitions(n):
    def rec(i, blocks):
        if i > n: yield [tuple(b) for b in blocks]; return
        for b in blocks:
            b.append(i); yield from rec(i+1, blocks); b.pop()
        blocks.append([i]); yield from rec(i+1, blocks); blocks.pop()
    yield from rec(1, [])

def stats(P):
    s = {a: b for B in P for a, b in zip(B, B[1:])}
    cr = [(i, j) for i in s for j in s if i < j < s[i] < s[j]]
    C = set(cr)
    t = sum((j, s[i]) in C for i, j in cr)      # 2-chains
    return s, cr, sum(b-a-1 for a, b in s.items()), t

def degrees(n, p, s, cr, rng):
    k = len(cr); D = p**k
    X = np.zeros((D, n, n), dtype=np.int64); X[:, range(n), range(n)] = 1
    co = np.array(list(itertools.product(range(p), repeat=k))).reshape(D, k)
    for c, (i, j) in enumerate(cr): X[:, i-1, j-1] = co[:, c]
    I = np.eye(n, dtype=np.int64)
    def inv(A):
        Z = (I - A) % p; R = np.broadcast_to(I, A.shape).copy(); Q = R
        for _ in range(n-1): Q = Q @ Z % p; R = (R + Q) % p
        return R
    Xi = inv(X); pw = p**np.arange(k)[::-1] if k else np.zeros(0, int)
    f = rng.normal(size=D) + 1j*rng.normal(size=D)
    T = np.empty((D, D), complex)
    for a in range(D):
        G = Xi[a] @ X % p                        # x^-1 y in S
        g = sum(G[:, i-1, j-1]*pw[c] for c, (i, j) in enumerate(cr)) if k else np.zeros(D, int)
        M = Xi[g] @ G % p                        # lies in N
        assert all((M[:, i-1, j-1] == 0).all() for i, j in cr)
        T[a] = f[g]*np.exp(2j*np.pi*(sum(M[:, a0-1, b-1] for a0, b in s.items()) % p)/p)
    ev = np.sort(np.linalg.eigvalsh(T + T.conj().T))
    groups = np.split(ev, np.where(np.diff(ev) > 1e-7)[0]+1)
    mult = Counter(len(g) for g in groups)       # phi(1) -> number of eigenvalues = phi(1)*#phi
    assert all(v % m == 0 for m, v in mult.items()), mult
    out = {m: v//m for m, v in mult.items()}
    assert sum(m*m*v for m, v in out.items()) == D
    return out

if __name__ == "__main__":
    p, nmax, maxcr = map(int, sys.argv[1:4]); rng = np.random.default_rng(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    for n in range(2, nmax+1):
        done = skip = tight = 0; Ne = Counter(); cnt = Counter()
        for P in partitions(n):
            s, cr, d, t = stats(P)
            if len(P) == 2 and t == 0 and d == 2*len(cr) and d: cnt[len(cr)] += 1
            if len(cr) > maxcr: skip += 1; continue
            deg = degrees(n, p, s, cr, rng); done += 1
            assert all(m*m >= p**t for m in deg), (P, deg, t)
            tight += t > 0 and any(m*m == p**t for m in deg)
            for m, v in deg.items():
                f = round(np.log(m)/np.log(p)); Ne[d-len(cr)+f] += (p-1)**len(s)*v
        assert all(cnt[e] == n-2*e-1 for e in range(1, (n-2)//2+1)), cnt
        print(f"p={p} n={n}: A holds for {done} shapes, skipped {skip}, tight with 2-chain {tight}; N_(n,e)={dict(sorted(Ne.items()))}", flush=True)
    if p == 2:
        for P, want in (([(1,4,5,8),(2,6),(3,7)], {5: 8, 6: 6}), ([(1,4,6,9),(2,5,8),(3,7)], {6: 4, 7: 3})):
            s, cr, d, t = stats(P); deg = degrees(max(map(max, P)), 2, s, cr, rng)
            got = {d-len(cr)+round(np.log2(m)): v for m, v in deg.items()}
            print(P, "got", got, "source", want, got == want)
