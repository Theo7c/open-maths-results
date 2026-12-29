"""NOTE6 checks (floating point).
A: Lemma 25: after pushing a word round, alpha_j < 1 exactly at pairs in the support is forced.
B: rank of the response map = dimension of the class: grid with a word (2n*k) and
   the same with a cap through all k strands (k(2n'-1), Prop. 30).
Usage: python check5.py CASES_A"""
import sys, itertools, numpy as np
rng = np.random.default_rng(5)

def push(a, word, turns):
    """a[i][j]: coordinate of position j at wire i; word: list of (pair, t)."""
    for s in range(turns):
        for q in range(len(word)):
            j, t = word[q]
            for i in range(len(a)):
                x, y = a[i][j], a[i][j+1]
                lam = 1 + t*(1/x + y)
                t, a[i][j], a[i][j+1] = t*(y/x)/lam, x*lam, y/lam
            word[q] = (j, t)
        if max(t for _, t in word) < 1e-13: return s+1
    return None

def testA(N):
    done = slow = 0; worst = -np.inf
    for _ in range(N):
        k = int(rng.integers(2, 6)); W = 2*int(rng.integers(1, 3))
        a = np.exp(rng.normal(0, .7, (W, k))).tolist()
        word = [(int(rng.integers(0, k-1)), float(np.exp(rng.normal(0, 1)))) for _ in range(int(rng.integers(1, 8)))]
        supp = {j for j, _ in word}
        if push(a, word, 1500) is None: slow += 1; continue
        al = np.log(np.array(a)[:, 1:]/np.array(a)[:, :-1]).sum(0)
        worst = max(worst, max(al[j] for j in supp)); done += 1
    print(f"A: {done} converged, {slow} not converged in 1500 turns; largest log alpha on the support {worst:.3g} (must be < 0)")

def graph(k, W, word, s0, cap, col):
    """regions (p, s): p = 0..k, s = 0..W-1; black iff p+s+col even; wire i between sectors i-1, i."""
    black = lambda p, s: (p+s+col) % 2 == 0
    def V(p, s, piece=0):
        if cap and p == 0 and s == 2: s = 0        # cap joins wires 1, 2: outside it is one region
        return (p, s, piece)
    E = []; cur = {p: 0 for p in range(k+1)}
    for j in word:                                   # letter x_j, 1 <= j <= k-1
        if black(j, s0):
            E.append((V(j, s0, cur[j]), V(j, s0, cur[j]+1), 0)); cur[j] += 1
        else: E.append((V(j-1, s0, cur[j-1]), V(j+1, s0, cur[j+1]), 0))
    for i in range(W):
        l, sh = (i-1) % W, int(i == 0)               # right of wire i: first piece; left of it: last piece
        L = lambda p: V(p, l, cur[p] if l == s0 else 0)
        for j in range(1, k+1):
            u, v = (L(j-1), V(j, i)) if black(j-1, l) else (L(j), V(j-1, i))
            E.append((u, v, sh))
    verts = sorted({x for e in E for x in e[:2]})
    B = [v for v in verts if v[0] == k or (v[0] == 0 and not (cap and v[1] == 1))]
    return E, B, [v for v in verts if v not in B]

def rank(E, B, I):
    order = B+I; ix = {v: n for n, v in enumerate(order)}; b = len(B)
    c = np.exp(rng.normal(0, .5, len(E))); rows = []
    for th in np.linspace(.3, 2.9, 14):
        z = np.exp(1j*th); g = np.zeros((len(E), len(order)), complex)
        for n, (u, v, s) in enumerate(E): g[n, ix[u]] += 1; g[n, ix[v]] -= z**s
        K = (g.conj().T*c) @ g
        H = np.vstack([np.eye(b), -np.linalg.solve(K[b:, b:], K[b:, :b])]) if I else np.eye(b)
        h = g @ H; J = (h.conj()[:, :, None]*h[:, None, :]).reshape(len(E), -1)*c[:, None]
        rows += [J.real, J.imag]
    s = np.linalg.svd(np.hstack(rows), compute_uv=False); s = s/s[0]
    r = int((s > 1e-9).sum()); return r, s[r-1], (s[r] if r < len(s) else 0)

def testB():
    bad = 0
    for cap, W in ((0, 2), (0, 4), (1, 4), (1, 6)):
        for k in (1, 2, 3):
            words = [w for l in range(k+1) for w in itertools.product(range(1, k), repeat=l)] if k > 1 else [()]
            gap = [1, 0]; n = 0
            for col in (0, 1):
                for w in words:
                    r, lo, hi = rank(*graph(k, W, w, 3 if W > 2 else 1, cap, col))
                    want = k*(W-1) if cap else k*W
                    n += 1; bad += r != want
                    if r != want: print("  MISMATCH", cap, W, k, col, w, r, want, lo, hi)
                    gap = [min(gap[0], lo), max(gap[1], hi)]
            print(f"B: cap={cap} wires={W} k={k}: {n} graphs, expected rank {want}; smallest kept {gap[0]:.1e}, largest dropped {gap[1]:.1e}")
    print("B mismatches:", bad)
testB(); testA(int(sys.argv[1]))
