"""Brute-force test of NOTE7 Theorem 36 below N(m).
usage: python check7.py n m [S]      (n vertices on each circle, m loops, S = largest shift tried)
Side A: every way to keep/smooth the 2nm crossings of N(m); W = shortest face path in the cover.
Side B: every class in X (matching with shifts, m'), W counted from the matching alone.
Test 1: each class of B with W <= W_N(m) occurs in A.
Test 2 (all pairs): for each class tau found, sub-smoothings of one lensless diagram of tau
        give exactly the classes sigma in X with W_sigma <= W_tau.
"""
import sys, itertools
from collections import deque
n, m = int(sys.argv[1]), int(sys.argv[2])
S = int(sys.argv[3]) if len(sys.argv) > 3 else 3
P = 2*n; R = 2*P; B = 5*P
CUTS = [(a, s, b, t) for a in 'LR' for s in range(P) for b in 'LR'
        for t in range(s-R, s+R+1) if (a, s) != (b, t)]
black = lambda a, s: (s % 2 == 0) if a == 'L' else ((s+m) % 2 == 0)

def key_state(st):
    """st[(j,w)] in 0 (kept), 1, 2 (two smoothings)"""
    out = {}
    for a in 'LR':
        for s in range(P):
            src = (0 if a == 'L' else m, s)
            dist = {src: 0}; dq = deque([src])
            while dq:
                f = dq.popleft(); d = dist[f]; j, i = f
                nb = [((j, i+1), 1), ((j, i-1), 1), ((j+1, i), 1), ((j-1, i), 1)]
                # crossing (j', w): faces (j'-1,w-1),(j'-1,w),(j',w-1),(j',w)
                if j < m:
                    if st[j+1, (i+1) % P] == 1: nb.append(((j+1, i+1), 0))
                    if st[j+1, i % P] == 2: nb.append(((j+1, i-1), 0))
                if j > 0:
                    if st[j, i % P] == 1: nb.append(((j-1, i-1), 0))
                    if st[j, (i+1) % P] == 2: nb.append(((j-1, i+1), 0))
                for g, c in nb:
                    if 0 <= g[0] <= m and abs(g[1]) <= B and d+c < dist.get(g, 10**9):
                        dist[g] = d+c
                        (dq.append if c else dq.appendleft)(g)
            for b in 'LR':
                for t in range(s-R, s+R+1):
                    if (a, s) != (b, t):
                        out[a, s, b, t] = dist[(0 if b == 'L' else m, t)]
    return tuple(out[c] for c in CUTS)

def glued(k):
    return any(w == 0 and black(a, s) and black(b, t) for w, (a, s, b, t) in zip(k, CUTS))

def pairings(l):
    if not l: yield []; return
    for i in range(1, len(l)):
        for r in pairings(l[1:i]+l[i+1:]): yield [(l[0], l[i])]+r

def key_match(wires, mm):
    out = []
    for a, s, b, t in CUTS:
        W = mm if a != b else 0
        for (x, i), (y, j) in wires:
            for q in range(-S-6, S+7):
                def side(c, e):
                    if a == b:
                        lo, hi = min(s, t), max(s, t)
                        return c == a and lo < e <= hi
                    return e > (s if c == a else t)
                W += side(x, i+q*P) != side(y, j+q*P)
        out.append(W)
    return tuple(out)

def main():
    X = [(j, w) for j in range(1, m+1) for w in range(P)]
    N = key_state({x: 0 for x in X})
    A = {}; states = {}
    for v in itertools.product(range(3), repeat=len(X)):
        k = key_state(dict(zip(X, v))); states[v] = k
        kept = v.count(0)
        if k not in A or kept < A[k].count(0): A[k] = v
    ends = [(a, i) for a in 'LR' for i in range(1, P+1)]
    BX = set(); tried = 0
    i00 = CUTS.index(('L', 0, 'R', 0))
    for pr in pairings(ends):
        for sh in itertools.product(range(-S, S+1), repeat=len(pr)):
            wires = [(x, (y[0], y[1]+q*P)) for (x, y), q in zip(pr, sh)]
            hasI = any(x[0] != y[0] for x, y in wires)
            if not hasI:
                cov = sum(abs(((y[1]-1)//P)-0)*0 + sum(min(x[1], y[1])+q*P <= 1 < max(x[1], y[1])+q*P
                          for q in range(-S-6, S+7)) for x, y in wires if x[0] == 'L')
                if cov % 2: continue        # essential face would be black
            for mm in (range(m+1) if hasI else [0]):
                k = key_match(wires, mm); tried += 1
                if (k[i00]-m) % 2 or glued(k): continue
                if all(p <= q for p, q in zip(k, N)): BX.add(k)
    miss = [k for k in BX if k not in A]
    print(f"n={n} m={m} S={S}: states {len(states)}, matchings tried {tried}, classes below N(m): {len(BX)}, not a minor: {len(miss)}", flush=True)
    bad = pairs = 0
    for t in BX:
        if t not in A: continue
        v = A[t]
        sub = {k for u, k in states.items() if all(p == 0 or p == q for p, q in zip(v, u))}
        for s in BX:
            r = all(p <= q for p, q in zip(s, t)); pairs += r
            bad += r != (s in sub)
    print(f"  all pairs: {pairs} rank relations, mismatches with minor relation: {bad}", flush=True)
main()
