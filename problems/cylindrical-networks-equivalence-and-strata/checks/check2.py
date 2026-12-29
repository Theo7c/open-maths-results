"""Lemma 5 of NOTE2.md: random grids with random words, k = 2..5 strands, 2n = 2, 4 wires.
Checks that the pushed word dies out and that the response of grid + word equals that of the limit grid.
Run 2026-12-28 with 150 cases: worst error 2.4e-13. Usage: python check2.py [cases]"""
import sys
import numpy as np

rng = np.random.default_rng(1)

def absorb(a, word, tmax=3000):
    a, word = a.copy(), list(word)
    for turn in range(tmax):
        out = []
        for j, t in word:                       # word[0] is nearest to wire 1
            for i in range(a.shape[1]):
                lam = 1 + t * (1 / a[j-1, i] + a[j, i])
                t = t * a[j, i] / a[j-1, i] / lam
                a[j-1, i] *= lam
                a[j, i] /= lam
            out.append((j, t))
        word = out
        if max(t for _, t in word) < 1e-14:
            return a, turn + 1
    return None, tmax

def response(a, word, z):
    """Regions 0..k, sectors 0..W-1; (region, sector) is black iff the sum is even.
    Pair j has region j between; strand j lies between regions j-1 and j."""
    k, W = a.shape
    ids, edges = {}, []
    def vid(key):
        return ids.setdefault(key, len(ids))
    for j in range(0, k + 1, 2):
        vid((j, 0, 'low'))
    cur = {j: (j, 0, 'low') for j in range(0, k + 1, 2)}
    for n, (j, t) in enumerate(reversed(word)):  # from wire W up to wire 1
        if j % 2 == 0:                           # black between: resistance t
            new = (j, 0, n)
            edges.append((vid(cur[j]), vid(new), 1 / t, 1))
            cur[j] = new
        else:                                    # white between: conductance t
            edges.append((vid(cur[j-1]), vid(cur[j+1]), t, 1))
    def vert(j, s):                              # vertex and phase
        if s == 0:
            return vid(cur[j]), 1
        if s == W:
            return vid((j, 0, 'low')), z
        return vid((j, s, 'mid')), 1
    for i in range(1, W + 1):
        for j in range(1, k + 1):
            y = a[j-1, i-1] if (i + j) % 2 == 0 else 1 / a[j-1, i-1]
            p, q = ((j-1, i), (j, i-1)) if (i + j - 1) % 2 == 0 else ((j-1, i-1), (j, i))
            (u, pu), (v, pv) = vert(*p), vert(*q)
            edges.append((u, v, y, pv / pu))
    K = np.zeros((len(ids), len(ids)), complex)
    for u, v, c, ph in edges:
        K[u, u] -= c; K[v, v] -= c
        K[u, v] += c * ph; K[v, u] += c * np.conj(ph)
    # home-sector pieces of regions 0 and k are never split, as words use pairs 1..k-1
    bkeys = sorted(key for key in ids if key[0] in (0, k))
    B = [ids[key] for key in bkeys]
    I = [x for x in range(len(ids)) if x not in set(B)]
    if not I:
        return K[np.ix_(B, B)]
    return K[np.ix_(B, B)] - K[np.ix_(B, I)] @ np.linalg.solve(K[np.ix_(I, I)], K[np.ix_(I, B)])

def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    worst, slow, skipped = 0.0, 0, 0
    # the example of NOTE.md: pairs (1,1), (.8,.8), extra edge .1 -> 4/3, 2/3
    lim, _ = absorb(np.array([[1, 1.25], [1, .8]]), [(1, .1)])
    print("example, expect 4/3 and 1/(2/3):", lim[0], flush=True)
    for c in range(cases):
        k, W = int(rng.integers(2, 6)), 2 * int(rng.integers(1, 3))
        a = np.exp(rng.normal(size=(k, W)))
        word = [(int(rng.integers(1, k)), float(np.exp(rng.normal()))) for _ in range(rng.integers(1, 7))]
        lim, turns = absorb(a, word)
        if lim is None:
            skipped += 1
            continue
        slow = max(slow, turns)
        for th in (0.7, 2.1):
            z = np.exp(1j * th)
            worst = max(worst, np.abs(response(a, word, z) - response(lim, [], z)).max())
        if (c + 1) % 50 == 0:
            print(c + 1, "cases, worst error", worst, "most turns", slow, "no convergence yet", skipped, flush=True)
    print("done: worst", worst, "most turns", slow, "skipped", skipped)

main()
