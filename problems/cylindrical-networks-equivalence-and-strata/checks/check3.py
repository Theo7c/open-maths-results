# Lemma 15 (NOTE3): word x1 x2 on a 3-loop grid; limit has alpha_1, alpha_2 < 1 (three different radii).
# Usage: python check3.py CASES   (plain floating point, one process, a few seconds)
import random, sys
def run(rng, wires):
    a = [[2 ** rng.uniform(-3, 3) for _ in range(3)] for _ in range(wires)]
    t = [2 ** rng.uniform(-3, 3) for _ in range(2)]
    for turn in range(200000):
        for j in range(2):
            for w in a:
                lam = 1 + t[j] * (1 / w[j] + w[j + 1])
                t[j] *= w[j + 1] / w[j] / lam
                w[j] *= lam
                w[j + 1] /= lam
        if max(t) < 1e-15: break
    al = [1.0, 1.0]
    for w in a:
        for j in range(2): al[j] *= w[j + 1] / w[j]
    return al, turn + 1, max(t)
rng = random.Random(1)
worst, turns, left = 0, 0, 0
for c in range(int(sys.argv[1])):
    al, n, r = run(rng, rng.choice([2, 4]))
    assert max(al) < 1, (c, al)
    worst, turns, left = max(worst, *al), max(turns, n), max(left, r)
print("cases", sys.argv[1], "largest alpha", worst, "most turns", turns, "largest t left", left)
