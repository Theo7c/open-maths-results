"""Lemma 19 of NOTE4.md: grid of k loops, 2n wires, word x_1 x_2 ... x_{k-1}.
Checks (i) limit alpha_j < 1 for all j, (ii) recursion (3) for the strengths, turn by turn.
Usage: python check4.py CASES   (standard library only, floating point)"""
import math, random, sys
random.seed(4)
cases = int(sys.argv[1]) if len(sys.argv) > 1 else 100
worst_alpha, worst_rec, unfinished = 0.0, 0.0, 0
for case in range(cases):
    k = 2 + case % 5
    w = random.choice([2, 4])
    a = [[math.exp(random.uniform(-1, 1)) for _ in range(w)] for _ in range(k)]  # a[j][i]
    t = [math.exp(random.uniform(-1.5, 1.5)) for _ in range(k - 1)]
    hist, logT = [t[:]], []
    for turn in range(4000):
        row = []
        for j in range(k - 1):
            s = 0.0
            for i in range(w):
                x, y = a[j][i], a[j + 1][i]
                lam = 1 + t[j] * (1 / x + y)
                t[j] *= (y / x) / lam
                a[j][i], a[j + 1][i] = x * lam, y / lam
                s += math.log(lam)
            row.append(s)
        logT.append(row); hist.append(t[:])
        if max(t) < 1e-15:
            break
    else:
        unfinished += 1
        continue
    alpha = [math.prod(a[j + 1][i] / a[j][i] for i in range(w)) for j in range(k - 1)]
    worst_alpha = max(worst_alpha, max(alpha))
    n = len(logT)
    u = [[0.0] * (k + 1) for _ in range(n + 1)]   # u[s][j], j = 0..k, u^0 = u^k = 0
    for s in range(n - 1, -1, -1):
        for j in range(1, k):
            u[s][j] = u[s + 1][j] + logT[s][j - 1]
    for s in range(min(n, 30)):
        for j in range(1, k):
            lhs = math.log(hist[s + 1][j - 1] / hist[s][j - 1])
            rhs = math.log(alpha[j - 1]) + u[s][j] + u[s + 1][j] - u[s + 1][j - 1] - u[s][j + 1]
            worst_rec = max(worst_rec, abs(lhs - rhs))
print("cases", cases, "unfinished", unfinished, "largest alpha", worst_alpha, "worst recursion error", worst_rec)
