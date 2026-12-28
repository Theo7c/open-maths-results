"""Round 2 sanity check of the rectangle-area argument (notes section 7) on the
published B_6 realizer (b6_orders_from_2307.16671v2.txt).

For several alpha it builds the partition of Lemma 7.4 with the split rule
of Lemma 7.2, and checks:
  (1) every final rectangle is monochromatic for every M_i and for inclusion;
  (2) each Lemma 7.3 step satisfies sum |R|^a <= kappa |M|^a;
  (3) total area <= kappa^d * 4^(n a) and 1-area >= 3^n 2^(n(a-1)).
It also prints the scripted best constant max_a (log2 3 - 1 - a)/log2 kappa_a.
Usage: python area_check.py b6_orders_from_2307.16671v2.txt
"""
import math, sys

def split_monotone(rows, cols, val):
    """rows, cols: lists of indices; val(r,c) in {0,1}. The submatrix must be monotone
    after sorting. Returns a list of monochromatic (rows, cols) rectangles (Lemma 7.2/7.3)."""
    if not rows or not cols:
        return []
    # order: rows by number of ones ascending (more zeros first), cols by number of ones ascending
    rs = sorted(rows, key=lambda r: sum(val(r, c) for c in cols))
    cs = sorted(cols, key=lambda c: sum(val(r, c) for r in rows))
    a, b = len(rs), len(cs)
    # verify monotone: entries non-decreasing along rows and down columns
    for i in range(a):
        for j in range(b):
            v = val(rs[i], cs[j])
            if j + 1 < b and val(rs[i], cs[j + 1]) < v: raise ValueError("not monotone")
            if i + 1 < a and val(rs[i + 1], cs[j]) < v: raise ValueError("not monotone")
    vals = {val(rs[i], cs[j]) for i in range(a) for j in range(b)}
    if len(vals) == 1:
        return [(rs, cs)]
    if a == 1:
        z = sum(1 - val(rs[0], c) for c in cs)
        return [x for x in [(rs, cs[:z]), (rs, cs[z:])] if x[1]]
    z = [b] + [sum(1 - val(r, c) for c in cs) for r in rs] + [0]  # z[i] for row i (1-based)
    if a % 2 == 0:
        a1 = a // 2; b1 = z[a1 + 1]
    else:
        c = z[(a + 1) // 2]
        a1 = (a + 1) // 2 if 2 * c >= b else (a - 1) // 2
        b1 = c
    assert z[a1 + 1] <= b1 <= z[a1] and 1 <= a1 <= a - 1
    assert (2 * a1 - a) * (2 * b1 - b) >= 0
    R1 = (rs[:a1], cs[:b1]); R2 = (rs[a1:], cs[b1:])
    for (R, want) in [(R1, 0), (R2, 1)]:
        assert all(val(r, c) == want for r in R[0] for c in R[1])
    out = [x for x in (R1, R2) if x[0] and x[1]]
    out += split_monotone(rs[:a1], cs[b1:], val)
    out += split_monotone(rs[a1:], cs[:b1], val)
    return out

def main(path):
    orders = [list(map(int, line.split())) for line in open(path) if line.strip()]
    N = len(orders[0]); n = N.bit_length() - 1; d = len(orders)
    pos = [{x: k for k, x in enumerate(o)} for o in orders]
    M = [lambda A, B, p=p: 1 if p[A] <= p[B] else 0 for p in pos]
    inc = lambda A, B: 1 if A & B == A else 0
    for alpha in (0.51, 0.52, 0.55, 0.58):
        kappa = 2 / (4 ** alpha - 2)
        part = [(list(range(N)), list(range(N)))]
        for i in range(d):
            new = []
            for (R, C) in part:
                pieces = split_monotone(R, C, M[i])
                lhs = sum((len(r) * len(c)) ** alpha for r, c in pieces)
                assert lhs <= kappa * (len(R) * len(C)) ** alpha + 1e-9, "Lemma 7.3 bound fails"
                new += pieces
            part = new
        assert sum(len(r) * len(c) for r, c in part) == N * N
        tot = one = 0.0; ones = 0
        for r, c in part:
            for i in range(d):
                assert len({M[i](x, y) for x in r for y in c}) == 1
            s = {inc(x, y) for x in r for y in c}
            assert len(s) == 1
            area = (len(r) * len(c)) ** alpha
            tot += area
            if 1 in s:
                one += area; ones += len(r) * len(c)
                assert len(r) * len(c) <= 2 ** n
        assert ones == 3 ** n
        ub = kappa ** d * 4 ** (n * alpha); lb = 3 ** n * 2 ** (n * (alpha - 1))
        print(f"alpha={alpha} rects={len(part)} 1-area={one:.1f} >= lb={lb:.1f}: {one >= lb}; "
              f"total={tot:.1f} <= ub={ub:.3g}: {tot <= ub}")
    best = max(((math.log2(3) - 1 - a) / math.log2(2 / (4 ** a - 2)), a)
               for a in [0.5 + k / 10000 for k in range(1, 850)])
    print(f"best constant c={best[0]:.5f} at alpha={best[1]:.4f}")

if __name__ == "__main__":
    main(sys.argv[1])
