"""Independent check (no sympy) of the Question 1.9 example. Pure Fraction / integer arithmetic.
1. f(f(x)) computed by Horner composition equals 64/21609 * product of the three cubics.
2. Each cubic (and 9x^3-126x^2+581x-896) has no rational root (rational root test, all divisors) -> irreducible.
3. The three cubics are pairwise non-proportional.
4. Hand-proof identities in Q(t), 9t^3 - 7t - 14 = 0, by reduction mod the minimal polynomial.
Run: timeout 60 python verify_independent.py"""
from fractions import Fraction as F
from itertools import product

def mul(a, b):  # coefficient lists, index = degree
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def add(a, b):
    n = max(len(a), len(b)); a = a + [F(0)] * (n - len(a)); b = b + [F(0)] * (n - len(b))
    return [x + y for x, y in zip(a, b)]
def scal(c, a): return [c * x for x in a]
def compose(f, g):  # f(g(x)), Horner
    r = [f[-1]]
    for c in reversed(f[:-1]):
        r = add(mul(r, g), [c])
    return r
def trim(a):
    while len(a) > 1 and a[-1] == 0: a = a[:-1]
    return a
def divisors(n):
    n = abs(n); return [d for d in range(1, n + 1) if n % d == 0]
def has_rational_root(p):  # integer coefficients, p[0] != 0
    for num, den in product(divisors(p[0]), divisors(p[-1])):
        for s in (1, -1):
            r = F(s * num, den)
            if sum(c * r**i for i, c in enumerate(p)) == 0: return True
    return False

P = [-896, 581, -126, 9]
f = scal(F(-8, 21), [F(c) for c in P])
ff = trim(compose(f, f))
q1, q2, q3 = [-1456, 903, -182, 12], [-3633, 2345, -504, 36], [-8351, 5901, -1386, 108]
prod3 = scal(F(64, 21609), mul(mul([F(c) for c in q1], [F(c) for c in q2]), [F(c) for c in q3]))
assert len(ff) == 10 and ff == trim(prod3), "f(f) != 64/21609 q1 q2 q3"
for p in (P, q1, q2, q3):
    assert not has_rational_root(p), p
qs = (q1, q2, q3)
for i in range(3):
    for j in range(i + 1, 3):
        a, b = qs[i], qs[j]
        assert any(a[k] * b[3] != b[k] * a[3] for k in range(4)), "proportional"
# Q(t) arithmetic: elements = [c0,c1,c2], t^3 = (7t+14)/9
def red(a):
    a = a[:] + [F(0)] * max(0, 3 - len(a))
    for d in range(len(a) - 1, 2, -1):
        c = a[d]; a[d] = F(0)
        a[d - 2] += c * F(7, 9); a[d - 3] += c * F(14, 9)
    return a[:3]
def kmul(a, b): return red(mul(a, b))
# Eisenstein: 9t^3-7t-14 at p=7: 7 | 7, 14; 7 !| 9; 49 !| 14
assert 7 % 7 == 0 and 14 % 7 == 0 and 9 % 7 != 0 and 14 % 49 != 0
h, u, n, m, lam = F(14, 3), F(1, 2), F(7, 9), F(14, 9), F(-24, 7)
# f = lam((x-h)^3 - n(x-h) - m)
fh = scal(lam, add(compose([-m, -n, F(0), F(1)], [-h, F(1)]), [F(0)]))
assert trim(fh) == trim(f)
assert lam * n * (u**3 - u) == 1 and h == lam * m * (u**3 - 1)
t = [F(0), F(1), F(0)]
def keval(poly, z):
    r = [poly[-1], F(0), F(0)]
    for c in reversed(poly[:-1]):
        r = add(kmul(r, z), [c, F(0), F(0)])
    return red(r)
alpha = [h, F(1), F(0)]
assert keval(f, [F(0)] * 3) != [F(0)] * 3
assert keval(f, alpha) == [0, 0, 0], "alpha not a root"
y1 = [h, u, F(0)]  # h + t/2
assert keval(f, y1) == alpha, "f(h+t/2) != alpha"
s = [F(-14, 9) * F(3, 4), F(3, 4), F(3, 4)]  # 3/4 (t^2 + t - 14/9)
assert kmul(s, s) == [F(28, 9), F(0), F(-3, 4)], "square identity"
# other two roots: h + (-u t +- s)/2
y2 = add([h, F(0), F(0)], scal(F(1, 2), add(scal(-u, t), s)))
y3 = add([h, F(0), F(0)], scal(F(1, 2), add(scal(-u, t), scal(-1, s))))
assert keval(f, y2) == alpha and keval(f, y3) == alpha
assert len({tuple(y1), tuple(y2), tuple(y3)}) == 3
for y in (y1, y2, y3): assert y[1] != 0 or y[2] != 0  # not rational
print("OK independent: f(f) = 64/21609 q1 q2 q3; all four cubics have no rational root;")
print("   hand-proof identities hold; roots over alpha:", [list(map(str, y)) for y in (y1, y2, y3)])
