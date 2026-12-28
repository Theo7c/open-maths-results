"""Exact check of the example answering arXiv:2008.01222 Question 1.9.
f = -8/21 (9x^3 - 126x^2 + 581x - 896). Checks: f irreducible over Q; f(f(x)) factors over Q into
three pairwise distinct irreducible cubics whose product (times the leading constant) is exactly f(f(x)).
Run: timeout 60 python verify_example.py"""
from sympy import symbols, Rational, factor_list, expand, degree, Mul, Poly
x = symbols('x')
f = Rational(-8, 21) * (9*x**3 - 126*x**2 + 581*x - 896)
c, fs = factor_list(f)
assert len(fs) == 1 and fs[0][1] == 1 and degree(fs[0][0], x) == 3, fs
assert Poly(fs[0][0], x).is_irreducible
ff = expand(f.subs(x, f))
c2, gs = factor_list(ff)
assert [degree(g, x) for g, e in gs] == [3, 3, 3] and all(e == 1 for g, e in gs)
assert all(Poly(g, x).is_irreducible for g, e in gs)
assert len({expand(g) for g, e in gs}) == 3
assert expand(c2 * Mul(*[g for g, e in gs]) - ff) == 0
print("OK: f irreducible; f(f(x)) =", c2, "*", " * ".join(f"({g})" for g, e in gs))
