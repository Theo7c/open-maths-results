"""Small sanity checks for proof.md, Part I, Part A (sympy). Not a proof."""
from sympy import symbols, groebner, factor_list, expand
a,b,s,t,x,y,z = symbols('a b s t x y z')
one = lambda gens: groebner(gens, a,b,s,t,x,y,z, order='grevlex').exprs == [1]
res = []
# u of degree 0, 1, 2 (bad: in (s,t)); T' = T0[x,y]/(xy-u), N(T') = (s,t,x), P(T') = (a,b,y)
for u in (a*s+b*t, a**2*s+b**2*t, a**3*s+b**3*t+a*b*(a*s-b*t)):
    irr = len(factor_list(u)[1]) == 1 and factor_list(u)[1][0][1] == 1
    # inverting u in T0 kills N(T0): 1 in (s,t)T0[1/u]  (flat overring exists before the step)
    before = one([s, t, u*z-1])
    # after the step, inverting y, a, b, a+b together does NOT kill N(T')
    after_pos = one([s, t, x, x*y-u, y*a*b*(a+b)*z-1])
    # and inverting x, s, t does not kill P(T')
    after_neg = one([a, b, y, x*y-u, x*s*t*z-1])
    # control: inverting x as well (both signs) does kill N(T')
    control = one([s, t, x, x*y-u, x*y*z-1])
    res.append((irr, before, after_pos, after_neg, control))
    print(u, res[-1])
assert all(r == (True, True, False, False, True) for r in res)
# exponents used in Case 1: deg(nu^{pe} h^{pq-1}) = -e, with exponents >= 0
assert all(-q*p*e + (p*q-1)*e == -e and p*q-1 >= 0
           for p in range(1,7) for q in range(1,7) for e in range(1,7))
print("all checks passed")
