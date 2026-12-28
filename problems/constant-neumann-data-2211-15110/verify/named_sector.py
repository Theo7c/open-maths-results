"""Rigorous two-sided bounds for F(mu_2) on the sector of angle 1.19 rad. Needs python-flint (Arb).
See ../proof.md, section 5."""
from flint import arb, fmpq, ctx
if not __debug__: raise SystemExit('run without -O: the checks are assert statements')
ctx.prec = 300
def q(p, r=1): return arb(fmpq(p, r))
pi = arb.pi(); a = q(119, 100); nu = pi/a; S = (a/2).sin(); A = a/2; P = 2+a
J = lambda n, x: x.bessel_j(n)
dJ = lambda n, x: J(n-1, x) - n*J(n, x)/x
def up(x): return x.abs_upper()
# j_{1,1} by sign change
jl, jh = q(383170597, 10**8), q(383170598, 10**8)
assert J(q(1), jl) > 0 and J(q(1), jh) < 0
j = jl.union(jh); m = j*j
# s = j'_{nu,1} by sign change (j'_{nu,2} > j_{nu,1} > j_{1,1} > shi, see text)
lo, hi = 3.5, 3.83
for _ in range(45):
    mid = (lo+hi)/2
    if dJ(nu, arb(mid)) > 0: lo = mid
    else: hi = mid
slo, shi = arb(lo) - q(1, 10**10), arb(hi) + q(1, 10**10)
assert dJ(nu, slo) > 0 and dJ(nu, shi) < 0 and shi < jl
def bounds(s, NM=3, KK=26):
    """[lower, upper] for F(s^2)"""
    c = s*s; h = [{1: 1/S}]
    for k in range(1, KK):
        n = 2*k+1; g = {i: -c*x/(n*n-i*i) for i, x in h[-1].items()}
        g[n] = -sum((x*i*(i*a/2).sin() for i, x in g.items()), arb(0))/(n*(n*a/2).sin()); h.append(g)
    H = sum((up(x) for x in h[-1].values()), arb(0)); rho = c*H     # |Lap v + c v| <= rho pointwise
    om = [2*nu*k for k in range(NM)]
    fr = [q(i) for i in range(2*KK)] + om                          # frequencies of cos on the arc
    V = [arb(0)]*len(fr); E = [arb(0)]*len(fr); E[0] = arb(1)
    side = arb(0); supv = arb(0)
    for k, g in enumerate(h):
        for i, x in g.items():
            V[i] += x; E[i] += (2*k+1)*x; side += 2*x*(i*a/2).cos()/(2*k+2); supv += up(x)
    def ip(i, l):
        p, r = fr[i], fr[l]
        if (i == 0 or i == 2*KK) and (l == 0 or l == 2*KK): return a
        sm = ((p+r)*a/2).sin()/(p+r)
        return a/2 + sm if i == l else ((p-r)*a/2).sin()/(p-r) + sm
    G = [[ip(i, l) for l in range(len(fr))] for i in range(len(fr))]
    dot = lambda X, Y: sum((x*y*G[i][l] for i, x in enumerate(X) for l, y in enumerate(Y)), arb(0))
    one = [arb(0)]*len(fr); one[0] = arb(1)
    for k in range(NM):
        z = 2*KK+k; w = om[k]; e = [arb(0)]*len(fr); e[z] = arb(1)
        pr = dot(E, e)/G[z][z]
        dj = s*(dJ(w, s) if k else -J(q(1), s))
        al = arb((-pr/dj).mid())                                    # any number is allowed here
        E[z] += al*dj; V[z] += al*J(w, s); supv += up(al)            # |J_w| <= 1, DLMF 10.14.1
        t = arb(0)                                                  # int_0^1 J_w(s r) dr
        for i in range(60): t += (-1)**i*(s/2)**(2*i+w)/(arb(i+1).gamma()*(i+1+w).gamma()*(2*i+1+w))
        tail = up(2*(s/2)**(120+w)/(arb(61).gamma()*(61+w).gamma()*(121+w)))
        side += 2*al*(w*a/2).cos()*(t + tail.union(-tail))
    iv = side + dot(V, one); ive = dot(V, E); e2 = up(dot(E, E)); e1 = dot(E, one)
    d = 1/(1+S); r = S/(1+S); R = (((a/2).cos()-d)**2 + S*S).sqrt(); R = R.max(d)
    K = (2/m + 2*R/j)/r/(1-c/m)
    err = up(rho*supv*A); l1 = up(e1) + up(rho*A)
    Lam = (K*e2).sqrt() + rho*A.sqrt()/(m-c).sqrt()
    base = iv + ive
    low = c*(base - err - up(Lam)**2); high = c*(base + err) + l1**2/A
    return low, high, e2, K, rho
L = bounds(shi); U = bounds(slo)
sb = slo.union(shi)                                                 # encloses the true root
print('s =', sb.str(12), ' j11^2 =', m.str(10), ' mu_2 = s^2 =', (sb*sb).str(12))
print('int eps^2 =', L[2].str(5), ' K =', L[3].str(6), ' residual <=', L[4].str(3))
print('F(mu_2) >=', L[0].str(10), '   F(mu_2) <=', U[1].str(10), '   P^2/(2A) =', (P*P/(2*A)).str(10))
assert L[0] > 0 and U[1] < P*P/(2*A) and L[0] > q(494, 100) and U[1] < q(516, 100)
print('CERTIFIED: kappa_1 = mu_2 and 4.94 < F(mu_2) < 5.16 < 8 < P^2/(2A)')
