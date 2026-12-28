#!/usr/bin/env python3
"""Checks for ../disproof.md. Standard library only; floating
point (Decimal for the Ritz part), NOT certified. Tries to break each step."""
import math, random
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as Fr
getcontext().prec = 60
random.seed(20261228); pi = math.pi

def J(n, x):
    t = (x/2)**n/math.factorial(n); s = t; k = 1
    while abs(t) > 1e-18*abs(s): t *= -(x*x/4)/(k*(k+n)); s += t; k += 1
    return s
def I(n, x):
    t = (x/2)**n/math.factorial(n); s = t; k = 1
    while t > 1e-18*s: t *= (x*x/4)/(k*(k+n)); s += t; k += 1
    return s
def bis(f, a, b):
    fa = f(a)
    for _ in range(200):
        m = (a+b)/2
        if (f(m) > 0) == (fa > 0): a = m
        else: b = m
    return (a+b)/2
j01 = bis(lambda x: J(0, x), 2, 3)
def D(al):
    b = al/(2*pi)
    if al > 0: return pi*bis(lambda m: m*J(1, m)-b*J(0, m), 1e-9, j01)**2
    return -pi*bis(lambda k: k*I(1, k)+b*I(0, k), 1e-9, 5+3*abs(b))**2

# 1. threshold
jp = bis(lambda m: J(0, m)-J(1, m)/m, 1, 2.3)
astar = 2*pi*jp**2
print("j'_11 =", jp, " alpha* =", astar, " D(alpha*)-alpha*/2 =", D(astar)-astar/2)
xs = [j01*i/400 for i in range(1, 400)]; q = [x*J(0, x)/J(1, x) for x in xs]
assert all(u > v for u, v in zip(q, q[1:])); print("mu J0/J1 decreasing on grid: ok")

# 2. exact Ritz values on T_h (trial space 1,x,..,x^(n-1)), upper bounds up to rounding
def ritz(al, h, n=14):
    h = Dc(h); al = Dc(al); s = (1+h*h).sqrt(); be = al/(2*s+2*h)
    K = [[(Dc(2)*h*i*k/Dc(i+k) if i and k else Dc(0)) + be*(2*s/Dc(i+k+1)+2*h) for k in range(n)] for i in range(n)]
    M = [[2*h/Dc(i+k+2) for k in range(n)] for i in range(n)]
    C = [[Dc(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            t = M[i][j]-sum(C[i][k]*C[j][k] for k in range(j))
            C[i][j] = t.sqrt() if i == j else t/C[j][j]
    def negs(lam):                      # inertia of K - lam M by LDL^T
        B = [[K[i][j]-lam*M[i][j] for j in range(n)] for i in range(n)]; c = 0
        for p in range(n):
            if B[p][p] < 0: c += 1
            for i in range(p+1, n):
                f = B[i][p]/B[p][p]
                for j in range(p+1, n): B[i][j] -= f*B[p][j]
        return c
    hi = al/h; hi += abs(hi)*Dc('1e-6'); lo = -Dc(1) if al > 0 else hi*2
    while negs(lo): lo *= 2
    for _ in range(70):
        m = (lo+hi)/2
        if negs(m): hi = m
        else: lo = m
    return float(hi*h)
def explicit(al, h):
    s = math.sqrt(1+h*h); be = al/(2*s+2*h)
    if al < 0: return -(al*al/(6*h))*(s/(s+h))**2
    d = min(1, h**(1/3)); return (3*h*(2-d)/(2*d*d)+be*s+3*be*h/d)/(1-d/4)
print("alpha  h  explicit bound  Ritz  disc")
for al, h in ((-20, None), (-5, None), (-1, None), (-.1, None), (.04, 1e-6), (1, 1e-2), (5, 1e-3), (10, 1e-3), (15, 1e-4), (19, 1e-5), (21, 1e-8)):
    if h is None: h = abs(al)/(12+4*abs(al))
    e, d = explicit(al, h), D(al); r = ritz(al, h) if h >= 1e-3 else None
    print(al, "%.3g" % h, "%.5f" % e, r and "%.5f" % r, "%.5f" % d, "beats disc" if e < d else "explicit bound NOT enough")
    if r is not None: assert r <= e+1e-9
    if al < 0: assert e < d and d >= al-al*al/(4*pi)-1e-9
for i in range(4000):                    # one explicit triangle for each alpha<0
    a = 10**random.uniform(-4, 5); h = a/(12+4*a)
    assert h*(1+h) <= a/6 and a*a/(6*h*(1+h)**2) > a+a*a/(4*pi)
print("negative alpha rule h=a/(12+4a): ok")

# 3. trial integrals, exact polynomial integration
def integ(c, a, b): return sum(Fr(x)*(Fr(b)**(i+1)-Fr(a)**(i+1))/(i+1) for i, x in enumerate(c))
def mul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i+j] += x*y
    return r
for d in (Fr(1, 3), Fr(2, 7), Fr(1)):
    u = [Fr(1), -1/d]; u2 = mul(u, u)
    assert integ(u2, 0, d) == d/3 and 2*integ(mul([Fr(0), Fr(1)], u2), 0, d) == d*d/6
    v = [1-1/d, 1/d]; v2 = mul(v, v)
    assert 2*integ(mul([Fr(0), Fr(1)], v2), 1-d, 1) == Fr(2, 3)*d*(1-d/4)
print("trial integrals exact: ok")

# 4. small-alpha theorem: random convex polygons, incl. very thin ones
def hull(P):
    P = sorted(set(P)); f = lambda S: [S]
    def half(P):
        H = []
        for p in P:
            while len(H) > 1 and (H[-1][0]-H[-2][0])*(p[1]-H[-2][1])-(H[-1][1]-H[-2][1])*(p[0]-H[-2][0]) <= 0: H.pop()
            H.append(p)
        return H[:-1]
    return half(P)+half(P[::-1])
worst = 0; worstth = 0; n = 0
for it in range(40000):
    e = 10**random.uniform(-5, 0); k = random.choice((3, 3, 3, 4, 5, 8, 30))
    if k == 30: P = [(math.cos(t), e*math.sin(t)) for t in (random.uniform(0, 2*pi) for _ in range(30))]
    elif random.random() < .3: P = [(random.uniform(0, 1e-3), -e*random.random()), (random.uniform(0, 1e-3), e*random.random()), (1, 0)]
    else: P = [(random.random(), e*random.random()) for _ in range(k)]
    P = hull(P)
    if len(P) < 3: continue
    l, a, b = max((math.dist(a, b), a, b) for a in P for b in P)
    cx, cy = (b[0]-a[0])/l, (b[1]-a[1])/l
    P = [((x-a[0])*cx+(y-a[1])*cy, -(x-a[0])*cy+(y-a[1])*cx) for x, y in P]; m = len(P)
    A = abs(sum(P[i][0]*P[(i+1) % m][1]-P[i][1]*P[(i+1) % m][0] for i in range(m)))/2
    L = sum(math.dist(P[i], P[(i+1) % m]) for i in range(m))
    def H(x):
        ys = []
        for i in range(m):
            (x1, y1), (x2, y2) = P[i], P[(i+1) % m]
            if min(x1, x2) <= x <= max(x1, x2) and x1 != x2: ys.append(y1+(y2-y1)*(x-x1)/(x2-x1))
        return max(ys)-min(ys) if ys else 0
    w = max(H(x) for x, _ in P)
    if A < 1e-9*l*l: continue
    Pp, om, aa = L/(2*l), w/l, A/(w*l); n += 1
    assert .5-1e-6 <= aa <= 1+1e-6 and 1-1e-9 <= Pp <= min(pi/2, 1+2*om)+1e-9 and om <= 1+1e-9
    al = 1/25; be = al/L; qq = 1/(1+be*w/2); de = Pp-2*aa*qq
    if de > 0:
        th = de/(2*qq*.8*(8/9-aa)); C = 1+40*aa/(8/9-aa)
        worstth = max(worstth, th); worst = max(worst, al*de*C/(pi**2*Pp*aa*om))
print("polygons", n, " max theta =", round(worstth, 4), " max cost/energy ratio =", round(worst, 4), "(both must be < 1)")
assert worst < 1 and worstth < 1
gw = max((min(1+2*o, pi/2)-2*a*(1/(1+.01*o)))*(1/a+40/(8/9-a))/(25*pi**2*o)
         for o in (i/500 for i in range(1, 501)) for a in (.5+j/1000 for j in range(300))
         if min(1+2*o, pi/2)-2*a/(1+.01*o) > 0)
print("scalar grid worst ratio", round(gw, 4)); assert gw < 1

# 5. slice inequality: k tan(kR)=2b' form against the claimed lower bound
for _ in range(20000):
    R = 10**random.uniform(-3, 1); b = 10**random.uniform(-3, 2)   # (1/2)u'^2 + b u(0)^2 on (0,R)
    z = bis(lambda z: z*math.sin(z)-2*b*R*math.cos(z), 1e-12, pi/2)
    assert .5*(z/R)**2 >= b/(R*(1+b*R))*(1-1e-9)
print("slice bound: ok")

# 6. formal second variation at the disc: factor vanishes for n=1, positive for n>=2
for i in range(1, 60):
    m = j01*i/60; b = m*J(1, m)/J(0, m); S = m*m+b*b-b
    fac = lambda n: S*(b*(1+m*(J(n-1, m)-J(n+1, m))/2/J(n, m))-m*m)/(m*(J(n-1, m)-J(n+1, m))/2/J(n, m)+b)
    assert abs(fac(1)) < 1e-9*(1+b**3) and all(fac(n) > 0 for n in range(2, 12))
print("second variation signs: ok")
# 7. square, exact: F = 2k^2, k tan(k/2)=alpha/4
for al in (.04, 1, 5): 
    k = bis(lambda k: k*math.sin(k/2)-al/4*math.cos(k/2), 1e-9, pi); print("square", al, round(2*k*k, 6), "disc", round(D(al), 6), "alpha/2", al/2)
