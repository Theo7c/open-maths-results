"""Theorem D (proof.md, section 6). Self-contained: Python 3 standard library; NumPy and SciPy are used only if installed.

Part 1: exact rational emulation of p-bit round-to-nearest-even arithmetic, every p from 20 to 140, every integer k with
        p/3 < k <= 2p/5, column- and row-oriented back substitution, against the hand trace and every stated bound,
        including solver assumption (3) of the paper with c_s = 1; then the corollary (Steps 7 and 8 fused), column order.
Part 2: the same input in the machine's own binary32/binary64 (hand-written loop, LAPACK getrs, BLAS trsv)."""
from fractions import Fraction as F

def fl(x, p):                                   # nearest p-bit float, ties to even, unbounded exponent
    if x == 0: return F(0)
    s = -1 if x < 0 else 1; x = abs(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if F(2)**e > x: e -= 1                      # now 2^e <= x < 2^(e+1)
    q = F(2)**(e+1-p); t = x/q; m = t.numerator//t.denominator; r = t-m
    if r > F(1, 2) or (r == F(1, 2) and m & 1): m += 1
    return s*m*q

def solve(U, c, p, order):                      # U upper triangular; GEPP gives L = P = I, U = A here
    n, x = len(c), list(c)
    if order == 'col':
        for j in range(n-1, -1, -1):
            x[j] = fl(x[j]/U[j][j], p)
            for i in range(j): x[i] = fl(x[i] - fl(U[i][j]*x[j], p), p)
    else:
        for i in range(n-1, -1, -1):
            for j in range(i+1, n): x[i] = fl(x[i] - fl(U[i][j]*x[j], p), p)
            x[i] = fl(x[i]/U[i][i], p)
    return x

def msm(A, u, v, b, p, order):                  # Algorithm 3, every operation rounded, Step 7 stored before Step 8
    f = lambda t: fl(t, p); n = len(b)
    def dot(a, c):
        s = F(0)
        for i in range(n): s = f(s + f(a[i]*c[i]))
        return s
    y, z = solve(A, b, p, order), solve(A, u, p, order)
    be = f(1 + dot(v, z)); th = f(dot(v, y)/be)
    d = [f(b[i] - f(u[i]*th)) for i in range(n)]
    w = solve(A, d, p, order); t1 = f(f(dot(v, w) - th)/be)
    P = [f(z[i]*t1) for i in range(n)]
    return [f(w[i] - P[i]) for i in range(n)], dict(y=y, z=z, be=be, th=th, d=d, w=w, t1=t1, p=P)

def msm_fused(A, u, v, b, p, every):            # column order; Steps 7 and 8 are one fused multiply-add
    f = lambda t: fl(t, p); n = len(b)          # every=True: all other multiply-adds are fused as well
    g = (lambda t: t) if every else f           # rounding of a product that feeds an addition
    def sv(c):
        x = list(c)
        for j in range(n-1, -1, -1):
            x[j] = f(x[j]/A[j][j])
            for i in range(j): x[i] = f(x[i] - g(A[i][j]*x[j]))
        return x
    def dot(a, c, s=F(0)):
        for i in range(n): s = f(s + g(a[i]*c[i]))
        return s
    y, z = sv(b), sv(u); be = dot(v, z, F(1)); th = f(dot(v, y)/be)
    w = sv([f(b[i] - g(u[i]*th)) for i in range(n)]); t1 = f(dot(v, w, -th)/be)
    return [f(w[i] - z[i]*t1) for i in range(n)], dict(z=z, th=th, w=w, t1=t1)

def exact(B, b):                                # exact Gauss-Jordan solve
    n = len(b); M = [list(B[i]) + [b[i]] for i in range(n)]
    for i in range(n):
        q = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[q] = M[q], M[i]
        for r in range(n):
            if r != i:
                m = M[r][i]/M[i][i]; M[r] = [s - m*t for s, t in zip(M[r], M[i])]
    return [M[i][n]/M[i][i] for i in range(n)]

def data(p, k):
    h, s = F(1, 2**k), F(2)**(k-p); dl = F(5, 8)*s
    A = [[h, F(1), F(1)], [F(0), F(1), F(1)], [F(0), F(0), h]]
    return h, s, dl, A, [F(0), dl, F(1)], [F(3), F(0), F(0)], [h, 3*dl, F(3)]

n2 = lambda t: sum(s*s for s in t)              # squared 2-norm
mul = lambda M, x: [sum(a*c for a, c in zip(row, x)) for row in M]

def kappaF2(M):
    n = len(M); inv = [exact(M, [F(int(i == j)) for i in range(n)]) for j in range(n)]
    return n2([t for r in M for t in r])*n2([t for r in inv for t in r])

def check(p, k, order):
    h, s, dl, A, u, v, b = data(p, k); K = 1/h; e = F(1, 2**p); m = s/h; U = 16*m*s; R = h*m*m; X = m*m*K
    assert all(fl(t, p) == t for t in b+u+v+[h])
    x, q = msm(A, u, v, b, p, order)
    assert q['y'] == [1, -3*K, 3*K] and q['z'] == [-m, -(K-s), K] and q['be'] == 1-3*m
    t = q['th']-3; T = -q['t1']
    assert 9*m < t < F(111, 10)*m and 9*m < T < F(137, 10)*m and 26*m*m < T-t < F(412, 10)*m*m
    assert q['d'][0] == h and q['d'][2] == -t and q['w'] == [1, t*K, -t*K]
    assert q['p'] == [m*T, T*K-U, -T*K] and x[1]+x[2] == U and x[2] == (T-t)*K
    # solver assumption (3): each residual at most 0.3 e ||A|| ||computed solution||, using ||A||_2 >= 2
    for c, sol in ((b, q['y']), (u, q['z']), (q['d'], q['w'])):
        assert n2([ci-ai for ci, ai in zip(c, mul(A, sol))]) <= (F(3, 10)*e*2)**2*n2(sol)
    B = [[A[i][j]+u[i]*v[j] for j in range(3)] for i in range(3)]
    assert exact(B, b) == [1, 0, 0]
    # 2 <= ||A||_2 (test vector (0,1,1)); ||A||_2^2 <= ||A||_1 ||A||_inf; so ||A|| + ||u|| ||v|| < 5.3, squares compared exactly
    assert n2(mul(A, [0, 1, 1])) >= 2**2*n2([0, 1, 1])
    a1, ai = max(sum(abs(A[i][j]) for i in range(3)) for j in range(3)), max(sum(map(abs, row)) for row in A)
    top = max(a1, ai); assert a1*ai <= top**2 and top < F(53, 10) and n2(u)*n2(v) < (F(53, 10)-top)**2
    r = [bi-ai for bi, ai in zip(b, mul(B, x))]
    assert r[1] < -14*R and x[2] > 26*X and n2(x) < 60**2
    kB, kA = kappaF2(B), kappaF2(A)             # Frobenius condition numbers bound the 2-norm ones from above
    assert kB < (30/h**2)**2 and kA < (F(61, 10)/h)**2
    # omega_s > R/23, with 5.3 >= ||A|| + ||u|| ||v|| and 3.2 >= ||b||: (23 ||r||)^2 > R^2 (5.3*60 + 3.2)^2
    assert n2(b) < F(32, 10)**2 and 23**2*n2(r) > R**2*(F(53, 10)*60+F(32, 10))**2
    fe2 = n2([x[0]-1, x[1], x[2]]); assert fe2 > (F(26, 30)*2**(3*k-p))**2*(e*e*kB)
    return float(fe2)**.5, float(e*e*kB)**.5

def check_fused(p, k, every):                   # corollary to Theorem D
    h, s, dl, A, u, v, b = data(p, k); K = 1/h; e = F(1, 2**p); m = s/h; R = h*m*m; X = m*m*K
    x, q = msm_fused(A, u, v, b, p, every); t = q['th']-3; T = -q['t1']
    assert q['z'] == [-m, -(K-s), K] and q['w'] == [1, t*K, -t*K]
    assert 9*m < T < F(137, 10)*m and 26*m*m < T-t < F(412, 10)*m*m
    assert x[2] == (T-t)*K and abs(x[0]-(1-m*T)) <= e
    eta = x[1]-(T*s-(T-t)*K); assert abs(eta) <= F(412, 10)*m*R
    B = [[A[i][j]+u[i]*v[j] for j in range(3)] for i in range(3)]
    r = [bi-ai for bi, ai in zip(b, mul(B, x))]
    assert r[1] == 3*dl*(1-x[0])-T*s-eta and r[1] < -F(48, 10)*R and x[2] > 26*X and n2(x) < 60**2
    # omega_s > R/67, with the bounds 5.3 and 3.2 asserted in check()
    assert 67**2*n2(r) > R**2*(F(53, 10)*60+F(32, 10))**2
    fe2 = n2([x[0]-1, x[1], x[2]]); assert fe2 > (F(26, 30)*2**(3*k-p))**2*(e*e*kappaF2(B))
    return float(fe2)**.5, float(-r[1]/R)

def native(p, k, ty, np):
    _, _, _, A, u, v, b = data(p, k)
    A_, u_, v_, b_ = (np.array([[float(c) for c in r] for r in A], dtype=ty),
                      *(np.array([float(c) for c in t], dtype=ty) for t in (u, v, b)))
    def run(sol):
        y, z = sol(b_), sol(u_); be = ty(1)+v_@z; th = (v_@y)/be; d = b_-u_*th
        w = sol(d); P = z*((v_@w-th)/be); return w-P
    def col(c):
        x = c.copy()
        for j in (2, 1, 0):
            x[j] = x[j]/A_[j, j]
            for i in range(j): x[i] = x[i]-A_[i, j]*x[j]
        return x
    out = {'column loop': run(col)}
    try:
        import scipy.linalg as sl
        lu = sl.lu_factor(A_); assert (lu[0] == A_).all() and (lu[1] == [0, 1, 2]).all()
        out['LAPACK getrs'] = run(lambda c: sl.lu_solve(lu, c))
        out['BLAS trsv'] = run(lambda c: sl.get_blas_funcs('trsv', (A_,))(A_, c))
    except ImportError:
        out['SciPy'] = 'not installed, skipped'
    return out

if __name__ == "__main__":
    N = 0
    for p in range(20, 141):
        for k in range(p//3+1, 2*p//5+1):
            for o in ('col', 'row'): check(p, k, o); N += 1
    print("exact emulation, p = 20 to 140: all", N, "cases pass")
    N = 0; low = []
    for p in range(20, 141):
        for k in range(p//3+1, 2*p//5+1):
            for every in (False, True): low.append(check_fused(p, k, every)[1]); N += 1
    print("Steps 7 and 8 fused, column order, p = 20 to 140: all", N, "cases pass (half of them with every other multiply-add fused too);",
          f"smallest |r2|/R = {min(low):.4g}")
    print(f"Steps 7 and 8 fused, p=53 k=21: relative forward error {check_fused(53, 21, False)[0]:.4g}")
    fe, ek = check(20, 8, 'col'); print(f"p=20 k=8: eps*kappa_F(B) = {ek:.3g} (not small: B is well conditioned only for large p)")
    try: import numpy as np
    except ImportError: np = None; print("NumPy not installed: native part skipped")
    for p, k, name in ((24, 9, 'float32'), (53, 18, 'float64'), (53, 20, 'float64'), (53, 21, 'float64')):
        fe, ek = check(p, k, 'col'); print(f"p={p} k={k}: relative forward error {fe:.4g}, eps*kappa_F(B) {ek:.3g}, ratio {fe/ek:.4g}")
        if np:
            for n, x in native(p, k, getattr(np, name), np).items(): print("   ", n, x)
