"""COMPUTED evidence only; no theorem depends on this. Python 3 standard library, next to verify_theorem_d.py.
A = [[h,a,fl(ad)],[0,1,d],[0,0,h]], u = e3, v = e1, h = 2^-floor(2p/5), a, d and the target solution random in [1/2, 2],
60 samples per p. 'stored': Algorithm 3 as in Theorem D. 'fused': every multiply-add fused, Steps 7-8 included."""
import random
from statistics import median
from verify_theorem_d import F, fl, msm, exact, kappaF2, n2

def msm_fused(A, u, v, b, p):
    f = lambda t: fl(t, p)
    def sv(c):
        x = list(c)
        for j in (2, 1, 0):
            x[j] = f(x[j]/A[j][j])
            for i in range(j): x[i] = f(x[i]-A[i][j]*x[j])
        return x
    dot = lambda a, w, s=F(0): f(s+a[0]*w[0])   # v = e1
    y, z = sv(b), sv(u); be = dot(v, z, F(1)); th = f(dot(v, y)/be)
    d = [f(b[i]-u[i]*th) for i in range(3)]; w = sv(d); t1 = f(dot(v, w, -th)/be)
    return [f(w[i]-z[i]*t1) for i in range(3)]

random.seed(1)
for p in (30, 53, 80, 113, 200):
    h = F(1, 2**(2*p//5)); rows = []
    for _ in range(60):
        g = lambda: fl(F(random.uniform(.5, 2))+F(random.getrandbits(200), 2**201), p)
        a, d = g(), g(); A = [[h, a, fl(a*d, p)], [F(0), F(1), d], [F(0), F(0), h]]
        u, v, t = [F(0), F(0), F(1)], [F(1), F(0), F(0)], [g(), g(), g()]
        B = [[A[i][j]+u[i]*v[j] for j in range(3)] for i in range(3)]
        b = [fl(sum(B[i][j]*t[j] for j in range(3)), p) for i in range(3)]
        xs = exact(B, b); ek = float(kappaF2(B))**.5*2.0**-p
        fe = lambda x: (float(n2([s-q for s, q in zip(x, xs)]))/float(n2(xs)))**.5/ek
        rows.append((ek, fe(msm(A, u, v, b, p, 'col')[0]), fe(msm(A, u, v, b, p, 'row')[0]), fe(msm_fused(A, u, v, b, p))))
    m = [median(c) for c in zip(*rows)]
    print(f"p={p}: median eps*kappa_F {m[0]:.2g}; median (relative error)/(eps*kappa_F): column {m[1]:.3g}, row {m[2]:.3g}, column fused {m[3]:.3g}", flush=True)
