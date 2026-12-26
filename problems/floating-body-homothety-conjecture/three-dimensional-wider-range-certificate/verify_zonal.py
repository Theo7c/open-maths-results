"""Exact verifier for the zonal test (Z) of zonal-certificate-20261226.md, section 2.
Input: certs/*.json = {l0,l1,Dm:[num,den], R:[[num,den],...], NZ, M, omega:[ints], a:int}   (weights from any source)
All decisions use Python integers / Fractions and int64 numpy arrays with explicit range checks. No floats.
usage: python verify_zonal.py certs/a.json [more files]"""
import sys, json
from fractions import Fraction as F
from math import isqrt, factorial
import numpy as np
if not __debug__: raise SystemExit("assertions must be active")
S = 1 << 20                       # unit of coordinates
NPHI = 2048                       # angle unit pi/NPHI
fl = lambda q: q.numerator // q.denominator
ce = lambda q: -((-q.numerator) // q.denominator)
def cos_upper(k):                 # integer >= S*cos(pi*k/NPHI): Taylor sum ending in a positive term, x rounded down
    x2 = (F(314159265358979, 10**14) * k / NPHI) ** 2
    return ce(S * sum((-1) ** m * x2 ** m / factorial(2 * m) for m in range(13)))
COS = np.array([cos_upper(k) for k in range(NPHI + 1)], np.int64)
COS = np.minimum.accumulate(COS)  # stays an upper bound, since cos decreases
def edges(n):                     # z-cell edges (exact) and sqrt(1-z^2) rounded down / up
    assert S % n == 0
    z = [S // n * i for i in range(n + 1)]
    lo = [isqrt(S * S - v * v) for v in z]
    hi = [q + (q * q < S * S - v * v) for q, v in zip(lo, z)]
    return [np.array(v, np.int64) for v in (z, lo, hi)]
def counts(s, NZ, M):
    """int array c[i,j] with  sum over both signs of arccos(clip((s -/+ z z')/(q q')))  <=  pi*c[i,j]/NPHI
    for every z in cell i of NZ, z' in cell j of M; q=sqrt(1-z^2). s = integer/S, a lower bound of lambda/r."""
    z, zl, zh = edges(NZ); x, xl, xh = edges(M); tot = np.zeros((NZ, M), np.int64)
    qhi = zh[:-1, None] * xh[None, :-1]; qlo = zl[1:, None] * xl[None, 1:]          # unit S^2
    for big in (z[1:, None] * x[None, 1:], -(z[:-1, None] * x[None, :-1])):          # max of +zz', of -zz'
        n = s * S - big                                                               # |n| <= 2 S^2 = 2^41
        assert abs(n).max() < 1 << 42
        c = np.where(n >= 0, n * S // qhi, np.where(qlo > 0, n * S // np.maximum(qlo, 1), -S))  # <= S*(true ratio)
        # least k with COS[k] <= c  (then arccos <= pi k/NPHI); if c < -S.. none: k = NPHI
        k = np.searchsorted(-COS, -np.clip(c, -2 * S, 2 * S), side="left")
        tot += np.minimum(k, NPHI)
    return tot
def rows(l0, l1, R, NZ, M):
    """For shells [R[l],R[l+1]] and z-cells i, coefficients of the upper bound of the integrand f (note, (3)):
    f <= sum_j omega(cell j)*Cnt[l][i,j]*tq[l] + a*A[l][i] - H[l][i] - omega(z)*B[l]"""
    out = []
    for r0, r1 in zip(R, R[1:]):
        Cnt = counts(fl(S * l0 / r1), NZ, M); tq = r1 * r1 / (2 * NPHI * M)
        A = []; H = []
        for i in range(NZ):
            P2 = (3 * F(i + 1, NZ) ** 2 - 1) / 2
            A.append(P2 * (r1 if P2 > 0 else r0) ** 4)
            H.append(r0 * r0 / 2 if r0 * F(i, NZ) >= l1 else F(0))
        B = min(max(F(0), l * (1 - (l * r1) ** 2)) for l in (l0, l1)) / 4
        out.append((Cnt, tq, A, H, B))
    return out
def verify(d):
    l0, l1, Dm = [F(*d[k]) for k in ("l0", "l1", "Dm")]; R = [F(*r) for r in d["R"]]; NZ, M, om, a = d["NZ"], d["M"], d["omega"], d["a"]
    K = len(om); assert 0 < l0 <= l1 < 1 and R[0] == 1 and R[-1] >= Dm > 1 and all(x < y for x, y in zip(R, R[1:]))
    assert NZ % K == 0 and M % K == 0 and all(type(v) is int and 0 <= v < 1 << 26 for v in om) and type(a) is int and a >= 0
    mean = F(sum(om), K)                             # divide omega and a by this: total mass 1
    omM = np.repeat(np.array(om, np.int64), M // K); cum = [F(0)] * NZ; worst = None
    for l, (Cnt, tq, A, H, B) in enumerate(rows(l0, l1, R, NZ, M)):
        assert int(Cnt.max()) * M * max(om) < 1 << 62
        T = Cnt @ omM
        for i in range(NZ):
            f = (int(T[i]) * tq + a * A[i] - om[i * K // NZ] * B) / mean - H[i]
            cum[i] += (R[l + 1] - R[l]) * f
            if F(i, NZ) * R[l] < 1:                  # otherwise |y.u0| <= 1 excludes the shell
                m = -cum[i] / (R[l + 1] - 1)         # minus the average of the bound over [1,R_{l+1}]
                if worst is None or m < worst[0]: worst = (m, i, l)
    return worst                                     # test passes iff worst[0] > 0
if __name__ == "__main__":
    for f in sys.argv[1:]:
        d = json.load(open(f)); w = verify(d)
        print("PASS" if w[0] > 0 else "FAIL", "lam [%d/%d, %d/%d]" % (*d["l0"], *d["l1"]), "Dm %d/%d" % tuple(d["Dm"]), "margin %.5f" % float(w[0]), "at z-cell", w[1], "shell", w[2], flush=True)
