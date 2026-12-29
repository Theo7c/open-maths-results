#!/usr/bin/env python3
"""Independent check of part II (compact region) of trapezoid_theorem.md.

  python indep_compact_check.py run       whole box; exit 0 only if every cell is certified
  python indep_compact_check.py selftest  a few cells and negative controls (seconds)

CLAIM. Q = [0,1]x[0,4]x[.092,2.7] in (g,al,be). For every point of Q outside
A = {g<=1/50, al<=1/50, 49/50<=be<=51/50} and B = {g<=2/11, al<=1/5, 1+al^2>=be(2-g)}:
mu_3 p^2 < 9 pi^2 (strict) for the trapezoid with bases [-1,1]x{0} and
[d-(1-g), d+(1-g)]x{h}, h = 1/be, d = al h, p = half perimeter
  = 2-g + (|(h,d+g)| + |(h,d-g)|)/2.

METHOD (written from the definitions).
1. Map. x = X + al y, y = (1+T)/(2 be), T in (-1,1): the domain becomes
   |X| < w = 1-g(1+T)/2, with constant Jacobian. u_x = u_X, u_y = 2be u_T - al u_X. So
   K(u) = (1+al^2) I[u_X^2] + 4be^2 I[u_T^2] - 4 al be I[u_X u_T],  M(u) = I[u^2].
2. Tangent. p^-2 is convex in p, so for any fixed p0 > 0:
   9pi^2/p^2 >= L' := (9 q/p0^2)(3 - 2p/p0), q <= pi^2 rational.
   If N' = L' M - K > 0 on a 3-dimensional space then mu_3 < 9pi^2/p^2 (min-max).
3. Concavity in al, be. For a fixed function u and fixed g, K is convex in al and in be
   (it is the integral of a square of an affine function plus u_X^2). p is convex in al.
   In be: a leg is f(h) = |(h, al h +- g)|, h = 1/be, and (d/dbe)^2 f = 2h^3 f' + h^4 f''
   with f'' >= 0. f' >= 0 for "+"; for "-" f' has the sign of (1+al^2) - al g be and
   f' >= -sqrt(1+al^2). So p is convex in be if 1+al^2 >= al g be (true whenever g be <= 2),
   and otherwise p'' >= -sqrt(1+al^2) h^3, so p <= chord + E, E = sqrt(1+a1^2)(b1-b0)^2/(8 b0^3).
   Hence N'(g,al,be) >= the bilinear average of its values at the four (al,be) corners
   (with p raised by E). M >= 0 is used here.
4. In g. p is convex in g, so at a corner p <= chord between g0 and g1. For fixed
   polynomials u, I[...] is a polynomial in g of degree <= 2 DEG+1. So the corner bound is a
   matrix polynomial in g. It is written in Bernstein form on [g0,g1]: Bernstein weights are
   >= 0 with sum 1, so if all matrix coefficients are positive definite, so is N'.
5. Decision: Sylvester's three leading minors, integers only.
   The proved statement includes a gap: mu_3 <= 9pi^2/p^2 - 9 q delta/p0^2; delta is the margin.
6. Diameter test (Kroeger's bound mu_3 <= ((2 j01+pi)/D)^2, Lemma K of the file, whose proof
   was re-read and found correct): accept if p < kap D, kap <= 3pi/(2 j01+pi). be p is convex
   in each variable separately. be D >= e.V for a unit vector e and V one of
   (0, 2be) [base], (1, (2-g)be+al) [diagonal], (1, al+g be) [leg], each affine in each
   variable separately. So kap e.V - be p is concave in each variable and its minimum over the
   cell is at one of the 8 corners.
Floating point (numpy) only proposes trial functions, p0, delta, e and the split axis.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import sys
import time
from fractions import Fraction as F
from math import comb, isqrt, lcm, sqrt

import numpy as np

TIME_LIMIT = 540.0
DEG = 8                      # degree of the trial polynomials in (X,T)
NG = 2 * DEG + 1             # degree in g of the integrals
CBITS = 30                   # trial coefficients are integers / 2^CBITS
RB = 60                      # outward rounding grid 2^-RB
MAXDEPTH = 45

QBOX = (F(0), F(1), F(0), F(4), F(92, 1000), F(27, 10))
CUT_G = [F(0), F(1, 50), F(2, 11), F(1, 2), F(1)]
CUT_A = [F(0), F(1, 50), F(1, 5), F(1), F(4)]
CUT_B = [F(92, 1000), F(1, 2), F(49, 50), F(51, 50), F(17, 10), F(27, 10)]


class CheckError(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise CheckError(msg)


# ---------- rational bounds ----------
def up(x):                   # smallest multiple of 2^-RB that is >= x
    return F(-((-x.numerator << RB) // x.denominator), 1 << RB)


def down(x):
    return F((x.numerator << RB) // x.denominator, 1 << RB)


def sqrt_up(x):              # x >= 0
    n = -((-x.numerator << (2 * RB)) // x.denominator)
    return F(isqrt(n) + 1, 1 << RB)


def atan_inv(k, terms=60):   # bounds for arctan(1/k), alternating series
    s, lo, hi = F(0), None, None
    for i in range(terms):
        s += F((-1) ** i, (2 * i + 1) * k ** (2 * i + 1))
        if i % 2:
            lo = s
        else:
            hi = s
    return lo, hi


def constants():
    a5, a239 = atan_inv(5), atan_inv(239)
    lo, hi = 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]      # Machin
    need(F(314159265, 10**8) < lo < hi < F(314159266, 10**8), "pi")
    # J_0(x) = sum (-1)^k (x^2/4)^k/k!^2; terms fall from k = 2 on for x < 3, so a partial
    # sum ending with a positive term is an upper bound. J_0(0) = 1, J_0(jh) < 0: j01 < jh.
    jh = F(2404826, 10**6)
    t, s, term = jh * jh / 4, F(0), F(1)
    for k in range(0, 21):
        s += term if k % 2 == 0 else -term
        term = term * t / F((k + 1) ** 2)
    need(s < 0, "j01 bound")
    kap = down(3 * lo / (2 * jh + lo))       # 3pi/(2j+pi) increases in pi, falls in j
    return down(lo * lo), kap


PI2, KAP = constants()


# ---------- geometry ----------
def bp_up(g, a, b):          # upper bound for be*p
    s, t = a + g * b, a - g * b
    return (2 - g) * b + (sqrt_up(1 + s * s) + sqrt_up(1 + t * t)) / 2


def p_float(g, a, b):
    return 2 - g + (sqrt(1 + (a + g * b) ** 2) + sqrt(1 + (a - g * b) ** 2)) / (2 * b)


def corners(c):
    return [(g, a, b) for g in c[0:2] for a in c[2:4] for b in c[4:6]]


def excluded(c):
    g0, g1, a0, a1, b0, b1 = c
    if g1 <= F(1, 50) and a1 <= F(1, 50) and b0 >= F(49, 50) and b1 <= F(51, 50):
        return "A"
    if g1 <= F(2, 11) and a1 <= F(1, 5) and 1 + a0 * a0 >= b1 * (2 - g0):
        return "B"
    return None


def diameter_test(c):
    """Certified relative margin of p < kap D on c, or None."""
    cs = corners(c)
    bp = [bp_up(*q) for q in cs]
    gm, am, bm = (float(c[0] + c[1]) / 2, float(c[2] + c[3]) / 2, float(c[4] + c[5]) / 2)
    best = None
    for kind in range(3):
        if kind == 0:
            vals = [2 * b for g, a, b in cs]
        else:
            z = (2 - gm) * bm + am if kind == 1 else am + gm * bm
            t = F(round((sqrt(1 + z * z) - 1) / z * 4096), 4096) if z > 1e-9 else F(0)
            e1, e2 = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)      # exact unit vector
            vals = [e1 + e2 * ((2 - g) * b + a if kind == 1 else a + g * b) for g, a, b in cs]
        m = min((KAP * v - q) / q for v, q in zip(vals, bp))
        if best is None or m > best:
            best = m
    return best if best > 0 else None


# ---------- exact integrals ----------
def build_table():
    """TAB[(i,j)][m]: coefficient of g^m in SC * I[X^i T^j], for even i, i+j <= 2 DEG."""
    raw, sc = {}, 1
    for i in range(0, 2 * DEG + 1, 2):
        n = i + 1
        for j in range(0, 2 * DEG + 1 - i):
            row = [F(0)] * (NG + 1)
            for m in range(n + 1):          # int T^j (1+T)^m dT over (-1,1)
                s = sum(F(2 * comb(m, r), j + r + 1) for r in range(m + 1) if (j + r) % 2 == 0)
                row[m] = F(2, n) * comb(n, m) * F(-1, 2) ** m * s
            raw[i, j] = row
            for x in row:
                sc = lcm(sc, x.denominator)
    return {k: [int(x * sc) for x in r] for k, r in raw.items()}, sc


TAB, TABSC = build_table()
MONO = [(i, j) for i in range(DEG + 1) for j in range(DEG + 1 - i)]


def split_parity(u):
    return ([(i, j, c) for i, j, c in u if i % 2 == 0 and c],
            [(i, j, c) for i, j, c in u if i % 2 == 1 and c])


def integral(u, v):
    """Coefficients in g of TABSC * I[u v]; u, v parity-split integer polynomials."""
    acc = {}
    for pu, pv in zip(u, v):
        for i, j, c in pu:
            for k, l, d in pv:
                key = (i + k, j + l)
                acc[key] = acc.get(key, 0) + c * d
    out = [0] * (NG + 1)
    for key, c in acc.items():
        if c:
            row = TAB[key]
            for m in range(key[0] + 2):
                out[m] += c * row[m]
    return out


_bern = {}


def bernstein_matrix(g0, g1):
    """Integers B[k][m]: Bernstein coefficients on [g0,g1] (degree NG) of g^m, times one
    positive factor."""
    key = (g0, g1)
    if key not in _bern:
        if len(_bern) > 300:
            _bern.clear()
        d = lcm(g0.denominator, g1.denominator)
        n0, nw = int(g0 * d), int((g1 - g0) * d)
        lc = 1
        for l in range(NG + 1):
            lc = lcm(lc, comb(NG, l))
        rows = []
        for k in range(NG + 1):
            row = []
            for m in range(NG + 1):         # g^m = sum_l C(m,l) g0^(m-l) W^l s^l
                s = 0
                for l in range(min(k, m) + 1):
                    s += (comb(k, l) * (lc // comb(NG, l)) * comb(m, l)
                          * n0 ** (m - l) * nw ** l)
                row.append(s * d ** (NG - m))
            rows.append(row)
        _bern[key] = rows
    return _bern[key]


def pd3(m11, m12, m13, m22, m23, m33):
    if m11 <= 0:
        return False
    d2 = m11 * m22 - m12 * m12
    if d2 <= 0:
        return False
    return (m11 * (m22 * m33 - m23 * m23) - m12 * (m12 * m33 - m23 * m13)
            + m13 * (m12 * m23 - m22 * m13)) > 0


def bernstein_forms(c, u, v):
    """Bernstein coefficients on [g0,g1] of all needed integrals for span{1,u,v}."""
    one = ([(0, 0, 1 << CBITS)], [])
    dx = lambda w: split_parity([(i - 1, j, i * z) for i, j, z in w if i])
    dt = lambda w: split_parity([(i, j - 1, j * z) for i, j, z in w if j])
    U, V = split_parity(u), split_parity(v)
    Ux, Vx, Ut, Vt = dx(u), dx(v), dt(u), dt(v)
    add = lambda p, q: [x + y for x, y in zip(p, q)]
    cross = integral(Ux, Ut), integral(Vx, Vt)
    polys = [integral(one, one), integral(one, U), integral(one, V),
             integral(U, U), integral(U, V), integral(V, V),
             integral(Ux, Ux), integral(Ux, Vx), integral(Vx, Vx),
             integral(Ut, Ut), integral(Ut, Vt), integral(Vt, Vt),
             add(cross[0], cross[0]), add(integral(Ux, Vt), integral(Ut, Vx)),
             add(cross[1], cross[1])]                    # last three: I[u_X v_T + u_T v_X]
    bm = bernstein_matrix(c[0], c[1])
    return [[sum(x * y for x, y in zip(row, p) if y) for row in bm] for p in polys]


def convexity_error(c):
    g0, g1, a0, a1, b0, b1 = c
    if g1 * b1 <= 2 or 1 + a0 * a0 >= a1 * g1 * b1:
        return F(0)
    return sqrt_up(1 + a1 * a1) * (b1 - b0) ** 2 / (8 * b0 ** 3)


def exact_test(c, B, p0, delta, q=PI2):
    """True only if N' - delta*(9q/p0^2) M is proved positive definite on all of c."""
    if not (p0 > 0 and delta >= 0):
        return False
    g0, g1, a0, a1, b0, b1 = c
    err = convexity_error(c)
    cc = 9 * q / (p0 * p0)            # q other than PI2 only in the selftest
    for a in (a0, a1):
        for b in (b0, b1):
            lam = [cc * (3 - delta - 2 * (up(bp_up(g, a, b) / b) + err) / p0) for g in (g0, g1)]
            sc = [lam[0], lam[1], 1 + a * a, 4 * b * b, 2 * a * b]
            den = 1
            for x in sc:
                den = lcm(den, x.denominator)
            l0, l1, kx, kt, kc = (int(x * den) for x in sc)
            K = [[kx * x + kt * t - kc * z for x, t, z in zip(B[6 + r], B[9 + r], B[12 + r])]
                 for r in range(3)]
            for k in range(NG + 2):
                # degree NG+1 coefficient of (l0(1-s)+l1 s)M - K, times NG+1
                w0, w1 = NG + 1 - k, k
                ent = []
                for r in range(6):
                    x = 0
                    if w0:
                        x += w0 * (l0 * B[r][k] - (K[r - 3][k] if r > 2 else 0))
                    if w1:
                        x += w1 * (l1 * B[r][k - 1] - (K[r - 3][k - 1] if r > 2 else 0))
                    ent.append(x)
                if not pd3(*ent):
                    return False
    return True


# ---------- floating point proposals (nothing here is trusted) ----------
_gx, _gw = np.polynomial.legendre.leggauss(DEG + 12)
_I = np.array([m[0] for m in MONO])
_J = np.array([m[1] for m in MONO])
_IS, _JS = _I[:, None] + _I[None, :], _J[:, None] + _J[None, :]
_TP = np.array([_gx ** j for j in range(2 * DEG + 1)]) * _gw


def grams(g):
    w = 1 - g * (1 + _gx) / 2
    X = np.array([2 * w ** (i + 1) / (i + 1) if i % 2 == 0 else 0 * w
                  for i in range(2 * DEG + 1)])
    mom = X @ _TP.T
    M = mom[_IS, _JS]
    XX = np.outer(_I, _I) * mom[np.maximum(_IS - 2, 0), _JS]
    TT = np.outer(_J, _J) * mom[_IS, np.maximum(_JS - 2, 0)]
    XT = np.outer(_I, _J) * mom[np.maximum(_IS - 1, 0), np.maximum(_JS - 1, 0)]
    return M, XX, TT, XT + XT.T


def ritz(g, a, b):
    M, XX, TT, C = grams(g)
    K = (1 + a * a) * XX + 4 * b * b * TT - 2 * a * b * C
    s = 1 / np.sqrt(np.diag(M))
    Li = np.linalg.inv(np.linalg.cholesky(M * s[:, None] * s[None, :]))
    A = Li @ (K * s[:, None] * s[None, :]) @ Li.T
    val, vec = np.linalg.eigh((A + A.T) / 2)
    return val[:4], s[:, None] * (Li.T @ vec[:, :4])


def propose(c):
    """(estimated margin, u, v, p0, axis, centre value of mu_3 p^2/(9pi^2))"""
    f = [float(x) for x in c]
    mid = ((f[0] + f[1]) / 2, (f[2] + f[3]) / 2, (f[4] + f[5]) / 2)
    val, P = ritz(*mid)
    centre = val[2] * p_float(*mid) ** 2 / (9 * np.pi ** 2)
    pts = corners(f)
    ps = [p_float(*q) for q in pts]
    p0 = (min(ps) + max(ps)) / 2
    cc = 9 * np.pi ** 2 / p0 ** 2
    err = float(convexity_error(c))
    Ns, Ms = [], []
    G = {}
    for g in f[0:2]:
        G[g] = [P.T @ m @ P for m in grams(g)]
    for (g, a, b), p in zip(pts, ps):
        M, XX, TT, C = G[g]
        K = (1 + a * a) * XX + 4 * b * b * TT - 2 * a * b * C
        Ns.append(cc * (3 - 2 * (p + err) / p0) * M - K)
        Ms.append(M)
    Ns, Ms = np.array(Ns), np.array(Ms)
    # split axis: along which N varies most between opposite faces
    # (third and fourth functions matter most)
    T = Ns.reshape(2, 2, 2, 4, 4)[..., 1:, 1:]
    var = [np.abs(T.take(1, ax).mean((0, 1)) - T.take(0, ax).mean((0, 1))).max()
           for ax in range(3)]
    axis = int(np.argmax(var))

    def score(th):
        R = np.zeros((len(th), 4, 3))
        R[:, 0, 0] = R[:, 1, 1] = 1
        R[:, 2, 2], R[:, 3, 2] = np.cos(th), np.sin(th)
        Rt = R.transpose(0, 2, 1)
        n = Rt[:, None] @ Ns[None] @ R[:, None]
        m = Rt[:, None] @ Ms[None] @ R[:, None]
        li = np.linalg.inv(np.linalg.cholesky(m))
        return np.linalg.eigvalsh(li @ n @ li.transpose(0, 1, 3, 2))[..., 0].min(1) / cc
    try:
        th = np.linspace(-np.pi / 2, np.pi / 2, 24, endpoint=False)
        s = score(th)
        t0 = th[int(np.argmax(s))]
        if s.max() > -0.1:
            for h in (0.13, 0.02):
                th = t0 + np.linspace(-h, h, 11)
                s = score(th)
                t0 = th[int(np.argmax(s))]
        est = float(s.max())
    except np.linalg.LinAlgError:
        est, t0 = -1.0, 0.0
    w = np.cos(t0) * P[:, 2] + np.sin(t0) * P[:, 3]

    def ints(z):
        return [(i, j, int(round(float(x) * (1 << CBITS)))) for (i, j), x in zip(MONO, z)]
    return est, ints(P[:, 1]), ints(w), F(round(p0 * (1 << 20)), 1 << 20), axis, centre


def ritz_test(c, force=False):
    """(certified margin delta or None, split axis, centre value)."""
    est, u, v, p0, axis, centre = propose(c)
    if est <= 0 and not force:
        return None, axis, centre
    B = bernstein_forms(c, u, v)
    est = max(est, 0.0)
    for fac in (0.5, 0.1, 0.0):
        delta = F(int(est * fac * (1 << 40)), 1 << 40)
        if exact_test(c, B, p0, delta):
            return delta, axis, centre
    return None, axis, centre


# ---------- the run ----------
def volume(c):
    return (c[1] - c[0]) * (c[3] - c[2]) * (c[5] - c[4])


def initial_cells():
    for cut, lo, hi in ((CUT_G, *QBOX[0:2]), (CUT_A, *QBOX[2:4]), (CUT_B, *QBOX[4:6])):
        need(cut[0] == lo and cut[-1] == hi and all(x < y for x, y in zip(cut, cut[1:])), "grid")
    return [((g0, g1, a0, a1, b0, b1), 0)
            for g0, g1 in zip(CUT_G, CUT_G[1:])
            for a0, a1 in zip(CUT_A, CUT_A[1:])
            for b0, b1 in zip(CUT_B, CUT_B[1:])]


def halve(c, axis):
    m = (c[2 * axis] + c[2 * axis + 1]) / 2
    x, y = list(c), list(c)
    x[2 * axis + 1] = m
    y[2 * axis] = m
    return tuple(x), tuple(y)


def run(max_cells=None):
    t0 = last = time.monotonic()
    total = volume(QBOX)
    stack = initial_cells()
    n = {"A": 0, "B": 0, "diam": 0, "ritz": 0, "split": 0}
    done = F(0)
    mr = md = None
    while stack:
        now = time.monotonic()
        if now - last >= 10:
            last = now
            print("t=%5.0fs volume %.5f waiting %d %s min margin: ritz %s diam %s" % (
                now - t0, float(done / total), len(stack), n,
                "-" if mr is None else "%.3e" % mr[0],
                "-" if md is None else "%.3e" % md[0]), flush=True)
        if now - t0 > TIME_LIMIT:
            print("TIME LIMIT: NOT CERTIFIED, %d cells waiting" % len(stack), flush=True)
            return 3
        if max_cells is not None and sum(n.values()) >= max_cells:
            print("stopped after", max_cells, "cells (test only)", n,
                  "%.1fs" % (now - t0), flush=True)
            return 4
        c, depth = stack.pop()
        ex = excluded(c)
        if ex:
            n[ex] += 1
            done += volume(c)
            continue
        m = diameter_test(c)
        if m is not None:
            n["diam"] += 1
            done += volume(c)
            if md is None or m < md[0]:
                md = (m, c)
            continue
        m, axis, centre = ritz_test(c)
        if m is not None:
            n["ritz"] += 1
            done += volume(c)
            if mr is None or m < mr[0]:
                mr = (m, c)
            continue
        if centre > 1 - 1e-9:
            mid = [(c[i] + c[i + 1]) / 2 for i in (0, 2, 4)]
            if not excluded(tuple(x for y in mid for x in (y, y))):
                print("WARNING: float upper estimate mu3 p^2/(9pi^2) = %.9f at (g,al,be) = %s"
                      % (centre, [float(x) for x in mid]), flush=True)
        if depth >= MAXDEPTH:
            print("REFUSED: smallest cell reached", [str(x) for x in c], flush=True)
            return 1
        n["split"] += 1
        for d in halve(c, axis):
            stack.append((d, depth + 1))
    print("cells:", n, "time %.1fs" % (time.monotonic() - t0))
    for name, m in (("ritz (relative gap delta)", mr), ("diameter (relative)", md)):
        if m is not None:
            print("smallest certified margin, %s: %.4e at %s" % (
                name, m[0], [str(x) for x in m[1]]))
    print("exact volume certified or excluded:", done, " of Q:", total)
    if done != total:
        print("VOLUME MISMATCH: NOT CERTIFIED")
        return 1
    print("ALL CELLS CERTIFIED", flush=True)
    return 0


def selftest():
    bad = []

    def check(name, ok):
        print(("ok   " if ok else "FAIL ") + name, flush=True)
        if not ok:
            bad.append(name)
    print("kap =", float(KAP), " pi^2 >=", float(PI2))
    # exact table against quadrature
    g = F(37, 100)
    worst = 0.0
    M = grams(float(g))[0]
    for (al, (i, j)) in enumerate(MONO):
        for (be, (k, l)) in enumerate(MONO):
            if (i + k) % 2 == 0:
                e = float(sum(x * g ** m for m, x in enumerate(TAB[i + k, j + l])) / TABSC)
                worst = max(worst, abs(e - M[al, be]))
    check("exact integrals agree with quadrature (%.1e)" % worst, worst < 1e-12)
    # rectangle of sides 2 and 1/be: eigenvalues are known
    v = ritz(0.0, 0.0, 1.0)[0] / np.pi ** 2
    check("2x1 rectangle spectrum 0, 1/4, 1, 1", np.abs(v - [0, .25, 1, 1]).max() < 1e-6)
    # one parallelogram (sides 2 and sqrt2, 45 degrees) with either pair of sides as bases
    v1 = ritz(0.0, 1.0, 1.0)[0]
    v2 = ritz(0.0, 1.0, 0.5)[0] * 2       # drawn sqrt2 times larger
    check("one parallelogram, two descriptions (%.1e)" % np.abs(v1 - v2).max(),
          np.abs(v1 - v2).max() < 1e-4)
    # right isosceles triangle, legs 1: pi^2 (0, 1, 2, 4); hypotenuse or leg as base
    for nm, q, f in (("hypotenuse", (1.0, 0.0, 1.0), .5), ("leg", (1.0, .5, .5), .25)):
        v = ritz(*q)[0] / np.pi ** 2 / f
        check("right isosceles triangle on its " + nm, np.abs(v - [0, 1, 2, 4]).max() < 1e-4)
    check("its half perimeters", abs(p_float(1.0, 0.0, 1.0) - 1 - sqrt(2)) < 1e-12
          and abs(p_float(1.0, .5, .5) - 2 - sqrt(2)) < 1e-12)
    # Bernstein matrix: exact identity at an inner point
    g0, g1, t = F(3, 10), F(2, 5), F(1, 3)
    bm, gg = bernstein_matrix(g0, g1), g0 + t * (g1 - g0)
    wt = [comb(NG, k) * t ** k * (1 - t) ** (NG - k) for k in range(NG + 1)]
    val = [sum(w * bm[k][m] for k, w in enumerate(wt)) for m in range(NG + 1)]
    check("Bernstein form exact", all(x == val[0] * gg ** m for m, x in enumerate(val)))
    # two-sided control: with pi^2 replaced by q the exact test at a point must pass just above
    # the Ritz value and be refused just below it
    for q in ((F(1, 3), F(1, 2), F(1)), (F(9, 10), F(2), F(5, 2)), (F(1), F(1, 3), F(3, 5)),
              (F(1, 10), F(3, 2), F(3, 4)), (F(0), F(3), F(13, 5))):
        c = tuple(x for y in q for x in (y, y))
        _, u, v, _, _, centre = propose(c)
        P = ritz(*[float(x) for x in q])[1]
        w = [(i, j, int(round(float(x) * (1 << CBITS)))) for (i, j), x in zip(MONO, P[:, 2])]
        B = bernstein_forms(c, u, w)
        p0 = up(bp_up(*q) / q[2])
        ok = [exact_test(c, B, p0, F(0), F(np.pi ** 2 * centre * z)) for z in (1 + 1e-6, 1 - 1e-6)]
        check("bracket at (%s, %s, %s), mu3 p^2/9pi^2 = %.5f" % (*q, centre), ok == [True, False])
    # the bound used on a cell is below the true pointwise value inside it
    rng, low = np.random.default_rng(1), 1.0
    for c in ((F(3, 4), F(1), F(1), F(2), F(17, 10), F(27, 10)),
              (F(1, 5), F(1, 2), F(0), F(1), F(1, 2), F(1))):
        f = [float(x) for x in c]
        for _ in range(200):
            s, a, b = rng.random(3)
            q = [f[2 * i] + z * (f[2 * i + 1] - f[2 * i]) for i, z in enumerate((s, a, b))]
            ch = sum((s if i else 1 - s) * (a if j else 1 - a) * (b if k else 1 - b)
                     * p_float(f[i], f[2 + j], f[4 + k])
                     for i in (0, 1) for j in (0, 1) for k in (0, 1))
            low = min(low, ch + float(convexity_error(c)) - p_float(*q))
    check("p <= chord + E at 400 sample points (%.1e)" % low, low >= -1e-12)
    # negative controls: cells containing a 2:1 rectangle, exclusions switched off
    e = F(1, 1000)
    neg = {"2:1 rectangle (0,0,1) small cell": (F(0), e, F(0), e, 1 - e, 1 + e),
           "2:1 rectangle (0,0,1) tiny cell": (F(0), e**2, F(0), e**2, 1 - e**2, 1 + e**2),
           "2:1 rectangle (0,0,1/4) small cell": (F(0), e, F(0), e, F(1, 4) - e, F(1, 4) + e),
           "region A as one cell": (F(0), F(1, 50), F(0), F(1, 50), F(49, 50), F(51, 50))}
    for name, c in neg.items():
        check("refused: " + name, diameter_test(c) is None and ritz_test(c, True)[0] is None)
    # the volume accounting and the positive direction
    pos = {"triangle": (F(9, 10), F(1), F(0), F(1, 10), F(1, 2), F(11, 20)),
           "square": (F(0), F(1, 50), F(0), F(1, 50), F(1, 2), F(51, 100)),
           "just outside A": (F(0), F(1, 400), F(1, 50), F(9, 400), F(1), F(401, 400))}
    for name, c in pos.items():
        t = time.monotonic()
        m = ritz_test(c)[0]
        print("     %-15s margin %s  %.1f ms" % (name, None if m is None else "%.3e" % m,
                                                  1000 * (time.monotonic() - t)))
        check("accepted: " + name, m is not None)
    check("diameter test accepts a long rectangle",
          diameter_test((F(0), F(1, 100), F(0), F(1, 100), F(92, 1000), F(95, 1000))) is not None)
    c = initial_cells()
    check("starting cells fill Q", sum(volume(x) for x, _ in c) == volume(QBOX))
    print("SELFTEST", "FAILED" if bad else "PASSED")
    return 1 if bad else 0


def main(argv):
    if argv == ["run"]:
        return run()
    if argv == ["selftest"]:
        return selftest()
    if len(argv) == 2 and argv[0] == "sample":       # speed test only, never certifies
        run(int(argv[1]))
        return 4
    print(__doc__)
    return 2


if __name__ == "__main__":
    try:
        code = main(sys.argv[1:])
    except CheckError as ex:
        print("CHECK FAILED:", ex)
        code = 1
    sys.exit(code)
