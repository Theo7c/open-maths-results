"""Interval-arithmetic certificate for NOTE6 (4.1), n = 3, l = 1, on (bd D)^3 outside the tube of NOTE6 Thm 1'.
Rules, validity and scope: CERT-IVb.md, with rule R6 replaced by R6' (CERT-TAYLOR.md).   Tests: test_taylor.py.

usage: python cert_torus_taylor.py run   [--limit 540] [--tube 0.1] [--state FILE] [--resume]
       python cert_torus_taylor.py smoke [--boxes 200] [--level 2] [--tube 0.1]

Boxes live in sigma in [-2,2]^3 with dyadic (exact) centres and half-widths:
  sigma in [-1,1]: h = exp(i pi sigma/2);  [-2,-1]: h = -i(2+sigma);  [1,2]: h = i(2-sigma)."""
import sys, os, time, argparse, hashlib, itertools
import numpy as np
import mpmath
from mpmath import iv, mp, libmp
if not __debug__: raise SystemExit("Checks require assertions. Remove -O or -OO and unset PYTHONOPTIMIZE.")
K = 36                       # last power of x kept in the divided-difference series
INF = np.inf
DPS = 50                     # working digits of mpmath.iv (169 bits)
CHUNK = 2000
iv.dps = DPS                  # set at import, so no enclosure is ever made at the 53-bit default

# ---------------------------------------------------------------- double intervals (numpy arrays), rules R1-R4
def dn(x): return np.nextafter(x, -INF)
def up(x): return np.nextafter(x, INF)

class I:                     # real interval [lo,hi]
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi=None): s.lo = lo; s.hi = lo if hi is None else hi
    def __neg__(s): return I(-s.hi, -s.lo)
    def __add__(s, o): return I(dn(s.lo+o.lo), up(s.hi+o.hi))
    def __sub__(s, o): return I(dn(s.lo-o.hi), up(s.hi-o.lo))
    def __mul__(s, o):
        a, b, c, d = s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi
        return I(dn(np.minimum(np.minimum(a, b), np.minimum(c, d))), up(np.maximum(np.maximum(a, b), np.maximum(c, d))))
    def mag(s): return np.maximum(-s.lo, s.hi)                       # max |x|, exact
    def mig(s): return np.maximum(np.maximum(s.lo, -s.hi), 0.)       # min |x|, exact

class C:                     # rectangular complex interval
    __slots__ = ('re', 'im')
    def __init__(s, re, im): s.re = re; s.im = im
    def __neg__(s): return C(-s.re, -s.im)
    def __add__(s, o): return C(s.re+o.re, s.im+o.im)
    def __sub__(s, o): return C(s.re-o.re, s.im-o.im)
    def __mul__(s, o): return C(s.re*o.re-s.im*o.im, s.re*o.im+s.im*o.re)
    def scale(s, x): return C(s.re*x, s.im*x)                        # x a real interval
    def abs_up(s):
        a, b = s.re.mag(), s.im.mag()
        return up(np.sqrt(up(up(a*a)+up(b*b))))
    def abs_lo(s):
        a, b = s.re.mig(), s.im.mig()
        q = np.maximum(dn(np.maximum(dn(a*a), 0.)+np.maximum(dn(b*b), 0.)), 0.)
        return np.maximum(dn(np.sqrt(q)), 0.)
    def mid(s): return (s.re.lo+s.re.hi)/2+1j*(s.im.lo+s.im.hi)/2    # heuristic use only

def fp_selfcheck():          # the IEEE behaviour that R1 relies on, tested on the numpy loops actually used
    e = 2.**-53; n = 67
    one = np.ones(n)
    assert np.all(one+e*one == 1.) and np.all((one+2*e)+e*one == 1+4*e)            # round to nearest, ties to even
    assert np.all(-one-e*one == -1.) and np.all((one-e)-e/2*one == 1-2*e)
    assert np.all((one*2.**-1022)/2 == 2.**-1023) and np.all(one*5e-324 > 0)       # no flush to zero
    assert np.all((one*5e-324)*1. == 5e-324) and np.all(up(0*one) == 5e-324)
    assert np.all((one/3)*3 == 1.) and np.all((one+2*e)*(one+2*e) == 1+4*e)        # no extra precision kept
    assert np.finfo(float).nmant == 52

# ---------------------------------------------------------------- mpmath.iv, rules R5-R7
def raw(x):
    """ivmpf -> (lo, hi) raw mpf endpoints."""
    return x._mpi_

def to_I(x):
    """R5: outward double enclosure of an ivmpf; each end verified by an exact comparison."""
    a, b = raw(x)
    lo, hi = libmp.to_float(a), libmp.to_float(b)
    while not libmp.mpf_le(libmp.from_float(lo), a): lo = float(np.nextafter(lo, -INF))
    while not libmp.mpf_le(b, libmp.from_float(hi)): hi = float(np.nextafter(hi, INF))
    assert np.isfinite(lo) and np.isfinite(hi) and lo <= hi
    return I(lo, hi)

def point(x):                # exact point interval from an mpf
    return iv.make_mpf((x._mpf_, x._mpf_))

def hull(lo, hi): return iv.make_mpf((raw(lo)[0], raw(hi)[1]))

# exp, cos, sin, pi with proved error bounds, rule R6'. Python integers only; mpmath's versions are not used.
# A pair (lo, hi) of integers means lo/2^W <= value <= hi/2^W. Lower ends are rounded down (//), upper ends up (cdiv).
W = 400

def cdiv(a, b): return -((-a)//b)                                    # ceiling of a/b, b > 0

def fixed(x):
    """raw finite mpf -> (lo, hi) around |x| 2^W, and the sign of x."""
    s, m, e, _ = x
    m = int(m); assert m > 0 or x == libmp.fzero                      # excludes inf and nan
    e = int(e)+W
    return ((m << e, m << e) if e >= 0 else (m >> -e, cdiv(m, 1 << -e))), (-1 if s else 1)

def exact(lo, hi):
    """integers lo <= hi -> the ivmpf [lo/2^W, hi/2^W]; the conversion is checked exactly."""
    assert lo <= hi
    r = tuple(libmp.from_man_exp(v, -W) for v in (lo, hi))
    for v, (s, m, e, _) in zip((lo, hi), r):
        m = -int(m) if s else int(m); e = int(e)+W
        assert (m << e if e >= 0 else m) == (v if e >= 0 else v << -e)
    return iv.make_mpf(r)

def exp_end(x):
    """enclosure of e^x at one endpoint x (raw mpf)."""
    (l, h), sg = fixed(x); one = 1 << W; k = 0
    while (h >> k) >= one >> 1: k += 1
    l, h = l >> k, cdiv(h, 1 << k); assert 0 <= l <= h <= one >> 1    # y = |x|/2^k in [0, 1/2]
    sl = sh = tl = th = one; n = 0
    while th > 1:                                                     # terms y^n/n!, all >= 0
        n += 1; tl = tl*l//(n << W); th = cdiv(th*h, n << W); sl += tl; sh += th
    sh += th                                                          # tail <= last term * sum_{j>=1} 2^-j
    for _ in range(k): sl, sh = sl*sl >> W, cdiv(sh*sh, one)          # e^|x| = (e^y)^(2^k)
    return (sl, sh) if sg > 0 else (one*one//sh, cdiv(one*one, sl))

def ivexp(x):                                                         # e^x is increasing
    a, b = raw(x)
    return exact(exp_end(a)[0], exp_end(b)[1])

def trig(x, odd):
    """cos (odd = 0) or sin (odd = 1) of an interval inside [-2,2] that does not cross 0."""
    (la, ha), s = fixed(raw(x)[0]); (lb, hb), t = fixed(raw(x)[1])
    if raw(x)[0] == libmp.fzero: s = t
    if raw(x)[1] == libmp.fzero: t = s
    assert s == t
    l, h = (la, hb) if s > 0 else (lb, ha); one = 1 << W              # |x| in [l, h]
    assert 0 <= l <= h <= 2*one
    tl = th = one; lo = hi = 0; n = 0
    while n < 8 or th > 1:                                            # tl, th enclose |x|^n/n!
        if n % 2 == odd:
            if n//2 % 2 == 0: lo += tl; hi += th
            else: lo -= th; hi -= tl
        n += 1; tl = tl*l//(n << W); th = cdiv(th*h, n << W)
    lo -= th; hi += th                                                # Lagrange remainder: at most |x|^n/n!, n = first power not used
    return exact(-hi, -lo) if odd and s < 0 else exact(lo, hi)

def ivcos(x): return trig(x, 0)
def ivsin(x): return trig(x, 1)

def atan_inv(q):
    """arctan(1/q), q > 1 an integer: alternating series with decreasing terms, so the error is at most the first term left out."""
    lo = hi = 0; n = 0
    while True:
        d = (2*n+1)*q**(2*n+1); a, b = (1 << W)//d, cdiv(1 << W, d)
        if b <= 1: return lo-b, hi+b
        if n % 2 == 0: lo += a; hi += b
        else: lo -= b; hi -= a
        n += 1

def ivpi():                                                           # Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)
    (a, b), (c, d) = atan_inv(5), atan_inv(239)
    return exact(16*a-4*d, 16*b-4*c)

def positive(x): return bool(libmp.mpf_gt(raw(x)[0], libmp.fzero))
def inside(x, y):            # x contained in the interior of y
    (a, b), (c, d) = raw(x), raw(y)
    return bool(libmp.mpf_lt(c, a) and libmp.mpf_lt(b, d))

# ---------------------------------------------------------------- nodes (R8)
def node_maps(a, b):
    """q_a, p_a, q_b, p_b of NOTE6 Lemma 3 and q_a', q_b' (p_a' = a q_a', p_b' = b q_b')."""
    ea, eb = ivexp(a), ivexp(b)
    qa = (1+ea*(1-a))/(a*a); pa = 2*a*qa+ea
    qb = (1+eb*(b-1))/(b*b); pb = 2*b*qb-eb
    return qa, pa, qb, pb, -ea/a-2*qa/a, eb/b-2*qb/b

def nodes(rad='1e-32'):
    """Krawczyk: X with K(X) inside int X, so exactly one common zero (a,b) of p_a-p_b, q_a-q_b lies in X."""
    mp.dps = 60
    def F(a, b):
        ea, eb = mp.exp(a), mp.exp(b)
        qa = (1+ea*(1-a))/a**2; qb = (1+eb*(b-1))/b**2
        return [2*a*qa+ea-2*b*qb+eb, qa-qb]
    s = mp.findroot(F, (mp.mpf('0.61035'), mp.mpf('3.00971')))
    y = [s[0], s[1]]
    qa1 = -mp.exp(y[0])/y[0]-2*(1+mp.exp(y[0])*(1-y[0]))/y[0]**3
    qb1 = mp.exp(y[1])/y[1]-2*(1+mp.exp(y[1])*(y[1]-1))/y[1]**3
    Cm = mp.matrix([[y[0]*qa1, -y[1]*qb1], [qa1, -qb1]])**-1          # any matrix would do; only its quality matters
    Ci = [[point(Cm[i, j]) for j in range(2)] for i in range(2)]
    Y = [point(v) for v in y]; e = iv.mpf(rad); e = hull(-e, e)
    X = [v+e for v in Y]
    qa, pa, qb, pb, _, _ = node_maps(*Y); f = [pa-pb, qa-qb]
    _, _, _, _, da, db = node_maps(*X)
    J = [[X[0]*da, -X[1]*db], [da, -db]]
    KX = []
    for i in range(2):
        v = Y[i]-(Ci[i][0]*f[0]+Ci[i][1]*f[1])
        for j in range(2):
            d = (1 if i == j else 0)-(Ci[i][0]*J[0][j]+Ci[i][1]*J[1][j])
            v = v+d*(X[j]-Y[j])
        KX.append(v)
    assert all(inside(k, x) for k, x in zip(KX, X)), 'Krawczyk test failed'
    a, b = KX
    qa, pa, qb, pb, _, _ = node_maps(a, b)
    assert positive(a) and positive(b-a) and positive(qa)             # 0 < a < b, leading coefficient > 0
    for x, x0 in ((a, '0.61036'), (b, '3.0098')):                     # inside the box of NOTE6 Lemma 3
        assert positive(iv.mpf('0.001')-(x-iv.mpf(x0))) and positive(iv.mpf('0.001')+(x-iv.mpf(x0)))
    return a, b, 1+pa                                                 # M = m_{1,3} = 1+p

# ---------------------------------------------------------------- constants
def tube_ok(a, b, M, sg):
    """NOTE6 (3.6), n = 3: brace > 0 at Sigma = sg (monotone in Sigma), with q <= 1/2 and 2+delta-e^delta > 0."""
    S = a+b; q = sg/2; d = b*sg/2; s = q*sg; ed = ivexp(d); den = 2+d-ed
    if not (positive(iv.mpf(1)/2-q) and positive(den)): return False
    e = (2*ed-2-d)/den; c = iv.mpf(5)/2+b/3*e
    return positive(S/8*(M-2)/M-q-b/3*e-b/6*c*c*s*ivexp(b/3*c*s))

class Setup:
    def __init__(s, tube='0.1'):
        fp_selfcheck(); assert iv.dps >= DPS
        a, b, M = nodes(); s.iv = (a, b, M); S = a+b
        s.pi2 = ivpi()/2; s.pi2_up = to_I(s.pi2).hi
        sg = iv.mpf(tube)
        assert positive(sg) and tube_ok(a, b, M, sg), 'tube width not covered by (3.6)'
        s.tube3 = to_I(3*sg).lo                                       # 3*Sigma, rounded down
        s.M = to_I(M)
        s.coef, s.tail = [], []
        for x in (a, b):
            c = [iv.mpf(1)]
            for m in range(1, K+1): c.append(c[-1]*(-x)/m)
            s.coef.append([to_I(v) for v in c])
            tl = [None]
            for r in range(1, 5):      # sum_{m>K} x^m/m! C(m,r-1) = x^(r-1)/(r-1)! sum_{j>=J} x^j/j!, J = K+2-r
                J = K+2-r; t = iv.mpf(1)
                for j in range(1, J+1): t = t*x/j
                t = t/(1-x/(J+1))
                for j in range(1, r): t = t*x/j
                h = to_I(t).hi; tl.append(I(-h, h))
            s.tail.append(tl)
        V0 = a*b*(b-a)/2; lam = 1/a+1/b; wa = b/(a*(b-a)); wb = a/(b*(b-a))
        s.r0 = to_I(V0*((S*S+S)*(M+lam)+S*S+3*S+1)).hi                # remainder constants, e^{-mS}
        s.r1 = to_I(V0*wa*(b*b+b)).hi                                 # i=1: S-a = b
        s.r2 = to_I(V0*wb*(a*a+a)).hi                                 # i=2: S-b = a
        s.S = S; s.hc, s.ec = {}, {}

    def hpoint(s, sig):
        """h and dh/dsigma at an exact dyadic sigma: 8 doubles (re lo,hi, im lo,hi) x 2."""
        if sig not in s.hc:
            if abs(sig) < 1:
                th = s.pi2*iv.mpf(sig); c, d = ivcos(th), ivsin(th)
                v = [to_I(z) for z in (c, d, -s.pi2*d, s.pi2*c)]
            else:
                y = -(2+sig) if sig < 0 else 2-sig                    # exact: sigma has few bits
                v = [I(0.), I(y), I(0.), I(-1.)]
            s.hc[sig] = [e for z in v for e in (z.lo, z.hi)]
        return s.hc[sig]

    def decay(s, u):
        """upper bounds of e^{-mS}, e^{-mb}, e^{-ma}, m = cos(pi u/2) = min Re h on the box, u = max |sigma| in [0,1]."""
        if u not in s.ec:
            if u >= 1: s.ec[u] = [1., 1., 1.]
            else:
                m = ivcos(s.pi2*iv.mpf(u)); a, b, _ = s.iv
                s.ec[u] = [to_I(ivexp(-(m*x))).hi for x in (s.S, b, a)]
        return s.ec[u]

def table(f, x, width):      # apply a cached scalar function to an array through its distinct values
    val, inv = np.unique(x, return_inverse=True)
    T = np.array([f(float(v)) for v in val], float).reshape(len(val), width)
    return T[inv.reshape(-1)].reshape(x.shape+(width,))

# ---------------------------------------------------------------- D, g_i and gradients at the centres
def Hs(prev, z, L):          # complete homogeneous polynomials H_0..H_{L-1} with the point z appended
    out = [prev[0]]
    for m in range(1, L): out.append(prev[m]+z*out[m-1])
    return out

def dd(H, coef, tail, r):    # f_x[z_1..z_r] = sum_{m>=r-1} (-x)^m/m! H_{m-r+1}, every step rounded outward
    acc = C(tail[r], tail[r])
    for m in range(K, r-2, -1): acc = acc+H[m-r+1].scale(coef[m])
    return acc

def evaluate(P, h):
    """h: list of 3 complex intervals. Returns v = [D,g0,g1,g2] of (4.1) and G[f][k] = d v_f / d h_k (None = 0)."""
    z = np.zeros_like(h[0].re.lo); o = z+1.
    one = [C(I(o), I(z))]+[C(I(z), I(z))]*K
    H1 = Hs(one, h[0], K+1); H2 = Hs(H1, h[1], K); H3 = Hs(H2, h[2], K-1)
    H11 = Hs(H1, h[0], K); H2k = [Hs(H2, h[k], K-1) for k in range(2)]; H3k = [Hs(H3, h[k], K-2) for k in range(3)]
    F, dF = [], []
    for x in range(2):
        c, t = P.coef[x], P.tail[x]
        F.append([dd(H1, c, t, 1), dd(H2, c, t, 2), dd(H3, c, t, 3)])
        dF.append([[dd(H11, c, t, 2), None, None], [dd(H2k[0], c, t, 3), dd(H2k[1], c, t, 3), None],
                   [dd(H3k[k], c, t, 4) for k in range(3)]])
    (A1, A2, A3), (B1, B2, B3) = F; dA, dB = dF
    D = A2*B3-A3*B2
    v = [D, A1*B3-A3*B1-h[0]*D, B3, A3]
    G = [[], [], [], []]
    for k in range(3):
        dD = A2*dB[2][k]-dA[2][k]*B2
        if k < 2: dD = dD+dA[1][k]*B3-A3*dB[1][k]
        d0 = A1*dB[2][k]-dA[2][k]*B1-h[0]*dD
        if k == 0: d0 = d0+dA[0][0]*B3-A3*dB[0][0]-D
        for f, g in enumerate((dD, d0, dB[2][k], dA[2][k])): G[f].append(g)
    return v, G

def centre(P, c):            # h_k and dh_k/dsigma_k, k = 0,1,2
    T = table(P.hpoint, c, 8)
    pick = lambda k, j: C(I(T[:, k, j], T[:, k, j+1]), I(T[:, k, j+2], T[:, k, j+3]))
    return [pick(k, 0) for k in range(3)], [pick(k, 4) for k in range(3)]

def remainder(P, c, r):
    """NOTE6 (4.2): bound of sum_f |v_f - linear part| + M |D - linear part| on the box, rounded up."""
    a = np.abs(c); arc = a < 1
    rho = np.where(arc, up(r*P.pi2_up), r).max(1)                     # largest arc-length half-width
    u = np.where(arc, a+r, 1.).max(1)                                 # exact dyadic
    E = table(P.decay, u, 3)
    t = up(up(up(P.r0*E[:, 0])+up(P.r1*E[:, 1]))+up(P.r2*E[:, 2]))
    return up(up(up(rho*rho)*.5)*t)

def in_tube(P, h, c, r):
    """True only if the whole box has sum|h_k-hbar| <= Sigma. Uses 3|h_k-hbar| = |2h_k-h_i-h_j| and motion <= (4/3) sum rho_k."""
    tot = 0.
    for k in range(3):
        i, j = [q for q in range(3) if q != k]
        tot = up(tot+((h[k]-h[i])+(h[k]-h[j])).abs_up())
    for k in range(3): tot = up(tot+up(4*np.where(np.abs(c[:, k]) < 1, up(r[:, k]*P.pi2_up), r[:, k])))
    return tot <= P.tube3

SIGNS = [s for s in itertools.product((-1, 1), repeat=3)]

def bound(P, c, r):
    """Upper bound over each box of sum_i|g_i| - M|D|; also centre data. (4.1) holds strictly on the box if bound < 0."""
    h, dh = centre(P, c)
    v, G = evaluate(P, h)
    off = [[G[f][k]*dh[k].scale(I(r[:, k])) for k in range(3)] for f in range(4)]
    d = v[0].mid(); ph = np.conj(d)/np.abs(d)*(1-2.**-40); pr, pi = ph.real, ph.imag    # any |ph| <= 1 is valid
    phok = up(up(pr*pr)+up(pi*pi)) <= 1
    best = np.full(len(c), -INF)
    for s in SIGNS:                                                   # convex in the offset: maximum at a vertex
        lin = []
        for f in range(4):
            z = v[f]
            for k in range(3): z = z+off[f][k] if s[k] > 0 else z-off[f][k]
            lin.append(z)
        sm = up(up(lin[1].abs_up()+lin[2].abs_up())+lin[3].abs_up())
        re = P.M*(lin[0].re*I(pr)-lin[0].im*I(pi))
        best = np.maximum(best, up(sm-re.lo))                         # np.maximum propagates nan
    tot = up(best+remainder(P, c, r)); tot = np.where(phok, tot, INF)
    low = dn(dn(dn(v[1].abs_lo()+v[2].abs_lo())+v[3].abs_lo())-up(P.M.hi*v[0].abs_up()))
    ratio = sum(np.abs(x.mid()) for x in v[1:])/np.abs(d)/P.M.lo
    return tot, low, ratio

def process(P, c, r):
    """status per box: 0 inside tube, 1 certified, 2 split."""
    a = np.abs(c)
    assert np.all((a+r <= 1) | (a-r >= 1)) and np.all(a+r <= 2) and np.all(r >= 2.**-30)
    assert np.all(np.frexp(r)[0] == .5) and np.all(np.mod(c/r, 1) == 0)  # r = 2^-j, c a multiple of r: c+-r, a+r exact
    h, _ = centre(P, c)
    st = np.full(len(c), 2); tub = in_tube(P, h, c, r); st[tub] = 0
    k = np.flatnonzero(~tub); info = (-INF, None, -INF, False)
    if len(k):
        tot, low, ratio = bound(P, c[k], r[k])
        cert = tot < 0; st[k[cert]] = 1                               # strict; nan and inf are not closed
        z = int(np.nanargmax(ratio)); info = (ratio[z], c[k[z]], tot[cert].max() if cert.any() else -INF, bool((low > 0).any()))
    return st, info

# ---------------------------------------------------------------- subdivision
def initial():
    br = np.concatenate([[-2., -1.5], np.arange(-4, 5)/4., [1.5, 2.]])   # exact; +-1 are breakpoints
    c1, r1 = (br[1:]+br[:-1])/2, (br[1:]-br[:-1])/2
    idx = np.array(list(itertools.combinations_with_replacement(range(len(c1)), 3)))
    return c1[idx], r1[idx]

def children(c, r):          # 8 halves, minus those missing sigma_1 <= sigma_2 <= sigma_3 (all exact)
    sg = np.array(SIGNS, float); r2 = r/2
    cc = (c[:, None]+sg[None]*r2[:, None]).reshape(-1, 3); rr = np.repeat(r2, 8, 0)
    ok = np.all(cc[:, :-1]-rr[:, :-1] <= cc[:, 1:]+rr[:, 1:], 1)
    return cc[ok], rr[ok]

def tag(tube):
    with open(os.path.abspath(__file__), 'rb') as f: src = f.read()
    return hashlib.sha256(src+b'|tube='+tube.encode()).hexdigest()

def save(path, **kw):
    tmp = path+'.tmp.npz'; np.savez(tmp, **kw); os.replace(tmp, path)

def run(tube, limit, state, resume):
    t0 = time.time(); P = Setup(tube); key = tag(tube)
    a, b, M = [to_I(x) for x in P.iv]
    print(f'python {sys.version.split()[0]} numpy {np.__version__} mpmath {mpmath.__version__} code+tube sha256 {key}')
    print(f'nodes a in [{a.lo!r},{a.hi!r}] b in [{b.lo!r},{b.hi!r}] M in [{M.lo!r},{M.hi!r}] tube {tube} (3.6) verified', flush=True)
    c, r = initial(); nc, nr = np.empty((0, 3)), np.empty((0, 3))
    lvl = 0; pos = 0; tot = np.zeros(3, np.int64); lev = np.zeros(3, np.int64); worst = -INF; margin = -INF; prev = 0.
    if resume:
        with np.load(state) as z:
            assert str(z['key']) == key, 'state file is from other code or another tube'
            c, r, nc, nr, tot, lev = (z[q].copy() for q in ('c', 'r', 'nc', 'nr', 'tot', 'lev'))
            lvl, pos, worst, margin, prev = int(z['lvl']), int(z['pos']), float(z['worst']), float(z['margin']), float(z['secs'])
        print(f'RESUMED at level {lvl}, box {pos} of {len(c)}, {prev:.1f}s used before', flush=True)
    def store(): save(state, key=key, c=c, r=r, nc=nc, nr=nr, tot=tot, lev=lev, lvl=lvl, pos=pos, worst=worst, margin=margin, secs=prev+time.time()-t0)
    while len(c):
        parts = [(nc, nr)]
        while pos < len(c):
            if time.time()-t0 > limit:
                nc, nr = (np.concatenate(q) for q in zip(*parts)); store()
                print(f'TIME LIMIT: NOT CERTIFIED, level {lvl}, {len(c)-pos} of {len(c)} boxes left on it; continue with --resume'); return 3
            cc, rr = c[pos:pos+CHUNK], r[pos:pos+CHUNK]
            st, (mx, arg, mg, viol) = process(P, cc, rr)
            if viol: print(f'(4.1) FAILS at a box centre of level {lvl} (largest U/M about {mx:.9f} at sigma={arg}): NOT CERTIFIED'); return 2
            lev += np.bincount(st, minlength=3); worst = max(worst, mx); margin = max(margin, mg)
            parts.append((cc[st == 2], rr[st == 2])); pos += len(cc)
        nc, nr = (np.concatenate(q) for q in zip(*parts))
        assert lev.sum() == len(c) and lev[2] == len(nc)              # every box accounted for
        tot += lev
        print(f'level {lvl}: boxes {len(c)}, tube {lev[0]}, certified {lev[1]}, split {lev[2]}, max U/M at centres so far {worst:.6f}, {prev+time.time()-t0:.1f}s', flush=True)
        c, r = children(nc, nr); nc, nr = nc[:0], nr[:0]; lvl += 1; pos = 0; lev = np.zeros(3, np.int64); store()
        if len(r) and r.min() < 2.**-30: print('MAX DEPTH: NOT CERTIFIED'); return 3
    print(f'CERTIFIED (interval arithmetic): NOTE6 (4.1), n=3, l=1, strict on (bd D)^3 outside sum|h_k-hbar| <= {tube}; '
          f'boxes certified {tot[1]}, in tube {tot[0]}, split {tot[2]}, largest certified bound {margin:.3e}, {prev+time.time()-t0:.1f}s')
    return 0

def smoke(tube, boxes, level):
    t0 = time.time(); P = Setup(tube); t1 = time.time()
    rng = np.random.default_rng(1); c, r = initial()
    k = rng.integers(0, len(c), boxes); c, r = c[k], r[k]
    for _ in range(level):
        r = r/2; c = c+rng.choice([-1., 1.], c.shape)*r
    q = np.argsort(c, 1); c, r = np.take_along_axis(c, q, 1), np.take_along_axis(r, q, 1)
    st, info = process(P, c, r); t2 = time.time()
    st2, _ = process(P, c, r); t3 = time.time(); assert np.array_equal(st, st2)
    n = np.bincount(st, minlength=3)
    print(f'SMOKE TEST ONLY, no certificate: {boxes} random boxes of level {level}: tube {n[0]}, certified {n[1]}, split {n[2]}, max U/M {info[0]:.6f}')
    print(f'setup {t1-t0:.2f}s; first pass {t2-t1:.2f}s; tables cached {t3-t2:.2f}s = {boxes/(t3-t2):.0f} boxes/s')

if __name__ == '__main__':
    p = argparse.ArgumentParser(); p.add_argument('mode', choices=['run', 'smoke'])
    p.add_argument('--limit', type=float, default=540.); p.add_argument('--tube', default='0.1')
    p.add_argument('--state', default='cert_iv_state.npz'); p.add_argument('--resume', action='store_true')
    p.add_argument('--boxes', type=int, default=200); p.add_argument('--level', type=int, default=2)
    o = p.parse_args()
    sys.exit(run(o.tube, o.limit, o.state, o.resume) if o.mode == 'run' else smoke(o.tube, o.boxes, o.level))
