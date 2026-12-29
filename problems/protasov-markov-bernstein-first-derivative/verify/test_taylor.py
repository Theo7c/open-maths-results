"""Cross-check of ivexp, ivcos, ivsin, ivpi in cert_torus_taylor.py against Arb (python-flint). Evidence, not proof.
Needs python-flint, numpy, mpmath.   usage: python test_taylor.py"""
import random, sys, contextlib, io
import flint, mpmath, numpy
from flint import arb, fmpz
import cert_torus_taylor as T
from mpmath import libmp
flint.ctx.prec = 1400
W = 2.**-380                                            # largest width allowed beyond the true range (relative to 1+|value|)

def ex(m):                                              # raw mpf -> exact arb
    s, n, e, _ = m; v = arb(fmpz(int(n)))*arb(2)**int(e)
    v = -v if s else v; assert v.rad() == 0
    return v

def check(name, x, r):
    """r = raw result of the function on the raw interval x: must contain Arb's range, and be narrow. Comparisons are certain ones."""
    lo, hi = ex(r[0]), ex(r[1])
    if name == 'ivpi': t0 = t1 = arb.pi()
    else:
        a, b = ex(x[0]), ex(x[1])
        if name == 'ivexp': t0, t1 = a.exp(), b.exp()
        elif name == 'ivsin':
            t0, t1 = a.sin(), b.sin()
            if x[0] != x[1]:                            # one sign, |x| <= 2: extremum +-1 if +-pi/2 lies inside
                s0, s1 = t0.min(t1), t0.max(t1); h = arb.pi()/2
                if a < h and h < b: s1 = arb(1)
                if a < -h and -h < b: s0 = arb(-1)
                t0, t1 = s0, s1
        else:
            t0, t1 = a.cos(), b.cos()
            if a >= 0: t0, t1 = t1, t0
    point = name == 'ivpi' or x[0] == x[1]
    ok = lo <= t0 and t1 <= hi                          # True only if certain
    if not ok and point and (t0-lo).contains(0) and t0.rad() == 0: ok = bool(lo <= t0 and t0 <= hi)
    tol = arb(W)*(1+abs(t1))
    if name in ('ivcos', 'ivsin') and not point:        # term-by-term bounds: excess width at most sum (h^n-l^n)/n! = e^h-e^l, |x| in [l,h]
        l, h = (a, b) if a >= 0 else (-b, -a)
        tol += h.exp()-l.exp()
    return ok, bool(t0-lo < tol and hi-t1 < tol)

FN = {k: getattr(T, k) for k in ('ivexp', 'ivcos', 'ivsin', 'ivpi')}
def go(name, x=None):
    r = FN[name]() if x is None else FN[name](T.iv.make_mpf(x))
    return check(name, x, T.raw(r))

def rnd(rng, top):                                      # random dyadic of up to 200 bits, many sizes, both signs
    b = rng.randint(1, 200); m = rng.getrandbits(b) | 1
    e = rng.randint(-60, top)-b
    return libmp.from_man_exp(m if rng.random() < .5 else -m, e)

def main():
    rng = random.Random(20261229); bad = {}; n = {}
    def rec(group, name, x=None):
        ok, tight = go(name, x); k = (group, name); n[k] = n.get(k, 0)+1
        if not (ok and tight): bad.setdefault(k, []).append((x, ok, tight))
    z = libmp.fzero; f = libmp.from_float
    rec('constant', 'ivpi')
    for v in (0., 1., -1., .5, -.5, 2., -2., 1.5707963267948966, -1.5707963267948966, 5e-324, -5e-324, 2.**-400, 2.**-401, 2.**-1000):
        for q in ('ivexp', 'ivcos', 'ivsin'): rec('edge', q, (f(v), f(v)))
    for v in (3., -9., 40., -40.): rec('edge', 'ivexp', (f(v), f(v)))
    for q in ('ivexp', 'ivcos', 'ivsin'):
        rec('edge', q, (z, f(1.))); rec('edge', q, (f(-1.), z))
    for _ in range(3000):
        x = rnd(rng, 5); rec('random points', 'ivexp', (x, x))
        x = rnd(rng, 1)
        for q in ('ivcos', 'ivsin'): rec('random points', q, (x, x))
    for _ in range(3000):
        x, y = rnd(rng, 4), rnd(rng, 4)
        if libmp.mpf_lt(y, x): x, y = y, x
        rec('random intervals', 'ivexp', (x, y))
        x, y = (libmp.mpf_abs(rnd(rng, 1)) for _ in 'ab')
        if libmp.mpf_lt(y, x): x, y = y, x
        if rng.random() < .5: x, y = libmp.mpf_neg(y), libmp.mpf_neg(x)
        for q in ('ivcos', 'ivsin'): rec('random intervals', q, (x, y))
        x, y = f(rng.uniform(1, 1.57)), f(rng.uniform(1.571, 2))
        rec('across pi/2', 'ivsin', (x, y)); rec('across pi/2', 'ivsin', (libmp.mpf_neg(y), libmp.mpf_neg(x)))
    # every call the certificate really makes
    calls = {q: [] for q in FN}
    def spy(q):
        def g(*a):
            r = FN[q](*a); calls[q].append((T.raw(a[0]) if a else None, T.raw(r))); return r
        return g
    for q in FN: setattr(T, q, spy(q))
    out = io.StringIO()
    import os, tempfile
    with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(out): code = T.run('0.1', 540, os.path.join(d, 's.npz'), False)
    for q in FN: setattr(T, q, FN[q])
    last = out.getvalue().strip().splitlines()[-1]; print(last)
    if code or not last.startswith('CERTIFIED'): bad['run'] = [last]
    for q, L in calls.items():
        for x, r in L:
            ok, tight = check(q, x, r); k = ('calls in the run', q); n[k] = n.get(k, 0)+1
            if not (ok and tight): bad.setdefault(k, []).append((x, ok, tight))
    # the checker must reject results that are slightly wrong or too wide
    x = (f(.75), f(.75)); caught = 0; tried = 0
    for q in FN:
        a = None if q == 'ivpi' else x
        lo, hi = T.raw(FN[q]() if a is None else FN[q](T.iv.make_mpf(a)))
        e = libmp.from_man_exp(1, -385); w = libmp.from_man_exp(1, -370)
        for r in ((libmp.mpf_add(lo, e), libmp.mpf_add(hi, e)), (libmp.mpf_sub(lo, e), libmp.mpf_sub(hi, e)), (libmp.mpf_sub(lo, w), hi), (lo, libmp.mpf_add(hi, w))):
            tried += 1; caught += not all(check(q, a, r))
    # inputs outside the stated domain must be refused
    refused = 0; cases = [('ivcos', (f(-1.), f(1.))), ('ivsin', (f(2.5), f(2.5))), ('ivexp', (libmp.finf, libmp.finf)), ('ivexp', (libmp.fnan, libmp.fnan))]
    for q, a in cases:
        try: FN[q](T.iv.make_mpf(a))
        except AssertionError: refused += 1
    print(f'python {sys.version.split()[0]} python-flint {flint.__version__} mpmath {mpmath.__version__} numpy {numpy.__version__}')
    for k, v in n.items(): print(f'{k[0]:17s} {k[1]:6s} checked {v:6d} failed {len(bad.get(k, []))}')
    print(f'planted errors caught {caught} of {tried}; bad inputs refused {refused} of {len(cases)}')
    for k, v in bad.items(): print('FAIL', k, v[:2])
    good = not bad and caught == tried and refused == len(cases)
    print('ALL PASSED' if good else 'FAILED'); return 0 if good else 1

if __name__ == '__main__': sys.exit(main())
