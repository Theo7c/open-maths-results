"""Repeatable check of the hand-size numbers in proof.md. Evidence, not a proof (the limit argument is not tested).
Run: python check.py   (any Python with mpmath)"""
from mpmath import mp, mpf, pi, sqrt, besseljzero
mp.dps = 30
for n in list(range(2, 13)) + [20, 50]:
    j = besseljzero(mpf(n)/2 - 1, 1)
    assert j**2 > 2*n*sqrt(mpf(n)/2 + 1) > pi**2*n/4, n          # Rayleigh bound and width window
    assert pi/j < 2/sqrt(n)
print("Bessel bound and width window: OK for n = 2..12, 20, 50")
w, L, t1, t2 = mpf(4)/3, 100, mpf('0.90'), mpf('0.95')
tau = 2*w**2/4
j = besseljzero(0, 1)
lam = pi**2/w**2 + pi**2/L**2
area = mpf('0.1')*w*L/pi
assert tau < t1 < t2 < 1 and w**2/8 < t1/4
assert lam < mpf('5.56') < 4*sqrt(2) < j**2
assert abs(area - 40/(3*pi)) < mpf('1e-25') and area > mpf('4.2') > pi + 1
print("Planar values: OK  tau=%s lambda_1(S)=%s j^2=%s ellipse area=%s" % tuple(mp.nstr(x, 6) for x in (tau, lam, j**2, area)))
