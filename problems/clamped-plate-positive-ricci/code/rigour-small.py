"""Exact checks (Python Fractions) of the small ordinary-rounding steps left in the V<=1/2 programs (RIGOUR-INVENTORY.md, section 4)."""
if not __debug__: raise SystemExit('never run with python -O')
import sys; sys.dont_write_bytecode=True
from fractions import Fraction as F
from math import sqrt
import importlib
# 1. l-cert.py: each decimal constant enters as a double on the hard side: targets and subtracted terms too large, exclusions weaker, range ends outside
for s in('1.05','2.1','2.04','1.59','5.2','4.7'): assert F(float(s))>=F(s),s
assert F(5.2)>=F('5.2') and F(2.1)>=2*F('1.05')
# 2. d-box2.py = m-box.py box0, chart A: with the DOUBLES U1, k, g2 it returns, m y1 h^2-(m+2)h+c0<0 exactly, for the largest U; the first zero of that parabola is then below h, as roundD-notes.md needs
b=importlib.import_module('d-box2'); c=importlib.import_module('m-box'); cnt=0
for n in range(4,21):
    for y1 in (2.,)+((n/6,) if n>=12 else ()):
        for x in(b,c):
            r=x.box0(float(n),float(n),'A',0,1,0,y1); U=F(float(r[0][1])); k=F(float(r[3][1])); g=F(float(r[4][1])); m=F(n+2); Y=F(y1); assert 2*F(n)*(n+1)*U*U>=1
            for h,c0 in((k,2*(1-n*U)/m+m*U),(g,m*U-(1+n*U)/m)): assert m*Y*h*h-(m+2)*h+c0<0,(n,y1); cnt+=1
            assert F(float(-r[4][0]))>=2*(1+n*U)/(m*(m+1))      # lower end of the gamma_2 range with the factor 1.05
# 3. Y(n) of d-all.py and m-all.py: at the returned Y the inequality (1-n/Y)/(n+2) > n/Y+sqrt((1+n/Y)/Y) holds exactly (squares compared)
    q=n+1.
    while (1-n/q)/(n+2)<=1.01*(n/q+sqrt((1+n/q)/q)): q*=1.001
    Y=F(q); t=(1-n/Y)/(n+2)-n/Y; assert t>0 and t*t>(1+n/Y)/Y,n
    assert F(6*(n+2)**2/n)*(1+F(1,10**15))>=F(6*(n+2)**2,n)      # Km: any positive number may be used, the same double is used on both sides
# 4. u-cert.rs limits
assert F(.70711)**2>F(1,2) and all(F(39,100)<F(n,2*n+2) for n in range(4,21)) and 1-1/F('4.75')<F(81,100)
print('rigour-small: ALL OK, parabolas checked',cnt)
