"""Reads p-log-*.txt: checks that the accepted boxes join without gaps from rho=1.171 to rho=.03 and prints the fraction range. (It does not redo the boxes: p-run.py does.)"""
import glob,importlib; from decimal import Decimal as D; B=importlib.import_module('p-ball'); mp=B.mp
bx=[l.split() for f in sorted(glob.glob('p-log-*.txt')) for l in open(f) if l.startswith('OK')]
bx.sort(key=lambda t:-D(t[1])); assert D(bx[0][1])==D('1.171') and D(bx[-1][2])==D('0.03')
for a,b in zip(bx,bx[1:]): assert D(a[2])==D(b[1]),(a,b)
fr=lambda r:1-B.V(B.I(B.mpf(r)))/B.VT
print("boxes",len(bx),"no gaps; min margin",min(float(t[6]) for t in bx),"; fraction from <=",mp.nstr(B.hi(fr('1.171')),8),"to 1-",mp.nstr(1-B.lo(fr('.03')),4),"; seconds",round(sum(float(t[-1]) for t in bx)))
