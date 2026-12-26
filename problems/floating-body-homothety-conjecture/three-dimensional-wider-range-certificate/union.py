"""Exact union check. Re-verifies nothing: reads PASS lines of out/verify_all.out and COVERED lines of out/t_*.out"""
import re,glob
from fractions import Fraction as F
z=[tuple(map(F,m)) for m in re.findall(r"PASS lam \[(\S+), (\S+)\] Dm (\S+)",open("out/verify_all.out").read())]
t=[tuple(F(int(x),d) for x,d in zip(m,(1000,1000,200))) for f in glob.glob("out/t_*.out") for m in re.findall(r"lam \[(\d+),(\d+)\]/1000 D \[(\d+),366\]/200: COVERED",open(f).read())]
FULL=F(9129,5000); assert FULL**2>=F(10,3)
P=sorted({x for a in z+t for x in a[:2]}); good=[]
for a,b in zip(P,P[1:]):
    dz=max([D for x,y,D in z if x<=a and b<=y],default=F(1)); dt=min([D for x,y,D in t if x<=a and b<=y],default=F(9))
    good.append((a,b,"zonal" if dz>=FULL else "both" if dz>=dt else None))
for kind in (("zonal",),("zonal","both")):
    I=[]
    for a,b,k in good:
        if k in kind:
            if I and I[-1][1]==a: I[-1][1]=b
            else: I.append([a,b])
    print(kind,[(float(a),float(b)) for a,b in I])
