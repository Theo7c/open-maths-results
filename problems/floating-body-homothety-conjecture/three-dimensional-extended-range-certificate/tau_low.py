"""lambda <= L implies t/|K| > T (note, section 5). Exact integers, unit 2^-60, rounded down.  usage: tau_low.py Lnum Lden
K: min h=1 at u0, so 1 <= p <= min(1.8258, 1/z) with z=|y.u0|. Bound: average over z of min_p [ (p^3-(L/z)^3)_+/6 - T p^3/3 + a P2(z) p^5/5 ] > 0."""
import sys
from fractions import Fraction as F
assert __debug__
U=1<<60; PM=F(18258,10000); assert PM*PM>F(10,3)
dn=lambda q:(q.numerator*U)//q.denominator
up=lambda q:-((-q.numerator*U)//q.denominator)
def prop(l,T,N=200,J=40):                       # floats: best a for this T (concave in a, ternary search)
    pts=[]
    for i in range(N):
        z=(i+.5)/N; hi=min(1.8258,1/z); row=[]
        for p in [1+(hi-1)*j/J for j in range(J+1)]+[min(max(l/z,1),hi)]:
            row.append((max(p**3-(l/z)**3,0)/6-T*p**3/3,(1.5*z*z-.5)*p**5/5))
        pts.append(row)
    val=lambda a:sum(min(k+a*q for k,q in r) for r in pts)/N
    x,y=-2.,2.
    for _ in range(35):
        m,n=x+(y-x)/3,y-(y-x)/3
        if val(m)<val(n): x=m
        else: y=n
    return val(x),x
def check(l,T,a,N=1000,J=160):
    assert 0<T<F(1,2) and l>0
    ab=(F(1,6)-T/3); tot=0
    for i in range(N):
        z0,z1=F(i,N),F(i+1,N); hi=min(PM,1/z0) if i else PM
        P=[dn(1+(hi-1)*F(j,J)) for j in range(J)]+[up(hi)]            # integer nodes covering [1,hi]; P[0]=U
        c=[a*(3*z*z-1)/2/5 for z in (z0,z1)]; lo=min(map(dn,c)); th=up((l/z0)**3/6) if i else None
        t3=up(T/3); a3=dn(ab); best=None
        for p0,p1 in zip(P,P[1:]):
            l3=p0*p0*p0>>120; u3=-((-p1*p1*p1)>>120); v=-((t3*u3>>60)+1)
            if i: v=max(v,(a3*l3>>60)-th)
            if lo>=0: q=lo*((p0**5)>>240)>>60
            else: q=lo*(-((-p1**5)>>240))>>60
            v+=q; best=v if best is None or v<best else best
        tot+=best
    return F(tot,N*U)
l=F(int(sys.argv[1]),int(sys.argv[2])); lf=float(l); x,y=.0,.4
for _ in range(14):
    m=(x+y)/2
    if prop(lf,m)[0]>0: x=m
    else: y=m
print("lambda",l,"float limit T %.5f"%x,"ball %.5f"%((1-lf)**2*(2+lf)/4),flush=True)
for d in range(1,8):
    T=F(int(x*10000)-5*d,10000); a=F(round(prop(lf,float(T))[1]*10**5),10**5); s=check(l,T,a)
    print("T",float(T),"a",float(a),"slack %.6f"%float(s),"PROVED" if s>0 else "no",flush=True)
    if s>0: break
