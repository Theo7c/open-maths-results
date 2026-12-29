"""Exact and numerical checks for NOTE.md.  python check.py
Laurent polynomials in z are dicts {power: Fraction}; z = deck translation.
"""
from fractions import Fraction as F
import random, math
import numpy as np
from scipy.optimize import least_squares

def response(edges, nb, ni):
    """edges (i,j,k,c): conductance c from lift 0 of i to lift k of j. Vertices 0..nb-1 boundary.
    The interior block must have no winding (true here). Returns {(i,j): {k: value}}."""
    N = nb+ni
    K = [[{} for _ in range(N)] for _ in range(N)]
    def add(i,j,k,v): K[i][j][k] = K[i][j].get(k,F(0))+v
    for i,j,k,c in edges:
        add(i,j,k,c); add(j,i,-k,c); add(i,i,0,-c); add(j,j,0,-c)
    for p in range(N-1, nb-1, -1):          # eliminate interior vertices one at a time
        piv = K[p][p]; assert set(k for k,v in piv.items() if v) == {0}
        d = piv[0]
        for i in range(p):
            for j in range(p):
                for a,u in list(K[i][p].items()):
                    for b,v in list(K[p][j].items()):
                        add(i,j,a+b,-u*v/d)
    return {(i,j): {k:v for k,v in sorted(K[i][j].items()) if v} for i in range(nb) for j in range(nb)}

# a=0, b=1.  N(2), n=1: interior w=2.  G5: interior w'=2, w''=3.
def N2(C1,C2,D1,D2): return response([(0,2,0,C1),(0,2,1,C2),(1,2,0,D1),(1,2,1,D2)],2,1)
def G5(c1,c2,d1,d2,x): return response([(0,2,0,c1),(1,2,0,d1),(0,3,1,c2),(1,3,1,d2),(2,3,0,x)],2,2)
def disc(L):
    ab = L[0,1]; return ab[0]**2-4*ab[1]*ab[-1]

one=F(1)
A=G5(one,one,one,one,F(8)); B=N2(F(4,3),F(2,3),F(4,3),F(2,3)); B2=N2(F(2,3),F(4,3),F(2,3),F(4,3))
print("G5(1,1,1,1,8) =",{k:{p:str(v) for p,v in d.items()} for k,d in A.items()})
assert A==B==B2; print("equal to N(2) responses with (4/3,2/3,4/3,2/3) and (2/3,4/3,2/3,4/3): OK")

rng=random.Random(1); r=lambda:F(rng.randint(1,60),rng.randint(1,60))
for _ in range(3000):
    c1,c2,d1,d2,x=[r() for _ in range(5)]
    assert disc(G5(c1,c2,d1,d2,x))>0
    D=(c1+d1+x)*(c2+d2+x)-x*x
    p=c1*d1; q=c2*d2; s=c1+c2+d1+d2
    # A0^2-4A+A- = [(p(c2+d2)+q(c1+d1)+x(p+q))^2-4x^2pq]/D^2
    assert disc(G5(c1,c2,d1,d2,x))==((p*(c2+d2)+q*(c1+d1)+x*(p+q))**2-4*x*x*p*q)/D**2
    C1,C2,D1,D2=[r() for _ in range(4)]
    S=C1+C2+D1+D2; assert disc(N2(C1,C2,D1,D2))==((C1*D1-C2*D2)/S)**2
    D2=C1*D1/C2;  assert disc(N2(C1,C2,D1,D2))==0
print("3000 random: disc(G5)>0; disc(N2)=((C1D1-C2D2)/S)^2; =0 on C1D1=C2D2: OK")

# Absorption lemma, any n: push a parallel edge of weight s once round N(2), solve s-M(s)=x.
def push(s,a,b,c,d):
    """edge s joins L_0 and R_0 (the faces beside the column). Interior ring vertices M_i, i mod n:
    M_i has edges a_i to L_i, c_i to R_i, b_i to L_{i+1}, d_i to R_{i+1}. Pushes the edge once round.
    Triangle (L_i,R_i,M_i)=(s,a_i,c_i) -> star -> triangle through M_i ... -> edge (L_{i+1},R_{i+1})."""
    a,b,c,d=map(list,(a,b,c,d))
    for i in range(len(a)):
        # Delta->Y: conductances: s=LR, a=LM, c=RM ; star centre V with legs lL,lR,lM
        T=s*a[i]+s*c[i]+a[i]*c[i]
        lL,lR,q=T/c[i],T/a[i],T/s
        a[i],c[i]=lL,lR             # V takes the upper edges, M_i keeps the lower ones, q joins V-M_i
        # Y->Delta at M_i with legs q,b_i,d_i
        S=q+b[i]+d[i]
        s,b[i],d[i]=b[i]*d[i]/S,q*b[i]/S,q*d[i]/S
    return s,a,b,c,d

def symbol(a,b,c,d,x,z):
    n=len(a); K=np.zeros((3*n,3*n),complex)   # L_i, R_i, M_i
    def e(i,j,k,w):
        K[i,j]+=w*z**k; K[j,i]+=w*z**(-k); K[i,i]-=w; K[j,j]-=w
    for i in range(n):
        e(2*n+i,i,0,a[i]); e(2*n+i,n+i,0,c[i])
        k=1 if i==n-1 else 0
        e(2*n+i,(i+1)%n,k,b[i]); e(2*n+i,n+(i+1)%n,k,d[i])
    e(0,n,0,x)
    A=K[:2*n,:2*n]-K[:2*n,2*n:]@np.linalg.solve(K[2*n:,2*n:],K[2*n:,:2*n]); return A
worst=0
npr=np.random.default_rng(2)
for t in range(300):
    n=1+t%5; a,b,c,d=np.exp(npr.normal(size=(4,n))); x=math.exp(npr.normal()*1.5)
    lo,hi=x,x+1
    while hi-push(hi,a,b,c,d)[0]<x: hi*=2
    for _ in range(200):
        m=(lo+hi)/2
        if m-push(m,a,b,c,d)[0]<x: lo=m
        else: hi=m
    s,a2,b2,c2,d2=push(hi,a,b,c,d)
    assert min(a2+b2+c2+d2)>0
    for th in (0.,.7,2.,3.1):
        z=np.exp(1j*th); worst=max(worst,abs(symbol(a,b,c,d,x,z)-symbol(a2,b2,c2,d2,0,z)).max())
print("absorption, 300 random, n=1..5: positive N(2) with same response, max abs error",worst)
