"""Exact check (integers only) of the two explicit counterexamples in stp2-classification.md:
Pinkus hypothesis on every arrangement ray (faces follow by semicontinuity), and exactness of the row formulas."""
import itertools as I
from fractions import Fraction as F
def chg(s): return sum(a!=b for a,b in zip(s,s[1:]))
sg=lambda a:(a>0)-(a<0)
def null(S,k):
    if k==2: return (-S[0][1],S[0][0])
    a,b=S; return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def hyp(X,Y):
    k=len(X[0]);m=len(Y);n=0
    for S in I.combinations(X+Y,k-1):
        c=null(S,k)
        if not any(c): continue
        n+=1
        x=[sg(sum(p*q for p,q in zip(r,c))) for r in X]; y=[sg(sum(p*q for p,q in zip(r,c))) for r in Y]
        x=[a for a in x if a]; assert x
        if not any(y): assert chg(x)>=m; continue
        for t in I.product(*[(a,) if a else (1,-1) for a in y]):
            assert chg(t)<chg(x) or (chg(t)==chg(x) and t[0]==x[0] and t[-1]==x[-1]),(c,x,y)
    return n
X2=[(1,2),(1,0),(0,1),(2,1)]
print("k=2 m=2 rays",hyp(X2,[(1,4),(4,1)])); print("k=2 m=4 rays",hyp(X2,[(1,4),(2,3),(3,2),(4,1)]))
X3=[(1,0,0),(0,1,0),(-2,-3,-2),(2,2,1)];Y3=[(-1,-2,-2),(0,0,-1)]
print("k=3 m=2 rays",hyp(X3,Y3))
for u in (F(0),F(1),F(7,3)):
    r=[(3-2*u,2-u,u,2*u-2),(2-2*u,2-u,u,2*u-1)]
    for a,y in zip(r,Y3): assert tuple(sum(a[i]*X3[i][j] for i in range(4)) for j in range(3))==y
print("k=3 row formulas exact; minor(2,3)=(2-u)U-u(2-U)=2(U-u)")
for s in I.product((-1,0,1),repeat=3):
    s1,t,u=s; w=[a for a in (s1,t,u,s1,-t,u) if a]; assert chg(w)<=3
print("base (3,4,6): S^- <= 3 on all sign patterns. ALL OK")
