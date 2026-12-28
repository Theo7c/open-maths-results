"""Lemma 2 on small grids, exact integers: noncollinear T in Z^2, f = vertical direction (f not in T):
some nonvertical line meets T in exactly two points. All subsets of a 4x4 grid plus 3000 random subsets of grids up to 6x6."""
import random
from itertools import combinations
def lines(T):
    d={}
    for p,q in combinations(T,2):
        a,b=q[1]-p[1],p[0]-q[0]; k=frozenset(r for r in T if a*(r[0]-p[0])+b*(r[1]-p[1])==0); d[k]=(b==0)
    return d
def ok(T):
    d=lines(T)
    if any(len(k)==len(T) for k in d): return None
    return any(len(k)==2 and not v for k,v in d.items())
G=[(x,y) for x in range(4) for y in range(4)]; c=0
for m in range(3,17):
    for T in combinations(G,m):
        r=ok(T)
        if r is None: continue
        assert r,T; c+=1
R=random.Random(1)
for _ in range(3000):
    w=R.randrange(3,7); H=[(x,y) for x in range(w) for y in range(w)]
    r=ok(R.sample(H,R.randrange(3,len(H)))); assert r is not False; c+=r is True
print("noncollinear sets checked:",c)
