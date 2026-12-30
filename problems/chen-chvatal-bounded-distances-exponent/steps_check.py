"""Checks steps 1 (descent), 3 and 5 (local facts) of PROOF.md on random and structured spaces."""
import random,sys,time
from itertools import combinations
def col(x,y,z): return x+y==z or x+z==y or y+z==x
def line(d,u,v): return frozenset(w for w in range(len(d)) if w in(u,v) or col(d[u][v],d[u][w],d[v][w]))
def h(r): return 1 if r==0 else 2*3**(r-1)
def descent(d,W,ds,rng):
    r=len(ds); star=2*max(ds); W=list(W); n0=len(W); r0=r
    while True:
        pr=list(combinations(W,2)); big=sum(d[a][b]>=star for a,b in pr)
        if 2*big>=len(pr): break
        low=[x for x in ds if x<star]; r=len(low)
        for m,x in enumerate(low,1):
            if sum(d[a][b]==x for a,b in pr)*h(r)>h(m-1)*len(pr): break
        else: raise AssertionError('descent')
        b=max(W,key=lambda b:sum(d[b][a]==x for a in W if a!=b))
        W=[a for a in W if a!=b and d[a][b]==x]; star=x
    assert all(d[a][b]<=2*star for a,b in combinations(W,2)) and len(W)>=n0/h(r0)-r0
    return W,star
def facts(d):
    n=len(d); L={p:line(d,*p) for p in combinations(range(n),2)}; g=lambda u,v:L[min(u,v),max(u,v)]; keys=inc=0
    for dl in {d[a][b] for a,b in L}:
        if max(map(max,d))>2*dl: continue
        for b in range(n):
            P={}
            for a in range(n):
                if a!=b and d[a][b]==dl: P.setdefault(g(a,b),[]).append(a)
            by={}
            for c in P.values():
                for x,y in combinations(c,2):
                    assert d[x][y]==2*dl; by.setdefault(g(x,y),[]).append((x,y,c))
            for M,t in by.items():
                keys+=1; assert len({tuple(c) for *_,c in t})==len(t)
                for *q,c in t: assert M&set(c)==set(q)
                for *_,c in t:
                    for v in set(c)-M:
                        for x,y,_ in t: inc+=1; assert d[v][x]>dl or d[v][y]>dl
    return keys,inc,len(set(L.values()))
def metric(d): return all(d[a][b]+d[b][c]>=d[a][c] and d[a][c]+d[c][b]>=d[a][b] and d[a][b]+d[a][c]>=d[b][c] for a,b,c in combinations(range(len(d)),3))
def grid(q,l,x): return [[0 if (i,u)==(j,v) else 2*l if i==j else l-x if u==v else l+x for j in range(q) for v in range(q)] for i in range(q) for u in range(q)]
def multi(q,p,l): return [[0 if (i,u)==(j,v) else 2*l if i==j else l for j in range(q) for v in range(p)] for i in range(q) for u in range(p)]
rng=random.Random(5); K=I=0
for nm,d in [('grid',grid(q,l,x)) for q in(3,4,5) for l,x in((3,1),(4,1),(5,2))]+[('multi',multi(q,p,l)) for q,p in((4,3),(6,3),(5,5)) for l in(1,2)]:
    assert metric(d); r=facts(d); print(nm,len(d),'keys,incidences,lines',r)
t0=time.time(); c=0
while time.time()-t0<float(sys.argv[1]):
    # few classes blown up, plus random noise, repaired by shortest paths
    n=rng.randint(8,16); top=rng.choice([2,4,6,8]); vals=rng.sample(range(1,top+1),min(top,rng.randint(1,4)))+[top]
    part=[rng.randrange(max(2,n//3)) for _ in range(n)]
    d=[[0]*n for _ in range(n)]
    for a,b in combinations(range(n),2): d[a][b]=d[b][a]=top if part[a]==part[b] else (top//2 if rng.random()<.8 else rng.choice(vals))
    for m in range(n):
        for a in range(n):
            for b in range(n): d[a][b]=min(d[a][b],d[a][m]+d[m][b])
    k,i,_=facts(d); K+=k; I+=i; c+=1
    descent(d,range(n),sorted({d[a][b] for a,b in combinations(range(n),2)}),rng)
print('random spaces',c,'keys',K,'incidences',I,'no failure')
