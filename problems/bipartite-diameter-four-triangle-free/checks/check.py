"""Exact integer tests. (1) Theorem 1 on random H (cross distance <= 3) and random G. (2) the ordering claim (2)
on random monotone profiles. (3) control: a diameter-5 tree must violate Theorem 1 for some G. Runs ~26 s."""
import random, itertools, time, sys
from math import prod
random.seed(20261228)
def homs(p,q,NX,adj):           # NX[x] = list of y; sum over maps of Y, product over x of common nbr count
    n=len(adj); tot=0; full=(1<<n)-1
    for ys in itertools.product(range(n),repeat=q):
        r=1
        for S in NX:
            c=full
            for y in S: c&=adj[ys[y]]
            r*=c.bit_count()
            if not r: break
        tot+=r
    return tot
def dstar(p,q,adj):
    n=len(adj); d=[a.bit_count() for a in adj]
    return sum(d[v]**(p-1)*d[u]**(q-1) for u in range(n) for v in range(n) if adj[u]>>v&1)
def crossdist_ok(p,q,NX):       # every x,y at distance <= 3, no isolated vertices
    NY=[{x for x in range(p) if y in NX[x]} for y in range(q)]
    return all(NX) and all(NY) and all(any(NX[x]&NX[c] for c in NY[y]) for x in range(p) for y in range(q))
def randH():
    while True:
        q=random.randint(1,5); p=random.randint(q,q+4); pr=random.uniform(.2,.7)
        NX=[{y for y in range(q) if random.random()<pr} for _ in range(p)]
        if crossdist_ok(p,q,NX): return p,q,NX
def randG(n):
    pr=random.uniform(.15,.8); a=[0]*n; tf=random.random()<.5
    P=list(itertools.combinations(range(n),2)); random.shuffle(P)
    for u,v in P:
        if random.random()<pr and not (tf and a[u]&a[v]): a[u]|=1<<v; a[v]|=1<<u
    return a
def order_ok(p,q,NX):
    # random profile: F(S)=sum_k log-ish decreasing coverage functions, integers
    def prof(k):
        W=[(random.randint(0,9),random.getrandbits(k)) for _ in range(6)]
        return lambda S:-sum(w for w,b in W if any(b>>s&1 for s in S))
    F,K=prof(q),prof(p)
    xs=max(range(p),key=lambda x:F(NX[x])); a=F(NX[xs]); Ss=NX[xs]
    NY=[{x for x in range(p) if y in NX[x]} for y in range(q)]
    y0=max(Ss,key=lambda y:F({y})+max(K({x}) for x in NY[y])); x0=max(NY[y0],key=lambda x:K({x}))
    EX,EY={x0},{y0}; cost=0
    def ex(x):
        nonlocal cost
        P=NX[x]&EY; assert P; cost+=F(P); EX.add(x)
    def ey(y):
        nonlocal cost
        P=NY[y]&EX; assert P; cost+=K(P); EY.add(y)
    if xs not in EX: ex(xs)
    for y in Ss-{y0}: ey(y)
    for y in set(range(q))-Ss:
        c=next(c for c in NY[y] if NX[c]&Ss)
        if c not in EX: ex(c)
        ey(y)
    for x in range(p):
        if x not in EX: ex(x)
    return cost<=(p-1)*F({y0})+(q-1)*K({x0})
T=time.time(); N=0; d4=0; worst=0
while time.time()-T<20:
    p,q,NX=randH(); adj=randG(random.randint(3,7))
    A,B=homs(p,q,NX,adj),dstar(p,q,adj); N+=1
    if not all(any(NX[x]&NX[z] for _ in [0]) for x in range(p) for z in range(p)): d4+=1
    if B: worst=max(worst,A/B)
    if A>B: print("VIOLATION",p,q,NX,adj,A,B); sys.exit(1)
print("Theorem 1:",N,"pairs, 0 violations;",d4,"with some X-pair at distance 4; max ratio",worst)
T=time.time(); N=0
while time.time()-T<5:
    assert order_ok(*randH()); N+=1
print("ordering claim:",N,"random profiles, 0 violations")
# control: two stars K_{1,k}, centres joined by a path of length 3 (p=q=k+2), C5 with a vertex-weighted blow-up
def blow(w):
    b=[i for i,c in enumerate(w) for _ in range(c)]; n=len(b)
    return [sum(1<<j for j in range(n) if (b[i]-b[j])%5 in(1,4)) for i in range(n)]
for k in (4,8,12,20):
    adj=blow([1,1,1,1,12]); n=16; d=[a.bit_count() for a in adj]
    # centres c1,c2, path c1-a-b-c2
    h=sum(d[c1]**k*d[c2]**k*(adj[a]&adj[c2]).bit_count() for c1 in range(n) for a in range(n) if adj[c1]>>a&1 for c2 in range(n))
    r=h/dstar(k+2,k+2,adj); print("control diam 5, k =",k,"hom(H)/hom(D) =",r); assert r>1
