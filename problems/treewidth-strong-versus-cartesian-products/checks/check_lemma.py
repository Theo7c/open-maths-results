"""Falsification test of Lemma 2 (a matching of diagonals between A and B has at most |S| edges), in the
form m^2 <= |S1||S2| of the first Remark, on random separations of small Cartesian products.
It does not test Theorem 1 or 2. Pure stdlib, single process, stops after the given number of seconds (default 40)."""
import random, time, sys, itertools
T0=time.time(); LIM=float(sys.argv[1]) if len(sys.argv)>1 else 40
rng=random.Random(20261228)
def rg(n,p):
    a=[set() for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if rng.random()<p: a[i].add(j);a[j].add(i)
    return a
def matching(adj):
    mt={}
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if v not in mt or aug(mt[v],seen): mt[v]=u; return True
        return False
    return sum(aug(u,set()) for u in adj)
def val(G,H,A,B):
    """A,B disjoint, no Cartesian edges between them. returns matching, S1, S2, S"""
    S=len(G)*len(H)-len(A)-len(B); adj={};S1=set();S2=set()
    for (g,h) in A:
        l=[(a,b) for a in G[g] for b in H[h] if (a,b) in B]
        if l: adj[(g,h)]=l
        for (a,b) in l: S1.add((g,b));S2.add((a,h))
    return matching(adj),len(S1),len(S2),S
def cart(G,H,v): return [(a,v[1]) for a in G[v[0]]]+[(v[0],b) for b in H[v[1]]]
n=0;tight=0;best=0
while time.time()-T0<LIM:
    G=rg(rng.randint(2,8),rng.choice([.2,.4,.6,.8]));H=rg(rng.randint(2,8),rng.choice([.2,.4,.6,.8]))
    V=[(g,h) for g in range(len(G)) for h in range(len(H))]
    # random partial 2-labelling, greedily maximal, then hill-climb matching^2/(S1*S2)
    lab={}
    q=rng.random()
    for v in rng.sample(V,len(V)):
        c=[x for x in 'AB' if all(lab.get(u,x)==x for u in cart(G,H,v))]
        if c and rng.random()<.95: lab[v]=c[0] if (len(c)==1 or rng.random()<q) else c[1]
    cur=None
    for step in range(40):
        l2=dict(lab)
        if step:
            v=rng.choice(V);x=rng.choice('AB');l2[v]=x
            for u in cart(G,H,v):
                if l2.get(u,x)!=x: del l2[u]
        A={v for v in l2 if l2[v]=='A'};B={v for v in l2 if l2[v]=='B'}
        m,s1,s2,S=val(G,H,A,B); n+=1
        assert m*m<=s1*s2, ("LEMMA FAILS",G,H,A,B)
        assert s1<=S and s2<=S and m<=S
        r=m*m/(s1*s2) if m else 0
        if m>1 and m*m==s1*s2: tight+=1
        if cur is None or r>=cur: cur=r;lab=l2
print("partitions tested",n,"violations 0; tight cases with m>1:",tight,"seconds",round(time.time()-T0,1))
