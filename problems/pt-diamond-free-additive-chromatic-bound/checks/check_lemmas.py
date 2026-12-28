"""Sanity tests of the finite lemmas in proof.md on random diamond-free graphs.
Not part of the proof. One process, about 40 s cap, standard library only."""
import random, time, itertools, sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
T0=time.time(); LIM=40

def gen(n,sizes,tries):
    adj=[set() for _ in range(n)]
    def ok(S):
        # adding clique S keeps the graph diamond-free: check afterwards locally
        new=[(a,b) for a,b in itertools.combinations(S,2) if b not in adj[a]]
        if len(new)!=len(S)*(len(S)-1)//2: return False
        for a,b in new: adj[a].add(b); adj[b].add(a)
        good=True
        W=set(S)
        for s in S: W|=adj[s]
        for v in W:                       # every nbhd must be a disjoint union of cliques
            N=adj[v]
            for x in N:
                c=(adj[x]&N)|{x}
                if any(((adj[y]&N)|{y})!=c for y in c): good=False;break
            if not good: break
        if not good:
            for a,b in new: adj[a].discard(b); adj[b].discard(a)
        return good
    for _ in range(tries):
        ok(random.sample(range(n),min(n,random.choice(sizes))))
    return adj

def lines(adj):
    L=set()
    for v in range(len(adj)):
        if not adj[v]: L.add(frozenset([v]))
        for x in adj[v]: L.add(frozenset((adj[x]&adj[v])|{x,v}))
    return list(L)

def peel(adj,thr,X,m):
    """remaining set after greedy peeling with rule (ii)"""
    X=set(X); ch=True
    while ch:
        ch=False
        for v in list(X):
            if any(len((adj[v]&X)-L)<=m for L in thr[v]): X.discard(v); ch=True
    return X

cnt=dict(graphs=0,F=0,claim2=0,claim2_nontrivial=0,L3=0,L3_nontrivial=0,core=0,core_nonempty=0)
while time.time()-T0<LIM:
    n=random.randint(10,60); adj=gen(n,random.choice([[2,3],[3,4,5],[2,6],[2,2,4,8],[5,6]]),random.randint(5,250))
    Ls=lines(adj); thr=[[L for L in Ls if v in L] for v in range(n)]; cnt['graphs']+=1
    for L in Ls:                          # F1, F2
        for x in range(n):
            if x not in L: assert len(adj[x]&L)<=1
    for a,b in itertools.combinations(Ls,2): assert len(a&b)<=1
    cnt['F']+=1
    X=set(random.sample(range(n),random.randint(5,n)))
    # Lemma 1, Claim 2 (holds without P_t-freeness), thresholds n0, n0/2, ...
    for n0 in (2,3,4,5,6,8):
        D=X; prevA=None; th=n0
        for i in range(5):
            B=[L for L in Ls if len(L&D)>=th]
            D2={v for v in D if sum(v in L for L in B)>=2}; A=D-D2
            if prevA is not None:
                assert len(A)<=len(prevA),(n0,i); cnt['claim2']+=1; cnt['claim2_nontrivial']+=bool(A)
            prevA=A; D=D2; th=th/2
    # L3
    for m in (0,1,2,3):
        L=random.choice(Ls); R=peel(adj,thr,X,m); Y=X-R     # Y is m-peelable
        assert not peel(adj,thr,Y,m)
        W=set(random.sample(sorted(L),random.randint(1,len(L))))
        Y0=Y-W; Ystar=(Y0-L)|(L&(Y0|W))
        assert not peel(adj,thr,Ystar,m+1); cnt['L3']+=1; cnt['L3_nontrivial']+=bool(peel(adj,thr,Ystar,m))
    # L5
    for m in (0,1,2):
        for big in (2,3,4):
            K=set(X); Z=set(); Yl=[]; go=True
            while go:
                go=False
                for v in random.sample(sorted(K),len(K)):
                    if not any(len(L&K)>=big for L in thr[v]): K.discard(v); Z.add(v); go=True
                    elif any(len((adj[v]&K)-L)<=m for L in thr[v]): K.discard(v); Yl.append(v); go=True
            assert all(len(L&Z)<big for L in Ls)
            assert not peel(adj,thr,set(Yl),m)
            for v in K:
                assert any(len(L&K)>=big for L in thr[v]) and all(len((adj[v]&K)-L)>m for L in thr[v])
            cnt['core']+=1; cnt['core_nonempty']+=bool(K)
print("all assertions passed",cnt,round(time.time()-T0,1),"s")
