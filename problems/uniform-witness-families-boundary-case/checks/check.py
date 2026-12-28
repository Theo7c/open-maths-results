"""Sanity tests (s=2,d=3) of every deterministic rule used in PROOF.md, on real 2-witness families.
Families: random maximal, two-star (all m), perturbed two-star/star, and the K5-type family found by local.py."""
import itertools as I, random, sys, time
from math import comb
from collections import defaultdict
fs=frozenset
def pairs(F): return [fs(p) for p in I.combinations(sorted(F),2)]
def links(Fam):
    L=defaultdict(list)
    for F in Fam:
        for B in pairs(F): L[B].append(F-B)
    return L
def wits(F,L): return [B for B in pairs(F) if all(S&(F-B) for S in L[B])]
def grow(n,start,rnd):
    Fam=set(start); allS=[fs(c) for c in I.combinations(range(1,n+1),4)]; rnd.shuffle(allS)
    L=links(Fam); W={F:set(wits(F,L)) for F in Fam}
    if any(not w for w in W.values()): return None
    for G in allS:
        if G in Fam: continue
        hit=[(F,F&G) for F in Fam if len(F&G)==2]
        if any(W[F]=={B} for F,B in hit): continue
        wG=set(pairs(G))-{B for _,B in hit}
        if not wG: continue
        for F,B in hit: W[F].discard(B)
        Fam.add(G); W[G]=wG
    return Fam
def check(n,Fam,st):
    L=links(Fam); V=range(1,n+1)
    deg=defaultdict(list)
    for F in Fam:
        for A in I.combinations(sorted(F),3): deg[fs(A)].append(F)
    W={F:wits(F,L) for F in Fam}; assert all(W.values())
    star={}
    for B,l in L.items():
        c=fs.intersection(*l)
        if c: star[B]=min(c)
        else:                                          # Lemma 1
            assert sum(1 for S in I.combinations([v for v in V if v not in B],2) if all(set(S)&x for x in l))<=4
    for F in Fam:                                       # star witness => private triple
        for B in W[F]:
            if B in star: assert len(deg[F-{star[B]}])==1
    for T,T2 in I.combinations(star,2):                 # Lemma 2 (conflict)
        if len(T&T2)==1 and star[T]!=star[T2] and star[T] not in T2 and star[T2] not in T: assert not deg.get(T|T2); st['conf']+=1
    trip=[fs(A) for A in I.combinations(V,3)]
    for o in V:
        F0=[F for F in Fam if o not in F]
        M={A for A in trip if o not in A and A|{o} not in Fam}
        AF={}
        for F in F0:
            p=[A for A in map(fs,I.combinations(sorted(F),3)) if len(deg[A])==1]
            if p: AF[p[0]]=F
        P=set(AF); assert P<=M
        Ex=M-P; Fp=[F for F in F0 if F not in AF.values()]
        assert len(Fam)-comb(n-1,3)==len(Fp)-len(Ex)    # identity
        for F in Fp:
            for B in W[F]:
                assert B not in star
                S=F-B; cnt0=0
                for z in V:
                    if z==o or z in F: continue
                    E=B|{z}; assert E in M
                    if E in Ex: continue
                    F2=AF[E]; w=F2-E; assert w<=S; st['F2']+=1
                    ok=False
                    for B2 in W[F2]:
                        if z not in B2: cnt0+=1; continue
                        for T,x in star.items():
                            if x==o and z in T and len(T&F2)==1:
                                assert (B2|T) in Ex; st['loss']+=1
                assert cnt0<=4*3+2*2*3
if __name__=="__main__":
    seed=int(sys.argv[1]); rnd=random.Random(seed); st=defaultdict(int); t=time.time(); best=defaultdict(int); num=0
    while time.time()-t<45:
        n=rnd.choice([7,8,9,10]); V=range(3,n+1); m=rnd.randint(4,n-1)
        two=[fs((1,2)+a) for a in I.combinations(V,2)]+[fs((1 if sum(x<=m for x in A)>=2 else 2,)+A) for A in I.combinations(V,3)]
        k5=[fs(A) for A in I.combinations(range(1,n+1),4) if 1 in A and not(2 in A and sum(x>=5 for x in A)>=2)]+[fs((2,3,4,v)) for v in range(5,n+1)]
        base=rnd.choice([[],two,k5,[fs((1,)+A) for A in I.combinations(range(2,n+1),3)]])
        keep=rnd.choice([1,.97,.9,.7]); start=[F for F in base if rnd.random()<keep]
        rnd.shuffle(start); core=[fs(c) for c in I.combinations(rnd.sample(range(1,n+1),5),4)] if rnd.random()<.5 else []
        s0=core
        Fam=grow(n,s0,rnd) if not start else None
        if start:
            # greedy: insert core first, then the shuffled base, then everything
            class R: 
                def shuffle(self,l): rnd.shuffle(l); b=set(start); l.sort(key=lambda F:F not in b)
            Fam=grow(n,s0,R())
        if Fam is None: continue
        check(n,Fam,st); num+=1; best[n]=max(best[n],len(Fam)-comb(n-1,3))
    print(seed,num,'families; max |F|-C(n-1,3) by n:',dict(best),dict(st))
