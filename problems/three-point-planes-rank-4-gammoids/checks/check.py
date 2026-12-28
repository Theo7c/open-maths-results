"""Random tests for three-point planes in rank-4 gammoids: usage check.py SEED SECONDS.
Gammoid on V: vectors v = sum a_vw w (w out-neighbour), sinks X = unit basis, random weights mod p.
(Random weights mod a 61-bit prime: wrong with negligible probability, not a certificate.)"""
import random, sys, time
from itertools import combinations
from collections import Counter
P=(1<<61)-1
seed=int(sys.argv[1]); T=float(sys.argv[2]); rnd=random.Random(seed)
def vectors(N,r,out):
    # solve (I-A) Y = [boundary]; rows: vertices, first r vertices are sinks
    M=[]
    for v in range(N):
        row=[0]*(N+r); row[v]=1
        if v<r: row[N+v]=1
        else:
            for w in out[v]: row[w]=(row[w]-rnd.randrange(1,P))%P
        M.append(row)
    for c in range(N):
        k=next((i for i in range(c,N) if M[i][c]),None)
        if k is None: return None
        M[c],M[k]=M[k],M[c]; inv=pow(M[c][c],-1,P); M[c]=[x*inv%P for x in M[c]]
        for i in range(N):
            if i!=c and M[i][c]:
                f=M[i][c]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[c])]
    return [tuple(M[v][N:]) for v in range(N)]
def rank(vs):
    vs=[list(v) for v in vs]; rk=0
    if not vs: return 0
    for c in range(len(vs[0])):
        k=next((i for i in range(rk,len(vs)) if vs[i][c]),None)
        if k is None: continue
        vs[rk],vs[k]=vs[k],vs[rk]; inv=pow(vs[rk][c],-1,P)
        for i in range(rk+1,len(vs)):
            if vs[i][c]:
                f=vs[i][c]*inv%P; vs[i]=[(x-f*y)%P for x,y in zip(vs[i],vs[rk])]
        rk+=1
        if rk==len(vs): break
    return rk
def flats(vs,k):
    res=set(); n=len(vs)
    for S in combinations(range(n),k):
        if any(set(S)<=F for F in res): continue
        if rank([vs[i] for i in S])<k: continue
        res.add(frozenset(i for i in range(n) if i in S or rank([vs[j] for j in S]+[vs[i]])==k))
    return res
def simplify(vs):
    o=[]
    for v in vs:
        if any(v) and all(rank([v,w])==2 for w in o): o.append(v)
    return o
st=Counter(); t0=time.time()
def test(vs,r):
    vs=simplify(vs); n=len(vs)
    if rank(vs)<r: st['lowrank']+=1; return
    L=[F for F in flats(vs,2) if len(F)>2]
    slack=n-r-sum(len(F)-2 for F in L)
    assert slack>=0,('LEMMA1 FAILS',vs)
    st[f'r{r} lemma1 slack {"0" if slack==0 else ">0"}']+=1
    if r!=4: return
    h=min(sum(v in F for F in L) for v in range(n)); assert h<=2; st[f'min long lines through a point = {h}']+=1
    has3=any(len(F)==3 for F in flats(vs,3))
    two=any(len(A)+len(B)==n and not A&B for A,B in combinations(L,2))
    assert has3!=two,('CONJECTURE FAILS',vs)
    st['two skew lines' if two else 'has 3-point plane']+=1
def cyc():
    # strict gammoid: k-cycle, each cycle vertex also -> a sink; every point can lie on >=2 long lines
    k=rnd.choice([8,9,10]); s=[i%4 for i in range(k)]; rnd.shuffle(s)
    out=[[] for _ in range(4)]+[[4+(i+1)%k,s[i]] for i in range(k)]
    v=vectors(4+k,4,out)
    if v: st['cycle family']+=1; test(v,4)
while time.time()-t0<T:
    if rnd.random()<.1: cyc(); continue
    r=rnd.choice([3,4,4,4]); N=rnd.randrange(r+4,16); lim=rnd.choice([2,2,3])
    out=[[] if v<r else rnd.sample([w for w in range(N) if w!=v],rnd.choice([2]*3+[lim])) for v in range(N)]
    vs=vectors(N,r,out)
    if vs is None: continue
    st['cyclic digraph allowed']+=1
    test(vs,r)                                   # strict
    keep=rnd.sample(range(N),rnd.randrange(r+3,N+1)); test([vs[i] for i in keep],r)   # non-strict
print(seed,dict(st))
