"""Independent check for review 1 of CC-NODIAM. Exact integer distances.
For each space: count lines; for the descent X and for every dl with diam<=2dl check every inequality of
steps 1-5 with the true M (or its normalised form where the proof's constants make it vacuous)."""
import random,sys,time,math
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict,Counter
import numpy as np
def closure(d):
    d=d.copy()
    for m in range(len(d)): d=np.minimum(d,d[:,m:m+1]+d[m:m+1,:])
    return d
def metric(d): return (closure(d)==d).all() and (d+np.eye(len(d),dtype=int)>0).all() and (d==d.T).all()
def lines(d):
    n=len(d); L={}; ids={}
    for u in range(n):
        for v in range(u+1,n):
            x,a,b=d[u,v],d[u],d[v]
            m=(a+b==x)|(x+a==b)|(x+b==a); m[u]=m[v]=True
            L[u,v]=ids.setdefault(m.tobytes(),len(ids))
    masks=[np.frombuffer(k,dtype=bool) for k in ids]
    return L,masks
def maxmatch(E,n):
    import networkx as nx
    return len(nx.max_weight_matching(nx.Graph(E),maxcardinality=True))
def h(r): return 1 if r==0 else 2*3**(r-1)
def descend(d,star,r):
    """literal induction of step 1, returns index list, delta"""
    W=list(range(len(d))); r0=r; tot=len(W); path=0
    while True:
        s=d[np.ix_(W,W)]; pairs=len(W)*(len(W)-1)//2
        c=Counter(s[np.triu_indices(len(W),1)].tolist())
        if 2*sum(m for x,m in c.items() if x>=star)>=pairs: break
        low=sorted(x for x in c if x<star); r=len(low)
        # adversarial: the LAST admissible distance
        ok=[m for m in range(1,r+1) if F(c[low[m-1]],pairs)>F(h(m-1),h(r))]; assert ok
        m=ok[-1]; star=low[m-1]
        deg=(s==star).sum(1); b=int(deg.argmax()); assert deg[b]*h(r)>=(len(W)-1)*h(m-1)
        W=[W[i] for i in range(len(W)) if s[b,i]==star]; path+=1
    s=d[np.ix_(W,W)]; assert s.max()<=2*star and len(W)>=F(tot,h(r0))-r0
    return W,star,path
stat=defaultdict(float)
def check(d,name=None):
    n=len(d); L,masks=lines(d); mu=len(masks); vals=sorted(set(d[np.triu_indices(n,1)].tolist())); k=len(vals); M=max(mu,k*k)
    W,st,p=descend(d,vals[-1]+1,k); assert p>=1 and st in vals
    stat['descent>1']+=p>1
    for dl in vals:
        if vals[-1]>2*dl: continue
        stat['settings']+=1
        gen=defaultdict(list)
        for e,l in L.items(): gen[l,d[e]].append(e)
        # (1) and Lemma 3 for every length >= dl
        for (l,x),E in gen.items():
            if x<dl or len(E)<4: continue
            Q=maxmatch(E,n); stat['maxQ']=max(stat['maxQ'],Q)
            assert Q*Q<=9*M
            if Q>=2*k+2: stat['lemma3 used']+=1; assert mu>=Q*(Q-1)//2; stat['min lines/C(Q,2)']=min(stat.get('min lines/C(Q,2)',9e9),mu/(Q*(Q-1)/2))
            if x>dl: assert Q==len(E)       # step 2: disjoint
        H=(d>dl); eH=int(H.sum())//2; assert eH<=3*k*M**1.5+1e-6; deg=H.sum(1)
        # steps 3-5, all classes (every threshold s0>=2), literal
        by=defaultdict(list); T=0
        for b in range(n):
            P=defaultdict(list)
            for a in range(n):
                if d[a,b]==dl: P[L[min(a,b),max(a,b)]].append(a)
            for c in P.values():
                for x,y in combinations(c,2):
                    assert d[x,y]==2*dl; by[b,L[x,y]].append((x,y,c)); T+=1
        for (b,K),t in by.items():
            pts=[q for x,y,_ in t for q in (x,y)]; assert len(set(pts))==len(pts)
            U=set()
            for x,y,c in t: assert set(np.flatnonzero(masks[K]))&set(c)=={x,y}; U|=set(c)-{x,y}
            assert len(U)==sum(len(c)-2 for *_,c in t)
            stat['keys']+=1; stat['max t']=max(stat['max t'],len(t))
            for x,y,_ in t:
                for v in U: assert H[v,x] or H[v,y]; stat['incid']+=1
            assert len(t)*len(U)<=deg[pts].sum()
    ok=max(mu,k*k)>=n**(12/11)/(67*k**(2/11)*3**(12*k/11)); assert ok
    if name: print(f'{name:34s} n={n:4d} k={k} lines={mu:6d} lines/n^(12/11)={mu/n**(12/11):.3f} lines/n^(4/3)={mu/n**(4/3):.3f}')
def eq(q,l): return l*(1-np.eye(q,dtype=int))
def l1(A,B): return np.kron(A,np.ones_like(B))+np.kron(np.ones_like(A),B)
def linf(A,B): return np.maximum(np.kron(A,np.ones_like(B)),np.kron(np.ones_like(A),B))
def multi(q,p,l=1): return np.where(np.kron(np.eye(q,dtype=int),np.ones((p,p),int))>0,2*l,l)-2*l*np.eye(q*p,dtype=int)
def ultra(br):  # distances 2^i
    D=eq(br[0],1)
    for i,b in enumerate(br[1:],1):
        m=len(D); D=np.where(np.kron(np.eye(b,dtype=int),np.ones((m,m),int))>0,np.kron(np.eye(b,dtype=int),D),2**i)
    return D
def graph(n,E):
    d=np.full((n,n),10**6); np.fill_diagonal(d,0)
    for a,b in E: d[a,b]=d[b,a]=1
    return closure(d)
if __name__=='__main__':
    for q,p in((4,2),(9,3),(16,4),(25,5),(36,6)): check(multi(q,p),f'multipartite {q} parts of {p}')
    for br in((3,3),(3,3,3),(2,2,2,2,2),(4,4,4),(2,3,4,3)): check(ultra(br),f'ultrametric 2^i {br}')
    for q,l,r,m in((5,2,2,4),(8,1,3,3),(6,2,4,6),(12,1,1,4),(6,3,1,8)): check(l1(eq(q,l),eq(r,m)),f'l1 K{q}*{l} x K{r}*{m}')
    check(l1(l1(eq(4,1),eq(4,1)),eq(4,1)),'Hamming H(3,4)'); check(l1(l1(l1(eq(3,1),eq(3,1)),eq(3,1)),eq(3,2)),'l1 K3^3 x 2K3')
    for q,p in((9,3),(16,4)): check(linf(multi(q,p),eq(2,2)),f'linf multipartite {q},{p} x 2K2'); check(l1(multi(q,p),eq(2,2)),f'l1 multipartite {q},{p} x 2K2')
    for a in(1,2,3): # chain of multipartites joined at distance a+...: blow-up of a path of parts
        P=np.abs(np.subtract.outer(range(a+1),range(a+1))); B=np.kron(P,np.ones((16,16),int)); d=np.where(B>0,B,np.kron(np.eye(a+1,dtype=int),multi(8,2)))
        check(closure(d),f'path of {a+1} multipartites')
    print(dict(stat)); rng=random.Random(11); t0=time.time(); c=0
    while time.time()-t0<float(sys.argv[1]):
        n=rng.randint(4,22); typ=rng.randrange(4)
        if typ==0:
            v=[rng.randint(1,8) for _ in range(rng.randint(1,4))]; d=np.zeros((n,n),int)
            for a,b in combinations(range(n),2): d[a,b]=d[b,a]=rng.choice(v)
            d=closure(d)
        elif typ==1:
            p=rng.random()*.6; E=[(rng.randrange(i),i) for i in range(1,n)]+[e for e in combinations(range(n),2) if rng.random()<p]; d=graph(n,E)
        elif typ==2:  # perturbed blow-up of a small space
            m=rng.randint(2,5); B=np.zeros((m,m),int)
            for a,b in combinations(range(m),2): B[a,b]=B[b,a]=rng.choice([1,2,3,4])
            pt=[rng.randrange(m) for _ in range(n)]; ins=rng.choice([1,2,4,8]); d=np.zeros((n,n),int)
            for a,b in combinations(range(n),2): d[a,b]=d[b,a]=ins if pt[a]==pt[b] else B[pt[a],pt[b]]
            d=closure(d)
        else:
            q=rng.randint(3,7); d=l1(eq(q,rng.randint(1,4)),eq(rng.randint(2,3),rng.randint(1,6)))
            keep=rng.sample(range(len(d)),max(4,int(len(d)*.8))); d=d[np.ix_(keep,keep)]
        assert metric(d); check(d); c+=1
    print('random',c,dict(stat),'no failure')
    # constants, exact
    assert F(12*2,1366)<=F(9,1024)*2 and 12*F(1,1366)<=F(9,1024)
    C=F(4*1366*1024*16384,9); print('final constant',float(C),'^(2/11)=',float(C)**(2/11)); assert C<=F(102*10**8)
    assert C**2<67**11 and 96**2>=0
    print('cases: 512^(2/3)=%.3f 96^(2/3)=%.3f'%(512**(2/3),96**(2/3)),'12 ln3*.075=%.5f'%(12*math.log(3)*.075))
