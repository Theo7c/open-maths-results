"""Finite checks of the deterministic lemmas in the proof (k<=4 exhaustive, k=5 lemma 1 exhaustive)."""
import itertools as I, random
def homog(E,J,t): return all(((a,b) in E)==(t=='K') for a,b in I.combinations(J,2))
def covered(E,k,w):
    m=len(w)
    for c in I.combinations_with_replacement(range(k+1),m-1):
        c=(0,)+c+(k,)
        if all(homog(E,range(c[i],c[i+1]),w[i]) for i in range(m)): return True
    return False
def word(E,k): return ''.join('S' if (i,i+1) in E else 'K' for i in range(k-1))
def graphs(k):
    P=list(I.combinations(range(k),2))
    for m in range(2**len(P)): yield {P[i] for i in range(len(P)) if m>>i&1}
n1=0
for k in (3,4,5):
    for E in graphs(k): assert not covered(E,k,word(E,k)); n1+=1
print('Lemma 1 ok on',n1,'ordered graphs, k=3,4,5')
def contains(arc,order,E,k):   # arc(u,v): u->v ; induced ordered copy of B?
    return any(all((arc(s[j],s[i]))==((i,j) in E) for i,j in I.combinations(range(k),2)) for s in I.combinations(order,k))
# Lemma 2: random (k-1)-colourable tournaments with the prescribed ordering avoid B
random.seed(1); n2=0
for k in (3,4):
    for E in graphs(k):
        w=word(E,k)
        for _ in range(20):
            parts=[[(i,j) for j in range(3)] for i in range(k-1)]
            D={}
            V=[v for p in parts for v in p]
            for u,v in I.combinations(V,2):
                f=True if u[0]==v[0] else random.random()<.5
                D[u,v]=f; D[v,u]=not f
            order=[v for p,t in zip(parts,w) for v in (p if t=='S' else p[::-1])]
            assert not contains(lambda a,b:D[a,b],order,E,k); n2+=1
print('Lemma 2 ok on',n2,'random tournaments')
# hyperedge types: + placed increasingly, - placed decreasingly; natural-order graph must be (k-1)-colourable
def chi_le(E,k,c): return any(all(f[a]!=f[b] for a,b in E) for f in I.product(range(c),repeat=k))
n3=0
for k in (3,4,5):
    P=list(I.combinations(range(k),2))
    for E in graphs(k):
        if len(E) in (0,len(P)): continue
        A={(i,j):(i,j) not in E for i,j in P}; A.update({(j,i):not A[i,j] for i,j in P})
        for pos in (lambda i:i, lambda i:k-1-i):
            inv={pos(i):i for i in range(k)}
            arc=lambda u,v:A[inv[u],inv[v]]
            nat={(a,b) for a,b in P if arc(b,a)}
            assert chi_le(nat,k,k-1)
            tau=list(range(k)) if pos(0)==0 else list(range(k))[::-1]
            assert contains(arc,tau,E,k); n3+=1
print('hyperedge types ok:',n3)
# Lemma 4 (gluing): random hyperforests of typed copies on a transitive background are B-free orderable
n4=0
for k,m,rep in ((3,4,60),(4,3,12)):
    P=list(I.combinations(range(k),2))
    for E in graphs(k):
        if len(E) in (0,len(P)): continue
        for _ in range(rep):
            n=1+m*(k-1); lab=list(range(n)); random.shuffle(lab); used=[lab.pop()]; back=set()
            for _ in range(m):
                new=[lab.pop() for _ in range(k-1)]; h=sorted(new+[random.choice(used)]); used+=new
                plus=random.random()<.5
                for i,j in P:
                    u,v=(h[i],h[j]) if plus else (h[k-1-i],h[k-1-j])     # A: u->v iff ij not in E
                    if (i,j) in E: u,v=v,u
                    if u>v: back.add((v,u))
            f=next(f for f in I.product(range(k-1),repeat=n) if all(f[a]!=f[b] for a,b in back))
            arc=lambda u,v:((u,v) not in back) if u<v else ((v,u) in back)
            w=word(E,k); order=[]
            for c in range(k-1):
                p=[v for v in range(n) if f[v]==c]; order+=p if w[c]=='S' else p[::-1]
            assert not contains(arc,order,E,k); n4+=1
print('gluing ok on',n4,'random hyperforest tournaments')
