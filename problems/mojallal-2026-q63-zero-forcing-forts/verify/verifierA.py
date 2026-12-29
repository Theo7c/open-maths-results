"""Verifier A (pure standard library). Reads only an edge list and a claimed packing.
Z: exhaustive over subsets below the claimed size. Z*: exact Fractions certificate. ft: frontier DP over a vertex order,
tracking for each frontier vertex its label (none/A/B) and capped neighbour counts in A and B."""
import json,sys
from fractions import Fraction as Fr
from itertools import combinations
def adj(n,E):
    A=[set() for _ in range(n)]
    for a,b in E:
        assert type(a) is type(b) is int and 0 <= a < n and 0 <= b < n
        assert a!=b and b not in A[a]; A[a].add(b);A[b].add(a)
    return A
def closure(A,S):
    S=set(S);ch=True
    while ch:
        ch=False
        for u in list(S):
            w=A[u]-S
            if len(w)==1:S|=w;ch=True
    return S
def Z(A):
    n=len(A)
    for k in range(n+1):
        for S in combinations(range(n),k):
            if len(closure(A,S))==n:return k,S
def is_fort(A,F):
    F=set(F);return bool(F) and all(len(A[v]&F)!=1 for v in range(len(A)) if v not in F)
def two_disjoint_forts(A,order=None):
    """True iff two disjoint forts exist."""
    n=len(A);order=order or list(range(n));pos={v:i for i,v in enumerate(order)}
    last=[max([pos[v]]+[pos[u] for u in A[v]]) for v in range(n)]
    states={((),False,False)}   # sorted tuple of (vertex,label,ca,cb)
    for i,v in enumerate(order):
        new=set()
        for fr,ha,hb in states:
            for lab in (0,1,2):
                ca=cb=0;out=[]
                for (u,l,a,b) in fr:
                    if u in A[v]:
                        if l==1:ca=min(2,ca+1)
                        if l==2:cb=min(2,cb+1)
                        if lab==1:a=min(2,a+1)
                        if lab==2:b=min(2,b+1)
                    out.append((u,l,a,b))
                out.append((v,lab,ca,cb));keep=[];good=True
                for (u,l,a,b) in out:
                    if last[u]==i:
                        if (l!=1 and a==1) or (l!=2 and b==1):good=False;break
                    else:keep.append((u,l,0 if l==1 else a,0 if l==2 else b))
                if good:new.add((tuple(keep),ha or lab==1,hb or lab==2))
        states=new
    return any(ha and hb for _,ha,hb in states)
def main(p):
    if not __debug__: raise SystemExit("Verification requires assertions. Disable Python optimization.")
    g=json.load(open(p));n=g['n'];A=adj(n,g['edges'])
    print('n',n,'m',len(g['edges']),'maxdeg',max(map(len,A)),'connected',end=' ')
    seen={0};st=[0]
    while st:
        for u in A[st.pop()]-seen:seen.add(u);st.append(u)
    print(len(seen)==n)
    k,S=Z(A);print('Z =',k,S)
    tot=Fr(0);load=[Fr(0)]*n
    for F,w in g['packing']:
        assert all(type(v) is int and 0 <= v < n for v in F), "invalid fort vertex"
        w=Fr(w);assert w>0 and len(set(F))==len(F) and is_fort(A,F);tot+=w
        for v in F:load[v]+=w
    assert max(load)<=1;print('packing total',tot,'max load',max(load),'forts',len(g['packing']))
    t=two_disjoint_forts(A);print('two disjoint forts exist:',t)
    if tot!=k or k<=2 or t: raise SystemExit('Counterexample not verified')
    print('COUNTEREXAMPLE VERIFIED')
if __name__=='__main__':main(sys.argv[1])
