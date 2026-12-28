"""Exact check of the bad 2-fold cover of H = theta(2,2,3,3) (standard library only, no search).
H: branch vertices x,w (lists of 6, choose 2); y1,y2 adjacent to both; paths x-u1-v1-w, x-u2-v2-w.
All degree-2 vertices have lists of 4, choose 2. Then the same check on the whole graph G for a=3."""
from itertools import combinations as C, product
A,B,Cc,D,E,F=range(6)
alpha={1:Cc,2:A,3:B,4:D}; beta={2:D,3:A,4:B,6:E}      # through u_i - v_i
s3={3:A,4:B,5:F,6:E};     s4={1:Cc,2:D,5:E,6:F}       # through y_i
V={'x':6,'w':6,'y1':4,'y2':4,'u1':4,'v1':4,'u2':4,'v2':4}
M=[]                                                  # cover edges ((vertex,colour),(vertex,colour))
for y,s in (('y1',s3),('y2',s4)):
    for i,(c,d) in enumerate(s.items()): M+=[(('x',c-1),(y,i)),(('w',d),(y,i))]
for k,s in (('1',alpha),('2',beta)):
    for i,(c,d) in enumerate(s.items()): M+=[(('x',c-1),('u'+k,i)),(('u'+k,i),('v'+k,i)),(('v'+k,i),('w',d))]
def check_matchings(M,V,E):
    seen=set(); pairs=set()
    for p,q in M:
        assert p[0]!=q[0] and 0<=p[1]<V[p[0]] and 0<=q[1]<V[q[0]]
        for a,b in ((p,q),(q,p)):
            assert (a,b[0]) not in seen; seen.add((a,b[0]))
        pairs.add(frozenset((p[0],q[0])))
    assert pairs==E
EH={frozenset(e) for e in [('x','y1'),('w','y1'),('x','y2'),('w','y2'),('x','u1'),('u1','v1'),('v1','w'),('x','u2'),('u2','v2'),('v2','w')]}
check_matchings(M,V,EH)
def colourable(M,size,comps,fixed,b=2):
    """brute force: branch vertices already in fixed; comps = remaining components, coloured independently"""
    adj={}
    for p,q in M: adj.setdefault(p,set()).add(q); adj.setdefault(q,set()).add(p)
    def ok(comp):
        for ch in product(*[list(C(range(size[v]),b)) for v in comp]):
            chosen=set(fixed)|{(v,i) for v,c in zip(comp,ch) for i in c}
            if all(not(adj.get(p,set())&chosen) for v,c in zip(comp,ch) for p in ((v,i) for i in c)): return True
        return False
    return all(ok(c) for c in comps)
comps=[('y1',),('y2',),('u1','v1'),('u2','v2')]
def dead_everywhere(M,size,extra=()):
    n=good=0
    for S in C(range(size['x']),2):
        for T in C(range(size['w']),2):
            n+=1; good+=colourable(M,size,comps,{('x',i) for i in S}|{('w',i) for i in T}|set(extra))
    return n,good
n,g=dead_everywhere(M,V); print('H, bad cover:',n,'choices (S,T), extendable:',g); assert (n,g)==(225,0)
# sanity: the test can say yes (drop one cover edge set / empty cover)
print('control, empty cover extendable:',dead_everywhere([],V)[1])
print('control, u1-v1 matching removed, extendable:',dead_everywhere([e for e in M if {e[0][0],e[1][0]}!={'u1','v1'}],V)[1])
# G for a=3: hub z (6 colours) joined to the six degree-2 vertices of 15 copies of H, copy P handles f(z)=P.
V6={v:6 for v in V}; tot=0
for P in C(range(6),2):
    # degree-2 vertex colours 0..3 as in H, colours 4,5 matched to the two colours of P
    MP=M+[(('z',P[j]),(v,4+j)) for v in V if v not in 'xw' for j in (0,1)]
    check_matchings(MP,{**V6,'z':6},EH|{frozenset(('z',v)) for v in V if v not in 'xw'})
    n,g=dead_everywhere(MP,V6,extra={('z',P[0]),('z',P[1])}); tot+=n; assert g==0
print('G (a=3, 121 vertices): all',tot,'choices (P,S,T) in copy P fail')
# Lemma 1 of proof.md, exhaustively: with lists 3,3 at x,w and 2 at the degree-2 vertices, each path kills <= 2 of 9 pairs.
def pm(m,n):
    """all partial matchings [m]->[n] as dicts"""
    out=[{}]
    for i in range(m): out+=[{**d,i:j} for d in out for j in range(n) if j not in d.values()]
    return out
def left(mu,c): return {i for i,d in mu.items() if d==c}      # colours of the 2-list hit by branch colour c
P23,P22=pm(2,3),pm(2,2)
my=max(sum(not({0,1}-left(p,c)-left(q,d)) for c in range(3) for d in range(3)) for p in P23 for q in P23)
mo=max(sum(all(r.get(i)==j for i in {0,1}-left(p,c) for j in {0,1}-left(q,d)) for c in range(3) for d in range(3))
       for p in P23 for r in P22 for q in P23)
print('max killed pairs: path of length 2:',my,' path of length 3:',mo); assert my==mo==2
