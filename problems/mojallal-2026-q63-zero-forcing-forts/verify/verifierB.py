"""Verifier B: SAT / different algorithms. ft>=k decided by CNF (CaDiCaL and Glucose); Z decided by CNF-free wavefront closure DP;
packing checked with integers after clearing denominators. Shares no code with verifier A or the search."""
import json,sys
from math import lcm
from pysat.solvers import Solver
from pysat.card import CardEnc
def nbrs(n,E):
    N=[[] for _ in range(n)]
    for a,b in E:
        if any(type(v) is not int or v not in range(n) for v in (a,b)) or a==b or b in N[a]:
            raise ValueError("invalid simple graph edge")
        N[a].append(b);N[b].append(a)
    return N
def fort_cnf(N,off):
    x=lambda v:off+v+1;C=[[x(v) for v in range(len(N))]]
    # v outside, neighbour u inside => some other neighbour inside
    for v,L in enumerate(N):
        for u in L:C.append([x(v),-x(u)]+[x(t) for t in L if t!=u])
    return C
def packs(N,k,solver='cadical153'):
    n=len(N);C=[]
    for i in range(k):C+=fort_cnf(N,i*n)
    for v in range(n):
        for i in range(k):
            for j in range(i):C.append([-(i*n+v+1),-(j*n+v+1)])
    with Solver(name=solver,bootstrap_with=C) as s:
        if not s.solve():return None
        m=set(l for l in s.get_model() if l>0);return [[v for v in range(n) if i*n+v+1 in m] for i in range(k)]
def zf(N):
    """Butler et al. wavefront: cheapest cost to reach each closed set, as bitmasks."""
    n=len(N);M=[sum(1<<u for u in L) for L in N]
    def cl(S):
        while True:
            T=S
            for v in range(n):
                if S>>v&1:
                    w=M[v]&~S
                    if w and w&(w-1)==0:S|=w
            if T==S:return S
    full=(1<<n)-1;best={0:0};lay=[{0}]
    for r in range(1,n+1):
        for S,c in list(best.items()):
            for v in range(n):
                miss=bin((M[v]|1<<v)&~S).count('1')
                # colour v and all but one missing neighbour, then v forces the last one
                m2=bin(M[v]&~S).count('1');cost=(0 if S>>v&1 else 1)+max(0,m2-1)
                if c+cost==r:
                    T=cl(S|1<<v|M[v])
                    if best.get(T,99)>r:best[T]=r
        if best.get(full,99)<=r:return r
def main(p):
    if not __debug__: raise SystemExit("Verification requires assertions. Disable Python optimization.")
    g=json.load(open(p));N=nbrs(g['n'],g['edges']);z=zf(N);print('Z (wavefront) =',z)
    from fractions import Fraction
    W=[Fraction(w) for _,w in g['packing']];D=lcm(*[w.denominator for w in W]);I=[int(w*D) for w in W];load=[0]*g['n']
    for (F,_),w in zip(g['packing'],I):
        s=set(F)
        if not s or len(s)!=len(F) or any(type(v) is not int or v not in range(len(N)) for v in F):
            raise ValueError("invalid fort vertex set")
        assert w>0
        for v in range(g['n']):
            if v in s:load[v]+=w
            else:assert sum(u in s for u in N[v])!=1
    print('packing',sum(I),'/',D,'max load',max(load),'/',D);assert max(load)<=D
    r=[packs(N,2,s) for s in ('cadical153','glucose4')];print('SAT two disjoint forts:',r)
    if r!=[None,None] or sum(I)!=z*D or z<=2: raise SystemExit('Counterexample not verified')
    print('COUNTEREXAMPLE VERIFIED')
if __name__=='__main__':main(sys.argv[1])
