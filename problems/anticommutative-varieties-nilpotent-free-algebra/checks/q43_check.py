"""Checks the Q4.3 counterexample A = V + M exactly for small n over F_p (p=2,3,5) by basis computation.
V = span e_1..e_{n+1}; M = Lambda^0..Lambda^n V, with Lambda^{n+1} identified with Lambda^0.
(1) anticommutative: x*x=0; (2) 1*e_1*...*e_{n+1} = 1 (not nilpotent);
(3) for EVERY subspace U of V of dim n (over F_p): the subalgebra U+M has all products of length 2n+4 zero
    (every n-generated subalgebra lies in such a U+M)."""
import itertools,sys
def run(n,p):
    N=n+1; sets=[m for m in range(1<<N) if m!=(1<<N)-1]; idx={m:i for i,m in enumerate(sets)}; D=len(sets)
    def wedge(m,i):                      # e_S ^ e_i -> (sign, target) with wrap
        if m>>i&1: return None
        s=(-1)**bin(m>>(i+1)).count('1'); t=m|1<<i
        return s,(0 if t==(1<<N)-1 else t)
    def act(vec,u):
        r=[0]*D
        for m,c in zip(sets,vec):
            if c:
                for i,a in enumerate(u):
                    if a:
                        w=wedge(m,i)
                        if w: r[idx[w[1]]]=(r[idx[w[1]]]+c*a*w[0])%p
        return r
    def mul(x,y):                        # x=(v,m), y=(v',m'): m.v' - m'.v
        a=act(x[1],y[0]); b=act(y[1],x[0]); return [0]*N,[(s-t)%p for s,t in zip(a,b)]
    import random; random.seed(1)
    for _ in range(200):
        x=([random.randrange(p) for _ in range(N)],[random.randrange(p) for _ in range(D)])
        assert not any(mul(x,x)[1])
    one=[0]*D; one[idx[0]]=1; v=one
    for i in range(N): v=act(v,[int(j==i) for j in range(N)])
    assert v==one
    # hyperplanes U = kernel of a nonzero functional f (up to scalar)
    worst=0;cnt=0
    for f in itertools.product(range(p),repeat=N):
        nz=[a for a in f if a]
        if not nz or nz[0]!=1: continue
        k=next(i for i,a in enumerate(f) if a); B=[]
        for i in range(N):
            if i!=k: u=[0]*N; u[i]=1; u[k]=(-f[i])%p; B.append(u)
        assert all(sum(a*b for a,b in zip(f,u))%p==0 for u in B)
        span=[[int(i==j) for j in range(D)] for i in range(D)]; steps=0
        while span:                      # image of M under all words of given length in R_U
            new=[act(w,u) for w in span for u in B]; steps+=1
            ech={}
            for w in new:
                w=w[:]
                for j in range(D):
                    if w[j]:
                        if j in ech:
                            c=w[j]; w=[(a-c*b)%p for a,b in zip(w,ech[j])]
                        else:
                            q=pow(w[j],-1,p); ech[j]=[a*q%p for a in w]; break
            span=list(ech.values()); assert steps<=2*n+2
        worst=max(worst,steps); cnt+=1
    print(f"n={n} p={p}: hyperplanes {cnt}, M.R_U^k=0 first at k<={worst} (claimed bound {2*n+2}); 1 e1..e{N} = 1: OK")
for n,p in [(2,2),(2,3),(2,5),(3,2),(3,3),(4,2)]: run(n,p)
