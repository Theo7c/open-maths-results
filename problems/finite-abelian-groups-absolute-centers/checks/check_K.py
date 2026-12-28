"""Checks Lemmas 1 and 2 (cycle lemma) by enumerating automorphisms of K0 = V x| C directly, up to inner automorphisms
(which fix every character), so with c -> c^delta exactly. Lemma 1: full cycle obstructed; Lemma 2: proper parts conjugable.
V = prod F_{l_i^2}, C = <c> of order s=3 acting on every factor by a primitive cube root of 1.
A character of V is w=(w_i) via psi(sum Tr(w_i v_i)). Aut data: delta=+-1, g_i(v)=m_i v (delta=1) or m_i v^l (delta=-1).
Pullbacks are computed on the characters' values on an F_l-basis, not with the formula used in the proof."""
import itertools, sys
class F:
    def __init__(s,l):
        s.l=l; s.n=next(n for n in range(2,l) if pow(n,(l-1)//2,l)==l-1)
        s.U=[(a,b) for a in range(l) for b in range(l) if a or b]
        s.z=next(x for x in s.U if x!=(1,0) and s.pw(x,3)==(1,0))
    def mul(s,x,y): return ((x[0]*y[0]+s.n*x[1]*y[1])%s.l,(x[0]*y[1]+x[1]*y[0])%s.l)
    def pw(s,x,k):
        r=(1,0)
        for _ in range(k): r=s.mul(r,x)
        return r
    def val(s,w,v): return 2*s.mul(w,v)[0]%s.l          # trace of w*v
def run(ls):
    Fs=[F(l) for l in ls]; k=len(ls); basis=[(1,0),(0,1)]
    for f in Fs:  # semilinearity: (z v)^l = z^-1 v^l
        assert all(f.pw(f.mul(f.z,v),f.l)==f.mul(f.pw(f.z,2),f.pw(v,f.l)) for v in f.U[:40])
    a=next(x for x in Fs[0].U if Fs[0].pw(x,ls[0]-1)==Fs[0].z)
    one=(1,0); W=[]
    for j in range(k):
        w=[None]*k; w[j]=one; w[(j+1)%k]=one
        if j==k-1: w[0]=a
        W.append(w)
    def tab(f,w): return tuple(f.val(w,v) for v in basis)
    # for component i, delta, m: for every j the set of (sign,t) with pullback of w_j^(i) = sign*z^t*w_j^(i)
    def comp(i,d):
        f=Fs[i]; out=set()
        zt=[f.pw(f.z,t) for t in range(3)]
        for m in f.U:
            g=[f.mul(m,v if d==1 else f.pw(v,f.l)) for v in basis]
            row=[]
            for j in range(k):
                w=W[j][i]
                if w is None: row.append(None); continue
                pb=tuple(f.val(w,x) for x in g)
                row.append(frozenset((e,t) for e in(1,-1) for t in range(3)
                    if pb==tuple(e*y%f.l for y in tab(f,f.mul(zt[t],w)))))
            out.add(tuple(row))
        return out
    C={(i,d):comp(i,d) for i in range(k) for d in(1,-1)}
    def patterns(d,I,Jw):
        """sign vectors on Jw realised by some automorphism of V_I x| C with c->c^d; zero restriction -> sign d"""
        res=set()
        for rows in itertools.product(*[C[i,d] for i in I]):
            opts=[]
            for j in Jw:
                S=[r[j] for r in rows if r[j] is not None]
                opts.append({e for e,t in frozenset.intersection(*S)} if S else {d})
            res|=set(itertools.product(*opts))
        return res
    allI=tuple(range(k)); allJ=tuple(range(k))
    assert patterns(-1,allI,allJ)==set(), "cycle not obstructed"
    assert patterns(1,allI,allJ)=={(1,)*k,(-1,)*k}
    n=0
    for x in range(k+1):
        for I in itertools.combinations(range(k),x):
            for y in range(k+1):
                for J in itertools.combinations(range(k),y):
                    if x==k and y==k: continue
                    assert (-1,)*y in patterns(-1,I,J),(I,J); n+=1
    print(ls,"ok: full cycle obstructed for every sign pattern;",n,"proper cases all conjugable")
run([5,11]); run([11,17]); run([5,11,17]); run([5,11,17,23])
