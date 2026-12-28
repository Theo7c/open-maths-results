"""Finite sanity check of the BAND67 construction (NOT part of the proof).
Usage: python check.py n
1. builds T(n), T(n+2) (indices 0..n-1, 0..n+1) and checks they are closed idempotent semigroups;
2. checks phi(v) != e for every test word v (so v really lies in V) and phi(u) = e;
3. over ALL assignments psi of core letters, s, x_i, y_i in T(n), finds the longest path
   x_0,y_0,...,x_L compatible with psi(v) != psi(u) for the test words: those used in the proof, plus some further
words of V (all proper-alphabet core words without repeats, among others).
T(n) is NOT a subsemigroup of T: it is the restriction of a finitely generated subsemigroup of T to indices < n
(a surjective homomorphism, which can identify elements of proper content). Expected longest path: L = n-1."""
import sys, itertools, time
import numpy as np
P,W1,W2,C,Y=1,2,4,8,16; FULL=31
def build(N):
    D=['e','z1','z2']+[(k,i) for k in 'ghq' for i in range(N)]
    ix={d:a for a,d in enumerate(D)}
    mk=lambda f: tuple(ix[f(d)] for d in D)
    p=lambda d: ('q',d[1]) if d[0] in ('g','q') else 'e'
    w1=lambda d: 'z2' if d=='z2' else 'e'
    w2=lambda d: 'z1' if d=='z1' else 'e'
    def c(d):
        if d in ('e','z1','z2'): return d
        return ('h',d[1]) if d[0] in 'gh' else 'e'
    def f(j):
        def F(d):
            if d in ('e','z1','z2'): return d
            k,i=d
            return 'z1' if (k=='g' and i<=j) or (k=='h' and i>j) else 'e'
        return F
    L={'p':(P,mk(p)),'1':(W1,mk(w1)),'2':(W2,mk(w2)),'c':(C,mk(c))}
    for j in range(N): L['y',j]=(Y,mk(f(j)))
    for d in D: L[d]=(FULL,(ix[d],)*len(D))
    mul=lambda a,b:(a[0]|b[0],tuple(a[1][t] for t in b[1]))
    G=list(L.values()); T=set(G); st=list(G)
    while st:
        a=st.pop()
        for g in G:
            b=mul(a,g)
            if b not in T: T.add(b); st.append(b)
    T=sorted(T); idx={t:i for i,t in enumerate(T)}
    tab=np.array([[idx[mul(a,b)] for b in T] for a in T],dtype=np.int16)
    assert (np.diag(tab)==np.arange(len(T))).all() and sum(t[0]==FULL for t in T)==len(D)
    return {k:idx[v] for k,v in L.items()},tab
def ev(tab,w,val):
    r=val[w[0]]
    for l in w[1:]: r=tab[r,val[l]]
    return r
CORE='12pcy'                       # u = w1 w2 p c y0
corewords=sorted({''.join(q) for r in range(1,5) for q in itertools.permutations(CORE,r)},key=len)
perx=['px','px12cy']               # every x_i   (y here is y_0)
x0=['2cyx','2yx','cx','yx','y']    # x_0
def pery(l): return ['Y','YX','2YX','1YS']+[''.join(a for a in '12pc' if a!=b)+'Y' for b in '12pc']
step=['YcZ']                       # Z = x_{i+1}
def main(n):
    g,B=build(n+2); _,S=build(n); m=len(S); e=g['e']
    base={'1':g['1'],'2':g['2'],'p':g['p'],'c':g['c'],'y':g['y',0],'S':g['z2']}
    assert ev(B,CORE,base)==e
    for w in corewords: assert ev(B,w,base)!=e,w
    for i in range(n+1):
        v=dict(base,x=g['g',i],X=g['g',i],Y=g['y',i],Z=g['g',i+1])
        for w in perx+pery(0)+step+(x0 if i==0 else []): assert ev(B,w,v)!=e,(w,i)
    print(f'|T({n})|={m} |T({n+2})|={len(B)}: closed, idempotent; test words are in V',flush=True)
    cw=sorted(corewords,key=lambda w:(len(w)!=4,len(w)!=1,len(w)))
    r=np.arange(m); c0,y0=[a.ravel() for a in np.meshgrid(r,r,indexing='ij')]; cores=[]
    for a in range(m):
      for b in range(m):
        for q in range(m):
          val={'1':np.full(len(c0),a),'2':np.full(len(c0),b),'p':np.full(len(c0),q),'c':c0,'y':y0}
          t=ev(S,CORE,val)
          for w in cw:
            k=ev(S,w,val)!=t
            if not k.all(): val={x:z[k] for x,z in val.items()}; t=t[k]
            if not len(t): break
          cores+= [dict({x:int(z[i]) for x,z in val.items()},t=int(t[i])) for i in range(len(t))]
    print('assignments of the core passing the core words:',len(cores),flush=True)
    best=-1; good=0
    for co in cores:
        t=co['t']; v=dict(co); v['x']=r
        X=np.ones(m,bool)
        for w in perx: X&=ev(S,w,v)!=t
        A0=X.copy()
        for w in x0:
            A0&=ev(S,w,v)!=t
        good+=bool(A0.any())
        if not A0.any(): continue
        Xg,Yg=np.meshgrid(r,r,indexing='ij')
        St=S[S[Yg,co['c']],r[:,None]]
        for s in range(m):
            v=dict(co,X=Xg,Y=Yg,S=s); R=np.ones((m,m),bool)
            for w in pery(0): R&=ev(S,w,v)!=t
            YZ=S[S[r,co['c']][:,None],r[None,:]]!=t           # YZ[y,x']
            cur=np.zeros((m,m),bool); cur[:,co['y']]=A0&R[:,co['y']]
            best=max(best,0); L=0
            while L<=n+1:
                ys=cur.any(0); nx=(YZ[ys].any(0) if ys.any() else np.zeros(m,bool))&X
                new=R&nx[:,None]
                if not new.any(): break          # count x_(L+1) only if some y completes the pair
                L+=1; best=max(best,L); cur=new
    print('cores that also admit x_0:',good)
    print(f'longest path x_0..x_L: L={best}; expected {n-1}:','OK' if best==n-1 else 'MISMATCH')
t0=time.time(); main(int(sys.argv[1])); print('%.1fs'%(time.time()-t0))
