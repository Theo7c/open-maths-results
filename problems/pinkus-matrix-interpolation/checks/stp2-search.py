"""Random search in codimension one (k=n-1): premise checked on arrangement rays, feasibility by LP.
usage: python stp2-search.py n m seconds seed"""
import sys,time,itertools as I,numpy as np
from scipy.optimize import linprog
def chg(s): return sum(a!=b for a,b in zip(s,s[1:]))
def premise(X,Y):
    n,k=X.shape; m=Y.shape[0]; F=np.vstack([X,Y])
    for S in I.combinations(range(n+m),k-1):
        M=F[list(S)]
        c=np.array([(-1)**j*np.linalg.det(np.delete(M,j,1)) for j in range(k)]) if k>1 else np.ones(1)
        if abs(c).max()<1e-9: continue
        v=F@c; v[list(S)]=0
        s=np.sign(np.where(abs(v)<1e-9,0,v)).astype(int)
        x=[a for a in s[:n] if a]; sx=chg(x); y=list(s[n:])
        if not any(y):
            if sx<m: return False
            continue
        if not x: return False
        z=[i for i in range(m) if y[i]==0]
        for t in I.product((1,-1),repeat=len(z)):
            for i,a in zip(z,t): y[i]=a
            q=chg(y)
            if q>sx or (q==sx and (y[0]!=x[0] or y[-1]!=x[-1])): return False
    return True
def margin(X,Y):
    n,k=X.shape; m=Y.shape[0]
    h=np.linalg.svd(X.T)[2][-1]; A0=Y@np.linalg.pinv(X)
    G=[];b=[]
    for r in range(1,min(m,n)+1):
        for R in I.combinations(range(m),r):
            for C in I.combinations(range(n),r):
                f=lambda z: np.linalg.det((A0+np.outer(z,h))[np.ix_(R,C)])
                c0=f(np.zeros(m)); g=np.array([f(e)-c0 for e in np.eye(m)])
                nr=max(abs(g).max(),abs(c0),1e-12); G.append(np.r_[-g/nr,1]); b.append(c0/nr)
    r=linprog(np.r_[np.zeros(m),-1],A_ub=np.array(G),b_ub=b,bounds=[(None,None)]*m+[(None,1)],method='highs')
    return r.x[-1] if r.status==0 else None
if __name__=="__main__":
    n,m,T,seed=map(int,sys.argv[1:]); g=np.random.default_rng(seed);t=time.time();N=p=0;bad=[];worst=1
    while time.time()-t<T:
        N+=1
        X=g.integers(-6,7,(n,n-1)).astype(float)
        if np.linalg.matrix_rank(X)<n-1: continue
        if g.random()<.5: Y=g.integers(-6,7,(m,n-1)).astype(float)
        else: Y=np.rint(4*np.abs(g.normal(size=(m,n)))**3*(g.random((m,n))<.6)@X+g.normal(size=(m,n-1))*g.choice([0,1,5]))
        if not premise(X,Y): continue
        p+=1; q=margin(X,Y)
        if q is None: print("LP?");continue
        worst=min(worst,q)
        if q<-1e-7: bad.append((q,X,Y))
    print(n,m,"trials",N,"premise ok",p,"worst margin",worst,"bad",len(bad))
    if bad:
        for q,X,Y in sorted(bad,key=lambda u:u[0])[:2]: print(q,X.tolist(),Y.tolist())
