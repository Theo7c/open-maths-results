"""Exact/independent tests of the proof's ingredients. usage: verify.py n R seed seconds
(B0): nondegenerate, and every PPT has M_NN<=0 on its negative-diagonal index set N.
1 (B0) <=> (B).  2 generic solution counts constant.  3 Key Lemma by exact point tests: fold facet vs open cones.
4 sampled Lipschitz ratio vs. constant Lam=max||C_a^-1||."""
import sys,random,time,itertools
from fractions import Fraction as F
import numpy as np
from pivots import all_ppts,blockM,sols
def B0(D):
    for M in D.values():
        N=[i for i in range(len(M)) if M[i][i]<0]
        if any(M[i][j]>0 for i in N for j in N): return False
    return True
def keylemma(D,n,tr):
    """for facet (g,i) with M_ii<0 in M=PPT_g: q=(0,p>0) must be in no open complementary cone of M"""
    for g,M in D.items():
        for i in range(n):
            if M[i][i]<0:
                for _ in range(tr):
                    q=[F(0) if j==i else F(int(10**random.uniform(0,4))) for j in range(n)]
                    for d in range(2**n):       # PPT_d(M)=D[g^d]
                        P=D[g^d];v=[(0 if d>>a&1 else q[a])-sum(P[a][b]*q[b] for b in range(n) if d>>b&1) for a in range(n)]
                        if all(x>0 for x in v): return (g,i,d,q)
    return None
def lip(A,n,rng,N):
    A=np.array(A,float);C=[];
    for a in range(2**n):
        B=np.eye(n)
        for i in range(n):
            if a>>i&1:B[:,i]=-A[:,i]
        C.append(B)
    I=[np.linalg.inv(B) for B in C];Lam=max(np.linalg.norm(X,2) for X in I);worst=0
    def S(q):
        o=[]
        for a,X in enumerate(I):
            u=X@q
            if u.min()>=-1e-11: o.append(np.array([u[i] if a>>i&1 else 0 for i in range(n)]))
        return o
    for _ in range(N):
        x=rng.normal(size=n)*(10.**rng.uniform(-3,0,n));q=np.maximum(x,0)-A@np.maximum(-x,0)
        p=q+rng.normal(size=n)*10**rng.uniform(-3,0);s=S(p)
        if s:
            z=np.maximum(-x,0);worst=max(worst,min(np.linalg.norm(z-t) for t in s)/np.linalg.norm(p-q)/Lam)
    return worst
if __name__=="__main__":
    n,R,seed=map(int,sys.argv[1:4]);T=float(sys.argv[4]);random.seed(seed);rng=np.random.default_rng(seed);t=time.time()
    if seed==0:
        for nm,A in (("Example 3.5",[[-1,-2,-2],[-2,-1,1],[1,0,1]]),("control (fails B)",[[-1,1],[0,-1]])):
            D=all_ppts(A);m=len(A);c=set()
            for _ in range(500):
                s=sols(D,[F(random.randint(-9999,9999)) for _ in range(m)])
                if s:c.add(len(s))
            print(nm,"B",all(blockM(M) for M in D.values()),"counts",c,"key-lemma violation",keylemma(D,m,30),"Lip ratio/Lam",round(lip(A,m,rng,8000),3),flush=True)
    k=0;st=dict(b0=0,notB=0,ins=0,key=0);w=0
    while time.time()-t<T:
        # build sign-biased random integer matrices, reject on pivots early
        A=[[random.randint(-R,R) for _ in range(n)] for _ in range(n)]
        if all(A[i][i]>0 for i in range(n)) and random.random()<.7: continue
        N=[i for i in range(n) if A[i][i]<0]
        if any(A[i][i]==0 for i in range(n)) : continue
        for i in N:
            for j in N:
                if A[i][j]>0:A[i][j]=-A[i][j]
        D=all_ppts(A)
        if D is None or not B0(D) or all(M[i][i]>0 for M in D.values() for i in range(n)): continue
        st['b0']+=1;st['notB']+=not all(blockM(M) for M in D.values());c=set()
        for _ in range(25):
            s=sols(D,[F(random.randint(-997,997)) for _ in range(n)])
            if s:c.add(len(s))
        st['ins']+=len(c)>1;st['key']+=keylemma(D,n,2) is not None
        if st['b0']%5==0:w=max(w,lip(A,n,rng,300))
    print("n",n,st,"max Lip ratio/Lam",round(w,3))
