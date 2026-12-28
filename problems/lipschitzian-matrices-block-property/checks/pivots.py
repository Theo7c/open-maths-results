"""Exact pivoting tools, and a test of property (B) (exact) vs INS (solution counts at generic q). usage: pivots.py n R samples seed"""
import sys,itertools,random,time
from fractions import Fraction as F
import numpy as np
def ppt(A,i):                     # exact single pivot
    n=len(A);p=A[i][i];M=[[None]*n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if r==i and c==i: M[r][c]=1/p
            elif r==i: M[r][c]=-A[i][c]/p
            elif c==i: M[r][c]=A[r][i]/p
            else: M[r][c]=A[r][c]-A[r][i]*A[i][c]/p
    return M
def all_ppts(A):
    """all 2^n PPTs, or None if degenerate"""
    n=len(A);D={0:[[F(x) for x in r] for r in A]}
    for a in range(1,2**n):
        i=a.bit_length()-1;B=D[a^(1<<i)]
        if B[i][i]==0: return None
        D[a]=ppt(B,i)
    return D
def det(M):
    if len(M)==0: return F(1)
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j]!=0)
def blockM(M):
    n=len(M);N=[i for i in range(n) if M[i][i]<0]
    left=set(N)
    while left:
        i=min(left);b=[j for j in N if M[i][j]!=0]
        if not set(b)<=left: return False
        for r in b:
            for c in N:
                if (c in b) != (M[r][c]<0) or (c not in b and M[r][c]!=0): return False
                if c not in b and M[c][r]!=0: return False
        for k in range(2,len(b)+1):
            for s in itertools.combinations(b,k):
                if det([[M[r][c] for c in s] for r in s])>=0: return False
        left-=set(b)
    return True
def propB(A):
    D=all_ppts(A)
    return D if D is not None and all(blockM(M) for M in D.values()) else None
def sols(D,q):
    """PPT D[a]: (w_a',z_a) = basic values. returns index sets solving, None if q degenerate"""
    n=len(q);out=[]
    for a,M in D.items():
        # basic sol: z_a=-A_aa^-1 q_a ; w_b=q_b+A_ba z_a.  M_aa=A_aa^-1, M_ba=A_ba A_aa^-1
        v=[]
        for i in range(n):
            s=sum(M[i][j]*q[j] for j in range(n) if a>>j&1)
            v.append(-s if a>>i&1 else q[i]-s)
        if any(x==0 for x in v): 
            if all(x>=0 for x in v): return None
        if all(x>0 for x in v): out.append(a)
    return out
def main():
    n,R,S,seed=map(int,sys.argv[1:5]);rng=np.random.default_rng(seed);random.seed(seed);t=time.time()
    found=0;cnt={};bad=0;seen=set()
    while S>0 and time.time()-t<50:
        m=min(S,200000);S-=m
        A=rng.integers(-R,R+1,(m,n,n)).astype(float)
        ok=np.ones(m,bool);neg=np.zeros(m,bool);D={0:A}
        for a in range(2**n):
            if a:
                i=a.bit_length()-1;B=D[a^(1<<i)];p=B[:,i,i].copy();ok&=abs(p)>1e-9;p[abs(p)<=1e-9]=1
                M=B-B[:,:,i:i+1]*B[:,i:i+1,:]/p[:,None,None]
                M[:,i,:]=-B[:,i,:]/p[:,None];M[:,:,i]=B[:,:,i]/p[:,None];M[:,i,i]=1/p;D[a]=M
            M=D[a]
            for i in range(n):
                ok&=abs(M[:,i,i])>1e-9; neg|=M[:,i,i]<0
                for j in range(n):
                    if i!=j:
                        both=(M[:,i,i]<0)&(M[:,j,j]<0)
                        ok&=~(both&(M[:,i,j]>1e-9))
        for A0 in A[ok&neg]:
            if time.time()-t>45: break
            A1=[[int(x) for x in r] for r in A0];key=tuple(map(tuple,A1))
            if key in seen: continue
            seen.add(key)
            D1=propB(A1)
            if not D1 or min(det([[F(A1[r][c]) for c in s] for r in s]) for k in range(1,n+1) for s in itertools.combinations(range(n),k))>0: continue
            found+=1;c={}
            for _ in range(30):
                q=[F(random.randint(-997,997)) for _ in range(n)]
                s=sols(D1,q)
                if s: c.setdefault(len(s),(q,s))
            k=tuple(sorted(c));cnt[k]=cnt.get(k,0)+1
            if len(k)>1:
                bad+=1
                if bad<=4: print("NOT INS",A1,{x:([int(u) for u in y[0]],y[1]) for x,y in c.items()},flush=True)
    print("n",n,"R",R,"non-P matrices with (B):",found,"count patterns",cnt,"bad",bad,"t",round(time.time()-t))
if __name__=="__main__":
    main()
