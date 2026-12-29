"""Exact check of PROOF.md (Fractions). For each (k,r,n): build A,T,N; test
 (1) rank(A^j)=r-j+1, N^k=0, T^s=I ; (2) independently, charpoly(T) by Faddeev-LeVerrier = predicted product.
Usage: check.py NMAX [SECONDS]"""
import sys, time
if not __debug__: raise SystemExit("Checks require assertions. Remove -O or -OO and unset PYTHONOPTIMIZE.")
from fractions import Fraction as Q
from math import factorial, lcm
def mul(A,B):
    n=len(A); R=[[Q(0)]*n for _ in range(n)]
    for i in range(n):
        for t in range(n):
            a=A[i][t]
            if a:
                for j in range(n):
                    if B[t][j]: R[i][j]+=a*B[t][j]
    return R
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def power(A,e):
    R=eye(len(A))
    while e:
        if e&1: R=mul(R,A)
        A=mul(A,A); e>>=1
    return R
def rank(A):
    A=[r[:] for r in A]; rk=0; n=len(A)
    for c in range(n):
        p=next((i for i in range(rk,n) if A[i][c]),None)
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]
        for i in range(rk+1,n):
            if A[i][c]:
                f=A[i][c]/A[rk][c]; A[i]=[x-f*y for x,y in zip(A[i],A[rk])]
        rk+=1
    return rk
def charpoly(A): # low->high
    n=len(A); c=[Q(0)]*(n+1); c[n]=Q(1); M=[[Q(0)]*n for _ in range(n)]
    for m in range(1,n+1):
        M=mul(A,M)
        for i in range(n): M[i][i]+=c[n-m+1]
        AM=mul(A,M); c[n-m]=-sum(AM[i][i] for i in range(n))/m
    return c
def v2(x): return (x&-x).bit_length()-1
def design(k,r,n):
    D=n-r; r1=-(-D//(k-1))-1; b=D-(k-1)*r1+1
    assert 0<=r1<=r-1 and 2<=b<=k
    if r1==0: return [('B',r,b,1)],[(n,-1)]
    if r1%2: rho=r1; rest=('B',r-r1,b)
    else: rho=r1-1; rest=('P',r-r1+1,b)
    al=k*rho; be=n-al
    s=-1 if v2(al)<=v2(be) else 1       # S block: lam^al + s ; other: lam^be - s
    # S(eps): lam^al-eps -> eps=-s ; B: lam^be-eps -> eps=s ; P: lam^be+eps -> eps=-s
    return [('S',rho,k,-s),rest+((s if rest[0]=='B' else -s),)],[(al,s),(be,-s)]
def build(k,r,n):
    blocks,poly=design(k,r,n); ks=[]; m={}; off=0
    def put(l,i,coef): # m_{li}(lam)=sum coef[d] lam^d
        for d,c in coef.items():
            if c:
                assert 0<=d<=ks[l]-2,(k,r,n,l,i,d); m[l,i,d+2]=m.get((l,i,d+2),Q(0))+c
    for typ,rho,b,eps in blocks:
        if typ=='S':
            ks+=[k]*rho; e=(rho-1)//2
            put(off+2*e,off,{0:Q(eps*(-1)**e,factorial(e)**2)})
            for i in range(1,e+1): put(off+2*i-1,off+2*i,{0:Q(i)})
            for i in range(e): put(off+2*i,off+2*i+1,{0:Q(i-e)})
        elif typ=='B':
            ks+=[b]+[1]*(rho-1); put(off,off+rho-1,{0:Q(eps)})
        else:
            ks+=[k,b]+[1]*(rho-2); e=rho-1; L=b+e-1; g={}
            if b>=3:
                put(off,off,{0:Q(1)}); put(off+1,off+rho-1,{0:Q(eps)})
                g[k-b+1]=g.get(k-b+1,0)-eps; g[e]=g.get(e,0)-1
            else:
                put(off,off,{0:Q(-eps)}); put(off+1,off,{0:Q(-1)}); g={d:eps for d in range(L)}
            for d,c in g.items(): # d = j + (rho-i), j<=k-2, 2<=i<=rho (1-based)
                sh=min(d,rho-2); put(off,off+rho-1-sh,{d-sh:Q(c)})
        off+=rho
    assert sum(ks)==n and len(ks)==r
    idx={}
    for l in range(r):
        for j in range(1,ks[l]+1): idx[l,j]=len(idx)
    A=[[Q(0)]*n for _ in range(n)]; T=[[Q(0)]*n for _ in range(n)]
    for l in range(r):
        if l+1<r:
            A[idx[l+1,1]][idx[l,1]]=Q(1); T[idx[l+1,1]][idx[l,1]]=Q(1)
        if ks[l]>1: A[idx[l,1]][idx[l,ks[l]]]=Q(1); T[idx[l,1]][idx[l,ks[l]]]=Q(1)
        for j in range(2,ks[l]): T[idx[l,j+1]][idx[l,j]]=Q(1)
    for (l,i,j),c in m.items(): T[idx[l,j]][idx[i,1]]+=c
    return A,T,poly,blocks
def main():
    nmax=int(sys.argv[1]); lim=float(sys.argv[2]) if len(sys.argv)>2 else 50; t0=time.time(); cnt={}; done=0
    for n in range(2,nmax+1):
        for k in range(3,n+2):
            for r in range(1,n):
                if n>k*r: continue
                if time.time()-t0>lim: print('TIME LIMIT; complete for n <=',done,cnt); return
                A,T,poly,bl=build(k,r,n)
                N=[[a-t for a,t in zip(x,y)] for x,y in zip(A,T)]
                X=eye(n)
                for j in range(1,r+2):
                    X=mul(X,A); assert rank(X)==r-j+1
                assert not any(any(x) for x in power(N,k))
                s=1
                for d,sg in poly: s=lcm(s,d if sg==-1 else 2*d)
                assert power(T,s)==eye(n),(k,r,n)
                p=[Q(1)]
                for d,sg in poly:
                    q=[Q(0)]*(len(p)+d)
                    for i,c in enumerate(p): q[i]+=sg*c; q[i+d]+=c
                    p=q
                assert charpoly(T)==p,(k,r,n)
                key=''.join(x[0] for x in bl)+('b2' if bl[-1][0]=='P' and bl[-1][2]==2 else ''); cnt[key]=cnt.get(key,0)+1
        done=n
    print('ALL OK for n <=',done,cnt,round(time.time()-t0,1),'s')
main()
