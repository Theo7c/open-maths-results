"""Smallest function on the lattice triangle 0<=y<=x<=n (corner heights 0) that is
concave along (1,0),(0,1),(1,1) and >= given data. Float exploration only."""
import numpy as np, numba as nb
@nb.njit(cache=True)
def hull(v,m,st):
    # upper concave envelope of v[0..m-1] in place; returns max change
    k=0
    for i in range(m):
        if v[i]==-1e18: continue
        while k>=2:
            a=st[k-2];b=st[k-1]
            if (v[b]-v[a])*(i-a) <= (v[i]-v[a])*(b-a): k-=1
            else: break
        st[k]=i;k+=1
    ch=0.
    for s in range(k-1):
        a=st[s];b=st[s+1]
        for i in range(a+1,b):
            t=v[a]+(v[b]-v[a])*(i-a)/(b-a)
            if t>v[i]:
                if t-v[i]>ch: ch=t-v[i]
                v[i]=t
    return ch
@nb.njit(cache=True)
def solve(U,n,tol,maxit):
    v=np.empty(n+1);st=np.empty(n+2,np.int64)
    for it in range(maxit):
        ch=0.
        for y in range(n+1):
            m=n-y+1
            for i in range(m): v[i]=U[y+i,y]
            ch=max(ch,hull(v,m,st))
            for i in range(m): U[y+i,y]=v[i]
        for x in range(n+1):
            m=x+1
            for i in range(m): v[i]=U[x,i]
            ch=max(ch,hull(v,m,st))
            for i in range(m): U[x,i]=v[i]
        for d in range(n+1):
            m=n-d+1
            for i in range(m): v[i]=U[d+i,i]
            ch=max(ch,hull(v,m,st))
            for i in range(m): U[d+i,i]=v[i]
        if ch<=tol: return it
    return maxit
@nb.njit(cache=True)
def spikes(U,n,thr):
    """max over lattice lines of number of isolated kinks of size>thr, and total"""
    best=0;tot=0
    dirs=((1,0),(0,1),(1,1))
    for (dx,dy) in dirs:
        for s in range(n+1):
            x,y=(s,s) if dx==1 and dy==0 else ((s,0))
            c=0;L=[0.0]
            while 0<=y<=x<=n:
                L.append(U[x,y]);x+=dx;y+=dy
            m=len(L)-1
            if m<8: continue
            S=np.zeros(m+2)
            for i in range(2,m): S[i]=(2*L[i]-L[i-1]-L[i+1])*n
            for i in range(2,m):
                if S[i]>thr and S[i]>3*max(S[i-1],S[i+1]): c+=1
            tot+=c
            if c>best: best=c
    return best,tot
def run(pts,h,n,tol=1e-12,maxit=20000):
    U=np.full((n+1,n+1),-1e18)
    U[0,0]=U[n,0]=U[n,n]=0
    for (x,y),z in zip(pts,h): U[x,y]=z
    it=solve(U,n,tol,maxit)
    return U,it
