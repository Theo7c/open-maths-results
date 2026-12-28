"""Smallest function on the lattice square [0,n]^2 concave along each lattice line in the given
directions, >= data at K, 0 on the boundary of the square. Then: fit a quadratic on each cell of the
arrangement of D-lines through K and report the largest residual (per grid size).
Float exploration only.  python probe.py DIRSET SEED0 NCONF"""
import sys,time,numpy as np,numba as nb
SETS={'4':[(1,0),(0,1),(1,1),(1,-1)],'4b':[(1,0),(0,1),(1,1),(1,2)],'5':[(1,0),(0,1),(1,1),(1,-1),(1,2)],'6':[(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1)],'3':[(1,0),(0,1),(1,1)]}
@nb.njit(cache=True)
def sweep(U,n,D):
    v=np.empty(n+2);st=np.empty(n+3,np.int64);ch=0.
    for d in range(len(D)):
        dx,dy=D[d]
        for x0 in range(n+1):
            for y0 in range(n+1):
                if 0<=x0-dx<=n and 0<=y0-dy<=n: continue
                m=0;x=x0;y=y0
                while 0<=x<=n and 0<=y<=n:
                    v[m]=U[x,y];m+=1;x+=dx;y+=dy
                k=0
                for i in range(m):
                    while k>=2:
                        a=st[k-2];b=st[k-1]
                        if (v[b]-v[a])*(i-a)<=(v[i]-v[a])*(b-a): k-=1
                        else: break
                    st[k]=i;k+=1
                for s in range(k-1):
                    a=st[s];b=st[s+1]
                    for i in range(a+1,b):
                        t=v[a]+(v[b]-v[a])*(i-a)/(b-a)
                        e=t-v[i]
                        if e>0:
                            U[x0+i*dx,y0+i*dy]=t
                            if e>ch: ch=e
    return ch
@nb.njit(cache=True)
def solve(U,n,D,tol,maxit):
    for it in range(maxit):
        c=sweep(U,n,D)
        if c<=tol: return it,c
    return maxit,c
def one(pts,h,D,n,g):
    """pts on the g-grid, n multiple of g"""
    s=n//g;U=np.zeros((n+1,n+1))
    for (x,y),z in zip(pts,h): U[x*s,y*s]=max(U[x*s,y*s],z)
    it,c=solve(U,n,D,1e-11,60000)
    X,Y=np.meshgrid(np.arange(n+1),np.arange(n+1),indexing='ij')
    code=np.zeros((n+1,n+1),np.int64);on=np.zeros((n+1,n+1),bool)
    for (x,y) in set(map(tuple,pts))|{(0,0),(0,g),(g,0),(g,g)}:
        for dx,dy in D:
            q=dy*(X-x*s)-dx*(Y-y*s);code=code*2+(q>0);on|=(q==0)
            code=np.unique(code,return_inverse=True)[1].reshape(code.shape)
    on[0]=on[-1]=on[:,0]=on[:,-1]=True
    worst=(0.,None);cells=0
    for c in np.unique(code[~on]):
        m=(code==c)&~on
        if m.sum()<12: continue
        x=X[m]/n;y=Y[m]/n;A=np.c_[np.ones(len(x)),x,y,x*x,x*y,y*y]
        w=np.linalg.lstsq(A,U[m],rcond=None)[0];r=np.abs(A@w-U[m]).max();cells+=1
        if r>worst[0]: worst=(r,(round(x.mean(),3),round(y.mean(),3),int(m.sum())))
    return worst,cells,it,U
if __name__=='__main__':
    D=np.array(SETS[sys.argv[1]]);s0=int(sys.argv[2]);N=int(sys.argv[3]);g=8;t0=time.time()
    for s in range(s0,s0+N):
        r=np.random.default_rng(s);k=int(r.integers(1,5))
        P=[tuple(int(a) for a in r.integers(1,g,2)) for _ in range(k)];H=r.integers(1,10,k)/1.
        out=[]
        for n in (16,32,64):
            w,c,it,_=one(P,H,D,n,g);out.append('n=%d res=%.1e cells=%d it=%d'%(n,w[0],c,it))
        print(s,P,H.astype(int).tolist(),*out,w[1],flush=True)
        if time.time()-t0>50: print('time limit');break
