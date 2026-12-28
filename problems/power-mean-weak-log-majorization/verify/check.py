"""LPMEAN checks. usage: python check.py steps|search SEED SECONDS   (numpy only, double precision)
steps : tests selected inequalities used in proof.md at random data (s sampled in (0,1), not s=1), and dphi/dr by implicit formula vs centred finite difference away from near-tied cutoffs
search: direct counterexample search for the target (all k), structured families"""
import sys,time,numpy as np
mode,seed,T=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); g=np.random.default_rng(seed)
def fn(A,f):
    l,U=np.linalg.eigh((A+A.conj().T)/2); return (U*f(l))@U.conj().T
pw=lambda A,p:fn(A,lambda x:np.maximum(x,1e-300)**p)
lg=lambda A:fn(A,np.log)
def herm(m): 
    Z=g.normal(size=(m,m))+1j*g.normal(size=(m,m)); return (Z+Z.conj().T)/2
def mean(w,B,s,tol=1e-13):
    # fixed-point iteration X <- X^.5 S X^.5 with S = sum w_j (X^-.5 B_j X^-.5)^s; residual checked
    X=sum(a*b for a,b in zip(w,B))
    for i in range(4000):
        h=pw(X,.5);hi=pw(X,-.5)
        S=sum(a*pw(hi@b@hi,s) for a,b in zip(w,B))
        r=np.abs(S-np.eye(len(X))).max()
        if r<tol: break
        X=h@pw(S,1.0)@h if s<1 else h@S@h
        X=(X+X.conj().T)/2
    return X,r
def dd(l,f,df):
    a,b=np.meshgrid(l,l,indexing='ij'); d=a-b; ok=abs(d)>1e-7*(abs(a)+abs(b))
    return np.where(ok,(f(a)-f(b))/np.where(ok,d,1),df((a+b)/2))
def schur(D,mult,K):
    l,U=np.linalg.eigh(D); return U@(mult(l)*(U.conj().T@K@U))@U.conj().T
low=lambda A:np.cumsum(np.log(np.linalg.eigvalsh(A)))
t0=time.time(); n=0; worst={}
def rec(k,v): worst[k]=min(worst.get(k,9e9),float(v))
while time.time()-t0<T:
    m=int(g.integers(2,6)) if mode=='steps' else int(g.choice([3,3,3,4,5])); N=int(g.integers(2,5))
    w=g.dirichlet(np.full(N,g.choice([.2,1,5]))); w=np.maximum(w,1e-4);w/=w.sum()
    s=float(g.choice([.05,.2,.5,.8,.95,g.uniform(.05,1)])); amp=g.choice([.3,1,2.])
    fam=g.integers(3)
    if fam==0: L=[amp*herm(m) for _ in range(N)]
    elif fam==1: L=[np.diag(amp*2*g.normal(size=m))+g.choice([.01,.1,.4])*herm(m) for _ in range(N)]
    else:
        L=[]
        for _ in range(N):
            v=g.normal(size=(m,1))+1j*g.normal(size=(m,1)); v/=np.linalg.norm(v); L.append(3*amp*g.choice([-1,1])*(v@v.conj().T)+.2*herm(m))
    ex=lambda r:[fn(l,lambda x:np.exp(r*x)) for l in L]
    if mode=='search':
        r=float(g.choice([1.02,1.2,2,4])); 
        if r*max(np.ptp(np.linalg.eigvalsh(l)) for l in L)>18: continue
        P,e1=mean(w,ex(1),s); X,e2=mean(w,ex(r),s)
        if max(e1,e2)>1e-10: rec('nonconv',0); worst['skipped']=worst.get('skipped',0)+1; continue
        d=(low(X)/r-low(P))/(r-1)
        for k in range(m): rec('target '+('k=1' if k==0 else 'k=m' if k==m-1 else 'mid'),d[k])
        n+=1; continue
    if max(np.ptp(np.linalg.eigvalsh(l)) for l in L)>9: continue
    B=ex(1); P,e=mean(w,B,s)
    if e>1e-10: worst['skipped']=worst.get('skipped',0)+1; continue
    h=pw(P,.5);hi=pw(P,-.5); I=np.eye(m)
    D=[hi@b@hi for b in B]; D=[(d+d.conj().T)/2 for d in D]
    def Tm(K):  # derivative of X -> sum w X #_s D at I
        out=0
        for a,d in zip(w,D):
            def mu(l):
                x=1/l; q=np.sqrt(np.outer(l,l)); 
                return q*dd(x,lambda y:y**(1-s),lambda y:(1-s)*y**(-s))*np.sqrt(np.outer(x,x))
            out=out+a*schur(d,mu,K)
        return out
    DD=lambda d,Z:schur(d,lambda l:dd(l,lambda y:y**s,lambda y:s*y**(s-1)),Z)
    A=np.array([(lambda Z:(Z-Tm(Z)).ravel())(np.eye(1,m*m,i).reshape(m,m)+0j) for i in range(m*m)]).T
    Psi=lambda Z:np.linalg.solve(A,Z.ravel()).reshape(m,m)
    E=[hi@(b@l)@hi for b,l in zip(B,L)]
    K=Psi(sum(a*DD(d,z) for a,d,z in zip(w,D,E)))
    q=1e-4; f=lambda r:low(mean(w,ex(r),s)[0])/r
    fd=(f(1+q)-f(1-q))/(2*q); pl,U=np.linalg.eigh(P)
    rec('-|T(I)-(1-s)I|',-np.abs(Tm(I)-(1-s)*I).max())
    for k in range(1,m+1):
        Pi=U[:,:k]@U[:,:k].conj().T
        val=np.trace(Pi@K).real-np.log(pl[:k]).sum(); rec('dphi>=0 k=%s'%('m' if k==m else 'mid' if k>1 else 1),val)
        if k==m or pl[k]/pl[k-1]>1.05: rec('-|dphi-FD|',-abs(val-fd[k-1]))
        M=Psi(Pi); M=(M+M.conj().T)/2; ev=np.linalg.eigvalsh(M); rec('M>=0',ev[0]); rec('M<=I/s',1/s-ev[-1])
        c=pl[k-1]; H=(U[:,:k]*np.log(pl[:k]/c))@U[:,:k].conj().T; eH=fn(H,np.exp)
        rec('E0 term',np.trace(M@sum(a*DD(d,d@lg(d)) for a,d in zip(w,D))).real)
        for d in D:
            R=pw(d,.5); rec('Hiai-Petz',np.trace(pw(d,s)@(lg(R@eH@R)-lg(d)-H)).real)
    n+=1
print(mode,seed,'instances',n); [print('  %-18s %.3e'%x) for x in sorted(worst.items())]
