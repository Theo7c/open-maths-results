"""CERTIFICATE (interval arithmetic, boxes): half-cap inequality K(L) < lambda_D(L0) for every real
eps=1/n in [0,1/4] and every L with alpha=-sqrt(n) cos L in [0,9/10], plus K(L)<n at alpha=9/10.
Formulas: roundB-notes.md section 2. usage: python b-halfcap-cert.py [k]  (k=2: only trial powers 2,3)"""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys,time,importlib; sys.dont_write_bytecode=True
from functools import cache
B=importlib.import_module('b-ivl'); iv,I,Fr,exp,PI,hull=B.iv,B.I,B.Fr,B.exp,B.PI,B.hull
SQ=(PI*Fr(1,2)).sqrt()
def r0(e): # int_0^{1/sqrt eps} w; increasing in eps, so use the two ends
    return hull(r0c(e.lo),r0c(e.hi))
@cache
def r0c(q): return r0pt(iv(q))
def r0pt(e):
    # Gamma recurrence, m=4 steps up, then SQ sqrt(1+e'/2)<=r0(e')<=SQ sqrt(1+e'/2+e'^2/8), e'=e/(1+8e)
    d=iv(e.lo/(1+8*e.lo),e.hi/(1+8*e.hi)); f=1/(1+8*e).sqrt()
    for i in range(4): f=f*(1+(2*i+1)*e)/(1+2*i*e)
    return SQ*hull((1+d*Fr(1,2)).sqrt(),(1+d*Fr(1,2)+d*d*Fr(1,8)).sqrt())*f
def W(e,x): # int_0^x (1-eps z^2)^(1/(2eps)-1) dz, 0<=x<=1
    s=iv(x);C=iv(1);x=Fr(x);N=16
    for k in range(1,N): C=C*(Fr(1,2)-e*k)*Fr(1,k); s=s+(-1)**k*(C*(x**(2*k+1)/(2*k+1)))
    t=Fr(1,2)*Fr(1,4)**(N-1)*x**(2*N+1)/(2*N+1)/(1-x*x/4); return s+iv(-t,t)
def E(e,a): # decreasing in eps
    return hull(Ec1(e.lo,a),Ec1(e.hi,a))
@cache
def Ec1(q,a): return E1(iv(q),a)
def E1(e,a): # (1-eps a^2)^(1/(2eps)); eps a^2<=1/4
    y=e*Fr(a)**2; s=iv(0);p=iv(1);N=26
    for k in range(N): s=s+p*Fr(1,k+1); p=p*y
    s=s+iv(0,Fr(1,4)**N*2); return exp(-(s*(Fr(a)**2/2)))
def polys(a,c):
    """u=y^2+c1 y^3+c2 y^4, y=z+a. returns coefficients (exact) of u^2 and (Gu)^2 as {k:[eps^0,eps^1,eps^2]}"""
    from math import comb
    u=[Fr(0)]*5
    for j,cj in zip((2,3,4),(Fr(1),)+c):
        for i in range(j+1): u[i]+=cj*comb(j,i)*a**(j-i)
    g=[[Fr(0),Fr(0)] for _ in range(5)]
    for i,ci in enumerate(u):
        g[i][0]-=i*ci; g[i][1]-=i*(i-1)*ci
        if i>=2: g[i-2][0]+=i*(i-1)*ci
    uu=[Fr(0)]*9; gg=[[Fr(0)]*3 for _ in range(9)]
    for i in range(5):
        for j in range(5):
            uu[i+j]+=u[i]*u[j]
            for p in (0,1):
                for q in (0,1): gg[i+j][p+q]+=g[i][p]*g[j][q]
    return uu,gg
Z=iv(0)
def pmul(p,d): # polynomial times d0+d1*eps, d0,d1 integers
    o=[Z]*(len(p)+1)
    for i,x in enumerate(p): o[i]=o[i]+I(x.a*d[0],x.b*d[0]); o[i+1]=o[i+1]+I(x.a*d[1],x.b*d[1])
    return o
def padd(p,q):
    n=max(len(p),len(q)); return [(p[i] if i<len(p) else Z)+(q[i] if i<len(q) else Z) for i in range(n)]
def prange(p,e1,e2): # range of a polynomial (coefficients = tiny intervals) on [e1,e2]: Taylor form at the midpoint
    m=iv((e1+e2)/2);h=iv(-(e2-e1)/2,(e2-e1)/2);q=list(p);n=len(q)
    for i in range(n):
        for j in range(n-2,i-1,-1): q[j]=q[j]+m*q[j+1]
    r=Z;hk=iv(1)
    for x in q: r=r+x*hk; hk=hk*h
    return r
def Kok(e1,e2,a,c,nu,pol):
    """certify (K/n)^2<nu^2 on eps in [e1,e2]: F=int (Gu)^2 w - nu^2 int u^2 w <0. The moments are
    M_k=(k-1)/(1+(k-1)eps) M_{k-2} + (-a)^{k-1} E/(1+(k-1)eps), so F*prod_{j=1..7}(1+j eps)=A(eps)M_0+B(eps)E, A,B with tiny interval coefficients"""
    uu,gg=pol; 
    # downward elimination: coefficients of M_k as polynomials over a common denominator
    co=[[iv(gg[k][0]-nu*nu*uu[k]),iv(gg[k][1]),iv(gg[k][2])] for k in range(9)]; Ec=[Z]; ap=[iv((-a)**k) for k in range(9)]
    for k in range(8,1,-1):
        d=(1,k-1); top=co[k]
        for j in range(k): co[j]=pmul(co[j],d)
        Ec=padd(pmul(Ec,d),[x*ap[k-1] for x in top]); co[k-2]=padd(co[k-2],[I(x.a*(k-1),x.b*(k-1)) for x in top])
    Ec=padd(Ec,co[1]); e=iv(e1,e2)      # M_1=E
    return (prange(co[0],e1,e2)*(r0(e)+W(e,a))+prange(Ec,e1,e2)*E(e,a)).b<0
def bok(e,a2,b): # quantile at alpha=a2 is >b
    return (W(e,b)+(W(e,a2)-r0(e))*Fr(1,2)).b<0
def nuok(e,b,nu): # Lemma B
    return (2*(nu-1)**2-(1+2*e*nu)*(nu*b*b)).b<=0 and (2+2*e-nu).a>0
def main(kmax):
    import numpy as np
    from scipy.linalg import eigh
    from scipy.special import beta
    f=lambda x:float(x.lo+x.hi)/2
    rat=lambda x,d=1024:Fr(round(x*d),d)
    def Wf(e,x):
        s=x;C=1.
        for k in range(1,16): C*=(.5-e*k)/k; s+=(-1)**k*C*x**(2*k+1)/(2*k+1)
        return s
    def plan(ef,a1,a2):   # floating suggestions only: trial coefficients, nu, b
        e=iv(Fr(ef)); 
        En=f(E(e,a1));al=float(a1);ee=float(ef);R=.5*beta(.5,.5/ee)/ee**.5;M=[R+f(W(e,a1)),En]
        for k in range(2,9): M.append(((k-1)*M[k-2]+(-al)**(k-1)*En)/(1+ee*(k-1)))
        P=np.polynomial.Polynomial; z=P([0,1.]); us=[(z+al)**j for j in range(2,kmax+1)]
        g=[(1-ee*z*z)*u.deriv(2)-z*u.deriv() for u in us]; J=lambda p:sum(c*M[k] for k,c in enumerate(p.coef))
        A=np.array([[J(x*y) for y in g] for x in g]);D=np.array([[J(x*y) for y in us] for x in us])
        w,v=eigh(A,D); v=v[:,0]/v[0,0]; K=w[0]**.5
        target=(R-Wf(ee,float(a2)))/2; lo,hi=0.,1.
        for _ in range(40):
            m=(lo+hi)/2
            if Wf(ee,m)<target: lo=m
            else: hi=m
        b=lo; A2=2-2*ee*b*b; B2=-4-b*b; nu=(-B2+(B2*B2-8*A2)**.5)/(2*A2)
        c=tuple(rat(x) for x in v[1:])+(Fr(0),)*(4-kmax); return c,K,nu,b
    grid=[Fr(x) for x in ('0','0.006','0.014','0.024','0.037','0.053','0.074','0.1','0.135','0.18','0.24','0.32','0.43','0.6','0.9')]
    tot=0;worst=0
    pairs=list(zip(grid,grid[1:])); pairs=pairs[int(sys.argv[2]):int(sys.argv[3])] if len(sys.argv)>3 else pairs
    for a1,a2 in pairs:
        todo=[(Fr(j,64),Fr(j+1,64)) for j in range(16)];n=0
        while todo:
            e1,e2=todo.pop(); e=iv(e1,e2); c,K,nu,b=plan((e1+e2)/2,a1,a2)
            done=False
            if nu>K:
                for th in (.5,):
                    nn=rat(K+(nu-K)*th,2**16); bmin=(2*(float(nn)-1)**2/float(nn)/(1+2*float(e1)*float(nn)))**.5; bb=rat(bmin+2e-5,2**16)
                    if nuok(e,bb,nn) and bok(e,a2,bb) and Kok(e1,e2,a1,c,nn,polys(a1,c)): done=True;break
            if done: n+=1; worst=max(worst,1/float(e2-e1))
            else:
                assert e2-e1>Fr(1,2**16),('stuck',float(a1),float(a2),float(e1),K,nu)
                m=(e1+e2)/2; todo+=[(m,e2),(e1,m)]
        tot+=n; print(f"alpha in [{float(a1)},{float(a2)}]: all eps in [0,1/4] certified, {n} boxes",flush=True)
    a=grid[-1]; todo=[(Fr(j,64),Fr(j+1,64)) for j in range(16)];n=0
    while todo:
        e1,e2=todo.pop(); c,K,_,_=plan((e1+e2)/2,a,a)
        if Kok(e1,e2,a,c,Fr(1),polys(a,c)): n+=1
        else: assert e2-e1>Fr(1,2**16); m=(e1+e2)/2; todo+=[(m,e2),(e1,m)]
    print(f"K<n at alpha=0.9: all eps certified, {n} boxes. total {tot+n}, smallest box 1/{worst:.0f}")
if __name__=='__main__':
    t=time.time(); 
    # rule tests: enclosures must contain independent high-precision values
    from mpmath import mp,mpf,quad,beta,exp as mexp; mp.dps=30
    for e in (Fr(1,4),Fr(1,7),Fr(1,50)):
        m=mpf(e.numerator)/e.denominator; w=lambda z:(1-m*z*z)**(1/(2*m)-1)
        for v,x in ((quad(w,[0,mpf('0.7')]),W(iv(e),Fr(7,10))),(beta(mpf(1)/2,1/(2*m))/(2*m**0.5),r0(iv(e))),((1-m*mpf('0.81'))**(1/(2*m)),E(iv(e),Fr(9,10)))):
            assert mpf(x.a)/B.ONE<=v<=mpf(x.b)/B.ONE,(e,v,x)
    assert mpf(E(iv(0),Fr(9,10)).a)/B.ONE<=mexp(-mpf('0.405'))<=mpf(E(iv(0),Fr(9,10)).b)/B.ONE
    main(int(sys.argv[1]) if len(sys.argv)>1 else 4); print('seconds',round(time.time()-t,1))
