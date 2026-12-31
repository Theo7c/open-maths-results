"""Finds and checks (exact rationals) the polynomial certificates used in lean/NEUMANN/Cert.lean.
Sector of angle 32/27. t = r^2. Needs numpy, scipy (search only); the checks use Fractions."""
import numpy as np, scipy.linalg as sl
from fractions import Fraction as Q
from math import comb
from scipy.special import jv
from numpy.polynomial import chebyshev as Ch, legendre as Lg
c0,c1,m0,N0=Q(1444,100),Q(29,2),Q(146,10),Q(7026,1000)
a=Q(32,27); be=2/a
def rat(x,d): return Q(round(float(x)*d),d)
def add(*ps):
    n=max(map(len,ps)); return [sum((p[i] for p in ps if i<len(p)),Q(0)) for i in range(n)]
def sc(k,p): return [k*x for x in p]
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def der(p): return [i*x for i,x in enumerate(p)][1:] or [Q(0)]
def sh(p,k): return [Q(0)]*k+p
def ev(p,x): return sum(c*x**i for i,c in enumerate(p))
def bern(p,n=None):
    n=n or len(p)-1; return [sum(Q(comb(i,k),comb(n,k))*p[k] for k in range(min(i,len(p)-1)+1)) for i in range(n+1)]
def good(p,name,strict=False):
    for n in range(len(p)-1,len(p)+30):
        b=bern(p,n)
        if min(b)>=0 and (not strict or min(b)>0): print(name,'Bernstein degree',n,'min',float(min(b))); return n
    print(name,'FAILS',float(min(b)), [float(ev(p,Q(i,10))) for i in range(11)]); return None
def fit(f,d,den):
    k=np.cos(np.pi*(np.arange(60)+.5)/60); x=(k+1)/2
    c=np.polynomial.Polynomial(Ch.cheb2poly(Ch.chebfit(k,f(x),d))); c=c(np.polynomial.Polynomial([-1,2])); return [rat(y,den) for y in c.coef]
if __name__=='__main__':
    # 1. odd modes: 2 t q' + q^2 + c0 t <= N0, q(1) >= 0
    nu=float(N0)**.5-2e-4; 
    for ce in (14.45,14.455,14.46):
      for d in (3,4,5,6):
        k=ce**.5; f=lambda t:(lambda x:x*(jv(nu-1,x)-jv(nu+1,x))/2/jv(nu,x))(k*np.sqrt(t))
        q=fit(f,d,10**4); r=add([N0],sc(-1,mul(q,q)),sc(-2,sh(der(q),1)),[0,-c0])
        print('q',ce,d,float(ev(q,1)),[str(x) for x in q]); 
        if good(r,'odd'): break
    # 2. radial, mean zero: psi = t p(t): 4 t psi'' + m0 psi <= 0, psi > 0 on (0,1]
    for d in (5,6,7,8):
        me=14.64; p=[1.0]
        for i in range(1,d+1): p.append(p[-1]*(-me/4)/(i*(i+1)))
        psi=[Q(0)]+[rat(x,10**6) for x in p]
        print('psi',d,[str(x) for x in psi],float(ev(psi,1)))
        if good(psi[1:],'pos',True) and good(add(sc(-4,sh(der(der(psi)),1)),sc(-m0,psi))[1:],'ode'): break
    # 3. radial functional, F(c1) >= 0. minimise E+2f(1)+2be int f by poly U, U'(0)=be, U'(1)=-1, mean 0
    K=lambda c:(lambda s:(Q(1,2)+s/4+s*s/6/(1-s)))(c/(4*N0))
    for d in (5,6,7,8,9):
        X,W=Lg.leggauss(60);X=(X+1)/2;W=W/2
        # least squares on rho = [(rU')'+c1 r U - be]/r - lam
        n=d+1; col=[]
        for i in range(n): col.append((i*i*X**(i-2) if i>=2 else 0*X)+float(c1)*X**i if i!=1 else float(c1)*X)
        # unknown u_i (i!=1), lam ; u1=be
        A=np.array([col[i] for i in range(n) if i!=1]+[-np.ones_like(X)]).T; b=-float(be)*col[1]
        w=np.sqrt(W*X)[:,None]; idx=[i for i in range(n) if i!=1]
        C=np.array([[i for i in idx]+[0],[1/(i+2) for i in idx]+[0]],float); e=np.array([-1-float(be),-float(be)/3])
        AA=A*w; H=AA.T@AA; KKT=np.block([[H,C.T],[C,np.zeros((2,2))]]); s=np.linalg.solve(KKT,np.append(AA.T@(b*w[:,0]),e))
        u=[Q(0)]*n; u[1]=be
        for j,i in enumerate(idx): u[i]=rat(s[j],10**4)
        lam=rat(s[len(idx)],10**4)
        # exact constraints via u0 and u2
        r1=-1-sum(i*u[i] for i in range(n) if i!=2); u[2]=r1/2
        u[0]=-2*sum(u[i]/(i+2) for i in range(1,n))
        I=lambda p:sum(x/(i+1) for i,x in enumerate(p))
        dU=der(u); LU=I(sh(mul(dU,dU),1))-c1*I(sh(mul(u,u),1))+2*ev(u,1)+2*be*I(u)
        rr=add(der(sh(dU,1)),sc(c1,sh(u,1)),[-be,-lam]); assert rr[0]==0
        rho=rr[1:]; sl_=I(sh(mul(rho,rho),1))/(m0-c1)
        P=2+a;A_=a/2; F=P*P/A_+c1*(a*(LU-sl_)-a/3*K(c1))
        print('U',d,'F(c1)>=',float(F),'slack',float(sl_),[str(x) for x in u],str(lam))
        if F>0: break
    # 4. upper radial trial p(r^2), mean zero
    n=4; e=[0,2,4,6]
    Qm=np.array([[(float(a)*((i*j/(i+j) if i+j else 0)-float(c0)/(i+j+2))) for j in e] for i in e]); l=np.array([2*float(a)+4/(i+1) for i in e]); m=np.array([1/(i+2) for i in e])
    s=np.linalg.solve(np.block([[2*Qm,m[:,None]],[m[None],np.zeros((1,1))]]),np.append(-l,0))[:4]
    z=[rat(x,1000) for x in s]; z[0]=-2*sum(z[i]/(2*i+2) for i in range(1,4))
    G=lambda c:a*(sum(z[i]*z[j]*((Q(4*i*j,2*i+2*j) if i+j else 0)-c*Q(1,2*i+2*j+2)) for i in range(4) for j in range(4)))+sum(z[i]*(2*a+Q(4,2*i+1)) for i in range(4))
    print('trial',[str(x) for x in z],'F(mu2)<=',float(P*P/A_+c0*G(c0)),float(P*P/2/A_))
    # 5. odd trial A r^2 sin2 + (B r^3+C r^5+D r^7) sin3
    import sys; h=float(a)/2; F=[(2,2),(3,3),(3,5),(3,7)]
    ss=lambda k,l:(h if k==l else np.sin((k-l)*h)/(k-l))-np.sin((k+l)*h)/(k+l); cc=lambda k,l:(h if k==l else np.sin((k-l)*h)/(k-l))+np.sin((k+l)*h)/(k+l)
    Ke=np.array([[(p*q*ss(k,l)+k*l*cc(k,l))/(p+q) for l,q in F] for k,p in F]);M=np.array([[ss(k,l)/(p+q+2) for l,q in F] for k,p in F])
    w,v=sl.eigh(Ke,M); v=np.round(v[:,0]/v[0,0],2); print('odd trial',v,(v@Ke@v)/(v@M@v), 'K-c1M',v@Ke@v-float(c1)*(v@M@v))
