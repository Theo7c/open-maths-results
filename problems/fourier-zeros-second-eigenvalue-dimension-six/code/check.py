"""Numerical cross-check of PROOF.md (evidence, not proof). mpmath, 50 digits.
K_t (t in [0,1]) in R^5: support function (1-t)[1+eps Y + t(2mu+(mu+eps)Y-W)], Y zonal degree k, W from formula (6)."""
import sys
from mpmath import mp,mpf,cos,sin,sqrt,pi,besselj,findroot,diff
mp.dps=50
k=int(sys.argv[1]) if len(sys.argv)>1 else 30
mu=mpf(10)**-4; eps=mpf(10)**-14; N=110
def leg(N):
    import numpy as np
    X=[];W=[]
    for x in np.polynomial.legendre.leggauss(N)[0]:
        x=mpf(float(x))
        for _ in range(5):
            a,b=mpf(1),x
            for n in range(2,N+1): a,b=b,((2*n-1)*x*b-(n-1)*a)/n
            d=N*(x*b-a)/(x*x-1); x-=b/d
        X.append(x);W.append(2/((1-x*x)*d*d))
    return X,W
def geg(l,n,x):
    if n<0:return mpf(0)
    a,b=mpf(1),2*l*x
    if n==0:return a
    for m in range(2,n+1): a,b=b,(2*x*(m+l-1)*b-(m+2*l-2)*a)/m
    return b
h32=mpf(3)/2
def P(l,x): return geg(h32,l,x)/geg(h32,l,mpf(1))
def jets(l,al):                       # P_l(cos al) and its first two al-derivatives; also cot(al)*first derivative
    x,s=cos(al),sin(al); c=geg(h32,l,mpf(1))
    p1=3*geg(mpf(5)/2,l-1,x)/c; p2=15*geg(mpf(7)/2,l-2,x)/c
    return geg(h32,l,x)/c, -s*p1, s*s*p2-x*p1, -x*p1
Lam=lambda l,r:3*sqrt(pi/2)*besselj(l+h32,r)/r**h32
j=findroot(lambda t:sin(t)-t*cos(t),4.49)
X,Q=leg(N); al=[(x+1)*pi/2 for x in X]; q=[w*pi/2*sin(a)**3 for w,a in zip(Q,al)]; tot=sum(q); q=[w/tot for w in q]
mean=lambda f:sum(a*b for a,b in zip(q,f))
Y=[jets(k,a) for a in al]; Y2=[y[0]**2 for y in Y]; m2=mean(Y2)
co={}
for l in range(2,2*k+1,2):
    p=[P(l,cos(a)) for a in al]; c=mean([a*b for a,b in zip(p,Y2)])/mean([a*a for a in p])
    D=j*diff(lambda r:Lam(l,r),j)/Lam(l,j)
    co[l]=eps*mu*c*(4+D-k*(k+3)+mpf(l*(l+3))/2)
W=[[mpf(0)]*4 for _ in al]
for l,c in co.items():
    for i,a in enumerate(al):
        for m,z in enumerate(jets(l,a)): W[i][m]+=c*z
print('k',k,'<Y^2>*dim',mp.nstr(m2*mpf((k+1)*(k+2)*(2*k+3))/6,10),' sup|W|/(eps mu)',mp.nstr(max(abs(w[0]) for w in W)/eps/mu,5),' Lam_k(j)',mp.nstr(Lam(k,j),4))
def layer(t):
    """list of (x1,x2,weight*J,-dh/dt) for K_t"""
    out=[]
    for a,y,w,qq in zip(al,Y,W,q):
        A=[eps*z for z in y]; A[0]+=1
        B=[(mu+eps)*z-v for z,v in zip(y,w)]; B[0]+=2*mu
        h,h1,h2,hc=[(1-t)*(u+t*b) for u,b in zip(A,B)]
        vel=A[0]+t*B[0]-(1-t)*B[0]
        ca,sa=cos(a),sin(a)
        out.append((h*ca-h1*sa,h*sa+h1*ca,qq*(h+h2)*(h+hc)**3,vel))
    return out
L4=lambda z:2*besselj(1,z)/z if z else mpf(1)
def dg(lay,rho,psi):                  # -g'(t)/|S^4|
    c,s=cos(psi),sin(psi); return sum(w*v*cos(rho*c*a)*L4(rho*s*b) for a,b,w,v in lay)
L0p=diff(lambda r:Lam(0,r),j); main=-eps*mu*j*L0p*m2; gain=eps*mu*m2; rho1=j*(1+gain/2)
print("j|L0'(j)|",mp.nstr(-j*L0p,8),' predicted S(j,e)=',mp.nstr(main,8))
l0=layer(mpf(0)); psis=[pi/2*i/12 for i in range(13)]
v=[dg(l0,j,p)/main for p in psis]; print('S(j,e)/predicted over 13 directions: min',mp.nstr(min(v),8),'max',mp.nstr(max(v),8))
v=[dg(l0,rho1,p)/main for p in psis]; print('S(rho_1,e)/predicted (expect 1/2):',mp.nstr(min(v),8),mp.nstr(max(v),8))
# eigenvalue: Rayleigh bound with radial function R of K_0
num=den=mpf(0)
for (a,b,w,_),y in zip(l0,Y):
    R2=a*a+b*b; h=1+eps*y[0]; dth=w*h/R2**(mpf(5)/2)        # solid angle = h dS/|x|^5
    num+=dth*R2**h32*(1+(eps*y[1]/h)**2); den+=dth*R2**(mpf(5)/2)
print('sqrt(lambda_1(K_0))/j-1 <=',mp.nstr(sqrt(num/den)-1,6),'  rho_1/j-1 =',mp.nstr(gain/2,6))
# whole transform at |xi'|=rho_1: F(sigma)=(1/sigma) int_0^1 sin(sigma t)(-g'(t))dt
XT,QT=leg(48); T=[(x+1)/2 for x in XT]; lays=[layer(t) for t in T]
sig=[mpf(s) for s in ('0.01','1','2','3','4','4.49','5','5.7','7','9','12','16','20','30','45')]
worst=mpf(9)
for psi in (0,pi/7,pi/3,pi/2):
    d=[dg(L,rho1,psi) for L in lays]
    for s in sig:
        F=sum(w/2*sin(s*t)*z for w,t,z in zip(QT,T,d))/s
        worst=min(worst,F*(1+s*s)**2)
print('min over sigma grid and 4 directions of (1+sigma^2)^2 F:',mp.nstr(worst,6))
