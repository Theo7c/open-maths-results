"""PLATE corner repair (2026-12-29): review-round38/corner_arb.py with the torsion integral of the closing corrected. usage: corner-arb2.py idx [eps0]
Only the part after the comment CHANGED differs. Th1 = int_0^p T, T(s) = int_s^V v/I(v)^2 dv, now has a true upper bound:
  Th1/p <= t2 H^2/X + R,  R = h2 + J + 1/(2 b^2 lp),  J = sqrt(pi/2) + log x, x^2 = 2 log(1/(2p))   (problems/PLATE/CORNER.md, section 2).
The first term grows as eps -> 0. The matrix is therefore evaluated with lambda = H^2/4 (Cheeger, p <= eps), which grows at the same rate (CORNER.md, section 3).
Same matrix, same ranges x0,x1, same sign tests as before; nothing else is relaxed."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys,flint,time
import scipy.special as sp,numpy as np
from flint import arb,fmpq
flint.ctx.prec=100
t0=time.time()
up=lambda a:arb(a.upper());lo=lambda a:arb(a.lower());PI=arb.pi()
def sq(a):return a.sqrt()
def Phi(x):return (x/sq(arb(2))).erfc()/2                                 # P(Z>x)
def phi(x):return (-x*x/2).exp()/sq(2*PI)
def reg(n,y):h=arb(n)/2;return arb.beta_lower(h,h,y,1) if BL else arb.beta_lower(y,h,h,1)
BL=True
try:
    v=reg(7,arb(1)/2)
    if not abs(float(v)-.5)<1e-9:BL=False
except Exception:BL=False
assert abs(float(reg(7,arb(1)/2))-.5)<1e-9
def geo(n):                                                                # functions of theta (sphere) or X (Gauss): density, covolume, volume, C, step scale
    if n is None:return phi,(lambda x:Phi(-x)),Phi,(lambda x:x)
    m=n-1;Z=(arb(n+1)/2).gamma()/(arb(n)/2).gamma()/sq(PI*m);r=sq(arb(m))
    return (lambda x:Z*(x/r).sin()**m),(lambda x:reg(n,(x/r/2).sin()**2)),(lambda x:reg(n,(x/r/2).cos()**2)),(lambda x:-r*(x/r).cos()/(x/r).sin())
def pos(n,v):
    if n is None:return float(sp.ndtri(v))
    return 2*np.arcsin(np.sqrt(sp.betaincinv(n/2,n/2,v)))*np.sqrt(n-1)
def H(n,v,side):                                                           # side -1: lower bound, +1 upper bound of I(v)/v, decreasing in v
    w,c,_,_=geo(n);x=pos(n,float(v));x=arb(x+abs(x)*1e-10*(-side))
    q=c(x);assert (q-v)*(-side)>0
    return lo(w(x)/q) if side<0 else up(w(x)/q)
def tails(n,v1,N=3000):
    """upper bounds b1,b2,h2 (t from v1 to 1)"""
    w,c,d,C=geo(n);a=pos(n,v1)*(1+(1e-10 if n is None else -1e-10));a=min(a,pos(n,v1));assert c(arb(float(a)))<=arb(v1);m=pos(n,.5);e=6.5 if n is None else pos(n,.5)*2-pos(n,1e-10)
    g=np.unique(np.concatenate([np.linspace(a,m,N//2),np.linspace(m,e,N//2)]));im=int(np.argmin(abs(g-m)))
    x=[arb(float(q)) for q in g];x[im]=arb(0) if n is None else PI*sq(arb(n-1))/2;W=[w(q) for q in x];D=[d(q) for q in x]
    b1=h2=arb(0);inc=[]
    for i in range(len(x)-1):
        dx=x[i+1]-x[i];wm=lo(W[i]) if i<im else lo(W[i+1]);b1+=up(D[i]*D[i]/wm*dx);inc.append(up(D[i]/wm*dx))
        if i<im:h2+=up(dx/wm)
    S=[arb(0)]*len(x)                                                      # |S(x)-S(1/2)| upper
    for i in range(im-1,-1,-1):S[i]=up(S[i+1]+inc[i])
    for i in range(im,len(x)-1):S[i+1]=up(S[i]+inc[i])
    b2=arb(v1)*S[0]**2
    for i in range(len(x)-1):b2+=up((S[i] if i<im else S[i+1])**2*(W[i+1] if i<im else W[i])*(x[i+1]-x[i]))
    Ce=lo(C(x[-1]));t=S[-1];assert Ce>0;b1+=up(D[-1]/Ce**2);b2+=up(W[-1]*(t*t/Ce+2*t/Ce**3+2/Ce**5))
    return up(b1),up(b2),up(h2)
def run(n1,n2,e0,a,v2,show=True):
    e0=arb(e0);v1=e0*a;mu=arb(1)/(n1-1);h1=H(n2,v1,-1);q=h1*h1-4*(1+mu);assert h1>0 and q>0                          # h1 is squared
    C=lo((h1+sq(q))/2/(1+mu));al=lo(1/(1+mu+1/C**2));assert al>fmpq(3,4)
    X=up(e0*H(n1,e0,1)**4);Hl=H(n2,e0,-1);rho=v2/e0;V=1-e0;assert Hl>0
    b1,b2,h2=tails(n2,float(v1)*(1-1e-12))
    if n2 is None:i1=1-2*rho.log()/rho-1/rho**2;i0=1-1/rho
    else:g=1-arb(2)/n2;i1=((1-rho**(1-2*g))/(2*g-1)-2*rho**(-g)*(rho**(1-g)-1)/(1-g)+rho**(-2*g)*(rho-1))/g**2;i0=(1-rho**(-g))/g
    w1=lo((1-v2)**3*i1);w2=up(1/((2*al-1)**2*(4*al-3)));L=up(X/w1);Lo=lo(1/((sq(w2/X)+sq(b2))**2+1));assert w1>0 and L<arb(1)/2
    M=lo(sq(1-L));t1=lo((1-v2)**2*i0);t2=up(1/(2*al-1));k0=lo(Lo*t1/X*M);k1=up(L*((t2/X+b1/Hl**2)/V+1/Hl**2)/V)
    assert t1>0 and M>0 and k0>0;C0=up(1/(1-L));C2=up(sq(C0*L)/V*sq(1/(k0*Hl**2)**2+V/M**2))
    def lam(P):
        p=P*e0;c=[arb(0)]
        if p<.5:c.append(H(None,up(p),-1)**2/4)
        for j,z in((1,arb(0)),(2,arb(1)),(3,sq(arb(3))),(4,sq(3+sq(arb(6)))),(5,sq(5+sq(arb(10)))),(6,arb('3.3243'))):
            if p<=Phi(z):c.append(arb(j))
        if p<v1:c.append(Hl**2/4*(P**(-2*(1-al)) if P>1 else 1))
        return lo(max(c,key=lambda t:float(t)))
    P=up(L/(1-L)**2/e0);hist=[float(P)];assert P*e0<.5
    for it in range(12):
        la=lam(P);p=P*e0;assert la>0;lg=lo(1-L/la**2*(1+p/V));assert lg>0
        Dd=up(1/(1-L/(la*la*lg)));assert Dd>0
        kB=up(sq(L*Dd)/la)
        if it:kB=min(kB,up(k1*sq(P*X)/la),key=float)
        Am=up((2*kB/lg)**2);L2=up(kB**2/lg);assert Am+L2<1
        r=lo(1-L2/(1-Am));l=up(sq(L2/r));aa=lo(1-Am-C0*l*l);ah=lo(sq(1-Am)-sq(C0)*l);assert aa>0 and ah>0
        a1=lo(sq(aa));Ml=lo(a1*M-sq(C0)*l*sq(L));assert Ml>0
        qk=None
        for i in(18,15,12,10,8,6,4,2):
            t=arb(i)/20
            if ah*ah*((1-t)*k0)**3*w1*w1/3>C0*l*l:qk=lo(t*ah);break       # X/Lam*>=w1
        assert qk is not None
        def cell(Q):
            e1=lo(Q*w1)
            f=lambda y:2*((1+y).log()-y/(1+y))-(y+1-2*(1+y).log()-1/(1+y))/e1
            F=lambda y:f(y) if y<=e1 else f(e1)+e1*(1/(1+e1)-1/(1+y)) if y>e1 else None
            t=up(l*l/(Ml*Q*(1-2*v1)));y=arb('.001')
            while not F(y)>t:
                y=lo(y*arb('1.02'))
                assert y<a-1
            m=60;ys=[y*arb(10)**(arb(-4*(m-j))/m) for j in range(m+1)];y0=ys[0]
            R=sq(1/((1-y0/(2*e1))/(1+y0)**2));best=up(R);assert best.is_finite()
            for u,v in zip(ys,ys[1:]):
                Fu=lo(F(lo(u)));assert Fu>0                                # F increases: its least value on the cell is at the LOWER end of u (REVIEW-OUTSIDE-5, fault 1)
                zz=up((1-(1+up(v))**(1-2*al))/(2*al-1)/sq(Fu));assert zz.is_finite();best=up(best.max(zz))   # maximum taken in Arb, not on rounded floats
            return up(best/w1/k0/sq(Ml*Q*(1-2*v1)))
        for _ in range(8):Cx=cell(lo(qk*k0));qk=max(qk,lo(a1-(C2+Cx)*l),key=float)
        kb=lo(r*qk*k0-L*sq(Am)*sq(p)/la/V/Hl**2);Pn=P
        if kb>0:Pn=min(Pn,up(L*Dd/kb**2/X),key=float)
        Pn=min(Pn,up(k1**2*X*(1+Pn)**2/(la*la*lg*qk*Ml*k0)),key=float);hist.append(float(Pn))
        if Pn>P*arb('.999'):break
        P=Pn
    p=up(P*e0);la=lam(P);lp=lo((1/p).log());assert lp>1
    b=lo(H(None,p,-1)/sq(2*(1/p).log()));assert b>0;KP=up(k1*sq(P*X))                 # bound for k sqrt(p)
    Bk=up(KP/la);base=up(1/(b*b*lp)+t2/H(None,p,-1)**2+P*t2/Hl**2+2*p*h2)
    cg=lo(qk*k0*Ml/(1+P)**2);assert cg>0;z=up(16*k1**4*X**4/(r*Lo*(cg*r*lg*la)**2)/Hl**8)
    TH=lambda x:up(base+(3+up((z/(x*x)).log()).max(arb(0))/lp).log()/(2*b*b))
    K=up(sq(L));ee=up(L*p/la**2/V)
    S0=up(2*Bk+(1-lg)*sq(Am));S1=up(C2+Cx+(C0-1)*l);sb0=up(L*p/la/V+KP*S0);sb1=up(KP*S1)   # sqrt(p) b0, sqrt(p) b1
    # CHANGED: Th1^(1/2) b0 <= h Tb0, Th1^(1/2) b1 <= h Tb1 and lambda >= h^2 laD, with h = H/Hl >= 1, for every eps <= eps0
    assert P<1 and p<arb('1e-6')
    J=sq(PI/2)+(2*(1/(2*p)).log()).log()/2;assert J>0 and 4*al-3>1/(2*(1/(2*p)).log()*J)   # X J decreases as eps decreases. J is a full enclosure: it stands in a denominator here (fault 2)
    Rr=up(h2+J+1/(2*b*b*lp))                                               # the torsion bound takes the upper end
    tau=up(sq(t2+Rr*X/Hl**2));Tb0=up(Hl*tau*(sq(X)/w1*p/la/V+k1*sq(P)*S0));Tb1=up(Hl*tau*k1*sq(P)*S1);laD=lo(Hl**2/4)
    if OLD:Tb0,Tb1,laD=sq(base)*sb0,sq(base)*sb1,la
    def ok(R):
        for x0,x1 in((0,3),(3,7),(7,14),(14,0)):
            x0,x1=arb(x0)/20,arb(x1)/20
            for j in range(1,20):
                y0=arb(j)/20;s=2*laD*y0;A=[[2*laD*(y0*(1-ee)-y0*y0)-R*(K*ee+2*sb0),-(2*y0+R)*K,-R*sb1],[0,s,arb(0)],[0,0,s]]
                v=[Tb0+sq(TH(x1))*K*x1,arb(0),Tb1] if x0==0 else [Tb0,sq(TH(x0))*K,Tb1]
                m=[[A[min(i,j)][max(i,j)]-R*v[i]*v[j] for j in range(3)] for i in range(3)]
                d2=m[1][1]*m[2][2]-m[1][2]**2;det=m[0][0]*d2-m[0][1]*(m[0][1]*m[2][2]-m[1][2]*m[0][2])+m[0][2]*(m[0][1]*m[1][2]-m[1][1]*m[0][2])
                if m[2][2]>0 and d2>0 and det>0:break
            else:return False
        return True
    a_,b_=0.,1.
    while ok(arb(b_)):a_,b_=b_,2*b_
    for _ in range(10):
        c=(a_+b_)/2
        if ok(arb(c)):a_=c
        else:b_=c
    print(n1,n2 or 'inf','OLD' if OLD else 'NEW','Th1/p<= %.4g (old bound %.3g) laD %.4g la %.4g Tb0 %.3g Tb1 %.3g K %.3g'%tuple(map(float,(t2/(e0*Hl**2)+Rr,base,laD,la,Tb0,Tb1,K))),'MARGIN(Arb) %.4g'%a_,' '.join('%s %.4g'%(s,float(v)) for s,v in dict(al=al,X=X,H=Hl,L=L,k0=k0,k1=k1,b1=b1,b2=b2,h2=h2,C2=C2,Cx=Cx,l=l,la=la).items()),'P',' '.join('%.3g'%h for h in hist),'t %.0f'%(time.time()-t0),flush=True)
OLD=len(sys.argv)>3 and sys.argv[3]=='old'                                # control: the matrix as it was coded before
R=[(7,7,300),(8,8,300),(9,10,300),(11,14,300),(15,30,300),(31,None,100)][int(sys.argv[1])]
run(R[0],R[1],sys.argv[2] if len(sys.argv)>2 else '1e-6',R[2],arb('.01'))
