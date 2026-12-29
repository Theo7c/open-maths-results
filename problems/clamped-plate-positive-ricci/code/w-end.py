"""Endgame near fraction 1 for n = 5, 6, 7 (roundW-notes): all rho=pi-R in (0,rho1]. Usage: w-end.py n rho1.
P(C,e) stands for the monomial C rho^e. Upper bounds f<=C rho^e hold for ALL rho<=rho1; sums use rho^e2<=rho1^(e2-e1) rho^e1. Interval arithmetic for C."""
import sys,importlib; sys.dont_write_bytecode=True; from fractions import Fraction as F; from mpmath import mp,iv,mpf
W=importlib.import_module('w-lib'); I,lo,hi=W.I,W.lo,W.hi
f_=lambda x:iv.mpf(x.numerator)/x.denominator if isinstance(x,F) else iv.mpf(x)
def end(n,rs,par):
    W.set_n(n); m=n-1; r1=I(mpf(rs)); VT=W.VT; one=iv.mpf(1); q_=lambda a,b=1:iv.mpf(a)/b
    pw=lambda c,e:iv.exp(f_(e)*iv.log(c))
    class P:
        def __init__(s,c,e=0): s.c=I(hi(iv.mpf(c))); s.e=F(e); assert lo(s.c)>=0
        def __add__(s,o):
            o=o if isinstance(o,P) else P(o)
            if hi(s.c)==0: return o
            if hi(o.c)==0: return s
            a,b=(s,o) if s.e<=o.e else (o,s); return P(a.c+b.c*pw(r1,b.e-a.e),a.e)
        __radd__=__add__
        def __mul__(s,o): o=o if isinstance(o,P) else P(o); return P(s.c*o.c,s.e+o.e)
        __rmul__=__mul__
        def pow(s,x): x=F(x); assert x>0; return P(pw(s.c,x),s.e*x)
        def at(s): return hi(s.c*pw(r1,s.e))         # value at rho1
    def small(p,b): assert p.e>=0 and p.at()<b,("small",p.at(),p.e); return I(p.at())
    def less(p,c,e): assert p.e>=e and hi(p.c*pw(r1,p.e-e))<lo(c),("less",mp.nstr(p.c,4),p.e,mp.nstr(c,4),e); return mp.nstr(lo(c)/hi(p.c*pw(r1,p.e-e)),4)
    # K*^2 <= kappa rho^(n-4): test function 1-g, X=sin^2(beta/2), s=sqrt X, s0=sin(rho/2)<=rho/2
    A0=q_((n-2)*(n-4),4); s4=pw(r1/2,n-4)
    den=VT-r1**n/n-2*q_(n-2,2)*s4*iv.mpf(2)**n/2/(q_(n,2)*(q_(n,2)+1)); assert lo(den)>0
    kap0=16*A0**2*(q_(1,n-4)+q_(n+2,2)**2/(8-n)*s4)/den; L=P(kap0,n-4); K=L.pow(F(1,2)); K1=I(K.at()); assert hi(K1)<n
    # csc^m primitive: int_beta^(pi/2) sin^-m <= sum c s^-p
    def psi(m):
        if m<=2: return [(one,1)]
        return [(q_(1,m-1),m-1)]+[(c*(m-2)/(m-1),p) for c,p in psi(m-2)]
    Ps=psi(m); sr=1-r1**2/6                           # sin rho>=sr rho
    Psi_rho=sum((P(c/sr**p,-p) for c,p in Ps),P(0)); Psi_1=sum(c/iv.sin(iv.mpf(1))**p for c,p in Ps)
    # two caps
    h=VT/2; k0=h/(iv.pi/2); J0=1-K1*k0*iv.pi**2/8; assert lo(J0)>0,"J0"
    cp=k0/J0; CD=(cp*cp+k0*k0)*k0*(cp+k0); va=h/pw(iv.pi/2,n); Ca=CD*pw(1/va,F(4,n)); m0=iv.exp(K1*k0*iv.pi**2/8)/(h-r1**n/n); w=F(n-4,n)
    Wf=lambda s:m0*s**(2*m)+K1*sum(c*s**(2*m-p) for c,p in Ps)
    assert lo(iv.mpf(2)**n*iv.cos(r1)**m)>30; e=pw(va*29/30,w); N=400; b0=q_(3,10); assert hi(Ca*K1/2*(m0+K1*sum(c for c,p in Ps))*b0**4)<lo(e),"twocap small beta"
    for i in range(N):
        b,b2=[b0+(iv.pi/2-b0)*j/N for j in (i,i+1)]; assert hi(Ca*K1/2*Wf(iv.sin(I(lo(b),hi(b2))) if i<N-1 else one))<lo(e*b**(n-4)),("twocap beta",i)
    W2=P(m0*iv.mpf(2)**(2*m),2*m)+sum((K*P(c*iv.mpf(2)**(2*m-p),2*m-p) for c,p in Ps),P(0)); nu=(P(q_(n,n+4)*Ca)*K*W2).pow(1/w)
    less(nu,29*sr**m/n,n)
    a=P(n*nu.c,nu.e).pow(F(1,n))*q_(101,100); a1=I(a.at()); fa=1-a1**2/6; assert a.e>=1 and hi(a1)<lo(r1) and lo(q_(101,100)**n*fa**m)>1
    T=P(1/(2*n*fa**m))*a.pow(2)
    tau=P(k0*iv.pi**2/8)+P(VT)*Psi_rho; G1=Psi_rho+P(Psi_1)
    s1=T+sum((P(nu.c*c*pw(1/(a.c*fa),p),nu.e-p*a.e) for c,p in Ps),P(0))+nu*Psi_rho; g2=tau*s1; ep=small(L*g2,mpf('.01')); kf=L*(1/(1-ep))
    gam=P(1/((n-2)*iv.sin(one)**m))+P(iv.pi**(n-2))*G1; nt=((gam*q_(1,n)).pow(2)*q_(1,n-4)+(gam*q_(1,n)+P(q_(1,2))).pow(2)*q_(1,n)).pow(F(1,2))
    U1=L*(nt*(1/(iv.sin(one)**m*q_(8-n,2)))+tau*G1*iv.sqrt(VT))
    x0=iv.sqrt((1-ep)/L.c); ex=-L.e/2; xl=lo(x0*pw(r1,ex)); assert xl>mpf(1)/n; c0=x0*iv.sqrt((1-1/(n*I(xl)))/VT)       # c>=c0 rho^ex
    ic=P(1/c0,-ex); k=L*tau*(1/iv.sqrt(VT-r1**n/n))
    # closing, constant parameters
    kv,tv,xv=par; q,kap,wr,x,th,sf=q_(1,2),q_(kv),q_(1),iv.mpf(xv)/n,iv.mpf(tv),q_(1,2); t=iv.mpf(float(L.at()*2/(4*(2/mpf(n))*(2*n-2)**2))); aa=q_(2,n); p=aa-x; r=t*(1/q-1); sg=(p-r)*sf; cc=1-2*aa; Cm=max(hi(cc),hi(cc+r)); Cd=1-aa+I(Cm)**2/(4*x)
    U2=U1*(1+kap); Jm=U2*(1+wr/2); kW=P(k.c/(U2.c*wr),k.e-U2.e); G=2*(n-1)-t*(1-q)*small(kW,mpf(1)); G=I(lo(G)); at=(1+t)**2; L1=I(L.at())
    assert lo(4*t*(p+t)*G*G)>hi(L1*at*at),"(a)"
    assert lo(sg)>0 and hi(r)<1; eta=T*(1+th); q2=L*r+L*L*(1/(4*sg*G*G)); tiny=q2*eta; e2=L*(at/G)
    ra=less(e2*(1-q)+Jm*ic*(t/q)+tiny,p*(1-q)**2/eta.c,-eta.e); assert lo((2*p*(1-q)-r)/I(eta.at()))>hi(L1/G)
    Ap=e2*e2*((1+1/kap)**2/4/p); AT=(P(p/(1+th)**2)+q2*T*T)*(1+1/th)**2                     # A- T^2
    need=tau*L*2*(P(Cd)+Ap*tau*tau+AT*2*(1+I(small(g2*kf,mpf(1)))))+kf.pow(F(1,2))+tiny+Jm*ic*r
    rd=less(need,p/eta.c,-eta.e); return 'K*<='+mp.nstr(hi(K1),5),T.e,"ratios (b) %s (d) %s"%(ra,rd),"fraction>=1-"+mp.nstr(hi(W.V(r1)/VT),4)
if __name__=="__main__":
    n=int(sys.argv[1])
    for s in sys.argv[2:]:
        why='';best=None
        for par in [(k,t,x) for k in (4,12,40) for t in ('.15','.5') for x in ('.1','.3')]:
            try: z=end(n,s,par)
            except AssertionError as e: why=str(e.args[0])[:60]; continue
            v=float(z[2].split()[-1]); best=(v,par,z) if best is None or v>best[0] else best
        print("n",n,"rho<=",s,*(("END OK (kap,th,n x)=",best[1],*best[2]) if best else ("FAIL",why)),flush=True)
