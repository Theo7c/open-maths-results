"""Job AT: two caps near the share, eps x nu boxes (roundAT-notes.md). Needs python-flint.
usage: at-cap.py E0 E1 NU0 NU1 NE NN [share_factor]   covers [E0,E1]x[NU0,NU1], NE (geometric) x NN start boxes, bisected on failure.
Arb: profile I, K, P at box corners.  The a-march uses positive doubles only, each step pushed outward by 1e-14 (under 30 operations per step)."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys,time,math,functools,bisect
from flint import arb,ctx
from fractions import Fraction as Fr
from scipy.special import ndtr,ndtri,betaincinv
from scipy.optimize import brentq
ctx.prec=100
UP=1+1e-14; DN=1-1e-14
A=lambda q:arb(q.numerator)/q.denominator if isinstance(q,Fr) else arb(q)
lo=lambda z:math.nextafter(float(z.lower()),-math.inf)
hi=lambda z:math.nextafter(float(z.upper()),math.inf)
def ser(a,b,c,t):                             # 2F1(a,b;c;t) and its t-derivative, 0<t<1, b>c>0, |a|<3: own sum with a geometric tail
    u=arb(1); y=arb(1); z=arb(0); k=0
    while True:
        u=u*(a+k)*(b+k)/((c+k)*(k+1))*t; k+=1; y+=u; z+=k*u
        if k%16==0 and k>8:                   # later ratios of k*u_k are at most q: (b+k)/(c+k) falls, (|a|+k)/(k+1)*(k+1)/k=1+|a|/k falls
            q=(1+abs(a)/k)*(b+k)/(c+k)*t
            if q<.999 and abs(k*u)*q/(1-q)<arb(2)**-90: e=(abs(k*u)*q/(1-q)).upper(); e=arb(0,e); return y+e,(z+e)/t
class Prof:                                   # units n-1=1, |M|=1; m=n-1, mu=1/m; x=(angle from equator)*sqrt(m); pole at the left
    def __init__(s,nu):
        s.nu=nu
        if nu==0: s.c=1/(2*arb.pi()).sqrt()
        else:
            s.mq=(1-nu)/nu; s.m=A(s.mq); s.al=(s.m+1)/2; s.alf=float((s.mq+1)/2); s.rm=s.m.sqrt()
            s.c=(s.m/2+1).gamma()/((s.m+1)/2).gamma()/(arb.pi().sqrt()*s.rm) if s.mq<200 else ((s.m/2+1).lgamma()-((s.m+1)/2).lgamma()).exp()/(arb.pi().sqrt()*s.rm)
            # density of the angle is c' cos^m, c'=Gamma(m/2+1)/(sqrt(pi) Gamma((m+1)/2)); in x: /sqrt(m)
        s.Imax=s.c
    def xg(s,v):                              # floating proposal; t=(1+sin)/2 on the sphere, x in the Gaussian case
        return float(ndtri(v)) if s.nu==0 else float(betaincinv(s.alf,s.alf,v))
    def vw(s,x):
        x=arb(x)
        if s.nu==0: return (-x/arb(2).sqrt()).erfc()/2, s.c*(-x*x/2).exp()
        return x.beta_lower(s.al,s.al,True), s.c*(4*x*(1-x))**(s.m/2)
    def slope(s,x):                           # dI/dv=w'/w (derivative in x)
        x=arb(x); return -x if s.nu==0 else (1-2*x)/(2*(x*(1-x)).sqrt())*s.rm
    def table(s,side):                        # nodes for I on (0,1/2], concave there: chords below, tangents from the left above
        v,r,e=(.9e-7,1.03,.4999) if side<0 else (2.5e-3,1.012,.4999); T=[]
        while v<e*r:
            x=s.xg(min(v,e)); V,w=s.vw(x); T.append((hi(V),lo(w)) if side<0 else (lo(V),hi(w),hi(s.slope(x)))); v*=r
        assert all(p[0]<q[0] for p,q in zip(T,T[1:])); return T
    @functools.lru_cache(None)
    def tab(s,side): T=s.table(side); return T,[p[0] for p in T]
    def I(s,v,side):                          # v float: lower (side -1) or upper (+1) bound of I(v), v<=.4999
        T,vs=s.tab(side); k=bisect.bisect_right(vs,v)-1; assert k>=0
        if side>0: return (T[k][1]+T[k][2]*(v-T[k][0])*UP)*UP
        k=min(k,len(T)-2); assert v<=T[k+1][0]; t=(v-T[k][0])/(T[k+1][0]-T[k][0]); return (T[k][1]*(1-t)+T[k+1][1]*t)*(1-1e-13)
    def edge(s,V): return s.xg(V)
    def IJ(s,K,x):                            # (I'/I * w, J'/J * w, sign J) at the point x, K arb
        x=arb(x); r=[]
        for lam in (K,-K):
            if s.nu==0:                       # y''-x y'=lam y, tame at -infinity: He_{-lam}(-x)
                z=-x/arb(2).sqrt(); y=z.hermite_h(-lam); dy=(-2*lam*z.hermite_h(-lam-1))*(-1/arb(2).sqrt()); w=s.vw(x)[1]
            else:                             # mu Lap_S y=lam y: 2F1(-l,l+m;(m+1)/2;t), l^2+m l+lam m=0
                D=s.m*s.m-4*lam*s.m; l=(-s.m+D.sqrt())/2; a,b,c=-l,l+s.m,s.al
                y,dy=ser(a,b,c,x); dy=dy*(x*(1-x)).sqrt()/s.rm; w=s.vw(x)[1]
            r.append((y,w*dy/y))
        return r[0][1],r[1][1],r[1][0]
prof=functools.lru_cache(None)(Prof)
@functools.lru_cache(None)
def edges(V,nu):                              # floats x with v(x-)<=V<=v(x+), nearly equal
    p=prof(nu); x=p.edge(float(V)); r=[]
    for sd in(-1,1):
        d=1e-11*sd*(abs(x)+1e-3)
        while not((p.vw(x+d)[0]<=A(V)) if sd<0 else (p.vw(x+d)[0]>=A(V))): d*=3
        r.append(x+d)
    return r
@functools.lru_cache(None)
def Kpm(V,nu):                                # K-<=K*(V,nu)<=K+
    p=prof(nu); xm,xp=edges(V,nu)
    def f(K):
        a,b,j=p.IJ(arb(K),xm); return float((a-b).mid()) if j<0 else -9e9
    K=brentq(lambda k:max(f(k),-1e3),.05,1.05,xtol=1e-10)
    for d in(1e-8,1e-7,1e-6,1e-5):            # K+ at the smaller cap, K- at the larger: J<0 and p>q, resp. J<0, q>p, K-<1
        a,b,j=p.IJ(arb(K+d),xm); a2,b2,j2=p.IJ(arb(K-d),xp)
        if j<0 and a>b and j2<0 and b2>a2 and K-d<1: return K-d,K+d
    raise ValueError
def Plow(V0,V1,nu,K):                         # min of P over [V0,V1]: P increases then decreases in v; ends enclosed from outside
    p=prof(nu); a,b=lo(p.IJ(arb(K),edges(V0,nu)[0])[0]),lo(p.IJ(arb(K),edges(V1,nu)[1])[0]); assert math.isfinite(a) and math.isfinite(b); return min(a,b)     # min() drops nan (R52)
R=1.004; GRID=[1e-7*R**i for i in range(int(math.log(.46/1e-7)/math.log(R))+1)]
@functools.lru_cache(None)
def Ilow(nu): p=prof(nu); return [p.I(a,-1) for a in GRID]
def Iup(nu,e1):
    p=prof(nu); m=hi(p.Imax); e=float(e1)*UP; return lambda a:(m if e+a>=.4999 else p.I((e+a)*UP,1))
share=lambda e:min(.003,float(e)/25)
def box(e0,e1,n0,n1,sf=1.):
    V0,V1=1-e1,1-e0; Kp=Kpm(V0,n1)[1]; Km=Kpm(V1,n0)[0]; s=2*Plow(V0,V1,n0,Kp)/(Kp*Kp)*DN; k2=Kp*Kp*UP; l2=Km*Km*DN
    IL=Ilow(n0); assert 0<s<math.inf and all(0<z<math.inf for z in IL); imax=hi(prof(n1).Imax); IU=Iup(n1,e1); a=GRID[0]; za=a/IL[0]; m2=za*za*UP; assert 1e-4<4*Kp*m2<1; q=1-4*arb(Kp)*arb(m2); assert q>0; ka=hi(2/(1+q.sqrt()))
    X=(1+ka)*a*UP; d=(1+ka*ka)*a*m2*UP; T1=(1+ka)*(1+ka*ka)*a*m2*m2*UP; Y=T2=0.; Y=2*a*DN; ash=sf*share(e0)*float(V0)*(1-1e-12); worst=1e9; wa=0; i=0
    # start of Y at a: Y>=2a, T2>=0, s>=s0
    while True:
        if i+1>=len(GRID): return None,('end',a)
        b=GRID[i+1]; h=(b-a)*UP; hl=(b-a)*DN; g=1/(IL[i]*IL[i])*UP
        # upper step: a-priori box (U,D), then the monotone right side at (U,D)
        fx=lambda U,D:k2*U*D*g
        U=X+1.05*h*(2+fx(X,d)); D=d+1.05*h*(X*X+k2*d*d)*g/2
        for _ in range(8):
            U2=(X+h*(2+fx(U,D)))*UP; D2=(d+h*(U*U+k2*D*D)*g/2)*UP
            if U2<=U and D2<=D: break
            U,D=1.02*max(U,U2)-.02*X,1.02*max(D,D2)-.02*d
        else: return None,('blow',a)
        t1=(T1+h*U*D*g)*UP
        if b>=ash:                            # strip [a,b]: T1(b)<T2(a)
            if not(0<=T2<math.inf and 0<t1<math.inf): return None,('T',a,0.)      # nan or infinity: not proved
            rr=T2/t1
            if rr<worst: worst,wa=rr,a
            if not rr>1: return None,('T',a,rr)
        # lower step
        Iu=IU(b); gu=1/(Iu*Iu)*DN
        t2=(T2+hl*Y*s*gu)*DN; y=(Y+hl*(2+l2*Y*s*gu))*DN; s=(s+hl*(l2*s*s+Y*Y)*gu/2)*DN
        X,d,T1,Y,T2,a=U2,D2,t1,y,t2,b; i+=1
        z=Y+Km*s*DN                           # Y+Ks=2wq/K: z'>=K z^2/(2 I^2): J(b) has its zero before a+2 Imax^2/(K z)
        end=a+2.0001*imax*imax/(Km*z)
        if end<min(.45,float(V0)/2-1e-9) and T2>0 and a>=ash and later(X,d,T1,T2,i,end,IL,k2): return worst,(wa,end)
def later(X,d,T1,T2,i,end,IL,k2):             # is T1 still below the present T2 up to the certified zero of J(b)?  one step, else no
    g=1/(IL[i]*IL[i])*UP; h=(end-GRID[i])*UP
    U=X+2*h*(2+k2*X*d*g); D=d+2*h*(X*X+k2*d*d)*g/2
    return (X+h*(2+k2*U*D*g))*UP<=U and (d+h*(U*U+k2*D*D)*g/2)*UP<=D and (T1+h*U*D*g)*UP<T2
def main():
    E0,E1,N0,N1=[Fr(x) for x in sys.argv[1:5]]; ne,nn=int(sys.argv[5]),int(sys.argv[6]); sf=float(sys.argv[7]) if len(sys.argv)>7 else 1.
    es=[E0]+[Fr(round(float(E0)*(float(E1)/float(E0))**(i/ne)*1e7),10**7) for i in range(1,ne)]+[E1]; ns=[N0+(N1-N0)*i/nn for i in range(nn+1)]
    t=time.process_time(); done=0; bad=0; W=(1e99,)+(0.,)*5; area=0.; mx=0
    st=[(a,b,c,d,0) for a,b in zip(es,es[1:]) for c,d in zip(ns,ns[1:])][::-1]
    while st:
        e0,e1,n0,n1,dp=st.pop(); r,inf=box(e0,e1,n0,n1,sf)
        if r is None:
            if dp>=(7 if sf==1 else 2): bad+=1; print('OPEN eps %.5f %.5f nu %.5f %.5f'%tuple(map(float,(e0,e1,n0,n1))),inf,flush=True); continue
            if dp%2==0: m=(n0+n1)/2; st+=[(e0,e1,m,n1,dp+1),(e0,e1,n0,m,dp+1)]
            else: m=(e0+e1)/2; st+=[(m,e1,n0,n1,dp+1),(e0,m,n0,n1,dp+1)]
            continue
        done+=1; area+=float((e1-e0)*(n1-n0)); mx=max(mx,inf[1])
        if r<W[0]: W=(r,inf[0])+tuple(float(x) for x in(e0,e1,n0,n1))
    print('eps %s..%s nu %s..%s share x%g: closed %d open %d area %.6f of 1; least T2/T1 %.4f at a=%.5f box eps %.5f %.5f nu %.5f %.5f; J(b)=0 by a=%.3f; %.0f s'%(*sys.argv[1:5],sf,done,bad,area/float((E1-E0)*(N1-N0)),*W,mx,time.process_time()-t),flush=True)
    if bad or not done: raise SystemExit('AT coverage incomplete')
if __name__=='__main__': main()
