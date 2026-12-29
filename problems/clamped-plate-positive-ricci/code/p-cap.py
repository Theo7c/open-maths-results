"""Two-cap comparison on a whole box R in [Ra,Rb], K=K*(R) in [Kl,Kh]: returns a share sh such that for every share in [sh,1/2]: S(K*;a,b)<0 or J(b)>=0.
S(v)=int_0^v (D(a)-D(b)), D=p^2-q^2=(q-p)M, M=-(p+q), M(y=0)=0, dM/dy=2K+gM, g=4cot(b)+q-p (a lower bound uses g>=min g). b=R-y is followed by validated steps of the Riccati variable w=1/p=-J/J': dw/dy=K w^2-4 cot(b) w+1, w(0)=-1/q(R)."""
import importlib; B=importlib.import_module('p-ball'); from mpmath import mp,iv,mpf; I,lo,hi=B.I,B.lo,B.hi; NT=44
def hull(*z): return I(min(lo(t) for t in z),max(hi(t) for t in z))
class SmallCap:                     # D(a)=x^2*E(x), x=sin^2(a/2)
    def __init__(s,K):
        def co(mu):
            c=[iv.mpf(1)]
            for k in range(NT): c.append(c[-1]*(k*k+4*k-mu)/((k+iv.mpf(5)/2)*(k+1)))
            return c
        s.J,s.I=co(K),co(-K); s.dJ=[(k+1)*s.J[k+1] for k in range(NT)]; s.dI=[(k+1)*s.I[k+1] for k in range(NT)]
        assert hi(K)<=6; s.H=max(hi(t) for t in s.I)
        # -(J'I+I'J): constant term cancels exactly (c1(J)=-c1(I)); s.M holds the series divided by x
        s.M=[-sum(s.dJ[i]*s.I[k-i]+s.dI[i]*s.J[k-i] for i in range(k+1)) for k in range(1,NT)]
    def ser(s,c,x):
        """Tail (proved): |J_k|<=I_k; for k>=44, K<=6: I_(k+1)/I_k<=(k^2+4k+6)/((k+2.5)(k+1))<1.02, so I_k<=H 1.02^k, H=max_(k<=NT) I_k>=1.
        Coefficients (k+1)c_(k+1) and those of J'I+I'J are then <=2H^2(k+3)^2 1.02^(k+3); x<=.6 makes the tail a series of ratio <2/3."""
        t=iv.mpf(0)
        for a in reversed(c): t=t*x+a
        e=hi(6*I(s.H)**2*(NT+3)**2*(iv.mpf(102)/100)**(NT+3)*I(hi(x))**(NT-1)); return t+I(-e,e)
    def Dup(s,a0,a1):               # upper bound of D/x^2 and D for a in [a0,a1]
        x=I(lo(iv.sin(I(a0)/2)**2),hi(iv.sin(I(a1)/2)**2)); assert hi(x)<mpf('.6'); j,i=s.ser(s.J,x),s.ser(s.I,x); assert lo(j)>0
        e=hi((1-x)*s.ser(s.M,x)/(i*j)*(s.ser(s.dI,x)/i-s.ser(s.dJ,x)/j)); e=max(e,mpf(0)); return e,hi(I(e)*I(hi(x))**2)      # outward: the product is an upper bound too
def qbox(Kl,Kh,r): return I(lo(B.pq(Kl,r)[1]),hi(B.pq(Kh,r)[1]))     # q increases in K
GR=mpf(2)**-200
def gr(h): return mp.floor(h/GR)*GR      # steps on a dyadic grid, so y+h is exact
def inva(v,up):                     # one-sided bound for a with V(a)=v
    a,b=B.invV(v); return b if up else a
def run(Ra,Rb,Kl,Kh,hmax='.012',mult='1.0'):
    R=I(Ra,Rb); K=I(Kl,Kh); sm=SmallCap(K); hmax=mpf(hmax); VR=B.V(R); half=hi(VR)/2; w0=-1/qbox(Kl,Kh,R); assert hi(w0)<0
    def late(y,h,vv):               # needs no w: while J(b)<0, q-p>=q and M>=2K v/sin^4 b, since (M sin^4 b)'=2K sin^4 b+(q-p)M sin^4 b along y
        rb=I(lo(R-y-h),hi(R-y)); dv=I(h)*iv.sin(rb)**4; return max(mpf(0),lo(qbox(Kl,Kh,rb)*2*I(Kl)*I(lo(vv))/iv.sin(rb)**4)),dv
    def step(y,h,w,M):              # M = lower bound at y. Returns w and M at y+h, lower bound of D(b) on [y,y+h], (m: D(b)>=m*(y'-y) if M=0), volume
        rb=I(lo(R-y-h),hi(R-y)); c=iv.cos(rb)/iv.sin(rb); F=lambda W,c_:K*W*W-4*c_*W+1; H=I(0,h); W=w+H*F(w,c)
        for _ in range(30):
            W2=w+H*F(W,c)
            if lo(W2)>=lo(W) and hi(W2)<=hi(W): break
            d=(hi(W2)-lo(W2))/20+mpf(10)**-60; W=hull(W,I(lo(W2)-d,hi(W2)+d))
        else: return None
        c0=iv.cos(R-y)/iv.sin(R-y); wn=w+I(h)*F(w,c0)+I(h)*h/2*((2*K*W-4*c)*F(W,c)-4*W*(1+c*c))
        q=qbox(Kl,Kh,rb); dv=I(h)*iv.sin(rb)**4; mx=max(abs(lo(W)),abs(hi(W))); qp=lo(q+1/I(mx)); dD=lo(1/I(mx)**2-q*q); Mn=mpf(0); m=mpf(0)
        if qp<=0: return None
        if M is not None:
            g=lo(4*c+q+1/I(mx)); e=iv.exp(I(g)*h); Mn=lo(M*e+2*I(Kl)*(e-1)/I(g)) if abs(g)*h>mpf(10)**-30 else lo((M+2*I(Kl)*h)*(1-I(abs(g))*h))
            dD=max(dD,lo(I(qp)*min(M,Mn))); m=lo(2*I(Kl)*min(1,lo(e))*qp)
        return wn,Mn,dD,m,dv
    def start(y0):                  # S<0 at the volume reached by y0?  int_0^v a^4 <= (5/9)5^(4/5)v^(9/5)/(1-a^2/6)^(16/5)
        r=step(mpf(0),y0,w0,iv.mpf(0))
        if r is None: return False
        dv=r[4]; a0=inva(hi(dv),True)
        if a0>mpf('.5'): return False
        C=sm.Dup(mpf(0),a0)[0]/16
        return r[3]>0 and hi(I(C)*5/9*iv.mpf(5)**(iv.mpf(4)/5)/(1-I(a0)**2/6)**(iv.mpf(16)/5))<lo(I(r[3])/hi(dv/I(y0))*I(lo(dv))**(iv.mpf(1)/5)/2)
    y0=gr(mpf(10)**-40)
    while not start(y0): y0*=4; assert y0<mpf('.05'),"start"
    a=y0/4
    for _ in range(6):
        x=gr(mp.sqrt(a*y0)); a,y0=(a,x) if start(x) else (x,y0)
    y=gr(y0*mpf(mult)); assert start(y); w,M,_,_,vv=step(mpf(0),y,w0,iv.mpf(0)); share=hi(I(hi(vv))/lo(VR)); n=0; worst=mpf(0); f=mpf('.07')
    while (w is None or lo(w)<0) and lo(vv)<half:
        h=gr(min(y*f,hmax))
        while True:
            D2,dv=late(y,h,vv); r=None if w is None else step(y,h,w,I(M))
            wn,Mn,Dm=(None,mpf(0),D2) if r is None else (r[0],r[1],max(r[2],D2))
            vn=vv+dv; vt=min(hi(vn),half); Da=sm.Dup(inva(lo(vv),False),inva(vt,True))[1]
            if Da<Dm: break
            h=gr(h/2); assert h>y*mpf('.0001'),("two-cap step fails",mp.nstr(y,5),mp.nstr(share,4))
        f=min(h/y*(mpf('1.5') if Da<Dm*mpf('.9') else 1),mpf(1)); worst=max(worst,Da/Dm); y+=h; w,M,vv=wn,max(Mn,mpf(0)),vn; n+=1
    assert (w is not None and lo(w)>=0) or lo(vv)>=half,'two-cap loop left early'      # the only two reasons to stop: J(b)>=0, or all shares up to 1/2 done (R56)
    return share,n,worst
