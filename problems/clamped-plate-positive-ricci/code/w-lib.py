"""Certificate library for general n (roundW-notes.md). Needs K*<n. set_n(n) first. Points r are doubles, treated as exact numbers.
Radial solutions of Lap F=-mu F: F=sum c_k x^k, x=sin^2(r/2), c_(k+1)=c_k (k^2+(n-1)k-mu)/((k+n/2)(k+1)).
mu=-K: all c_k>0 (function I). mu=K<n: c_0=1 and c_k<0 for k>=1, so J=1-P, P>0 increasing in r: J is decreasing on (0,pi) and has at most one zero."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import numpy as np; import rig; Iv,rdn,rup=rig.I,rig.dn,rig.up
from mpmath import mp,iv,mpf
mp.dps=60; iv.dps=60; U=2.0**-53
def I(a,b=None): return iv.mpf([a,a if b is None else b])
lo=lambda x:mpf(x.a); hi=lambda x:mpf(x.b)
def fu(x): return float(np.nextafter(float(x),np.inf))
def fd(x): return float(np.nextafter(float(x),-np.inf))
def ipow(x,k):                # x^k, k>=0 an integer, by repeated multiplication only: relative error <=(k-1)*2^-53*(1+tiny); the library pow is not trusted (R56)
    r=1.
    while k:
        if k&1: r=r*x
        k>>=1
        if k: x=x*x
    return r
UP,DN=1+16*U,1-16*U; SS=lambda k:1+(2*k+8)*2*U
n=m=None
def set_n(k):
    global n,m,VT; n=k; m=k-1; VT=2*V(iv.pi/2)
def _V(r,c,s,one,zero):       # int_0^r sin^m by the recursion V_j=-cos sin^(j-1)/j+(j-1)/j V_(j-2)
    v=r if m%2==0 else one-c
    for j in range(2 if m%2==0 else 3,m+1,2): v=-c*s**(j-1)/j+v*(j-1)/j
    return v
def V(r): return _V(r,iv.cos(r),iv.sin(r),iv.mpf(1),0)
def Vm(r): return _V(r,mp.cos(r),mp.sin(r),mpf(1),0)
def invV(v):                  # verified (below, above) for V(r)=v
    a,b=mpf(0),mp.pi
    for _ in range(120):
        x=(a+b)/2
        if Vm(x)<v: a=x
        else: b=x
    x=(a+b)/2; e=mpf(10)**-14*max(x,mpf(10)**-14); assert hi(V(I(x-e)))<=v<=lo(V(I(x+e))); return x-e,x+e
def xsq(r):                   # x=sin^2(r/2) rounded down/up for an array of doubles
    t=[iv.sin(I(mpf(float(a)))/2)**2 for a in np.atleast_1d(r)]; return np.array([fd(lo(a)) for a in t]),np.array([fu(hi(a)) for a in t])
def series(K,x,sgn):
    """sgn=+1: S=I, S1=sum (k+1)c_(k+1)x^k.  sgn=-1: S=P, S1=P'. Doubles, K and x arrays (exact). Returns (lo,hi) for S and S1.
    All terms are >=0. Term k carries at most 9k roundings, summation k more: relative error <= (10N+20)U*1.01. Tail: ratios decrease in k, so it is geometric."""
    K,x=np.broadcast_arrays(np.asarray(K,float),np.asarray(x,float)); assert (K<n).all() and (K>0).all(); sh=x.shape; K,x=K.ravel().copy(),x.ravel().copy()
    R=np.empty((4,len(x))); id_=np.arange(len(x))      # finished entries are stored and dropped, each with its own k
    c=K/(n/2); S=(1. if sgn>0 else 0.)+c*x; S1=c.copy(); t=c*x; d=c.copy(); k=1
    while len(x):              # t=c_k x^k, d=c_k x^(k-1)
        for _ in range(64):
            f=((k*k+m*k+sgn*K)/((k+n/2)*(k+1)))*x; t=t*f; d=d*f; k+=1; S=S+t; S1=S1+k*d
        q=(k*k+m*k+n)/((k+n/2)*(k+1))*(k+1)/k*x*(1+1e-9)                # last terms are number k; the ratio of the derivative terms (k+1)c_(k+1)x^k has the factor (k+1)/k (REVIEW-OUTSIDE-6, item 3)
        with np.errstate(all='ignore'): dn=(q<1)&(k*d*q/(1-q)<=1e-13*S1)
        if dn.any():
            q=q[dn]; s_,s1=S[dn],S1[dn]; e=(10*k+20)*U*1.02; T=t[dn]*q/(1-q)*(1+1e-6); T1=k*d[dn]*q/(1-q)*(1+1e-6)
            R[:,id_[dn]]=[s_*(1-e),(s_*(1+e)+T)*(1+e),s1*(1-e),(s1*(1+e)+T1)*(1+e)]; g=~dn; K,x,S,S1,t,d,id_=[z[g] for z in (K,x,S,S1,t,d,id_)]
        assert k<4000000
    return tuple(z.reshape(sh) for z in R)
def pqpt(K,r):                # enclosures of J, p+q-sign data at points: returns J(lo,hi), p(lo,hi), q(lo,hi) for K array, r scalar double
    a,b=xsq(r); K=np.atleast_1d(np.asarray(K,float)); s=iv.sin(I(mpf(float(r)))); s0,s1=fd(lo(s))/2,fu(hi(s))/2
    A,B=series(K,a[0],1),series(K,b[0],1); C,D=series(K,a[0],-1),series(K,b[0],-1)
    Jl,Jh=rdn(rdn(1-D[1])-1e-15*D[1]),rup(rup(1-C[0])+1e-15*D[1]); ql,qh=s0*A[2]/B[1]*DN,s1*B[3]/A[0]*UP
    n0,n1=s0*C[2]*DN,s1*D[3]*UP           # -J'
    with np.errstate(all='ignore'): pl=np.where(Jh<0,n1/Jh*UP,np.nan); ph=np.where(Jh<0,n0/Jl*DN,np.nan)
    return Jl,Jh,pl,ph,ql,qh
def _guess(R,which):           # floating guess only (hypergeometric form); every use is verified by pqpt
    x=mp.sin(mpf(R)/2)**2
    def JI(K):
        o=[]
        for mu in (K,-K):
            D=mp.sqrt(mpf(m)**2+4*mu); al,be=(m+D)/2,(m-D)/2; o+=[mp.re(mp.hyp2f1(al,be,mpf(n)/2,x)),mp.re(-mu/(mpf(n)/2)*mp.hyp2f1(al+1,be+1,mpf(n)/2+1,x))]
        return o
    def f(K): J,J1,I_,I1=JI(K); return J if which==0 else (1 if J>0 else J1/J-I1/I_)     # both positive below the root
    old=mp.dps; mp.dps=30
    try:
        a,b=mpf(0),mpf(n)*mpf('.99999'); assert f(b)<0,"K*>=n"
        for _ in range(45):
            c=(a+b)/2; a,b=(c,b) if f(c)>0 else (a,c)
    finally: mp.dps=old
    return float(a)
def lam1_low(R):
    K=_guess(R,0)*(1-np.geomspace(1e-11,1e-3,17)); g=pqpt(K,R)[0]>0; assert g.any(),"lam1"; return K[g].max()     # J(R)>0 and K<n: K<lam1
def Kst(R,l1):                # K*: J(R)<0 and p+q=0. p+q increases in K on (lam1,n) from -inf. Returns verified bracket
    K0=_guess(R,1); w=np.geomspace(1e-11,1e-3,17); K=np.r_[K0*(1-w[::-1]),K0*(1+w)]; K=K[(K>l1)&(K<n)]; Jl,Jh,pl,ph,ql,qh=pqpt(K,R)
    with np.errstate(all='ignore'): above=(Jh<0)&(pl+ql>1e-14*qh); below=(Jl>0)|((Jh<0)&(ph+qh<-1e-14*qh))
    assert above.any() and below.any(),"K* bracket"; return K[below].max(),K[above].min()
# ---------------------------------------------------------------- two-cap step
NT=44
def hull(*z): return I(min(lo(t) for t in z),max(hi(t) for t in z))
class SmallCap:               # D(a)=x^2 E(x); see p-cap.py; tail bound with ratio (k^2+mk+n)/((k+n/2)(k+1))<=RA for k>=NT
    def __init__(s,K):
        def co(mu):
            c=[iv.mpf(1)]
            for k in range(NT): c.append(c[-1]*(k*k+m*k-mu)/((k+iv.mpf(n)/2)*(k+1)))
            return c
        s.J,s.I=co(K),co(-K); s.dJ=[(k+1)*s.J[k+1] for k in range(NT)]; s.dI=[(k+1)*s.I[k+1] for k in range(NT)]; assert hi(K)<=n; s.H=max(hi(t) for t in s.I)
        s.M=[-sum(s.dJ[i]*s.I[k-i]+s.dI[i]*s.J[k-i] for i in range(k+1)) for k in range(1,NT)]
        s.RA=max(iv.mpf(k*k+m*k+n)/((k+iv.mpf(n)/2)*(k+1)) for k in (NT,)); s.RA=I(max(mpf(1),hi(s.RA)))   # ratio-1 ~ (n/2-2)/k decreases for k>=NT
    def ser(s,c,x):
        t=iv.mpf(0)
        for a in reversed(c): t=t*x+a
        th=s.RA*hi(x)*(iv.mpf(NT+4)/(NT+3))**2; assert hi(th)<mpf('.9')
        e=hi(2*I(s.H)**2*(NT+3)**2*s.RA**(NT+3)*I(hi(x))**(NT-1)/(1-th)); return t+I(-e,e)
    def Dup(s,a0,a1):
        x=I(lo(iv.sin(I(a0)/2)**2),hi(iv.sin(I(a1)/2)**2)); assert hi(x)<mpf('.6'); j,i=s.ser(s.J,x),s.ser(s.I,x); assert lo(j)>0,"J(a)"
        e=hi((1-x)*s.ser(s.M,x)/(i*j)*(s.ser(s.dI,x)/i-s.ser(s.dJ,x)/j)); e=max(e,mpf(0)); return e,hi(I(e)*I(hi(x))**2)      # outward: the product is an upper bound too
GR=mpf(2)**-190
def gr(h): return mp.floor(h/GR)*GR
def two_cap(Ra,Rb,Kl,Kh,hmax='.012'):
    """share such that S<0 or J(b)>=0 for all shares in [share,1/2], for all R in [Ra,Rb], K=K*(R) in [Kl,Kh] (doubles)."""
    R=I(mpf(Ra),mpf(Rb)); K=I(mpf(Kl),mpf(Kh)); sm=SmallCap(K); hmax=mpf(hmax); VR=V(R); half=hi(VR)/2
    tr=np.r_[np.linspace(.9,2.,150),np.pi-np.geomspace(np.pi-2.,np.pi-Rb,700)[1:-1],Rb]; tr=np.unique(tr[tr<=Rb]); xa,xb=xsq(tr); L,H=series(Kl,xa,1),series(Kh,xb,1)
    def qbox(rb):             # q=I'/I=(sin r/2) S1/S, increasing in K; S,S1 increase in r
        i=max(np.searchsorted(tr,float(lo(rb)))-1,0); j=min(np.searchsorted(tr,fu(hi(rb))),len(tr)-1); 
        while mpf(tr[i])>lo(rb): i-=1; assert i>=0
        s=iv.sin(rb)/2; return I(lo(I(lo(s))*mpf(L[2][i])/mpf(Lh[1][j])),hi(I(hi(s))*mpf(H[3][j])/mpf(Hl[0][i])))
    Lh,Hl=series(Kl,xb,1),series(Kh,xa,1)
    w0=-1/qbox(R); assert hi(w0)<0
    def late(y,h,vv):
        rb=I(lo(R-y-h),hi(R-y)); dv=I(h)*iv.sin(rb)**m; return max(mpf(0),lo(qbox(rb)*2*I(lo(K))*I(lo(vv))/iv.sin(rb)**m)),dv
    def step(y,h,w,M):
        rb=I(lo(R-y-h),hi(R-y)); c=iv.cos(rb)/iv.sin(rb); F=lambda W,c_:K*W*W-m*c_*W+1; H_=I(0,h); W=w+H_*F(w,c)
        for _ in range(30):
            W2=w+H_*F(W,c)
            if lo(W2)>=lo(W) and hi(W2)<=hi(W): break
            d=(hi(W2)-lo(W2))/20+mpf(10)**-50; W=hull(W,I(lo(W2)-d,hi(W2)+d))
        else: return None
        c0=iv.cos(R-y)/iv.sin(R-y); wn=w+I(h)*F(w,c0)+I(h)*h/2*((2*K*W-m*c)*F(W,c)-m*W*(1+c*c))
        q=qbox(rb); dv=I(h)*iv.sin(rb)**m; mx=max(abs(lo(W)),abs(hi(W))); qp=lo(q+1/I(mx)); dD=lo(1/I(mx)**2-q*q)
        if qp<=0: return None
        g=lo(m*c+q+1/I(mx)); e=iv.exp(I(g)*h); Mn=lo(M*e+2*I(lo(K))*(e-1)/I(g)) if abs(g)*h>mpf(10)**-25 else lo((M+2*I(lo(K))*h)*(1-I(abs(g))*h))
        dD=max(dD,lo(I(qp)*min(lo(M),Mn))); return wn,Mn,dD,lo(2*I(lo(K))*min(1,lo(e))*qp),dv
    a4=iv.mpf(4)/n
    def start(y0):            # a^4<=(n v)^(4/n)/(1-a^2/6)^(4m/n); int_0^v = v^(1+4/n)/(1+4/n)
        r=step(mpf(0),y0,w0,iv.mpf(0))
        if r is None: return False
        a0=invV(hi(r[4]))[1]
        if a0>mpf('.9'): return False
        C=sm.Dup(mpf(0),a0)[0]/16
        return r[3]>0 and hi(I(C)*iv.mpf(n)**a4/(1+a4)/(1-I(a0)**2/6)**(m*a4))<lo(I(r[3])/hi(r[4]/I(y0))*I(lo(r[4]))**(1-a4)/2)
    y0=gr(mpf(10)**-34)
    while not start(y0): y0*=4; assert y0<mpf('.05'),"start"
    a=y0/4
    for _ in range(6):
        x=gr(mp.sqrt(a*y0)); a,y0=(a,x) if start(x) else (x,y0)
    y=y0; w,M,_,_,vv=step(mpf(0),y,w0,iv.mpf(0)); share=hi(I(hi(vv))/lo(VR)); k=0; f=mpf('.07'); S=mpf(0)      # S = proved upper bound of S(v)-S(start)<=0; D(a)<D(b) may fail on a step as long as S stays <0
    while (w is None or lo(w)<0) and lo(vv)<half:
        h=gr(min(y*f,hmax))
        while True:
            D2,dv=late(y,h,vv); r=None if w is None else step(y,h,w,I(M)); wn,Mn,Dm=(None,mpf(0),D2) if r is None else (r[0],r[1],max(r[2],D2))
            vn=vv+dv; vt=min(hi(vn),half); Da=sm.Dup(invV(lo(vv))[0],invV(vt)[1])[1]
            Sn=hi(I(S)+I(lo(dv) if Da<Dm else hi(dv))*(I(Da)-Dm))
            if Da<Dm or (h<y*mpf('.02') and Sn<0): S=Sn; break
            h=gr(h/2); assert h>y*mpf('.0001'),("two-cap step fails",mp.nstr(y,5),mp.nstr(share,4))
        f=min(h/y*(mpf('1.5') if Da<Dm*mpf('.9') else 1),mpf(1)); y+=h; w,M,vv=wn,max(Mn,mpf(0)),vn; k+=1
    assert (w is not None and lo(w)>=0) or lo(vv)>=half,'two-cap loop left early'      # the only two reasons to stop: J(b)>=0, or all shares up to 1/2 done (R56)
    return share,k
# ---------------------------------------------------------------- radial integrals and explicit bounds
r0=1e-6
class Rad:
    def __init__(s,Ra,Rb):
        s.Ra,s.Rb=Ra,Rb; s.l1=lam1_low(Rb); s.Ka=Kst(Ra,lam1_low(Ra)); s.Kb=Kst(Rb,s.l1); s.K=s.Ka[1]; s.Ls=s.K*s.K*UP
        rh=np.pi-Rb; b=np.pi-np.geomspace(np.pi-1.2,rh,int(250+230*np.log((np.pi-1.2)/rh))); x=np.r_[np.geomspace(r0,1.2,1000),b[1:-1]]; x=np.r_[x[x<Rb-1e-12],Rb]
        s.x=x; s.N=N=len(x); s.Vlo=fd(lo(V(I(mpf(Ra))))); s.Vup=fu(hi(V(I(mpf(Rb)))))
        VV=[V(I(mpf(t))) for t in x]; s.vu=np.array([fu(hi(t)) for t in VV]); s.vl=np.array([fd(lo(t)) for t in VV]); sn=[iv.sin(I(mpf(t))) for t in x]
        su=np.array([fu(hi(t)) for t in sn]); sl=np.array([fd(lo(t)) for t in sn]); dx=np.diff(x)*UP; smin=np.minimum(sl[1:],sl[:-1])
        smax=np.where((x[:-1]<=1.5707964)&(x[1:]>=1.5707963),1.,np.maximum(su[1:],su[:-1])); s.su=su; po=1+(4*m+8)*U
        s.w=dx/ipow(smin,m)*po; s.W=dx*ipow(smax,m)*po; s.q0=r0*r0/2*UP; s.q5=ipow(r0,n)/n*(1+1e-12)          # V<=r sin^m r on (0,pi/2]
        Ts,s.tau=s.G(s.vu,s.q0); s.khi=np.sqrt(s.n2(Ts,s.tau))/s.Vlo*UP; s.nG=np.array([np.sqrt(s.n2(*s.G(np.minimum(s.vu,t),s.q0)))*UP for t in s.vu])
        i1=np.searchsorted(x,1.)-1; gam=(1/(n-2)/ipow(.84147,m)+ipow(np.pi,n-2)*np.sum(s.w[i1:])*SS(N))*(1+1e-9)      # int_x^R sin^-m<=gam/x^(n-2)
        assert n<8; gn=gam/n; s.nt=np.sqrt(gn*gn/(n-4)+(gn+.5)*(gn+.5)/n)*(ipow(r0,4-(n+1)//2)*(np.sqrt(r0) if n%2 else 1.))/(4-n/2)*1.001                  # ||G 1_(B_r)||<=nt' r^(2+n/2)
    def G(s,M,M0): c=np.r_[np.cumsum((M[1:]*s.w)[::-1])[::-1],0.]*SS(s.N)*UP; return c,(c[0]+M0)*UP
    def n2(s,g,g0): return (np.sum(g[:-1]**2*s.W)*SS(s.N)*UP+g0*g0*s.q5*UP)*UP
    def profile(s):
        """Cap eigenfunction b(I/I_R-J/J_R): bK<=b/K, and lower bounds of J/J_R+I/I_R on cells, for every R,K in the box."""
        Kl,Kh=s.Kb[0],s.Ka[1]; g=np.r_[np.linspace(0,.9,90)[1:],np.pi-np.geomspace(np.pi-.9,np.pi-s.Rb,330)[1:-1],s.Rb]; g=g[g<=s.Rb]; assert (np.diff(g)>0).all()
        xa,xb=xsq(np.r_[g,s.Ra,s.Rb]); Il,Ih=series(Kh,xa,1)[0],series(Kl,xb,1)[1]; rl=series(Kl,xa,1)[0]; rh=series(Kh,xb,1)[1]
        # P=K*(series with factors decreasing in K): P(Kh)Kl/Kh <= P <= P(Kl)Kh/Kl
        Pl,Ph=series(Kh,xa,-1)[0]*(Kl/Kh)*DN,series(Kl,xb,-1)[1]*(Kh/Kl)*UP; Jl,Jh=rdn(rdn(1-Ph)-1e-15*Ph),rup(rup(1-Pl)+1e-15*Ph)
        jR0,jR1=-Jh[-2],-Jl[-1]; assert jR0>0; ii=Il[:-2]/rh[-1]*DN; ih=np.minimum(1.,Ih[:-2]/rl[-2]*UP); nj=-Jh[:-2]; nh=-Jl[:-2]           # -J in [nj,nh]
        jl=np.where(nj>0,nj/jR1,nj/jR0)-1e-14*(1+1/jR0); jh=np.where(nh>0,nh/jR0,nh/jR1)+1e-14*(1+1/jR0); vv=[V(I(mpf(t))) for t in g]; va=np.array([fd(lo(t)) for t in vv]); vb=np.array([fu(hi(t)) for t in vv])
        df=np.maximum(abs(ih[1:]-jl[:-1]),abs(ii[:-1]-jh[1:]))+1e-15*(2+1/jR0); N2=(np.sum(df**2*(vb[1:]-va[:-1]))*SS(500)+vb[0]*(1+1/jR0)*(1+1/jR0))*(1+1e-13)
        s.bK=1/np.sqrt(N2)/Kh*(1-1e-13); s.g,s.low,s.va,s.vb=g,jl[:-1]+ii[:-1]-1e-15*(2+1/jR0),va,vb
        # variance of z_cap over the last e of the volume: dz_cap/dvol=-flux/sin^2m, flux(r)>=int_(B_r) u_cap, u_cap=b(I/I_R-J/J_R); volumes compressed to lower bounds
        l=np.maximum(va[1:]-vb[:-1],0)*(1-1e-15); ul=np.maximum(ii[:-1]-jh[1:]-1e-15*(2+1/jR0),0); fx=np.r_[0,np.cumsum(ul*l)]*s.bK*Kl*(1-1e-12)
        su=np.array([fu(hi(iv.sin(I(mpf(t))))) for t in g]); Im=np.where((g[:-1]<=1.5707964)&(g[1:]>=1.5707963),1.,np.maximum(su[1:],su[:-1])); s.l=l; s.sl=fx[:-1]/ipow(Im,2*m)*(1-1e-12)
        q=pqpt([Kl],s.Rb)[4][0]; qa=pqpt([Kl],s.Ra)[4][0]; A,B=series(Kl,xa[-2:],1),series(Kl,xb[-2:],1); sR=fd(lo(iv.sin(I(mpf(s.Rb)))))
        # flux of z_cap through the edge = c_cap q(R) sin^m R; q(R)>=(sin R/2) S1(Ra)/S(Rb)
        assert s.Ra>np.pi/2; s.F=2*s.bK*(sR/2*A[2][0]/B[1][1])*ipow(sR,m)*(1-1e-12)
    def var(s,e):                # lower bound of int (z_cap-mean)^2 over the last e of the volume
        c=(s.va[:-1]>=rup(s.Vup-e))&(s.g[1:]<=s.Ra); l,sl=s.l[c],s.sl[c]      # whole cells inside the last e (outward)
        if not l.sum()>0: return 0.
        # l, sl are exact doubles (lower bounds). z=middle values of the piecewise linear function with slopes sl; for ANY c: variance integral = sum l(z-c)^2-(sum l(z-c))^2/sum l + sum l^3 sl^2/12. Directed (REVIEW-OUTSIDE-6, item 2)
        L=Iv(l); d=L*sl; z=d.cum()-d*.5; c=float(np.sum((z.a+z.b)/2*l)/np.sum(l)); y=z-c; r=(L*y.sq()).sum()-(L*y).sum().sq()/L.sum()+(L*d.sq()).sum()/12.; return max(0.,float(r.a)*(1-1e-9))
    def data(s,share):
        nuV=fu(mpf(share)*mpf(s.Vup)); a=(n*nuV)**(1/n)
        while ipow(a,n)/n*ipow(1-a*a/6,m)*(1-1e-12)<nuV: a*=1.0005
        assert a<1; Tn=a*a/(2*n)/ipow(1-a*a/6,m)*(1+1e-12); ga,ga0=s.G(np.minimum(s.vu,nuV),s.q0); M2=(np.r_[0,np.cumsum(ga[:-1]*s.W)]*SS(s.N)*UP+ga0*s.q5*UP)*UP; g2=s.G(M2,ga0*s.q0*UP)[1]
        i=1+1e-12; L=s.Ls; z2=(1/L*DN-g2)*DN; assert z2>0; kf=1/z2*UP; g=np.sqrt(g2)*UP; L2=n*n; assert L<L2; s.profile(); NN=s.Vup; ok=False
        for _ in range(60):   # Y<=2c sqrt|N| g kf;  int z-<=sqrt|N| g Y;  |N|^3 slope^2/12<=(err/th)^2
            Y=min(1.,2*s.khi*np.sqrt(NN)*g*kf*i); Z=np.sqrt(NN)*g*Y*i; e0=(g2*Y*Y+2*s.khi*Z)*i
            if not (L*e0<1 and (1-L*e0)*(1-L*e0)>L*L*e0/(L2-L)*i): break
            th=np.sqrt((1-L*e0)*(1-L*e0)*(1-1e-12)-L*L*e0/(L2-L)*i)*(1-1e-12); rho=np.sqrt(e0*L2/(L2-L))*i; ok=True; new=NN
            for e1 in NN*np.r_[1.,np.geomspace(.8,1e-3,25)]:
                j=np.nonzero(s.vu<=(s.Vlo-e1)*(1-1e-12))[0]
                if not len(j): continue
                j=j[-1]; Im=(1. if s.x[j]<1.571 else ipow(s.su[j],m))*i; fl=s.F-e1/np.sqrt(s.vl[j])*i
                if fl<=0: continue
                sl=fl/(Im*Im)*(1-1e-12); e3=rho/th/sl; e3=12*e3*e3; e2=e3**(1/3)*(1+1e-11); assert e2*e2*e2*(1-1e-12)>=e3      # the library cube root is only a guess, tested by its cube (R56)
                if e2<e1: new=min(new,e2)
            for e1 in NN*np.geomspace(1,.02,160)[1:]:
                if s.var(e1)*th*th*(1-1e-12)>rho*rho: new=min(new,e1)
                else: break
            if new>NN*.999: break
            NN=new
        assert ok,"no spectral gap"
        acc=np.cumsum((s.low*np.maximum(s.va[1:]-s.vb[:-1],0)*(s.g[1:]<=s.Ra))[::-1])[::-1]*(1-1e-12); pos=np.minimum.accumulate(s.low[::-1])[::-1]>=0; em=s.Vlo-s.vb[:-1]; good=pos&(em>0)
        cg=max(0.,np.max(np.where(good,th*s.bK*acc/(s.Vup-s.va[:-1])-rho/np.sqrt(np.where(em>0,em,1)),0)))*(1-1e-11)
        x=np.sqrt(z2)*DN; cp=np.sqrt(x*(x-1/n)*fd(lo(VT)))/s.Vup*(1-1e-13) if x>1/n+1e-3 else 0.; clo=max(cg,cp); assert clo>0,"c_lo"
        Llo=1/((1/(s.Kb[0]*s.Kb[0]*DN)+e0)*i); kl=Llo*clo*DN
        U1=(np.sum(np.maximum(L*s.nG[1:]*UP-kl*s.vl[:-1]*DN,0)*s.w)*SS(s.N)*UP+L*s.nt*UP)*i; tauN=s.G(np.minimum(s.vu,NN),s.q0)[1]
        return dict(Tn=Tn,g2=g2,kf=kf,Llo=Llo,Lhi=L,U1=U1,clo=clo,khi=s.khi,l1=s.l1,tau=tauN,tau0=s.tau,K=s.K,NN=NN)
# ---------------------------------------------------------------- closing conditions
def margin(d,c0,c1,P,iv_):
    t,q,kap,wr,x,th,r_,sg=P; C=(lambda a,b=1:iv.mpf(a)/b) if iv_ else (lambda a,b=1:a/b); L=d['Lhi']; a=C(2,n); p=a-x; r=t*(1/q-1); c_0=1-2*a
    mx=(lambda *z:max(z,key=lambda v:v.b)) if iv_ else (lambda *z:np.maximum.reduce(np.broadcast_arrays(*z)))
    Cm=mx(c_0,t-c_0,c_0+r); Cd=1-a+Cm*Cm/(4*x); U2=(1+kap)*d['U1']; Jm=U2*(1+wr/2); G=2*(n-1)-t*L*c1*(1-q)/(wr*U2); a1=(1+t)**2; e2=L*a1/G
    ca=4*t*(p+t)*G*G/(L*a1*a1); eta=(1+th)*d['Tn']; q2=r*L+L*L/(4*sg*G*G); Bk=p/eta; Bl=Bk-q2*eta
    cb=((p*(1-q)**2+r*q*(1-q))/eta-q2*eta)/(e2*(1-q)+Jm*t/(q*c0)); s1,s2=(2*p-r)/eta/(L/G),(2*p*(1-q)-r*(1-2*q))/eta/(L/G)
    Am=(1+1/th)**2*(Bk/eta+q2); Ap=e2*e2/4/p*(1+1/kap)**2; need=d['tau']*2*L*(Cd+Ap/d['l1']**2+2*Am*d['Tn']**2*(1+d['g2']*d['kf']))+d['kf']**C(1,2)
    return (Bl-r*Jm/c0)/need,ca,cb,s1,s2,G,(p-r)/sg,1/r
LOW=np.array([np.log(1e-3),.03,np.log(.05),np.log(.5),.02,np.log(.03),.05]); HIG=np.array([np.log(5),.98,np.log(60),np.log(300),.9,np.log(20),.98])
def dec(Z):
    t,q,kap,wr,xf,th,sf=Z.T; t,kap,wr,th=map(np.exp,(t,kap,wr,th)); x=xf*2/n; r=t*(1/q-1); return t,q,kap,wr,x,th,r,np.maximum((2/n-x-r)*sf,1e-9)
def close(d,cells=2,N=30000,ref=8):
    """for c in [clo,khi] and Lambda in [Llo,Lhi] (only the upper end enters). Returns (worst verified ratio, cells, params)"""
    rng=np.random.default_rng(7); ed=np.geomspace(d['clo']*(1-1e-13),d['khi']*(1+1e-13),cells+1); worst=(9e99,None); di={k:iv.mpf(float(v)) for k,v in d.items()}
    for c0,c1 in zip(ed,ed[1:]):
        best=0; cen=None
        for it in range(ref+1):
            Z=rng.random((N,7))*(HIG-LOW)+LOW
            if cen is not None: Z=np.clip(cen+(Z-(HIG+LOW)/2)*.6**it,LOW,HIG); Z[0]=cen
            with np.errstate(all='ignore'):
                M,*c=margin(d,c0,c1,dec(Z),False); ok=np.isfinite(M)
                for v in c: ok&=v>1.000001
            M=np.where(ok,M,0); j=int(np.argmax(M))
            if M[j]>best: best=float(M[j]); cen=Z[j]
            elif cen is None: return 0,cells,None
        P=[float(v) for v in dec(cen[None,:])[0:8] for v in v]; Pi=[iv.mpf(v) for v in P]; Pi[6]=Pi[0]*(1/Pi[1]-1)
        z=margin(di,iv.mpf(float(c0)),iv.mpf(float(c1)),Pi,True); assert all(lo(v)>1 for v in z),"interval check"
        if lo(z[0])<worst[0]: worst=(float(lo(z[0])),P)
    return worst[0],cells,worst[1]
def Rof(fr):                  # double near the radius of a given fraction (string)
    return float(invV(mpf(fr)*mpf(VT.mid))[0])
def box(Ra,Rb):
    X=Rad(Ra,Rb); s,k=two_cap(Ra,Rb,X.Kb[0],X.Ka[1]); d=X.data(s); r=close(d); return r,s,k,d,X
