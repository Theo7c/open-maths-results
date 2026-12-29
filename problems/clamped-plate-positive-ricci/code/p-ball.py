"""S^5 radial facts by sign tests at POINTS (mpmath iv, 75 digits). l=sqrt(4+K), m=sqrt(4-K); J=A(l,.)/((1-l^2)sin^3), I=A(m,.)/((1-m^2)sin^3),
A(l,r)=l cos(lr)sin r-sin(lr)cos r, A'=(1-l^2)sin(lr)sin r.  p=-J'/J, q=I'/I.  For K>4, m=i kappa and cos, sin become cosh, sinh. K=3 and K=4 are avoided (only points, never boxes, and p,q are monotone in K)."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
from mpmath import mp,iv,mpf
mp.dps=75; iv.dps=75
def I(a,b=None): return iv.mpf([a,a if b is None else b])
lo=lambda x:mpf(x.a); hi=lambda x:mpf(x.b)
def V(r): return 3*r/8-iv.sin(2*r)/4+iv.sin(4*r)/32
def Vm(r): return 3*r/8-mp.sin(2*r)/4+mp.sin(4*r)/32
VT=3*iv.pi/8
def A(l,r): return l*iv.cos(l*r)*iv.sin(r)-iv.sin(l*r)*iv.cos(r)
def pq(K,r):                                  # K a point (mpf), r iv
    l=iv.sqrt(4+I(K)); s,co=iv.sin(r),iv.cos(r); c=3*co/s; p=c-(1-l*l)*iv.sin(l*r)*s/A(l,r)
    if K<4: m=iv.sqrt(4-I(K)); return p,(1-m*m)*iv.sin(m*r)*s/A(m,r)-c
    m=iv.sqrt(I(K)-4); e=iv.exp(m*r); sh,ch=(e-1/e)/2,(e+1/e)/2; return p,(1+m*m)*sh*s/(m*ch*s-sh*co)-c
def bis(g,a,b,N=110):
    ga=g(a)
    for _ in range(N):
        x=(a+b)/2
        if ga*g(x)>0: a=x
        else: b=x
    return (a+b)/2
def invV(v):                                  # r with V(r)=v, v mpf; returns verified (below, above)
    x=bis(lambda r:Vm(r)-v,mpf(0),mp.pi); e=mpf(10)**-22*max(x,mpf(10)**-8)
    assert hi(V(I(x-e)))<=v<=lo(V(I(x+e))); return x-e,x+e
nA=lambda K,R:-A(iv.sqrt(4+I(K)),I(R))        # same sign as J(R)
def lam1_low(R):
    """-A(l,.) rises on (0,pi/l), falls on (pi/l,2pi/l): if > 0 at R and lR<=2pi, then J>0 on (0,R], so K<lam1."""
    f=lambda K:mpf(nA(K,R).mid); x=mpf('.02')*(mp.pi-R)**3; 
    while f(x)>0: x*=mpf('1.05')
    K=bis(f,x/mpf('1.05'),x)*(1-mpf(10)**-12)
    assert lo(nA(K,R))>0 and hi(iv.sqrt(4+I(K))*R)<lo(2*iv.pi); return K
def Kst(R,l1):
    """Bracket of K*. For lam1<K, -A(l,R)<0 and lR<3pi: J has exactly one zero on (0,R), so K lies between the first two Dirichlet values;
    there p+q increases in K from -inf (Sturm), so its sign decides K<K* or K>K*."""
    def g(K):
        if nA(K,R).a>=0: return mpf(-1)
        p,q=pq(K,I(R)); return mpf((p+q).mid)
    x=y=l1*(1+mpf(10)**-9)
    while g(x)<=0:
        y=x; x*=mpf('1.0201'); assert x<8
    K=bis(g,y,x)
    a,b=K*(1-mpf(10)**-12),K*(1+mpf(10)**-12)
    for k_,s in((a,-1),(b,1)):
        assert abs(k_-3)>mpf(10)**-13 and abs(k_-4)>mpf(10)**-13 and hi(nA(k_,R))<0 and hi(iv.sqrt(4+I(k_))*R)<lo(3*iv.pi)
        p,q=pq(k_,I(R)); assert (lo(p+q)>0 if s>0 else hi(p+q)<0)
    return a,b
def lam2_low(R):
    """Point K with -A(l,R)<0 and lR<3pi: J has one zero on (0,R], so K is below the second radial Dirichlet value, hence below the second radial clamped value."""
    g=lambda K:mpf(nA(K,R).mid); a=((2*mp.pi+mpf('.001'))/R)**2-4; b=(3*mp.pi/R)**2-4-mpf('1e-6'); K=bis(g,a,b,60) if g(b)>0 else b; K*=1-mpf(10)**-9
    assert hi(nA(K,R))<0 and hi(iv.sqrt(4+I(K))*R)<lo(3*iv.pi); return K
def cap_profile(Ra,Rb,Kl,Kh,ncell=260):
    """Cap eigenfunction u=b(I/I_R-J/J_R), c_cap-z_cap=(b/K)(J/J_R+I/I_R). Lower bound of b/K, and for cells of [0,Rb] a lower bound of J/J_R+I/I_R, valid for all R,K in the box."""
    R=I(Ra,Rb); K=I(Kl,Kh); l=iv.sqrt(4+K); f=lambda r:A(l,r)/iv.sin(r)**3; JR=f(R); assert hi(JR*(1-l*l))<0
    def Af(k,r):
        if k<4: return A(iv.sqrt(4-I(k)),r)/iv.sin(r)**3
        m=iv.sqrt(I(k)-4); e=iv.exp(m*r); return (m*(e+1/e)/2*iv.sin(r)-(e-1/e)/2*iv.cos(r))/iv.sin(r)**3
    # I/I_R=exp(-int_r^R q) decreases in K and in R, increases in r
    IRl,IRh=Af(Kl,I(Ra)),Af(Kh,I(Rb)); r1=mpf('.02'); g=[r1+(Rb-r1)*i/ncell for i in range(ncell)]+[Rb]
    il=[lo(Af(Kh,I(x))/IRh) for x in g]; ih=[min(mpf(1),hi(Af(Kl,I(x))/IRl)) for x in g]; vs=[V(I(x)) for x in g]
    N=I(hi(vs[0]))*(1+abs(3*0+l*(1-l*l)/3/JR))**2; low=[]
    for i in range(ncell):
        j=f(I(g[i],g[i+1]))/JR; d=I(il[i],ih[i+1])-j; m=max(abs(lo(d)),abs(hi(d))); N+=I(m)**2*(vs[i+1]-vs[i]); low.append(lo(j+il[i]))
    return lo(1/iv.sqrt(I(hi(N)))/K),g,low,vs
def Rof(fr): return mp.nstr(bis(lambda r:Vm(r)/(3*mp.pi/8)-mpf(fr),mpf(0),mp.pi),12)
