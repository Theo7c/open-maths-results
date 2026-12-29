"""Job AA: t-box.py (Job T, reviewed R17) with n as a parameter, taken from the environment variable AAN (roundAA-notes.md section 1). Changes: the recursion, the tail ratio, three constants in forms(), t*, guesses for K.  Two parameters only: zR=1-cos R and z=1-cos t.
Outward-rounded interval arithmetic (class I copied from Job D's reviewed d-boxes.py), mean-value form in (z,zR), bisection in z.
usage: AAN=6 aa-box.py zRlo zRhi slices [drop]     drop: name of one inequality whose sign is reversed (negative control)"""
import sys,time,os; sys.dont_write_bytecode=True
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import elem, numpy as np      # elem: from here on every np.exp and np.log is checked at its own arguments (R56)
np.seterr(all='ignore'); E=2.0**-52; TI=1e-300; n=int(os.environ.get("AAN","6")); N=n+1; assert n>=4
dn=lambda a:np.where(np.isfinite(a),a-np.abs(a)*E-TI,np.where(a==np.inf,1.7e308,-np.inf)); up=lambda a:np.where(np.isfinite(a),a+np.abs(a)*E+TI,np.where(a==-np.inf,-1.7e308,np.inf))
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=np.asarray(a,float); s.b=s.a if b is None else np.asarray(b,float)
    def __add__(s,o): o=J(o); return I(dn(s.a+o.a),up(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-J(o))
    def __rsub__(s,o): return J(o)-s
    def __mul__(s,o):
        o=J(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; w=np.isnan(s.a)|np.isnan(s.b)|np.isnan(o.a)|np.isnan(o.b); p=[np.where(np.isnan(v),0,v) for v in p]     # 0*inf=0, but a nan operand gives the whole line (R52)
        return I(np.where(w,-np.inf,dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3])))),np.where(w,np.inf,up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3])))))
    __rmul__=__mul__
    def inv(s): z=~((s.a>0)|(s.b<0)); return I(np.where(z,-np.inf,dn(1/s.b)),np.where(z,np.inf,up(1/s.a)))
    def __truediv__(s,o): return s*J(o).inv()
    def __rtruediv__(s,o): return J(o)*s.inv()
    def sq(s): m=np.where((s.a<=0)&(s.b>=0),0,np.minimum(abs(s.a),abs(s.b))); M=np.maximum(abs(s.a),abs(s.b)); return I(np.maximum(dn(m*m),0),up(M*M))
    def mag(s): return np.maximum(abs(s.a),abs(s.b))
    def __getitem__(s,i): return I(s.a[i],s.b[i])
def J(o): return o if isinstance(o,I) else I(o)
def stack(c): return I(np.stack([x.a for x in c]),np.stack([x.b for x in c]))
def hull(x): return I(np.min(x.a),np.max(x.b))
class D:                                                    # value and interval partials in two variables (None = 0)
    __slots__=('v','d')
    def __init__(s,v,d=None): s.v=J(v); s.d=d or [None,None]
    def __add__(s,o):
        if not isinstance(o,D): return D(s.v+o,s.d)
        return D(s.v+o.v,[y if x is None else x if y is None else x+y for x,y in zip(s.d,o.d)])
    __radd__=__add__
    def __neg__(s): return D(-s.v,[None if x is None else -x for x in s.d])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def sc(s,k): return [None if x is None else x*k for x in s.d]
    def __mul__(s,o):
        if not isinstance(o,D): return D(s.v*o,s.sc(J(o)))
        return D(s.v*o.v,[y if x is None else x if y is None else x+y for x,y in zip(s.sc(o.v),o.sc(s.v))])
    __rmul__=__mul__
    def sq(s): return D(s.v.sq(),s.sc(s.v*2))
    def inv(s): r=s.v.inv(); return D(r,s.sc(-(r.sq())))
    def __truediv__(s,o): return s*o.inv() if isinstance(o,D) else D(s.v/o,s.sc(1/J(o)))
    def __getitem__(s,i): return D(s.v[i],[None if x is None else x[i] for x in s.d])
# ---- the two radial solutions F=sum c_j z^j, c_{j+1}=c_j (j^2+4j+lam)/((j+1)(2j+5)), lam=K (I) or -K (J): Lap F=lam F on S^5
def coefs(lam,sgn,JJ):                                      # c_j and dc_j/dK, rows j=0..JJ, one column per slice
    c,dc=[I(np.ones_like(lam.a))],[I(np.zeros_like(lam.a))]
    for j in range(JJ):
        den=float((j+1)*(2*j+n)); f=(lam+float(j*j+(n-1)*j))/den; c.append(c[-1]*f); dc.append(dc[-1]*f+c[-2]*float(sgn)/den)
    return stack(c),stack(dc)
def ipow(x,k):                # x^k, k>=0 an integer, by repeated multiplication only: relative error <=(k-1)*2^-53*(1+tiny); the library pow is not trusted (R56)
    r=1.
    while k:
        if k&1: r=r*x
        k>>=1
        if k: x=x*x
    return r
def ser(c,z,k,extra=0.):                                    # k-th z-derivative of sum c_j z^j plus tail; columns of c match z; extra: added to |c_J| in the tail bound
    JJ=len(c.a)-1; s=I(np.zeros_like(z.a))
    for j in range(JJ-1,k-1,-1):
        f=1.
        for i in range(k): f*=j-i
        s=s*z+c[j]*f
    f=1.
    for i in range(k): f*=JJ-i
    th=.5*(1+((.5*n-2)*JJ+KM)/(JJ*JJ))*(JJ+1)/(JJ+1-k)*1.0001; zz=z.mag(); assert np.max(zz)*th<.96 and JJ>=60
    t=(c[JJ].mag()+extra)*f*1.0001*ipow(zz,JJ-k)/(1-th*zz)*1.0001+TI; return s+I(-t,t)
KM=float(os.environ.get('AAKM',4.*n))                                                     # every K used is at most KM (asserted in Par); tail ratio (j^2+(n-1)j+K)/((j+1)(2j+n)) <= .5(1+((n/2-2)j+K)/j^2)
def JT(zm): return max(60,2*n,int((30+.5*n)/-np.log(min(.93,.52*zm)))+4+n)
class Par:                                                  # per slice: K(zR), its derivative on [z0,z1], zR-data as D in zR
    def __init__(s,Kv,zR):
        s.K=Kv; s.zR=zR; assert np.max(Kv.b)<=KM; JJ=JT(float(np.max(zR.b))); s.ci,s.di=coefs(Kv,1,JJ); s.cj,s.dj=coefs(-Kv,-1,JJ); e=lambda c:2./JJ*c[-1].mag()
        i=[ser(s.ci,zR,k) for k in range(3)]; j=[ser(s.cj,zR,k) for k in range(3)]; iK=[ser(s.di,zR,k,e(s.ci)) for k in range(2)]; jK=[ser(s.dj,zR,k,e(s.cj)) for k in range(2)]
        s.ch=i[0]*j[1]-j[0]*i[1]; s.chK=iK[0]*j[1]+i[0]*jK[1]-jK[0]*i[1]-j[0]*iK[1]; s.chz=i[0]*j[2]-j[0]*i[2]
        s.Kp=-(s.chz/s.chK); s.KD=D(Kv,[None,s.Kp]); s.iR=D(i[0],[None,i[1]+iK[0]*s.Kp]); s.jR=D(j[0],[None,j[1]+jK[0]*s.Kp]); s.i1=D(i[1],[None,i[2]+iK[1]*s.Kp])
    def base(s,z,ix):                                       # U,p=-U_z,p_z,r=(Lap U)_z,r_z,Lap at z (slice ix): D in (z,zR)
        Kp=s.Kp[ix]; ex=lambda c:2./(len(c.a)-1)*c[-1].mag()*Kp.mag(); f=[]
        for c,d,R in ((s.ci,s.di,s.iR),(s.cj,s.dj,s.jR)):
            c=I(c.a[:,ix],c.b[:,ix]); dR=I(d.a[:,ix],d.b[:,ix])*Kp; v=[ser(c,z,k) for k in range(4)]; w=[ser(dR,z,k,ex(c)) for k in range(3)]; f.append([D(v[k],[v[k+1],w[k]])/R[ix] for k in range(3)])
        i,j=f; K=s.KD[ix]; return i[0]-j[0],j[1]-i[1],j[2]-i[2],K*(i[1]+j[1]),K*(i[2]+j[2]),K*(i[0]+j[0])
def rec(u0,u1,g0,g1,z,K,M):                                 # Taylor coefficients at z of U and g=Lap U: z(2-z)U''+5(1-z)U'=g, same for g with K^2 U
    C=1-z; sg=z*(2-z); u=[u0,u1]; g=[g0,g1]; K2=K.sq(); si=sg.inv()
    for j in range(M-1):
        for a,rhs in ((u,g[j]),(g,K2*u[j])): a.append((rhs-C*a[j+1]*float((j+1)*(2*j+n))+a[j]*float(j*(j-1)+n*j))*si/float((j+2)*(j+1)))
    return u
M_=14
class Edge:                                                 # U/eta^2 and p/eta for eta=zR-z in [0,h]: Taylor at zR, integral remainder of order M_
    def __init__(s,P,h):
        zR=D(P.zR,[None,I(1.)]); S=len(P.zR.a); q=60; o=D(I(np.zeros(S))); s.u=rec(o,o,P.KD*2.,P.KD*2.*P.i1/P.iR,zR,P.KD,M_)
        g=np.linspace(0,h,q+1); ix=np.repeat(np.arange(S),q); z=I(dn(P.zR.a[ix]-np.tile(g[1:],S)),up(P.zR.b[ix]-np.tile(g[:-1],S))); U,p,pz,r,rz,L=P.base(z,ix); u=rec(U,-p,L,r,D(z,[I(1.),None]),P.KD[ix],M_+1)
        hu=lambda x:I(x.a.reshape(S,q).min(1),x.b.reshape(S,q).max(1))
        def rem(x): v,a,b=hu(x.v),hu(x.d[0]),hu(x.d[1]); return D(v,[a*I(-1.,0.),a+b])         # z*=zR-s*eta, 0<=s<=1
        s.RU=rem(u[M_]); s.RP=rem(u[M_+1]*(-float(M_+1)))
    def __call__(s,eta,ix):
        m=-eta; a=s.RU[ix]
        for j in range(M_-1,1,-1): a=a*m+s.u[j][ix]
        b=s.RP[ix]*m+s.u[M_][ix]*(-float(M_))               # p=sum p_j (-eta)^j, p_j=-(j+1)u_{j+1}; p/eta = -(p_1+p_2 m+...)
        for j in range(M_-2,0,-1): b=b*m+s.u[j+1][ix]*(-float(j+1))
        return a,-b
def forms(Uh,ph,pz,r,rz,z,K,e):
    C=1-z; sg=z*(2-z); W=-pz/ph; V=r/ph; A=Uh*r/ph.sq(); X=-rz/r; Qh=(K*ph/r).sq(); q=Qh*e*e; k=V+e-C*W*2.; Y=W*(A-C); Z=Y-W*A*q+e*(C*X-float(N)); L=sg*W+e*(A+C); d=W-e*X; F={}
    F['U'],F['P'],F['V'],F['L'],F['k'],F['n-q']=Uh,ph,r,L,k,float(n)-q
    F['E2']=k*(L*(C*(float(n)-q)-e*Qh*sg*d)-sg*q*Z-sg*q*(k-Y)*2.)+sg*(((Y*2.-k)*Z+Y*(k-Y)*2.)-L*d)*float(n)
    B=V-e*float(n); S=sg*(V+e-A*W)+e*C*(A+C); H=B-W*(A+C)+e*float(N); u=B-C*W*2.; T=B+sg*W*X-C*W*float(n+2)
    F['E3']=(float(n)-q)*S*(2.*N)+sg*L*X*(float(2*n)-q*float(n+2))+Qh*sg*u*L*d-C*X*H*sg*(2.*n)+e*Qh*(W*A*S*(2.*n)-u*S*2.+sg*L*W*float(n)+C*L*T*2.)
    Mm=V-A*W; Mh=sg*Mm+e*A*C; F['b']=Mh; F['E0']=W*A*Mh*2.-sg*(e*A-C*Mm).sq(); F['E4']=F['E0']+e*k*Qh*Mh.sq()/float(n)
    F['D']=(sg*W).sq()-C*sg*W*e*float(n+1)+e*e*(C*C+A*C)-sg*e*e*float(n-1)+sg*V*e*2.-sg*A*X*e*e
    F['W']=W; F['W2']=sg*W+e*C*2.; F['M0']=sg*e*(A-C)*C*X+(sg*A*W+e*(A*C+C*C))*(B/W+sg*X-C*float(n+2))-sg*L
    G={}
    if not isinstance(e,D):                                 # only for the inner zone (e=1): log-derivative of f^2 s0^2 and the scaled weights
        t0=sg*W.sq()+C*W*2.; L2=L.sq(); G['phi']=(W-(sg*W.sq()+1.+V)/L)*2.; G['g2']=((V*(sg*W+C)-A*(1.+sg*W.sq()))/(Mh*L)).sq()*sg; G['t0']=t0/L2; G['Z']=(t0+k*q/float(n)+F['E2']/F['D']/float(n))/L2
    return F,G
ALL=('U','P','V','L','k','n-q','b','D','E2','E3','E4'); TAIL=ALL+('W','W2','E0','M0')
def mv(X,Xm,r):                                             # mean-value enclosure met with the plain one
    t=0.
    for d,rr in zip(X.d,r):
        if d is not None: t=up(t+up(d.mag()*rr))
    t=np.where(np.isnan(t),np.inf,t); return np.fmax(X.v.a,dn(Xm.v.a-t)),np.fmin(X.v.b,up(Xm.v.b+t))
def chf(K,z):                                                # plain floats: only a guess for Kroot
    o=[]
    for lam in (K,-K):
        c=1.; f=1.; g=0.; p=1.
        for j in range(200+6*n): c*=(j*j+(n-1)*j+lam)/((j+1)*(2*j+n)); g+=c*(j+1)*p; p*=z; f+=c*p
        o+=[f,g]
    return o[0]*o[3]-o[2]*o[1]
def Kroots(zs,K0):                                          # rigorous enclosures of a zero of ch(.,z) for every z in zs, followed from the guess K0
    o=[]; K1=K0 if isinstance(K0,list) else None      # list: one guess per z
    for i_,z in enumerate(zs):
        K0=K1[i_] if K1 else K0; h=.02; a,b=K0-h,K0+h
        while chf(a,z)*chf(b,z)>0: a-=h; b+=h
        fa=chf(a,z)
        for _ in range(42):
            c=(a+b)/2
            if chf(c,z)*fa>0: a=c
            else: b=c
        K0=(a+b)/2; o.append((a-3e-11,b+3e-11))
    k=np.array(o); p,q=Par(I(k[:,0]),I(zs)).ch,Par(I(k[:,1]),I(zs)).ch; assert np.all(((p.a>0)&(q.b<0))|((p.b<0)&(q.a>0))); return k
def follow(mem,pts,K0):
    """root brackets at all pts, kept in mem over the halving levels: a point keeps its bracket for good. New points are guessed from their neighbours. Over ALL points so far both bracket ends must fall as z grows:
    then the brackets at the ends and the middle of any slice lie in the parent box of slices()/run(), where ch_K and ch_z keep their signs, so all of them hold the one root curve (RIGOUR-INVENTORY.md, A14)"""
    new=[z for z in pts if z not in mem]
    if mem and new: zs=np.array(sorted(mem)); g=[float(x) for x in np.interp(new,zs,[mem[z].mean() for z in zs])]
    else: g=K0
    if new: mem.update(zip(new,Kroots(np.array(new),g)))
    t=np.array([mem[z] for z in sorted(mem)]); assert np.all(np.diff(t,axis=0)<=0),'root brackets not monotone'; return mem
def ends(mem,a,b): return 'ends %r %r %r %r'%(*map(float,mem[a]),*map(float,mem[b]))
TS=[float(x) for x in os.environ['AAT'].split(',')] if 'AAT' in os.environ else None      # t*/zR for the sweep: (zR,value) pairs
def TF(z): return np.interp(z,[1,1.27,1.4,1.48,1.54],[.5,.65,.75,.85,.892]) if TS is None else np.interp(z,TS[0::2],TS[1::2])
ZT=float(os.environ.get('AAZ','1.48'))
def Kguess(z):                                              # plain floats: smallest root of ch(.,z), found by stepping up
    a=.25*n; f=chf(a,z)
    while True:
        b=a*1.03; g=chf(b,z)
        if g*f<0: return (a+b)/2
        a,f=b,g
def slices(zz,kk,km,drop,h=.15,maxd=7):
    """zz: ends (S,2) of zR; kk: K enclosures at the ends (S,2,2); km: at the midpoints (S,2). Returns cells evaluated, open list per slice, sweep margins."""
    z0,z1=zz[:,0],zz[:,1]; S=len(z0); tf=TF(z0); P=Par(I(kk[:,1,0],kk[:,0,1]),I(z0,z1)); assert np.all(P.chK.a*P.chK.b>0) and np.all(P.chz.a*P.chz.b>0) and np.all(P.Kp.b<0)
    zm=(z0+z1)/2; Pm=Par(I(km[:,0],km[:,1]),I(zm)); rR=np.maximum(up(z1-zm),up(zm-z0)); ev=0; why=[None]*S; cells=[]; Es=(Edge(P,h),Edge(Pm,h))
    def go(zone,G0):
        nonlocal ev
        ix=np.repeat(np.arange(S),G0.shape[1]-1); a=G0[:,:-1].ravel(); b=G0[:,1:].ravel()
        for dep in range(maxd):
            m=(a+b)/2; rad=(np.maximum(up(b-m),up(m-a)),rR[ix]); ev+=len(a); o=[]
            for Q,Ed,x0,zR in ((P,Es[0],D(I(a,b),[I(np.ones(len(a))),None]),D(I(z0[ix],z1[ix]),[None,I(1.)])),(Pm,Es[1],D(I(m)),D(I(zm[ix])))):
                z=zR-x0 if zone=='edge' else zR*x0; B=Q.base(z.v,ix); d0=z.d[0]; d1=z.d[1]                # chain rule: x0=eta or tau=z/zR
                B=[D(x.v,[None,None] if d0 is None else [x.d[0]*d0,x.d[0]*d1+x.d[1]]) for x in B]; e=1.
                if zone=='edge': B[0],B[1]=Ed(x0,ix); e=x0
                o.append(forms(*B[:5],z,Q.KD[ix],e))
            (F,G),(Fm,Gm)=o; ok=np.ones(len(a),bool); f1=np.full(len(a),'sweep-tight')
            for nm in (ALL if zone=='mid' else TAIL):
                lo,hi=mv(F[nm],Fm[nm],rad); g=(hi<0) if nm==drop else (lo>0); f1=np.where(ok&~g,nm,f1); ok&=g
            if zone=='mid':
                w=[x for g in('phi','g2','Z') for x in mv(G[g],Gm[g],rad)]; ok&=(w[4]>.6*w[5])&(w[3]-w[2]<.1*w[4])&((w[1]-w[0])*(b-a)<np.where(z0[ix]<ZT,.02,.002))     # tight enough for the sweep
                if ok.any(): cells.append([ix[ok],a[ok],b[ok]]+[x[ok] for x in w])
            a,m,b,ix,f1=a[~ok],m[~ok],b[~ok],ix[~ok],f1[~ok]
            if not len(a): return
            ct=np.bincount(ix,minlength=S); keep=ct[ix]<=(150 if dep<maxd-1 else -1)
            for i in np.unique(ix[~keep]): j=np.flatnonzero(ix==i)[0]; why[i]=(zone,str(f1[j]),round(float(a[j]),5),round(float(b[j]-a[j]),6),int(ct[i]))
            a,m,b,ix=a[keep],m[keep],b[keep],ix[keep]
            if not len(a): return
            a,b,ix=np.concatenate([a,m]),np.concatenate([m,b]),np.concatenate([ix,ix])
    u=lambda k:np.linspace(0,1,k+1)[None,:]; end=1-h/z1; g=tf[:,None]*u(32); g[:,-1]=tf; go('mid',g)
    g=tf[:,None]+(end-tf)[:,None]*u(16); g[:,0]=tf; g[:,-1]=up(up(end)); go('tail',g); go('edge',np.repeat(h*1.0001*u(8),S,0))
    if not cells: return ev,why,np.full(S,np.nan)
    al=np.concatenate([np.array(x) for x in cells],1); mg=np.full(S,np.nan); x=np.arange(S); z=I(z0,z1)*I(tf); F,G=forms(*P.base(z,x)[:5],D(z,[I(np.ones(S)),None]),P.KD,1.); t0=G['t0'].v.a     # theta0(t*)/F(t*)^2
    for i in range(S):
        if why[i]: continue
        c=al[1:,al[0]==i]; c=c[:,np.argsort(-c[0])]; assert c[0,-1]==0 and c[1,0]==tf[i] and np.all(c[0,:-1]==c[1,1:])
        w=I(c[2],c[3])*I(z0[i],z1[i])*I(dn(c[1]-c[0]),up(c[1]-c[0])); n_=len(w.a); er=n_*n_*1e-15*max(1,float(np.max(w.mag())))                  # F^2(z)/F^2(t*) = exp(-int_z^{t*} phi dz), z=tau zR
        lo=np.concatenate([[0],np.cumsum(-w.b)])-er; hi=np.concatenate([[0],np.cumsum(-w.a)])+er; f0=np.exp(np.minimum(lo[:-1],lo[:-1]-np.maximum(w.b,0)))*(1-1e-14); f1=np.exp(np.maximum(hi[:-1],hi[:-1]-np.minimum(w.a,0)))*(1+1e-14)
        mn=np.minimum(np.minimum.accumulate(f0*c[6]),t0[i]); mg[i]=np.min(1-f1*c[5]/mn) if np.all(mn>0) else -9
        if not mg[i]>0: why[i]=('sweep',float(mg[i]))
    return ev,why,mg
if __name__=='__main__':
    a,b,S=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); drop=sys.argv[4] if len(sys.argv)>4 else None; t=time.time(); g=np.linspace(a,b,S+1)
    K0=Kguess(a); zz=np.stack([g[:-1],g[1:]],1); ev=0; mg=np.inf; cnt=0; bad=[]; Ks=[]; mem={}
    for lev in range(1 if drop else 4):                     # unfinished slices are halved, at most 3 times
        pts=np.unique(np.concatenate([zz.ravel(),zz.mean(1)])); k=follow(mem,pts,K0); kk=np.array([[k[x] for x in r] for r in zz]); Ks+=[kk.min(),kk.max()]
        e_,why,m_=slices(zz,kk,np.array([k[x] for x in (zz[:,0]+zz[:,1])/2]),drop); ev+=e_; good=np.array([w is None for w in why]); cnt+=int(good.sum())
        if good.any(): mg=min(mg,float(np.min(m_[good])))
        bad=[(float(zz[i,0]),float(zz[i,1]),why[i]) for i in np.flatnonzero(~good)]; zz=zz[~good]
        if not len(zz): break
        if lev<3 and not drop: c=zz.mean(1); zz=np.concatenate([np.stack([zz[:,0],c],1),np.stack([c,zz[:,1]],1)])
    print(f"zR {a}..{b} closed slices {cnt} K {max(Ks):.6f}..{min(Ks):.6f} {ends(mem,a,b)} cells evaluated {ev} open {len(bad)} sweep margin {mg:.3g} {time.time()-t:.0f}s",'COMPLETE' if not bad else bad[:4],flush=True)
