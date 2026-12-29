"""Job AR: T(R) and a lower bound of c*/n on boxes (y,nu), nu=1/n in (0,1/13], with two-parameter Taylor models (ar-tm.py; notes: roundAR-notes.md).
Own code: nothing imported from ao-*, aa-*, r35. Zones: edge E=zeta-y in [0,H]; mid (tau) up to Z1 (series at zeta=0); C up to X (continued fraction); far (a=1/zeta^2, t=nu zeta^2, rho, k)."""
import sys,time,importlib; sys.dont_write_bytecode=True; import numpy as np; T=importlib.import_module('ar-tm'); TM,INF=T.TM,T.INF
ipow=T.ipow; A=T.Alg(3,5); Z1,X,H,GAP,JN,JE,RHO=1.25,3.,.45,.3,42,28,1.5; up=lambda v:v*INF+1e-290
def kj(k,j,nu): return nu*float(j*(j-1))+k+float(j)
def cf(k,nu,as_,b,NP=110,jm=2):              # Lemma O1: h_0,h_1,h_2 (h_j=-zeta u^(j+1)/u^(j)); as_=sigma/zeta^2. h_j=H_j th_j, H_j a polynomial (any positive one is allowed), th_j an interval:
    # H_j = poly part of k_j/(b_j+as H_(j+1)), M=1+-(its remainder)/H_j, th_j = M/(1+f(th_(j+1)-1)), f=as H/(b+as H) in [0,1). Start: 0<=h_NP<=k_NP/b_NP
    K,B=kj(k,NP,nu),nu*(2.*NP)+1.; kc,bc,ac=K.c[...,0],B.c[...,0],np.maximum(as_.c[...,0],0); H=b.const(2*kc/(bc+np.sqrt(bc*bc+4*ac*kc))); tl=0*kc; th=up(K.rng()[1]/np.maximum(B.rng()[0],1-1e-9)/H.c[...,0]); o=[]
    for j in range(NP-1,-1,-1):
        x=as_*H; bj=nu*(2.*j)+1.; d=x+bj; n=kj(k,j,nu)/d; xl,xh=x.rng(); xl=np.maximum(xl,0); bl,bh=bj.rng(); bl=np.maximum(bl,1-1e-9); fl,fh=xl/(bh+xl)*(1-1e-12),np.minimum(xh/(bl+xh)*(1+1e-12),1); H=TM(b,n.c,0*n.r); hl,hh=H.rng(); m=n.r/np.minimum(abs(hl),abs(hh)); ok=(m<1)&(hl>0) if j>=jm else True
        dl,dh=1+np.where(tl<1,fh,fl)*(tl-1),1+np.where(th<1,fl,fh)*(th-1)
        if j>=jm: tl,th=np.where(ok,(1-m)/dh*(1-1e-12),0),np.where(ok&(dl>0),(1+m)/dl*(1+1e-12),np.inf); tl=np.maximum(tl,0)
        if j==jm: H=H*b.ball(tl,th); o.append(H)
        if j<jm:                          # last jm levels as ordinary models (k_1, k_0 may be <=0 for J)
            H=TM(b,n.c,n.r); o.append(H)
    return o[::-1]
def horner(c,z,m,lo=0):                # m-th derivative of sum c_j z^(j-lo)... coefficients c[j], j>=max(m,lo); power j-m-(lo-m if lo>m)
    s=None; b=max(m,lo)
    for j in range(len(c)-1,b-1,-1):
        f=1.
        for i in range(m): f*=j-i
        s=c[j]*f if s is None else s*z+c[j]*f
    return s
def ext(t,i=None): return TM(t.A,t.c[...,None,:],t.r[...,None])        # parameter model -> cells
def coef(k,nu,b,n=JN):                  # series at 0 of the solutions u=1+.. and u=zeta+..
    P=[]
    for s in(0,1):
        c=[b.const(np.full(k.r.shape,float(s==0))),b.const(np.full(k.r.shape,float(s==1)))]
        for j in range(n-2): c.append(None if (j+s)%2 else (c[j]*kj(k,j,nu)).divc(float((j+1)*(j+2))))
        P.append([x if x is not None and j%2==s else None for j,x in enumerate(c)])
    return P
def tail0(c,Z,m):                       # |c_(j+2)/c_j|<=nu+1/(j+1)+1/((j+1)(j+2)) for |k|<=3 (last term missing before, R57); with ((j+2)/j)^m, m<=2, Z<=1.4, nu<=.08, j>=40: ratio of terms <=.23
    n=len(c); q=0.
    for j in(n-2,n-1): q=q+(c[j].S()+c[j].r)*ipow(float(n+1),m)*ipow(Z,j-m)*.25
    return up(q*1.3)
def ev0(c,z,m,Z): s=horner(c,z,m); s.r=(s.r+tail0(c,Z,m)[...,None] if s.r.ndim>c[0].r.ndim else s.r+tail0(c,Z,m))*INF; return s
def half(k,nu,b,jm=2):                       # series at 0 of the solution regular at the pole, scaled so that it is >0 at the pole: from u'/u(Z1)=-(k/Z1)/(1+(sigma/Z1^2)h_1); no pole when u(Z1)=0
    as1=(1.-nu*(Z1*Z1)).divc(Z1*Z1); r=k.divc(Z1); d=as1*cf(k,nu,as1,b,jm=jm)[1]+1.; P=coef(k,nu,b); z=b.const(np.full(k.r.shape,Z1)); v=[]
    for p in P:
        for m in(0,1):
            f=[c*1. if c is not None else b.const(np.zeros(k.r.shape)) for c in p]; v.append(ev0(f,z,m,Z1))
    c0,c1=v[3]*d+r*v[2],-(v[1]*d+r*v[0]); return [c0*P[0][j] if j%2==0 else c1*P[1][j] for j in range(JN)]
def ends(k,y,nu,b): o=[]; Y=1.25; cs=[half(k,nu,b),half(-k,nu,b)]; [o.append(ev0(c,y,m,1.4)) for c in cs for m in(0,1)]; return cs,o
B1=T.Alg(1,1)
def kguess(y,nu):                       # floats only: first sign change of I'J-IJ' in k on a grid, then secant
    g=np.linspace(.5,1.95,30); Y,N=[np.repeat(v[:,None],30,1) for v in(y,nu)]; f=lambda k,Y,N:(lambda o:o[1].c[...,0]*o[2].c[...,0]-o[0].c[...,0]*o[3].c[...,0])(ends(B1.const(k),B1.const(Y),B1.const(N),B1)[1])
    F=f(np.repeat(g[None],len(y),0),Y,N); s=(F[:,1:]*F[:,:-1]<0); i=s.argmax(1); assert s.any(1).all(),'kguess'; a,b_=g[i],g[i+1]; r=np.arange(len(y)); fa,fb=F[r,i],F[r,i+1]
    for _ in range(7): c=b_-fb*(b_-a)/np.where(fb==fa,1,fb-fa); a,fa=b_,fb; b_=c; fb=f(b_[:,None],y[:,None],nu[:,None])[:,0]
    return b_
def solve_k(y,nu):                      # polynomial k(y,nu)+-e containing the first root for EVERY parameter of the box
    k=A.const(kguess(y.c[:,0],nu.c[:,0])); F=lambda k:(lambda o:o[1]*o[2]-o[0]*o[3])(ends(k,y,nu,A)[1]); d=1e-3; fl=lambda t:TM(A,t.c,0*t.r)
    m=(fl(F(k+d))-fl(F(k-d))).divc(2*d); im=fl(m.inv())
    for _ in range(5): k=fl(k-fl(F(k))*im)
    r=F(k); lo,hi=r.rng(); s=abs(m.c[:,0]); e=np.maximum(abs(lo),abs(hi))/s*1.5+1e-13; a,b=F(k+e).rng(),F(k-e).rng(); ok=((a[0]>0)&(b[1]<0))|((a[1]<0)&(b[0]>0)); ok&=(k.rng()[1]+e<1.99); k.r=np.where(ok,up(e),np.inf); return k
def forms(U,P,W,V,Al,Xx,Q,z,nu,E,k):    # polynomial forms checked in ar-sym.py; hats (E=1 away from the edge)
    s=1.-nu*z*z; nz=nu*z; q=Q*E*E if E is not None else Q; one=E is None; eE=(lambda t:t) if one else (lambda t:t*E); nE=nu if one else nu*E; kh=V+nE-nz*W*2.; An=Al+nz; Y=W*(Al-nz); Zz=Y-W*Al*q+eE(nz*Xx-1.-nu); L=s*W+eE(An); d=W-eE(Xx); n1=1.-nu*q; F={}; sq=s*q
    F['U'],F['P'],F['V'],F['L'],F['k'],F['nq']=U,P,V,L,kh,n1; EQ=eE(Q)
    F['E2']=nu*kh*(L*(z*n1-EQ*s*d)-sq*Zz-sq*(kh-Y)*2.)+s*((Y*2.-kh)*Zz+Y*(kh-Y)*2.-nu*L*d)
    B=V-(1. if one else E); WA=W*Al; S=s*(V+nE-WA)+eE(nz*An); Hh=B-W*An+(1.+nu if one else E*(1.+nu)); u=B-nz*W*2.; sLd=s*L; Tt=B+s*W*Xx-(1.+nu*2.)*z*W
    F['E3']=(1.+nu)*n1*S*2.+nu*(sLd*Xx*(2.-q*(1.+nu*2.))+Q*u*sLd*d-z*Xx*Hh*s*2.)+EQ*(WA*S*2.+nu*(sLd*W-u*S*2.)+nu*nz*L*Tt*2.)
    m=V-WA; Mh=s*m+eE(Al*nz); F['b']=Mh; F['E0']=WA*Mh*2.-nu*s*(eE(Al)-z*m).sq(); F['E4']=F['E0']+eE(kh*Q*Mh.sq())
    F['D']=(s*W).sq()+eE(s*V*2.-(1.+nu)*z*s*W+eE(nz*An-s*(1.-nu)-s*Al*Xx)); F['W']=W; F['W2']=s*W+eE(nz*2.); F['M0']=nu*s*eE((Al-nz)*z*Xx)+(s*WA+eE(nz*An))*(B/W+s*Xx-(1.+nu*2.)*z)-nu*s*L
    G={}; iL=1./L; de=(W*An-nE-V)*iL; G['de']=de; G['s']=s; G['An']=An; G['L']=L
    if one: t0=s*W.sq()+nz*W*2.; i2=iL.sq(); G['t0']=t0*i2; G['Z']=(t0+nu*kh*q+F['E2']/F['D'])*i2; G['g2']=s*((s*W*m+nu*(z*V-Al))/Mh*iL).sq(); G['KK']=F['D']+(1.-nu)*z*L; G['H']=L*s.sqrt()
    return F,G
ALL=('U','P','V','L','k','nq','b','D','E2','E3','E4'); TAIL=ALL+('W','W2','E0','M0'); G222=T.grid(A,(2,2,2)); G4=T.grid(A,(4,3,2)); G1=T.grid(A,(1,1,1)); GP=T.grid(A,(1,4,3))
def em1(u):                             # (e^u-1)/u
    q=u.S()+u.r; f=[1.]; 
    for k in range(1,12): f.append(f[-1]/(k+1))
    t=u*f[-1]+f[-2]
    for a in f[-3::-1]: t=t*u+a
    t.r=np.where(q<1,(t.r+ipow(q,12)*f[-1]/6+1e-14)*INF,np.inf); return t
def cat(ts): return TM(A,np.concatenate([t.c for t in ts],1),np.concatenate([t.r for t in ts],1))
def cum(L0,I,phi):                      # I: antiderivatives per cell (0 at the left end) of phi; returns models on the cells and at the right end
    # cells are widened by <=1.1e-13 relative (length and both ends: at most 2.2e-13 max|phi| length, length<=3): allowance 1e-12 max|phi|
    o=[]; e=T.at1(I); L0=TM(A,L0.c,L0.r+1e-12*(1+(phi.S()+phi.r).max(1)))
    for i in range(I.r.shape[1]): o.append(ext(L0+I[:,i])) ; L0=L0+e[:,i]
    return cat(o),L0
class Box:
    def __init__(s,y0,y1,n0,n1,N=(6,14,14),drop=None):
        s.S=S=len(y0); s.why=[None]*S; s.N=N; s.drop=drop; s.n0,s.n1=n0,n1; md=lambda a,b:((a+b)/2,np.maximum(b-(a+b)/2,(a+b)/2-a)*(1+1e-13)+1e-17); s.y=A.var(1,*md(y0,y1)); s.nu=A.var(2,*md(n0,n1)); assert abs(np.array(s.y.rng())).max()<1.4 and np.max(n1)<=.08; s.k=solve_k(s.y,s.nu); s.low={}
        for i in range(S):
            if not np.isfinite(s.k.r[i]): s.why[i]=('k',)
        s.c,o=ends(s.k,s.y,s.nu,A); s.IR,s.JR=o[0],o[2]; s.slope=o[1]/o[0]; s.sy=1.-s.nu*s.y.sq(); s.kap=(s.nu*s.y*-2.)/s.sy.sqrt()
    def flip(s,f,nm,ix=None):             # negative controls only: drop = one form name per box, its sign is reversed there
        if s.drop is None: return f
        g=np.array([-1. if d==nm else 1. for d in s.drop]); return f*(g[:,None] if ix is None else g[ix])
    def fail(s,i,w):
        if s.why[i] is None: s.why[i]=w
    def pos(s,F,names,zone,xs,ok=None):   # positivity on cells (S,nc); returns boolean array for the tail names separately
        r=np.ones((s.S,len(xs)),bool)
        for nm in names:
            f=s.flip(F[nm],nm); lo=f.rng()[0]; g=lo>0
            if not g.all(): lo=f.sub(G222)[0].min(-1); g=lo>0
            m=lo/abs(f.c[...,0]); r&=g; j=np.unravel_index(np.argmin(np.where(np.isnan(m),-9,m)),m.shape); s.low[nm]=min(s.low.get(nm,(9,)),(round(float(m[j]),3),zone,round(float(xs[j[1]]),3)))
            if ok is None:
                for i in np.flatnonzero(~g.all(1)): s.fail(i,(zone,nm,round(float(xs[np.argmin(g[i])]),2)))
        return r
    def run(s):
        S=s.S; ne,nm,nc=s.N; y,nu,k=s.y,s.nu,s.k; k2=k.sq(); yc,nuc,kc,sc=ext(y),ext(nu),ext(k),ext(s.sy)
        # ---- edge
        isy=1./s.sy; u=[A.const(np.zeros(S))]*2; g=[k*2.,k*s.slope*2.]
        for j in range(JE-2):
            for a,rhs in((u,g[j]),(g,k2*u[j])): a.append(((rhs+y*(1.+nu*(2.*j))*a[j+1]*float(j+1)+(nu*float(j*(j-1))+float(j))*a[j])*isy).divc(float((j+1)*(j+2))))
        K2=np.maximum(1,k2.rng()[1]); ya=abs(np.array(y.rng())).max(0); nh=nu.rng()[1]; j=JE-2; q=(K2*ipow(RHO,2)/((j+1)*(j+2))+ya*RHO*(1/(j+2)+2*nh)+ipow(RHO,2)*(1/(j+2)+nh))/s.sy.rng()[0]; assert np.all(q<.99),q
        Mj=up(np.max([(a[i].S()+a[i].r)*ipow(RHO,i) for a in(u,g) for i in(JE-2,JE-1)],0)); qq=H*1.0001/RHO; tl=up(Mj*sum((j+3)**2*ipow(qq,j) for j in range(JE,JE+200))/(H*H)*1.01); assert qq<.4           # tails of sum_(j>=JE) j(j-1) a_j E^(j-2) and smaller ones (E<=H<1)
        e=np.linspace(0,1,ne+1)**1.2*H; E=A.var(0,np.repeat(((e[1:]+e[:-1])/2)[None],S,0),(e[1:]-e[:-1])/2*(1+1e-14)+1e-17)
        def se(c,m,lo): t=horner([ext(x) for x in c],E,m,lo); t.r=(t.r+tl[:,None])*INF; return t
        Uh,Ph,U2,G1_=se(u,0,2),None,se(u,2,2),se(g,1,1); Ph=horner([ext(x)*float(j) for j,x in enumerate(u)],E,0,2); Ph.r=(Ph.r+tl[:,None])*INF
        iP=1./Ph; W=U2*iP; V=-(G1_*iP); Al=Uh*V*iP; Q=kc.sq()/V.sq(); z=yc+E; sg=1.-nuc*z.sq(); Xx=(z-E*E*Q*Al)/sg; F,G=forms(Uh,Ph,W,V,Al,Xx,Q,z,nuc,E,kc); s.pos(F,TAIL,'edge',e[:-1])
        psi=nuc*z*2./sg-G['de']*2.; g0=T.avg0(psi[:,:1]); g0.r=g0.r+1e-12*(1+(psi.S()+psi.r)[:,:1]); hw=(e[1:]-e[:-1])/2; I=T.antider(psi,hw[None]*np.ones((S,1))); lo_,LPh=cum(A.const(np.zeros(S)),I,psi); lE=lo_; E0=E[:,:1]; lE=cat([g0*E0,lo_[:,1:]]); Ph_=lE.exp(); f1=cat([g0*em1(g0*E0),(Ph_[:,1:]-1.)/E[:,1:]])
        rs=(sg*W); An=G['An']; Lh=G['L']; kp=ext(s.kap); De=sg*V*2.-(1.+nuc)*z*rs+E*(nuc*z*An-sg*(1.-nuc)-sg*Al*Xx)
        Q1=rs.sq()*f1-rs*An*2.-E*An.sq()+Ph_*(De+(1.-nuc)*z*Lh-Lh*kp*sg.sqrt()*2.)-E*(kp*Ph_).sq()*sg; dn=E*sg*Ph_.sq(); a,b=Q1.sub(G222)[0],dn.sub(G222); q=np.where(a>0,a/b[1],np.where(b[0]>0,a/b[0]*(1+1e-15),-np.inf)); q[np.isnan(q)]=-np.inf; s.csE=q.min((1,2))
        LF=LPh+(1.-nu*(y+H).sq()).log()                        # log F2 at E=H
        # ---- mid
        I_=[c*(1./s.IR) for c in s.c[0]]; J_=[c*(1./s.JR) for c in s.c[1]]; cU=[a-b for a,b in zip(I_,J_)]; cG=[(a+b)*k for a,b in zip(I_,J_)]; w=Z1-H-y; ta=np.linspace(0,1,nm+1); tau=A.var(0,np.repeat(((ta[1:]+ta[:-1])/2)[None],S,0),1/nm/2*(1+1e-13)); z=yc+H+tau*ext(w)
        xU=[ext(c) for c in cU]; xG=[ext(c) for c in cG]; tl2=[tail0(I_,1.4,m)+tail0(J_,1.4,m) for m in(0,1,2)]; f=lambda c,m,w=1.:(lambda t:TM(A,t.c,(t.r+w*tl2[m][:,None])*INF))(horner(c,z,m)); U0,U1,U2,G1_=f(xU,0),f(xU,1),f(xU,2),f(xG,1,2.)   # tails of I and J apart (I-J has no ratio bound); |k|<2
        out=[]
        def zone(name,U0,P,W,V,Al,z,hw,LF,xs):
            Q=kc.sq()/V.sq(); Xx=(z-Q*Al)/(1.-nuc*z.sq()); F,G=forms(U0,P,W,V,Al,Xx,Q,z,nuc,None,kc); s.pos(F,ALL,name,xs); tl_=s.pos(F,TAIL[len(ALL):],name,xs,0); ph=G['de']*-2.; lf,LF=cum(LF,T.antider(ph,hw),ph); iF=(-lf).exp(); c=G['KK']*iF-(G['H']*iF+ext(s.kap)).sq(); cs=c.sub(G222)[0].min(-1); cs[np.isnan(cs)]=-np.inf; out.append((xs,G,lf,tl_,cs)); return LF
        iP=1./U1; V=-(G1_*iP); LF=zone('mid',U0,U1,U2*iP,V,U0*V*iP,z,ext(w)*(1/nm/2),LF,(s.y.c[:,0].mean()+H)+ta[:-1]*w.c[:,0].mean())
        # ---- C
        i1=ev0(I_,A.const(np.full(S,Z1)),0,Z1); j1=ev0(J_,A.const(np.full(S,Z1)),0,Z1); bad=~(j1.rng()[1]<0); [s.fail(i,('first root',)) for i in np.flatnonzero(bad)]; lr=(i1/(-j1)).log()
        zc=Z1*(X/Z1)**np.linspace(0,1,nc+1); zc[-1]=X; hw=(zc[1:]-zc[:-1])/2; z=A.var(0,np.repeat(((zc[1:]+zc[:-1])/2)[None],S,0),hw*(1+1e-14)+1e-16); iz=1./z; as_=iz.sq()-nuc; hI,hJ=cf(kc,nuc,as_,A),cf(-kc,nuc,as_,A); hh=hw[None]*np.ones((S,1))
        dlr=(hJ[0]-hI[0])*iz; lrc,lrX=cum(lr,T.antider(dlr,hh),dlr); rh=lrc.exp(); s.rX=np.exp(lrX.rng()[1])*INF; U0=rh+1.; P=-(rh*hI[0])-hJ[0]; P1=rh*hI[0]*hI[1]+hJ[0]*hJ[1]; G1_=kc*(hJ[0]-rh*hI[0]); iP=1./P; V=-(G1_*iP); LF=zone('C',U0,P,P1*iP*iz,V,U0*V*iP*z,z,hh,LF,zc[:-1]); s.LX=LF
        s.far(); s.sweep(out); s.farsweep(); s.cs=np.min([s.csE]+[o[4].min(1) for o in out]+[s.csf],0); s.out=out
        return s
    def sweep(s,out):
        S=s.S; xs=np.concatenate([o[0] for o in out]); wd=np.append(np.diff(xs),X-xs[-1]); g2,Z,t0,lf=[cat([o[1][n] if n!='lf' else o[2] for o in out]) for n in('g2','Z','t0','lf')]; tail=np.concatenate([o[3] for o in out],1); nc=len(xs); s.sw=np.full(S,-9.); s.ts=np.zeros(S); s.mn=np.zeros(S); s.base=[None]*S
        fc=np.exp(lf.c[...,0]); g_,Z_=g2.c[...,0]*fc,Z.c[...,0]*fc; t0n=T.at1(t0,-1.); lfn=T.at1(lf,-1.); tn=t0n.c[...,0]*np.exp(lfn.c[...,0]); eX=np.exp(s.LX.c[:,0]); gF,ZF=s.gF*eX,s.ZF*eX      # choice of t* only
        for i in range(S):
            if s.why[i]: continue
            ntail=nc if tail[i].all() else int(np.argmin(tail[i])); best=[]              # cells 0..ntail-1 satisfy the monotone conditions
            for j in range(0,nc):
                t1=np.searchsorted(xs,xs[j]+GAP)                                         # first node >= t*+GAP
                if t1>ntail or t1>=nc: break
                m=np.minimum(np.minimum.accumulate(np.r_[Z_[i,j:]]),tn[i,j]); best.append((min(np.min(1-g_[i,t1:]/m[t1-j:]),1-gF[i]/min(ZF[i],m[-1])),j,t1))
            if not best: s.fail(i,('no t*',round(float(xs[min(ntail,nc-1)]),2))); continue
            for _,j,t1 in sorted(best)[::-1][:3]:
                b=lfn[i,j]; e=(lf[i,j:]-b).exp(); zl=(Z[i,j:]*e).sub(G4)[0]; gh=(g2[i,j:]*e).sub(G4)[1]; np_=len(G4[1])//4; zl,gh=[v.reshape(nc-j,4,np_).reshape(-1,np_) for v in(zl,gh)]; ini=np.min(t0n[i,j].sub(GP)[0]) if False else t0n[i,j].sub(G4)[0].reshape(4,np_)[0]
                zl=np.where(np.isnan(zl),-np.inf,zl); m=np.minimum(np.minimum.accumulate(zl,0),ini); k0=4*(t1-j); r=np.where(m[k0:]>0,1-gh[k0:]/m[k0:]*INF,-9); r=np.where(np.isnan(r),-9,r).min()
                if r>s.sw[i]: s.sw[i]=r; s.ts[i]=xs[j]; s.mn[i]=m[-1].min(); s.base[i]=b
                if r>0: break
            if not s.sw[i]>0: s.fail(i,('sweep',round(float(s.sw[i]),3)))
    def far(s):
        S=s.S; s.csf=np.full(S,-np.inf); s.swf=np.full(S,-9.); s.gF=np.full(S,np.inf); s.ZF=np.zeros(S); aX=1/(X*X)*(1+1e-15); kl,kh=s.k.rng(); na,nt=FAR; ga,gt=np.linspace(0,aX,na+1),np.linspace(0,1,nt+1); C=[]
        for i in range(S):
            if s.why[i]: continue
            for p in range(na):
                for q in range(nt):
                    if ga[p+1]*gt[q+1]*(1+1e-12)<s.n0[i] or ga[p]*gt[q]*(1-1e-12)>s.n1[i]: continue
                    C.append((i,ga[p],ga[p+1],gt[q],gt[q+1]))
        if not C: return
        C=np.array(C); ix=C[:,0].astype(int); B=B4; v=lambda j,a,b:B.var(j,(a+b)/2,(b-a)/2*(1+1e-14)+1e-17); a,t,rh,k=v(0,C[:,1],C[:,2]),v(1,C[:,3],C[:,4]),v(2,0*C[:,1],s.rX[ix]),v(3,kl[ix],kh[ix]); nu=t*a; sg=1.-t; as_=a*sg
        hI,hJ=cf(k,nu,as_,B),cf(-k,nu,as_,B); ka=-hJ[0]; p=hI[0]; U=rh+1.; P=ka-rh*p; iP=1./P; i2,j2=p*hI[1],hJ[0]*hJ[1]; om=(rh*i2+j2)*iP; V=k*(rh*p+ka)*iP; al=U*V*iP; q=k.sq()/V.sq()
        # ch=zeta (GU)''/(GU)'
        ch=-(k*(rh*i2-j2))/(k*(rh*p+ka)); F={}; kh_=V+nu-nu*om*2.; Y=om*(al-nu); Z=Y-om*al*q+nu*ch-1.-nu; L=as_*om+al+nu; d=om-ch; n1=1.-nu*q; ns=nu*sg*q; F['U'],F['P'],F['V'],F['L'],F['k'],F['nq']=U,P,V,L,kh_,n1
        F['E2']=kh_*(L*(t*n1-ns*d)-ns*Z-ns*(kh_-Y)*2.)+sg*((Y*2.-kh_)*Z+Y*(kh_-Y)*2.-nu*L*d)
        Bb=V-1.; oa=om*al; Ss=sg*(V+nu-oa)+t*(al+nu); Hh=Bb-om*(al+nu)+1.+nu; u=Bb-nu*om*2.; Tt=Bb+as_*om*ch-(1.+nu*2.)*om; F['E3']=(1.+nu)*n1*Ss*2.+nu*(sg*L*ch*(2.-q*(1.+nu*2.))+q*sg*u*L*d-ch*Hh*sg*2.)+q*(oa*Ss*2.+nu*(sg*L*om-u*Ss*2.)+nu*t*L*Tt*2.)
        m=V-oa; Mh=sg*m+t*al; F['b']=Mh; F['E0']=oa*Mh*2.-t*sg*(al-m).sq(); F['E4']=F['E0']+kh_*q*Mh.sq(); F['D']=a*(sg*om).sq()-(1.+nu)*sg*om+t*(nu+al)-sg*(1.-nu)+sg*V*2.-sg*al*ch
        for nm in ALL:
            f=s.flip(F[nm],nm,ix); lo=f.sub(GF)[0].min(-1); mm=lo/abs(f.c[:,0]); j=int(np.argmin(np.where(np.isnan(mm),-9,mm))); s.low[nm]=min(s.low.get(nm,(9,)),(round(float(mm[j]),3),'far',tuple(np.round(C[j,1:],3))))
            for i in set(ix[~(lo>0)]): s.fail(i,('far',nm))
        e=-(k*sg*hJ[1]/(as_*hJ[1]+1.))-(1.-k)*(t*2.+sg*hJ[2])/(1.+nu*2.+as_*hJ[2]); iL=1./L; c=V*iP.sq(); pa=(c*ka*e-om)*iL*2.; pr=c*(p*p*rh-ka*p*2.-(i2-p)*U-j2-ka)*iL*2.; dr=p+ka         # psi=a pa+rho pr
        R=lambda x:x.sub(GF); g2=a*sg*((sg*om*m+t*V-t*al)/Mh*iL).sq(); Zz=(as_*om.sq()+nu*om*2.+nu*kh_*q+F['E2']/F['D'])*iL.sq(); KK=a*F['D']+(1.-nu)*L; lo_=lambda x,i:R(x)[0].min(-1)[ix==i].min(); hi_=lambda x,i:R(x)[1].max(-1)[ix==i].max()
        rr={n:R(x) for n,x in dict(pa=pa,pr=pr,dr=dr,g2=g2,Z=Zz,KK=KK,L=L,as_=as_).items()}; mn=lambda n,i:rr[n][0][ix==i].min(); mx=lambda n,i:rr[n][1][ix==i].max(); lx=2*np.log(X)
        for i in range(S):
            if s.why[i]: continue
            kq=mn('dr',i); w=s.rX[i]/kq; dl=aX/2*min(0,mn('pa',i))+w*min(0,mn('pr',i))-1e-12; dh=aX/2*max(0,mx('pa',i))+w*max(0,mx('pr',i))+1e-12
            if not kq>0 or not np.isfinite(dl+dh): s.fail(i,('far','dPhi')); continue
            s.dP=(dl,dh); s.gF[i]=mx('g2',i)*np.exp(dh-lx)*(1+1e-12); s.ZF[i]=mn('Z',i)*np.exp(dl-lx)*(1-1e-12)      # g^2 and Z on zeta>=X, relative to F2(X)
            a_,b_=s.LX[i].rng(); fl,fh=np.exp(a_-lx+dl)*(1-1e-12),np.exp(b_-lx+dh)*(1+1e-12); j=ix==i; kp=s.kap[i].rng()[1]; KKl=rr['KK'][0][j].min(-1); Hh=np.sqrt(np.maximum(rr['as_'][1][j].max(-1),0))*rr['L'][1][j].max(-1)/fl
            s.csf[i]=np.min(np.where(KKl>0,KKl/fh,KKl/fl)-ipow(Hh+kp,2)*(1+1e-12))
def _fs(s):                              # the sweep for zeta>=X
    for i in range(s.S):
        if s.why[i]: continue
        a_,b_=(s.LX[i]-s.base[i]).rng(); lo=min(s.ZF[i]*np.exp(a_)*(1-1e-12),s.mn[i]); s.swf[i]=1-s.gF[i]*np.exp(b_)*(1+1e-12)/lo if lo>0 else -9
        if not s.swf[i]>0: s.fail(i,('far sweep',round(float(s.swf[i]),2)))
Box.farsweep=_fs
FAR=(3,6); B4=T.Alg(4,3); GF=T.grid(B4,(1,1,1,2))
def show(b,t):
    for i in range(b.S): print('  y [%.3f,%.3f] nu [%.4f,%.4f] %s k %.4f+-%.1e t* %.2f sweep %.3f far %.3f c*/n %.3f (E %.2f mid %.2f C %.2f far %.2f) rhoX %.3f'%(*[v for v in((lambda q:(q[0][i],q[1][i]))(b.y.rng()))],b.n0[i],b.n1[i],b.why[i] or 'closed',b.k.c[i,0],b.k.r[i],b.ts[i],b.sw[i],b.swf[i],b.cs[i],b.csE[i],*[o[4][i].min() for o in b.out],b.csf[i],b.rX[i]))
    print('  least/centre:',b.low); print('  dPhi',getattr(b,'dP',None),'%.2fs'%t,flush=True)
if __name__=='__main__':
    # ar-box.py y nu0 wy,wy.. wn,wn..  [drop]: boxes [y-wy,y] x [nu0,nu0+wn]
    y,n0=[float(eval(v)) for v in sys.argv[1:3]]; W=[(float(a),float(b)) for a in sys.argv[3].split(',') for b in sys.argv[4].split(',')]; W=np.array(W); t=time.process_time(); b=Box(y-W[:,0],np.full(len(W),y),np.full(len(W),n0),n0+W[:,1],drop=[sys.argv[5]]*len(W) if len(sys.argv)>5 else None).run(); show(b,time.process_time()-t)
