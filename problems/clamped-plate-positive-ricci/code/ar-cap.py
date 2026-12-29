"""Job AR: hypothesis (J) and the two-cap step on boxes (y,nu) with the Taylor models of ar-tm.py/ar-box.py (roundAR-notes.md section 5). Fixed point a0 per box: (J) for caps zeta>=a>=a0, two caps for a in [half, a0]."""
import sys,importlib; sys.dont_write_bytecode=True; import numpy as np; b=importlib.import_module('ar-box'); T,TM,A,ext,INF=b.T,b.TM,b.A,b.ext,b.INF; G=T.grid(A,(2,2,2)); G2=T.grid(A,(1,2,2))
RP=np.sqrt(np.pi/2)
def Wv(nu,z):                           # int_0^z (1-nu x^2)^(1/(2nu)-1)dx, |z|<=1.41, nu<=.08: term ratio <=2(.5/k+.08)
    N=34; x=z*z; c=[A.const(np.ones(nu.r.shape))]
    for k in range(1,N): c.append(c[-1]*(nu*float(k)-.5).divc(float(k)))
    s=None
    for k in range(N-1,-1,-1): t=c[k].divc(float(2*k+1)); s=t if s is None else s*x+t
    return (lambda t:TM(A,t.c,(t.r+1.5*2.**N*c[-1].rng()[1].__abs__()*.1+1.5*2.**N*(abs(c[-1].c).sum(-1)+c[-1].r)*.1)*INF))(s*z)
def sw(nu,z):                           # (1-nu z^2)^(1/(2nu)), nu z^2<=.16
    x=z*z; y=nu*x; s=A.const(np.full(y.r.shape,1/26.))
    for k in range(24,-1,-1): s=s*y+1/(k+1)
    s.r=(s.r+b.T.ipow(.16,26)/20+1e-15)*INF; return (x*s*-.5).exp()
def M0(nu):                             # Wallis recurrence 20 steps, then sqrt(pi/2) sqrt(1+g/2+g^2/8 [0,1]), g=nu/(1+40nu) (ar-gam.py)
    g=nu/(1.+nu*40.); s=((g*.5+1.+g.sq()*A.ball(np.zeros(nu.r.shape),np.full(nu.r.shape,.125)))/(1.+nu*40.)).sqrt()*RP; s.r=(s.r+4*T.U*s.S())*INF
    for i in range(20): s=s*((1.+nu*(2.*i+1))/(1.+nu*(2.*i)))
    return s
wd=lambda n,z:np.exp(np.where(n<1e-9,-z*z/2,(.5/np.maximum(n,1e-9)-1)*np.log1p(-n*z*z)))
def solveW(nu,R,z0):                    # z with W(z)=R : float Newton on the polynomial, then residual/min w, w>=.3 on |z|<=1.41
    z=A.const(z0); fl=lambda t:TM(A,t.c,0*t.r)
    for it in range(9 if True else 0): c=1./wd(nu.c[...,0],np.clip(z.c[...,0],-1.4,1.4)); z=fl(z-fl(Wv(nu,z)-R)*(1./fl(sw(nu,z)*(1./(1.-nu*z*z)))) if it>3 else z-fl(Wv(nu,z)-R)*c); z.c=np.clip(z.c,-3,3)
    l,h=(Wv(nu,z)-R).rng(); e=np.maximum(abs(l),abs(h))/.3*INF; q=z.rng(); z.r=np.where((np.maximum(abs(q[0]),abs(q[1]))+e<1.41),e,np.inf); return z
def caps(bx,cs,ids,nc=14):              # bx: Box (with y,nu,k), cs: proved lower bounds of c*/n. returns list of (ok,a0,share-ish info)
    S=len(ids); y,nu,k=bx.y[ids],bx.nu[ids],bx.k[ids]; y,nu,k=[TM(A,v.c,v.r) for v in(y,nu,k)]; res=[None]*S
    sy=1.-nu*y.sq(); br=(1.-nu)*(1.-nu*y.sq()/sy)+cs; lam=k.sq()/br; lh=lam.rng()[1]; bl=br.rng()[0]; good=(bl>0)&(lh<2.99)&(lam.rng()[0]>0); lam=TM(A,np.where(good[:,None],lam.c,A.const(np.ones(S)).c),np.where(good,lam.r,0)); hl=half3(-lam,nu)
    g=np.arange(.04,1.4,.04); jl=np.array([(lambda t:t.sub(G2)[0].min(-1)/(t.S()+1e-300))(b.ev0(hl,A.const(np.full(S,a)),0,1.4)) for a in g]); okJ=jl>.02; i0=np.where(okJ.any(0),okJ.argmax(0),-1); a0=g[i0]; good&=(i0>=0)
    m0=M0(nu); Wy=Wv(nu,y); R=m0+Wy; hz=solveW(nu,R*.5,np.full(S,.5)); hlo=hz.rng()[0]; good&=np.isfinite(hlo)
    c=[b.half(k,nu,A),b.half(-k,nu,A)]; cells=[(i,0.,1.,0) for i in range(S) if good[i] and a0[i]>hlo[i]]; cells=[(i,l+(h-l)*q/nc,l+(h-l)*(q+1)/nc if q<nc-1 else h,0) for i,l,h,_ in cells for q in range(nc)]; op=[None if good[i] else ('J' if np.isfinite(hlo[i]) else 'half',round(float(lh[i]),2)) for i in range(S)]; worst=np.full(S,9.); n=0
    while cells:
        C=np.array(cells); ix=C[:,0].astype(int); n+=len(C); ta=A.var(0,(C[:,1]+C[:,2])/2,(C[:,2]-C[:,1])/2*(1+1e-13)+1e-16); a=hz[ix]*(1.-ta)+ta*a0[ix]; N_=nu[ix]; bb=solveW(N_,R[ix]-Wv(N_,a),np.clip(2*hz.c[ix,0]-a.c[:,0],-1.3,1.3)); v=[]
        for z in(a,bb):
            f=[b.ev0([x[ix] for x in q],z,m,1.4) for q in c for m in(0,1)]; v.append((f[2],sw(N_,z)*(f[3]-f[2]*f[1]/f[0])))
        (Ja,ha),(Jb,hb)=v; t=(ha*Jb+Ja*hb); ja=Ja.sub(G)[0]; jb=Jb.sub(G)[0]; tl=t.sub(G)[0]; ok=((ja>0)&((jb>=0)|(tl>0))).all(-1); sc=tl.min(-1)/abs(t.c[:,0]); cells=[]
        for r_,o in enumerate(ok):
            i,l,h,d=C[r_]; i=int(i)
            if o:
                if not (jb[r_]>=0).all(): worst[i]=min(worst[i],sc[r_])
            elif d>=4: op[i]=('two caps',round(l,3),round(h,3),float(ja[r_].min()),float(tl[r_].min()))
            elif op[i] is None: m=(l+h)/2; cells+=[(i,l,m,d+1),(i,m,h,d+1)]
    sh=(m0-Wv(nu,A.const(a0)))/(m0-Wy); fr=(m0-Wy)/(m0*2.); return [(op[i],float(a0[i]),float(sh.c[i,0]),float(worst[i]),float(lh[i]),fr[i].rng()) for i in range(S)],n
def half3(k,nu):                         # |k|=lam<3: levels j>=3 are the positive ones
    return b.half(k,nu,A,jm=3)
if __name__=='__main__':
    import time; y,n0=[float(eval(v)) for v in sys.argv[1:3]]; W=np.array([(float(p),float(q)) for p in sys.argv[3].split(',') for q in sys.argv[4].split(',')]); t=time.process_time(); B=b.Box(y-W[:,0],np.full(len(W),y),np.full(len(W),n0),n0+W[:,1]); r,n=caps(B,np.full(len(W),float(sys.argv[5])),np.arange(len(W)))
    for w,q in zip(W,r): print(w,q)
    print(n,'cells %.1fs'%(time.process_time()-t))
