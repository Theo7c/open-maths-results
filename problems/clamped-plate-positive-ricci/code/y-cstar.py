"""Job Y (a): certified lower bound of c*(R) = inf_(0<t<R) KK-(H+kap)^2, kap=2|cot R|, n = 5, on slices of zR=1-cos R (roundY-notes.md section 2).
Interval class, series and scaled forms are imported from t-box.py (Job T, unchanged). z=1-cos t, tau=z/zR, sigma=z(2-z), F2=f^2 sigma:
 KK=(D'+4 C L)/F2, H=L sqrt(sigma)/F2, d log F2/dz = phi = 2(W(A+C)-1-V)/L, F2(zR)=sigma(zR).
Edge zone (eta=zR-z, hats): R(eta)=eta^2 (KK-(H+kap)^2) is smooth with R(0)=0; R is bounded below by integrating lower bounds of R' from eta=0.
usage: y-cstar.py zRlo zRhi slices cells [flip]     flip: control: the edge test with another kap is printed too (prints only)"""
import sys,time,importlib; sys.dont_write_bytecode=True
import numpy as np; T=importlib.import_module('t-box'); I,D,J,dn,up=T.I,T.D,T.J,T.dn,T.up
def sq_(x): return I(np.maximum(dn(np.sqrt(np.maximum(x.a,0))),0),up(np.sqrt(np.maximum(x.b,0))))
def dsqrt(x): r=sq_(x.v); return D(r,x.sc(1/(r*2)))
def iexp(x): return I(dn(np.exp(x.a)*(1-1e-14)),up(np.exp(x.b)*(1+1e-14)))
def run(zz,kk,km,nc,h=.15):
    """per slice: lower bound of KK-(H+kap)^2 on tau in [0,1-s1] and its place; on the edge zone R(eta)>=sum of (lower bound of R')*(cell), divided by eta^2, or 0 if that is >=0"""
    z0,z1=zz[:,0],zz[:,1]; S=len(z0); P=T.Par(I(kk[:,1,0],kk[:,0,1]),I(z0,z1)); assert np.all(P.chK.a*P.chK.b>0) and np.all(P.chz.a*P.chz.b>0) and np.all(P.Kp.b<0)
    zm=(z0+z1)/2; Pm=T.Par(I(km[:,0],km[:,1]),I(zm)); rR=np.maximum(up(z1-zm),up(zm-z0)); s1=np.floor(h/1.0001/z1.max()*2**20)/2**20
    ne=max(16,nc//3); edge,edgem=T.Edge(P,h),T.Edge(Pm,h); out=[]
    # cells: s=1-tau, dyadic grid from the edge s=0 to the centre s=1
    g=np.concatenate([np.round(np.linspace(0,s1,ne+1)*2**30)/2**30,(np.round(np.linspace(s1,1,nc+1)*2**30)/2**30)[1:]])
    def cells(P,Ed,zR,ix,sa,sb,ed):                        # quantities on tau in [1-sb,1-sa]; derivatives in (eta,zR) for the edge, (tau,zR) else
        zi=zR[ix]
        if ed: x=zi*I(sa,sb); x=I(np.maximum(x.a,0),np.minimum(x.b,h)); e=D(x,[I(np.ones(len(sa))),None]); z=D(zi,[None,I(1.)])-e
        else: e=1.; z=D(zi,[None,I(1.)])*D(I(1-sb,1-sa),[I(np.ones(len(sa))),None])
        B=P.base(z.v,ix); d0,d1=z.d; B=[D(b.v,[b.d[0]*d0,b.d[0]*d1+b.d[1]]) for b in B]
        if ed: B[0],B[1]=Ed(e,ix)
        F,_=T.forms(*B[:5],z,P.KD[ix],D(e.v,e.d) if ed else D(I(np.ones(len(sa))),None)); C=1-z; A=B[0]*B[3]/B[1].sq()
        return z,e,C,F['L'],F['D'],(F['W']*(A+C)-e-B[3]/B[1])/F['L']*2.
    zi=I(z0,z1); zc=I(zm); sR=zi*(2-zi); kap=2*(zi-1)/sq_(sR)
    def zone(ga,ed):
        c=len(ga)-1; ix=np.repeat(np.arange(S),c); a=np.tile(ga[:-1],S); b=np.tile(ga[1:],S); m=(a+b)/2
        X=cells(P,edge,zi,ix,a,b,ed); Y=cells(Pm,edgem,zc,ix,m,m,ed); r=(up(b-m)*(1.0001*z1[ix]+rR[ix] if ed else 1.)+(up(b*rR[ix])*1.0001 if ed else 0),rR[ix])
        L,Dd,ph=[I(*T.mv(X[k],Y[k],r)) for k in (3,4,5)]; return c,ix,a,b,X,L,Dd,ph
    acc=I(np.zeros(S)); res=[]                              # acc encloses int_z^zR phi dz at the left end of a cell
    for ed,ga in ((True,g[:ne+1]),(False,g[ne:])):
        c,ix,a,b,X,L,Dd,ph=zone(ga,ed); w=(ph*zi[ix]*I(b-a)); wa,wb=w.a.reshape(S,c),w.b.reshape(S,c); er=np.maximum(1e-13*(1+np.abs(wa).sum(1)+np.abs(wb).sum(1)),(c+4)*2.0**-52*(acc.mag()+np.abs(wa).sum(1)+np.abs(wb).sum(1)))[:,None]
        lo=np.concatenate([acc.a[:,None],acc.a[:,None]+np.cumsum(wa,1)],1)-er; hi=np.concatenate([acc.b[:,None],acc.b[:,None]+np.cumsum(wb,1)],1)+er
        lo_=lo[:,:-1]+np.minimum(wa,0); hi_=hi[:,:-1]+np.maximum(wb,0); acc=I(lo[:,-1],hi[:,-1])
        F2=sR[ix]*iexp(-I(lo_.ravel(),hi_.ravel())); z,e,C=X[:3]
        if ed:
            F=D(F2,[-(ph*F2),None]); sg=z*(2-z); De,Le=X[4],X[3]; tst=[]
            for k in ((kap[ix],-kap[ix]*4.) if FLIP else (kap[ix],)):
                R=De/F+C*e*Le*4./F-(Le*dsqrt(sg)/F+e*k).sq(); r1=R.d[0].a.reshape(S,c); w0=(b-a).reshape(S,c); lo_e=np.where(r1>0,dn(r1*w0)*z0[:,None],dn(r1*w0)*z1[:,None])*(1+0.) ; lo_e=lo_e-1e-15*np.abs(lo_e)
                base=np.concatenate([np.zeros((S,1)),np.cumsum(lo_e,1)],1)-(c+4)*2.0**-52*np.abs(lo_e).sum(1)[:,None]; low=base[:,:-1]+np.minimum(lo_e,0); e0=a.reshape(S,c)*z0[:,None]*(1-1e-15)
                v=np.where(low>=0,0,low/np.maximum(e0,1e-9)**2*(1+1e-14)); v[:,0]=np.where(r1[:,0]>0,0,-np.inf); tst.append((v.min(1),r1[:,0]))
            res.append(tst)
        else:
            sg=X[0].v*(2-X[0].v); sg=I(np.maximum(sg.a,0),np.minimum(sg.b,1)); q=(Dd+C.v*L*4.)/F2-(L*sq_(sg)/F2+kap[ix]).sq(); q=q.a.reshape(S,c); j=q.argmin(1); res.append((q.min(1),1-(ga[j]+ga[j+1])/2,(hi[:,-1]-lo[:,-1])))
    return res,s1
FLIP=False
if __name__=='__main__':
    a,b,S,nc=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); FLIP=len(sys.argv)>5; t=time.time(); g=np.linspace(a,b,S+1); K0=float(np.interp(a,[1,1.0941,1.1874,1.2790,1.3681,1.4540],[8.748,7.544,6.535,5.684,4.962,4.344]))
    zz=np.stack([g[:-1],g[1:]],1); pts=np.unique(np.concatenate([zz.ravel(),zz.mean(1)])); k=T.follow({},pts,K0); kk=np.array([[k[x] for x in r] for r in zz]); km=np.array([k[x] for x in (zz[:,0]+zz[:,1])/2])
    (ed,(q,wh,wd)),s1=run(zz,kk,km,nc)
    q=np.where(np.isnan(q),-np.inf,q); e0=ed[0][0]; best=np.minimum(q,np.where(np.isnan(e0),-np.inf,e0))
    if S<=12:
        for i in range(S): print(f"  zR {zz[i,0]:.4f}..{zz[i,1]:.4f}: outside {q[i]:.4f} at tau {wh[i]:.3f}, log F2 width {wd[i]:.2g}; edge zone {e0[i]:.4f}, R' first cell {ed[0][1][i]:.3f}",'' if not FLIP else f"control edge {ed[1][0][i]:.3f} R' {ed[1][1][i]:.3f}")
    print(f"zR {a}..{b} slices {S} cells {S*(nc+max(16,nc//3))} K {kk.max():.6f}..{kk.min():.6f}: c* >= {np.floor(best.min()*1e4-.5)/1e4:.4f} (outside eta=.15 zone {q.min():.4f}, edge zone {e0.min():.4f}) {T.ends(k,a,b)} {time.time()-t:.0f}s",'OK c*>-1' if np.all(best>-1) else 'OPEN',flush=True)
