"""Job AG: T(R) as in aa-box.py, with a sharper sweep (roundAG-notes.md section 2). aa-box.py is not edited: slices() is taken from its source and the substitutions SUB are made, each required to occur exactly once.
usage: AAN=12 AAT=<zR,t*/zR pairs> [AGNM=128 AGPH=.02] ag-box.py zRlo zRhi slices [levels] [drop]
AGNM: starting cells on [0,t*];  AGPH: largest |phi| dz of a cell;  levels: how often an open slice may be halved (default 3)."""
import sys,os,time,importlib,inspect; sys.dont_write_bytecode=True; T=importlib.import_module('aa-box'); np,I,dn,up=T.np,T.I,T.dn,T.up
def integ(X,Xm,rad,a,b):                                    # encloses int_a^b phi dtau for each zR of the slice: h phi(m) +- (h^2/8) width(phi_tau) (m is within rounding of the midpoint: radii rad)
    h=I(dn(b-a),up(b-a)); r=up(X.d[1].mag()*rad[1]); mid=I(dn(Xm.v.a-r),up(Xm.v.b+r)); q=up(up(rad[0]*rad[0])*up(X.d[0].b-X.d[0].a))*.5*(1+1e-14); e=up(X.d[0].mag()*up(1e-15*(1+b))*up(b-a)); v=mid*h
    lo,hi=dn(dn(v.a-q)-e),up(up(v.b+q)+e); return np.where(np.isnan(lo),-np.inf,lo),np.where(np.isnan(hi),np.inf,hi)
SUB=[("(w[4]>.6*w[5])&(w[3]-w[2]<.1*w[4])&((w[1]-w[0])*(b-a)<np.where(z0[ix]<ZT,.02,.002))","(w[4]>T1*w[5])&(w[3]-w[2]<T2*w[4])&((w[1]-w[0])*(b-a)<.02)&(np.maximum(abs(w[0]),abs(w[1]))*(b-a)*z1[ix]<PH); w+=list(integ(G['phi'],Gm['phi'],rad,a,b))"),
 ("g=tf[:,None]*u(32)","g=tf[:,None]*u(NM)"),
 ("lo=np.concatenate([[0],np.cumsum(-w.b)])-er; hi=np.concatenate([[0],np.cumsum(-w.a)])+er;","w2=I(c[8],c[9])*I(z0[i],z1[i]); w2=I(np.fmax(w.a,w2.a),np.fmin(w.b,w2.b)); assert np.all(w2.a<=w2.b); lo=np.concatenate([[0],np.cumsum(-w2.b)])-er; hi=np.concatenate([[0],np.cumsum(-w2.a)])+er;"),
 ("al=np.concatenate([np.array(x) for x in cells],1)","al=np.concatenate([np.array(x) for x in cells],1); assert len(al)==11")]
src=inspect.getsource(T.slices)
for x,y in SUB: assert src.count(x)==1,x; src=src.replace(x,y)
T.integ=integ; T.NM=int(os.environ.get('AGNM','32')); T.PH=float(os.environ.get('AGPH','.2')); T.T1=float(os.environ.get('AGT1','.6')); T.T2=float(os.environ.get('AGT2','.1')); exec(src,T.__dict__); slices=T.slices
if __name__=='__main__':
    a,b,S=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); L=int(sys.argv[4]) if len(sys.argv)>4 else 3; drop=sys.argv[5] if len(sys.argv)>5 else None; t=time.time(); g=np.linspace(a,b,S+1); K0=T.Kguess(a); zz=np.stack([g[:-1],g[1:]],1); ev=cnt=0; mg=np.inf; Ks=[]; mem={}
    for lev in range(L+1):
        pts=np.unique(np.concatenate([zz.ravel(),zz.mean(1)])); k=T.follow(mem,pts,K0); kk=np.array([[k[x] for x in r] for r in zz]); Ks+=[kk.min(),kk.max()]
        e_,why,m_=slices(zz,kk,np.array([k[x] for x in (zz[:,0]+zz[:,1])/2]),drop); ev+=e_; good=np.array([w is None for w in why]); cnt+=int(good.sum())
        if good.any(): mg=min(mg,float(np.min(m_[good])))
        bad=[(float(zz[i,0]),float(zz[i,1]),why[i]) for i in np.flatnonzero(~good)]; zz=zz[~good]
        if not len(zz): break
        if lev<L: c=zz.mean(1); zz=np.concatenate([np.stack([zz[:,0],c],1),np.stack([c,zz[:,1]],1)])
    print(f"n {T.n} zR {a}..{b} closed slices {cnt} K {max(Ks):.6f}..{min(Ks):.6f} {T.ends(mem,a,b)} cells evaluated {ev} open {len(bad)} sweep margin {mg:.3g} {time.time()-t:.0f}s",'COMPLETE' if not bad else bad[:2],flush=True)
