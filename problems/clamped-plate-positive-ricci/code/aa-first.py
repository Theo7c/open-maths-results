"""Job AA: at the hemisphere the root K followed by aa-box.py is the first zero of the clamped determinant ch(.,1) (as t-check.py first, for n=AAN)."""
import importlib,sys; sys.dont_write_bytecode=True; b=importlib.import_module('aa-box'); np,I=b.np,b.I; n=b.n
k=b.Kroots(np.array([1.]),b.Kguess(1.))[0]; a0=.02*n; P=b.Par(I(np.array([0.]),np.array([a0])),I(np.array([1.]))); s=np.sign(P.chK.a[0]); assert s*P.chK.a[0]>0 and s*P.chK.b[0]>0
top=.985*k[1]; m=int(1000*n); g=np.concatenate([np.linspace(a0,top,m+1),np.linspace(top,k[1],101)[1:]]); lo,hi=g[:-1],g[1:]; one=I(np.ones(len(lo))); P=b.Par(I(lo,hi),one); Pm=b.Par(I((lo+hi)/2),one).ch; r=b.up(P.chK.mag()*b.up(hi-lo))
ok=np.where(s>0,Pm.a-r>0,Pm.b+r<0); mono=(P.chK.a*s<0)&(P.chK.b*s<0); f=np.flatnonzero(~ok)[0]; print('n',n,'K1 in',k,': no zero on (0,%.4f) by %d boxes; ch strictly monotone from there to K1:'%(lo[f],f+1),bool(np.all(mono[f:])))
