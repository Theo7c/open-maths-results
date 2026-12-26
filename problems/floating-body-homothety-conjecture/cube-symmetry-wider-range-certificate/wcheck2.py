"""Same certificate as wcheck.py: cells, tables and the exact test verify() are imported unchanged. Only the untrusted search for w
differs (warm starts from the parent cell and the previous lambda-cell).  python wcheck2.py nY sub nU levels iters DEN a:b ..."""
import sys,time;from wcheck import *
def search(s,w0,iters,tmax,marg=7e-3,shift=.02):
    f=np.float32;A=(s.A/SA).astype(f);n=s.K.shape[2];act=np.arange(n);w=w0.astype(f)/SW;out=w.copy();t0=time.time()
    K=np.array([s.K[j]*f(s.Rl[j]/SR/48) for j in range(J)]);N=s.need;CC=np.array([c/48/SA/SR for c in s.C],f)
    for k in range(iters):
        Q=A@w;cum=0;m=np.full(w.shape,-np.inf,f)
        for j in range(J):cum=cum+s.Tf[j]@w-K[j]*Q;m=np.where(N[j],np.maximum(m,cum/CC[j]),m)
        d=m-w;wm=Q/f(4*np.pi);ok=d.max(0)/wm<-marg;out[:,act]=w/wm
        w=w+np.maximum(d+f(shift)*wm,0);w/=(A@w)/f(4*np.pi)
        if ok.any():q=~ok;act=act[q];w=w[:,q];K=K[:,:,q];N=N[:,:,q]
        if len(act)==0 or time.time()-t0>tmax:break
    return np.clip(np.rint(out*SW),1,WMAX).astype(np.int64)
if __name__=="__main__":
    nY,sub,nU,lev,it,DEN=map(int,sys.argv[1:7]);t0=time.time();s=Mesh(nY,sub);allok=True;top=None
    print('Y %d Z %d radii %.4f %.4f'%(s.n,len(s.Z),s.eY.max()/2**30,s.eZ.max()/2**30),'%.0fs'%(time.time()-t0),flush=True)
    for ab in sys.argv[7:]:
        a,b=(Fr(int(x),DEN) for x in ab.split(':'));s.lam(a,b);cells=grid(nU);h=[];slack=9.
        w=np.full((s.n,len(cells)),SW) if top is None else top
        for L in range(lev):
            s.dirs(cells);w=search(s,w,it,60);ok,sl=verify(s,w);h.append('%d/%d'%(ok.sum(),len(cells)))
            if L==0:top=w
            if ok.any():slack=min(slack,sl[ok].min())
            cells=[c for c,o in zip(cells,ok) if not o];w=w[:,~ok]
            if not cells:break
            cells=[k for c in cells for k in split(c)];w=np.repeat(w,4,axis=1)
        good=not cells;allok&=good
        print('lambda in [%s/%d,%s/%d]'%(ab.split(':')[0],DEN,ab.split(':')[1],DEN),'PROVED' if good else 'OPEN','accepted per level',*h,'least slack %.6f'%slack,'worst open %.4f'%(0 if good else sl.min()),'%.0fs'%(time.time()-t0),flush=True)
    print('ALL PROVED' if allok else 'NOT ALL PROVED')
