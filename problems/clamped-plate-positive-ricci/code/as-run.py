"""Job AS: adaptive cover of nu in [N0,N1] x eps in [E0,E1] by boxes that pass as-lib.test. usage: as-run.py N0 N1 E0 E1 LOG [dlog0] [maxsec]
Every leaf passed is written to LOG (floats in repr); as-check.py v LOG.. verifies that the leaves tile the region exactly."""
import sys,time,importlib;sys.dont_write_bytecode=True
import numpy as np
S=importlib.import_module('as-lib')
NEED=1.0001
def run(N0,N1,E0,E1,log,dl=.12,maxsec=3000,nn=1,verbose=True):
    t0=time.time();T=np.unique(np.concatenate([[E0,E1],np.exp(np.linspace(np.log(E0),np.log(E1),max(int(np.log(E1/E0)/dl+1),1)+1))[1:-1]]))
    n=0;bad=0;f=open(log,'w');Nu=[N0+(N1-N0)*i/nn for i in range(nn)]+[N1]
    st=[(a,b,x,y,0) for a,b in list(zip(Nu,Nu[1:]))[::-1] for x,y in zip(T,T[1:])]
    while st:
        a,b,x,y,d=st.pop();n+=1
        if time.time()-t0>maxsec:print('TIME LIMIT, boxes left',len(st)+1);break
        z=S.Box(a,b,x,y,S.share(x,y));ok=S.test(z,need=NEED)>=1
        if ok:f.write('%r %r %r %r\n'%(float(a),float(b),float(x),float(y)));continue
        if d>=16:print('FAIL',a,b,x,y,flush=True);bad+=1;continue
        # split the direction in which I changes more: log I(eps) in eps against nu
        A,Z=z.lo,z.hi;ce=np.log(A.up(y)/A.up(x));cn=np.log(Z.up(x)/A.up(x))
        if cn>ce*1.0:m=(a+b)/2;st+=[(m,b,x,y,d+1),(a,m,x,y,d+1)]
        else:m=float(np.sqrt(x*y));st+=[(a,b,x,m,d+1),(a,b,m,y,d+1)]
    f.close();print('nu [%g,%g] eps [%g,%g]: boxes tried %d failed %d unfinished %d profiles %d time %.0f s'%(N0,N1,E0,E1,n,bad,len(st),len(S.Prof.mem),time.time()-t0),flush=True)
if __name__=='__main__':
    a=sys.argv;NEED=float(a[9]) if len(a)>9 else NEED;run(*[float(eval(x)) for x in a[1:5]],a[5],*(float(x) for x in a[6:8]),**({'nn':int(a[8])} if len(a)>8 else {}))
