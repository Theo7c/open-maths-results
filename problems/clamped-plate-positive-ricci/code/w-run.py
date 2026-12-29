"""Range certificate for general n. Usage: w-run.py n rho_start rho_end first_width seconds log. rho=pi-R decreases; box = R in [Ra,Rb], both exact doubles (repr in the log); the next box starts at Rb exactly."""
import sys,importlib,time; sys.dont_write_bytecode=True; import numpy as np; W=importlib.import_module('w-lib')
def main(n,a,e,w,T,log):
    W.set_n(n); t0=time.time(); f=open(log,'a'); R=float(a) if float(a)>2 else np.pi-float(a); E=np.pi-e
    while R<E and time.time()-t0<T:
        Rb=float(min(np.pi-(np.pi-R)*(1-w),E)); t=time.time(); m,s,d,why=0,0,None,''
        try: r,s,k,d,X=W.box(R,Rb); m=r[0]
        except AssertionError as x: why=str(x)[:70]
        if m>1:
            f.write(f"OK {R!r} {Rb!r} share {W.mp.nstr(s,4)} ratio {m:.4g} NN {d['NN']:.3g} c {d['clo']:.4g} {d['khi']:.4g} U1 {d['U1']:.4g} t {time.time()-t:.1f}\n"); R=Rb; w=min(w*1.3,.1) if m>1.3 else w
        else: f.write(f"# split {R!r} w {w:.4g} {why}\n"); w/=2; assert w>1e-6,"stuck"
        f.flush()
    f.write(f"END {R!r}\n"); f.close()
if __name__=="__main__": main(int(sys.argv[1]),sys.argv[2],float(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),sys.argv[6])
