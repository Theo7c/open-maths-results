"""Range certificate. Usage: p-run.py rho_start rho_end first_width seconds log. rho=pi-R decreases. Each accepted box [rho*(1-w), rho] is written to the log (decimal strings).
Order per box: two-cap share (p-cap), explicit bounds (p-rad), closing conditions re-verified in interval arithmetic (p-close)."""
import sys,importlib,time; sys.dont_write_bytecode=True; from mpmath import mpf,mp
B=importlib.import_module('p-ball'); P=importlib.import_module('p-cap'); RR=importlib.import_module('p-rad'); C=importlib.import_module('p-close')
def box(r1,r0):                   # rho in [r0,r1], decimal strings
    X=RR.Rad(mp.pi-mpf(r1),mp.pi-mpf(r0)); s,n,w=P.run(X.Ra,X.Rb,X.Kb[0],X.Ka[1]); d=X.close_data(s); ok,m,nc,wh=C.close(d); return ok,m,nc,mp.nstr(s,4),d
def main(a,e,w,T,log):
    t0=time.time(); r=mpf(a); f=open(log,'a')
    while r>mpf(e) and time.time()-t0<T:
        r0=max(mpf(mp.nstr(r*(1-mpf(w)),9)),mpf(e)); t=time.time()
        try: ok,m,nc,s,d=box(mp.nstr(r,12),mp.nstr(r0,12)); why=''
        except AssertionError as x: ok,m,nc,s,why=False,0,0,'-',str(x)[:60]
        if ok:
            f.write(f"OK {mp.nstr(r,12)} {mp.nstr(r0,12)} share {s} margin {m:.4g} kcells {nc} t {time.time()-t:.1f}\n"); r=r0; w=min(w*1.25,.07) if m>1.5 else w
        else: f.write(f"# split {mp.nstr(r,12)} w {w:.4g} m {m:.3g} {why}\n"); w/=2; assert w>1e-6,"stuck"
        f.flush()
    f.write(f"END {mp.nstr(r,12)}\n"); f.close()
if __name__=="__main__": main(sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]),sys.argv[5])
