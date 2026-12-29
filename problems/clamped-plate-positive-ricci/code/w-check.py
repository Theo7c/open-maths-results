"""Reads w-log<n>-*.txt: accepted boxes join exactly (same double) from the first R to pi-rho_end. Usage: w-check.py n R_start rho_end. It does not redo the boxes."""
import glob,sys,importlib; sys.dont_write_bytecode=True; import numpy as np; W=importlib.import_module('w-lib'); n=int(sys.argv[1]); W.set_n(n)
bx=sorted((float(t[1]),float(t[2]),float(t[6]),float(t[-1])) for f in glob.glob(f'w-log{n}-*.txt') for l in open(f) if l.startswith('OK') for t in [l.split()])
fr=lambda R:W.V(W.I(W.mpf(R)))/W.VT; cur=float(sys.argv[2]); use=[]
while cur<np.pi-float(sys.argv[3]):
    c=[b for b in bx if b[0]<=cur<b[1]]; assert c,("GAP at",cur,np.pi-cur); b=max(c,key=lambda b:b[1]); use.append(b); cur=b[1]
print("n",n,"boxes",len(use),"no gaps; min ratio",min(b[2] for b in use),"R",use[0][0],"to",cur,"(rho %.6g)"%(np.pi-cur),"fraction from",W.mp.nstr(W.hi(fr(use[0][0])),8),"to 1-",W.mp.nstr(1-W.lo(fr(cur)),4),"seconds",round(sum(b[3] for b in use)))
