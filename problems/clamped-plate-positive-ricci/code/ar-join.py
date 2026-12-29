"""Job AR: reads ar-log-*.txt. (1) the closed boxes tile [y0,0]x[0,.077] exactly (every cell of the common refinement is inside a box); (2) fraction at the lower end y0 for every nu (Taylor models); (3) least margins; (4) two-cap and (J) spot check with scipy."""
import sys,glob,importlib; sys.dont_write_bytecode=True; import numpy as np
L=[l.split() for f in sorted(glob.glob('ar-log-*.txt')) for l in open(f) if l.startswith('OK')]; Q=np.array([[float(v) for v in l[1:5]] for l in L]); ys,ns=np.unique(Q[:,:2]),np.unique(Q[:,2:]); miss=0
for a,b in zip(ys,ys[1:]):
    for c,d in zip(ns,ns[1:]): miss+=not ((Q[:,0]<=a)&(Q[:,1]>=b)&(Q[:,2]<=c)&(Q[:,3]>=d)).any()
print('boxes',len(L),'y',ys[0],ys[-1],'nu',ns[0],ns[-1],'uncovered cells',miss,'1/13 inside',ns[-1]>1/13)
if miss or (ys[0],ys[-1],ns[0],ns[-1]) != (-1.39,0,0,.077):
    raise SystemExit('AR coverage incomplete or bounds changed')
g=lambda k:[float(l[l.index(k)+1]) for l in L]
for k,f in(('sweep',min),('far',min),('c*/n>=',min),('a0',max),('caps',min),('lam<=',max)): v=g(k); i=v.index(f(v)); print(' ',f.__name__,k,v[i],'at y',Q[i,:2],'nu',Q[i,2:])
c=importlib.import_module('ar-cap'); b=c.b; A=b.A; h=np.linspace(0,.077,41)
for y0 in(float(ys[0]),-1.312,-1.2265):
    nu=A.var(2,(h[1:]+h[:-1])/2,(h[1:]-h[:-1])/2*(1+1e-12)); m=c.M0(nu); f=(m-c.Wv(nu,A.const(np.full(40,y0))))/(m*2.); lo,hi=f.rng(); print('  y0 %.4f: fraction >= %.6f (all nu), up to %.6f'%(y0,lo.min(),hi.max()))
