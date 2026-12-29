"""Checked np.exp and np.log. `import elem` BEFORE the certificate; every later call of np.exp / np.log is tested at its own arguments, a failure raises.
Nothing is assumed about the library's exp/log: the reference ref(x) uses only IEEE +,-,*, rint and ldexp.
Claim (by hand). u=2^-53, |x|<=700, k=rint(x/ln2), |k|<=1010. L1 has 21 trailing zero bits, so k*L1 is exact for |k|<2^21; x-k*L1 is exact (k=0 trivial; else x and k L1 are within a factor 2 of each other, or
|k|=1 and the difference is still on the grid of x or L1 with fewer than 53 bits). L1+L2=ln2 to 2^-85 relative to 1, so k(L1+L2) is off by <1e-22. r=(x-kL1)-kL2 has |r|<=.3466+1e-13, error <=u(|r|+2|k|L2)<=.36u.
Taylor to degree 14: remainder <=.347^15/15!*1.03<1.1e-19. Horner with |r|<.35 and coefficients rounded once: error <=u*sum_j (2j+2) .35^j/j! <= u*(2+.7)*e^.35 < 3.9u. Value >=e^-.3467>.707.
Relative error of ref: <=(3.9/.707+.36*1.01+small)u < 6u < 7e-16. ldexp is exact (result normal for |x|<=700).
exp accepted if |np.exp(x)-ref|<=4e-15 ref: true relative error < 5e-15.
log: y accepted if |ref(y)/x-1|<=4e-15+3e-16|y|: |y-log x| < 5e-15+3.1e-16|y| < 1e-14(1+|y|).
All checks are asserts: never run with python -O. Non-finite arguments: only the exact limits are let through; 700<|x|<inf raises."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import numpy as np
_e,_l=np.exp,np.log;L1=6.93147180369123816490e-01;L2=1.90821492927058770002e-10;N={'exp':0,'log':0,'worst exp':0.,'worst log':0.}
C=[1.]
for _k in range(1,15):C.append(C[-1]*_k)                             # factorials, exact below 2^53
C=[1/c for c in C]
def ref(x):
    k=np.rint(x*1.4426950408889634);r=(x-k*L1)-k*L2;assert np.all(np.abs(r)<.35);s=np.full(np.shape(x),C[14])
    for c in C[13::-1]:s=s*r+c
    return np.ldexp(s,k.astype(int))
def exp(x,*a,**kw):
    assert not a and not kw;y=_e(x);X=np.asarray(x,float).ravel();Y=np.asarray(y,float).ravel();f=np.isfinite(X)
    assert np.all(np.isnan(Y[np.isnan(X)])) and np.all(Y[X==np.inf]==np.inf) and np.all(Y[X==-np.inf]==0);X,Y=X[f],Y[f]
    if X.size:
        assert np.all(np.abs(X)<=700),'exp argument out of the checked range';R=ref(X);w=float(np.max(np.abs(Y-R)/R));assert w<=4e-15,w;N['exp']+=X.size;N['worst exp']=max(N['worst exp'],w)
    return y
def log(x,*a,**kw):
    assert not a and not kw;y=_l(x);X=np.asarray(x,float).ravel();Y=np.asarray(y,float).ravel();f=(X>0)&(X<np.inf)
    assert np.all(~np.isfinite(Y[~f]));X,Y=X[f],Y[f]                 # x<=0, inf, nan: never a finite value
    if X.size:
        assert np.all(np.abs(Y)<=700),'log out of the checked range';w=np.abs(ref(Y)/X-1)/(4e-15+3e-16*np.abs(Y));w=float(w.max());assert w<=1,w;N['log']+=X.size;N['worst log']=max(N['worst log'],w)
    return y
np.exp,np.log=exp,log
