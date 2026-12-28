"""Self-audit. A: symbolic identities. B: random boxes, independent 50-digit F must lie in the interval enclosure and above the centre-form bound.
C: Schur formula vs 50-digit det T. D: negative control (s scaled by 0.9 must NOT certify). E: patch-containment constants."""
import sys,sympy as sy,mpmath as mp,numpy as np,time
import test_ffun as tf
from bnb import *; import schur, ffun, plan_boxes as pb
t0=time.time()
al,ca,sa,cb,sb,x=sy.symbols('al ca sa cb sb x'); X=sy.Matrix([[0,1],[1,0]]);Z=sy.diag(1,-1);I=sy.eye(2);Y=sy.Matrix([[0,-sy.I],[sy.I,0]]);k=sy.kronecker_product
W=al*k(ca*X+sa*Z,I)+2*ca*cb*k(X,X)+2*ca*sb*k(X,Z)+2*sa*cb*k(Z,X)-2*sa*sb*k(Z,Z)
red=lambda M:M.applyfunc(lambda e:sy.expand(sy.expand(e).subs({ca**4:(1-sa**2)**2,ca**3:ca*(1-sa**2),ca**2:1-sa**2,cb**4:(1-sb**2)**2,cb**3:cb*(1-sb**2),cb**2:1-sb**2})))
W2=(4+al**2)*sy.eye(4)+4*al*cb*k(I,X)+4*al*(ca**2-sa**2)*sb*k(I,Z)+16*ca*sa*sb*cb*k(Y,Y)
print('A W^2 formula residual zero:',red(W*W-W2)==sy.zeros(4)); print('A YWY=-W:',sy.expand(k(Y,I)*W*k(Y,I)+W)==sy.zeros(4))
R2_=al**2*cb**2+al**2*(ca**2-sa**2)**2*sb**2+16*ca**2*sa**2*sb**2*cb**2; vs=(4-al**2)/8; v=sb**2; m=4*sa**2*(1-sa**2)
e=(4+al**2)**2-16*R2_-64*(m*(v-vs)**2+(1-m)*vs**2); e=sy.expand(sy.expand(e).subs(ca**4,(1-sa**2)**2).subs(ca**2,1-sa**2).subs(cb**2,1-sb**2)); print('A det(q-W) identity residual:',sy.simplify(e))
rng=np.random.default_rng(11)
for ch,rg in tf.R.items():
    N=60; w=10**rng.uniform(-4,-1,(3,N)); lo=np.array([[rng.uniform(*u) for _ in range(N)] for u in rg]); hi=np.minimum(lo+w,np.array([[u[1]] for u in rg])); f=CH[ch](*[var(lo[i],hi[i],i,4) for i in range(3)]).d; b,_=low(ch,lo,hi); bad=0
    for j in range(N):
        for _ in range(2):
            p=lo[:,j]+rng.uniform(size=3)*(hi[:,j]-lo[:,j]); vv=tf.ref(*tf.P(ch,p)); bad+=not(f.lo[0,j]<=vv<=f.hi[0,j] and b[j]<=vv)
    print('B',ch,'violations',bad,'of',2*N)
for w in('P2','P3'):
    worst=0
    for _ in range(25):
        r,p,g=rng.uniform(.02,.3),rng.uniform(0,np.pi/2),rng.uniform(1.2,1.57); o=schur.ent(w,*[Iv(np.array([t])) for t in(r,p,g)],r)
        a,d=mp.mpf(r)*mp.cos(mp.mpf(p)),mp.mpf(r)*mp.sin(mp.mpf(p)); vs_=mp.sin(mp.mpf(g))**2/2; b=d if w=='P3' else mp.pi/2-d
        A,q,s,bs,K,WW=tf.ks.build(vs_,a,b); TT=K-s*WW-(1-s*q)*tf.ks.E4
        if w=='P3': # ent() drops the nonnegative constant (1-S)/(4 sqrt2) from the -- diagonal; remove it here too
            S_=mp.sqrt((4-A*A)/(4+A*A)); u=mp.matrix([1,-1,-1,1])/2; TT=TT-(1-S_)/(4*mp.sqrt(2))*(u*u.T)
        T=mp.det(TT); mine=mp.mpf(r)**4*o[4].d.lo[0]/o[1].d.lo[0]; worst=max(worst,float(np.ravel(abs(mine/T-1))[0]))
    print('C',w,'Schur det vs 50-digit det T, worst rel err',mp.nstr(worst,5))
import inspect
src=inspect.getsource(ffun.core).replace("# 1/s ;","\n    S0=S0*.9; sig=sig/.9 #"); ns=ffun.__dict__; old=ns['core']; exec(src,ns)
print('D perturbed s*0.9:'); prove('IIB',[(0,.3),(0,.3),(0,.5)],low,T=3); prove('I',[(0,.785),(0,1),(1.2,1.5)],low,T=3); ns['core']=old
gb=[(float(p[0][1])*2/(np.sin(p[2][0])**2/2),p[1][1]*(np.pi/2-np.arcsin(np.sin(p[2][0])/2**.5))) for p in pb.P2a]; print('E IIB-patch containment (both <=0.3):',np.round(gb,4).tolist())
be=np.arcsin(np.sin(1.2)/2**.5); print('E Schur rectangles radius <=0.3: P2',np.hypot(.21,.17*(np.pi/2-be)),'P3',np.hypot(.21,.26*np.pi/4)); print('t=%.0f'%(time.time()-t0))
