"""Check jets F against independent 50-digit det(T)/s^3 (killscan.build), and gradient/Hessian against mp differences."""
import sys; from ffun import *; import mpmath as mp, killscan as ks, time
rng=np.random.default_rng(5)
def ref(vs,a,b):
    al,q,s,bs,K,W=ks.build(vs,a,b); return mp.det(K-s*W-(1-s*q)*ks.E4)/s**3
hp=mp.pi/2
def P(ch,x):
    p,q,r=map(mp.mpf,x)
    if ch=='I': vs=mp.sin(r)**2/2; return vs,p,q*mp.asin(mp.sqrt(vs))
    if ch=='IIA': vs=mp.sin(r)**2/2; return vs,p,hp-q*(hp-mp.asin(mp.sqrt(vs)))
    if ch=='IIB': vs=mp.sin(r)**2/2; b=hp-q; return vs,mp.asin(p*vs/mp.sin(b)**2)/2,b
    vs=(q*mp.sin(r))**2; return vs,(p if ch=='IICa' else mp.asin(p*q*q)/2),r
R={'I':((0,.78),(.01,.99),(.02,1.57)),'IIA':((0,.78),(.01,.99),(.5,1.57)),'IIB':((0,3),(0.01,.85),(.02,.5)),'IICa':((0,.78),(.5,.99),(.02,.7)),'IICn':((0,3),(.05,.54),(.02,.7))}
fn={'I':chart_I,'IIA':chart_IIA,'IIB':chart_IIB,'IICa':chart_IICa,'IICn':chart_IICn}
if __name__!="__main__": R_run={}
else: R_run=R
for ch,rg in R_run.items():
    x=np.array([[rng.uniform(*u) for _ in range(6)] for u in rg]); bad=0; wid=0; gd=0; hd=0
    f1=fn[ch](*[var(x[i],x[i],i,4) for i in range(3)]).d; f2=fn[ch](*[var(x[i],x[i],i,6) for i in range(3)]).d
    for j in range(6):
        p=[mp.mpf(float(t)) for t in x[:,j]]; f=lambda *u: ref(*P(ch,u)); v=f(*p)
        bad+=not(f1.lo[0,j]<=v<=f1.hi[0,j]) or not(f2.lo[0,j]<=v<=f2.hi[0,j]); wid=max(wid,f1.hi[0,j]-f1.lo[0,j])
        e=mp.mpf(10)**-12
        def sh(i,d,k=None,dd=0):
            u=list(p); u[i]+=d
            if k is not None: u[k]+=dd
            return f(*u)
        for i in range(3): D=(sh(i,e)-sh(i,-e))/(2*e); gd=max(gd,abs(D-f1.lo[1+i,j])/(1+abs(D)))
        for c,(i,k) in {3:(0,0),4:(0,1),5:(1,1)}.items():
            D=(sh(i,e)-2*v+sh(i,-e))/e**2 if i==k else (sh(i,e,k,e)-sh(i,e,k,-e)-sh(i,-e,k,e)+sh(i,-e,k,-e))/(4*e*e)
            hd=max(hd,abs(D-f2.lo[c,j])/(1+abs(D)))
    print(ch,'points outside enclosure',bad,'max width',f'{wid:.1e}','grad rel err',mp.nstr(gd,3),'hess rel err',mp.nstr(hd,3))
if __name__=="__main__": N=4000; x=rng.uniform(.1,.7,(3,N)); t=time.time(); chart_I(*[var(x[i],x[i]+1e-3,i,4) for i in range(3)]); print('us/box order1',(time.time()-t)/N*1e6)
