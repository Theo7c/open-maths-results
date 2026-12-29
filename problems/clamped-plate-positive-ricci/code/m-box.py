"""Job M (from Job D's d-box2.py): interval branch and bound for the static lemma (roundD-notes.md): mean-value form, outward rounding.
Assumed of a state: X>=0, lt>=0, g>0, sw<=1, 2a>=beta, R1>=r0 sin t, R1<=hi1, R2<=hi2 (d-bounds.py).  Goal: G2>0.
Variables U=1/K, y=K(1-cos t), xi, p1, p2.  Chart A (y<=2): p_i=gamma_i/K.  Chart B (y>=2): p1=1-r0 sin t/R1, p2=R2/(rho0 sin t).
usage: m-box.py nlo nhi chart Ulo Uhi ylo yhi seconds [xi0 xi1]    (Uhi is cut at 1/sqrt(2n(n+1)))"""
import sys,time,importlib; sys.dont_write_bytecode=True
import numpy as np
bx=importlib.import_module('m-ivl'); I,J=bx.I,bx.J; np.seterr(all='ignore')
class D:                                                    # interval value with 5 interval partial derivatives (None = 0)
    __slots__=('v','d')
    def __init__(s,v,d=None): s.v=J(v); s.d=d or [None]*5
    def __add__(s,o):
        if not isinstance(o,D): return D(s.v+o,s.d)
        return D(s.v+o.v,[q if p is None else p if q is None else p+q for p,q in zip(s.d,o.d)])
    __radd__=__add__
    def __neg__(s): return D(-s.v,[None if p is None else -p for p in s.d])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def sc(s,k): return [None if p is None else p*k for p in s.d]
    def __mul__(s,o):
        if not isinstance(o,D): return D(s.v*o,s.sc(J(o)))
        return D(s.v*o.v,[q if p is None else p if q is None else p+q for p,q in zip(s.sc(o.v),o.sc(s.v))])
    __rmul__=__mul__
    def sq(s): return D(s.v.sq(),s.sc(s.v*2))
    def inv(s): r=s.v.inv(); return D(r,s.sc(-(r.sq())))
    def __truediv__(s,o): return s*o.inv() if isinstance(o,D) else D(s.v/o,s.sc(1/J(o)))
def forms(P,n,ch):
    """returns dict of quantities; every one is a smooth function of the box variables"""
    U,y,xi,p1,p2=P; m=n+2; x=y*U; C=1-x; tx=2-x; sg=y*tx; nU=U*n; r0=(1-nU)/m; q0=(1+nU)/m; a_,b_=1+xi,1-xi; F={}
    Bq=tx+(1+x)*m
    for i,(r,p) in enumerate(((r0,p1),(-q0,p2))):
        g0=(U*m+r*2)/(n+4); Cq=tx*r+U*m
        if ch=='A': F['b%da'%i]=p-g0; F['b%db'%i]=Bq*p-y*p.sq()*m-Cq
        elif i==0: F['b0a']=p-g0*y; F['b0b']=Bq*p-p.sq()*m-Cq*y
        else: q=p-1; F['b1a']=q-g0*y*p; F['b1b']=Bq*p*q-q.sq()*m-Cq*y*p.sq()
    if ch=='A':
        d1,d2=1-p1*y,1-p2*y; r1,r2=r0/d1,q0/d2
        A1=r0*(tx*r0+(U-p1)*d1*m)/d1.sq()/tx; A2=q0*((U-p2)*d2*m-tx*q0)/d2.sq()/tx
        lw=(a_*A1+b_*A2-a_*b_*(r1.sq()-r2.sq())*.5)*.5; F['dom']=imn(d1,d2)
    else:
        r1=r0/(1-p1); r2=q0*p2; F['dom']=1-p1
        F['nN1']=sg*(r0*a_-r2*b_*(1-p1))-C*(1-p1)*(J(n)*2)                    # -(2(1-p1)) N0, no pole at p1=1
    wo=(r1*a_+r2*b_)*.5; Xh=(r1*a_-r2*b_)*.5
    if ch=='B': lw=((1-nU*xi)+wo*(sg*Xh-C*m))/sg
    lh=lw/wo; N0=C*n-sg*Xh; q=xi.sq(); ap=1-nU*xi
    F['nX']=-Xh; F['nlt']=-lw; F['ng']=N0*(U*q+sg*wo.sq())-q*(sg*wo+C*xi); F['np']=q*ap-wo*N0*2; F['nN']=-N0
    # Gam = xi^4/(sigma s^4)... : n w G2 = sigma*Gam/(xi^4 s^4), sigma=sg=s^2 K (roundM-notes.md, section 2; checked in m-sym.py)
    nn=D(n)
    k1=1+xi*U-C*wo*2; Ee=(1-q)*(r1+r2)*.5; H=C*Xh-U*(nn+1); T0=C*(nn-q)-sg*xi*Ee
    Y1=wo*(N0-q*C); Z1=wo*N0*(1-q)-q*wo*C+q*xi*H; l1=sg*wo*xi+N0+q*C
    F['Gam']=xi*k1*l1*T0+sg*(nn*(Y1*2*(xi*H-wo*N0)+k1*(Y1*2-Z1))-q*k1*(Z1+q*k1*2-Y1*2)-nn*U*xi*l1*Ee)
    # same quantity over xi^2 with N0=xi^2*A, concave in A: value at A=num/den times den^2
    def g2(num,den):
        cd=C*den; Y=wo*(num-cd); Z=wo*(num*(1-q)-cd)+xi*H*den; L=sg*wo*den+xi*(num+cd); k=k1*den
        return L*den*(k1*T0-nn*U*sg*Ee)+sg*(nn*((Y*2-k)*Z+Y*2*(k-Y))-q*k1*den*(Z+k*2-Y*2))
    F['Glo']=g2(ap,wo*2); F['Ghi']=g2(sg*wo+C*xi,U*q+sg*wo.sq()); F['nM']=wo*N0-q; F['Ghm']=g2(D(I(np.ones_like(wo.v.a))),wo); F['wo']=wo
    return F
def imn(p,q): return p if p is q else D(I(np.minimum(p.v.a,q.v.a),np.minimum(p.v.b,q.v.b)))     # value only
SING=('nX','nlt','ng','np','nN','nM','Gam'); PAIR=(('b0a','b0b'),('b1a','b1b'),('Glo','Ghi'),('Glo','Ghm'))
def test(B,n,ch):
    lo,hi=B[:,:,0],B[:,:,1]; N=len(B); one=I(np.ones(N)); mid=(lo+hi)/2; rad=np.maximum(bx.up(hi-mid),bx.up(mid-lo))
    V=[D(I(lo[:,i],hi[:,i]),[one if j==i else None for j in range(5)]) for i in range(5)]
    F=forms(V,n,ch); G=forms([D(I(mid[:,i])) for i in range(5)],n,ch); L={}; W={}
    smooth=(F['dom'].v.a>0)&(F['wo'].v.a>0)
    for k in F:
        if k in('dom','wo'): continue
        free=k in('nN1','b0a','b0b','b1a','b1b')
        e=np.stack([np.zeros(N) if p is None else bx.up(np.maximum(abs(p.a),abs(p.b))*rad[:,i]) for i,p in enumerate(F[k].d)],1); e=np.where(np.isnan(e),np.inf,e)
        t=np.zeros(N)
        for i in range(5): t=bx.up(t+e[:,i])
        c=bx.dn(G[k].v.a-t); L[k]=np.where(smooth|free,np.fmax(F[k].v.a,np.where(np.isnan(c),-np.inf,c)),-np.inf); W[k]=(G[k].v.a,e,t)
    ok=np.zeros(N,bool); best=np.full(N,-np.inf); dim=np.zeros(N,int)
    for t in [(k,) for k in SING+('nN1',) if k in F]+list(PAIR):
        ok|=np.all([L[k]>0 for k in t],axis=0)
        sc=[np.where(W[k][2]>0,W[k][0]/W[k][2],-np.inf) for k in t]; j=np.argmin(sc,axis=0); s=np.min(sc,axis=0); s=np.where(np.isnan(s),-np.inf,s)
        dm=np.stack([np.argmax(W[k][1],axis=1) for k in t],1)[np.arange(N),j]; u=(s>best)&(s>0); best=np.where(u,s,best); dim=np.where(u,dm,dim)
    wd=(hi-lo)/W0; fb=np.argmax(wd,axis=1); bad=~np.isfinite(best)|~smooth|(wd[np.arange(N),dim]<wd.max(1)/64); return ok|(bx.dn(lo[:,0]*lo[:,1])>=1),np.where(bad,fb,dim)
W0=None
def box0(nlo,nhi,ch,U0,U1,y0,y1):
    m=nlo+2; U1=min(U1,float(1/np.sqrt(2*nlo*(nlo+1))*(1+1e-15)))
    if ch=='A':
        k=1.3*(2/m+m*U1)/(m+1); g2=max(1.05*(m*U1)/(nlo+4),.01/m)
        for h,c0 in ((k,2*(1-nlo*U1)/m+m*U1),(g2,m*U1-(1+nlo*U1)/m)): assert nlo==nhi and m*y1*h*h-(m+2)*h+c0<0,'gamma range not justified for this y'
        return [[U0,U1],[y0,y1],[0,1],[0,k],[-1.05*2*(1+nhi*U1)/m/(m+1.),g2]]   # ranges argued in roundD-notes.md
    return [[U0,U1],[y0,y1],[0,1],[0,1],[0,max(2.4,1.2*(nhi+2)/np.sqrt(1/U1+nlo))]]
def run(a,lim,X,cap=10**9):
    global W0
    n=I(a[0],a[1]); b0=np.array(box0(*a),float); b0[2]=X; W0=b0[:,1]-b0[:,0]; W0=np.where(W0>0,W0,1); tot=np.prod(W0); st=[b0[None]]; vol=0.;lv=ev=0; t0=time.time(); mn=1.
    while st and time.time()-t0<lim and ev<cap:
        B=st.pop()
        if len(B)>8000: st.append(B[8000:]); B=B[:8000]
        elif len(B)<4000 and st and len(st[-1])<4000: B=np.concatenate([B,st.pop()])
        ok,k=test(B,n,a[2]); ev+=len(B); w=B[:,:,1]-B[:,:,0]; p=np.prod(w,axis=1); vol+=p[ok].sum(); lv+=int(ok.sum())
        if ok.any(): mn=min(mn,(p[ok]/tot).min())
        B=B[~ok]; k=k[~ok]
        if len(B): i=np.arange(len(B)); md=(B[i,k,0]+B[i,k,1])/2; L=B.copy(); L[i,k,1]=md; R=B.copy(); R[i,k,0]=md; st.append(np.concatenate([L,R]))
    left=sum(map(len,st)); print(*a,'xi',*X,f": verified {vol/tot:.6f} leaves {lv} evaluated {ev} open {left} smallest leaf 2^{np.log2(mn):.0f} {time.time()-t0:.0f}s",'COMPLETE' if not left else '')
    if left: b=np.concatenate(st); p=np.prod((b[:,:,1]-b[:,:,0])/W0,axis=1); print('  tiny open',np.round(b[np.argmin(p)],5).tolist())
if __name__=='__main__':
    z=sys.argv; run((float(z[1]),float(z[2]),z[3],float(z[4]),float(z[5]),float(z[6]),float(z[7])),float(z[8]),(float(z[9]),float(z[10])) if len(z)>9 else (0.,1.))
