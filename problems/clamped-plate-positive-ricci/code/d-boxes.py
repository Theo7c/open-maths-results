"""Job D: outward-rounded interval branch and bound for the static lemma: g>0, 2a>=beta, lt>0, X>=0, a>=c and the bounds of
d-bounds.py on R1,R2 imply M0>0.  Fixed n or an interval of n.  Desingularised variables (roundD-notes.md):
 U=1/K, x=1-cos t=y*U, xi, f1, f2 (position of gamma_i between its two bounds); r=R/sin t, scaled by K.
usage: d-boxes.py nlo nhi Y seconds [Ulo Uhi]  -> verified volume fraction, leaves, open boxes."""
import sys,time; sys.dont_write_bytecode=True
import numpy as np
np.seterr(all='ignore'); E=2.0**-52; TI=1e-300
dn=lambda a:np.where(np.isfinite(a),a-np.abs(a)*E-TI,np.where(a==np.inf,1.7e308,-np.inf)); up=lambda a:np.where(np.isfinite(a),a+np.abs(a)*E+TI,np.where(a==-np.inf,-1.7e308,np.inf))
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=np.asarray(a,float); s.b=s.a if b is None else np.asarray(b,float)
    def __add__(s,o): o=J(o); return I(dn(s.a+o.a),up(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-J(o))
    def __rsub__(s,o): return J(o)-s
    def __mul__(s,o):
        o=J(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; w=np.isnan(s.a)|np.isnan(s.b)|np.isnan(o.a)|np.isnan(o.b); p=[np.where(np.isnan(v),0,v) for v in p]     # 0*inf=0, but a nan operand gives the whole line (R52)
        return I(np.where(w,-np.inf,dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3])))),np.where(w,np.inf,up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3])))))
    __rmul__=__mul__
    def inv(s): z=(s.a<=0)&(s.b>=0); return I(np.where(z,np.where(s.a==0,dn(1/s.b),-np.inf),dn(1/s.b)),np.where(z,np.where(s.b==0,up(1/s.a),np.inf),up(1/s.a)))
    def __truediv__(s,o): return s*J(o).inv()
    def __rtruediv__(s,o): return J(o)*s.inv()
    def sq(s): m=np.where((s.a<=0)&(s.b>=0),0,np.minimum(abs(s.a),abs(s.b))); M=np.maximum(abs(s.a),abs(s.b)); return I(np.maximum(dn(m*m),0),up(M*M))
    def sqrt(s): return I(np.maximum(dn(np.sqrt(np.maximum(s.a,0))),0),up(np.sqrt(np.maximum(s.b,0))))
def J(o): return o if isinstance(o,I) else I(o)
def meet(p,q): return I(np.maximum(p.a,q.a),np.minimum(p.b,q.b))
def imin(p,q): return I(np.minimum(p.a,q.a),np.minimum(p.b,q.b))
def imax(p,q): return I(np.maximum(p.a,q.a),np.maximum(p.b,q.b))
def test(B,n):
    """True where the box is proved: infeasible, or M0>0. Everything below is scaled: r=K*rh, X_=K*Xh, w_=K*wo/xi, lam=K*lh, V=K/xi."""
    U,y,xi,f1,f2=[I(B[:,i,0],B[:,i,1]) for i in range(5)]
    x=meet(y*U,I(0*U.a,0*U.a+1)); out=(dn(y.a*U.a)>=1); C=1-x; tx=2-x; sg=y*tx                 # sg = s^2 K = K x (2-x)
    m=n+2; r0=(1-n*U)/m; q0=(1+n*U)/m                                                        # r0/K, rho0/K
    def gam(r):                                                                              # gamma/K between g0 and smaller root; r signed
        g0=(m*U+2*r)/(n+4); Bq=tx+m*(1+x); Cq=tx*r+m*U                                       # A g^2 - B g + C with g=K*gh: (m y) gh^2 - Bq gh + Cq=0
        ds=Bq.sq()-4*(m*y)*Cq; no=ds.a<0; rt=2*Cq/(Bq+ds.sqrt()); big=1/y
        rt=I(rt.a,np.where(no,np.maximum(big.b,rt.b),rt.b)); return imin(g0,rt),imin(imax(g0,rt),big)
    l1,h1=gam(r0); l2,h2=gam(-q0)
    g1=l1+(h1-l1)*f1; g2=l2+(h2-l2)*f2
    g1=meet(g1,I(np.minimum(l1.a,h1.a),np.maximum(l1.b,h1.b))); g2=meet(g2,I(np.minimum(l2.a,h2.a),np.maximum(l2.b,h2.b)))
    d1=1-g1*y; d1=I(np.maximum(d1.a,0),d1.b); d2=1-g2*y; d2=I(np.maximum(d2.a,0),d2.b)
    r1=r0/d1; r2=q0/d2
    A1=r0*(tx*r0+m*(U-g1)*d1)/d1.sq()/tx; A2=q0*(m*(U-g2)*d2-tx*q0)/d2.sq()/tx               # alpha_i/(s^2 K^2)
    a_,b_=1+xi,1-xi
    wo=(r1*a_+r2*b_)*.5; Xh=(r1*a_-r2*b_)*.5; bad=out|(Xh.b<0); Xh=I(np.maximum(Xh.a,0),Xh.b)
    lw=(a_*A1+b_*A2-a_*b_*(r1.sq()-r2.sq())*.5)*.5; bad|=lw.b<0; lw=I(np.maximum(lw.a,0),lw.b); lh=lw/wo
    at=(n*C-sg*Xh)/xi.sq(); ap=(1-n*U*xi)/(2*wo); ag=(sg*wo+C*xi)/(U*xi.sq()+sg*wo.sq())      # a sin t: formula; lower from 2a>beta; upper from g>0
    A=I(np.maximum(np.maximum(at.a,ap.a),C.a),np.minimum(at.b,ag.b)); bad|=A.a>A.b
    tm=C*Xh*xi+sg*wo*lh+C*xi*lh-xi*U                                                         # xi*U*(T-1): coefficient of a
    rest=C.sq()*xi*(lh-Xh)-U*(sg*wo+C*xi)
    M=A*tm+rest
    # second form: w lt a >= , uses lh*wo=lw directly
    M2=A*(C*xi*(Xh+lh)+sg*lw-xi*U)+C.sq()*xi*(lh-Xh)-U*(sg*wo+C*xi)
    return bad|(M.a>0)|(M2.a>0)
def run(n,Y,lim,U0,U1,cap=4000000):
    st=[np.array([[[U0,U1],[0,Y],[0,1],[0,1],[0,1]]],float)]; W=np.array([U1-U0,Y,1,.6,.6]); vol=0.; leaves=0; ev=0; t0=time.time(); tot=(U1-U0)*Y; dep=0; hist={}
    while st and time.time()-t0<lim:
        B=st.pop(); 
        if len(B)>30000: st.append(B[30000:]); B=B[:30000]
        ok=test(B,n); ev+=len(B); w=B[:,:,1]-B[:,:,0]; vol+=(np.prod(w[ok],axis=1)).sum(); leaves+=ok.sum(); B=B[~ok]
        if not len(B): continue
        w=(B[:,:,1]-B[:,:,0])/W; k=np.argmax(w,axis=1); i=np.arange(len(B)); mid=(B[i,k,0]+B[i,k,1])/2; L=B.copy(); R=B; L[i,k,1]=mid; R=B.copy(); R[i,k,0]=mid; st.append(np.concatenate([L,R]))
    left=sum(len(b) for b in st); print(f"n={sys.argv[1]}..{sys.argv[2]} U=[{U0:.4g},{U1:.4g}] y<={Y}: verified {vol/tot:.6f} leaves {leaves} evaluated {ev} open {left} time {time.time()-t0:.0f}s {'COMPLETE' if not left else ''}")
    if st: b=st[-1]; j=np.argmin(np.prod(b[:,:,1]-b[:,:,0],axis=1)); print('  smallest open',np.round(b[j],5).tolist())
if __name__=='__main__':
    a,b=float(sys.argv[1]),float(sys.argv[2]); U1=float(1/np.sqrt(2*a*(a+1))*(1+1e-15)); v=[float(z) for z in sys.argv[5:7]] or [0,U1]
    run(I(a,b),float(sys.argv[3]),float(sys.argv[4]),v[0],min(v[1],U1))
