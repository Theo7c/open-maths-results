"""Job AS: rigorous enclosure of the inputs of THE inequality (roundAN-notes.md) on a box nu in [n0,n1], eps in [e0,e1]. See roundAS-notes.md, section 1.
Rounding (rewritten after REVIEW-OUTSIDE-6; ../../RIGOUR-INVENTORY.md, items A1 to A9): node values of the profile come from Arb balls; every later number that enters a conclusion is an interval end from rig.py
(class Iv, directed by nextafter; sums by Lemma R2 there), sums with both signs included. Ordinary arithmetic is used only for free choices (trial function, rho, c, a, cell midpoints, Collatz-Wielandt test function), which are then exact doubles,
and in the phase sturm(), which has its own written proof (roundAS-notes.md, 4.3). The old factors 1+-1e-9 and the 1e-8 in eta are kept on top."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys;sys.dont_write_bytecode=True
import warnings;warnings.filterwarnings('ignore')
import elem, numpy as np      # elem: from here on every np.exp and np.log is checked at its own arguments (CHECK-1, fix 4)
from rig import I as Iv,dn,up,cat,fl
from scipy.special import ndtri,betaincinv
from flint import arb,ctx
ctx.prec=90;PAD=1e-9;Q=1.004;VM=1e-22;cs=np.cumsum
def pos(*x):
    """all numbers finite and > 0 (False for nan): the acceptance steps below go through this"""
    return all(np.isfinite(v) and v>0 for v in x)
P1=1+PAD;M1=1-PAD                                                  # extra room, on top of directed rounding
lo_=lambda x:float(x.a)
hi_=lambda x:float(x.b)
def ln(x):
    """enclosure of log on an interval x>0: np.log checked by elem to 1e-14(1+|y|)"""
    a,b=float(np.log(x.a)),float(np.log(x.b));return Iv(dn(a-2e-14*(1+abs(a))),up(b+2e-14*(1+abs(b))))
HP=np.pi/2;TOP=9.;UPA=1e-13
def atan_up(x):
    """>= arctan x up to rounding, 0<=x<=1: partial sum of the alternating series that ends with a positive term"""
    assert np.all((x>=0)&(x<=1));y=x*x;t=0.
    for k in range(20,-1,-1):t=(1. if k%2==0 else -1.)/(2*k+1)+y*t
    return x*t
def sincos2(th):
    """sin 2th and cos 2th for 0<=th<=9, + - * only; error below 1e-14"""
    x=2*th;k=np.rint(x/HP);y=x-k*HP;z=y*y;s=0.;c=0.
    for i in range(9,-1,-1):s=1.-z*s/((2*i+2)*(2*i+3));c=1.-z*c/((2*i+1)*(2*i+2))
    s=y*s;m=k%4;return np.choose(m.astype(int),[s,c,-s,-c]),np.choose(m.astype(int),[c,-s,-c,s])
def turn(th,g):
    """>= the angle th' in the same quadrant with tan th' = g tan th: th'-th=arctan u, u=(g-1) sin 2th/(2+(g-1)(1-cos 2th)); arctan u <= u-u^3/3+(u^5/5 if u>0)"""
    s,c=sincos2(th);u=(g-1)*s/(2+(g-1)*(1-c));v=u*u;return th+u*(1-v*(1/3-np.where(u>0,v/5,0.)))+UPA
class Prof:
    """I_nu(c), 0<c<=1/2, two-sided: chord below, chord*(1+1.2e-5) above (concavity, |I''|=(1+mu I'^2)/I)"""
    mem={}
    def __new__(cl,nu):
        if nu not in cl.mem:s=object.__new__(cl);s.make(nu);cl.mem[nu]=s
        return cl.mem[nu]
    def make(s,nu):
        s.nu=nu;v=.5*Q**-np.arange(int(np.log(.5/VM)/np.log(Q))+2.);v=v[::-1];L=[];H=[];Vl=[];Vh=[]
        if nu==0:
            for x in ndtri(v):
                X=arb(float(x));a,b=fl(((-X/arb(2).sqrt()).erfc())/2);i,j=fl((-X*X/2).exp()/(2*arb.pi()).sqrt());Vl.append(a);Vh.append(b);L.append(i);H.append(j)
        else:
            n=1/arb(nu);m=n-1;C=((n+1)/2).gamma()/(n/2).gamma()/(arb.pi()*m).sqrt() if nu>.02 else (((n+1)/2).lgamma()-(n/2).lgamma()).exp()/(arb.pi()*m).sqrt()
            B=((n/2).lgamma()*2-n.lgamma()).exp()
            for z in betaincinv(.5/nu,.5/nu,v):                    # z=sin^2(theta/2); volume=int z^(n/2-1)(1-z)^(n/2-1)/B
                Z=arb(float(z));a,b=fl(Z.beta_lower(n/2,n/2)/B);i,j=fl(C*((4*Z*(1-Z)).log()*m/2).exp());Vl.append(a);Vh.append(b);L.append(i);H.append(j)
        s.v=np.array(Vl);vh=np.array(Vh);s.lo=np.array(L);s.hi=np.array(H)
        s.lo[:-1]=np.where(vh[:-1]>s.v[:-1],dn(s.lo[:-1]*dn(s.v[:-1]/vh[:-1])),s.lo[:-1])     # value at the lower end Vl of the node: I(Vl)>=(Vl/V)I(V), concavity; I(Vl)<=I(V)
        assert np.all(vh/s.v-1<1e-12) and np.all(s.hi/s.lo-1<1e-12) and np.all(np.diff(s.v)>0) and np.all(np.diff(s.v)/s.v[1:]<.0045) and abs(s.v[-1]-.5)<1e-12
        s.v[-1]=.5;s.hi[-1]*=1+1e-11;s.sturm()                       # I(V)>=2 min(V,1-V) I(1/2)>=(1-2e-12-)I(1/2), and I(1/2)>=I(V)
    def chord(s,c,y):
        """interval of the chord through the nodes (v_k,y_k) at c; the nodes and c are exact doubles"""
        assert np.all(c>=s.v[0]) and np.all(c<=.5);k=np.clip(np.searchsorted(s.v,c,side='right')-1,0,len(s.v)-2);y0=Iv(y[k]);t=(Iv(c)-s.v[k])/(Iv(s.v[k+1])-s.v[k]);return y0+Iv(np.maximum(t.a,0.),np.minimum(t.b,1.))*(Iv(y[k+1])-y0)
    def low(s,c):return dn(s.chord(np.asarray(c,float),s.lo).a*(1-1e-11))
    def up(s,c):
        """concavity: excess over the chord <= h^2/8 (1/I^2+mu I'^2/I^2) I <= (h/v)^2 (1/.79^2+1/6)/8 I < 4.6e-6 I. For c>1/2 the value at 1/2, the maximum, is returned"""
        return up(s.chord(np.minimum(np.asarray(c,float),.5),s.hi).b*(1+1.2e-5))
    def sturm(s):
        """phase of -(I^2 y')'=lam y from the pole with 1/I replaced by its cell maximum q: zeros come too early, so eigenvalues too small.
        G=-I^2 y'/y, tan(th)=q G/r, r=sqrt(la): in a cell th'=r q; where q jumps by the factor g, th -> turn(th,g). Both exact maps increase with th.
        Proof of the rounding (roundAS-notes.md, 4.3): only + - * / sqrt are used; each step is an upper bound of the exact map at the computed th, by the margin UPA=1e-13."""
        a=s.v[::3];a=a[a>1e-19];a=np.append(a,.5) if a[-1]<.5 else a;l=s.low(a);b=a[a>1e-8]
        q=np.concatenate([up(1/l[:-1]),up(1/s.low(b)[:-1][::-1])]);d=np.concatenate([np.diff(a),np.diff(b)[::-1]]);S=np.concatenate([a,1-b[:-1][::-1]])
        assert np.all(np.isfinite(q)) and np.all(q>0) and np.all(d>0) and np.all(np.abs(q[1:]/q[:-1]-1)<=.05) and len(S)==len(d)+1
        s.lams=la=np.geomspace(.004,2e4,900);r=np.sqrt(la);t0=a[0]/l[0];X=la*t0*t0;no=~(X<=.24)                    # G'=la+G^2/I^2; G<=la s/(1-2X), X=la s^2/I^2<=1/4: G is the limit s0->0 of the solutions with G(s0)=0, all below it (notes 4.3; at nu=0 'supersolution' alone is not enough)
        th=np.where(no,TOP,atan_up(np.where(no,0.,r*t0/(1-2*np.where(no,0.,X))))+UPA);z1=np.where(no,0.,-1.);z2=z1.copy()       # no start value: the zero may lie before a[0], recorded as 0
        for j in range(len(d)):
            if j and q[j]!=q[j-1]:th=turn(th,q[j]/q[j-1])
            tn=th+r*q[j]*d[j]*(1+1e-12)+UPA;assert np.all(np.isfinite(tn)) and np.all(tn>0)
            z1[(tn>=HP-1e-6)&(z1<0)]=S[j];z2[(tn>=3*HP-1e-6)&(z2<0)]=S[j];th=np.minimum(tn,TOP)                          # above 3 pi/2 both zeros are recorded: the value is no longer used
            if j%20==0 and np.all(z2>=0):break
        z1[z1<0]=S[-1];z2[z2<0]=S[-1];s.z1=np.minimum.accumulate(z1)*(1-1e-14);s.z2=np.minimum.accumulate(z2)*(1-1e-14)
    def lam(s,p):                                                  # lower bound for the Dirichlet eigenvalue at volume p
        assert np.isfinite(p);k=np.searchsorted(-s.z1,-p,side='right')-1;return s.lams[k] if k>=0 else 0.          # 0: nothing proved
    def lam2(s,V):
        assert np.isfinite(V);k=np.searchsorted(-s.z2,-V,side='right')-1;return s.lams[k] if k>=0 else 0.          # 0: nothing proved
TH3=(.6,.5,.45,.4,.35,.3,.27,.24,.21,.18,.15,.12)
class Box:
    def __init__(s,n0,n1,e0,e1,share,q=1.006):
        s.lo,s.hi=A,Z=Prof(n0),Prof(n1);s.e0,s.e1=e0,e1;s.V0,s.V1=float(dn(1-e1)),float(up(1-e0));s.sh=share;s.smin=sm=float(1e-6*share if share else 1e-9*e0)
        tm=float(dn(.5-e1));t=np.concatenate([[0],np.geomspace(2e-3*e0,tm,int(np.log(tm/2e-3/e0)/np.log(q))+2)]);t[-1]=tm;s.t=s.t0=t
        a=np.geomspace(sm,.5,int(np.log(.5/sm)/np.log(1.5*q-.5))+2);a[0]=sm;a[-1]=.5;s.a=a;s.np=np_=len(a)                    # pole nodes, exact doubles s
        dv=float(up(up(.5-e0)-tm))                                 # sliver between s=1/2 and s=V-tm: width 1/2-eps-tm in [0,dv]
        assert np.all(np.diff(a)>0) and np.all(np.diff(t)>0) and np.all(a[1:]<=2*a[:-1]) and np.all(t[2:]<=2*t[1:-1])         # so all node differences are exact (Sterbenz)
        # cells in the order pole -> edge: pole cells, sliver of unknown width in [0,dv], edge cells
        def hats(c0l,c1l,cmh,d,cc):
            """int W*hat, W=1/I^2 convex: <= trapezoid; >= tangent at the midpoint, |W'|<=2/(c I^2)"""
            w0,w1=1/Iv(A.low(c0l)).sq(),1/Iv(A.low(c1l)).sq();wm=1/Iv(Z.up(cmh)).sq();d=Iv(d);co=Iv(2*np.maximum(w0.b,w1.b))/Iv(cc)*d*d/12.*1.0001
            L=np.maximum((d/2.*wm-co).a,0.);return (d/6.*(2.*w0+w1)).b,(d/6.*(w0+2.*w1)).b,L,L
        T=t[::-1];P=hats(a[:-1],a[1:],up((a[1:]+a[:-1])/2),np.diff(a),a[:-1]);R=hats(dn(e0+T[:-1]),dn(e0+T[1:]),up(e1+up((T[1:]+T[:-1])/2)),-np.diff(T),dn(e0+T[1:]))
        wv=hi_(dv/Iv(A.low(dn(e0+tm))).sq());M=(wv,wv,0.,0.)
        s.H0,s.H1,s.L0,s.L1=[np.concatenate([x,[y],z]) for x,y,z in zip(P,M,R)]
        s.dl=np.concatenate([np.diff(a),[0.],-np.diff(T)]);s.dh=s.dl.copy();s.dh[np_-1]=dv;s.iv=np_-1;s.x0=hi_((sm/Iv(A.low(sm))).sq())       # x0>=s^2/I^2 on [0,sm]
        s.S=cat(a,.5+Iv(0.,dv)+(Iv(tm)-T))                         # s at the nodes
        s.build()
        if not s.bad:                                              # nothing undefined may be used later
            s.bad=not(all(np.all(np.isfinite(v)) for v in(s.t,s.gt,s.h,s.hp,s.cT,s.Th,s.th,s.H0,s.H1,s.L0,s.L1,s.C2,*s.E.values())) and pos(s.nu2,s.eta,s.L2,s.Lh,s.Ll,s.Ms,s.n1,s.Mu,s.K,s.C0,s.Tp,s.kl,s.k,s.iota,s.gN if s.sh else 1.))
    def inc(s,F):
        """int over each cell of F/I^2, F linear on the cell with node values in the interval array F (node 0 = sm)"""
        return F[:-1]*Iv(s.L0,s.H0)+F[1:]*Iv(s.L1,s.H1)
    @staticmethod
    def rev(x):                                                    # node values of int_s^V: sums from the edge
        return cat(x.rev().cum().rev(),0.)
    @staticmethod
    def split(x):                                                  # x in m+-r, m exact doubles
        m=(x.a+x.b)/2;return m,np.maximum(up(x.b-m),up(m-x.a))
    def l2(s,x):return (s.dh*Iv(x).sq()).sum().sqrt()              # x>=|function| on the cells
    def std(s,H):                                                  # sup norm-minus-mean of a function with increments at most those of H (H monotone node values): variance <= int (H-c)^2, any c
        c=float(np.sum(s.dl*(H[1:]+H[:-1])/2)/(np.sum(s.dl)+s.smin));h=(Iv(H)-c).mag();return ((s.dh*Iv(np.maximum(h[1:],h[:-1])).sq()).sum()+s.smin*Iv(h[0]).sq()*1.01).sqrt()
    def trial(s):
        """free choice of a cell function (exact doubles, 0 on the sliver)"""
        W0,W1=(s.H0+s.L0)/2,(s.H1+s.L1)/2;d=s.dl;ok=d>0;f=np.linspace(1,-1,len(d));D=d.sum()+s.smin;rev=lambda x:np.append(cs(x[::-1])[::-1],0.)
        for _ in range(14):
            f=np.where(ok,f,0);f0=f[0];m=(np.sum(f*d)+f0*s.smin)/D;f=np.where(ok,f-m,0);f/=np.sqrt(np.sum(f*f*d)+f[0]**2*s.smin)
            F=np.concatenate([[f[0]*s.smin],f[0]*s.smin+cs(f*d)]);u=rev(F[:-1]*W0+F[1:]*W1);U=np.concatenate([[u[0]*s.smin],u[0]*s.smin+cs(d*(u[1:]+u[:-1])/2)]);w=rev(U[:-1]*W0+U[1:]*W1);g=f;f=(w[1:]+w[:-1])/2
        return g if F[len(F)//2]>0 else -g
    def build(s):
        A,Z=s.lo,s.hi;d,D=s.dl,s.dh;sm=s.smin;x0=s.x0;iv=s.iv;f=s.trial();ok=d>0
        # phi = (f-m)/N off the sliver, 0 on it, with the exact mean m and norm N: mean 0, norm 1. f falls from cell to cell (exact comparison), so F=int phi is concave off the sliver, constant on it, 0 at both ends: F>=0
        s.bad=bool(np.any(np.diff(f[ok])>=0)) or f[iv]!=0
        if s.bad or not np.all(np.isfinite(f)):s.bad=True;return
        tot=lambda x,x1:(d*x).sum()+sm*x1                          # int over the cells and [0,sm]
        m=tot(Iv(f),f[0])/tot(Iv(np.ones_like(d)),1.);g=Iv(f)-m;g=Iv(np.where(ok,g.a,0.),np.where(ok,g.b,0.));N=tot(g.sq(),g[0].sq()).sqrt();phi=g/N;s.phi=phi
        F=cat(phi[0]*sm,phi[0]*sm+(phi*d).cum()).pos();u=s.rev(s.inc(F));ul,uh=np.maximum(u.a,0.),u.b;k=float(phi[0].mag())            # u=G phi, decreasing
        ex=lambda k:hi_(Iv(k)*(2*Iv(sm)).sqrt()*x0*1.1)            # L2 size of the logarithmic excess on [0,sm] for |F|<=k s
        s.nu2=hi_(((D*Iv(uh[:-1]).sq()).sum()+sm*Iv(uh[0]).sq()).sqrt().b+Iv(ex(k)))
        s.nu2=float(up(s.nu2*s.nu2));nu0=lo_(tot(Iv(ul[1:]).sq(),Iv(ul[0]).sq()))   # |u|^2
        kx=Iv(k)*x0;su_h=hi_((D*Iv(uh[:-1])).sum()+sm*Iv(uh[0])+sm*kx);su_l=lo_(tot(Iv(ul[1:]),ul[0]))
        # residual of A phi=P G^2 phi. U=int_0^s u lies between two piecewise linear functions
        Ul=cat(sm*Iv(ul[0]),sm*Iv(ul[0])+(d*Iv(ul[1:])).cum()).a;Uh=cat(sm*(uh[0]+kx),sm*(uh[0]+kx)+(D*Iv(uh[:-1])).cum()).b
        x=s.inc(Iv(np.maximum(Ul,0.),Uh));l2,h2=np.maximum(x.a,0.),x.b.copy();h2[iv]=hi_((Iv(s.H0[iv])+s.H1[iv])*Uh[iv+1]);mi,ra=s.split(Iv(l2,h2));wm=s.rev(Iv(mi));hw=s.rev(Iv(ra)).b;ce=(wm[1:]+wm[:-1])*.5
        rho=(nu0+s.nu2)/2;r=ce-rho*phi;rm=(r.a+r.b)/2;c=float(np.sum(d*rm)/d.sum());r=r-c                                  # rho, c: free choices
        dev=((Iv(l2)+h2)*.25+(Iv(h2)-l2)*.5).b                    # >= half the increment
        eta=((d*r.sq()).sum()+s.dh[iv]*((ce[iv]-c).abs()+(Iv(l2[iv])+h2[iv])).sq()+sm*(wm[0]-rho*phi[0]-c).sq()).sqrt()+s.std(hw)+s.l2(dev)+ex(hi_(uh[0]+kx))+kx*x0*(6*Iv(sm)).sqrt()*1.1+1e-8          # U<=s(uh0+k x0(1+log(sm/s))); |log^2/2| on [0,sm] is (6 sm)^(1/2)
        s.eta=eta=hi_(eta);l=A.lam2(s.V1);s.L2=float(dn(l*l));m2=hi_(1/Iv(s.L2));gap=float(dn(rho-m2))
        s.bad=not(pos(gap,nu0,eta) and eta<.7*gap)
        if s.bad:return
        sn=hi_(Iv(eta)/gap);co=lo_((1-Iv(sn).sq()).sqrt());s.sn=sn;eR=eta+(Iv(s.nu2)-nu0)*.5;mu1h=hi_(s.nu2+eR.sq()/(Iv(nu0)-m2)) if dn(nu0-m2)>0 else np.inf
        s.Lh=hi_(1/Iv(nu0)*P1);s.Ll=lo_(1/Iv(mu1h)*M1);cl=lo_(co*Iv(nu0).sqrt());ch=hi_(Iv(s.nu2).sqrt());sg=hi_(sn*Iv(m2).sqrt())                            # G phi=c u*+s', s' orth u*, |s'|<=sg
        rV=hi_(Iv(s.V1).sqrt());n1=rV
        for _ in range(4):
            s.Ms=lo_((su_l-Iv(sg)*n1)/ch*M1)
            if not s.Ms>0:s.bad=True;return
            n1=hi_((s.V1-Iv(s.Ms).sq()).pos().sqrt())
        s.n1=hi_(Iv(n1)*P1);s.Mu=hi_(Iv(min(rV,hi_((su_h+Iv(sg)*n1)/cl)))*P1);s.K=hi_(Iv(s.Lh).sqrt());s.C0=hi_(s.L2/(Iv(s.L2)-s.Lh));s.bad=not(s.Ms>0 and s.Lh<=1 and pos(cl,s.C0))                     # Lam<=1 is a hypothesis of the scheme
        if s.bad:return
        # torsion function and its part orthogonal to u*
        t_=s.inc(s.S);s.th=t_.b;T=s.rev(t_);Tl,Th=np.maximum(T.a,0.),T.b;s.Th=Th
        Tu=lo_(tot(Iv(Tl[1:])*ul[1:],Iv(Tl[0])*ul[0]))
        a=float(np.sum(d*(Tl+Th)[1:]*(ul+uh)[1:])/4/rho);aa=abs(a);W=s.S-a*F;mi,ra=s.split(s.inc(W));md=s.rev(Iv(mi)).mag();hd=s.rev(Iv(ra)).b          # a: free choice
        pa=W.mag();Tp=s.l2((md[1:]+Iv(pa[:-1])*s.H0+Iv(pa[1:])*s.H1).b)+Iv(sm).sqrt()*md[0]+((D*Iv(hd[:-1]).sq()).sum()+sm*Iv(hd[0]).sq()).sqrt()+ex(hi_(1+Iv(aa)*k))+Iv(aa)*sg
        s.Tp=Tp=hi_(Tp*P1);s.kl=lo_(Iv(s.Ll)/s.V1*(Tu-Iv(sg)*Tp)/ch*M1);TuH=(D*(Iv(Th[:-1])*uh[:-1])).sum()+sm*((Iv(Th[0])+x0)*(uh[0]+kx)+kx*x0)
        s.k=hi_(Iv(s.Lh)/s.V0*(TuH+Iv(sg)*Tp)/cl*P1);s.C2=hi_(Iv(s.C0).sqrt()*s.Lh*Tp/s.V0)
        dist=hi_(sn*(2/(1+Iv(co))).sqrt());s.E={}                  # |phi-u*/..|: sqrt(2-2co) written without cancellation
        for t in TH3:s.E[t]=lo_(s.Ll*((d*(-phi-t*Iv(s.k)/Iv(s.Ll).sqrt()).pos().sq()).sum().sqrt()-dist-1e-11).pos().sq()*M1)
        # tables from the edge, y=t nodes
        L0,L1,H0,H1=[x[iv+1:][::-1] for x in(s.L0,s.L1,s.H0,s.H1)];t=s.t                   # L1 belongs to the node nearer the edge
        gt=cat(0.,(Iv(t[1:])*L0+Iv(t[:-1])*L1).cum())*M1;h=cat(0.,(Iv(H0)+H1).cum())*P1
        A0=s.a[::-1];g=((s.V0-Iv(A0[:-1]))*s.L1[:iv][::-1]+(s.V0-Iv(A0[1:]))*s.L0[:iv][::-1]).cum()[:-1]*M1            # continued into the pole half: node y=V-s, its place rounded up
        HH=Iv(s.H0)+s.H1;s.t=np.concatenate([t,up(s.V1-A0[1:-1])]);s.gt=np.maximum(cat(gt,gt[-1]+g).a,0.);s.h=cat(h,h[-1]+HH[iv]+HH[:iv].rev().cum()[:-1]*P1).b;assert np.all(np.diff(s.t)>=0)          # ties (rounding up near 1) are harmless: every node lies at or below its place
        hh=s.rev(HH).b;s.hp=hh[:s.np];c0=sm*(Iv(Th[0])+x0);s.cT=(cat(c0,c0+(D*Iv(Th[:-1])).cum())[:s.np]*P1).b          # int_p^V dv/I^2 and int_0^p T at pole nodes
        s.iota=float(A.low(s.e0));s.gN=np.inf                      # no norm bound without a share; only min(gN,1/lam) is used
        if s.sh:
            N=np.concatenate([s.a[:-1]<s.sh,np.zeros(len(d)-s.np+1,bool)]);b=N*1.
            def G(b,extra=0.):F=cat(extra*Iv(sm),extra*Iv(sm)+(b*Iv(D)).cum());return s.rev(F[:-1]*s.H0+F[1:]*s.H1).b
            for i in range(9):
                g=G(b);b2=G(g[:-1],g[0])[:-1]*N
                if i==8:rt=np.max(up(b2[N]/b[N]))                  # Collatz-Wielandt: any b>0 on N
                b=b2/b2.max();assert np.all(b[N]>0)
            C=(1/Iv(A.lam(sm))+(sm*(sm*Iv(hh[0]).sq()+(D*Iv(hh[:-1]).sq()).sum())).sqrt()).sq()
            s.gN=hi_((Iv(rt)+C).sqrt()*P1)                         # |G 1_N|^2 <= |1_r G^2 1_r|+|1_c G^2 1_c|, c=[0,sm] (positive block operator)
    # functions of p; p is an upper end: moved to a pole node upward (losses); in gtl a lower end, moved to a t node downward (gain)
    def lam(s,p):return s.lo.lam(p)
    def node(s,p):
        assert p<=.5;return int(np.searchsorted(s.a,p,side='left'))
    def B(s,p):
        la=s.lam(p)
        if not la>0:return np.inf
        b=hi_(Iv(p).sqrt()/la)
        if s.sh:                                                   # T(s)-T(p) <= sum of the cells from s to the first node e at or beyond p
            i=s.node(s.sh)
            if p<=.5:e=s.node(p);i=min(i,e)
            else:e=len(s.th)-max(int(np.searchsorted(s.t0,dn(s.V0-p),side='right'))-1,0)
            T=s.rev(Iv(s.th[:e])).b;b=min(b,hi_(((Iv(np.diff(s.a[:i+1]))*Iv(T[:i]).sq()).sum()+2*s.smin*(Iv(T[0])+s.x0).sq()).sqrt()*P1))
        return b
    def gtl(s,p):return float(s.gt[max(np.searchsorted(s.t,p,side='right')-1,0)])
    def lg(s,la,B):return lo_(1-s.Lh*Iv(min(s.gN,hi_(1/Iv(la)))).sq()-s.Lh*Iv(B).sq()/s.V0) if pos(la,B) else 0.
def mean(s,d):
    """q<=Lam* m and Cx>=Lam* x(l')/l' for all l'<=l"""
    l=d['l'];ll=hi_(Iv(l).sq());q=next((lo_(t*Iv(d['al'])*s.kl) for t in TH3 if lo_(Iv(d['al']).sq()*s.E[t])>hi_(Iv(s.C0)*s.Lh*ll)),0);Cx=0
    for _ in range(5):
        if not pos(q):return 0,np.inf
        co=np.minimum(*((2*Iv(M)*s.gt*(q-Iv(s.Lh)*M*s.h)).a for M in(d['Ml'],d['MT'])));j=int(np.argmax(co>=ll))
        if not co[j]>=ll:return q,np.inf                           # q (from the branch step) stays valid
        # cost is increasing on the used range; on a cell x at the right end, cost at the left; first cell by the limit formula
        c0=np.maximum.accumulate(co[:j+1]);z=Iv(s.t[1])/s.e0;q1=lo_(q-Iv(s.Lh)*d['MT']*s.h[1])
        if not q1>0:return 0,np.inf
        lim=hi_((1+z)/(s.iota*(Iv(d['Ml'])*q1).sqrt())*1.0000001)
        if not pos(lim):return 0,np.inf
        if j>1:
            if not c0[1]>0:return q,np.inf
            lim=max(lim,float(np.max((Iv(s.h[2:j+1])/Iv(c0[1:j]).sqrt()).b)))
        Cx=hi_(Iv(s.Lh)*d['MT']*lim);q=max(q,lo_(Iv(d['a1'])*s.kl-(Iv(s.C2)+Cx)*l))
    return q,Cx
def loss(s,p,B,kB):
    la=s.lam(p);lg=s.lg(la,B)
    if not pos(la,B,kB,lg):return None
    Am=hi_((2*Iv(kB)/lg).sq());Lm=hi_(Iv(kB).sq()/lg)
    if not(Am<.95 and hi_(Lm/(1-Iv(Am)))<.95):return None
    r=lo_(1-Lm/(1-Iv(Am)))
    if not pos(r):return None
    l=hi_((Lm/Iv(r)).sqrt());s0=hi_(Iv(s.C0).sqrt()*l);a2=lo_(1-Iv(Am)-Iv(s0).sq());al=lo_((1-Iv(Am)).sqrt()-s0)
    if not pos(l,a2,al):return None
    Ml=lo_(Iv(a2).sqrt()*s.Ms-Iv(s0)*s.n1)
    if not pos(Ml):return None
    MT=hi_(Iv(s.V1).sqrt())                                        # M* sqrt(1-x^2)+x n1 <= V^(1/2) for all x; it increases for x < n1/|(M*,n1)|. M* from above here, from below in Ml and n1
    if s0<1 and hi_(s0*(Iv(s.Mu).sq()+Iv(s.n1).sq()).sqrt())<s.n1:MT=min(MT,hi_(s.Mu*(1-Iv(s0).sq()).sqrt()+Iv(s0)*s.n1))
    MT=hi_(Iv(MT)*P1)
    if not pos(MT):return None
    return dict(B=B,kB=kB,la=la,lg=lg,Am=Am,r=r,l=l,a1=lo_(Iv(a2).sqrt()),al=al,MT=MT,Ml=Ml)
def excl(s,pa,pb):
    B=s.B(pb);lg=s.lg(s.lam(pb),B);D=np.inf
    if not pos(B,lg):return 0
    for _ in range(12):
        kB=s.k if D==np.inf else min(s.k,hi_((s.Lh*(1+Iv(D))/pa).sqrt()));kB=hi_(Iv(kB)*B);D=min(D,hi_(Iv(kB).sq()/lg))
    d=loss(s,pb,B,kB)
    if d is None:return 0
    q,_=mean(s,d);o=lo_(2*Iv(q)*d['Ml']*s.gtl(pa)/Iv(d['l']).sq()) if pos(q) else 0;o=o if pos(o) else 0
    if pa>.3:
        o2=lo_(Iv(d['al']).sq()*Iv(s.lam(float(up(s.V1-pa)))).sq()/s.Lh);o=max(o,o2 if pos(o2) else 0)
    return o                                                       # finite and >=0; 0 = nothing proved
RG=((0,.15),(.15,.35),(.35,.7),(.7,None));Y0=np.linspace(.1,1.3,25)
def matrix(s,p1,rho,B=None,kB=None):
    """True if the 3x3 matrices are positive definite for all p in (0,p1], with factor rho on the right side"""
    B=s.B(p1) if B is None else B;d=loss(s,p1,B,hi_(Iv(s.k)*B) if kB is None else kB)
    if d is None:return False
    q,Cx=mean(s,d)
    if not pos(q) or not(np.isfinite(Cx) and Cx>=0):return False
    la,l,r,lg,K=d['la'],d['l'],d['r'],d['lg'],s.K;Lh=Iv(s.Lh);sq=hi_(Iv(p1).sqrt());Kl=lo_((Iv(s.Ll)*r).sqrt());ee=hi_(Lh*Iv(B).sq()/s.V0);hf=Iv(s.k)/(1+Iv(r).sqrt()*d['a1'])
    b0=hi_(Lh*B/s.V0+hf*(2*Iv(d['kB'])+(1-Iv(lg))*Iv(d['Am']).sqrt()));b1=hi_(s.C2+Iv(Cx)+hf*(Iv(s.C0)-1)*l);j=s.node(p1)
    if j<1:return False
    t=Iv(s.cT[j]).sqrt();lp=ln(1/Iv(p1));b=lo_(Prof(0).low(p1)/Iv(p1)/(2*lp).sqrt()*M1);base=1/(Iv(b).sq()*lp)+Iv(p1)*s.hp[j-1]
    I=s.hi.up(up(s.e1+p1));cg=lo_(Iv(q)*d['Ml']/Iv(I).sq());z=16*Iv(s.k).sq().sq()/(Iv(s.Ll)*r*(Iv(cg)*r*lg*la).sq())
    if not pos(b,cg,lp.a):return False
    def rTH(x):return (base+ln(3+ln(z/Iv(x).sq()).pos()/lp)/(2*Iv(b).sq())*P1).sqrt()          # square root of TH(x)
    y=Iv(Y0)
    for x0,x1 in RG:
        v0=hi_(t*b0+(rTH(x1)*K*x1 if x0==0 else 0.));v1=0. if x0==0 else hi_(rTH(x0)*K);v2=hi_(t*b1);v0,v1,v2=Iv(v0),Iv(v1),Iv(v2)
        # lower bounds of the diagonal, upper bounds of the absolute values off it: if this comparison matrix is positive definite, so is every matrix it bounds
        a=Iv((2*la*(y*(1-Iv(ee))-y*y)-rho*(Iv(K)*ee+2*Iv(sq)*b0)-rho*v0.sq()).a);c=Iv(((2*y+rho)*K+rho*(v0*v1)).b);e=Iv(hi_(rho*(Iv(sq)*b1)+rho*(v0*v2)))
        g=Iv((Kl+2*la*y-rho*v1.sq()).a);h=Iv(hi_(rho*(v1*v2)));k=Iv((Kl+2*la*y-rho*v2.sq()).a)
        m=g*k-h.sq();D=a*m-c.sq()*k-2*(c*e*h)-g*e.sq()
        if not np.any((k.a>1e-9)&(m.a>1e-9)&(D.a>(1e-9*(a.abs()*m.abs()+1)).b)):return False
    return True
def rho_max(s,*a):
    lo,hi=0.,1.
    while matrix(s,a[0],hi,*a[1:]) and hi<1e4:lo,hi=hi,2*hi
    for _ in range(8):
        m=(lo+hi)/2
        if matrix(s,a[0],m,*a[1:]):lo=m
        else:hi=m
    return lo
def test(s,full=False,need=1.0001):
    """certify the box. returns margin (full) or True/False"""
    if s.bad:return 0
    if s.sh:
        V=s.V1;ps=[V,.9*V,.7*V,.5*V,.3*V,.2*V,.1*V]
        while ps[-1]>.02*s.sh:ps.append(ps[-1]/(1.3 if ps[-1]>.05*V else 1.06))
        ex=9e9;best=0
        for pb,pa in zip(ps,ps[1:]):
            v=excl(s,pa,pb)
            if not pos(v):return best                              # an interval without a proved bound ends the test
            ex=min(ex,v)
            if not ex>max(best,need if not full else 0):return best
            if pa<.06:
                if not full:
                    if matrix(s,pa,need):return 1
                else:best=max(best,min(ex,rho_max(s,pa)))
        return best
    # no two caps: section 4, item 4 of roundAN-notes.md
    if not s.Lh<.33:return 0
    P=hi_(s.Lh/(1-Iv(s.Lh)).sq()*P1);floor=1e3*s.smin
    if not P<=.5:return 0
    for it in range(25):
        la=s.lam(P);B=s.B(P);lg=s.lg(la,B)
        if not pos(la,B,lg):return 0
        g=hi_(s.Lh/Iv(la).sq()/lg)                                 # D<=g(1+D)
        if not g<.9:return 0
        D=hi_(g/(1-Iv(g)));kB=min(hi_((s.Lh*(1+Iv(D))).sqrt()/la),hi_(Iv(s.k)*B));d=loss(s,P,B,kB)
        if d is None:return 0
        q,Cx=mean(s,d);kb=lo_(Iv(d['r'])*q-s.Lh*Iv(d['Am']).sqrt()*B/s.V0)
        if not(pos(q) and np.isfinite(kb)):return 0
        Pn=min(P,hi_(s.Lh*(1+Iv(D))/Iv(kb).sq())) if kb>0 else P;I=s.hi.up(up(s.e1+Pn));Pn=hi_(Iv(min(Pn,hi_((Iv(s.k)*I/d['la']).sq()/(Iv(d['lg'])*q*d['Ml']))))*P1)
        if matrix(s,P,need,B,kB):return rho_max(s,P,B,kB) if full else 1
        Pn=max(Pn,floor)
        if not Pn<P*.995:return 0
        P=Pn
    return 0
ES=3e-3                                                            # hypothesis for eps>=ES: |N|<=min(.003,eps/25)*V
share=lambda e0,e1:float(up(up(min(.003,e1/25))*up(1-e0))) if e0>=ES else 0          # upper end on the box
