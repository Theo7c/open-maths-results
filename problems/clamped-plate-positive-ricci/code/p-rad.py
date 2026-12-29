"""Radial integrals for a box [Ra,Rb], outward rounded doubles. Every operation on nonnegative numbers has relative error <= 2^-53 (sqrt too);
a cumulative or plain sum of m nonnegative terms has relative error <= 1.01 m 2^-53. The factors UP, DN and S(m) below are larger than that.
Monotone in the ball: all Green quantities and lam1^-1, Lambda*^-1 increase with R, so upper bounds use Rb."""
import importlib, numpy as np
from mpmath import mpf,mp; B=importlib.import_module('p-ball')
E=2.0**-52; UP=1+8*E; DN=1-8*E
S=lambda m:1+(2*m+8)*E
def fu(x): return float(np.nextafter(float(x),np.inf))
def fd(x): return float(np.nextafter(float(x),-np.inf))
r0=1e-6
def grid(Rb,m=1.0):
    Rb=float(Rb); rh=np.pi-Rb; mid=1.2
    a=np.geomspace(r0,mid,int(1100*m)); b=np.pi-np.geomspace(np.pi-mid,rh,int((250+260*np.log((np.pi-mid)/rh))*m)); x=np.r_[a,b[1:-1]]
    return x[x<Rb-1e-12]
class Rad:
    def __init__(s,Ra,Rb,m=1.0):          # Ra,Rb decimal strings
        Ra,Rb=mpf(Ra),mpf(Rb); s.Ra,s.Rb=Ra,Rb
        s.l1=fd(B.lam1_low(Rb)); la=B.lam1_low(Ra); s.Ka=B.Kst(Ra,la); s.Kb=B.Kst(Rb,mpf(s.l1)); s.K=fu(s.Ka[1]); s.Ls=fu(mpf(s.K)**2)
        s.Vlo=fd(B.lo(B.V(B.I(Ra)))); s.Vup=fu(B.hi(B.V(B.I(Rb))))
        xs=[mpf(float(t)) for t in grid(Rb,m)]+[Rb]; s.x=x=np.array([float(t) for t in xs]); s.N=N=len(x)
        VV=[B.V(B.I(t)) for t in xs]; s.vu=np.array([fu(B.hi(t)) for t in VV]); s.vl=np.array([max(0,fd(B.lo(t))) for t in VV])
        sn=[B.iv.sin(B.I(t)) for t in xs]; su=np.array([fu(B.hi(t)) for t in sn]); sl=np.array([fd(B.lo(t)) for t in sn])
        dx=np.array([fu(xs[i+1]-xs[i]) for i in range(N-1)])
        smin=np.minimum(sl[1:],sl[:-1]); smax=np.where((x[:-1]<=1.5707964)&(x[1:]>=1.5707963),1.,np.maximum(su[1:],su[:-1]))
        s2,S2=smin*smin,smax*smax; s.w=dx/(s2*s2)*UP; s.W=dx*(S2*S2)*UP; s.q0=r0*r0/2*UP; s.q5=r0*r0*r0*r0*r0/5*UP      # products only, at most 6 roundings against UP=1+16*2^-53: the library pow is not trusted (R56)
        Ts,s.tau=s.G(s.vu,s.q0); s.khi=np.sqrt(s.n2(Ts,s.tau))/s.Vlo*UP
        s.nG=np.array([np.sqrt(s.n2(*s.G(np.minimum(s.vu,s.vu[i]),s.q0)))*UP for i in range(N)])
        i1=np.searchsorted(x,1.)-1; gam=.67+31.1*np.sum(s.w[i1:])*S(N)*UP            # int_x^R sin^-4 <= gam/x^3
        s.nt=np.sqrt(gam*gam/25+(gam/5+.5)*(gam/5+.5)/5)*(r0*np.sqrt(r0))/1.5*1.001                      # int_0^{r0} ||G 1_{B_r}||/sin^4
        s.Gh=(np.sum(s.nG[1:]*s.w)*S(N)*UP+s.nt)*UP                                     # sup of G G on unit L^2 functions
    def G(s,M,M0): c=np.r_[np.cumsum((M[1:]*s.w)[::-1])[::-1],0.]*S(s.N)*UP; return c,(c[0]+M0)*UP
    def n2(s,g,g0): return (np.sum(g[:-1]**2*s.W)*S(s.N)*UP+g0*g0*s.q5*UP)*UP
    def c_gap(s,e0):
        """Lower bound of c by the radial spectral gap (roundP-notes section 3); e0 >= g^2+2c sqrt(V) g."""
        I,lo,hi,iv=B.I,B.lo,B.hi,B.iv
        if not hasattr(s,'prof'): s.prof=B.cap_profile(s.Ra,s.Rb,s.Kb[0],s.Ka[1]); s.L2=B.lam2_low(s.Rb)**2
        bK,g,low,vs=s.prof; e=I(e0); L=I(s.Ls); L2=I(lo(I(s.L2)))
        if not lo(L2-L)>0: return 0.
        gp=hi(L2/(L2-L)); rho=hi(iv.sqrt(e*gp)); th=(1-L*e)**2-L*L*e/(L2-L)
        if not (lo(1-L*e)>0 and lo(th)>0): return 0.
        th=lo(iv.sqrt(th)); best=mpf(0); acc=iv.mpf(0); Va,Vb=lo(B.V(I(s.Ra))),hi(B.V(I(s.Rb)))
        for i in range(len(low)-1,-1,-1):                                     # E={r>g[i]}
            if low[i]<0: break
            if g[i+1]<=s.Ra: acc+=I(low[i])*I(lo(vs[i+1]-vs[i]))
            em=Va-hi(vs[i])
            if em>0: best=max(best,lo(I(th)*bK*acc/(Vb-lo(vs[i]))-I(rho)/iv.sqrt(I(em))))
        return fd(best) if best>0 else 0.
    def close_data(s,share):
        """nu/V<=share. Returns explicit bounds of roundP-notes section 3."""
        nuV=fu(mpf(share)*mpf(s.Vup)); a=mpf(5*nuV)**mpf('.2')
        while a**5/5*(1-a*a/6)**4<nuV: a*=mpf('1.0005')
        assert a<1; Tn=fu(a*a/10/(1-a*a/6)**4); ga,ga0=s.G(np.minimum(s.vu,nuV),s.q0)
        M2=(np.r_[0,np.cumsum(ga[:-1]*s.W)]*S(s.N)*UP+ga0*s.q5*UP)*UP; g2=s.G(M2,ga0*s.q0*UP)[1]
        z2=(1/s.Ls*DN-g2)*DN; assert z2>0; kf=1/z2*UP; g=np.sqrt(g2)*UP; dk=np.sqrt(s.Vup*g2*kf)*UP*UP
        # near equality: 1/Lam <= 1/Lambda* + g^2 + 2 c sqrt(V) g.   Lambda* ranges over [Kb^2,Ka^2]
        LsL=fd(mpf(s.Kb[0])**2); Llo=1/((1/LsL+g2+2*s.khi*np.sqrt(s.Vup)*g)*(1+1e-14)); Llo=max(Llo,s.l1*s.l1*DN)
        e0=(g2+2*s.khi*np.sqrt(s.Vup)*g)*(1+1e-14); cg=s.c_gap(e0)
        # Poincare on the whole sphere: x^2-(cV)^2/|S| <= x/5 with x=||z+||>=sqrt(z2); |S|=3pi/8>1.17809
        x=np.sqrt(z2)*DN; cp=np.sqrt(x*(x-.2)*1.17809)/s.Vup*(1-1e-14) if x>.2001 else 0.; cg=max(cg,cp)
        dn=s.Ls*s.khi*dk*(1+1e-14); n2u=1+dn/s.l1*(1+1e-14); err=dn/(s.l1*s.l1)*(1+1e-14); clo=cg
        for _ in range(30):
            kl=Llo*clo*DN
            U1=(np.sum(np.maximum(s.Ls*s.nG[1:]*UP-kl*s.vl[:-1]*DN,0)*s.w)*S(s.N)*UP+s.Ls*s.nt*UP)*UP*UP
            Z1=(np.sum(np.minimum(np.sqrt(s.vu[1:])*n2u*UP,U1*s.vu[1:]*UP)*s.w)*S(s.N)*UP+U1*s.q0*UP)*UP
            sz=np.sqrt(z2); new=(z2-sz*err*UP)/Z1/s.Vup*(1-1e-14) if sz>err else 0.
            if not new>clo*(1+1e-6): break
            clo=new
        return dict(Tn=Tn,g2=g2,kf=kf,Llo=Llo,Lhi=s.Ls,U1=U1,cg=cg,clo=clo,khi=s.khi,l1=s.l1,tau=s.tau,K=s.K,g=g)
