"""n>=3 tail: F >= 64 S0 (1+9(1-2rho)) - 2q^3 - 4 q sigma^2 >0 (PROOF.md)."""
from ffun import *
def tail(rho,g0,g1,N=200):
    G=np.linspace(g0,g1,N+1); g=J(Iv(G[None,:-1],G[None,1:])); cg,sg=g.cos(),g.sin(); q=(cg.sq()+1.).sqrt()*(R2*2.); al=cg*2.
    x=(q+al+2.)*(q*3.-sg*2.-cg*(R2*2.)); S0=x*((cg+1.)*.5).sq()/(q*16.); sig=q*16.*(1.-cg).sq()/x
    F=S0*64.*(1.+9.*(1.-2.*iv(rho)))-q*q*q*2.-q*4.*sig.sq(); print('tail rho<=',rho,'gamma',(g0,g1),'min lower bound',F.d.lo.min()); return F.d.lo.min()>0
s7=isin(iv(np.array([.7]))); r1=(isin(iv(np.array([.5]))).sq()*.5/s7.sq()).hi[0]; print('IIB: rho<=',r1,' (0<=1-2rho needed)')
assert tail(float(r1),0.,.5)
gm=iasin((R2*.5*s7)).hi[0]; print('IICn: gamma<=',gm); assert tail(.25,0.,float(gm)); print('TAIL OK')
