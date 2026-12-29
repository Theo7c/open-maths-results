# independent: mpmath, checks A vs DH corollary, Lemma 3, L bound, and trace test <e,Se>
from mpmath import *
mp.dps=30
for d in (20,40,80,140):
    nu=mpf(d)/2; pr2=gamma(nu+1)**(1/nu)
    K=lambda t: gamma(nu+1)*(pr2*t)**(-nu)*besselj(nu,2*pr2*t) if t>0 else mpf(1)  # t=|v|/rho
    cap=lambda t: betainc((nu+mpf(1)/2),mpf(1)/2,0,1-t*t/4,regularized=True) # normalized lens volume
    A=quad(lambda t:d*t**(d-1)*cap(t),linspace(0,1,9))
    DH=mpf(3)/2/sqrt(pi)*gamma(nu+1)/gamma(nu+mpf(1)/2)*betainc(nu+mpf(1)/2,mpf(1)/2,0,mpf(3)/4)
    L=quad(lambda t:d*t**(d-1)*K(t)**2,linspace(0,1,9))
    P4=quad(lambda t:d*t**(d-1)*cap(t)**2,linspace(0,2,17))
    z=2*pr2/nu
    lem=all(K(t)<=exp(-(2*pr2*t)**2/(4*(nu+1))) for t in linspace(0.05,1,20))
    print(d,nstr(A,8),nstr(DH,8),'L',nstr(L,8),'phi4',nstr(P4,5),'L/2/phi4',nstr(L/2/P4,5),'lem3up',lem)
c=sqrt(1-4*exp(-2)); print(log((1+c)/2)+1-c, sqrt(mpf(16)/27))
