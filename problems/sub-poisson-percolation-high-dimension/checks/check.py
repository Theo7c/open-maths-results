# Light numerical sanity check of the lemmas in proof.md (evidence only, not part of the proof).
# Top eigenvalue of S on radial functions, D = 1 + A + L1/2, by 1-d Gauss-Legendre quadrature in |u|/R.
import numpy as np
from scipy.special import gammaln, betainc, jv
def K(x,nu): # K as function of Bessel argument x
    return np.where(x>nu*1e-2, np.exp(gammaln(nu+1)-nu*np.log(np.maximum(x,nu*1e-2)/2)+np.log(np.maximum(np.abs(jv(nu,np.maximum(x,nu*1e-2))),1e-300))), 1.)  # x < 0.01 nu carries weight < 0.02^d
t0,w0=np.polynomial.legendre.leggauss(1200); t=(t0+1)/2; w=w0/2
print(" d     A         L1       .75^d    (16/27)^(d/2)  1-mu(D*)   1-mu if K=0   h-bound<=L1")
for d in (20,40,60,80,100,120,140):
    nu=d/2; pr2=np.exp(gammaln(nu+1)/nu)         # pi rho^2
    def L(D):                                    # int_{B_R} K^2
        return D*np.sum(w*d*t**(d-1)*K(2*pr2*D**(1/d)*t,nu)**2)
    a=(d-1)/2
    # P(cos theta > c) for uniform direction
    def tail(c):
        c=np.clip(c,-1,1); p=0.5*betainc(a,0.5,1-c*c); return np.where(c>=0,p,1-p)
    s,u=np.meshgrid(t,t,indexing='ij'); cap=tail((1-s*s-u*u)/(2*s*u))   # P(|u+v|>R)
    A=1-np.einsum('i,ij,j',w*d*t**(d-1),cap,w*d*t**(d-1))
    L1=L(1.); D=1+A+L1/2
    def mu(det):
        m=D*w*d*t**(d-1)*((1-K(2*pr2*D**(1/d)*t,nu)**2) if det else 1.)
        q=np.sqrt(np.maximum(m,0)); return np.linalg.eigvalsh(q[:,None]*cap*q[None,:])[-1]
    z=2*pr2/nu; c=np.sqrt(1-z*z) if z<1 else 0; h=np.log((1+c)/2)+1-c
    print(f"{d:4d} {A:.3e} {L1:.3e} {.75**d:.2e} {(16/27)**(d/2):.2e} {1-mu(1):+.3e} {1-mu(0):+.3e} {np.exp(-d*h) if z<1 else float('nan'):.3e}")
