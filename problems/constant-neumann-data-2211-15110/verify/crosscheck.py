"""Floating-point cross-checks (NOT part of any proof): Galerkin, unrelated to the certificates."""
import numpy as np, scipy.linalg as L
from numpy.polynomial import legendre as Lg
def leg(n, x):
    V = Lg.legvander(x, n); D = np.stack([Lg.legval(x, Lg.legder(np.eye(n+1)[i])) if i else 0*x for i in range(n+1)], 1); return V, D
def finish(K, M, l, one, sel=None):
    mu, ph = L.eigh(K, M); return mu, ph, ph.T@l
def F_at(mu, b, c, skip=()):
    return -c*sum(b[i]**2/(mu[i]-c) for i in range(len(mu)) if i not in skip)
def sector(a, n=26, q=14):                       # even functions; z = P_i(2r-1) P_{2k}(2 theta/a)
    x, w = Lg.leggauss(60); r = (x+1)/2; wr = w/2
    R, Rd = leg(n, x); Rd = Rd*2; T, Td = leg(2*q, x); T = T[:, ::2]; Td = Td[:, ::2]*2/a; wt = w*a/2
    R1, _ = leg(n, np.array([1.])); T1, _ = leg(2*q, np.array([1.])); T1 = T1[:, ::2]
    # continuity at the tip: radial factor vanishing at 0 except for the constant
    Z = L.null_space(leg(n, np.array([-1.]))[0]); R, Rd, R1 = R@Z, Rd@Z, R1@Z
    k = lambda f, g: np.kron(f, g)
    Mt = (T.T*wt)@T; Kt = (Td.T*wt)@Td
    M = k((R.T*(wr*r))@R, Mt); K = k((Rd.T*(wr*r))@Rd, Mt) + k((R.T*(wr/r))@R, Kt)
    l = k(R1[0], T.T@wt) + 2*k(R.T@wr, T1[0]); o = k(R.T@(wr*r), T.T@wt)
    M = np.block([[M, o[:, None]], [o[None], np.array([[a/2]])]]); K = np.pad(K, (0, 1)); l = np.r_[l, 2+a]
    s, V = L.eigh(M); V = V[:, s > 1e-13*s[-1]]/np.sqrt(s[s > 1e-13*s[-1]])
    mu, ph = L.eigh(V.T@K@V); return mu, ph.T@(V.T@l), 2*(2+a)**2/a      # last entry P^2/A
def strip(h, dh, n=18, q=8):                     # {|x|<1, |y|<h(x)/2}, functions even in y
    x, w = Lg.leggauss(40); X, Xd = leg(n, x); Y, Yd = leg(q, x); Y = Y[:, ::2]; Yd = Yd[:, ::2]
    H = h(x)/2; Hd = dh(x)/2                     # y = H(x) t
    B = np.einsum('ai,bj->abij', X, Y).reshape(1600, -1)
    By = np.einsum('ai,bj->abij', X/H[:, None], Yd).reshape(1600, -1)
    Bx = np.einsum('ai,bj->abij', Xd, Y).reshape(1600, -1) - np.einsum('ai,bj->abij', X*(Hd/H)[:, None], x[:, None]*Yd).reshape(1600, -1)
    W = np.outer(w*H, w).ravel(); M = (B.T*W)@B; K = (Bx.T*W)@Bx + (By.T*W)@By
    ds = w*np.sqrt(1+Hd**2); E, _ = leg(n, np.array([-1., 1.])); he = h(np.array([-1., 1.]))/2
    l = 2*np.kron(X.T@ds, np.ones(Y.shape[1])) + sum(he[i]*np.kron(E[i], Y.T@w) for i in (0, 1))
    P = 2*ds.sum() + 2*he.sum(); A = W.sum(); mu, ph = L.eigh(K, M)
    sg = np.sign(ph[:, 1]@(B.T@(W*np.repeat(x, 40)))); b = ph.T@l; b[1] *= sg; return mu, b, P*P/A
from scipy.optimize import brentq
from scipy.special import jvp
if __name__ == '__main__':
    print('sector: angle, mu_2 (odd), first even eigenvalue, F(mu_2), ratio to P^2/(2A)')
    for a in (np.pi/2, 1.4, 1.25, 1.19, 1.18):
        s = brentq(lambda z: jvp(np.pi/a, z), 2.5, 4.2); mu, b, Q = sector(a); c = s*s
        F = Q + F_at(mu, b, c, (0,)); print('%.5f %.6f %.6f %.5f %.5f' % (a, c, mu[1], F, 2*F/Q))
    mu, b, Q = strip(lambda x: 1+0*x, lambda x: 0*x)
    print('2x1 rectangle: F(mu_2) = %.8f, exact 8+2pi = %.8f' % (Q+F_at(mu, b, np.pi**2/4, (0, 1)), 8+2*np.pi))
    d = .05
    def fam(t): return strip(lambda x: 1+d*(-4*x*x+np.cos(t)*x+np.sin(t)*x**3), lambda x: d*(-8*x+np.cos(t)+3*np.sin(t)*x*x))
    for t in np.linspace(0, np.pi, 7): print('t=%.3f  signed b = %+.6f' % (t, fam(t)[1][1]))
    t = brentq(lambda t: fam(t)[1][1], 0, np.pi, xtol=1e-13); mu, b, Q = fam(t)
    print('zero t* = %.8f, b = %.1e, mu_2 = %.6f, next y-even = %.6f, F = %.6f, ratio %.5f' % (t, b[1], mu[1], mu[2], Q+F_at(mu, b, mu[1], (0, 1)), 2*(Q+F_at(mu, b, mu[1], (0, 1)))/Q))
