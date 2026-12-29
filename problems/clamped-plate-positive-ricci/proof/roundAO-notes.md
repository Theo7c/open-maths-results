# the C1 side with 1/n as a continuous variable
nu = 1/n (mu = nu/(1-nu)); zeta = sqrt(n) cos t, y = zeta at the edge (y = 0 hemisphere, y = -1.2265 at V = .89, nu = 0); k = K/n; a = 1/zeta^2; sigma = 1-nu zeta^2; G u = sigma u''-zeta u', G I = kI, G J = -kJ, both regular at the pole.

## 1. Forms regular at nu = 0 (ao-lib.py)
E = zeta-y replaces e. All forms of aa-box.py become polynomial in nu, no 1/n left. E4 = theta-g^2 is computed after division by nu, so it is the quantity n(theta-g^2) and stays positive at nu = 0. FLOAT check at n = 12, two points: every ratio to the reviewed aa-box.forms is a pure power of nu (V has another normalisation).
**The sweep also degenerates at nu = 0:** theta0 = g^2 there, so (ii) has margin 0 at t*. Repair (PROVED, from Lemma T1's argument): check the monotone conditions (W, W2, E0, M0 > 0, E4 > 0) a little further, to t1 = t*+.3 in zeta. For zeta(t) <= t1 they give g^2(t) <= theta0(t) <= theta0(tau) < Z(tau). The sweep is then needed only for zeta(t) >= t1, still against theta0(t*).

## 2. Lemma O1 (PROVED by hand): I and J from zeta = 1.1 to the pole, all nu
v_j = u^(j) solves sigma v''-(1+2j nu)zeta v' = k_j v, k_j = k+j+j(j-1)nu (for J: -k in place of k). With h_j = -zeta v_(j+1)/v_j:
  h_j = k_j / (1+2j nu + a sigma h_(j+1)).
If k_j > 0, v_j and v_(j+1) have opposite signs at the pole and, by the maximum principle, on all zeta > 0; at nu = 0 use the decaying solution. So 0 <= h_j <= k_j/(1+2j nu). This holds for all j for I and for j >= 2 for J (k < 2). Start at j = 110 with that bound, go down to j = 36, freeze the ratio theta = h_36/bound, then carry derivatives. Uniform in nu, valid at the pole and at infinity. It replaces Lemma K3 here, which is not sharp enough for the forms (relative error below a is needed).
part G's Lemma G1 (J >= 20 kept, as its proof needs) with exact log-derivatives d/dnu log(k_j/k_(j+1)) = -j(2k+j+1)/(k_j k_(j+1)): the interval for dk/dnu shrank about 20 times.

## 3. Far zone zeta >= X, all n at once (PROVED by hand, enclosures in boxes)
Variables a in [0,1/X^2], t = nu zeta^2 in [0,1], rho = |(I/I_R)/(J/J_R)| in [0,rho(X)], nu = ta inside the box. W = om/zeta, A = zeta al, L = zeta lam, F2 = zeta^2 Phi: all forms are regular on this compact set.
zeta dlog Phi/dzeta = psi vanishes at a = rho = 0 for every t. So psi = a psi_a + rho psi_rho, and with kap = min(h_0(I)-h_0(J)) > 0:
  |log Phi - log Phi(X)| <= max|psi_a|/(2X^2) + max|psi_rho| rho(X)/kap.
On the boxes this is at most about .11. The same bound gives c* up to the pole.

## 5. Two caps for all nu (ao-cap.py)
All points have |zeta| <= 1.5, so part G's series and its volume formulas suffice; the second cap comes from equal volumes with derivatives in (a,y,nu). Test: J(b) >= 0 or h(a)+h(b) < 0, multiplied by J(b) to remove the pole. 40 cells per box.
