# T(R) past the hemisphere, n = 5

Curvature 1, n = 5 only. a = sV, N = n+1, k = V+1-2cw. Other notation and the radial setting: [half-note.md](half-note.md), sections 2.4, 2.5 and 6.

## 2. Lemma T1: two different weights are enough (PROVED by hand)
Let b, L, D, y > 0, KK' = 2yH', H' = D/f^2 > 0, H(0) = 0. Let Z = y'/H'. Suppose
(i) theta >= g^2, y'-theta H' > 0 and y'-theta H'-theta' H/2 > 0 on (0,R);
(ii) Z(tau) >= g(t)^2 for all t <= tau < R.
Then KK(r)-KK(t)-2y(t)(H(r)-H(t)) >= g(t)^2 (H(r)-H(t))^2 for all r, t.
- r > t: the r-derivative of left minus right is 2H'(r)[y(r)-y(t)-g(t)^2(H(r)-H(t))] >= 0 by (ii).
- r < t: Phi(tau) = KK(r)-KK(tau)+2y(tau)Delta-theta(tau)Delta^2, Delta = H(tau)-H(r). Phi(r) = 0 and Phi' = 2Delta[y'-theta H'-theta' Delta/2]. The bracket is linear in Delta in [0,H(tau)] and positive at both ends by (i). So Phi(t) >= 0, and theta >= g^2.
The other facts in T(R) (added after R17): V, L > 0 give y > 0, so KK' = 2yH' > 0; (i) gives y' > theta H' >= 0; V, W > 0 in the closed edge box give h > 0.
So the increasing weight theta0 is needed only for r > t, and there only through (ii).
**How (ii) is certified.** Choose t*. On [t*,R): w > 0, w+2c > 0, M0 > 0, theta0 > g^2. Then theta0 increases and g(t)^2 <= theta0(t) <= theta0(tau) < theta(tau) < Z(tau) for t* <= t <= tau. On [0,t*]: g(t)^2 <= min(theta0(t*), inf over [t,t*] of Z); with the line before, this gives (ii) for t <= t*, both for tau <= t* and tau > t*. M0 and w > 0 are never needed on [0,t*].
Also y l - theta l^2/f^2 = k(1-q/n), so k > 0, q < n and theta >= g^2 give y > g^2 H.

## 3. Two parameters only
For fixed n the profile depends on R alone. With z = 1-cos t, zR = 1-cos R, F_lam = sum c_j z^j, c_{j+1} = c_j (j^2+4j+lam)/((j+1)(2j+5)):
U = F_K(z)/F_K(zR) - F_{-K}(z)/F_{-K}(zR); K = K(zR) is the zero of the clamped determinant.
Put p = -U_z, r = (Lap U)_z, sigma = z(2-z), C = 1-z. Then w = sin t W, W = -p_z/p; V = r/p; a = A/sin t, A = Ur/p^2; X = -sin t r_z/r. Smooth at the centre. At the edge U/eta^2 and p/eta (eta = zR-z) are used, and every inequality is scaled so that it stays strict at eta = 0 and at z = 0. So **the centre and edge limits of T(R) are inside the closed boxes.**
Scaled forms E2 = n l^2 sigma e^2 (y'-T1 D), E3, E4 (theta-g^2), E0 (theta0-g^2), D, b, M0: checked in t-sym.py by exact rational evaluation at 12 random points each, all 0. Review R17 gave the full symbolic proof (review-round17/sym.py, sym2.py).

## 4. The certificate (t-box.py, log t-log.txt)
Outward-rounded intervals (class copied from the reviewed d-boxes.py), mean-value form in (z/zR, zR) or (eta, zR). Series tails bounded by a geometric majorant; edge expansion of order 14 with integral remainder.
- K: sign change of the determinant at every slice end; its K- and zR-derivatives keep their sign on each slice, so there is one curve K(zR). At the lower end of every chunk in t-log.txt (the hemisphere is the first), [../code/joints6.py](../code/joints6.py) certifies that the root bracket printed there holds the **first** zero. Inside a chunk continuity then keeps it the first value: the roots are eigenvalues of a self-adjoint radial problem, each simple because F_K(zR) > 0, and never 0, so their order cannot change (reason added after R17).
- On all of [0,R]: U, P, V, L, k, n-q, b, D, E2, E3, E4 > 0. On [t*,R]: also W, W2, E0, M0 > 0. Then (ii) by integrating the log-derivative of f^2 outward-rounded.
| -cos R | slices | cells | open | smallest relative margin in (ii) on [0,t*] |
|---|---|---|---|---|
| 0 to .48, 9 parts | 370 | 38,372 | 0 | .033 |

58 s on 3 processes. Run every line of the log as: t-box.py zRlo zRhi slices.
Beyond the needed range: .48 to .52 (fraction .884) also closed, but with an earlier tolerance setting, so it is COMPUTED, not claimed.
