# n = 5, a whole range of fractions

Notation and steps not repeated here: [roundO-notes.md](roundO-notes.md). rho = pi - R is the radius of the complement of the cap; fraction = V(R)/V(pi).

## Statement
**Candidate Theorem P.** For n = 5 and every fraction from .806 up to 1 (1 excluded): every smooth open Omega in the round S^5 has Lambda(Omega) >= Lambda(cap of the same volume), equality only for a cap.
Inputs, all CITED: Kristaly's two-cap theorem, Faber-Krahn, Talenti, Levy-Gromov, first eigenfunction of a cap positive (so radial). T(R) is not used. Theorem I3 is not needed: section 6 covers the end near 1.

## 1. Lambda is almost Lambda* (PROVED by hand)
Suppose Lambda <= Lambda*. From the proof of (1'), with g as in roundO: 1/Lambda <= int(z-c)^2 <= 1/Lambda* + g^2 + 2c int z-, and int z- <= V^(1/2) g. So
  1/Lambda <= 1/Lambda* + e0,  e0 = g^2 + 2 c_hi V^(1/2) g.
Lambda is pinned; roundO only used Lambda >= lam1^2.

## 2. A better h (PROVED by hand)
Only -h'' >= (Lambda+J'j')^2/G1 is needed; h may be more concave. So on [0,z1], with y = z/c, take the largest h' the tolerance allows:
  h'(z) = [p(k-Lambda z)^2 + r z(k-Lambda z)]/eta - (r + 10e0'^2/Lambda^2) eta,   eta = (1+th) k T(nu),   (2e0' = Lambda^2/G1 as in roundO)
so (b) of roundO holds with equality. Two conditions replace it: at z1, h' >= 2e1(c-z1) + Jm(r+D) (room for the kink); and the slope, linear in y, is steep enough at y = 0 and y = q. For z < 0 as before with B = h'(0), about p k^2/eta.
Also: |u| > eta gives |u| <= (1+1/th)e-, so A- = (1+1/th)^2 (B/eta + r + 10e0'^2/Lambda^2); p = .4 - x costs 1.6 -> .6 + .04/x in front of delta^2; t up to .6 is allowed, since .2s + J'j lies between .2s and (.2-t)s.
Effect at 9/10: ratio in (d) from 3.9 to about 50.

## 3. Lower bounds for c (PROVED by hand)
**Spectral gap.** phi = z+ - c has mean 0, X = ||phi||^2 <= 1/Lambda*, and X >= 1/Lambda* - e0 by section 1. The chain of H1 gives X <= int (u 1_P)* w <= ||w||, w in H^2_0(cap) radial, -Lap w = phi*, ||Lap w||^2 = X. Expand w in the radial clamped eigenfunctions of the cap; Lambda_2 = second radial value. Then
  ||phi* - th (z_cap - c_cap)|| <= [e0 Lambda_2/(Lambda_2 - Lambda*)]^(1/2) =: err,   1 >= th^2 >= (1-Lambda* e0)^2 - Lambda*^2 e0/(Lambda_2 - Lambda*).
(th > 0: both functions decrease and have mean 0.) As phi* >= -c, averaging over E = {r > r1}: c >= th avg_E(c_cap - z_cap) - err |E|^(-1/2). Best r1 taken. With u_cap = b(I/I_R - J/J_R): c_cap - z_cap = (b/K)(J/J_R + I/I_R).
**Poincare.** Extend z+ by 0 to S^5: ||z+||^2 - (cV)^2/|S^5| <= (1/5) int|grad z+|^2 = (1/5) int u z+ <= ||z+||/5. With x = (1/Lambda* - g^2)^(1/2) > 1/5: c >= [x(x-1/5)|S^5|]^(1/2)/V. Free of delta; used near fraction 1.
Then U1 as in roundO with the new k_lo = Lambda_lo c_lo.

## 4. Two-cap step on boxes (PROVED by hand + certificate p-cap.py)
K = K*(R), D = p^2 - q^2, p = -J'/J, q = I'/I, S(v) = int_0^v (D(a)-D(b)). Put b = R - y, w = 1/p, M = -(p+q), M(y=0) = 0:
  dw/dy = K w^2 - 4cot(b) w + 1 (regular where J = 0),   dM/dy = 2K + (4cot b + q - p)M,   D(b) = (q-p)M.
Hence (M sin^4 b)' = 2K sin^4 b + (q-p)M sin^4 b, so **M >= 2K v/sin^4 b** and D(b) >= 2K v q(b)/sin^4 b as long as J(b) < 0.
Start: D(a) <= C a^4 on (0,a0], D(b) >= m v, so S < 0 from v^(1/5) = const C/m on. Then validated steps show D(a) < D(b) until half the volume or J(b) >= 0.
**K >= 4 and K = 3:** p and q increase in K (between poles), so they are evaluated only at the end points of K boxes, never equal to 3 or 4; for K > 4 the second solution uses cosh, sinh. K*: sign of p+q at R, between the first two Dirichlet values (one zero of J on (0,R]).

## 5. Boxes in R (p-rad.py, p-close.py, p-run.py)
Torsion, Green operators, 1/lam1, 1/Lambda* increase with R. So for R in [Ra,Rb] upper bounds use Rb, K <= K*(Ra), lam1 >= lam1(Rb), V in [V(Ra),V(Rb)].
**Rounding (now proved, given IEEE arithmetic):** grid values of V and sin come from 75-digit intervals, rounded outward. Every sum has nonnegative terms, so m terms cost a relative error below 1.01 m 2^-53; each product, quotient and root 2^-53. The factors in p-rad.py are larger. The conditions themselves are re-checked in interval arithmetic on whole (Lambda,k) cells.
Result (p-check.py): 78 boxes from rho = 1.171 (fraction .80595) to rho = .03 (fraction 1 - 4.124e-9), no gaps, smallest ratio in (d) 1.208 (a wide box, not a limit), 1042 s of computing. Section 6 covers rho <= .03.
Sizes: boxes were .0004 to .07 wide in rho (relative). Measured before the run: about 65 boxes of 8 to 17 s.
| fraction | share nu/V | c_lo (cap value) | U1 (cap max u) | ratio (d) |
|---|---|---|---|---|
| .81 | 2.1e-8 | .254 (.419) | 6.0 (2.68) | 2.7 |
| .82 | 1.4e-8 | .269 (.435) | 5.9 (2.63) | 4.2 |
| .90 | 1.6e-10 | .446 (.637) | 5.5 (2.21) | 51 |
(narrow boxes; cap values floating)

## 6. The end: all rho <= .03 (PROVED by hand; constants by p-end.py in interval arithmetic)
Only K <= K1 = K*(rho = .03) = .4714 is used (Lambda* decreases with rho).
**Two caps.** On [0,pi/2]: V/sin^4 <= 3r/8, J >= 1 - 3 pi^2 K/64, so p <= c_p K r, q <= 3K r/8. From (p-q)' = -4cot(p-q) + p^2 + q^2: p - q <= (c_p^2 + 9/64)(3/8) K^2 r^3. So D(a) <= C K^3 v^(4/5).
 q(b) >= K/(sin^4 beta (m0 + K(cot beta + cot^3 beta/3))), beta = pi - b, m0 = I(pi/2)/(V/2) bound. With section 4: D(b) >= 2K^2 v/W(sin beta), W(s) = m0 s^8 + K(s^7 + s^5/3).
 beta >= 2rho: v >= (29/30)V(beta), and D(a) < D(b) is a one-variable inequality, checked on 400 intervals. (b slightly below pi/2 falls under the last interval, where sin is replaced by 1.) beta <= 2rho: W <= const rho^5, so S < 0 once v^(1/5) >= N rho^5. Hence **T(nu) <= T1 rho^10.**
**Closing.** tau <= C rho^-3, 1/lam1 <= tau, k <= C rho^-3, U1 <= C rho^-6, c >= const (Poincare). With t = .02, q = 1/2, kap = 4, W = U2, th = 1, everything needed is at most of order rho^-9, while h'(0) is of order rho^-10. Multiplied by rho^9, one side does not increase and the other does not decrease in rho, so the check at rho = .03 is enough. Ratios there: 2.6e7 (kink), 5.9e5 (d).

## One further condition
Section 2 also needs r <= .2 Lambda; p-close.py enforces it.
