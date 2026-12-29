# higher n

Notation: a = 2/n, m = n-1, rho = pi - R, V_T = V(pi), T = T(nu), nu a bound of |{u<0}| from the two-cap step. Other notation and steps not repeated here: [roundO-notes.md](roundO-notes.md), [roundP-notes.md](roundP-notes.md).

## Statement
**Candidate Theorem W.** For n = 6 and every fraction from .87 up to 1 (1 excluded): every smooth open Omega in the round S^6 has Lambda(Omega) >= Lambda(cap of the same volume), equality only for a cap. Inputs CITED: Kristaly's two-cap theorem, Faber-Krahn, Talenti, Levy-Gromov, first eigenfunction of a cap positive. T(R) not used. Certificates: 81 boxes from fraction .86899 to 1 - 1.2e-10 (section 4), and section 5 for the rest.

## 1. Constants for general n (PROVED by hand; same steps as roundO/P with 2/n for .4)
j, h, J as before. t, q, kap, th, W, x free, 0 < q < 1; k at its upper end in G [R22]; r^ = t(1/q-1) < 1, p = 2/n - x > r^, 0 < sg < p - r^. C0 = 1-2a.
- **delta terms.** The coefficient of delta is C0 s + J'j. For z >= 0 it lies between C0 s and (C0-t)s; for z < 0 between C0 s and (C0+r^)s. So the cost is C_d delta^2, C_d = 1 - a + C^2/(4x), C = max(|C0|, t-C0, C0+r^).
- G = 2(n-1) - tk(1-q)/W > 0; (a) Lambda (1+t)^4/G^2 < 4t(p+t).
- z < 0, u < 0: (Lambda^2/G)|z||u| <= sg Lambda^2 z^2 + Lambda^2 u^2/(4 sg G^2), and p s^2 - r^ Lambda|z|s - sg Lambda^2 z^2 >= p k^2. So with q2 = r^ Lambda + Lambda^2/(4 sg G^2) and eta = (1+th)kT: B = h'(0) = pk^2/eta - q2 eta.
- Room at z1: [p(1-q)^2 + r^ q(1-q)]k^2/eta - q2 eta > k(1-q)Lambda(1+t)^2/G + Jm Lambda t/q. Slope of h' at y = 0 and y = q: k(2p-r^)/eta and k(2p(1-q) - r^(1-2q))/eta > Lambda/G.
- A+ = (Lambda(1+t)^2/G)^2 (1+1/kap)^2/(4p), A- = (1+1/th)^2(B/eta + q2) with pk^2/eta for B.
- **(d)** tau_N 2 Lambda k [C_d + A+/lam1^2 + 2A- T^2(1+g^2 kf)] + k kf^(1/2) < B - r^ Lambda Jm. (tau_N: section 2.)

## 2. Three improvements (PROVED by hand)
g, kf = 1/(1/Lambda* - g^2), Y = ||u|| on N as in roundO.
1. **Y is small.** (1') is ||delta||^2 + Lambda^2 Y^2/kf <= 2 Lambda k int z-, and int z- <= |N|^(1/2) g Y. Hence Y <= 2c |N|^(1/2) g kf. So the e0 of roundP section 1 improves to e0 = g^2 Y^2 + 2c |N|^(1/2) g Y: quadratic in g, before it was linear. (n = 6, .9, floating: Lambda e0 from .041 to 1.8e-5.)
2. **N is small.** z+ - c = -c on N, so its decreasing rearrangement phi* equals -c on the last |N| of the volume. Section 3 of roundP gives ||phi* - th(z_cap - c_cap)|| <= err. Therefore th^2 int over the last |N| of (z_cap - mean)^2 <= err^2. The integral grows with the set, so any e with th^2 int_(last e) (z_cap - mean)^2 > err^2 has |N| < e. Iterate with item 1, starting at |N| <= V. (Lower bound for the integral: dz_cap/dvol = -flux/sin^(2m), flux(r) = int_(B_r) u_cap from below; the part of the volume lost by rounding or box width is cut out, which only lowers the integral.) A bound of |N| was not available before.
3. **tau becomes tau_N** = int_0^R min(V,|N|)/sin^m = sup of G*(1_ball(|N|)), since int_N G Theta = int Theta G 1_N (Talenti). (n = 6, .9: from .84 to about .1.)
Items 1 to 3 would also raise the ratios in Theorem P (.82: from 4.2 to 54, w-try.py) but not its lower end, which condition (a) sets.

## 4. Certificate for n = 6 (w-lib.py, w-run.py)
- **Radial functions.** With x = sin^2(r/2), Lap F = -mu F has F = sum c_k x^k, c_(k+1) = c_k (k^2+(n-1)k-mu)/((k+n/2)(k+1)). For mu = -K all c_k > 0. For mu = K < n: J = 1 - P, all coefficients of P positive. So every sum has positive terms (relative rounding <= (10N+20)2^-53) and a geometric tail. No split into odd and even n. Needs K* < n.
- K* is bracketed between two doubles by the signs of J(R) and p+q; a hypergeometric root is used as a guess only. Lambda_2 >= n^2, because J has at most one zero for K <= n.
- **Two caps on boxes in R:** as roundP section 4 with (n-1)cot b; M >= 2Kv/sin^(n-1) b. Start: D(a) <= C a^4, a^4 <= (nv)^(4/n)(1+...), so S < 0 once C n^(4/n) v^(4/n)/(1+4/n) < (lower slope of D(b)) v/2. New: on short steps D(a) >= D(b) is allowed as long as the proved upper bound of S stays negative.
- Then c (spectral gap or Poincare with 1/n), U1, |N|, tau_N; parameters by random search, all conditions of section 1 re-checked in interval arithmetic for both halves of the c range.
- Rounding: as in roundP section 5 (volumes and sines from 60-digit intervals, sums of nonnegative terms).
- **Result (w-check.py):** 81 boxes from R = 2.0387 (fraction .86899) to rho = .03 (fraction 1 - 1.14e-10), each box starting at the exact double where the last one ended; smallest ratio in (d) 1.019 (first box, near the limit), 1630 s of computing. Section 5 covers rho <= .03. Logs w-log6-1, -2, -4, -5.

## 5. The end, n = 6, all rho <= .03 (PROVED by hand; constants by w-end.py in interval arithmetic)
All upper bounds are monomials C rho^e valid for every rho <= rho1; adding uses rho^e2 <= rho1^(e2-e1) rho^e1.
- **K* -> 0:** test function 1 - g, g = ((n-2)/2)(X0/X)^((n-4)/2) - ((n-4)/2)(X0/X)^((n-2)/2), X = sin^2(beta/2), beta = pi - r; g = 1 and g' = 0 at beta = rho. Here Lap X^(-al) = al X^(-al-1)[(al+1-n/2) + X(n-1-al)], which gives |Lap g| <= A X0^((n-4)/2) X^(-(n-2)/2) max(1, (n/2+1)X), A = (n-2)(n-4)/4, and Lambda* <= kappa rho^(n-4).
- **Two caps** as in roundP section 6: V/sin^m <= k0 r on [0,pi/2], k0 = V(pi/2)/(pi/2), because V/(r sin^m) = int_0^1 (sin(rs)/sin r)^m ds increases; D(b) >= 2K^2 v/W with W = m0 s^(2m) + K sum c_p s^(2m-p), s = sin beta, from int sin^-m <= sum c_p s^-p. It gives nu <= const (K^2 rho^n)^(n/(n-4)), T <= const rho^(4(n-2)/(n-4)).
- **Closing:** tau, 1/lam1, k/Lambda <= C rho^-(n-2); U1 <= C Lambda rho^(-2(n-2)); c >= const rho^(-(n-4)/2) (Poincare). For n = 6 the main side of (d) grows like rho^-8 and the losses at most like rho^-6.
- Result: passes for rho <= .03: K* <= .1648, ratios 171 (room at z1) and 1.418 (d). It fails at rho = .04.
- n = 7: the powers are rho^(-20/3) against rho^-6; true in the limit, but the constants fail at every rho tried (.05 to .003). Using |N| (section 2) in the endgame should repair this; not done.
- The same script passes at n = 5, rho <= .03 (ratio 7.2e5), an independent route to section 6 of roundP.
