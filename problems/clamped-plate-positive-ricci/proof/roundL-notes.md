# M0 >= l/20 for every n >= 21, R <= pi/2
Notation: roundA/roundD notes. N = n+2, c = cot t, C = cos t, s = sin t, V = K/xi, l = w+a+c, beta = (V-n)/w, lt = beta+X-Nc, a = (nc-X)/xi^2, T = (w+c)lt+cX,
M0 = a(T-1)+c^2(lt-X)-(w+c), J = 2 xi w = (1+xi)R1+(1-xi)R2, r0 = (K-n)/N, rho0 = (K+n)/N, e = N/(N+2).
Used as given (round 1, parts A, D): X >= 0, lt >= 0, 2a >= beta, a > c, g: a(1+w^2) < V(w+c), K^2 >= 2n(n+1), X <= xi w, R2^2 <= K+n, and 0 < R1 < inf on (0,R).

## 1. Two new pointwise facts (PROVED by hand)
**F1.** If K >= 2n+2: y1 := (K-n)/R1+R1-Nc >= p0 R1, p0 = (2+N^2/(K-n))/(N+2) <= 1.
**F2.** y2 := (K+n)/R2-R2-Nc >= P R2, with P = P0 := (N/rho0-2)/(N+2) if rho0 >= n/4, and P = 1/(2 rho0) if rho0 < n/4.
- Put z = s/R1, p = y1/R1. Then p = dz/dC and s p' = 2C+Nz-p[2(K-n)z-nC]. At t = 0, p = p0.
- r0 tan t is a subsolution of the R1 equation when r0 >= 1, so R1 >= r0 tan t, that is z <= C/r0.
- At p = p0 the right side is (N(n+4r0)/(N+2))(C/r0-z) >= 0. So s(p-p0)'+[2(K-n)z-nC](p-p0) >= 0; the integrating factor behaves like t^{N+2} at 0, hence p >= p0.
- F2 is the same with K -> -K: s P' = Nz-2C-P[2(K+n)z-nC], z = s/R2. rho0 tan t is a supersolution, so z >= C/rho0. The right side at P0 is (N(4rho0-n)/(N+2))(z-C/rho0); at 1/(2rho0) it is C(n/(2rho0)-2).

## 2. Case I, K <= 2n+2: all by hand
- Section 1 of roundD with g = g0 (valid at every x, as r0 <= 1 and rho0 <= n/4) gives (K-n)/R1-Nc >= 2tau(2n+2-K)/(n+4) and (K+n)/R2-Nc >= 2tau(2n+2+K)/(n+4), tau = tan(t/2).
- Write lt = X+E, so beta = Nc+E. Weighted sum: E >= E0 = 4 tau eta(1-sigma), eta = (n+1)/(n+4) >= .88, sigma = VX/(w(2n+2)) in [0,K/(2n+2)]. Let b = w beta/n = V/n-1 >= sqrt2-1, m = X/w <= xi.
- a lt >= beta lt/2 >= (1/2)[.5858(n+1)sigma+2N eta(1-tau^2)(1-sigma)+16tau^2eta^2(1-sigma)^2] >= 4.7 (linear in tau^2; worst tau = 1, n = 21).
- As 1-1.05/4.7 >= .776 and c/a <= 2/N <= 2/23, it is enough that S = .776 w lt+cE+2cX >= 1.05(1+2/23) = 1.1414. Drop w X. S rises in E (beta w = nb fixed); put E = E0.
- With y = 1-tau^2, j = 2eta(1-sigma), Q = 2mbn/N, H = .776nb: S-(Q+j) = (1-y)j[4(H-Q)/(Ny+4(1-y)j)-1] >= 0, because 4(H-Q) >= 1.14n >= max(N,8). And Q+j >= 2(K-n)/N+2eta(1-K/(2n+2)) >= 1.328 (Q+j is linear in sigma; worst K = sqrt2 n, n = 21).

## 3. Case II, K >= 2n+2: reduction by hand
k = n/K < 1/2, zeta = xi K/N, u = J^2/(4K), r = R2/R1. Identities:
- (lt+X)J = (1+xi)R1(y1+xi R1)+(1-xi)R2(y2+xi R2);  lt J = (1+xi)R1 y1+(1-xi)R2 y2-(1/2)(1-xi^2)(R1^2-R2^2);
- lt = y1+(1-xi)[Om/(R1 J)-(R1+R2)/2], Om = (K+n)R1-(K-n)R2;  lt = beta-2c-xi^2 a;  beta J = 2(K-n xi).
- NT = beta(lt+X)+X^2+lt(Nw-lt).

(a) **T >= min(beta(lt+X)/N, V-n).** Clear if lt <= Nw. For Nw < lt <= beta+X, T is concave in lt at fixed w, X, beta and is >= V-n at both ends. V-n >= 23 is ample, so below T >= beta(lt+X)/N.
(b) **a lt >= 5.2.** r >= 1 (corrected after review R14; the old bound (K-n)p0/4 was wrong when P0 < 0): put F1, F2 in the second identity. With P = P0 the N^2 parts give, by Cauchy-Schwarz, lt J >= N^2 J^2/((N+2) beta J), since (1+xi)(K-n)+(1-xi)(K+n) = 2(K-n xi) = beta J. The rest is (2/(N+2))[(1+xi)R1^2-(1-xi)R2^2]+(1/2)(1-xi^2)(R2^2-R1^2) >= 0: it is >= 0 at r = 1 and its r^2 coefficient (1-xi)[(1+xi)/2-2/(N+2)] is > 0. So a lt >= beta lt/2 >= N^2/(2(N+2)) >= 10.5. With P = 1/(2 rho0) = N/(2(K+n)), at least half of the R2 part survives: a lt >= 5.29. r <= 1: certificate C1. Its cot bounds: NcR1 <= (K-n)+(1-p0)R1^2; Nc <= beta+X; and if R1^2 > (K-n)/(1-p0) then Nc < 2 sqrt((1-p0)(K-n)) (else R1, growing from 0, is still below the smaller root). From below: nc >= X+xi^2 beta/2. These with R2^2 <= K+n give u <= 9.
  *Large Y = (1-xi)/p0 >= 12, by hand.* Let t' = K(1-k)/(N^2/2+K(1-k)), x3 = xi^3, d = 1-r. Nc <= beta+X makes the g-form enough when u >= 1/24, and also when uY >= .69 t'x3/(1+xi). Otherwise the Om-form is enough if dY >= 2.76 t'x3/(1+xi)^2, and the average form if dY <= [(1+xi)-t'(1-xi)-.984(1-t')]/(1+xi). These two ranges overlap (linear in t'; at t' = 1 it is 2(1+xi) >= 2.76 xi^2).
(c) **w^2 > .51V.** By g, w+c > .51a, so (w+c)lt > 2.65 and M0-l/20 >= a[(1-1.05/5.2)2.65-2.1] > 0.
(d) **w^2 <= .51V.** M0-l/20 >= a[(1-max(1.05/(a lt), c/a))T-1.05(1+c/a)], and c/a <= (2/N)(1+X/beta) <= .176.
  - zeta >= 1: T >= 1.59 is enough. Minimise beta(lt+X)/N over (1+xi)R1/J. If rho0 < n/4: T >= 2(1-k xi)/[(1+xi)/A+(1-xi)/B], A = e/(1-k)+zeta, B = 1/(2(1+k))+zeta. If rho0 >= n/4: T >= e(1-k xi)(zeta+1/(1+k)), using X >= 0 when the free minimum lies outside. Certificate C3 for zeta <= 4; both are > 2 for zeta >= 4.
  - zeta <= 1: J^2 <= 2.04 zeta N. Certificate C2, with h = (r-1)/k. X >= 0 gives h <= 4.6; for h <= -8 the Om-form gives T >= 3.9 by hand.

## 4. The certificates (`l-cert.py`; outward-rounded intervals, mean-value form, bisection)
| Part | Variables | Boxes evaluated | Left open |
|---|---|---|---|
| C2 | nu, k, zeta, h, J^2/(2.04 zeta N) | 33,913 | 0 (COMPLETE) |
| C3 | nu, k, zeta | 613 | 0 (COMPLETE) |
| C1 | k, t1 = 2K/(N^2+2K), Y, r, u; t1 in [0.25, 0.5] | 81,921 | 0 (COMPLETE) |
| C1 | k, t1 = 2K/(N^2+2K), Y, r, u; t1 in [0.0, 0.25] | 123,513 | 0 (COMPLETE) |
| C1b | nu, t1 >= 1/2, Y, r, u | 85,811 | 0 (COMPLETE) |

Total under a minute on a quiet machine. Run: `l-cert.py C1 100 0 .25`, `C1 100 .25 .5`, `C1b 100`, `C2 50`, `C3 40`. Only t1 <= 1/2 is needed in C1; C1b covers the rest.
