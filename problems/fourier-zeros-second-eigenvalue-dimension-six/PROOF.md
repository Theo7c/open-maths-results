# A convex balanced body in R^6 with kappa > sqrt(lambda_2)

Status: candidate counterexample. Complete written proof by an AI; reviewed by AI only (see [README.md](README.md) and records/). Not peer reviewed, not formally verified. Labels: everything below is argued in full (PROVED) unless marked CITED or COMPUTED. No step rests on a computation beyond hand-size arithmetic.

**Theorem.** There is a bounded convex open set K in R^6 with K = -K such that kappa(K) > sqrt(lambda_2(K)). So Conjecture 2.3 of Benguria-Levitin-Parnovski is false for d = 6.

## 0. Notation and standard facts

- Points of R^6: (x', z), x' in R^5; frequencies (xi', zeta). B = unit ball of R^5, S^4 its boundary. <f> = mean of f over S^4.
- j = first positive root of sin x = x cos x. Since (sin x - x cos x)' = x sin x, this function is positive on (0, j), with j in (pi, 2pi), and negative on (j, 2pi]. Numerically 4.493 < j < 4.494. Also cos j = -1/sqrt(1+j^2) = -0.2172... < 0.
- lambda_1(B) = j^2, with radial eigenfunction (CITED, standard; j = j_{3/2,1}).
- For even l put Lam_l(rho) = 3 sqrt(pi/2) J_{l+3/2}(rho) / rho^{3/2}. **Funk-Hecke** (CITED, standard): for a spherical harmonic f of even degree l on S^4 and e in S^4,

      < f(n) cos(rho e.n) >_n = (-1)^{l/2} Lam_l(rho) f(e).                      (1)

- Lam_0(rho) = 3 (sin rho - rho cos rho)/rho^3. So Lam_0 > 0 on [0, j), Lam_0(j) = 0, and j Lam_0'(j) = 3 sin j / j = 3 cos j < 0.
- For even l >= 2, Lam_l(j) > 0, since j_{nu,1} increases with nu (CITED). Put D_l = j Lam_l'(j)/Lam_l(j). From x J_nu' = nu J_nu - x J_{nu+1}, D_l = l - j J_{l+5/2}(j)/J_{l+3/2}(j). From J_{nu-1} + J_{nu+1} = (2nu/x) J_nu with nu = l + 3/2 and J_{nu-1}(j) >= 0, the subtracted term lies in (0, 2l+3). Hence

      -l-3 < D_l < l.                                                              (2)

- |J_nu(x)| <= (x/2)^nu / Gamma(nu+1) gives Lam_k(j) <= C 3^k/k!, which is smaller than any power of 1/k.

C denotes an absolute constant that may change; o(1) refers to k -> infinity through even integers and is uniform in all other variables.

## 1. Reduction to sections

Let K_t, 0 <= t <= 1, be compact convex sets in R^5 with K_t = -K_t and K_1 = {0}, with support functions h_t(n), and suppose that for each n the function t -> h_t(n) is concave and nonincreasing on [0,1]. Then t -> h_{|t|}(n) is concave on [-1,1], so (1-a)K_s + aK_t is contained in K_{|(1-a)s+at|}, and for every H > 0

    K^H = interior of {(x', z) : |z| <= H, x' in K_{|z|/H}}

is convex and balanced. Let g(t, xi') = |S^4|^{-1} int_{K_t} cos(xi'.x') dx'. Then

    int_{K^H} cos(xi'.x' + zeta z) = 2H |S^4| F(zeta H, xi'),   F(sigma, xi') = int_0^1 cos(sigma t) g(t, xi') dt.

**Lemma 1.** Suppose rho_1 > sqrt(lambda_1(K_0)), F(sigma, xi') > 0 for all real sigma and all |xi'| <= rho_1, and K_t contains (1-t)K_0 for all t. Then kappa(K^H) >= rho_1 > sqrt(lambda_2(K^H)) for all large H.

*Proof.* (kappa may be infinite, which does no harm.) A real zero (xi', zeta) has |xi'| > rho_1, so |(xi', zeta)| > rho_1; this holds for every H. For 0 < delta < 1, K^H contains the two disjoint cylinders (1-delta)int K_0 x (0, delta H) and (1-delta)int K_0 x (-delta H, 0). By min-max, lambda_2(K^H) <= lambda_1(K_0)/(1-delta)^2 + pi^2/(delta H)^2. Choose delta small, then H large. QED

## 2. The double cone over B

For K_t = (1-t)B write g_0, F_0; they depend on xi' only through rho = |xi'|.

**Lemma 2.** F_0(sigma, rho) > 0 for all real sigma and 0 <= rho <= j.

*Proof.* With s = 1-t we have g_0(t) = int_0^s tau^4 Lam_0(rho tau) dtau, so -dg_0/dt = q(s), where

    q(s) = s^4 Lam_0(rho s) = 3 s (sin rho s - rho s cos rho s)/rho^3.                (3)

Since g_0(1) = 0, integrating by parts gives F_0 = (1/sigma) int_0^1 sin(sigma(1-s)) q(s) ds. Put r = rho^2, u = sigma^2 and c(z) = cos sqrt z, an entire function. Direct differentiation gives q(s) = 12 (d/dr)^2 cos(s sqrt r), and (1/sigma) int_0^1 sin(sigma(1-s)) cos(rho s) ds = (c(r) - c(u))/(u - r). Differentiating this quotient twice in r,

    F_0 = 24 y(r,u),   y(r,u) = [T(u;r) - c(u)]/(u-r)^3,                              (4)
    T(u;r) = c(r) + c'(r)(u-r) + c''(r)(u-r)^2/2.

The cases r = 0, u = 0, u = r follow by continuity.

*Signs.* For x = sqrt z, c''(z) = (sin x - x cos x)/(4x^3) and c'''(z) = -psi(x)/(8x^5), with psi(x) = (3-x^2) sin x - 3x cos x. Here psi(0) = 0 and psi'(x) = x(sin x - x cos x), so psi increases on [0,j] and decreases on [j,2pi]. As psi(5.7) > 1.96 > 0, psi > 0 on (0, 5.7]. Also c'''(0) = -1/120. So c''' < 0 on [0, U], U = 5.7^2 = 32.49.

*Case u <= U.* Here r <= j^2 < 20.2 < U. Taylor's formula gives y = -c'''(z)/6 for some z between r and u (z = r if u = r). So y > 0.

*Case u > U.* dT/dr = c'''(r)(u-r)^2/2 < 0 on [0, j^2], so T(u;r) >= T(u;j^2). Now c''(j^2) = 0 and c'(j^2) = -sin j/(2j) = -cos j/2, so

    T(u;j^2) = |cos j| ((u - j^2)/2 - 1) > (12.29/2 - 1)/sqrt(21.2) > 1.11 > 1 >= c(u).

Since u > r, y > 0. QED

By (3), g_0'''(0) = -q''(1) = -(9 rho^2 sin rho + 3 rho^3 cos rho)/rho^3. At rho = j this equals -12 cos j > 0.   (5)

## 3. The perturbed family

Let k be a large even integer. Fix p in S^4 and let Y be the zonal harmonic of degree k with pole p, Y(p) = 1. Then |Y| <= 1, <Y> = 0, and

    m := <Y^2> = 1/dim H_k = 6/((k+1)(k+2)(2k+3)) >= c k^{-3}

(addition formula, CITED). Put

    mu = k^{-4},   eps = k^{-12}.

**Derivative bounds.** On a great circle a polynomial of degree D is a trigonometric polynomial of degree at most D. By Bernstein's inequality (CITED) its gradient and Hessian on S^4 are bounded by D and D^2 times its sup norm. So |grad Y| <= k and |Hess Y| <= k^2.

**The correction W.** Y^2 is an even polynomial of degree 2k. Let (Y^2)_l be its component in degree l. Put

    W = eps mu * sum over even l, 2 <= l <= 2k, of a_l (Y^2)_l,
    a_l = 4 + D_l - k(k+3) + l(l+3)/2.                                               (6)

By (2), |a_l| <= C k^2. Also sup|(Y^2)_l| <= (dim H_l)^{1/2} <Y^4>^{1/2} <= C k^{3/2}. There are k terms, so |W| <= C eps mu k^5. W is even.

**The sections.** Let K_t = (1-t) C_t, where C_t has support function

    phi_t(n) = 1 + eps Y(n) + t b(n),   b = 2mu + (mu+eps) Y - W.                    (7)

For large k:
- mu/2 <= b <= 4mu, because eps + |W| = o(mu).
- phi_t = 1 + p_0 + t p_1 with p_0, p_1 smooth, even, and together with their first and second derivatives at most C mu k^2 = C k^{-2} = o(1). (For W: C eps mu k^5 (2k)^2, far smaller.) So Hess phi_t + phi_t I is positive definite, and phi_t is the support function of a smooth convex body C_t = -C_t.
- h_t = (1-t)(1 + eps Y + t b) has second t-derivative -2b < 0, and its derivative at 0 is -v with

      v = 1 + eps Y - b = 1 - 2mu - mu Y + W > 0.                                    (8)

  So h_t is concave and decreasing, and K_1 = {0}.
- h_t >= (1-t) h_0, that is, K_t contains (1-t)K_0.

Thus section 1 applies. Note that h_0 = 1 + eps Y.

**Formulas for g.** The point of the boundary of C_t with normal n is x_t(n) = phi_t n + grad phi_t, and the surface element is J_t(n) dn, J_t = det(Hess phi_t + phi_t I). The map (tau, n) -> tau x_t(n) on (0,1] x S^4 covers C_t minus 0 once, with Jacobian tau^4 phi_t J_t. Hence

    g(t, xi') = (1-t)^5 Phi(t, (1-t) xi'),
    Phi(t, eta) = < phi_t J_t int_0^1 tau^4 cos(tau eta.x_t(n)) dtau >.              (9)

phi_t, x_t and J_t are polynomials in t of degree at most 4 whose coefficients are within o(1) of those for phi = 1, uniformly in n. So Phi -> Phi_0 (the same for the ball) with all derivatives in (t, eta), uniformly for 0 <= t <= 1, |eta| <= 5. Therefore, uniformly for |xi'| <= 5,

    g -> g_0 in C^4([0,1]) as functions of t,   and   g = g' = g'' = g''' = g'''' = 0 at t = 1.   (10)

Put S(xi') = -(dg/dt)(0, xi'). The boundary point of K_0 with normal n moves with outward normal speed -v, so

    S(xi') = < v J_0 cos(xi'.x_0(n)) >.                                              (11)

As v -> 1, J_0 -> 1 and x_0(n) -> n uniformly, S(rho e) -> Lam_0(rho) and dS(rho e)/drho -> Lam_0'(rho), uniformly for rho <= 5 and e in S^4.   (12)

## 4. The key estimate: S at |xi'| = j

**Lemma 3.** S(je) = (1 + o(1)) j|Lam_0'(j)| eps mu m, uniformly in e in S^4.

*Proof.* Write E(n) = cos(j e.n), and dE = -j (e.n) sin(j e.n), the radial derivative at |x| = 1 of cos(j e.x). Since h_0 = 1 + eps Y, x_0 = n + eps(Yn + grad Y) and J_0 = 1 + eps(4Y + Lap Y) + O(eps^2 k^4). Hence

    J_0 cos(je.x_0) = E + eps T + R,   |R| <= C eps^2 k^4,
    T = E (4Y + Lap Y) + Y dE + grad E.grad Y,   |T| <= C k^2.

Insert (8):

    S(je) = <vE> + eps(1-2mu)<T> - eps mu <YT> + eps <WT> + <vR>.                    (13)

(a) By (1) and Lam_0(j) = 0, <vE> = -mu (-1)^{k/2} Lam_k(j) Y(e) + <WE>.

(b) <E Lap Y + grad E.grad Y> = 0 by integration by parts, so <T> = <Y(4E + dE)>. Differentiating (1) in rho gives <f dE> = (-1)^{l/2} j Lam_l'(j) f(e) for f of degree l. So |<T>| = |(4 + D_k) Lam_k(j) Y(e)| <= C k Lam_k(j).

(c) <Y E Lap Y + Y grad E.grad Y> = -<E |grad Y|^2>, so <YT> = <Y^2 (4E + dE)> - <|grad Y|^2 E>. From Lap(Y^2) = 2Y Lap Y + 2|grad Y|^2, the degree-l part of |grad Y|^2 is (k(k+3) - l(l+3)/2)(Y^2)_l. By (1), the degree-l part of <YT>, as a function of e, is
- l = 0: j Lam_0'(j) m, because Lam_0(j) = 0;
- l >= 2: (-1)^{l/2} Lam_l(j) a_l (Y^2)_l(e), with a_l as in (6).

(d) By (1) and (6), <WE> = eps mu sum over l >= 2 of (-1)^{l/2} Lam_l(j) a_l (Y^2)_l(e). This cancels the l >= 2 part of -eps mu <YT> **exactly**.

So S(je) = -eps mu j Lam_0'(j) m + error, and the error is at most

    mu Lam_k(j) + C eps k Lam_k(j) + C eps (eps mu k^5) k^2 + C eps^2 k^4.

Divide by eps mu m >= c eps mu k^{-3}. The four quotients are at most C times k^{15} Lam_k(j), k^8 Lam_k(j), eps k^{10} = k^{-2}, and eps k^7/mu = k^{-1}. All tend to 0. QED

Put

    rho_1 = j (1 + eps mu m/2).

**Corollary 4.** There is eta > 0, independent of k, such that for large k S(rho e) > 0 for all e and j - eta <= rho <= rho_1.

*Proof.* Choose eta with Lam_0' < 0 on [j-eta, j+eta]. By (12), S(rho e) is decreasing in rho there, so it is enough to take rho = rho_1. By (12) and Lemma 3,

    S(rho_1 e) >= S(je) - (rho_1 - j)(|Lam_0'(j)| + o(1)) = (1/2 + o(1)) j|Lam_0'(j)| eps mu m > 0. QED

## 5. Positivity for every sigma

**Lemma 5.** For large k, F(sigma, xi') > 0 for all real sigma and all |xi'| <= rho_1.

*Proof.* F is even in sigma; take sigma >= 0 and rho = |xi'|. Four integrations by parts and (10) give

    (sigma > 0)   sigma^2 F = S(xi') + sigma^{-2} [ g'''(0) + int_0^1 cos(sigma t) g''''(t) dt ].    (14)

By (5) we may shrink eta so that g_0'''(0) >= 3a > 0 for |rho - j| <= eta. For the cone, g_0'''' has a t-derivative bounded uniformly for rho <= 5, so its cosine integral is O(1/sigma). By (10), g'''(0) and g'''' differ from g_0'''(0) and g_0'''' by o(1).

*sigma >= Sigma, j - eta <= rho <= rho_1.* Choose Sigma so large that the cosine integral for the cone is at most a. For large k the bracket in (14) is at least 3a - a - o(1) > 0, and S > 0 by Corollary 4.

*sigma >= Sigma, rho <= j - eta.* Lam_0 >= 2a' > 0 there, so S >= a' for large k by (12). The bracket is bounded by a constant M not depending on k, eta or Sigma. Enlarge Sigma, before choosing k, so that M/Sigma^2 < a'. Then F > 0.

*0 <= sigma <= Sigma.* By Lemma 2, F_0 is positive on the compact set [0, Sigma] x [0, j]; by continuity F_0 >= a'' > 0 on [0, Sigma] x [0, j + eta''] for some eta'' > 0. For large k, rho_1 <= j + eta'' and |F - F_0| <= sup|g - g_0| < a''. QED

The order of choice is eta, Sigma, then k.

## 6. The eigenvalue

**Lemma 6.** sqrt(lambda_1(K_0)) <= j(1 + C eps^2 k^2) < rho_1 for large k.

*Proof.* Let R(theta) be the radial function of K_0 and U(|x|) the first eigenfunction of B. Use u(r theta) = U(r/R(theta)), which is Lipschitz and vanishes on the boundary of K_0. With s = r/R, |grad u|^2 = U'(s)^2 (1 + |grad log R|^2)/R^2, so

    lambda_1(K_0) <= j^2 <R^3 (1 + |grad log R|^2)> / <R^5>.

Let theta = x_0(n)/|x_0(n)|. Then R(theta) = sqrt(h_0(n)^2 + |grad Y(n)|^2 eps^2) = h_0(n) + O(eps^2 k^2), and |theta - n| <= C eps k, so h_0(n) = h_0(theta) + O(eps^2 k^2). Hence R(theta) = 1 + eps Y(theta) + O(eps^2 k^2). The angle between n and theta has tangent |grad log R(theta)| = |grad h_0(n)|/h_0(n) = O(eps k). Since <Y> = 0, both means are 1 + O(eps^2 k^2). This gives the first inequality. The second holds because eps^2 k^2/(eps mu m) <= C eps k^5/mu = C k^{-3} -> 0. QED

## 7. Conclusion

Fix one large even k. Lemma 5, Lemma 6 and K_t containing (1-t)K_0 are the hypotheses of Lemma 1. So for large H, kappa(K^H) >= rho_1 > sqrt(lambda_2(K^H)). **QED**

## Remarks

1. **Smooth examples.** Approximate K = K^H in Hausdorff distance by balanced convex bodies K' with smooth boundary and positive curvature. The transforms converge uniformly, and that of K is bounded below by a positive constant on |xi| <= rho_1, so kappa(K') > rho_1. As (1-d)K is inside K', which is inside (1+d)K, with d -> 0, lambda_2(K') -> lambda_2(K). So the inequality also fails for smooth, strictly convex bodies.
2. **Why the ripple must have high degree** (HEURISTIC, not used). If the first eigenfunction of K_0 is an average of the waves cos(xi.x), |xi|^2 = lambda_1(K_0), with positive weights, then the same average of S is int v u = 0 over the boundary, so S cannot be positive in all directions. For 1 + eps Y the weight is roughly 1 + C(eps/Lam_k(j)) Y, so positivity must be broken by eps > Lam_k(j) up to constants. Here eps is far larger than Lam_k(j).
3. **Scope.** Only d = 6 is claimed. Sections 3 to 6 use the dimension mildly, but Lemma 2 is proved only for sections in R^5. Nothing is said about d = 2, 3, 4.
4. The construction gives a relative gap of at least a constant times eps mu m for sufficiently large H.

## Numerical cross-check (COMPUTED, evidence only)

The theorem needs k large enough that k^15 Lam_k(j) is small. Small k can fail: a reviewer found S negative in one direction at k = 24, eps = 1e-15.

`code/check.py`, 50 digits, with k = 30, mu = 1e-4, eps = 1e-14 (not the powers above, but in the same regime):
- S(je) divided by the prediction j|Lam_0'(j)| eps mu m: between 0.99999993 and 1.0000014 on 13 directions.
- S(rho_1 e) divided by the same number: between 0.50009 and 0.50011, where Corollary 4 predicts 1/2.
- Rayleigh bound: sqrt(lambda_1(K_0))/j - 1 <= 9.5e-30, against rho_1/j - 1 = 4.8e-23.
- F > 0 at |xi'| = rho_1 for 15 values of sigma from 0.01 to 45 in 4 directions.
