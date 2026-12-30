# Jordan curves whose Widom factors stay away from 1 (Rubin, Problem 5.5)

*28 December 2026, updated 30 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. A separate Lean 4 proof ([report](lean/REPORT.md)) checks Theorem 2 with its constant and Theorem 3, by a partly different argument; it does not check this text line by line, and Theorem 1 for an arbitrary continuum is not in it.*

Labels: PROVED (here), CITED, GAP. "Number not checked" means the theorem number was not looked up.

## 0. Setting

E is a compact set, T_n its monic Chebyshev polynomial of degree n, W_n(E) = ||T_n||_E / Cap(E)^n. W_n is unchanged by
affine maps, and by filling E in (maximum principle), so a Jordan curve and its closed interior have the same W_n.

For a connected E with more than one point let Omega be the unbounded component of the complement and, after scaling to
Cap(E) = 1, let psi(w) = w + b_0 + a_1/w + a_2/w^2 + ... map |w| > 1 conformally onto Omega. Grunsky coefficients:

    log[(psi(z) - psi(w))/(z - w)] = - sum_{n,m>=1} b_{nm} z^{-n} w^{-m},   b_{nm} = b_{mn}.          (0.1)

The Faber polynomials (F_0 = 1) are monic of degree k and satisfy, for k >= 1,

    F_k(psi(w)) = w^k + k sum_{m>=1} b_{km} w^{-m}.                                                 (0.2)

(0.2) comes from (0.1): d/dz of (0.1) at fixed w, with psi'(z)/(psi(z)-zeta) = sum F_k(zeta) z^{-k-1}, zeta = psi(w).

**Grunsky inequality** (CITED: Grunsky, Math. Z. 45 (1939); Pommerenke, Univalent Functions, Theorem 3.1, as quoted for
an arbitrary continuum in (1.3) of Beckermann-Stylianopoulos, arXiv:1606.00553; Pommerenke itself not opened).
For finitely many complex l_k,

    sum_{m>=1} m |sum_k b_{km} l_k|^2 <= sum_k |l_k|^2 / k.                                          (0.3)

Taking one nonzero l_k gives sqrt(nm)|b_{nm}| <= 1.

**Quadratic family.** f_c(z) = z^2 + c, c = c(mu) = mu/2 - mu^2/4, |mu| < 1 (the main cardioid). The fixed point mu/2 has
multiplier mu, so it is attracting and attracts the critical point (Fatou). Hence K_c is connected, Cap K_c = 1, and the
inverse Boettcher map psi_c is conformal from |w| > 1 onto the complement of K_c, with

    psi_c(w^2) = psi_c(w)^2 + c,   psi_c odd, b_0 = 0.                                               (0.4)

(CITED, standard: e.g. Milnor, Dynamics in One Complex Variable; number not checked.)

**J_c is a Jordan curve for |mu| < 1** (PROVED from the lambda-lemma). By (0.4) each coefficient of psi_c is a polynomial in
c, and |a_m| = |b_{1m}| <= m^{-1/2} by (0.3), so the Laurent series converges locally uniformly in (mu, w). So (mu, w) -> psi_{c(mu)}(w), |w| > 1, is a holomorphic motion over the unit disc: holomorphic in mu, injective in w,
identity at mu = 0. By the lambda-lemma (CITED: Mane-Sad-Sullivan 1983) it extends to a holomorphic motion of |w| >= 1,
continuous and injective there for each mu. So psi_c is a homeomorphism of |w| >= 1 onto its image, and J_c = boundary of
K_c = psi_c(unit circle) is a Jordan curve (indeed a quasicircle).

## 1. A lower bound valid for every continuum

Prior method: Beckermann-Stylianopoulos (arXiv:1606.00553) use the Grunsky matrix to bound Bergman (area-norm) polynomials
of all degrees from below, building on work of Kuehnau on the Grunsky operator; Theorem 1 is a sup-norm relative of that.

**Theorem 1 (PROVED).** Let E be a connected compact set with more than one point, Cap(E) = 1, and

    eta_n^2 = sum_{m>=n} |n b_{nm}|^2.

Then W_n(E)^2 >= 1 + eta_n^2 / 2 for every n >= 1.

*Proof.* Let T be monic of degree n. The Faber polynomials are monic, so T = F_n + sum_{k<n} d_k F_k. By (0.2), for |w| > 1,

    u(w) := T(psi(w)) = w^n + sum_{0<=k<n} d_k w^k + sum_{m>=1} c_m w^{-m},
    c_m = n b_{nm} + r_m,   r_m = sum_{1<=k<n} k d_k b_{km}.

Parseval on |w| = r > 1 and r -> 1 (max of |T| on psi(|w|=r) tends to ||T||_E, because these curves shrink to the boundary of
Omega, which lies in E) give

    ||T||_E^2 >= 1 + delta^2 + sum_m |c_m|^2,   delta^2 = sum_{0<=k<n} |d_k|^2.

By (0.3) with l_k = k d_k: sum_m m|r_m|^2 <= sum_{1<=k<n} k|d_k|^2 <= n delta^2. Hence sum_{m>=n} |r_m|^2 <= delta^2, and by the
triangle inequality (sum_{m>=n}|c_m|^2)^{1/2} >= eta_n - delta. If delta >= eta_n the claim is clear; otherwise
delta^2 + (eta_n - delta)^2 >= eta_n^2/2. QED

Remark. For a Jordan curve the same proof bounds the L^2(equilibrium measure) norm of every monic polynomial of degree n.

## 2. Explicit answer to Problem 5.5

**Theorem 2 (PROVED, using the citations above).** Let c = mu/2 - mu^2/4 with 0 < |mu| < sqrt(3)/8. Then J_c is a Jordan curve
and for **every** n >= 1

    W_n(J_c)^2 >= 1 + (|mu|^2/6) (sqrt(3)/8 - |mu|)^2 > 1.

In particular liminf W_n(J_c) > 1. This covers every c with 0 < |c| <= 0.096.

*Proof.* (i) *First order in c.* Put psi_c(w) = w + c h(w) + O(c^2) (coefficientwise). (0.4) gives h(w^2) = 2w h(w) + 1, whose
solution in powers of 1/w is h(w) = - sum_{j>=1} 2^{-j} w^{-(2^j - 1)}. So a_p = -c 2^{-j} + O(c^2) if p = 2^j - 1, and
a_p = O(c^2) for other p.

(ii) The part of (0.1) linear in c is c (h(z)-h(w))/(z-w), and (z^{-p} - w^{-p})/(z-w) = - sum_{i+l=p+1; i,l>=1} z^{-i} w^{-l}.
So b_{nm} = a_{n+m-1} + O(c^2). If n + m = 2^j then b_{nm} = -c 2^{-j} + O(c^2) = -mu 2^{-j-1} + O(mu^2).

(iii) Given n, choose j with 2n <= 2^j < 4n, and m = 2^j - n >= n. Put x = n/2^j, so 1/4 < x <= 1/2.
B(mu) = sqrt(nm) b_{nm}(c(mu)) is a polynomial in mu, |B| <= 1 on |mu| < 1 by (0.3), B(0) = 0, and
a := |B'(0)| = sqrt(nm)/2^{j+1} = (1/2) sqrt(x(1-x)) > sqrt(3)/8. By the Schwarz lemma B = mu g with |g| <= 1, and
Schwarz-Pick gives |g(mu)| >= (a - |mu|)/(1 - a|mu|) >= a - |mu| for |mu| < a. So |B(mu)| >= |mu| (sqrt(3)/8 - |mu|).

(iv) eta_n >= |n b_{nm}| = sqrt(n/m) |B| and sqrt(n/m) = sqrt(x/(1-x)) > 1/sqrt(3). So
eta_n^2 >= (|mu|^2/3)(sqrt(3)/8 - |mu|)^2. Use Theorem 1.

(v) c(mu) is univalent on |mu| < 1 and |c(mu)| >= r/2 - r^2/4 on |mu| = r. At r = sqrt(3)/8 this is 0.0965..., so the image of
|mu| < r contains |c| <= 0.096, and c = 0 only for mu = 0. QED

Hand checks. n = 1: b_{1m} = a_m and (0.4) gives exactly a_1 = -c/2, a_3 = -c/4 - c^2/8. n = 2: F_2 = f_c, F_2(psi(w)) = psi(w^2) = w^2 + a_1 w^{-2} + a_3 w^{-6} + ...,
so 2 b_{22} = a_1. n = 3: F_3 = z^3 - 3 a_1 z, and the w^{-5} coefficient of F_3(psi) is 3 a_7 + O(c^2) = -3c/8 + O(c^2), as (ii) says.
Exact self-similarity: (0.4) and oddness give G(z^2,w^2) = G(z,w) + G(z,-w) for G in (0.1), so 2n b_{2n,2m} = n b_{nm},
b_{2n,m} = 0 for odd m, and eta_{2n} = eta_n.

## 3. All hyperbolic connected Julia sets

This argument is independent of Section 2 and does not use the Grunsky inequality. It gives no constant.

Here P is *hyperbolic* if the closure of its postcritical set (the forward orbits of the critical values) does not meet J; this is a standard equivalent of uniform expansion on J (CITED: e.g. D. Cheraghi, *Complex Dynamics*, course notes, Theorem 3.5).

**Theorem 3 (PROVED, using standard hyperbolic dynamics).** Let P be a hyperbolic polynomial of degree d >= 2 with connected
Julia set J. If J is not a circle then inf_{n>=1} W_n(J) > 1. (If J is a circle with centre a and radius R then W_n = 1 for all n: (z-a)^n has norm R^n = Cap(J)^n, and no monic polynomial does better, by the leading-coefficient bound below.)

**Corollary.** For every c != 0 in the main cardioid, the quasicircle J_c has inf_n W_n(J_c) > 1.
(J_c is a circle only for c = 0: a circle of capacity 1 has exterior map psi(w) = w + a, and psi(w^2) = psi(w)^2 + c gives w^2 + a = w^2 + 2aw + a^2 + c, so a = 0 and c = 0.)

*Proof.* Conjugate so that P is monic; then Cap(J) = 1 and psi(w^d) = P(psi(w)). Facts used (CITED, standard; numbers not
checked): the closure of the postcritical set is disjoint from J; J is locally connected, so psi extends continuously to |w| >= 1
with psi(unit circle) = J; the filled set K contains all critical points of P.
For every monic T of degree n, T o psi has leading term w^n at infinity, so Parseval on |w| = r > 1 and r -> 1 give ||T||_J >= 1; thus W_n >= 1 for all n. Suppose inf W_n = 1. If W_n = 1 for some n, then W_{ln} <= W_n^l = 1 for all l. So in any case there are n_j -> infinity with
W_{n_j} -> 1.

*Step 1 (L^2 closeness).* Let u_j = T_{n_j} o psi. Its Laurent series starts with w^{n_j}, so Parseval on the circle gives
||u_j - w^{n_j}||\_2^2 <= W_{n_j}^2 - 1 -> 0.

*Step 2 (blow-up).* Let N_j = d^{k_j} <= n_j < d N_j. Fix rho > 0 with 2 rho < dist(J, postcritical set). For omega on the unit
circle let g be the branch of P^{-k_j} on the disc D(psi(omega^{N_j}), 2 rho) taking the centre to psi(omega); it exists since
the disc is simply connected and free of critical values of P^{k_j}. Put S_j = T_{n_j} o g. With G the Green function of Omega
(0 on K), Bernstein-Walsh and G(g(z)) = G(z)/N_j give |S_j(z)| <= W_{n_j} exp(n_j G(z)/N_j) <= M, M independent of j, omega.
Choose r > 0 so that |v - v'| < r, |v|,|v'| >= 1 imply |psi(v) - psi(v')| < rho. On the connected set
{|v| >= 1, |v - omega^{N_j}| < r}, both g(psi(v)) and psi(v^{1/N_j}) (root near omega) lift psi(v) through the covering P^{k_j}
and agree at the centre, so they are equal and

    S_j(psi(v)) = u_j(v^{1/N_j}).                                                                    (3.1)

Averaging over omega, the mean over omega of (1/2r')int_{|t|<r'} |u_j - w^{n_j}|^2(omega e^{it/N_j}) dt equals ||u_j - w^{n_j}||_2^2 -> 0
(r' < r fixed). So choose omega_j for which this local mean tends to 0.

*Step 3 (limit).* Pass to a subsequence: omega_j^{N_j} -> alpha, omega_j^{n_j} -> beta, n_j/N_j -> x in [1,d], and by Montel S_j -> S
locally uniformly on D(psi(alpha), rho). By (3.1) and Step 2, after shrinking the arc, S(psi(alpha e^{it})) = beta e^{ixt}
for almost every, hence (continuity) every, small real t. So S is not constant, and t -> psi(alpha e^{it}) is injective for small t.
S' has finitely many zeros near psi(alpha), so there is t_0 with S'(psi(alpha e^{it_0})) != 0. Near v_0 = alpha e^{it_0}, |v| > 1, the functions
S(psi(v)) and beta (v/alpha)^x are bounded and analytic and have the same boundary values on an arc; their difference has boundary value zero there, so Schwarz reflection and the identity theorem show that they are equal. Inverting S locally,
psi continues analytically to a full neighbourhood of v_0, hence across an arc I around v_0.

*Step 4 (rigidity).* For large k the map v -> v^{d^k} sends I onto the whole circle, and psi(v) = P^k(psi(v^{1/d^k})) continues psi
analytically across every point of the circle; so psi is analytic on |v| > R for some R < 1. By the identity theorem
P(psi(zeta v)) = P(psi(v)) there when zeta^d = 1, so psi(v) := P(psi(v^{1/d})) extends psi to |v| > R^d, and by iteration to
0 < |v| < infinity, always with psi(v^d) = P(psi(v)). If M(r) = max_{|v|=r}|psi|, then M(r^d) <= C max(1, M(r))^d, so log M(r) = O(log(1/r)) as r -> 0:
psi has at worst a pole at 0.
- *No pole.* psi is entire with psi(v) = v + O(1), so psi(v) = v + b_0 and J is a circle, a contradiction.
- *Pole.* psi is rational, with infinity attained only at 0 and infinity, so psi(C\\{0}) = C. For 0 < |v| < 1,
  P^k(psi(v)) = psi(v^{d^k}) -> infinity, so psi(v) is in Omega. So C = Omega u J, i.e. K = J. But P has a critical point, and it lies in
  K = J. J is completely invariant, so the corresponding critical value also lies in J, and this contradicts hyperbolicity. QED

## 4. Not proved

- No useful size of the constants: Theorem 2 gives only about 1 + 10^{-5} at best; Theorem 3 gives none.
- Nothing on whether lim W_n(J_c) exists, on non-hyperbolic parameters, or on which quasicircles have W_n -> 1.
- Problems 5.1 and 5.2 of the survey are untouched.
