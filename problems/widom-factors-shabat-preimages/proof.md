# Widom factors of polynomial preimages of [-2,2] tend to 2

*31 December 2026. The theorem has a kernel-checked [Lean proof](lean/REPORT.md) by a separate route. This written argument was AI-reviewed; sections 3.3-3.6 are outside the Lean check. Not peer reviewed; novelty and priority are not established.*

**Theorem.** Let P be a monic polynomial of degree N >= 1 whose critical values all lie in [-2,2], and E = P^{-1}([-2,2]). Let T_n be the monic polynomial of degree n of least sup norm on E. Then Cap(E) = 1 and ||T_n||_E -> 2.

Conjecture 1 is the case where the critical values lie in {-2,2} (Shabat polynomials). The theorem also covers the "generalised Shabat" class, to which the authors suggest extending it.

The journal version (Conjecture 7.1) allows any nondegenerate segment [c_1,c_2] for the range. An affine map sending the target segment to [-2,2], followed by a dilation and rotation of the variable, makes P monic, and Widom factors do not change under the resulting similarity, so the theorem covers that statement too.

The bounds are independent: section 2 proves liminf >= 2, section 3 proves limsup <= 2.

## 1. Setup

Let J be the inverse of the map w -> w + 1/w restricted to |w|>1, so J maps C\\[-2,2] onto |w|>1. All critical points of P lie in E, so P maps Chat\E onto Chat\\[-2,2] as a degree-N branched cover, branched only over infinity, with one preimage there, so a loop around infinity permutes all N sheets in one cycle. The connected N-sheeted cover of a punctured disk is a punctured disk; filling in infinity shows that Chat\E is simply connected and E is connected. J(P) ~ z^N has a single-valued N-th root Phi ~ z on C\E. The maps J(P) and w -> w^N both have degree N, so Phi is a conformal bijection onto |w|>1. Thus Cap(E) = 1 and P = Phi^N + Phi^{-N}. Let psi = Phi^{-1}, so P(psi(w)) = w^N + w^{-N}. psi(w) = w + O(1) at infinity, and psi extends continuously to |w| = 1.

*Vertices and edges.* V = P^{-1}({-2,2}) together with the critical points of P. E\V is a finite union of open analytic arcs (edges), on each of which P is injective with P' nonzero and values in (-2,2).

*Pairing.* An edge point is z = psi(w_+) = psi(w_-), one parameter from each side. J has conjugate boundary values from the two sides of (-2,2), so (w_+ w_-)^N = 1. By continuity w_+ w_- = s_e^2 is constant on each edge e, with |s_e| = 1. So w_± = s_e e^{±i theta}, with theta in an interval of length l_e, and sum_e 2 l_e = 2 pi.

*Local coordinate at a vertex v.*
- If P(v) = ±2, put t = arccos(±P/2). Then t^2 is an analytic function of P near P(v) with a simple zero. So t^2 vanishes at v to the order d of P - P(v), and E is {t^2 >= 0} near v.
- If P(v) = 2cos(tau) lies in (-2,2), then t = arccos(P/2) - tau is analytic, vanishes at v to some order m, and E is {t real} near v. Put d = 2m.

In both cases there is a conformal coordinate xi at v, z = chi(xi), chi(0) = v, with t^2 = xi^d. Near v, E is the set of d rays xi^d >= 0, and |t| = |xi|^{d/2}. The d complementary sectors correspond to d distinct points w_j = e^{i theta_j} ("corners") with psi(w_j) = v. Since w^N = e^{±i arccos(P/2)} on the circle, for theta near theta_j

  N |theta - theta_j| = |xi|^{d/2}.   (1)

As theta increases through theta_j, the point comes in to v along one bounding ray of the sector and goes out along the other. Over all d sectors, each ray is traversed exactly once inward and once outward.

## 2. Lower bound: liminf ||T_n|| >= 2

*Kernel.* Fix an even integer L = 2M+2 and let
K(x) = (1-1/L)^{-1} sum_{l=0}^{M} (1-(2l+1)/L) 2cos((2l+1)x) = sum_l b_l 2cos((2l+1)x), so b_0 = 1.
The signed measure pi\*delta_0 - pi\*delta_pi on R/2piZ has Fourier series sum over odd j of e^{ijx}, and total variation 2pi. K is its convolution with the Fejer kernel (a probability kernel for dx/2pi), divided by 1-1/L. So the mean of |K| over a period is at most kappa_L := (1-1/L)^{-1}.

*Test function.* For l = 1..M let h_l be the step function on the circle equal to s_e^{2ln} on both arcs belonging to edge e. Fix eta > 0. The h_l lie in a bounded subset of a fixed finite-dimensional space (the arcs do not depend on n or l). So there is D = D(eta), independent of n and l, such that the Fejer mean g_l of h_l of degree <= D has |g_l| <= 1 and ||g_l - h_l||_{L^1(dtheta)} <= eta. For 2n > D set

  G(w) = 1 + sum_{l=1}^{M} b_l g_l(w) w^{-2ln}.

Only negative powers of w occur after the 1, so G is a polynomial in 1/w with G(infinity) = 1.

*Averaging.* Let Q be monic of degree n. Q(psi(w)) w^{-n} G(w) is analytic in |w|>1, continuous up to the circle, and equals 1 at infinity. So

1 = (1/2pi) ∫ Q(psi(w)) w^{-n} G(w) dtheta = (1/2pi) sum_e ∫\_{l_e} Q(z) A_e(theta) dtheta, where A_e = w_+^{-n}G(w_+) + w_-^{-n}G(w_-).

If each g_l is replaced by h_l, then w_±^{-(2l+1)n} s_e^{2ln} = s_e^{-n} e^{∓i(2l+1)n theta}, so A_e becomes s_e^{-n} K(n theta). The replacement costs at most C_M eta in L^1. Hence

1 <= ||Q||\_E [ (1/2pi) sum_e ∫\_{l_e} |K(n theta)| dtheta + C_M eta ] <= ||Q||\_E [ kappa_L/2 + O_M(1/n) + C_M eta ],

using sum_e l_e = pi. Let n -> infinity, then eta -> 0, then L -> infinity: liminf ||T_n|| >= 2. QED

## 3. Upper bound: limsup ||T_n|| <= 2

### 3.1 Interpolation lemma
**Lemma A.** Let u_1..u_m be distinct points of |u| = 1 and eps > 0. There is K such that for all unimodular c_1..c_m there is a polynomial p of degree <= K with p(0) = 1, p(u_j) = c_j and |p| <= 1+eps on |u| <= 1. These p can be chosen from a set that is compact in the space of polynomials of degree <= K.

*Proof.* For 0 < a < 1 let f_a(u) = 1-(1-u)^a (principal branch). It is continuous on the closed disc, analytic inside, f_a(0) = 0, f_a(1) = 1, |f_a| <= 1+2^a. Since |arg(1-u)| <= pi/2, |Im f_a| <= 2^a sin(a pi/2). For fixed u != 1 on the circle, f_a(u) -> 0 as a -> 0. Write c_j = e^{i gamma_j}, gamma_j in [0,2pi]. The matrix (f_a(u_i/u_j)) tends to the identity, so for small a there are complex gamma'_j = gamma_j + o(1) with sum_j gamma'_j f_a(u_i/u_j) = gamma_i for every i. Let S = i sum_j gamma'_j f_a(u/u_j). Then S(0) = 0, S(u_i) = i gamma_i, and |Re S| <= sum_j (|Im gamma'_j||f_a| + |gamma'_j||Im f_a|) -> 0 uniformly as a -> 0, uniformly in gamma. So e^S has all the required properties with bound 1+eps/3, apart from being a polynomial. A Fejer mean of high degree is uniformly close, keeps the value 1 at 0, and is corrected at the u_j by adding u times a small Lagrange polynomial. For nearby targets c' the same p is corrected in the same way, so finitely many p plus small corrections of bounded degree serve every c. QED

### 3.2 Trial polynomials
Let F_m be the m-th Faber polynomial, the polynomial part of Phi^m, monic of degree m. Let w_1..w_J be all corners of all vertices (finitely many, distinct). Fix eps. For each n take p = p_n(1/w) = sum_{k<=K} p_k w^{-k} from Lemma A with p_0 = 1, |p| <= 1+eps on |w| = 1 and

  p(w_j) = w_j^{-n} for every corner w_j.   (2)

Let Q_n = sum_{k<=K} p_k F_{n-k}, monic of degree n for n > K. Put q(w) = w^n p(w). Then q(w_j) = 1 at every corner and |q| <= 1+eps on the circle.

### 3.3 Integral formula (Kovari-Pommerenke)
For z in E\V let m_z be the Stieltjes measure d_theta arg(psi(e^{i theta}) - z). Then F_m(z) = (1/pi) ∫ e^{im theta} dm_z for m >= 1, hence

  Q_n(z) = (1/pi) ∫ q dm_z for n > K.   (3)

*Proof.* log((psi(w)-z)/w) = -sum_{m>=1} F_m(z) w^{-m}/m in |w|>1, by integrating the generating function psi'/(psi-z) = sum_{m>=0} F_m(z) w^{-m-1}. Its imaginary part is bounded, with boundary function B(theta) = Im log((psi(e^{i theta})-z)/e^{i theta}) (the branch of the logarithm that vanishes at infinity), periodic and of bounded variation (3.4). Put m_z = dB + d theta. Therefore (1/2pi)∫ B e^{im theta} dtheta = -F_m(z)/(2im), and integration by parts gives F_m(z) = (1/pi)∫ e^{im theta} dB. The dtheta term contributes 0. QED

At the two parameters w_± of z, psi is analytic and conformal across the circle, and w passes each of them on the outer side: near such a point w_0 the local factor is w - w_0 = w_0(rho + it + O(rho|t| + t^2)) with rho > 0, whose argument increases by pi as t passes 0 with rho -> 0+. So m_z has an atom +pi at both preimages, including the one whose image runs along the edge in the reverse direction. Elsewhere m_z has a density.

### 3.4 Structure of m_z
*Near a vertex.* Let z = chi(xi_0) with xi_0 on a ray, |xi_0| small. For psi(e^{i theta}) = chi(xi), |xi| < delta,

arg(chi(xi)-chi(xi_0)) = arg(xi-xi_0) + arg[(chi(xi)-chi(xi_0))/(xi-xi_0)].

The bracket is analytic and nonvanishing in (xi,xi_0) near 0, so its argument has variation at most C delta over |xi| < delta. Along one traversal of one ray, arg(xi-xi_0) has variation at most pi, and its variation over |xi| > R|xi_0| is O(1/R).

*Near an edge point.* The same decomposition with the coordinate t gives a jump of pi plus a smooth part.

*Away from z.* The density is bounded by C|psi'|/|psi-z|. By (1), |psi'| = O(|theta-theta_j|^{2/d-1}) near a corner, which is integrable.

By compactness the total variation of m_z is at most a constant V for all z in E\V. The densities depend continuously on z in L^1(dtheta) in these two situations:
 (i) z in a compact subset of E\V (all theta, jumps removed);
 (ii) |xi_0| <= delta/2 near v, theta restricted to the complement of the d corner arcs {|xi| < delta} of v.
The Riemann-Lebesgue lemma is uniform over compact subsets of L^1 and the p_k are bounded, so the density part of (3) tends to 0 uniformly in (i), as does the part of (3) over the complement in (ii).

### 3.5 Away from vertices
On a compact subset of E\V, (3) and (i) give Q_n(z) = q(w_+) + q(w_-) + o(1) uniformly. So |Q_n| <= 2(1+eps) + o(1) there.

### 3.6 Near a vertex
Fix v of degree d and eta > 0. Choose delta so small that |p(w)-p(w_j)| <= eta on the corner arcs {|xi| < delta} (possible uniformly in n by the compactness in Lemma A) and C delta <= eta. Let z = chi(xi_0), |xi_0| <= delta_0 := eta delta, z != v. On the arc at w_j, (1) and (2) give

q(w) = p(w)w^n = (w/w_j)^n + O(eta) = exp(i n (theta-theta_j)) + O(eta) = exp(±i (n/N)|xi|^{d/2}) + O(eta),

with - on the incoming ray and + on the outgoing ray. By (ii) and 3.4,

Q_n(z) = (1/pi) sum over the d rays [ ∫\_{in} e^{-i(n/N)|xi|^{d/2}} d arg(xi-xi_0) + ∫\_{out} e^{+i(n/N)|xi|^{d/2}} d arg(xi-xi_0) ] + O(eta) + o(1),   (4)

where the rays are extended to infinity at a cost O(delta_0/delta) = O(eta), and the ray through xi_0 carries a jump +pi on each traversal. The errors are uniform in z.

*The main term is exactly 2cos(lambda), lambda = (n/N)|xi_0|^{d/2}.* Rotate so that xi_0 > 0; the set of rays is invariant under this rotation.
- The ray through xi_0 has d arg = 0 off the jumps, and the jumps give (1/pi)(pi e^{-i lambda} + pi e^{i lambda}) = 2cos(lambda).
- On a ray of direction e^{i phi}, phi != 0, let alpha_phi(s) = arg(s e^{i phi} - xi_0) for s from 0 to infinity. The in and out traversals together give (1/pi)∫_0^inf (e^{i(n/N)s^{d/2}} - e^{-i(n/N)s^{d/2}}) d alpha_phi(s).
- The ray set is symmetric under conjugation and d alpha_{-phi} = -d alpha_phi. So the rays phi and -phi cancel, and for phi = pi, d alpha = 0.

So |Q_n(z)| <= 2 + O(eta) + o(1) uniformly for 0 < |xi_0| <= delta_0, and at v itself by continuity.

### 3.7 Conclusion
Apply 3.6 at each of the finitely many vertices, then 3.5 on the remaining compact set. This gives limsup ||Q_n||_E <= max(2(1+eps), 2+O(eta)). Since ||T_n|| <= ||Q_n||, let eta -> 0 and then eps -> 0: limsup ||T_n|| <= 2. With section 2, ||T_n||_E -> 2, and W_n = ||T_n||_E because Cap(E) = 1. QED

## 4. Why (2) is needed
Plain Faber polynomials (p = 1) have corner values w_j^n that can differ between the sectors at v when N does not divide n (not always: for z^4-4z^2+2, v = 0, they agree when n = 2 mod 4). The rays in 3.6 then no longer cancel, and an error of fixed size in the scaled variable can remain. The correction p removes the phase differences at the corners while keeping |p| close to 1.

## 5. Self-checks
- N = 1, P(z) = z+b: E = [-2,2] - b, a translate of the interval; both bounds give 2, the classical value.
- lambda = 0 in 3.6: the total turning of arg over all traversals is 2 pi, giving 2 = 2cos 0.
- d = 4 by hand: the two perpendicular rays contribute opposite terms, and the opposite ray contributes nothing.
- p = 1, n = Nk: Q_n = Phi^n + Phi^{-n} identically. When P(v) = ±2, q(w_j) = w_j^{Nk} is the same at every corner of v, as (4) predicts up to that common sign. (For P(v) = 2 cos tau strictly inside (-2,2) it alternates between e^{ik tau} and e^{-ik tau}.)
- The lower bound uses only the pairing w_+w_- = const, and fails, as it should, for circular arcs (limit 2cos^2(alpha/4)), where that pairing fails.

## 6. Not claimed
- No rate of convergence, no asymptotics of T_n itself.
- HEURISTIC: the same argument should cover connected sets with the S-property that are finite unions of analytic arcs with the local form (1). Not written out.
