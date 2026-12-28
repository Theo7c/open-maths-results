# Level sets of extremal Sobolev functions: Conjecture 1 of Juhnke and Ratzkin is false as posed

*Written by AI, reviewed by AI, not peer reviewed. The exact statement is in the [README](README.md); who checked what is in [PROVENANCE](PROVENANCE.md).*

## Theorem
For every n >= 2 there are a bounded connected Lipschitz domain Omega in R^n and numbers 0 < t_1 < t_2 < 1 with
mu_1(t) < mu_2(t) for every t in [t_1, t_2].
So the conjecture fails for p = 1, q = 2 (allowed, since 2 < 2n/(n-2) when n >= 3). The domain is not convex; the convex case is not addressed.

For p = 1 the extremal function is a positive multiple of the torsion function T (-Lap T = 1, zero on the boundary), and for p = 2 of the first Dirichlet eigenfunction phi. So u_1* = T/sup T and u_2* = phi/sup phi.

## A choice of width
Let j = j_{n/2-1,1}, so that j^2 is the first Dirichlet eigenvalue of the unit ball D in R^n (torsion function (1-r^2)/(2n)).
Claim: j > pi sqrt(n)/2. Hence there is w with pi/j < w < 2/sqrt(n).
Proof. Put v = n/2-1 >= 0 and let j_{v,k} be the positive zeros of J_v. Rayleigh's formula (Watson, Treatise on Bessel Functions, section 15.51) gives sum_k j_{v,k}^{-4} = 1/(16 (v+1)^2 (v+2)). The first term is smaller than the sum, so j^4 > 16 (v+1)^2 (v+2), that is j^2 > 4 (v+1) sqrt(v+2) = 2n sqrt(n/2+1). Since 2 sqrt(n/2+1) >= 2 sqrt(2) > pi^2/4 for n >= 2, j^2 > pi^2 n/4. QED

## The domain
Let S = (0,w) x (0,L)^{n-1}, placed by a rigid motion so that its closure is disjoint from that of D, with a face of size w x L^{n-2} (a short side when n = 2) facing D. L is chosen below. For small eps > 0 let Omega_eps = D u S u N_eps, where N_eps is an open straight circular cylinder of diameter eps, along the line through the centre of D perpendicular to that face, meeting the face away from its edges and extended a small fixed distance delta into D and into S, so that for small eps both end caps lie inside them. Omega_eps is connected and Lipschitz. All Omega_eps lie in a fixed ball B. Functions are extended by zero. Put U = D u S; then U is contained in Omega_eps and |Omega_eps \ U| -> 0.

Choose L so large that lambda_1(S) = pi^2/w^2 + (n-1) pi^2/L^2 < j^2 = lambda_1(D). Then lambda_1(U) = lambda_1(S) is simple, with normalised eigenfunction phi_0 >= 0 supported on S:
phi_0 = M sin(pi x_1/w) sin(pi x_2/L) ... sin(pi x_n/L)   (coordinates of S), M > 0.

## The limit eps -> 0
(a) Torsion. T_eps is bounded in H^1_0(B) (energy estimate and Poincare in B). Along any sequence eps -> 0 a subsequence converges weakly in H^1_0(B) and strongly in L^2 to some v. Since T_eps = 0 outside Omega_eps and |Omega_eps \ U| -> 0, v = 0 a.e. outside U. U is a union of two Lipschitz domains with disjoint closures, so a function of H^1_0(B) vanishing a.e. outside U belongs to H^1_0(U); hence v is in H^1_0(U). Every test function in C_c^infty(U) is admissible on Omega_eps, so -Lap v = 1 in U. Hence v = T_0, the torsion function of U, and T_eps -> T_0 in L^2 as eps -> 0.

(b) Ground state. Let lambda_eps = lambda_1(Omega_eps) and phi_eps >= 0 normalised in L^2. By domain monotonicity lambda_eps <= lambda_1(S), so phi_eps is bounded in H^1_0(B). A subsequence has lambda_eps -> lambda <= lambda_1(S) and phi_eps -> v weakly in H^1_0(B), strongly in L^2, so ||v|| = 1 and v >= 0. As in (a), v is in H^1_0(U) and -Lap v = lambda v in U. So lambda is an eigenvalue of U not above lambda_1(U): lambda = lambda_1(S) and v = phi_0. Hence phi_eps -> phi_0 in L^2 and lambda_eps -> lambda_1(S).

## Upper bound for mu_1
Set tau = n w^2/4 < 1 and take tau < t_1 < t_2 < 1.
By the maximum principle T_eps >= torsion function of D, so sup T_eps >= 1/(2n), and
mu_1(t_1) <= |{T_eps > t_1/(2n)}|.
On S, T_0 <= x_1(w - x_1)/2 <= w^2/8 (maximum principle), and w^2/8 < t_1/(2n) because t_1 > tau. Also T_0 = 0 outside U. Hence {T_eps > t_1/(2n)} lies in the union of D and {|T_eps - T_0| > t_1/(2n) - w^2/8}. By (a) the second set has measure -> 0. So limsup mu_1(t_1) <= |D|.

## Lower bound for mu_2
(i) limsup sup phi_eps <= M. The Dirichlet heat kernel is at most the free one G_s, so for every s > 0 and x in Omega_eps,
phi_eps(x) = e^{lambda_eps s} (e^{s Lap_eps} phi_eps)(x) <= e^{lambda_eps s} (G_s * phi_eps)(x).
G_s * phi_eps -> G_s * phi_0 uniformly (Cauchy-Schwarz and (b)), and G_s * phi_0 <= M. So limsup sup phi_eps <= e^{lambda_1(S) s} M. Let s -> 0.
(ii) phi_eps -> phi_0 uniformly on compact subsets of S: there -Lap(phi_eps - phi_0) = lambda_eps phi_eps - lambda_1(S) phi_0 and the right side equals lambda_eps (phi_eps - phi_0) + (lambda_eps - lambda_1(S)) phi_0. So interior elliptic estimates, applied repeatedly, give phi_eps -> phi_0 in every H^k_loc(S), hence uniformly on compact sets.
Hence for every compact K inside {x in S : phi_0(x) > t_2 M}, phi_eps/sup phi_eps > t_2 on K for small eps. So
liminf mu_2(t_2) >= |{x in S : phi_0(x) > t_2 M}| = c(n, t_2) w L^{n-1},
where c(n, t) > 0 is the fraction of the cube (0, pi)^n on which sin y_1 ... sin y_n > t.

## Conclusion
Choose L so large that also c(n, t_2) w L^{n-1} > |D| + 1. Then for all small eps,
mu_1(t_1) < |D| + 1/2 < mu_2(t_2).
Both mu_p are non-increasing, so for every t in [t_1, t_2]:  mu_1(t) <= mu_1(t_1) < mu_2(t_2) <= mu_2(t).
This contradicts mu_1(t) > mu_2(t) for almost every t. QED

## Explicit values in the plane
n = 2, w = 4/3, L = 100, t_1 = 0.90, t_2 = 0.95 works: tau = 8/9; lambda_1(S) < 5.56 < 4 sqrt(2) < j^2; and writing a = pi(x_1/w - 1/2), b = pi(x_2/L - 1/2), phi_0/M = cos a cos b >= 1 - (a^2+b^2)/2, so {phi_0 > 0.95 M} contains the ellipse a^2+b^2 < 0.1, of area 0.1 wL/pi = 40/(3 pi) > 4.2 > pi + 1.

## Remarks
- Mechanism: the torsion function peaks in the ball; the ground state lives on the long slab, which has the lower eigenvalue.
- Nothing depends on computation.
- Not addressed: convex domains; other exponent pairs.
