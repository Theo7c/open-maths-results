# Hulls for any finite number of planes through a common line are semialgebraic

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed, not Lean-verified. Novelty and priority are not established.
Answers Meroni-Raita, arXiv:2509.07541v2, Question 1. "HULL3" = [three-planes.md](three-planes.md).

## Statement
**Theorem.** Let D = D2 x R in R^3, D2 a union of n >= 3 distinct lines through 0 in R^2, and K in R^3 finite, nonempty. Then the functional
hull conv_D K is semialgebraic: {p in P, L(p) <= z <= U(p)}, with P semialgebraic and U, L polynomials of degree <= 2 on each of finitely many pieces.
(n = 2 is Meroni-Raita Theorem 1.4; n = 1 is planar convex hulls.) Not covered: lamination hull, infinite D2, other cones.

**Setting.** Angles of directions are taken mod pi. Pick three cyclically consecutive directions a,b,c of D2. A linear map makes them the side directions of an
equilateral triangle. Let Q be such a triangle, closed, with conv pi(K) in int Q. e_1,...,e_n are unit vectors of D2; indices are cyclic by angle.
Every direction of D2 other than the side directions a,b,c points strictly into Q from exactly one vertex, and, a,b,c being consecutive, none does so from V_ab or V_bc ("clean" vertices).
Each side of Q has a clean endpoint.
For M > -min z_k let W = W_M: Q -> R be the least D2-concave u with u(pi(k)) >= z_k and u >= -M at the vertices. As in HULL3: W is admissible, W = -M on dQ,
-M <= W <= max z_k, W is locally Lipschitz in int Q. Also W <= -M + C min_l d_l, where d_l = distance to side l (the right side is concave and admissible for C large),
so W is continuous on Q. W > -M in int Q (an interior zero of W+M >= 0 forces W = -M along D-lines through it, hence everywhere).
Sigma = union of the D-lines through the points of pi(K) and through the three vertices of Q.

**Proposition A.** On each component C of int Q \ Sigma, W is a polynomial of degree <= 2.

**Theorem from Proposition A.** Parts B and C of HULL3 use only: the sides of Q have directions in D2, D2-concavity, and Proposition A with finitely many cells
independent of M. Number of directions plays no role there. So they apply word for word with this Sigma.

## Proof of Proposition A
C denotes constants independent of eps. Put A_i = e_i e_i^T + eps I, L_i u = tr(A_i D^2u) = d_ii u + eps Lap u, F = max_i L_i, eps in (0, eps_0).
F is convex, 1-homogeneous and uniformly elliptic (eigenvalues of A_i in [eps, 2]).

**Step 1 (regularised problem).** Choose N larger than the Lipschitz constant of W near pi(K), and so large that
psi = max(-M, max_k [W(pi(k)) - N|x - pi(k)|]) satisfies psi <= W, with equality only on pi(K) and dQ, and psi > -M only in a compact part of int Q.
psi is Lipschitz. Let u = u_eps be the viscosity solution of min(-F(D^2u), u - psi) = 0 in int Q, u = -M on dQ.
Comparison: fix B > sup_Q |x|^2; for a supersolution v and eta > 0, v + eta(B - |x|^2) makes both branches strict (L_i drops by 2eta(1+2eps), and v + eta(B-|x|^2) > psi), so the doubling-of-variables argument applies (Crandall-Ishii-Lions, Theorems 3.2 and 4.1); Perron then gives existence, the barriers supplying the boundary values also at the corners. -M is a lower barrier and -M + C min d_l an upper one. u is the least supersolution of F <= 0 above psi with these boundary values.
By comparison of u(x+h) with u(x) + C|h| on Q cap (Q-h): |u(x)-u(y)| <= C|x-y|.

**Step 2 (u_eps -> W uniformly).** Let w be a uniform limit along eps -> 0. Each d_ii w <= 0 in the viscosity sense, so w is D2-concave; w >= psi, w = -M on dQ; so w >= W.
Where w > psi, w is a viscosity subsolution: max_i d_ii w >= 0. For eta > 0 and B > sup_Q |x|^2, w + eta(|x|^2 - B) satisfies max_i d_ii >= 2 eta > 0 there, a strict subsolution, lies below w, and W is a supersolution (also when eps = 0, as used here).
On the boundary of {w > psi}, w = psi <= W or w = -M = W. Comparison and eta -> 0 give w <= W.
Consequently for each r > 0 the contact set {u = psi} cap int Q lies within r of pi(K) for eps small (near dQ, u > -M = psi by the strong maximum principle). Off it F(D^2u) = 0.

**Step 3 (regularity, eps fixed).** F is convex and uniformly elliptic, so u is C^{2,alpha} locally in {u > psi} (Cabre-Caffarelli, Regularity for viscosity solutions of fully nonlinear equations F(D^2u) = 0, Topol. Methods Nonlinear Anal. 6 (1995), Theorem 1.2, for concave F; apply it to -u and G(M) = -F(-M)). At a contact-free flat half-ball on an open side, where u = -M,
Silvestre-Sirakov (arXiv:1306.6672), Theorem 1.2 (no differentiability of F needed), gives at boundary points quadratic expansions u = P + O(r^{2+alpha}) with F(D^2P) = 0 and uniform constants (eps fixed).
Applying the same interior estimate to u - P, which solves the equation with M -> F(M + D^2P) (convex, same ellipticity, 0 at M = 0), on balls of radius comparable to the distance d to the side gives |D^2u - D^2P| <= C d^alpha, so H = D^2u is continuous up to the side.
Only this qualitative continuity is used.

**Step 4 (second derivatives at the sides).** *At points of side l at distance >= delta from the vertices, |H| <= C_delta on the set where some L_i u = 0 with e_i not parallel to l.*
(i) Let V' be a clean vertex, between sides l and m, n_l, n_m the inner unit normals. For b = d_l d_m: d_ii b = 2(n_l.e_i)(n_m.e_i) <= 0 as V' is clean, and Lap b = 2 n_l.n_m = -1.
So L_i b <= 0 for all i, and C b >= psi + M for C large, since psi + M is supported in a compact part of int Q. Comparison gives u + M <= C d_l d_m on Q.
(ii) Let V be the other endpoint of l, and u_s(x) = u(V + (1-s)(x-V)), s > 0 small. It solves the same problem with obstacle psi_s, |psi_s - psi| <= Cs, both obstacles being -M where d_l < c.
On the two sides through V, u_s = -M; on the third side m, 0 <= u_s + M <= C s d_l by (i). Comparing with u + C s d_l and u_s + C s d_l (a linear term does not change D^2) gives |u_s - u| <= C s d_l.
So |(x-V).grad u| <= C d_l. On l the function (x-V).grad u vanishes (x - V is tangent and u is constant), so its inward normal derivative is bounded by C. With t, nu tangent and normal that derivative is
u_nu + ((x-V).t) u_{t nu}; the uniform Lipschitz bound of Step 1 controls u_nu, hence |x-V| |u_{t nu}| <= C.
(iii) On the side u_tt = 0. If L_i u = 0, e_i = c t + s nu, s != 0, then (s^2+eps) u_{nu nu} = -2cs u_{t nu}. So |H| <= C_delta.

**Step 5 (algebra where one direction is active).** Write g_j = -L_j u >= 0 on {u > psi}; there min_j g_j = 0. Let S_i = {g_i = 0, g_j > 0 for j != i}, an open set, on which u solves the linear equation L_i u = 0 and so is analytic.
Take i = 1, e_1 = (1,0), e_j = c_j(alpha_j, 1), mu^2 = eps/(1+eps), P = -u_yy, R = -2u_xy. Wherever g_1 = 0: u_xx = -mu^2 u_yy and
g_j = p_j (P + r_j R), p_j = c_j^2(1 - alpha_j^2 mu^2) + mu^2 -> c_j^2, p_j r_j = c_j^2 alpha_j, so r_j -> alpha_j.
Let r_+ > r_- be the largest and smallest r_j; for eps small these belong to the two angular neighbours e_2, e_n of e_1. Each r_j lies in [r_-, r_+], so all g_j >= 0 iff P + r_± R >= 0, and
(5.1) min(P + r_+R, P + r_-R) <= P + r_jR for every j.
In S_1, with Y = y/mu, Phi = P + iR/(2mu) is holomorphic in x + iY (check: P_x = -u_xyy, R_x = 2mu^2 u_yyy; with y = mu Y this is Cauchy-Riemann).
Phi takes values in the closed wedge V = {P + r_± R >= 0}, of opening pi - 2sigma, 0 < sigma <= C mu.
Let G(Phi) = |Phi|^beta cos(beta theta), theta the angle from the axis of V, beta = (pi/2)/(pi/2 - sigma), 1 < beta <= 1 + C mu. G is harmonic and positive inside V and zero on its boundary, and
(5.2) c|Phi|^{beta-1} dist(Phi, dV) <= G <= C|Phi|^{beta-1} dist(Phi, dV), dist(Phi,dV) comparable to min(P + r_+R, P + r_-R).
Define G_1 = G(Phi) on S_1, G_1 = 0 elsewhere on {u > psi}. On the boundary of S_1 in {u > psi}, g_1 = 0 and some g_j = 0, so by (5.1) Phi is in dV and G = 0.
So G_1 is continuous, >= 0, and subharmonic in (x,Y).

**Step 6 (the second gap is O(eps)).** Fix a compact convex C' in C. *Claim: for eps small, at every p in C' there is i with g_i(p) = 0 and an angular neighbour j = i±1 with 0 <= g_j(p) <= C eps.*
If two gaps vanish at p, (5.1) gives a neighbour with zero gap. Otherwise p is in some S_i, say S_1. As C' is away from Sigma there is delta > 0, independent of p, such that the strip
T = {|y - y(p)| < 3 delta} cap Q meets dQ only in points of two sides l not parallel to e_1, at distance >= delta from the vertices, and has distance >= delta from pi(K). For eps small T is free of the contact set (Step 2).
(i) *At the sides.* On T cap l with g_1 = 0: u_tt = 0, so g_l = eps|Lap u| <= C eps by Step 4. By (5.1) dist(Phi,dV) <= C eps, and |Phi| <= C/mu, |Phi|^{beta-1} <= (C/mu)^{C mu} <= 2 (if |Phi| <= 1 this is trivial). So G_1 <= C_1 eps there.
(ii) *Polynomial bound.* F(H) = 0 means some L_iu = 0, so |H|^2 <= (C/eps)(-det H). Now det H = (1/2) div(cof(H) grad u), and on a side, where u is constant, the normal flux (1/2) u_nu u_tt vanishes, so for a cutoff z (away from the vertices) that need not vanish on the sides,
int z^2(-det H) <= C int z|grad z||grad u||H|. (For fixed eps the odd reflection of u + M across a side is C^1 with bounded piecewise continuous second derivatives; mollify it to justify the integration by parts.) Hence int over |y-y(p)|<2 delta of |H|^2 <= C/eps^2, and so the integral of G_1 is <= C eps^{-3}.
(iii) *Decay.* G_2 = (G_1 - C_1 eps)_+ vanishes on the sides, so its extension by 0 is subharmonic in (x,Y) on the full strip R x {|y - y(p)| < 2 delta}. The mean value inequality on unit discs in (x,Y) gives G_2 <= eps^{-5} for |y-y(p)| <= delta.
With the origin and the unit of length chosen so that |x| <= 1 on T, compare on the rectangle |x| <= 1, |y-y(p)| <= delta with the harmonic function 2 eps^{-5} cos(x) cosh((y-y(p))/mu)/cosh(delta/mu): G_2(p) <= 4 eps^{-5} exp(-delta/mu) <= eps.
So G_1(p) <= C eps. By (5.2), if |Phi(p)| >= eps^2 then |Phi|^{beta-1} >= 1/2 and dist(Phi(p), dV) <= C eps; if |Phi(p)| < eps^2 this is trivial. So g_2 or g_n is <= C eps at p. []

Now {g_i = 0, all g_j >= 0} is a plane sector bounded by two rays, with opening bounded away from 0 and pi uniformly in eps, so the distance from H to the ray {g_i = g_j = 0} in the Claim is at most C g_j(H).
So on C', H lies within C eps of T_eps = union of the n rays rho_i = {g_i = g_{i+1} = 0, g_j >= 0 for all j}. As eps -> 0 these tend to R_+E_i, where E_i is determined up to scale by
e_i.E_ie_i = e_{i+1}.E_ie_{i+1} = 0 and e_j.E_ie_j <= 0. In particular det E_i < 0, and the E_i are pairwise non-proportional.

**Step 7 (uniform W^{1,2} bound for H).** Fix xi in R^2 for which the E_i xi are nonzero with pairwise distinct directions (all but finitely many directions xi). f = H xi = grad(u_xi) lies within C eps of a star X_eps of n rays in R^2 with angles separated uniformly in eps.
*Lemma.* For d > 0 there is a smooth 1-form b on R^2 with db = df1^df2 and |b| <= Cd on the d-neighbourhood of X_eps. Proof: by scaling, d = 1. Outside a fixed ball the neighbourhood is a disjoint union of half-strips with coordinates (rho,tau), |tau| <= 1.
Take b = (f1 df2 - f2 df1)/2 - d(chi rho tau)/2, chi = 0 in the ball and 1 outside the double ball; there b = -tau d rho. []
Let w_h(x) = (u(x + h xi) - u(x))/h, f_h = grad w_h, a C^1 map. F(D^2u) = 0 at both points, so tr(a D^2w_h) = 0 with a in conv{A_i}; ellipticity gives |Df_h|^2 <= (C/eps)(-det Df_h).
As h -> 0 f_h -> f locally uniformly (eps fixed), so f_h is within 2C eps of X_eps for h small. For a cutoff z supported in C':
int z^2|Df_h|^2 <= (C/eps)|int z^2 f_h^*(db)| = (C/eps)|int 2z dz ^ f_h^*b| <= (C/eps)(C eps) int z|grad z||Df_h|.
So int z^2|Df_h|^2 <= C int|grad z|^2, uniformly in h and eps. Let h -> 0 and use two linearly independent values of xi: ||DH_eps||_{L^2(C'')} <= C for C'' compactly inside C'.

**Step 8 (limit).** Averages of H_eps against test functions are bounded, as u_eps is. So H_eps is bounded in W^{1,2}(C''), and along a subsequence converges in L^2 and a.e., necessarily to H = D^2W, which is in W^{1,2}. By Step 6 H(x) is in the union of the R_+E_i a.e.
Write H = sum lambda_i E_i, lambda_i >= 0, at most one nonzero at each point. lambda_i is a Lipschitz function of H on this closed set, so lambda_i is in W^{1,2}, and grad lambda_j = 0 a.e. on {lambda_i > 0} for j != i.
The rows of H are curl-free, so a.e. on {lambda_i > 0} E_i(grad lambda_i)^perp = 0, and grad lambda_i = 0 as E_i is invertible. So DH = 0 a.e., H is constant on C'', and W is a quadratic there. Exhausting C proves Proposition A. []

## Remarks
- Mechanism: in the limit, along a chord in direction e_1 the function is f(y)x + g(y), so u_xy = f'(y) is constant on the chord and only the angular neighbour of e_1 selected by its sign can become active at either end. Steps 5-6 make this rigorous without knowing that chords exist.
- Step 7 is where uniformity is won: ellipticity loses 1/eps, and the distance to the rays gains eps.

## Checks run (COMPUTED)
- probe.py, seeds 0-29 for direction sets 3, 4, 4b and 0-19 for set 5 (110 configurations, 1-4 points, square Q, grids 16, 32, 64): on every tested cell of the arrangement through the points and the corners of Q the solution is a quadratic, residual <= 1e-9 at grid 64. Floating point, rational directions, finite M.
- check_algebra.py: the g_j formula, Cauchy-Riemann relations, edge rays (one-sided, det < 0), |H|^2 <= C(-det H)/eps, and the clean-corner barrier, on random direction sets. 0 failures.
