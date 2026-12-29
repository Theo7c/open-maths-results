# Optimal sets for the clamped plate on a closed manifold: |Lap u| <= k at the boundary
Labels: everything is PROVED by hand here unless marked CITED.

## 0. Results, and what is NOT proved here

**Setting.** M is a closed connected smooth Riemannian manifold, dimension n >= 2. mu = vol/vol(M), so mu(M) = 1; all integrals and L^2 norms use mu. |E| = mu(E). 0 < x < 1.
A_x = {u in H^2(M), |{u != 0}| <= x},  lam(x) = inf { int (Lap u)^2 / int u^2 : 0 != u in A_x }.

**Theorem A.** For every x in (0,1) there is a minimiser u, int u^2 = 1. Every minimiser is C^{1,1}, and what follows holds for every minimiser (sections 1 to 4 use nothing else; R45). Put Lam = lam(x) > 0 and
 Omega = { p : |B n {u = 0}| = 0 for some ball B around p }.
Then Omega is open and connected, |Omega| = x, u = 0 and grad u = 0 off Omega, Lap^2 u = Lam u in Omega. There is a number kappa > 0 (the multiplier) and r0, C with
 (0.1) int_B (Lap w)^2 - Lam w^2 >= int_B (Lap u)^2 - Lam u^2 - kappa s - C s^2,  s = |{w != 0}| - |{u != 0}|,
for every ball B of radius <= r0 and w in H^2(M) with w = u off B.
**Theorem B.** With k = kappa^(1/2): for every eta > 0 there is d > 0 with |Lap u| <= k + eta at all points of Omega at distance < d from M \ Omega.
**Theorem C** (section 8, comparison of k with the cap) and **Theorem D** (section 9, the statement used by roundAF-notes.md).

**Where curvature is used.** Theorems A, B and C need no curvature condition. Ric >= n-1 is used once: in Bochner's formula in section 9.

**List of everything not proved here**
1. *Upper end of the range of fractions.* Theorem C needs a fraction x1 with lam(x1) >= lam*(x1). For the round sphere, n >= 5, this is Theorem I3 of roundI-notes.md (proved there, reviewed R10; not repeated here; read with the radial value lam*, see section 8). For every other M, and for n = 2, 3, 4, it is a **hypothesis** in this text. (Later: for n >= 5 and Ric >= n-1 it is supplied by roundAL-notes.md, see section 8.)
2. (Removed: Caffarelli-Karp-Shahgholian, Theorem II, is no longer used; see cks-note.md.)
3. *Cited from general knowledge, source not opened:* linear elliptic theory on balls for metrics close to flat; Campanato's lemma; unique continuation for Laplace eigenfunctions (Aronszajn); Liouville's theorem; Faber-Krahn on the round sphere (cks-note.md).
4. Theorem D gives the pointwise input for the closing scheme of roundAF-notes.md. The scheme itself (its section 3, floating constants) is not part of this text.

**Credit.** C^{1,1} for minimisers of this type in R^n: G. De Philippis, J. Hirsch, M. Nahon, arXiv 2609.12180 (v2); section 3 uses their idea (the zero set gets sparse where D^2u is large). The rigidity of the good side of a blow-up: L. Caffarelli, L. Karp, H. Shahgholian, Ann. of Math. 151 (2000), 269-292, arXiv math/0010016, Theorem II (more than is used here); the computation in cks-note.md 2 (d) is that of H. W. Alt, L. Caffarelli, A. Friedman (1984). A monotonicity formula of the type of section 6.3 was known for n = 2: S. Dipierro, A. Karakhanyan, E. Valdinoci, arXiv 1808.07696.

**Conventions.** C is a constant depending on M, x, u only, and may change; C(t) depends also on t. "Void" = {u = 0}. Normal coordinates at y: B_r(y) is the ball |X| < r, D^2 is the matrix of second coordinate derivatives at that centre, and g = delta + O(r^2), Christoffel symbols O(r). If a Sobolev function in H^2 vanishes on a set E, then its first and second derivatives are 0 a.e. on E (apply the H^1 fact twice).

## 1. Existence
Take u_j in A_x, int u_j^2 = 1, quotients -> lam(x). H^2 norms are bounded. A subsequence converges weakly in H^2, strongly in L^2 and a.e. to u. Where u != 0, u_j != 0 for large j, so |{u != 0}| <= x. So u is a minimiser. If Lam = 0, u is constant, not 0, and |{u != 0}| = 1 > x. So Lam > 0. Write
 E0(w) = int (Lap w)^2 - Lam int w^2. So E0 >= 0 on A_x and E0(u) = 0.
**(1.1) |{u != 0}| = x for every minimiser.** If it were less, then E0(u + e phi) >= 0 for all phi supported in small balls and all real e, so Lap^2 u = Lam u on M. By the spectral decomposition u is an eigenfunction of -Lap with eigenvalue Lam^(1/2) > 0. Its zero set is null (CITED: unique continuation), against |{u != 0}| < 1.

## 2. The multiplier
For a smooth vector field X with flow F_t put u_t = u o F_{-t}. After the change of variables E0(u_t), int u_t^2 and |{u_t != 0}| are smooth in t:
 E0(u_t) = a(X) t + O(t^2),  |{u_t != 0}| = x + b(X) t + O(t^2),  b(X) = int_{u != 0} div X,  a, b linear.
b is not 0, since M is connected and 0 < |{u != 0}| < 1. If b(X) < 0 then u_t is in A_x for small t > 0, so a(X) >= 0. By linearity (add small multiples of a field with b < 0) b(X) <= 0 implies a(X) >= 0. Hence **a = -kappa b with kappa >= 0.**
*Two fields.* Let S be the set of points around which the indicator of {u != 0} is not a.e. constant in any ball. If S had at most one point p, the indicator would be constant on M \ {p}, which is connected as n >= 2. So S has two points, and there are X_1, X_2 with disjoint supports and b(X_i) = 1. Let r0 be so small that every ball of radius r0 misses one of the supports.
*(0.1) with kappa >= 0.* Let B, w be as there, X = X_i supported off B, w_t = w o F_{-t}. Off B, w = u. So |{w_t != 0}| = x + s + t + O(t^2), and E0(w_t) = E0(w) - kappa t + O(t^2), with O independent of w. For |s| small there is t = -s + O(s^2) with |{w_t != 0}| = x. Then 0 <= E0(w_t) = E0(w) + kappa s + O(s^2). As w = u off B and E0(u) = 0, this is (0.1). (r0 small makes |s| small.)

**(2.1) Fill inequality.** For r <= r0 let v solve Lap^2 v = Lam v in B = B_r(y), v - u in H^2_0(B); h = u - v. Then
 **int_B (Lap h)^2 <= (kappa + C r^2) |void n B|**, and int_B |D^2 h|^2 <= C |void n B|.
Proof. The form q(h) = int_B (Lap h)^2 - Lam h^2 on H^2_0(B) is >= (1 - C r^4) int (Lap h)^2 >= c int |D^2h|^2 for r0 small, so v exists. v is orthogonal to h in this form, so int_B[(Lap v)^2 - Lam v^2] = int_B[(Lap u)^2 - Lam u^2] - q(h). Take phi smooth, > 0 in B, 0 off B, flat at the boundary of B, and use w = v + e phi in (0.1): for all but countably many e the set {v + e phi = 0} is null in B (these sets are disjoint for different e), so s = |void n B| exactly. Let e -> 0: q(h) <= kappa s + C s^2 with s = |void n B| <= C r^n. QED
**There is no additive error**: if the void is null in B, h = 0. On the void D^2 u = 0 a.e., so D^2 v = -D^2 h there.

## 3. u is C^{1,1}
**(3.1) Regularity of the fill.** Let u_r(X) = u(rX)/r^2 on the unit ball B_1 (normal coordinates at y, metric g_r = g(r.), |g_r - delta| = O(r^2) with derivatives), v_r likewise; Lap^2 v_r = Lam r^4 v_r. Let M_r, p_r, c_r be the Lebesgue means over B_r of D^2u, grad u, u;
 Phi(r) = mean over B_r of |D^2u - M_r|^2,  m(r) = |M_r| + |p_r| + |c_r|,  sig(r) = |void n B_r| / r^n.
For fixed t < 1 and r <= r0:
 (a) sup_{B_tr} (|D^2 v - M_r| + r|D^3 v|) <= C(t) [Phi(r)^(1/2) + sig(r)^(1/2) + r m(r)].
Proof. Let P = l + (1/2) M_r X.X with l affine, chosen so that u_r - P has mean 0 and mean gradient 0. By Poincare twice, |u_r - P|_{H^2(B_1)} <= C Phi^(1/2). By (2.1) |v_r - P|_{L^2} <= C(Phi^(1/2) + sig^(1/2)). Lap^2 (v_r - P) - Lam r^4 (v_r - P) = -(Lap^2 P - Lam r^4 P), which with its derivatives is at most C r^2 (|M_r| + |grad l|) + C r^4 (|M_r| + sup|l|) <= C r m(r), since |grad l| <= C(|p_r|/r + |M_r|) and |l| <= C(|c_r|/r^2 + |p_r|/r + |M_r|). Interior estimates (CITED, uniform for metrics close to flat) give (a). QED
 (b) For t <= 1/2: Phi(tr) <= C1 t^2 Phi(r) + C(t) sig(r) + C(t) r^2 m(r)^2, with **C1 independent of t**. (Split D^2u = D^2h + D^2v; the first part gives t^{-n} sig, the second has oscillation <= C t (Phi^(1/2) + sig^(1/2) + r m) on B_tr.)
 (c) |M_tr - M_r| <= C(t) Phi^(1/2);  |p_tr - p_r| <= C(t) r(|M_r| + Phi^(1/2));  |c_tr - c_r| <= C(t) r (m + Phi^(1/2)).
**Fix t with C1 t^2 <= 1/4.** r_j = t^j r0, index j for values at r_j. Since sig <= C:
 Phi_{j+1}^(1/2) <= (1/2) Phi_j^(1/2) + C + C r_j m_j,  m_{j+1} <= (1 + C r_j) m_j + C Phi_j^(1/2).
With Y_j = m_j + 4C Phi_j^(1/2) this gives Y_{j+1} <= (1 + C r_j) Y_j + C, and as sum r_j is finite, Y_j <= C (1 + j). (Y_0 <= C(r0)|u|_{H^2}.) So **r_j m_j <= C t^{j/2}** and Phi_j <= C.
*The matrices are bounded.* By (a), |D^2v - M_j| <= K1 on B_{t r_j}. Suppose |M_j| >= 2K1. On the void |D^2v| = |D^2h|, so by (2.1) (|M_j|^2/4)|void n B_{j+1}| <= C|void n B_j|, and sig_{j+1} <= C t^{-n}|M_j|^{-2} sig_j. So there is M0 >= 2K1 with sig_{j+1} <= sig_j/4 whenever |M_j| >= M0. Along a run of indices with |M_j| >= M0, the sum of sig_j^(1/2) is <= C, by (b) so is the sum of Phi_j^(1/2) <= C(Phi_start^(1/2) + sum sig^(1/2) + sum r_j m_j), and by (c) M moves by at most C. At the start of the run |M| <= M0 + C, or j = 0. Hence |M_j| <= C for all j and all y. By Lebesgue's theorem |D^2u| <= C a.e. **So u is in C^{1,1}(M).** From now on u is this representative, and m(r) <= C.

## 4. The open set Omega
Omega as in Theorem A. (i) {u != 0} is open, inside Omega; (ii) |Omega \ {u != 0}| = 0 (countable cover), so |Omega| = x; (iii) off Omega u = 0, and grad u = 0, since near a zero with grad u != 0 the zero set is a hypersurface, hence null; (iv) Lap^2 u = Lam u in Omega, as in a ball with null void s <= 0 for all w = u + e phi and E0 >= 0 for both signs of e; so u is smooth in Omega; (v) every ball around a point of M \ Omega has a void part of positive measure.
(vi) *Omega is connected.* If Omega is the union of disjoint nonempty open Omega_1, Omega_2, let u_i = u on Omega_i, 0 elsewhere. By (iii) grad u_i is Lipschitz, so u_i is in H^2. Neither is 0. One quotient is <= Lam, with volume < x: against (1.1).

## 5. kappa > 0
Suppose kappa = 0. Then (2.1)'s proof gives int_B |D^2h|^2 <= C|void n B|^2 <= C r^{2n}. So (b) becomes Phi(tr) <= C1 t^2 Phi(r) + C(t) r^n + C(t) r^2. As n >= 2, Phi(r) <= C r^{2a} for any fixed a < 1 (choose t for a), uniformly in the centre. (Changing the centre of the normal coordinates changes D^2u by O(r).) By Campanato's lemma (CITED) D^2u is continuous. It is 0 a.e. on the void, so by (v) **D^2u = 0 on M \ Omega**.
Put F = Lap u: continuous on M, F = 0 off Omega, Lap F = Lam u in Omega. For e > 0 let psi = (F - e)_+ - (F + e)_-. It vanishes off the compact set {|F| >= e} in Omega. So
 int_{|F|>e} |grad F|^2 = -Lam int u psi.
Let e -> 0: psi -> F uniformly with bounded gradients in L^2, so F is in H^1(M), grad F = 0 a.e. where F = 0, and
 int |grad F|^2 = -Lam int u F = Lam int |grad u|^2.  Also int F^2 = Lam int u^2.
Expand u in eigenfunctions of -Lap, eigenvalues m_i >= 0, coefficients a_i, K = Lam^(1/2):
 sum (m_i - K)^2 (m_i + K) a_i^2 = sum (m_i^3 - K m_i^2 - Lam m_i + K Lam) a_i^2 = int|grad F|^2 - K int F^2 - Lam int|grad u|^2 + K Lam int u^2 = 0.
So only m_i = K occurs, u is an eigenfunction, its zero set is null: contradiction. **Hence kappa > 0.** This and sections 1 to 4 prove Theorem A.

## 6. Three lemmas
### 6.1 Density lemma
**Lemma 1.** Given eps > 0 there are eta, r1 > 0 such that: if y is in M \ Omega, r <= r1, M a symmetric matrix with (tr M)^2 >= kappa + eps, then NOT both: mean over B_r(y) of |D^2u - M|^2 < eta, and |void n B_r(y)| < eta r^n.
Proof. Suppose both. |M| <= C. Take z in B_{r/4}(y), normal coordinates at z with the frame transported from y; there the mean over B_{r/4}(z) of |D^2u - M|^2 is <= C(eta + r^2), and |u| <= C r^2, |grad u| <= C r. Choices, in this order:
 - w = w(eps): |N - M| <= w implies (tr N)^2 >= kappa + 3 eps/4.
 - t < 1 with t^n > q := (kappa + eps/4)/(kappa + eps/2). Put q1 = q/t^n < 1.
 - p with T := t^p <= 1/2 and C1 T^2 <= 1/4 (C1 from (b)).
 - then eta and r1 (r1^2 <= eta), at the end.
*One step.* Let rho <= r/4 and suppose C(t)[a + sig(rho)^(1/2) + rho] <= w/2, a^2 = mean over B_rho(z) of |D^2u - M|^2. By (a) (proof with M in place of M_r) |D^2v - M| <= w on B_{t rho}(z), so (Lap v)^2 >= kappa + eps/2 there, since Lap v = tr D^2v + O(rho). On the void Lap v = -Lap h a.e., so by (2.1), for r1 small,
 (kappa + eps/2)|void n B_{t rho}(z)| <= (kappa + eps/4)|void n B_rho(z)|, that is **sig(t rho) <= q1 sig(rho).**
*Blocks.* Let R_i = T^i r/4. As long as the condition of "One step" holds at the radii between R_0 and R_i: sig decreases geometrically; by (b) with T, Phi_{i+1}^(1/2) <= (1/2)Phi_i^(1/2) + C(T)(sig_i^(1/2) + R_i); so the sums of Phi_i^(1/2), sig_i^(1/2), R_i are <= C(t,p) eta^(1/2), and |M_{R_i} - M| <= C(t,p) eta^(1/2) by (c). Inside a block, a at radius t^l R_i (l < p) is at most t^{-pn/2} times its value at R_i. So the condition persists if C(t,p) eta^(1/2) is small against w; choose eta so. By induction it holds at all radii.
So the void share at z tends to 0: no z in B_{r/4}(y) is a density point of the void. The void is null in B_{r/4}(y), so y is in Omega. Contradiction. QED

### 6.2 Blow-ups
On R^n let E(w;B) = int_B (Lap w)^2 + kappa |{w != 0} n B| (Lebesgue measure). **Class G**: functions u on R^n, D^2u bounded, not identically 0, with E(u;B) <= E(w;B) for all balls B and w - u in H^2_0(B). For u in G: (2.1) (with constant kappa, no error, every r), section 4 (i) to (v) with Lam = 0, and Lemma 1 (every r > 0) hold, with the same, simpler proofs. Omega_u is defined as before.
**Lemma 2.** Let y_j in M \ Omega, r_j -> 0, u_j(X) = u(r_j X)/r_j^2 in normal coordinates at y_j. A subsequence converges in C^1_loc(R^n) to some u0 which is 0 or in G, D^2u_j -> D^2u0 in L^2_loc, and |{u_j = 0} n B| -> |{u0 = 0} n B| for every ball. The same holds for rescalings of a member of G at points off its open set, with r_j -> 0.
Proof. u_j(0) = 0, grad u_j(0) = 0, D^2u_j is bounded: C^1_loc convergence, D^2u_j -> D^2u0 weakly. Let w - u0 be in H^2_0(B_R), extended by u0. Let d > 0, chi = 1 on B_R, 0 off B_{R+d}; w_j = w in B_R, chi u0 + (1-chi) u_j in the shell. In the shell D^2w_j is bounded by C + o(1) for fixed d. (0.1), divided by r_j^n and rescaled (the Lam term is O(r_j^4), C s^2 is O(r_j^n)), gives
 E_j(u_j;B_{R+d}) <= E_j(w_j;B_{R+d}) + o(1) <= E(w;B_R) + C d + o(1),
E_j with the metric of u_j. Both parts of E are lower semicontinuous under this convergence. So E(u0;B_R) <= E(w;B_R) + C d; d -> 0 gives minimality. With w = u0, limsup E_j(u_j;B_R) <= E(u0;B_R), so both parts converge. So Lap u_j -> Lap u0 strongly in L^2(B_R), and D^2u_j strongly on smaller balls (interior estimate). QED

### 6.3 Monotonicity under a flat sheet
**Lemma 3.** Let u be in G (so D^2u is bounded), u = 0 and grad u = 0 on the plane {s = 0}. On s > 0 write u = r^2 v(tau, theta), tau = log r, theta in the open half sphere S+. ' = d/dtau, < > = integral over S+. Then int over all tau of <v''^2 + v'^2> is finite. Consequently every limit of u(rho x)/rho^2, rho -> 0, is homogeneous of degree 2 on s > 0.
Proof. v, v', v'' and the second derivatives of v in theta are bounded, v and v' vanish on the edge of S+ and v' is Lipschitz. In these coordinates dx = e^{n tau} dtau dtheta, and
 (6.1) F := Lap u = v'' + (n+2)v' + Av,  A = 2n + Lap_S.
*Variation.* Let zeta be smooth with compact support in R, and v_e(tau) = v(tau + e zeta(tau)). The function r^2 v_e on s > 0, joined to u on s <= 0, has bounded second derivatives (zero Cauchy data on the plane) and equals u near 0 and far away. So it is a competitor for both signs of e. Substitute tau -> tau + e zeta(tau) in the integral: F becomes F + e[2 zeta' v'' + zeta'' v' + (n+2) zeta' v'] and e^{n tau}dtau becomes e^{n tau}(1 - e(n zeta + zeta'))dtau, up to O(e^2). No derivative of D^2u is needed. The energy is thus differentiable at e = 0, with derivative 0. With zeta = e^{-n tau} b(tau):
 (6.2) int [ b'' <2Fv'> + b' <4Fv'' + (4-2n)Fv' - F^2 - kappa 1_{u != 0}> - 4n b <F(v'' + v')> ] dtau = 0.
*Algebra.* By (6.1), integrating by parts in theta (v' = 0 on the edge) and in tau,
 (6.3) 4<F(v'' + v')> = Q + J',  Q = <4v''^2 + 4|grad_S v'|^2 - 4(n-2)v'^2>,  J = <4v'Av + 2(n+3)v'^2 + 2vAv>.
 (Used: <v''Av> = <v'Av>' - <v'Av'>, <v'Av'> = 2n<v'^2> - <|grad_S v'|^2>; first for v smoothed in tau, then in the limit. 4(n+2) - 8n = -4(n-2).)
*Sign.* The first Dirichlet value of S+ is n-1: the function s is positive on S+, 0 on the edge, and Lap_S s = -(n-1)s. So <|grad_S v'|^2> >= (n-1)<v'^2>, and
 **Q >= 4<v''^2> + 4(n-1)<v'^2> - 4(n-2)<v'^2> = 4<v''^2 + v'^2>.**
*End.* (6.2) reads n int b Q = int b'' g1 + b' g2 with g1, g2 bounded. Take b = 1 on [-T,T], 0 off [-T-1,T+1], with |b'|, |b''| <= C, b >= 0. So int_{-T}^{T} Q <= C for all T. Rescaling by rho shifts tau by log rho, so int_{-T}^{T} <v'^2> -> 0 along rho -> 0. Convergence is in C^1, so the limit has v' = 0. QED
(Without the sheet the bad term -4(n-2)v'^2 is not controlled; that is why the formula was known for n = 2 only.)

## 7. Proof of Theorem B
Let L = lim_{d->0} sup{ (Lap u)^2 : points of Omega at distance < d from M \ Omega }, l = L^(1/2). Suppose **l^2 > kappa**; eps := l^2 - kappa.
**Step 1.** Take x_j in Omega, r_j = dist(x_j, M \ Omega) -> 0, |Lap u(x_j)| -> l, y_j in M \ Omega nearest to x_j. Blow up at y_j with r_j (Lemma 2); the points x_j go to xi, |xi| = 1. In B(xi,1) u_j solves the equation, so convergence there is smooth and |Lap u0(xi)| = l. So u0 is biharmonic and not 0 in that ball, its zero set there is null, and xi is in Omega0 := Omega_{u0}. Points of Omega at bounded rescaled distance from y_j are near M \ Omega, and Lap u = 0 a.e. off Omega; with strong L^2 convergence |Lap u0| <= l a.e. Lap u0 is harmonic in Omega0. So it is constant on the component D of Omega0 that contains xi. Replacing u by -u, Lap u0 = l on D. Off Omega0 u0 = 0, grad u0 = 0; this holds on the boundary of D.
**Step 2.** Let w = u0 on D, 0 off D. It is C^{1,1}, Lap w = l 1_D, |w| <= C(1+|x|^2).
Let K0 = R^n \ D. We show: **|K0| > 0, so K0 has interior points** (cks-note.md 2 (b)). If |K0| = 0 (D = R^n included), then Lap w = l a.e. on R^n with bounded D^2w, so w is a quadratic polynomial with constant D^2w = M, tr M = l, and u0 = w (K0 is null, continuity), whose zero set is null. By Lemma 2 the u_j satisfy both conditions of Lemma 1 at y_j for large j. But y_j is not in Omega: contradiction.
**Step 3.** By cks-note.md 2 (c) there is a ball in K0 that touches the boundary of D at a point z. As D is a component of Omega0, z is not in Omega0. Axes at z: the ball lies in x_n < 0 and its boundary is tangent to {x_n = 0}. For rho_i -> 0 let U_i(X) = u0(z + rho_i X)/rho_i^2, and w_i, D_i the same rescalings of w, D. A subsequence of U_i converges to some u^(0) (Lemma 2), and w_i -> (l/2)(x_n)_+^2 in C^1_loc (cks-note.md 2 (d)). On a compact part of x_n > 0, w_i > 0 for large i, so it lies in D_i, where U_i = w_i: so u^(0) = l x_n^2/2 on x_n > 0. By continuity u^(0) = 0 and grad u^(0) = 0 on the plane. Every plane point is a limit of boundary points of D_i (near it lie points of D_i and of the rescaled ball), and these are not in Omega_{U_i}.
Class S: members of G with u = l x_n^2/2 on x_n >= 0 and u = 0, grad u = 0 on x_n = 0, and with
 **(P) no plane point lies in Omega_u.**
*u^(0) is in S.* If a plane point y is in its open set, u^(0) is biharmonic, hence analytic, in a ball B around y, equal to l x_n^2/2 on half of it, so on all of B. Take boundary points Y_i of D_i with Y_i -> y. They are not in Omega_{U_i}. By Lemma 2, D^2U_i -> diag(0,..,0,l) in L^2 and the void share -> 0 on a ball around Y_i of fixed radius. That contradicts Lemma 1.
*Induction.* If u is in S and e a plane point, every blow-up limit of u at e is in S: the plane and the form above it are kept, and (P) follows by the same argument with Y_i = the plane point y itself, which is not in the open set of any rescaling, by (P) for u.
**Step 4.** Let u^(1) be a blow-up limit of u^(0) at 0. It is in S and, by Lemma 3 on x_n < 0, homogeneous of degree 2 about 0. Let e_1,...,e_{n-1} be the unit vectors of the plane and u^(i+1) a blow-up limit of u^(i) at e_i. Inductively u^(i) is in S, homogeneous of degree 2 about 0, and does not depend on x_1,...,x_{i-1}. Then u^(i+1) is in S, homogeneous by Lemma 3, independent of x_1..x_{i-1}, and also of x_i: for U_rho(X) = u^(i)(e_i + rho X)/rho^2 homogeneity gives
 U_rho(X + c e_i) = (1 + rho c)^2 U_rho(X/(1 + rho c)) -> the same limit as U_rho(X).
So u^(n) depends on x_n only, and u^(n) = a x_n^2/2 on x_n < 0.
**Step 5.** If a != 0, the zero set is the plane, null, so plane points are in the open set, against (P). If a = 0, u^(n) = (l/2)(x_n)_+^2 is in G. Move the plane by the flow of zeta e_n, zeta >= 0 a bump: the energy changes at first order by (l^2 - kappa) int zeta over the plane. [The boundary moves by zeta towards the positive side; inside, du/dt = -zeta l x_n; the first variation of int (Lap u)^2 is -l^2 zeta (lost region) + 2 l . l zeta (boundary term); of kappa|{u != 0}| it is -kappa zeta.] Minimality for both signs gives l^2 = kappa. Contradiction in both cases. So l^2 <= kappa. QED

## 8. The multiplier and the cap
**Cap value.** On the unit sphere S^n, normalised measure, let D_x be a geodesic ball of measure x, radius R. **lam*(x)** = first value of the clamped problem on D_x among radial functions; u* its eigenfunction, int u*^2 = 1; **k*(x)** = |Lap u*| on the boundary.
*Facts.* With K^2 = lam*, a radial eigenfunction is a I + b J, I and J the regular solutions of Lap I = K I, Lap J = -K J. Two independent ones would give I(R) = I'(R) = 0, impossible as I > 0. So the value is simple and lam* is smooth in x. If also Lap u* = 0 on the boundary, then aI(R) = bJ(R) = 0, so a = 0 and J(R) = J'(R) = 0, impossible. So k* > 0, and Hadamard's formula gives **d lam*/dx = -k*^2 < 0.**
**Theorem C.** *Let 0 < x0 < x1 < 1 and suppose*
 **(U) lam(x1) >= lam*(x1).**
*If lam(x) < lam*(x) for some x in [x0,x1], then there are y in [x0,x1) and r < 1 with lam(y) = r lam*(y), and every minimiser at y has* **0 < kappa <= r k*(y)^2, so k < k*(y).**
Proof. lam is lower semicontinuous (as in section 1). So lam/lam* has a minimum r < 1 on [x0,x1], at some y, and y < x1 by (U). With a field X, b(X) = 1, section 2 gives lam(y+h) <= lam(y) - kappa h + O(h^2) for small h > 0. And lam(y+h) >= r lam*(y+h) = r lam*(y) - r k*(y)^2 h + O(h^2). Compare. QED
*The lower end x0 needs no hypothesis*: only larger fractions are used. (If y > x0, smaller fractions give equality, kappa = r k*^2.)
**What is known about (U).**
- *Round sphere, n >= 5.* Theorem I3 (roundI-notes.md): there is e_n > 0 such that every smooth open Omega in S^n with |S^n \ Omega| <= e_n has Lam(Omega) >= Lam(cap of the same volume). Its proof uses the cap only through radial functions (the comparison function w in its section 1, and a radial trial function for the upper bound), so its inequality holds with lam* (its equality clause is not needed). Consequence: **(U) holds for every x1 in (1 - e_n, 1).** *Proof.* Let u be a minimiser at x1. Cut u off at distance d from M \ Omega (with a smoothed distance function): as |u| <= C dist^2, |grad u| <= C dist and |{p in Omega : dist < 2d}| -> 0, the cut functions converge to u in H^2. Each has compact support in Omega, so it lies in a smooth open Omega' inside Omega with x1 - d' < |Omega'| <= x1. I3 gives quotient >= lam*(|Omega'|) >= lam*(x1). Let d -> 0.
 So on S^n, n >= 5, **Theorem C holds for every 0 < x0 < 1, with any x1 close enough to 1**; e_n is not explicit and may depend on n, which does not matter here.
- *Every other M with Ric >= n-1, n >= 4:* Theorem AL of roundAL-notes.md, sections 1 to 3 (added by the author 2026-12-29 04:26Z; reviewed R35, same family, HOLDS; it cites the Berard-Besson-Gallot isoperimetric inequality). So for n >= 5 (U) holds on every M with Ric >= n-1, for x1 near 1 depending on M.
- *Otherwise (no curvature bound, or the round sphere with n = 2, 3, 4):* (U) is not proved here. If M satisfies the inequality at one single fraction x1, Theorem C applies below x1.

## 9. The statement used by roundAF-notes.md, section 2
**Theorem D.** *Let M be closed, connected, dimension n >= 2,* **Ric >= n-1**, *0 < x < 1, u a minimiser for lam(x) = Lam, int u^2 = 1, Omega and kappa as in Theorem A, k = kappa^(1/2), K = Lam^(1/2),* **K <= n-1**. *Put f = -Lap u in Omega; z in H^1_0(Omega) the solution of -Lap z = u; delta = f + k - Lam z; w = u - f/K; P = |grad u|. G = Green operator of Omega with zero boundary values. Then*
 1. int_Omega f = 0, int z f = 1, delta is harmonic, int delta f = 0, and **0 <= delta <= 2k in Omega**;
 2. **K w_- <= delta/2 in Omega**;
 3. Phi = u^2 + 2kz - Lam z^2 - (2/K)(P^2 + u delta) satisfies Lap Phi <= -2 w delta, and **Phi >= -G(2 w_- delta) >= -(1/K) G(delta^2) in Omega.**
*If moreover u comes from Theorem C (on S^n, n >= 5: whenever the inequality lam >= lam* fails somewhere on [x0,1)), then also* **Lam = r lam*(x), r < 1, and k <= r^(1/2) k*(x).** Since lam* decreases, K <= n-1 holds as soon as lam*(x0) <= (n-1)^2.
Together: lam >= lam* on [x0,x1] follows if the closing scheme excludes every u with properties 1 to 3, Lam < lam* and k < k*. As a smooth Omega of measure x has Lam(Omega) >= lam(x), this gives the inequality for all of them.

**Maximum principle (MP).** *Let S be continuous and bounded in Omega, Lap S >= -h weakly, h >= 0 bounded, and suppose S <= C Z1 + o(1) as the point approaches M \ Omega, Z1 = G1. Then S <= G h.* Proof. Let smooth open Omega_j increase to Omega, om_j harmonic measure at a point p. S(p) <= int S dom_j + G_{Omega_j}h(p). Given e, for large j S <= C Z1 + e on the boundary of Omega_j, and int Z1 dom_j = Z1(p) - G_{Omega_j}1(p) -> 0. QED
(So no regular boundary point is needed; z may fail to tend to 0 at a polar set. |z| <= C Z1.)
*Boundary behaviour.* As the point tends to M \ Omega: u -> 0 and P -> 0 uniformly (C^{1,1}), and |f| <= k + o(1) (Theorem B). f is bounded.
**Proof of 1.** int_M Lap u = 0. int z f = int grad u . grad z = int u^2 = 1. Lap f = -Lam u = Lam Lap z, so delta is harmonic; int delta f = -int delta Lap u = 0, as u is an H^2 limit of functions with compact support in Omega (section 8). -delta = -(f+k) + Lam z <= o(1) + C Z1 and delta - 2k = f - k - Lam z <= o(1) + C Z1. By (MP) with h = 0, both are <= 0.
**Proof of 2.** Lap w = -f + K u = K w, so Lap w_- >= K w_- >= 0 and S = K w_- - delta/2 is subharmonic. K w_- = (f - Ku)_+. Near the boundary S is the larger of (f-k)/2 - Ku + Lam z/2 and -(f+k)/2 + Lam z/2, both <= o(1) + C Z1. (MP).
**Proof of 3.** Write g = |grad z|, b = 2/K, f = Lam z - k + delta.
 Lap(u^2 + 2kz - Lam z^2) = 2P^2 - 2uf - 2ku + 2Lam zu - 2Lam g^2 = 2P^2 - 2Lam g^2 - 2u delta.
 Bochner with **Ric >= n-1**: Lap P^2 >= (2/n)f^2 + 2(n-1)P^2 - 2 grad u . (Lam grad z + grad delta).
 Lap(u delta) = -f delta + 2 grad u . grad delta: the grad delta terms cancel. So
 Lap Phi <= [2(1 - b(n-1))P^2 + 2b Lam P g - 2 Lam g^2] - (2b/n) f^2 + b f delta - 2u delta.
 The bracket is <= 0 if b^2 Lam <= 4(b(n-1) - 1), that is 4 <= 8(n-1)/K - 4, that is K <= n-1. And b f delta - 2u delta = -2w delta <= 2w_- delta. Finally -Phi <= o(1) + C Z1 near the boundary, so (MP) with S = -Phi gives Phi >= -G(2w_- delta); use 2. QED
