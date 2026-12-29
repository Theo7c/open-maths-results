# The clamped-plate inequality for volume fractions up to 1/2, in every dimension n >= 4: one proof
Scope label: **partial theorem (every dimension n >= 4, fractions <= 1/2 only), computer-assisted**. No Lean. No novelty claim.
Labels: PROVED = by hand, written out here. COMPUTED = interval-arithmetic certificate. CITED = outside theorem.
[S] = exact algebra checked by `python half-check.py all` (n is a symbol there; exceptions named in section 9).

## 0. Result
**Theorem.** Let n >= 4 be an integer, (M,g) a compact connected smooth Riemannian n-manifold without boundary, Ric >= (n-1)k, k > 0. Let Omega in M be a nonempty open set with smooth boundary (Omega on one side of it) and vol(Omega)/vol(M) <= 1/2; it may be disconnected. Let Omega* be the geodesic ball (cap) in the round n-sphere S of curvature k with vol(Omega*)/vol(S) = vol(Omega)/vol(M), and

Lam(Omega) = inf { ∫(Δu)² / ∫u² : 0 ≠ u in H²₀(Omega) }.

Then **Lam(Omega) >= Lam(Omega*)**, with equality if and only if M is isometric to S and Omega is a cap.

I know of no GAP in the chain. It rests on: Levy-Gromov and its rigidity (CITED, section 1); the certificates of section 9 (COMPUTED); the rest is by hand here.

**New in this text (needs a reader first)**
- H1. Equality case for sets of finite perimeter, so no regularity of isoperimetric sets is used (1.2, Step 6 of section 3).
- H2. In section 7: the lemma for large Y written out with new constants; step (c) shortened; the case rho0 >= n/4 of (d) proved directly from X >= 0; the bound for h <= -8 is 2.9, not 3.9 as in the working notes (1.59 is needed); .5858 replaced by .5857.
- H3. Everything else is n5-note.md, roundL-notes.md and roundU-notes.md with n kept and every step redone for general n.

**Where the n = 5 and n = 4 texts used the dimension**
| Place | n = 5 text | General n |
|---|---|---|
| Measure, unit sphere | sin⁴t, m = 4, unit 4-sphere | sin^m t, m = n-1, unit m-sphere |
| Regularity of isoperimetric sets | smooth as n <= 7 | not used: (1.2) is stated for Borel sets |
| (2.2) | K² >= 60, mu = 12, λ_D = 5 | K² >= 2n(n+1), 2(n+1), n |
| 4.7 Lemma A, 6.4 G3 | n = 5 | need n > 2 only |
| (5.4) | y_ < 119.14 | y_ < Y(n), needed for n <= 20 only |
| M0 > 0, G2 > 0 | one certificate each at n = 5 | M0: n = 4..20 singly, n >= 21 section 7. G2: n = 4, 5, 6 singly, n >= 7 section 8 |
| All other steps of sections 2 to 6 | - | true for every real n >= 3 as they stand |

**Asked: can M0, or the single runs, be avoided?** Not cheaply. The run of section 8 with n >= 4 was not completed (3.1 million boxes in one chart, none failed, 9,727 starting boxes untouched), so m-all.py stays for n = 4, 5, 6. M0 is used once, for theta0' > 0, that is to compare g(t)² with y'/H' at a LATER time; G2 compares at the same time only. I saw no short substitute and did not search.

## 1. Cited tools
Scaling gives k = 1. (From section 7 on, k means n/K.) S is the unit n-sphere, m = n-1, R in (0, pi/2] the radius of Omega*. I(v) is the perimeter of a cap of fraction v divided by vol(S).

**1.1 CITED: Levy-Gromov.** Per(E)/vol(M) >= I(vol(E)/vol(M)) for E in M of finite perimeter. Source: Gromov, Appendix C of "Metric structures for Riemannian and non-Riemannian spaces" (not opened by me), for smooth E; the general case follows by smooth approximation, as I is continuous. Direct source for finite perimeter: arXiv 1610.05044, Thm 1.1 (sources-note.md section 1).

**1.2 CITED: rigidity for Borel sets.** F. Cavalletti, F. Maggi, A. Mondino, "Quantitative isoperimetry à la Levy-Gromov", arXiv 1707.04326 (Comm. Pure Appl. Math., doi 10.1002/cpa.21808), first theorem (label thm:CD in the arXiv source, which I opened; statement read, proof not). For v in (0,1) there is C(n,v) with
pi - diam(M) <= C·(I_M(v) - I(v))^{1/n}, and for every Borel E in M of fraction v some ball B of fraction v in the model sense (radius r with S-fraction v) has fraction(E Δ B) <= C·(Per(E)/vol(M) - I(v))^η, η > 0.
Here I_M(v) is the infimum of Per(E)/vol(M) over sets of fraction v. The hypothesis CD(n-1,n) for M with its normalised volume is Ric >= n-1, and their perimeter is the usual one on a smooth manifold (both standard).
*Consequence.* If Per(E)/vol(M) = I(v) for ONE set E of finite perimeter and fraction v in (0,1), then I_M(v) = I(v) by 1.1, so diam(M) = pi (Myers: diam <= pi), M is isometric to S (Cheng's maximal diameter theorem, standard, not opened), and E is a cap up to a null set.
This replaces the classical argument through smooth isoperimetric regions, which fails as it stands from dimension 8 on.

Textbook facts used without reference: Bochner, coarea (also for Sobolev functions, with perimeters), Sard, compact embedding of H²₀, analyticity of solutions of elliptic equations with analytic coefficients.

## 2. Setting: the radial mode on a cap
m = n-1, 0 < R <= pi/2. B_R is the cap of radius R; c = cot t; dash = d/dt.

Let I, J be the radial solutions on S, regular at the pole, of ΔI = KI, ΔJ = -KJ with I(0) = J(0) = 1. A radial solution of Δ²U = K²U regular at the pole is a combination of I and J. It satisfies U(R) = U'(R) = 0 for some choice exactly if I J' - J I' = 0 at R. Let **K = K(R)** be the smallest positive root.

**(2.1) Position of K.** For radial f, Δ(f'Y) = (Δf)'Y, where Y is a first spherical harmonic in the angle. So J' solves the Dirichlet problem in the angular sector "one" when J'(R) = 0. Let f1(R)² be the first K with J(R) = 0 and mu(R) the first K with J'(R) = 0. Before f1² we have J > 0, J' < 0, so IJ'-JI' < 0; at mu it equals -JI' > 0. Between f1² and mu it changes sign. Hence f1(R)² < K(R) < mu(R), so J(R) < 0 and **J' < 0 on (0,R]** (mu decreases in R, so J' has no zero there while K < mu(R)).

**(2.2) K² >= 2n(n+1) for R <= pi/2.** U'Y vanishes on the boundary, so
∫(ΔU)² = -∫U'(ΔU)' >= mu(R) ∫U'² >= mu(R) λ_D(B_R) ∫U².
On the hemisphere mu = 2(n+1) (function x_1 x_{n+1}) and λ_D = n; both are larger on smaller caps. In particular K > n.

**(2.3) The mode, R <= pi/2.** Take U = (1/2K)( I/I(R) - J/J(R) ) and set
P = -U', U0 = |J'| / (2K|J(R)| sin t), V0 = I' / (2K I(R) sin t), W = U0 - V0, so P = W sin t and (ΔU)' = K(U0+V0) sin t.
U0 and V0 solve f'' + (n+1)c f' + (K-n)f = 0 and f'' + (n+1)c f' - (K+n)f = 0. Since K > n, (sin^{n+1}t U0')' < 0, so **U0 decreases**; similarly **V0 increases**. They agree at R because U'(R) = 0. So on (0,R): W > 0, P > 0, U = ∫_t^R P > 0.
At R: W'(R) < 0, so P has a simple zero.

**(2.4) Variables.** rho = V0/U0 in (0,1), xi = (1-rho)/(1+rho), q = xi², R1 = -U0'/U0 > 0, R2 = V0'/V0 > 0, and
V = (ΔU)'/P = K/xi, s = U/P, A = -P'/P, w = A + c = -W'/W > 0, a = sV, X = nc - aq, d = w - X, l = w+a+c, beta = (V-n)/w, lt = beta + X - (n+2)c, G = lt - X.
Then [S]
w = (R1-R2)/2 + (R1+R2)/(2xi), X = (R1-R2)/2 + (R1+R2)xi/2, w xi - X = (1-xi)R2;
s' = -(1-s(w-c)), w' = w²-(n+1)cw+V-n, V' = dV, q' = -2dq, a' = a(d+w-c)-V, X' = qV-n-(n+1)cX+X²;
R1' = K-n+R1²-(n+1)cR1, R2' = K+n-R2²-(n+1)cR2.
(X in terms of R1, R2 is the identity a q = nc - X, that is K U = n cos t (U0+V0) + sin t (U0+V0)'. This is K²U = Δ(ΔU) with (ΔU)' = K(U0+V0) sin t.)

**(2.5) The transformation.** With b = 1-s(w-c) put
L = l, y = (w²+1+V)/l, D = A' + K²s² + (1-msc)V, f = exp ∫_t^R (y-A), H = l/f², KK = H' + mcH, g = f(1-sy)/b.
f is also viewed as a function of s (s is strictly decreasing, section 4); then g = f - s f_s. Then [S]
D = l' + 2l(y-A), D' = (2A-mc)D + m(1+c²)l, **H' = D/f², KK' = 2yH'**.
From the second, (sin^m t P² D)' = m(1+c²) sin^m t P² l > 0 and the bracket is 0 at the centre, so **D > 0, H' > 0, KK > 0, KK' > 0**. Also (sin^m t H)' = sin^m t KK.
End behaviour (power series): at 0, y/t, tf and H/t have positive finite limits, KK(0) = nH'(0). At R, with e = R-t: A, l, y = 1/e + O(1), s = e/2 + O(e²), V ~ h/e with h > 0, f = 1 + O(e). So H - y is bounded there, and H -> ∞.

## 3. (R) implies the theorem for fractions <= 1/2
**(R)**: there are differentiable theta0, theta on (0,R) with 0 < g² < theta0 < theta, theta0' > 0, y > theta H, y' - theta H' > 0, y' - theta H' - theta' H/2 > 0.

**Proposition 3.1.** Let 0 < R <= pi/2, let (R) hold on B_R, and let Omega have the volume fraction of B_R. Then Lam(Omega) >= K(R)², and equality forces M = S and Omega a cap.

*Step 1, a convex function.* y' > theta H' > 0, and y runs from 0 to ∞. Define Psi(y(t)) = 2y(t)H(t) - KK(t). By KK' = 2yH', Psi' = 2H and Psi'' > 0. So Psi(v) = sup_t {2H(t)v - KK(t)}, and Psi(v) = v² + O(v). Set J(a0,η) = a0² Psi(|η|/a0), J(0,η) = |η|². It is continuous, |J| <= C(a0²+|η|²).

*Step 2, two-sided bound.* For each t and v >= 0, at that t:
2Hv - KK <= Psi(v) <= 2Hv - KK + (v-y)²/g². (3.1)
Left: definition. Right: it is enough that for all r
KK(r)-KK(t)-2y(t)[H(r)-H(t)] >= g(t)²[H(r)-H(t)]², (3.2)
because then the line at r exceeds the line at t by at most 2B(v-y)-g²B² <= (v-y)²/g², B = H(r)-H(t).
For r > t the left side is 2∫_t^r [y(z)-y(t)]H'(z)dz, and y(z)-y(t) >= ∫_t^z theta0 H' >= theta0(t)[H(z)-H(t)]; so it is >= theta0(t)B².
For r < t fix r, let δ(z) = H(z)-H(r) and j(z) = KK(r)-KK(z)+2yδ-theta δ². Then j(r) = 0 and j' = 2δ(y'-theta H'-theta'δ/2). The bracket is affine in δ and positive at δ = 0 and δ = H, and 0 <= δ <= H. So j(t) >= 0, which is (3.2) with theta >= g².

*Step 3, lower bound.* Let F >= 0 be in H¹₀(Omega), E_v = {F > v}, and r(v) the radius of the cap with the volume fraction of E_v. Suppose r(0) < R. On {F > 0} use the left half of (3.1) at the radius t = r(F(x)):
∫J(F,∇F) >= ∫ 2H(r(F))F|∇F| - ∫KK(r(F))F².
By coarea the first term is 2∫_0^∞ vH(r(v))Per(E_v)dv. The second is 2∫_0^∞ v ∫_{E_v} KK(r(F)) dv. For 0 < z < r(v), the part of E_v where r(F) > z has volume fraction at most that of E_v minus that of the cap B_z (its complement in E_v is a set {F >= τ}, of fraction at least that of B_z). KK increases, so, with ω the area of the unit m-sphere,
(1/vol M)∫_{E_v}KK(r(F)) <= (1/vol S)∫_{B_{r(v)}}KK = (ω/vol S) sin^m r(v) H(r(v)).
Therefore
∫J(F,∇F) >= 2 vol(M) ∫_0^∞ vH(r(v)) [Per(E_v)/vol M - Per(B_{r(v)})/vol S] dv >= 0 (3.3)
by Levy-Gromov (1.1). Only sets {F > v} of finite perimeter occur (coarea, almost every v), and no smoothness of them is used. H and KK are bounded on [0,r(0)], so all integrals are finite.

*Step 4, upper bound.* Let u be in C_c^∞(Omega), p = |∇u|, v = |u|, F = p f(v/p), and F = c_f v where p = 0, with c_f = lim f(s)/s as s -> ∞ (finite, positive). The expansions at both ends show f_s and g are bounded, so F is a Lipschitz function of (v,p) and F is in H¹₀.
Where v, p > 0, choose t with s(t) = v/p and put e = ∇v/p. Multiply (3.1) by F² at argument |∇F|/F. The coefficient of |∇F| is -2F(y-g²H)/g² < 0, as y > theta H > g²H. So |∇F| may be replaced by e·∇F there:
J(F,∇F) <= Up := 2HF e·∇F - KK F² + |∇F-yFe|²/g².
Write D²v in a frame starting with e as (x1, ζ; ζ, T), and Z = beta_s p ∇v with **beta_s(t) = 2 cot t**. Then
|D²v|² + m p² - K²v² - Up + div Z = |ζ|² + |T + cp Id|² >= 0. (3.4)
Check: ∇F = (f_s p + g x1)e + gζ and f_s + Ag = yf, so ∇F-yFe = g[(x1-Ap)e+ζ]; this cancels x1² and one |ζ|². Also div Z = beta_s' p² + (2beta_s - s beta_s')p x1 + beta_s p tr T, with beta_s' = dbeta_s/ds = 2(1+c²)/b. The coefficient of p x1 and the constant term vanish [S, lines I6, I7]; tr T matches the square.
Integrate over {v > ε} for a regular value ε of |u|. The outer normal is -e, so the flux of Z is -∫2cot(t)p² <= 0. **This is where R <= pi/2 is used.** Where p = 0 and v > ε, almost everywhere D²v = 0, ∇F = 0, div Z = 0 and J = Psi(0)c_f²v², where
-Psi(0)c_f² = K² + nP'(0)²/U(0)² > K²
(multiply D by P² and let t -> 0; (ΔU)' = K²U(0)t/n + ...). Let ε -> 0 (Sard, dominated convergence; on {u = 0} all terms vanish almost everywhere). By Bochner, ∫(Δu)² = ∫|D²u|² + ∫Ric(∇u,∇u) >= ∫|D²u|² + m∫p². Hence
∫J(F,∇F) <= ∫(Δu)² - K²∫u². (3.5)

*Step 5, inequality.* supp u is compact in Omega, and Omega minus supp u is open and not empty (otherwise Omega would be compact and open, so all of M, as M is connected). So r(0) < R, and (3.3), (3.5) give ∫(Δu)² >= K²∫u². C_c^∞ is dense in H²₀.

*Step 6, equality.* A minimiser u in H²₀(Omega) exists by compactness; suppose its value is K². Take u_j -> u in H², u_j in C_c^∞. F_j -> F in L², and ∇F_j -> ∇F weakly. J(F,∇F) is the supremum of 2H(t)F ν·∇F - KK(t)F² over a countable dense set of t and unit fields ν; taking finite maxima, passing to the limit with each fixed choice and using monotone convergence gives ∫J(F,∇F) <= liminf ∫J(F_j,∇F_j) <= 0.
For ε > 0 let F_ε = (F-ε)₊. If r_F(ε) = R, then F > ε almost everywhere in Omega, and coarea on {0 < F < ε} gives Per(Omega) = 0, which is false. So (3.3) holds for F_ε. As ε -> 0, ∫J(F_ε,∇F_ε) -> ∫J(F,∇F) <= 0, and the right sides converge by monotone convergence. (H > 0, and by 1.1 every bracket in (3.3) is >= 0.) So for almost every v > 0 with |E_v| > 0 the set E_v has finite perimeter and equality in Levy-Gromov; its fraction is in (0, 1/2]. F is not 0, so such v exist, and by 1.2 M = S and these E_v are caps up to null sets. They are nested. Their union {F > 0} is a cap B' of radius R' <= R, and u = 0 almost everywhere outside B'.
If R' < R: extended by 0, u is in H²₀ of a concentric cap of radius R and has quotient K², which is the minimum there by Step 5 (applied on S). So u solves Δ²u = K²u on it, is real-analytic, and vanishes on an open shell: u = 0, a contradiction. So R' = R, Omega = B' up to a null set, and Omega = B' as its boundary is smooth. ∎

**Value for the cap.** U in H²₀(B_R) has quotient K(R)², and Step 5 with M = S, Omega = B_R gives the other inequality. So Lam(B_R) = K(R)² when (R) holds. Then 3.1 is the theorem for the fraction of B_R; the "if" part of the equality statement is clear.

## 4. Elementary facts on (0,R), R <= pi/2 (PROVED, in this order)
**4.1 X > 0, 0 < d, X < w xi.** The last two are w xi - X = (1-xi)R2 > 0. So V' = dV > 0 and qV = K²/V decreases strictly. At a zero of X, X' = qV - n. X(R) = n cot R >= 0. Suppose X <= 0 somewhere. X > 0 just before R: clear if R < pi/2, and if R = pi/2 then X(R) = 0 with X' -> -n. So if X is negative somewhere, it later returns to 0 at some t2 < R with X' >= 0. So qV >= n at t2, and qV > n before t2. Then X > 0 near 0 (X = x1 t+..., (n+2)x1 = qV(0)-n > 0), so X first crosses down at a point where qV <= n, before t2: contradiction. If X only touches 0, there qV = n and X'' = (qV)' < 0, so X < 0 just after: excluded.

**4.2 W is log-concave in x = 1 - cos t.** (Uses only the equations of U0, V0.) Let r = R1/sin t = -d(log U0)/dx. Then x(2-x)r_x = K-n + x(2-x)r² - (n+2)(1-x)r. At x = 0, r = r0 = (K-n)/(n+2) and (n+4)r_x = 2r0²+(n+2)r0 > 0. At a first zero of r_x, x(2-x)r_xx = 2(1-x)r²+(n+2)r > 0, impossible. So r increases, log U0 is concave and 1/U0 is increasing and convex. V0 is a hypergeometric series in x/2 with positive coefficients, so it is increasing and convex. So rho = V0/U0 is convex and < 1, log(1-rho) is concave, and log W = log U0 + log(1-rho) is concave.

**4.3 s w <= 1 - exp(-wc) < 1.** By 4.2, W(t') <= W(t)exp(-(w/sin t)(x'-x)) for t' > t. So s = ∫_t^R sin t' W(t')dt' /(sin t W(t)) <= (1/sin t)∫_x^1 exp(-(w/sin t)(x'-x))dx' = (1-e^{-wc})/w, using x' <= 1, that is R <= pi/2. Hence b = 1-sw+sc > 0 (so s decreases from ∞ to 0) and M := V - aw = V(1-sw) > 0.

**4.4 g > 0.** (1-sy)l = w+c-s(1+w²) [S], and s(1+w²) <= (1+w²)(1-e^{-wc})/w < (w²+wc)/w, because 1-e^{-z} < min(1,z).

**4.5 lt > 0.** lt' + (beta+c)lt = qV(1-sX) + 2 + n(1-X/w) > 0 [S], as sX < sw < 1. (V >= K > n, so beta > 0.) At the centre beta = (n+2)/t + O(t), lt = O(t), and the integrating factor is of order t^{n+3}. At R the limit is h - 2cot R, so h > 2cot R.

**4.6 a > c.** At R, a -> h/2 > cot R. At a last point where a = c we would have (a-c)' >= 0; but there (a-c)' = 1-n-qcw-cX-w lt < 0 [S].

**4.7 Lemma A: beta G < 2n.** G' = 2n+2-beta G-beta X-cG-nX/w [S], beta' = G'-(n+2)(1+c²). At the centre beta G -> (n+2)(3n+2-κ0-nρ0)/(n+4), with κ0 = lim qV >= n (4.1) and ρ0 = lim X/w > 0; this is < 2n as n > 2. At a first point with beta G = 2n, G > 0; dropping X-terms, (beta G)' < (beta+G)(2-cG)-(n+2)(1+c²)G = -(n-2)G-(2n-4)c < 0 [S]. Contradiction.

**4.8 Lemma B: 2a > beta.** For Q = P beta/(2V) - U, Q'/P = (2n+nd/w-beta G)/(2V) > 0 [S] and Q(R) = 0. So Q < 0, that is s > beta/(2V).

**4.9** beta > 2c: from 4.5 and X < nc (a > 0). Also q < 1, l xi >= w xi + a q > X + aq = nc.

**4.10 (F)** R2 < sqrt(K+n), and (n+2)cR2 <= K+n. First: R2' > 0 near 0, and at a first zero of R2', R2'' = (n+1)(1+c²)R2 > 0, impossible; so R2²+(n+1)cR2 < K+n. Second: for r2 = R2/sin t, x(2-x)r2_x = K+n-x(2-x)r2²-(n+2)(1-x)r2. For k = (1-x)r2, at 0 k = (K+n)/(n+2) and k_x < 0; at a first return to that value, x(2-x)k_x = -(1-x)x(2-x)r2² - x(2-x)r2 < 0, impossible.

## 5. Bounds on R1 and R2 (PROVED); y_ := K(1-cos t)
Put r0 = (K-n)/(n+2) for R1, and r0 = -(K+n)/(n+2) for -R2, which solves the R1-equation with -K for K. Test functions rb = r0/(1-γx), γ constant, 1-γx > 0. The defect of rb in the equation for r is r0 x br/(1-γx)², with
**br(γ,x) = (2-x)(γ-r0) - (n+2)(1-γ)(1-γx)**, linear in x [S].
The difference of rb and r satisfies a linear first-order inequality with integrating factor of order x^{(n+2)/2}, so signs of br at both ends of [0,x] decide the order of rb and r. Define γ* by R1 = r0 sin t/(1-γ*x), and likewise for R2. With γ0 = (n+2+2r0)/(n+4) (the zero of br(·,0)):
- (5.1) If γ >= γ0, br(γ,x) >= 0 and 1-γx > 0, then γ* <= γ, for both R1 and R2: br(γ,0) >= 0 as γ >= γ0, so br >= 0 on [0,x] and the comparison applies. These are upper bounds. So γ* > γ0 with br(γ*,x) > 0 is impossible (use a γ slightly below γ*). br is concave in γ, so this last form alone would leave γ* above the larger root open; the code asserts a γ as in the first sentence for its starting box (box0).
- (5.2) γ = 0: R1 >= r0 sin t.
- (5.3) With ρ0 = (K+n)/(n+2) and γ = -2ρ0/(n+3): R2 >= ρ0 sin t/(1-γx) for 0 <= x <= 1. Here (2-x)(γ+ρ0) <= 2ρ0(n+1)/(n+3) < 2ρ0(n+2)/(n+3) = (n+2)|γ| <= (n+2)(1-γ)(1-γx), so br < 0. The weaker bound with -2.1 in place of -2 follows; d-box2.py and m-box.py use -2.1, d-chartC.py and the second implementations of M0 use -2. (Any n >= 3: (n+1)/(n+3) and (n+2)/(n+3) are the only places where n enters.)
- (5.4) **y_ < Y(n), used for n <= 20 only.** X < nc gives R1 < 2nc+R2, and with (5.2), (4.10): r0/K <= n/y_ + sqrt((1+n/y_)/y_). (Used: K sin²t >= y_, cos t/(1+cos t) <= 1/2, K >= y_.) As r0/K >= (1-n/y_)/(n+2), and in y_ the last side rises while the bound falls, this fails from some Y(n) on. Values used, checked in exact arithmetic [S]:

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Y(n) | 85.63 | 119.14 | 157.96 | 202.11 | 251.53 | 306.39 | 366.55 | 431.87 | 502.76 | 578.94 | 659.95 | 746.70 | 839.04 | 935.79 | 1038.40 | 1146.77 | 1259.51 |

## 6. (R) holds for every n >= 4 and every 0 < R <= pi/2
Let N0 = w²+2cw, κ = (V+1-2cw)/(nw), N1 = N0+κqw. Choose **theta0 = f²N0/l², theta = f²N1/l².**

**6.1 theta0 < theta, y > theta H.** nwκ = V+1-2cw = n+1+w(beta-2c) > 0 (4.9), and y-theta H = (V+1-2cw)(1-q/n)/l > 0 [S].

**6.2 Lemma C: theta0 > g².** With M = V-aw > 0 this is equivalent [S] to 2wa(1+c²)(M+ac) > (a-cM)².
If a > cM: g > 0 reads a(1-wc) < M(w+c), so a-cM < w(M+ac), and (a-cM)² < a w(M+ac).
If a <= cM: (cM-a)² <= cM(cM-a). By 4.8, M = n+w(beta-a) < n+aw. So c(cM-a) < c²aw + c(nc-a) <= c²aw + cX < c²aw+cw <= 2wa(1+c²), using nc-a <= nc-aq = X < w and c < a.

**6.3 The three derivative inequalities.** Exactly [S]:
- theta0'/theta0 = 2M0/((w+2c)l), **M0 = (a-c)cX + (aw+ac+c²)lt - l**.
- y'-theta H' = (w/l²)·G2, **G2 = (l²y' - N1D)/w**.
- y'-theta H'-theta'H/2 = (w/2l²)·G3, **G3 = (2l²y' - 2N1D - N1'l + 2N1(D-l(y-A)))/w**.
Dashes are eliminated by (2.4), so M0, G2, G3 are functions of the state. G3 > 0 by 6.4, M0 > 0 by 6.5, G2 > 0 by 6.6.

**6.4 G3 > 0 (PROVED by hand, every real n > 2).** Let u = beta-2c, h = w(beta-a-c)+n+1, S = cl+h = M+1+c(a+c) > 0. Exactly [S]
nwG3 = 2qw(na-u)S + 2(n+1)(n-q)S + lX(2n-(n+2)q) + nlqw + 2qclw lt + qwul(w-X) - 2ncXh.
By 4.8, u < 2(a-c), so na-u > (n-2)a+2c > nc, as a > c and n > 2. Also u > 0 and 2n-(n+2)q > n-2 > 0. All terms but the last are positive.
- h <= 0: the last is >= 0. Done.
- 0 < h <= n+1: keep 2qwnc(cl+h)+2(n+1)(n-q)(cl+h)-2ncXh, linear in h. At h = 0 it is positive. At h = n+1 it is at least 2(n+1)c[qwn+(n-q)(w+a+c)-nX] = 2(n+1)c[n(w-X)+(n-q)(a+c)+(n-1)qw] > 0.
- h > n+1: let j = beta-a-c > 0, so h = wj+n+1, and 2j < u by 4.8. With l xi >= nc and w-X >= w(1-xi): qwul(w-X) + 2qw(na-u)wj >= 2ncw²j[xi(1-xi)+xi²] = 2ncw²j xi >= 2ncXwj. The remaining -2ncX(n+1) is beaten by the other terms as in the case h = n+1.

**6.5 M0 > 0.** *n = 4 to 20 (COMPUTED, one n at a time).* Claim: all real states with K² >= 2n(n+1), 0 < xi <= 1, 0 < t <= pi/2, w, X, a, lt computed from (K,t,xi,R1,R2) by (2.4), and
X >= 0, lt >= 0, a > 0, g > 0, 2a >= beta, (4.10), (5.1), (5.2), (5.3)
have M0 > 0. These facts are from sections 2, 4, 5; none uses M0. R does not appear, so every R <= pi/2 is covered at once.
Variables: U = 1/K in [0, (2n(n+1))^{-1/2}] (U = 0, the flat limit R -> 0, is inside), y_ in [0, Y(n)], xi in [0,1], and one normalised variable each for R1, R2, with ranges from (4.10), (5.1) to (5.3).
Chart A: y_ <= 2 (n/6 if n >= 12), xi >= .05 (no lower limit on xi for y_ >= 2). Chart C: y_ <= 2, xi <= .05, blown up by U = xi v, y_ = xi³k. Chart B: from there to Y(n). Above that (5.4).
Method: bisection; a box is accepted if, by outward-rounded interval arithmetic in mean-value form, one listed fact fails on the whole box or M0 > 0 on the whole box (after multiplying by a positive factor).
*n >= 21:* section 7.

**6.6 G2 > 0.** *n = 4, 5, 6 (COMPUTED, one n at a time).* Same states, facts and variables, with s w <= 1 added; M0 is not used. Same charts, except that chart C (m-chartC.py) keeps U itself and writes y_ = xi³k; it first excludes all states with y_ >= Km xi³, Km = 6(n+2)²/n, and then treats 0 <= k <= Km [R28b]. The quantity tested is [S]
**Gam = xi⁴ sin⁴t · n w G2/σ**, σ = K sin²t. With C = cos t, r_i = R_i/(K sin t), wo = (r1(1+xi)+r2(1-xi))/2, Xh = (r1(1+xi)-r2(1-xi))/2, N° = nC-σXh (= xi² a sin t), k1 = 1+xiU-2C wo, E = (1-q)(r1+r2)/2, h1 = C Xh-U(n+1), T0 = C(n-q)-σ xi E, Y1 = wo(N°-qC), Z1 = wo N°(1-q)-q wo C+q xi h1, l1 = σ wo xi+N°+qC:
Gam = xi k1 l1 T0 + σ{ n[2Y1(xi h1-wo N°)+k1(2Y1-Z1)] - q k1(Z1+2q k1-2Y1) - nU xi l1 E }.
For small xi put N° = xi²a°, a° = a sin t. Gam/xi² is concave in a° when the other quantities are held fixed (second derivative -4nσwo²q [S]), so positivity at both ends of an interval containing a° suffices: lower end (1-nU xi)/(2wo) from 2a >= beta; upper end (σwo+C xi)/(Uq+σwo²) from g > 0, or 1/wo from s w <= 1.
*n >= 7:* section 8.

So (R) holds for every integer n >= 4 and 0 < R <= pi/2, and with Proposition 3.1 **the Theorem is proved**, given 1.1 and 1.2.

Order of proof, no circle: 1, 2, 4, 5, 6.1 to 6.4, 7.1, then 7.2, 7.3 and 8 (independent of each other), 6.5, 6.6, and last section 3.

## 7. M0 > 0 for all real n >= 21
Shown: M0 >= l/20. Notation for sections 7 and 8 (some letters are reused):
N = n+2, nu = 1/N, k = n/K, V = K/xi, J := 2 xi w = (1+xi)R1+(1-xi)R2, r = R2/R1, Den = (1+xi)+(1-xi)r (so R1 = J/Den), u = J²/(4K), r0 = (K-n)/N, rho0 = (K+n)/N, T = (w+c)lt+cX, y1 = (K-n)/R1+R1-Nc, y2 = (K+n)/R2-R2-Nc, Om = (K+n)R1-(K-n)R2,
p0 = (2+N²/(K-n))/(N+2), P0 = (N²/(K+n)-2)/(N+2), P = min(P0, 1/(2rho0)).
As P0-1/(2rho0) = (n-4rho0)/(2rho0(N+2)) [S], P = P0 when rho0 >= n/4 and P = 1/(2rho0) when rho0 <= n/4. P0 may be negative.

### 7.1 Pointwise facts (PROVED, every real n >= 3; also used in section 8)
**F0.** If K >= 2n+2 then R1 >= r0 tan t; if K <= 2n+2 then R1 <= r0 tan t; always R2 <= rho0 tan t. *Proof.* Put r0 tan t in the R1 equation of (2.4): right minus left side is r0(r0-1)tan²t, and for R2 it is -rho0(rho0+1)tan²t [S]. Compare from t = 0, where both sides have the same slope (integrating factor of order t^{n+1}).
**F1.** K >= 2n+2: y1 >= p0R1, and p0 <= 1. K <= 2n+2: y1 >= R1. *Proof.* The second is (K-n)/R1 >= Nc, that is F0. First: z = sin t/R1, p = y1/R1 satisfy z' = -p sin t and sin t p' = 2C+Nz-p[2(K-n)z-nC], C = cos t [S]; at t = 0, p = p0 (z = 1/r0). At the constant p0 the right side is N(n+4r0)/(N+2)·(C/r0-z) >= 0 [S], by F0. So sin t (p-p0)'+[2(K-n)z-nC](p-p0) >= 0; the bracket is N+2 > 0 at t = 0, so p >= p0. p0 <= 1 as K-n >= N.
**F2.** y2 >= P R2. *Proof.* Same with z = sin t/R2 >= C/rho0, p = y2/R2: sin t p' = Nz-2C-p[2(K+n)z-nC], p(0) = P0. At the constant P0 the right side is N(4rho0-n)/(N+2)·(z-C/rho0), >= 0 if rho0 >= n/4; at 1/(2rho0) it is C(n/(2rho0)-2), >= 0 if rho0 <= n/4, and then P0 >= 1/(2rho0) [S].
**F3.** r <= (K+n)/(K-n). *Proof.* e = ln r-ln((K+n)/(K-n)) has e' = ((K+n)/R2)(1-exp e)-(R1+R2) [S], negative where e >= 0, and e(0) = 0.
**F4 (branch bound).** Let K > 2n+2 and R1² > (K-n)/(1-p0). Then Nc < 2 sqrt((1-p0)(K-n)). *Proof.* F1 says φ_c(R1) := (1-p0)R1²-NcR1+(K-n) >= 0 at all earlier times too, with larger c. If the claim failed at t1, φ_c would have real roots at all t <= t1, distinct for t < t1. R1 starts at 0, below the smaller root, and cannot cross the gap; so at t1 it is at most the smaller root, which is <= sqrt((K-n)/(1-p0)). Contradiction.
**F5.** u <= 9 if K >= 2n+2; u <= 4 if K <= 2n+2. *Proof.* J = 2X+2(1-xi)R2, J <= 2max(R1,R2), R2 <= sqrt(K+n), X < nc < Nc. If R2 >= R1, J <= 2sqrt(K+n) < 4 sqrt K. On the branch of F4, X < 2sqrt(K-n) and J <= 4sqrt(K-n)+2sqrt(K+n) <= 6 sqrt K. Otherwise R1 > R2, R1 >= J/2, and by F1 Nc <= (K-n)/R1+(1-p0)R1 <= 2(K-n)/R1, so J <= 8(K-n)/J+2sqrt(K+n); at J = 4 sqrt K the right side is at most (2(1-k)+2+k)sqrt K <= 4 sqrt K and it falls in J, so J <= 4 sqrt K. For K <= 2n+2 the last line holds with X <= (K-n)/R1.
**Identities [S].** beta J = 2(K-n xi); lt = beta-2c-xi²a;
(7.1) lt = y1+(1-xi)[Om/(R1J)-(R1+R2)/2];
(7.2) lt J = (1+xi)R1y1+(1-xi)R2y2-(1/2)(1-xi²)(R1²-R2²);
(7.3) (lt+X)J = (1+xi)R1(y1+xi R1)+(1-xi)R2(y2+xi R2);
(7.4) N T = beta(lt+X)+X²+lt(Nw-lt);
(7.5) M0-l/20 = a[w lt+c lt+(1-c/a)cX]+c²lt-1.05(w+a+c).
Used throughout from sections 2 and 4: X >= 0, X <= xi w, lt > 0, a > c, 2a > beta, g > 0, K² >= 2n(n+1). From lt > 0: Nc < beta+X. Hence **c/a <= 2c/beta <= (2/N)(1+X/beta).**

### 7.2 Case I, K <= 2n+2 (PROVED by hand, n >= 21)
Let τ = tan(t/2), η = (n+1)/(n+4) >= .88, E = lt-X, σ = VX/(w(2n+2)). As X <= xi w, 0 <= σ <= K/(2n+2) <= 1.
1. With γ0 = (N+2r0)/(N+2), br(γ0,0) = 0 and br(γ0,·) has slope (1-r0)N(2γ0-1)/(N+2) >= 0, as 0 < r0 <= 1 [S]. So R1 <= r0 sin t/(1-γ0x) by (5.1), and (K-n)/R1-Nc >= N(1-γ0x-C)/sin t = Nτ(1-γ0) = 2τ(2n+2-K)/(n+4). For R2 the same with r0 replaced by -rho0, where 2γ0 >= 1 means rho0 <= n/4: true, since rho0 <= (3n+2)/(n+2) < 3. So (K+n)/R2-Nc >= 2τ(2n+2+K)/(n+4).
2. J E = (1+xi)R1[(K-n)/R1-Nc]+(1-xi)R2[(K+n)/R2-Nc] [S] >= (2τ/(n+4))[(2n+2)J-2KX]. So **E >= E0 := 4τη(1-σ) >= 0.** Also beta = Nc+E.
3. **a lt >= 4.7.** a lt >= beta lt/2 = [beta X+beta E]/2. beta X = (V-n)X/w = (1-n/V)(2n+2)σ >= .5857(n+1)σ, as V >= K >= n sqrt2. beta E >= NcE0+E0² = 2Nη(1-τ²)(1-σ)+16τ²η²(1-σ)². The sum is linear in τ² and grows with n. At n = 21: τ = 1 gives min over σ >= 9.4, τ = 0 gives >= 12.8 [S].
4. By (7.5), with 1.05w <= (1.05/4.7)a w lt and c(lt+X)+(c²/a)(lt-X) >= cE+2cX: M0-l/20 >= a[S1-1.05(1+c/a)], S1 := .776w lt+cE+2cX. As beta >= Nc, c/a <= 2/N <= 2/23. So **S1 >= 1.1414 > 1.05·25/23 is enough.**
5. Let b = w beta/n = V/n-1 >= sqrt2-1, m_ = X/w <= xi. Drop .776wX. Then S1 >= [.776nbE+2c m_ nb]/(Nc+E)+cE, which rises in E (.776N > 2m_); put E = E0. With y = 1-τ², j = 2η(1-σ), Q = 2m_bn/N, H1 = .776nb, D = Ny+4(1-y)j the value is [S]
Q+j+(1-y)j[4(H1-Q)/D-1].
Here 4(H1-Q) >= 4nb(.776-2/23) >= 1.14n >= max(N,8) >= D, as j < 2. So S1 >= Q+j.
6. For fixed V, Q+j is linear in m_ in [0,xi], with σ = V m_/(2n+2). At m_ = 0 it is 2η >= 1.76. At m_ = xi it is 2(K-n xi)/N+2η(1-K/(2n+2)) >= 2(K-n)/N+2η(1-K/(2n+2)), which rises in K [S]; at K = n sqrt2 it is 2(sqrt2-1)n/N+((2-sqrt2)n+2)/(n+4), rising in n, and >= 1.328 at n = 21 [S]. So S1 >= 1.328 > 1.1414. ∎

### 7.3 Case II, K >= 2n+2 (n >= 21), so k < 1/2
Let zeta = xi K/N, e = N/(N+2).

**(a) T >= min(beta(lt+X)/N, V-n).** Clear from (7.4) if lt <= Nw. Else Nw < lt < beta+X (c > 0). At fixed w, X, beta, T is concave in lt; at lt = Nw it is >= beta w = V-n, at lt = beta+X (c = 0) it is w(beta+X) >= V-n. And V-n >= K-n >= 23, far more than needed below; so take T >= beta(lt+X)/N.

**(b) a lt >= 5.2.** By 4.8 a lt >= beta lt/2.
*r >= 1, P = P0.* Put F1, F2 in (7.2). The N² parts give (N²/(N+2))[(1+xi)R1²/(K-n)+(1-xi)R2²/(K+n)] >= (N²/(N+2))J²/(beta J) by Cauchy-Schwarz, as (1+xi)(K-n)+(1-xi)(K+n) = beta J. The rest, (2/(N+2))[(1+xi)R1²-(1-xi)R2²]+(1/2)(1-xi²)(R2²-R1²), is R1² times a quadratic in r without linear term; it is >= 0 at r = 1 and its r² coefficient (1-xi)[(1+xi)/2-2/(N+2)] is >= 0. So beta lt/2 >= N²/(2(N+2)) >= 10.5.
*r >= 1, P = 1/(2rho0) = N/(2(K+n)).* Now N/2 >= N²/(2(N+2)), so half of both N² parts survives and the other terms are >= 0: a lt >= N²/(4(N+2)) >= 5.29.
*r <= 1.* Let Y = (1-xi)/p0, k1 = (K-n xi)/(K-n) >= 1. As beta lt/2 = (K-n xi)lt/J, what is needed is
k1·lt J/(4Ku p0) >= tg := 5.2/((K-n)p0). (7.6)
Lower bounds for lt J/(4Ku p0):
- Om-form, (7.1) and F1: 1/Den+Y[((1+k)-(1-k)r)/(4u)-(1+r)/(2Den)];
- average form, (7.2), F1 and F2: [(1+xi)+Y P r²-(1/2)(1+xi)Y(1-r²)]/Den²;
- g-form: g > 0 gives a < V(w+c)/w², so with lt = beta-2c-xi²a and Ch := NcJ/K [S]
 lt J/K >= 2(1-k xi-xi²)-nu Ch(2+xi³/u).
 Upper bounds for Ch: from F1, (1-k)Den+4u(1-p0)/Den; from lt > 0, 2(1-k xi)+2u s_, s_ := X/(xi w) in [0,1]; on the branch of F4, 4 sqrt((1-p0)(1-k)u); off it, 2(1-k)Den. States are excluded if nc >= X+xi²beta/2 contradicts these, or if R2² > K+n.
**Y <= 12: COMPUTED (C1, C1b)**, u in [0,9] (F5), r in [0,1], and (k, t_) with t_ = 2K/(N²+2K); C1 (any k in [0,1/2], nu from k and t_) covers t_ <= 1/2, C1b (nu as variable) t_ >= 1/2.
**Y >= 12: PROVED by hand.** Let t' = (K-n)/(N²/2+K-n) in (0,1). Then [S] p0 = 2/((N+2)t'), k/p0 <= n/((K-n)p0) = (1-4nu²)(1-t'), nu/p0 = (1+2nu)t'/2, and tg = 5.2(N+2)(1-t')/N² <= .2458(1-t').
- *g-form with the second bound for Ch*, s_ <= 1, 1-k xi <= 1, 1+2nu <= 25/23 = 1.087: lt J/(Kp0) >= 2(1+xi)Y-2xi(1-t')-1.087t'(2+2u+xi³/u+xi³). (7.6) follows if this is >= .9832u(1-t').
 If u >= 1/24: use Y >= 12. The difference is concave in u and linear in t'; at the four corners u in {1/24, 9}, t' in {0,1} it is a concave cubic in xi, positive at xi = 0 and 1 [S].
 If u <= 1/24 and uY >= .69t'xi³/(1+xi): then 1.087t'xi³/u <= 1.576(1+xi)Y, and the rest, .424(1+xi)Y-2xi(1-t')-1.087t'(2+1/12+xi³)-.9832(1-t')/24, is positive at t' = 0 and 1 in the same way [S].
- *Otherwise* u < 1/24 and u < .69t'xi³/((1+xi)Y). Let d = 1-r; Den = 2-(1-xi)d >= 2-d = 1+r. If dY >= 1.38t'xi³/(1+xi), then d >= 2u; as (1+k)-(1-k)r >= d, the bracket in the Om-form is >= d/(4u)-1/2 >= 0, and 1/Den >= 1/2 > tg. If dY <= [(1+xi)-t'(1-xi)-.9832(1-t')]/(1+xi), use the average form: P >= -2/(N+2) = -p0t', 1-r² <= 2d and Den <= 2 give at least [(1+xi)-(1-xi)t'-(1+xi)dY]/4 >= .2458(1-t'). The two ranges of dY overlap: 1.38t'xi³ <= (1+xi)-t'(1-xi)-.9832(1-t') is linear in t' and true at t' = 0 and t' = 1 (2xi >= 1.38xi³). ∎

**(c) w² >= .51V.** g > 0 gives w+c > a(1+w²)/V > .51a, so (w+c)lt > 2.652. In (7.5) drop cX and c²lt, and use 1.05(w+c) <= (1.05/5.2)a lt(w+c): M0-l/20 >= a[(1-1.05/5.2)·2.652-1.05] > 0.

**(d) w² <= .51V.** (7.5) and T = w lt+c lt+cX give
M0-l/20 >= a[(1-max(1.05/(a lt), c/a))T-1.05(1+c/a)].
X/beta <= xi w²/(V-n) <= .51K/(K-n) <= 1.02, so c/a <= (2/23)(2.02) <= .176. Hence **T >= 1.59 is enough** [S].
*zeta >= 1.* Let α = (1+xi)R1/J, so 1-α = (1-xi)R2/J. By (a), (7.3), F1, F2 and beta J = 2K(1-k xi):
T >= 2(1-k xi)Φ, Φ = (K/N)[(p0+xi)α²/(1+xi)+(P+xi)(1-α)²/(1-xi)].
- rho0 <= n/4: (K/N)(p0+xi) >= A := e/(1-k)+zeta, (K/N)(P+xi) = B := 1/(2(1+k))+zeta. The minimum over α gives **T >= 2(1-k xi)/[(1+xi)/A+(1-xi)/B].**
- rho0 >= n/4: with μ = 2K/(N(N+2)) and S2 = e/(1+k)+zeta, (K/N)(p0+xi) >= S2+μ, (K/N)(P0+xi) = S2-μ [S]. X >= 0 means α >= 1/2, so α = (1+xi)/2+h with h >= -xi/2. Then [S] Φ >= S2/2+μ(xi/2+2h)+2(S2-xiμ)h²/(1-xi²). As S2 >= zeta >= xiμ, and S2/2 = (1/2)(e zeta+e/(1+k))+xiμ/2, the sum is >= (1/2)(e zeta+e/(1+k))+μ(xi+2h). So **T >= e(1-k xi)(zeta+1/(1+k)).**
For zeta >= 4 both bounds are >= 2 (k xi < 1/2). For 1 <= zeta <= 4: **COMPUTED (C3)**, both bounds >= 1.59 in their ranges.
*zeta <= 1.* Then J² = 4xi²w² <= 2.04xi K = 2.04zeta N. Put h = (r-1)/k. X >= 0 gives (1-xi)r <= 1+xi, and xi <= N/(2n+2), so h <= 4(n+1)(n+2)/n² <= 4.6.
 For h <= -8, by hand: in (7.1) drop y1. Om/R1 = Kk(2-(1-k)h) >= 6n, and (R1+R2)J/2 <= J²/2 <= 1.02zeta N (r <= 1). So T >= beta lt/N >= (K/(N zeta)-1)(1-k xi)(6n/N-1.02)/1.02 >= (n/N)(3/4)(6n/N-1.02)/1.02 > 2.9 (k xi <= nN/(2n+2)² < 1/4).
 For -8 <= h <= 4.7: **COMPUTED (C2)**, variables nu, k, zeta, h, J²/(2.04zeta N). It proves the bracket in (d) positive with the bounds (7.1), (7.2) for beta lt/N, the exact beta X/N = (1-k xi)(2zeta-(1-xi)(n/N)h)/Den, a lt >= max(5.2, beta lt/2) and c/a <= (2/N)(1+X/beta). For P = P0 the term (2K/(N(N+2)))[(1+xi)-(1-xi)r²] is bounded below by 0 if r <= 1 and by -(1+xi)kh·2K/(N(N+2)) if r >= 1 (from (1-xi)r <= 1+xi). ∎

## 8. G2 > 0 for all real n >= 7
Facts used: X >= 0, a > 0, lt >= 0, 2a >= beta, g > 0, R2² <= K+n, K² >= 2n(n+1), F1 to F5. M0 is not used.

**8.1 Form.** H := w G2. Put al = wa, y = wc, W = w², m_ = X/w in [0,1], p = w lt, μ_ = q al+n+1, κ_ = p+μ_, L = W+al+y, B = n+1+y-(1-q)al. All of al, y, p, μ_, κ_, L are >= 0. Exactly [S]
H = κ_ y(1+(al+y)/W)(1-q/n) + B(μ_-(q/n)κ_) + p(μ_+al-y-2(q/n)κ_) + y m_(2al-2y-κ_-(q/n)κ_) - L(1-m_)(1+(q/n)κ_). (8.1)
**H\*** is the same with W replaced by W0 := W+(V+1)n/(2(n²-1)) in the first term only. That term is >= 0 and q < n, so **H\* <= H**.

**8.2 One free variable.** Fix n, K, xi, R1, R2 and let c vary. Then w, X, V, beta are fixed, a = (nc-X)/q and lt = beta+X-Nc are affine in c, and so is lam := lt J/K. H* is a cubic polynomial in c (equally in y = wc), with [S]
d²H*/dy² = -(2/(nq)){2(n+1)(n²+q²)-2m_(W+nW0)(n-q)/W0-(n²-q²)(V+1-6y)/W0}. (8.2)
For y >= 0: m_ <= 1 and W <= W0 bound the second term by 2(n+1)(n-q), so {..} >= 2(n+1)(n²+q²-n+q)-(n²-q²)(V+1)/W0. This is >= 0, since W0 >= (V+1)n/(2(n²-1)), and (n²-q²)/(n²+q²-n+q) falls in q [S], with value n/(n-1) at q = 0. So **H\* is concave in lam wherever c >= 0.**
Upper end: 2a >= beta is lam <= lam_hi, with equality of both [S]; there a = beta/2 > 0, so c > X/n >= 0, and c is larger for smaller lam. So: **if H\* > 0 at lam_hi and at one valid lower bound of lam, then G2 > 0 at the state. If a valid lower bound exceeds lam_hi, there is no such state.**

**8.3 Valid lower bounds of lam.** With p0 replaced by 1 when K <= 2n+2 (F1), and v := r(K-n)/(K+n) <= 1 (F3):
- 0, from lt >= 0;
- l1, from (7.1), F1: l1 = {4u p0+(1-xi)[(1+k)(1-v)Den-2u(1+r)]}/Den;
- l3, from (7.2), F1, F2: l3 = 4u{(1+xi)p0+(1-xi)P r²-(1/2)(1-xi²)(1-r²)}/Den²;
- lg, from g > 0: g = V(w+c)-a(1+w²) is affine in c; when its slope V-(n/q)(1+w²) is negative, g > 0 means lam > lg, the zero of g;
- lb = 2(1-k xi)+2u s_-4 sqrt((1-p0)(1-k)u) on the branch of F4 (K > 2n+2).

**8.4 Scaled variables.** s_ = X/(xi w) = ((1+xi)-(1-xi)r)/Den. Then [S] NcJ/K = Cx := 2(1-k xi)+2u s_-lam, 2awxi/K = A1 := [2(1-2nu)(1-k xi)-4nu u s_-(1-2nu)lam]/q, W = Ku/q, 1/K = k nu/(1-2nu), and W0 = K(u+nu k0 xi)/q with k0 = (1+xi/K)(1-2nu)/(2((1-2nu)²-nu²)). With y' = nu Cx, ρ = q nu/(1-2nu), M' = qA1+2xi k(1-nu)/(1-2nu), κ' = M'+lam, La = 2u+xi(A1+y'), b' = 2xi k(1-nu)/(1-2nu)+y'-(1-q)A1:
4q H/K² = κ'(1-ρ)[y'+xi(A1+y')Cx nu/(2u)] + Rest, (8.3)
Rest = b'(M'-ρκ')+lam(A1+M'-y'-2ρκ')+xi y's_(2A1-2y'-κ'(1+ρ))-La(1-xi s_)(nu/(1-2nu))(2k+xi κ').
For H*, u in the first term becomes u+nu k0 xi. Everything is regular at nu = 0, the limit n -> infinity.
Corners where H* itself tends to 0 use two other forms:
- (i) the term xi(A1+y')Cx nu/(2(u+nu k0 xi)) dropped. This is a lower bound only if its factor κ'(1-ρ) is >= 0, that is κ' >= 0. The lower bounds l1, l3, lg, lb of 8.3 can be negative, so the sign of κ' is not automatic: **u-cert.rs tests κ' > 0 on every box where it uses form (i) at a lower bound of lam [repair after R57, 2026-12-29]**. The upper-end test (form (i) at lam_hi) has no such machine test and needs none: there A1 = 1-k xi > 0, so κ' = q(1-k xi)+2xi k(1-nu)/(1-2nu)+lam_hi > 0 whenever lam_hi >= 0, and if lam_hi < 0 there is no state, since lam >= 0 (8.3) exceeds lam_hi (8.2) [wording after CHECK-1, fix 2];
- (ii) exactly, with h = nu/u, E° = 2(1+h k0 xi) and g' := 2xi g/(Kw) = 2-A1+xi h Cx-A1q k h/(1-2nu):
4qH*/K² = M'g'(1-h xi Cx/E°)+lam(A1+2nu M'-y'-2ρκ')+h(u U°+S°), (8.4)
where U°, S° are the explicit regular expressions in the code of `half-check.py g2` (and of u-cert.rs). At lam = max(lg,0), g' >= 0; so H* > 0 there if the factors of M'g' and lam are positive and u U°+S° > 0. This is tested for all lam between 0 and an upper bound of lg.
In the charts below, k, nu and 1-xi are further divided by a common scale sg, and 4qH*/K² by sg.

**8.5 The certificate. COMPUTED (u-cert.rs), all real n >= 7 at once**, nu in [0,1/9]. Each box is excluded (one listed fact fails on it) or satisfies 8.2. Five variables per chart.
| Chart | Region | Variables | Boxes |
|---|---|---|---|
| XA | K >= 2n+2, 1-xi <= p0 = sg, f >= 1/4, xi >= .2 | sg, (2nu/(1+2nu))/sg, (1-xi)/sg, v, f | 1,303,935 |
| XB | same, f <= 1/4, any xi | sg, h, (1-xi)/sg, v, u | 3,467,161 |
| ZA, ZB | the same two with p0 <= 1-xi = sg | sg, two parts of p0/sg or h, v, f or u | 266,531 and 3,467,241 |
| WA, WB | K <= 2n+2 | nu or h, k, 1-xi, v, f or u | 67,489 and 257,547 |
| SC, SD / VC, VD | xi <= .2, nu/(nu+u) >= 1/4.75 (SC, SD) or f >= 1/4 (VC, VD), K >= / <= 2n+2 | nu, k, blow-ups of (xi, sqrt(1-f)), v | 726 / 1,136 |

Here f := (nu/sg)/((nu/sg)+u) in XA, XB, ZA, ZB, and f := nu/(nu+u) (sg = 1) in the W, S and V charts [R28b]. For xi <= .2 in the X and Z charts sg >= .8, so there f >= 1/4 gives nu/(nu+u) >= 1/4.75, that is sqrt(1-nu/(nu+u)) <= .889 < .9: SC and SD cover it.

All complete, 0 open, 8.83 million boxes. **[Rerun 2026-12-29 with the κ' test, all ten charts: log rerun-20261229/u-all.txt. Only ZA changed: 266,529 before, 266,531 now.]** Coverage: f <= 1/4 is in a B chart; f >= 1/4 with xi >= .2 in an A chart; with xi <= .2 in C if sqrt(1-f) <= xi and in D if xi <= sqrt(1-f) <= .9. The ranges u <= 9, u <= 4 are F5; k is in [.39, 1/sqrt2] for K <= 2n+2 and n >= 7.

## 9. Certificates
Python with numpy, sympy, Rust. They trust IEEE double rounding, widened outward (see ROUNDING.md). Never use `python -O`. Commands are in ../PROOF-MAP.md.

| Step | n | Command | Size, all with 0 open |
|---|---|---|---|
| M0 | 4 | `d-all.py 4` | 245,742 boxes in the [release check](../CHECKS.md) and a repeat with one worker. The earlier count was 245,520. |
| M0 | 5, 6 | `d-all.py n` | 282,485; 335,668 |
| M0 | 7 to 20 | `d-all.py n` | 401,200 (n = 7) up to 1,952,425 (n = 20) |
| M0 | all real n >= 21 | `l-cert.py C1 100 0 .25`; `C1 100 .25 .5`; `C1b 100`; `C2 900`; `C3 40` | 123,513; 81,921; 85,811; 33,913; 613 |
| G2 | 4, 5, 6 | `m-all.py n` in an empty folder | 886,975; 915,336; 971,901 |
| G2 | all real n >= 7 | `u-cert CHART 7 seconds budget`, ten charts | 8.83 million |

The last argument of `C2` is a time allowance in seconds (as in ../code/reproduce.sh): require `open 0` and `COMPLETE` in the output.

Shared facts, proved by hand in this note, that the certificates rest on: sections 2 and 4 (X >= 0, lt >= 0, a > 0, g > 0, 2a >= beta, K^2 >= 2n(n+1), (4.10)), the bounds (5.1) to (5.4), F1 to F5 and the reductions (a) to (d).
