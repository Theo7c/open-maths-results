# The clamped-plate inequality in dimension 5 when Ric >= 4: the whole proof in one place
Scope label: **partial theorem (one dimension of the target), computer-assisted**. No Lean. No novelty claim.
Labels: PROVED = by hand, written out here. COMPUTED = interval-arithmetic certificate. CITED = outside theorem.
[S] = exact algebra checked by `python n5-check.py state` or `q`.

## 1. Statement and tools
**Theorem.** Let (M,g) be a compact connected smooth Riemannian 5-manifold without boundary, Ric >= 4k, k > 0. Let Omega in M be a nonempty open set with smooth boundary (Omega on one side of it), not all of M; it may be disconnected. Let Omega* be the geodesic ball (cap) in the round 5-sphere S of curvature k with vol(Omega*)/vol(S) = vol(Omega)/vol(M), and

Lam(Omega) = inf { ∫(Δu)² / ∫u² : 0 ≠ u in H²₀(Omega) }.

Then **Lam(Omega) >= Lam(Omega*)** for every volume fraction in (0,1), with equality if and only if M is isometric to S and Omega is a cap.

Scaling gives k = 1. Fractions and routes (R = radius of Omega*):

| R | Fraction | Section |
|---|---|---|
| (0, pi/2] | (0, .5] | 2 to 6 |
| [pi/2, 1.985] | [.5, .8146] | 7, 8 |
| [pi - 1.171, pi - .03] | [.80595, 1 - 4.1e-9] | 8, 9 |
| [pi - .03, pi) | the rest | 10 |

**1.1 Normalisation.** From section 1.2 on, except in section 3 where volumes are written out, the measure of M is multiplied by a constant so that |M| = |S|, and all measures are divided by the area of the unit 4-sphere. Quotients and first eigenvalues do not change. So a cap has volume V(r) = ∫_0^r sin⁴ = 3r/8 - sin(2r)/4 + sin(4r)/32, |S| = 3pi/8 [S], and its boundary has measure I(V(r)) = sin⁴r. Put V = V(R) = |Omega|. h* is the decreasing rearrangement of h on [0, |domain|]; it is also read as a radial function on the cap, through v = V(r). ||.|| is the L² norm, D* the cap with |D*| = |D|.

**CITED: Levy-Gromov.** Per(E) >= I(|E|) for sets of finite perimeter in M; equality for one volume strictly between 0 and |M| forces M = S and E a cap, up to a null set.
**Exact sources for finite perimeter, every dimension (2026-12-29 09:00Z): sources-note.md section 1 (arXiv 1610.05044 Thm 1.1; 1707.04326 Thm 1.1 with Cheng). They replace what follows, which speaks of Minkowski content.** Earlier text: Gromov, Appendix C of "Metric structures for Riemannian and non-Riemannian spaces" (not opened by me). Opened by me: F. Cavalletti, A. Mondino, arXiv 1502.06465, theorem labelled thm:LG (the inequality for every Borel set, with Minkowski content) and thm:Rigidity (equality makes the space a spherical suspension [0,pi] x_sin Y, and the sets {t <= r} or {t >= pi - r}). A smooth M with that structure has diameter pi, so it is S by Cheng's maximal diameter theorem (standard, not opened). For smooth E perimeter and Minkowski content agree. For finite perimeter the inequality follows by smooth approximation; a set with equality is an isoperimetric region, which has smooth boundary in dimension <= 7 (standard regularity, not opened).
Textbook facts used without reference: Bochner, coarea, Sard, Kato's inequality, Hardy-Littlewood, weak maximum principle, compact embeddings, elliptic regularity (u, z, delta below are smooth up to the boundary).

**1.2 Lemma (Talenti). PROVED.** Let D in M be open, |D| < |M|, v in H¹₀(D), g in L², ∫∇v·∇φ <= ∫gφ for all φ = min((v-t)₊/h, 1), t >= 0, h > 0. Let B >= 0 be continuous on [0,|D|], B/I² integrable on [s,|D|] for every s > 0 [R24], with ∫_{v>t} g <= B(|{v>t}|) for t >= 0. Then
(v₊)*(s) <= ∫_s^{|D|} B/I² dσ.
*Proof.* Let μ(t) = |{v>t}|. h -> 0 gives -d/dt ∫_{v>t}|∇v|² <= B(μ(t)) for a.e. t > 0. By Cauchy-Schwarz and coarea, for a.e. t in (0, sup v), I(μ)² <= Per({v>t})² <= -μ'(t)·B(μ(t)). So 1 <= -μ'B/I²(μ). Integrate over (t1,t2); as μ is monotone, t2 - t1 <= ∫_{μ(t2)}^{μ(t1)} B/I². ∎

**1.3 Consequences.** G_D = inverse of -Δ with zero boundary values on D; G* the same on the cap Omega*. For radial data, G*g(r) = ∫_r^R (∫_{B_ρ} g)/sin⁴ρ dρ.
- (a) g >= 0, D in Omega: (G_D g)* <= G*(g*). (Take B(s) = ∫_0^s g*.) So sup G_Omega 1 <= τ := ∫_0^R V(r)/sin⁴r dr. If |D| <= nu then sup G_D 1 <= T(nu) := the same integral up to the radius of a cap of volume nu.
- (b) *Faber-Krahn*: λ1(D) >= λ1(D*). For φ >= 0, ∫|∇φ|² >= ∫Per²/(-μ')dt >= ∫I(μ)²/(-μ')dt = ∫|∇φ*|². Put lam1 = λ1(Omega*). So ||G_Omega g|| <= ||g||/lam1. Also λ1(D) >= 1/sup G_D 1 (look at the maximum of the first eigenfunction).
- (c) *Schur*: if |E| <= nu, then ||G_Omega(1_E g)|| <= g_nu ||g||, g_nu² := value at the centre of G*G*1_{ball of volume nu}. (1_E G_Omega² 1_E has a positive symmetric kernel; its norm is at most sup G_Omega G_Omega 1_E; use (a) twice.)
- (d) *Lichnerowicz*: λ1(M) >= 5. If -Δφ = λφ, Bochner gives λ²∫φ² >= ∫|D²φ|² + 4∫|∇φ|² >= (λ²/5 + 4λ)∫φ².

**1.4 The number K.** K = K(R) is the first radial root of section 2, K² the minimum of the quotient over *radial* functions in H²₀(Omega*); Λ* := K². It decreases strictly in R: the mode of a smaller cap, extended by 0, is not a mode of the larger one. We show Lam(Omega) >= Λ* for all M; M = S and Omega = Omega* then give Lam(Omega*) = Λ*.
From here u is a first eigenfunction of Omega, ∫u² = 1, Λ = Lam(Omega), f = -Δu. As u and ∇u vanish on the boundary, **∫fη = 0 for every harmonic η in Omega**, in particular ∫f = 0. So F(v) := ∫_0^v f* is concave with F(0) = F(V) = 0, and F >= 0.

**1.5 Two-cap theorem (idea: Kristaly, arXiv 2204.11455v1, Theorems 4.1 and 4.2). PROVED.** Let b, a be the radii of the caps with volumes |{u<0}| and V - |{u<0}|. Then Λ is at least the minimum m(a,b) of
(∫_{B_a}(ΔU_a)² + ∫_{B_b}(ΔU_b)²)/(∫U_a² + ∫U_b²) over radial U_a, U_b in H² ∩ H¹₀ with sin⁴a U_a'(a) = sin⁴b U_b'(b).
*Proof.* [R24] Apply 1.2 with D = {u>0} and with D = {u<0}. The set {u = 0} is counted in the first cap: V(a) = |{u>=0}| >= |{u>0}|, and F >= 0 allows the longer integral. ∫_{u>t} f <= F(|{u>t}|), and ∫_{u<-t}(-f) <= -∫_{V-s}^V f* = F(V-s) with s = |{u<-t}|. Put U_a(v) = ∫_v^{V(a)}F(σ)/I²dσ and U_b(v) = ∫_v^{V(b)}F(V-σ)/I²dσ. By 1.2, (u₊)* <= U_a and (u₋)* <= U_b. So 1 <= ∫U_a² + ∫U_b². Also -ΔU_a = f*(v), -ΔU_b = -f*(V-v), so the numerator is ∫_0^V f*² = ∫f² = Λ. Both fluxes equal -F(V(a)). ∎

**1.6 Lemma H1. PROVED.** Let z = G_Omega u. *If z >= 0, then Λ >= Λ\*, and equality forces M = S and Omega a cap.* In particular this holds if u >= 0.
*Proof.* Let U°(v) = ∫_0^v u*. It is concave, U°(0) = 0 and U°(V) = ∫u >= 0 (test -Δz = u with min(z/ε,1), ε -> 0, for ∫_{z>0}u >= 0; [R24] and u = -Δz = 0 a.e. on {z = 0}). So U° >= 0. By 1.2, more exactly by its proof, -dz*/dv <= U°/I² a.e., and z* is locally Lipschitz. Hence
1 = ∫zf <= ∫z*f* = ∫(-dz*/dv)F dv <= ∫U°F/I² dv = ∫u*w, w(v) := ∫_v^V F/I².
Here -Δw = f* on the cap, w = 0 at the edge, and w' = 0 there as F(V) = 0. So w is in H²₀(cap), radial, and ||w||² <= ∫f*²/Λ* = Λ/Λ*. So 1 <= ||w|| and Λ >= Λ*.
Equality: w minimises, so w is a multiple of the radial mode, which is positive (2.6); and u* is a positive multiple of w. So u > 0 a.e., U° > 0 and F > 0 inside (0,V). Then -dz*/dv = U°/I² a.e., so z*(0) = ∫_0^V U°/I², so I(μ) = Per({z>t}) for a.e. t in (0, max z) by the proof of 1.2. By Levy-Gromov M = S and a.e. {z>t} is a cap; these increase to {z>0} = Omega (z > 0 as u > 0). ∎

## 2. Setting: the radial mode on a cap
n = 5 and m = n-1 = 4; n is kept in formulas to make them comparable with the notes. In (2.1), (2.5), (2.6) R is any radius in (0,pi). B_R is the cap of radius R; c = cot t; dash = d/dt.

Let I, J be the radial solutions on S, regular at the pole, of ΔI = KI, ΔJ = -KJ with I(0) = J(0) = 1. A radial solution of Δ²U = K²U regular at the pole is a combination of I and J. It satisfies U(R) = U'(R) = 0 for some choice exactly if I J' - J I' = 0 at R. Let **K = K(R)** be the smallest positive root.

**(2.1) Position of K.** For radial f, Δ(f'Y) = (Δf)'Y, where Y is a first spherical harmonic in the angle. So J' solves the Dirichlet problem in the angular sector "one" when J'(R) = 0. Let f1(R)² be the first K with J(R) = 0 and mu(R) the first K with J'(R) = 0. Before f1² we have J > 0, J' < 0, so IJ'-JI' < 0; at mu it equals -JI' > 0. Between f1² and mu it changes sign. Hence f1(R)² < K(R) < mu(R), so J(R) < 0 and **J' < 0 on (0,R]** (mu decreases in R).

**(2.2) K² >= 2n(n+1) = 60 for R <= pi/2.** U'Y vanishes on the boundary, so
∫(ΔU)² = -∫U'(ΔU)' >= mu(R) ∫U'² >= mu(R) λ_D(B_R) ∫U².
On the hemisphere mu = 2(n+1) = 12 (function x_1 x_{n+1}) and λ_D = n = 5; both are larger on smaller caps. In particular K > n.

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

**(2.6) The mode for every R in (0,pi). PROVED.** U = (1/2K)(I/I(R)-J/J(R)) has ΔU = (1/2)(I/I(R)+J/J(R)). By (2.1), J' < 0 on (0,R] and J(R) < 0, and I' > 0. So ΔU increases strictly, and f = -ΔU decreases strictly. Its integral over the cap is 0, as U'(R) = 0. So ∫_{B_r}f > 0 for 0 < r < R, that is U' < 0, and U > 0 in the cap. The radial mode is unique up to a factor, positive, and -ΔU is decreasing with mean 0.

## 3. (R) implies the theorem for fractions <= 1/2
In this section volumes are not normalised.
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
By coarea the first term is 2∫_0^∞ vH(r(v))Per(E_v)dv. The second is 2∫_0^∞ v ∫_{E_v} KK(r(F)) dv. For 0 < z < r(v), the part of E_v where r(F) > z has volume fraction at most that of E_v minus that of the cap B_z (its complement in E_v is a set {F >= τ}, of fraction at least that of B_z). KK increases, so, with ω the area of the unit 4-sphere,
(1/vol M)∫_{E_v}KK(r(F)) <= (1/vol S)∫_{B_{r(v)}}KK = (ω/vol S) sin^m r(v) H(r(v)).
Therefore
∫J(F,∇F) >= 2 vol(M) ∫_0^∞ vH(r(v)) [Per(E_v)/vol M - Per(B_{r(v)})/vol S] dv >= 0 (3.3)
by Levy-Gromov. H and KK are bounded on [0,r(0)], so all integrals are finite.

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
For ε > 0 let F_ε = (F-ε)₊. If r_F(ε) = R, then F > ε almost everywhere in Omega, and coarea on {0 < F < ε} gives Per(Omega) = 0, which is false. So (3.3) holds for F_ε. As ε -> 0, ∫J(F_ε,∇F_ε) -> ∫J(F,∇F) <= 0, and the right sides converge by monotone convergence. So almost every level E_v (v > 0, |E_v| > 0) has equality in Levy-Gromov. F is not 0, so M = S, and the E_v are nested caps up to null sets. Their union {F > 0} is a cap B' of radius R' <= R, and u = 0 almost everywhere outside B'.
If R' < R: extended by 0, u is in H²₀ of a concentric cap of radius R and has quotient K², which is the minimum there by Step 5. So u solves Δ²u = K²u on it, is real-analytic, and vanishes on an open shell: u = 0, a contradiction. So R' = R, Omega = B' up to a null set, and Omega = B' as its boundary is smooth. ∎

**Value for the cap.** U in H²₀(B_R) has quotient K(R)², and Step 5 with M = S, Omega = B_R gives the other inequality. So Lam(B_R) = K(R)² when (R) holds. Then 3.1 is the theorem for the fraction of B_R.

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
- (5.3) With ρ0 = (K+n)/(n+2) and γ = -2ρ0/(n+3): R2 >= ρ0 sin t/(1-γx) for 0 <= x <= 1. Here (2-x)(γ+ρ0) <= 2ρ0(n+1)/(n+3) < 2ρ0(n+2)/(n+3) = (n+2)|γ| <= (n+2)(1-γ)(1-γx), so br < 0. The weaker bound with -2.1 in place of -2 follows; d-box2.py and m-box.py use -2.1, d-chartC.py and the second implementation of M0 use -2.
- (5.4) **y_ < 119.14.** X < nc gives R1 < 2nc+R2, and with (5.2), (4.10): r0/K <= n/y_ + sqrt((1+n/y_)/y_). (Used: K sin²t >= y_, cos t/(1+cos t) <= 1/2, K >= y_.) As r0/K >= (1-n/y_)/(n+2), this fails for y_ >= 119.14 [S].

## 6. (R) holds for n = 5 and every 0 < R <= pi/2
Let N0 = w²+2cw, κ = (V+1-2cw)/(nw), N1 = N0+κqw. Choose **theta0 = f²N0/l², theta = f²N1/l².**

**6.1 theta0 < theta, y > theta H.** nwκ = V+1-2cw = n+1+w(beta-2c) > 0 (4.9), and y-theta H = (V+1-2cw)(1-q/n)/l > 0 [S].

**6.2 Lemma C: theta0 > g².** With M = V-aw > 0 this is equivalent [S] to 2wa(1+c²)(M+ac) > (a-cM)².
If a > cM: g > 0 reads a(1-wc) < M(w+c), so a-cM < w(M+ac), and (a-cM)² < a w(M+ac).
If a <= cM: (cM-a)² <= cM(cM-a). By 4.8, M = n+w(beta-a) < n+aw. So c(cM-a) < c²aw + c(nc-a) <= c²aw + cX < c²aw+cw <= 2wa(1+c²), using nc-a <= nc-aq = X < w and c < a.

**6.3 The three derivative inequalities.** Exactly [S]:
- theta0'/theta0 = 2M0/((w+2c)l), **M0 = (a-c)cX + (aw+ac+c²)lt - l**.
- y'-theta H' = (w/l²)·G2, **G2 = (l²y' - N1D)/w**.
- y'-theta H'-theta'H/2 = (w/2l²)·G3, **G3 = (2l²y' - 2N1D - N1'l + 2N1(D-l(y-A)))/w**.
Dashes are eliminated by (2.4), so M0, G2, G3 are functions of the state. All three are positive by 6.4 to 6.6.

**6.4 G3 > 0 (PROVED by hand).** Let u = beta-2c, N = n+1, h = w(beta-a-c)+N, S = cl+h = M+1+c(a+c) > 0. Exactly [S]
nwG3 = 2qw(na-u)S + 2N(n-q)S + lX(2n-(n+2)q) + nlqw + 2qclw lt + qwul(w-X) - 2ncXh.
By 4.8, u < 2(a-c), so na-u > nc. u > 0. All terms but the last are positive.
- h <= 0: the last is >= 0. Done.
- 0 < h <= N: keep 2qwnc(cl+h)+2N(n-q)(cl+h)-2ncXh, linear in h. At h = 0 it is positive. At h = N it is at least 2Nc[n(w-X)+(n-q)(a+c)+(n-1)qw] > 0.
- h > N: let j = beta-a-c > 0, so h = wj+N, and 2j < u by 4.8. With l xi >= nc and w-X >= w(1-xi): qwul(w-X) + 2qw(na-u)wj >= 2ncw²j[xi(1-xi)+xi²] = 2ncw²j xi >= 2ncXwj. The remaining -2ncXN is beaten by the other terms as in the case h = N.

**6.5 M0 > 0 (COMPUTED).** Claim: for n = 5, all real states with K² >= 60, 0 < xi <= 1, 0 < t <= pi/2, w, X, a, lt computed from (K,t,xi,R1,R2) by (2.4), and
X >= 0, lt >= 0, g > 0, 2a >= beta, (4.10), (5.1), (5.2), (5.3), a > 0,
have M0 > 0. These are facts of section 4, 5, none of which uses M0. R does not appear, so every R <= pi/2 is covered at once, R = pi/2 included.
Variables: U = 1/K in [0, 1/sqrt 60] (U = 0, the flat limit R -> 0, is inside), y_ in [0, 119.14] (the code goes to 119.136), xi in [0,1], and one normalised variable each for R1, R2, with ranges from (4.10), (5.1) to (5.3).
Chart A: y_ <= 2, xi >= 0.05. Chart C: y_ <= 2, xi <= 0.05, blown up by U = xi v, y_ = xi³k. Chart B: 2 <= y_ <= 119.14. Above that (5.4).
Method: bisection; a box is accepted if, by outward-rounded interval arithmetic in mean-value form, one listed fact fails on the whole box or M0 > 0 on the whole box (after multiplying by a positive factor, xi³ sin t/K).

**6.6 G2 > 0 (COMPUTED).** Same states, facts, variables and charts, with s w <= 1 added; M0 is not used. The quantity tested is [S]
**Gam = xi⁴ sin⁴t · n w G2/σ**, σ = K sin²t. With C = cos t, r_i = R_i/(K sin t), wo = (r1(1+xi)+r2(1-xi))/2, Xh = (r1(1+xi)-r2(1-xi))/2, N° = nC-σXh (= xi² a sin t), k1 = 1+xiU-2C wo, E = (1-q)(r1+r2)/2, h1 = C Xh-U(n+1), T0 = C(n-q)-σ xi E, Y1 = wo(N°-qC), Z1 = wo N°(1-q)-q wo C+q xi h1, l1 = σ wo xi+N°+qC:
Gam = xi k1 l1 T0 + σ{ n[2Y1(xi h1-wo N°)+k1(2Y1-Z1)] - q k1(Z1+2q k1-2Y1) - nU xi l1 E }.
For small xi put N° = xi²a°, a° = a sin t. Gam/xi² is concave in a° when the other quantities are held fixed (second derivative -4nσwo²q [S]), so positivity at both ends of an interval containing a° suffices: lower end (1-nU xi)/(2wo) from 2a >= beta; upper end (σwo+C xi)/(Uq+σwo²) from g > 0, or 1/wo from s w <= 1.

So (R) holds, and **the theorem is proved for all fractions <= 1/2** (R <= pi/2), given Levy-Gromov.

## 7. Fractions .5 to .8146: a weight past the hemisphere (pi/2 <= R <= 1.985)
Notation of sections 2 and 3, now with cot R <= 0; m = 4, kap = 2|cot R|. **T(R)** means, on (0,R): V, b, l, D, y' > 0; y > g²H; the two-point inequality (3.2) for all r, t; and the end behaviour of (2.5).

**7.1 Lemma (two weights are enough). PROVED.** Let theta0, theta be as in section 6. Suppose V, b, l, D > 0 and
(i) theta >= g², y'-theta H' > 0, y'-theta H'-theta'H/2 > 0 on (0,R); (ii) y'(σ)/H'(σ) >= g(t)² for t <= σ < R.
Then (3.2) holds. *Proof.* r > t: the r-derivative of (left minus right) is 2H'(r)[y(r)-y(t)-g(t)²(H(r)-H(t))] >= 0 by (ii). r < t: as in Step 2 of section 3, with theta only [S]. ∎
Also y > 0, KK' = 2yH' > 0 and y' > 0 follow, and y - theta H = (V+1-2cw)(1-q/n)/l gives y > g²H when V+1-2cw > 0 and q < n.

**7.2 T(R) holds for pi/2 <= R and -cos R <= .48 (COMPUTED, t-box.py).** Two parameters, z = 1-cos t and zR = 1-cos R. U, P, V, b, l, D, V+1-2cw, n-q and the three inequalities in (i) are positive on all of [0,R]. Scaled forms make every inequality strict at the centre and at the edge, so both limits lie in closed boxes. For (ii) one picks t*. On [t*,R): w, w+2c, M0 > 0 and theta0 > g², so theta0 increases and g(t)² <= theta0(t) <= theta0(σ) < theta(σ) < y'/H'(σ). On [0,t*]: g(t)² <= min(theta0(t*), inf over [t,t*] of y'/H'). K(R) is followed from the hemisphere, where K = 8.7480... is certified as the first root; roots cannot cross, being simple eigenvalues of a radial problem. The code covers zR from 1 to 1.48; we need zR <= 1.4025.

**7.3 c\* >= -1 (COMPUTED, y-cstar.py)**, where c* := inf over 0 < t < R of KK - (H+kap)², for zR from 1 to 1.404. At the edge KK and H² both blow up; the code bounds the derivative of (R-side distance)²·[KK-(H+kap)²], which vanishes at the edge, and adds up from there.
Consequence, for v >= 0: Psi(v) = sup(2Hv-KK) <= sup(2(H+kap)v-(H+kap)²) - 2kap v - c* <= v² - 2kap v - c*. (7.1)

**7.4 Theorem C1. PROVED, given T(R).** Let N = {u<0}, |N| = pV, a1 = 4(1-cot²R)+c* > 0. *If a1·λ1(cap of volume pV) > K², then Λ > K² unless |N| = 0.*
*Proof.* First let u be any function in C_c^∞(Omega) and ε > 0 a regular value of u; P = |∇u|. Put
F = P f((u-ε)/P) on {u>ε} (F = c_f(u-ε) where P = 0), F = P on {u<=ε}.
f(0) = 1, and f_s, g are bounded, so F is a Lipschitz function of (u,∇u), with compact support in Omega. By Step 3 of section 3, ∫J(F,∇F) >= 0. (That step uses H >= 0, KK increasing, Levy-Gromov, and not R <= pi/2.)
- On {u>ε}: (3.4) holds with v = u-ε, as y > g²H. The field Z has outward flux -∫2cot(t)P² on {u=ε}, where s = 0 and t = R, so the flux is +kap∫_{u=ε}P². Hence ∫_{u>ε}(|D²u|²+4P²-K²(u-ε)²-J) >= -kap∫_{u=ε}P². Points with P = 0 as in section 3.
- On {u<=ε}: in a frame starting with e = ∇u/P, D²u = (X, ζ; ζ, T) and ∇P = (X,ζ). So |D²u|²-|∇P|² = |ζ|²+|T|². By (7.1), J <= |∇P|²-2kap P|∇P|-c*P². So |D²u|²+4P²-J >= |T|²+2kap P|X|+(4+c*)P². Where P = 0, everything vanishes a.e.
- The flux is paid on {u<=ε}: div(P∇u) = 2PX+P tr T, so kap∫_{u=ε}P² <= ∫_{u<=ε}(2kap P|X|+2kap P|T|), as |tr T| <= 2|T|. And 2kap P|T| <= |T|²+kap²P² = |T|²+4cot²R P².
Sum: ∫|D²u|²+4∫P² - K²∫(u-ε)₊² >= a1∫_{u<=ε}P². With Bochner (Ric >= 4) and ε -> 0:
∫(Δu)² - K²∫u² >= a1∫|∇u₋|² - K²∫u₋².
Both sides are continuous in H², so this holds in H²₀(Omega), and for the eigenfunction. Now Faber-Krahn on N: the right side is >= (a1 λ1(N*) - K²)∫u₋² > 0 unless u₋ = 0. ∎

**7.5 Conclusion for pi/2 <= R <= 1.985.** Choose the sign of u with |{u<0}| = pV, p <= 1/2.
- p = 0: u >= 0 and Lemma H1 applies, with its equality case.
- 0 < p <= 1/20: C1. λ1(cap of volume pV) decreases in p, so p = 1/20 is the worst. COMPUTED (y-cap.py): λ1·(4(1-cot²R)-1) >= 1.406 K² on 48 boxes covering R from 1.570 to 1.985.
- 1/20 < p <= 1/2: section 8, with the same 48 boxes: Λ > K².

## 8. The two-cap step
p_ = -J'/J, q_ = I'/I at K; h(t) = sin⁴t (p_+q_); D_(t) = p_²-q_². S(K) := h(a)+h(b), with a <= b and V(a)+V(b) = V (the names a, b may be exchanged against 1.5).

**8.1 Which K matter. PROVED, one short certificate.** *Claim: let a > 0. If at K = K(R) either J(b) >= 0, or J(b) < 0, J(a) > 0 and S < 0, then m(a,b) > K(R)², so Λ > Λ\*.*
The minimum m(a,b) = κ² is attained: a minimising sequence is bounded in H², the flux condition is closed under weak limits. A minimiser solves Δ²U = κ²U on each cap with ΔU_a(a)+ΔU_b(b) = 0. If J(a), J(b) ≠ 0 at κ, then U_a = α(J/J(a)-I/I(a)), U_b = -α(J/J(b)-I/I(b)) and S(κ) = 0. If just one of J(a), J(b) is 0, both functions vanish. So S(κ) = 0, or J(a) = J(b) = 0.
∂_K(J'/J) < 0 < ∂_K(I'/I), so h increases in K between poles. Let f1(b)² be the first K with J(b) = 0. For K < f1(b)², J(a) and J(b) are positive and S > 0. By (2.1), J' < 0 on (0,R] for K <= K(R), so J(b) has no second zero there and J is strictly decreasing.
- J(b) < 0 at K(R): on (f1(b)², K(R)] S increases without a pole (J(a) > 0 there) to a negative value; at f1(b)² J(a) > 0 = J(b). So κ > K(R).
- J(b) >= 0 at K(R): κ >= f1(b)² >= K(R), with equality only if J(a) = J(b) = 0 at K(R), that is a = b. This is impossible: **K(R) < λ1(cap of volume V/2)** for R >= pi/2. COMPUTED for R <= 1.98 (`n5-check.py cap`: 41 boxes, largest ratio .929). For R >= 1.98, K(R) <= 4.7399 < 5 = λ1(hemisphere), and the half cap is smaller than a hemisphere. ∎

**8.2 The formula for S. PROVED.** h' = sin⁴t(2K+D_) [S] and h(R) = 0 at K = K(R). With v = V(a) = V-V(b):
S = ∫_0^v (D_(a(v'))-D_(b(v')))dv', V(a(v')) = v', V(b(v')) = V-v'.
**Lower bound for D_(b).** Put M_ = -(p_+q_), y = R-b. While J(b) < 0: p_ < 0 < q_, D_ = (q_-p_)M_, M_(y=0) = 0 and dM_/dy = 2K+4cot(b)M_+(q_-p_)M_ [S]. So (M_ sin⁴b)' = 2K sin⁴b+(q_-p_)M_ sin⁴b, and
M_ >= 2Kv/sin⁴b, D_(b) >= 2Kv q_(b)/sin⁴b. (8.1)

**8.3 The certificates. COMPUTED (p-cap.py, y-cap.py).** On a box of radii: K lies between its values at the ends. p_ and q_ increase in K, so they are evaluated at the ends. Near a = 0, D_(a) <= C a⁴ and D_(b) >= const·v give S < 0 from an explicit first share on. From there validated steps show D_(a) < D_(b), with J(a) > 0, until a = b or J(b) >= 0. Result: for every share v/V from the first one, sh, to 1/2, the hypothesis of 8.1 holds.
- R from 1.570 to 1.985, 48 boxes: sh <= 2.41e-4, far below 1/20.
- pi-R from 1.171 to .03, 78 boxes: sh between 2.5e-8 and 2.1e-47, listed in p-log-1.txt to p-log-3.txt.

## 9. Fractions .80595 to 1 - 4.1e-9 (rho := pi - R from 1.171 to .03), every M with Ric >= 4
The end is rounded: the last box ends at rho = .03, fraction 1 - 4.124e-9, slightly before 1 - 4.1e-9; section 10 covers all rho <= .03, so nothing is missing.
Suppose Λ <= Λ*. We show z = G_Omega u >= 0; then Lemma H1 gives Λ = Λ* and the equality case.
**9.1 Set-up.** N = {z<0}, Y² = ∫_N u², c = (1/V)∫z₊, k = Λc, δ := f-Λz+k, s := k-Λz. So Δδ = 0 in Omega, f = Λz-k+δ, Δu = s-δ. D₋ = {u<0}, with the sign of u chosen so that |D₋| <= V/2. By section 8 and Λ <= Λ*, **|D₋| <= nu := sh·V.** Write g = g_nu, T = T(nu).

**9.2 Bounds from Λ <= Λ\*. PROVED.**
(i) z >= -G_Omega(u₋), and on N even z₋ <= G_Omega(u₋1_N), so ||z₋|| <= gY <= g and ∫z₋ <= V^{1/2}gY.
(ii) z₊ <= G_Omega u₊, so cV <= ∫u₊G_Omega 1 <= ||G*1||: c <= c_hi := ||G*1||/V.
(iii) *Λ\*∫(z₊-c)² <= ∫_{z>0}u².* Put φ = z₊-c, mean 0. X := ||φ||² = ∫z₊φ <= ∫(z₊)*φ* <= ∫(u1_{z>0})*w with -Δw = φ* on the cap, w in H²₀ radial, exactly as in 1.6 (-Δz₊ <= u1_{z>0}, and ∫_{z>0}u >= 0). So X <= (∫_{z>0}u²)^{1/2}||w||, and Λ*||w||² <= X.
(iv) f is orthogonal to δ and to constants, z-c = (f-δ)/Λ, so ∫(z-c)² = 1/Λ+||δ||²/Λ². Also ∫(z-c)² = ||φ||²+||z₋||²+2c∫z₋. With (i), (iii) and ∫_{z>0}u² <= 1-Y²:
**||δ||²+Λ²Y²/kf <= 2Λk∫z₋**, kf := 1/(1/Λ*-g²). (9.0)
Hence Y||δ|| <= k kf^{1/2}∫z₋, and (maximise in Y) ||δ|| <= k(V g² kf)^{1/2}. The same line gives 1/Λ <= 1/Λ*+e0, e0 := g²+2c_hi V^{1/2}g. So **Λ is pinned between 1/(1/Λ\*+e0) and Λ\*.**
(v) *Lower bound for c, spectral gap.* X >= 1/Λ*-e0 and, by (iii), X <= ||w||, ||Δw||² = X. Write w = αu1+w', u1 the normalised first radial mode, w' orthogonal to it, Λ2 the second radial clamped value. Then Λ*α²+Λ2||w'||² <= X and α²+||w'||² >= X² give ||w'||² <= e0/(Λ2-Λ*), so ||Δw'||² <= e0Λ2/(Λ2-Λ*) =: err² [S], and θ := αΛ* satisfies 1 >= θ² >= (1-Λ*e0)²-Λ*²e0/(Λ2-Λ*). θ > 0, because φ* and -Δu1 are both decreasing with mean 0 (2.6). So ||φ*-θf1|| <= err with f1 = -Δu1/Λ*. As φ* >= -c, for every E = {r>r1} in the cap: c >= θ·avg_E(-f1) - err·|E|^{-1/2}.
(vi) *Lower bound for c, Poincare.* Extend z₊ by 0 to M. By (1.3 d), ||z₊||²-(cV)²/|M| <= (1/5)∫|∇z₊|² = (1/5)∫uz₊ <= ||z₊||/5. Here |M| = |S| = 3pi/8. From (iv), ||Λz||² = Λ+||k-δ||² >= Λ, so ||z₊||² >= 1/Λ*-g² =: x². If x > 1/5: c >= [x(x-1/5)|S|]^{1/2}/V.
(vii) *Bound for u.* Let e₊ = G_Omega|δ|, ||e₊|| <= ||δ||/lam1. For a set E, ∫_E z <= ∫u₊G_Omega 1_E <= ||G*1_{B(|E|)}||. So 1.2 for u-G_Omega δ = G_Omega(Λz-k) gives u <= U1+e₊,
U1 := ∫_0^R (Λ*||G*1_{B_r}||-k_lo V(r))₊/sin⁴r dr, k_lo a lower bound of k.
(viii) *Better c.* z = G_Omega(u-G_Omega δ)+G_Omega G_Omega δ. The first part is at most Z1 := ∫_0^R min(V(r)^{1/2}(1+||δ||/lam1), U1V(r))/sin⁴r dr by 1.2; the second has norm at most err2 := ||δ||/lam1². So ||z₊||² <= Z1 cV+err2||z₊||, a lower bound for c. Repeat (vii), (viii).

**9.3 The function Q. PROVED.** Parameters: 0 < t <= .6, 0 < q0 < 1, r = t(1/q0-1)Λ <= .2Λ, D0 = tΛ, z1 = q0c, U2 = (1+κ)U1, W > 0, th > 0, 0 < x <= .04, p = .4-x (the code's double .04 is larger than 4/100 by about 1e-18; harmless, since the proof uses only p >= .3, R56). J_ is C^{1,1}: J_(u) = u for u <= U2, J_' falls linearly to 0 on [U2,U2+W], then constant; Jm = U2+W/2. j(z) = -rz for z <= z1, j(z) = D0(z-c) for z >= z1 (continuous).
**Q = |∇u|²+uδ-h(z)-J_(u)j(z)**, h(0) = 0, so Q = 0 on the boundary.
G1 := 8-tk(1-q0)/W > 0. Then 8-J_''j >= G1, since j >= -tk(1-q0) for 0 <= z <= c and j >= 0 elsewhere. h is fixed by h':
- z > z1: h' = 2e1(c-z), 2e1 = Λ²(1+t)²/G1.
- 0 <= z < z1: h'(z) = [p s²+rzs]/η-(r+10e0'²/Λ²)η, with η := (1+th)kT and 2e0' := Λ²/G1. B := h'(0).
- z < 0: h' = B+2e0'|z|.
Required: **(a)** Λ(1+t)⁴/(4G1²) < t(p+t). **(b)** h'(z1-) >= 2e1(c-z1)+Jm(r+D0). **(c)** -h'' >= Λ²/G1 on [0,z1]; h'' is linear, so two points suffice.
Off {z=z1}, by Bochner and the product rule [S for radial functions on S]:
ΔQ >= 2|D²u|²+(8-J_''j)|∇u|²+(s-δ)δ-J_'j(s-δ)+(h'+J_j')u-2(Λ+J_'j')∇u·∇z-(h''+J_j'')|∇z|². (9.1)
Equality holds but for Ric(∇u,∇u) >= 4|∇u|², **the good sign**. The terms ∇u·∇δ cancel. 0 <= Λ+J_'j' <= Λ(1+t) above z1 and <= Λ below it, so the gradient terms are >= 0 by completing the square.
*On {z=z1}:* h = h~-σ0(z-z1)₊ and j = j~+(r+D0)(z-z1)₊ with h~, j~ in C^{1,1} and σ0 >= Jm(r+D0). So Q contains a(u)(z-z1)₊ with a(u) = σ0-(r+D0)J_(u) >= 0. By Kato's inequality Δ(z-z1)₊ >= 1_{z>z1}Δz, so the extra term in ΔQ is a nonnegative measure, for every u.
*Zero-order terms.* |D²u|² >= f²/5 = (s-δ)²/5. |.2s+J_'j| <= .4|s| (for z >= 0: j and s have opposite signs, |j| <= t|s|, t <= .6; for z < 0: 0 <= j <= .2s). So the terms with δ cost at most xs²+(.6+.04/x)δ² [S], and what is left is
(*) p s²-J_'js+(h'+J_j')u.
1. z >= z1, u <= U2: j = -ts, so (*) >= (p+t)s²+(2e1/Λ)su+tΛu² or a larger form, >= 0 by (a) [S].
2. z1 <= z <= c, u > U2: every term >= 0.
3. z > c, u > U2: (*) >= -A₀u², A₀ = e1²/(pΛ²).
4. z < z1, u >= 0: >= 0. By (b), (c) h' >= Jm r >= J_r there; and for z < 0, r|z|s <= .2s² <= ps².
5. 0 <= z < z1, u < 0: (*) = ps²+rzs-h'|u|-ru². It is >= 0 for |u| <= η by the choice of h'; else >= -(B/η+r)u².
6. z < 0, u < 0: ps²-r|z|s-.1Λ²z² >= pk² [S] and 2e0'|z||u| <= .1Λ²z²+10e0'²u²/Λ². So >= 0 for |u| <= η; else >= -(B/η+r+10e0'²/Λ²)u².

**9.4 The bad points are few. PROVED.** In case 3, u > (1+κ)U1 and u <= U1+e₊ give u <= (1+1/κ)e₊. In cases 5, 6: on D₋, -Δ(-u) = s-δ <= k+Λz₋+|δ|, so u₋ <= kT+e₋, e₋ := G_{D₋}(Λz₋+|δ|), ||e₋|| <= T(Λ||z₋||+||δ||). As |u| > (1+th)kT, |u| <= (1+1/th)e₋. So ΔQ >= -Θ,
Θ = (.6+.04/x)δ²+A₊e₊²+A₋e₋², A₊ = (1+1/κ)²A₀, A₋ = (1+1/th)²(B/η+r+10e0'²/Λ²).

**9.5 End. PROVED.** Q <= G_Omega Θ, so ∫_N Q <= ∫Θ G_Omega 1_N <= τ∫Θ. By 9.2, (Λ||z₋||+||δ||)² <= 2(1+g²kf)(||δ||²+Λ²Y²/kf), so with (9.0)
∫_N Q <= τ·2Λk[.6+.04/x+A₊/lam1²+2A₋T²(1+g²kf)]∫z₋.
On N: -h(z) >= Bz₋ and -J_(u)j(z) = -J_(u)r z₋ >= -Jm r z₋. So Q >= uδ+(B-rJm)z₋, and ∫_N Q >= (B-rJm-k kf^{1/2})∫z₋. Therefore, if
**(d)** 2τΛk[.6+.04/x+A₊/lam1²+2A₋T²(1+g²kf)]+k kf^{1/2} < B-rJm,
then ∫z₋ = 0, N is empty, z >= 0. ∎

**9.6 The certificate. COMPUTED (p-rad.py, p-close.py, p-run.py).** On a box of radii, τ, ||G*..||, 1/lam1 and 1/Λ* increase with R, so each is taken at the bad end. All bounds of 9.2 are computed with outward rounding. The box of possible (Λ,k) is cut into cells, and on each cell parameters are chosen and (a) to (d), r <= .2Λ, t <= .6 verified in interval arithmetic. 78 boxes, from rho = 1.171 to .03, without gaps; smallest ratio in (d) 1.208.

**9.7 Where M enters (the open step of this job).** Everything else in this section is pointwise algebra or one-variable analysis on the round cap.
| Step | What is used of M | Holds for Ric >= 4 because |
|---|---|---|
| (9.1) | Ric(∇u,∇u) >= 4 abs(∇u)² | Bochner; a larger Ric only helps |
| Torsion, U1, Z1, c_hi, u₋ bound, Lemma H1, (iii) | Talenti, Lemma 1.2 | only Levy-Gromov is used, volumes normalised |
| lam1, λ1(D₋) | Faber-Krahn, 1.3 (b) | Levy-Gromov and coarea |
| g_nu | Schur bound for G_Omega on M | symmetric positive kernel, then Talenti twice; no kernel of S is compared pointwise |
| (iv) | f orthogonal to harmonic functions | Green's formula |
| (v) spectral gap | nothing | φ* and w live on the round cap |
| (vi) Poincare | λ1(M) >= 5 and abs(M) = abs(S) | Lichnerowicz, 1.3 (d), and the normalisation |
| nu | two-cap theorem | 1.5 |
| Disconnected Omega | - | no connectedness is used |
| u, z, δ, Q up to the boundary | smooth M, smooth boundary | elliptic regularity; analyticity of S is not used |
| Equality | Levy-Gromov rigidity | 1.6: M = S, Omega a cap |
Theorem I3 of the notes (Green function bounds of the round sphere) is not used.

## 10. The end: 0 < rho <= .03. PROVED by hand, constants COMPUTED (p-end.py)
Only K = K(R) <= K1 := K(pi-.03) <= .471411 is used. C denotes constants computed by the code at rho = .03; each is non-decreasing in rho.
**10.1 Small cap.** On [0,pi/2]:
- V/sin⁴ <= 3r/8. For e = 3r/8-V/sin⁴, (e sin⁴)' = sin⁴·(1.5 r cot r-5/8). The bracket decreases from 7/8 to -5/8, and e sin⁴ is 0 at both ends (V(pi/2) = 3pi/16). So e >= 0.
- I'sin⁴ = K∫sin⁴I <= KIV, so q_ <= 3Kr/8. 0 < J <= 1 and -J' <= 3Kr/8, so J >= J0 := 1-3pi²K/64 > 0 and p_ <= c_p Kr, c_p = 3/(8J0).
- (p_-q_)' = -4cot(p_-q_)+p_²+q_² [S], so p_-q_ <= (c_p²+9/64)(3/8)K²r³. So D_(a) <= C_D K³a⁴. As V(r)/r⁵ decreases, V(a) >= va·a⁵ with va = V(pi/2)/(pi/2)⁵, and D_(a) <= Ca K³v^{4/5}.
**10.2 Large cap.** Let β = pi-b, V(b) >= V/2, m = ∫_0^b sin⁴I >= V(b). For b >= pi/2, I(b) <= I(pi/2)+K m(cot β+cot³β/3), so
q_(b) = Km/(sin⁴β I(b)) >= K/(sin⁴β(m0+K(cot β+cot³β/3))), m0 := exp(3pi²K/64)/(V/2) >= I(pi/2)/m.
With (8.1): D_(b) >= 2K²v/W_(sin β), W_(s) := m0s⁸+K(s⁷+s⁵/3). For b < pi/2 the same holds with W_(1).
**10.3 D_(a) < D_(b) if v^{1/5} > (Ca K/2)W_.**
- β >= 2rho: 30V(rho) <= V(2rho), since V(2rho)/V(rho) >= 32(1-(2rho)²/6)⁴ > 31.9. So v = V(β)-V(rho) >= (29/30)va β⁵, and what is needed is (29va/30)^{1/5}β > (Ca K/2)W_(sin β). For β <= .3 use W_ <= (m0+4K/3)β⁵; for β in [.3,pi/2] 400 intervals; b < pi/2 falls under the last one, with sin replaced by 1 and v >= (29/30)V(pi/2).
- β <= 2rho: W_ <= rho⁵(256m0rho³+K(128rho²+32/3)) =: W0. Integrating, S <= (5/9)Ca K³v^{9/5}-K²v²/W0 < 0 once v^{1/5} > N rho⁵, N := (10/9)(Ca K/2)W0/rho⁵. And (N rho⁵)⁵ < V(2rho)-V(rho).
So by 8.1 (J(a) >= J0 > 0) **|D₋| <= nu := (N rho⁵)⁵**. The cap of volume nu has radius at most a° := a1rho⁵, a1 = 5^{1/5}N(1+rho⁴), and T(nu) <= a°²/(10(1-a°²/6)⁴) <= T1rho¹⁰.
**10.4 The other constants.** ∫_{pi/2}^R sin^{-4} = cot rho+cot³rho/3 <= 1/rho+1/(3rho³).
- τ <= τ1rho^{-3}, τ1 = 3pi²rho³/64+|S|(rho²+1/3); 1/lam1 <= τ; k <= Λ*τ/V^{1/2} <= k1rho^{-3}.
- ∫_x^R sin^{-4} <= G0/x³ for 0 < x < R, G0 = .67+31.2(1/rho+1/(3rho³)+1) =: G1°rho^{-3}. (∫_x^1 sin^{-4} <= .67/x³, and pi³ < 31.1.)
- g² <= τ·(value of G*1_{B(nu)} at the centre) <= τ(T1rho¹⁰+nu G0/a°³): for ψ(y) = ∫_0^y V/sin⁴+nu∫_y^R sin^{-4}, ψ' = (V(y)-nu)/sin⁴y >= 0 from the true radius on, so a° may replace it. So g²Λ* < .001 and kf <= 1.002Λ*.
- ||G*1_{B_r}|| <= n1rho^{-3}r^{9/2} for r <= 1, n1² = G1°²/25+(G1°/5+rho³/2)²/5, and <= τ|S|^{1/2} always. As ∫_0^1 r^{9/2}/sin⁴r dr <= (2/3)/sin⁴1 < 4/3 [S], U1 <= Urho^{-6}.
- (vi): c >= c1 := [x(x-1/5)/|S|]^{1/2}, x² = .998/Λ*.
**10.5 Closing.** Take t = .02, q0 = 1/2 (so r = .02Λ), κ = 4, W = U2 with Urho^{-6} in place of U1, th = 1, x = .04, p = .36. In (a) to (d), divided by k and multiplied by rho⁹, the side that must be large is of order 1/rho and does not increase in rho; the other side has only nonnegative powers of rho and does not decrease. So the check at rho = .03 covers all smaller rho. Ratios there: (b) 2.6e7, (d) 5.9e5; (a) and (c) hold. [R24] G1 > 7 for all rho <= .03, as k/W is O(rho³). By 9.5, z >= 0, and Lemma H1 ends the proof. ∎

## 11. Joins
- **R = pi/2** lies in both the first and the second range. The second (to 1.985) and the third (from pi-1.171 = 1.97059...) overlap; the third and the fourth meet at rho = .03, closed on both sides.
- **Same constant.** All routes compare with K(R)², the first radial value (1.4).
- **No circular use.** 1.2, 1.3, 1.5 use Levy-Gromov only. 1.6 uses (2.6), which uses (2.1). Order for R <= pi/2: 2, 4, 5, 6, 3. Section 7 uses the algebra of 2 and 3 and, of section 6, the definitions of theta0 and theta and the algebra of 6.2 and 6.3 [R24]; not sections 4 and 5. Sections 8 to 10 use 1 and 2 only.
