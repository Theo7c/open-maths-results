# The clamped-plate inequality in dimension 4 when Ric >= 3: the whole proof in one place
Scope label: **partial theorem, given Levy-Gromov (cited)** (one dimension of the target). Not a formal proof: no Lean. Reviews so far are by the same model family only.
Labels: PROVED = by hand, written out here. COMPUTED = interval-arithmetic certificate. CITED = outside theorem.
**Never run any program here with `python -O`: the asserts are proof steps.** b-ivl.py, b-halfcap-cert.py and b-n4-cert.py refuse to start that way; the d-*, m-* and other n = 4 programs do not all have this guard.
Exact algebra marked [S] is checked over Q by `python n4-check.py` (about 35 s).

## 1. Statement
**Theorem.** Let (M,g) be a compact connected smooth Riemannian 4-manifold without boundary, Ric >= 3k with k > 0. Let Omega in M be a domain (open, connected) with smooth boundary (Omega lies locally on one side of it), not all of M. Let Omega* be the geodesic ball (cap) in the round 4-sphere S of curvature k with vol(Omega*)/vol(S) = vol(Omega)/vol(M). Put

Lam(Omega) = inf { ∫(Δu)² / ∫u² : 0 ≠ u in H²₀(Omega) }.

Then **Lam(Omega) >= Lam(Omega*)**, for every volume fraction in (0,1). Equality holds if and only if M is isometric to S and Omega is a cap.

Scaling the metric gives k = 1. From now on k = 1 and S = S⁴.

| Cited | Exact reference | Opened by us? |
|---|---|---|
| Method of sections 2, 3 | Dai, Sun, Zhang, arXiv 2612.19965v1 (12 Dec 2026, unrefereed), Prop. 2.2, Lemma 3.1, section 3 | yes, in full by the solver; section 3 by me |
| Levy-Gromov: a finite-perimeter set E in M has Per(E)/vol(M) >= Per(E*)/vol(S); equality at a fraction in (0,1) forces M = S and E a cap up to a null set | Gromov, "Paul Levy's isoperimetric inequality" (1980), not opened; opened: Cavalletti, Mondino, arXiv 1502.06465 (thm:LG, thm:Rigidity), with Cheng's maximal diameter theorem (n5-note.md 1.1). **Exact sources for finite perimeter (2026-12-29 09:00Z): sources-note.md section 1** | the second, by part V5 |
| Bochner, coarea, Sard, chain rule for Lipschitz functions, compact embeddings, elliptic regularity | textbook facts | not recorded |

The idea of the two-cap theorem (7.0) is A. Kristaly's, arXiv 2204.11455v1, Theorems 4.1 and 4.2. The equality case in Levy-Gromov is used for sets of finite perimeter; source: sources-note.md section 1 (no regularity of isoperimetric regions needed).

## 2. Setting: the radial mode on a cap
n = 4 and m = n-1 = 3; I keep n in formulas to make them comparable with the notes. B_R is the cap of radius R; c = cot t; dash = d/dt.

Let I, J be the radial solutions on S, regular at the pole, of ΔI = KI, ΔJ = -KJ with I(0) = J(0) = 1. A radial solution of Δ²U = K²U regular at the pole is a combination of I and J. It satisfies U(R) = U'(R) = 0 for some choice exactly if I J' - J I' = 0 at R. Let **K = K(R)** be the smallest positive root.

**(2.1) Position of K.** For radial f, Δ(f'Y) = (Δf)'Y, where Y is a first spherical harmonic in the angle. So J' solves the Dirichlet problem in the angular sector "one" when J'(R) = 0. Let f1(R)² be the first K with J(R) = 0 and mu(R) the first K with J'(R) = 0. Before f1² we have J > 0, J' < 0, so IJ'-JI' < 0; at mu it equals -JI' > 0. Between f1² and mu it changes sign. Hence f1(R)² < K(R) < mu(R), so J(R) < 0 and **J' < 0 on (0,R]** (mu decreases in R).

**(2.2) K² >= 2n(n+1) = 40 for R <= pi/2.** U'Y vanishes on the boundary, so
∫(ΔU)² = -∫U'(ΔU)' >= mu(R) ∫U'² >= mu(R) λ_D(B_R) ∫U².
On the hemisphere mu = 2(n+1) = 10 (function x_1 x_{n+1}) and λ_D = n = 4; both are larger on smaller caps. In particular K > n.

**(2.3) The mode.** Take U = (1/2K)( I/I(R) - J/J(R) ) and set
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

## 3. Part I, conditional form: (R) implies the theorem for fractions <= 1/2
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
By coarea the first term is 2∫_0^∞ vH(r(v))Per(E_v)dv. The second is 2∫_0^∞ v ∫_{E_v} KK(r(F)) dv. For 0 < z < r(v), the part of E_v where r(F) > z has volume fraction at most that of E_v minus that of the cap B_z (its complement in E_v is a set {F >= τ}, of fraction at least that of B_z). KK increases, so, with ω the area of the unit 3-sphere,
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

*Step 5, inequality.* supp u is compact in Omega, and Omega minus supp u is open and not empty (otherwise Omega would be compact and open, so all of M). So r(0) < R, and (3.3), (3.5) give ∫(Δu)² >= K²∫u². C_c^∞ is dense in H²₀.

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
- (5.4) **y_ < 85.63.** X < nc gives R1 < 2nc+R2, and with (5.2), (4.10): r0/K <= n/y_ + sqrt((1+n/y_)/y_). (Used: K sin²t >= y_, cos t/(1+cos t) <= 1/2, K >= y_.) As r0/K >= (1-n/y_)/(n+2), this fails for y_ >= 85.63.

## 6. (R) holds for n = 4 and every 0 < R <= pi/2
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

**6.5 M0 > 0 (COMPUTED).** Claim: for n = 4, all real states with K² >= 40, 0 < xi <= 1, 0 < t <= pi/2, w, X, a, lt computed from (K,t,xi,R1,R2) by (2.4), and
X >= 0, lt >= 0, g > 0, 2a >= beta, (4.10), (5.1), (5.2), (5.3), a > 0,
have M0 > 0. These are facts of section 4, 5, none of which uses M0. R does not appear, so every R <= pi/2 is covered at once, R = pi/2 included.
Variables: U = 1/K in [0, 1/sqrt 40] (U = 0, the flat limit R -> 0, is inside), y_ in [0, 85.63], xi in [0,1], and one normalised variable each for R1, R2, with ranges from (4.10), (5.1) to (5.3).
Chart A: y_ <= 2, xi >= 0.05. Chart C: y_ <= 2, xi <= 0.05, blown up by U = xi v, y_ = xi³k. Chart B: 2 <= y_ <= 85.63. Above that (5.4).
Method: bisection; a box is accepted if, by outward-rounded interval arithmetic in mean-value form, one listed fact fails on the whole box or M0 > 0 on the whole box (after multiplying by a positive factor, xi³ sin t/K).

**6.6 G2 > 0 (COMPUTED).** Same states, facts, variables and charts, with s w <= 1 added; M0 is not used. The quantity tested is [S]
**Gam = xi⁴ sin⁴t · n w G2/σ**, σ = K sin²t. With C = cos t, r_i = R_i/(K sin t), wo = (r1(1+xi)+r2(1-xi))/2, Xh = (r1(1+xi)-r2(1-xi))/2, N° = nC-σXh (= xi² a sin t), k1 = 1+xiU-2C wo, E = (1-q)(r1+r2)/2, h1 = C Xh-U(n+1), T0 = C(n-q)-σ xi E, Y1 = wo(N°-qC), Z1 = wo N°(1-q)-q wo C+q xi h1, l1 = σ wo xi+N°+qC:
Gam = xi k1 l1 T0 + σ{ n[2Y1(xi h1-wo N°)+k1(2Y1-Z1)] - q k1(Z1+2q k1-2Y1) - nU xi l1 E }.
For small xi put N° = xi²a°, a° = a sin t. Gam/xi² is concave in a° when the other quantities are held fixed (second derivative -4nσwo²q [S]), so positivity at both ends of an interval containing a° suffices: lower end (1-nU xi)/(2wo) from 2a >= beta; upper end (σwo+C xi)/(Uq+σwo²) from g > 0, or 1/wo from s w <= 1.

So (R) holds, and **the theorem is proved for all fractions <= 1/2** (R <= pi/2), given Levy-Gromov.

## 7. Part II: fractions >= 1/2 (cap radius L in [pi/2, pi)), n = 4
Notation: p = -J'/J, q_ = I'/I (functions of t and K), h(t) = sin³t (p+q_), V(t) = ∫_0^t sin³.

**7.0 Two-cap theorem and Lemma H1 (PROVED; text of n5-note.md 1.2, 1.5, 1.6, 2.6 with sin³ in place of sin⁴; review R24 read it there and says it applies word for word here; put in by the author).**
Volumes of M are scaled so that |M| = |S|, and all measures divided by the area of the unit 3-sphere. So a cap has volume V(r) = ∫_0^r sin³ and boundary measure i(V(r)) := sin³r. V = V(L) = |Omega|. h* is the decreasing rearrangement, also read as a radial function on the cap. Levy-Gromov: Per(E) >= i(|E|).
*(T) Talenti.* Let D in M be open, |D| < |M|, v in H¹₀(D), g bounded, ∫∇v·∇φ <= ∫gφ for all φ = min((v-t)₊/h,1), and ∫_{v>t}g <= B(|{v>t}|) for t >= 0 with B >= 0 continuous and B/i² integrable on [s,|D|] for s > 0. Then (v₊)*(s) <= ∫_s^{|D|}B/i². Proof: h -> 0 gives -d/dt∫_{v>t}|∇v|² <= B(μ(t)), μ(t) = |{v>t}|. By Cauchy-Schwarz and coarea i(μ)² <= Per({v>t})² <= -μ'B(μ) for a.e. t in (0,sup v). So 1 <= -μ'B/i²(μ); integrate.
Let u be a first eigenfunction, ∫u² = 1, Λ = Lam(Omega), f = -Δu. Then ∫f = 0, ∫f² = Λ, and F(v) = ∫_0^v f* is concave with F(0) = F(V) = 0, so F >= 0.
*(P) The cap's radial mode is positive for every L in (0,pi).* U = (1/2K)(I/I(L)-J/J(L)) has ΔU = (1/2)(I/I(L)+J/J(L)), strictly increasing by (2.1). So -ΔU decreases strictly and has mean 0 (U'(L) = 0), its integral over B_r is positive for 0 < r < L, so U' < 0 and U > 0.
*(C2) Two caps.* Let the sign of u be such that |{u<0}| <= V/2, and let a, b be the radii of the caps with volumes |{u<0}| and V-|{u<0}| (so {u = 0} counts for b, and a <= b, V(a)+V(b) = V). Then Λ is at least the minimum of (∫_{B_a}(Δu_a)²+∫_{B_b}(Δu_b)²)/(∫u_a²+∫u_b²) over radial u_a, u_b in H²∩H¹₀ with sin³a u_a'(a) = sin³b u_b'(b). Proof: ∫_{u>t}f <= F(|{u>t}|) and ∫_{u<-t}(-f) <= F(V-|{u<-t}|). Put U_b(v) = ∫_v^{V(b)}F(σ)/i²dσ, U_a(v) = ∫_v^{V(a)}F(V-σ)/i²dσ. By (T), (u₊)* <= U_b and (u₋)* <= U_a, so 1 <= ∫U_a²+∫U_b². Also -ΔU_b = f*(v), -ΔU_a = -f*(V-v), so the numerator is ∫f*² = Λ. Both fluxes are -F(V(b)).
*(H1)* Let -Δz = u in Omega, z = 0 on the boundary. *If z >= 0 (so if u >= 0), then Λ >= K(L)², and equality forces M = S and Omega a cap.* Proof: U°(v) = ∫_0^v u* is concave with U°(0) = 0 and U°(V) = ∫u >= 0 (test with min(z/ε,1); u = -Δz = 0 a.e. on {z = 0}). So U° >= 0. By the proof of (T), -dz*/dv <= U°/i². So 1 = ∫zf <= ∫z*f* = ∫(-dz*/dv)F <= ∫U°F/i² = ∫u*w with w(v) = ∫_v^V F/i². On the cap -Δw = f*, w = w' = 0 at the edge, so ||w||² <= Λ/K(L)² and Λ >= K(L)². Equality: w is a multiple of the radial mode, positive by (P), and u* a positive multiple of w. So u > 0 a.e., U°, F > 0 inside, -dz*/dv = U°/i² a.e., hence Per({z>t}) = i(|{z>t}|) for a.e. t in (0,max z). By Levy-Gromov M = S and {z>t} is a cap for a.e. t; these increase to {z>0} = Omega (z > 0 in Omega by the strong maximum principle, as -Δz = u >= 0 and u > 0 a.e.) [R28a].

**Step 0, preparations.** *The minimum in (C2) exists*: a minimising sequence is bounded in H² on both caps, the flux condition is closed under weak H² convergence, and L² convergence is strong.
*Its value.* The minimiser solves Δ²u_a = λu_a, Δ²u_b = λu_b with natural condition Δu_a(a)+Δu_b(b) = 0. Put λ = k², k > 0. If J(a), J(b) are not 0 at K = k, then u_a = α(J/J(a)-I/I(a)), u_b = α'(J/J(b)-I/I(b)), so α' = -α and α(h(a)+h(b)) = 0. If exactly one of J(a), J(b) is 0, the conditions force u_a = u_b = 0. So the minimum is k² with either **S(k) := h(a)+h(b) = 0**, or J(a) = J(b) = 0 at K = k. For a = 0 it is the clamped cap, k = K(L).
Let a <= b, and k(a,b) be the k of the minimum. **Claim: k(a,b) > K(L) if a > 0.**

**Step 1, monotonicity.** ∂_K(J'/J) = -(sin³t J²)^{-1}∫_0^t sin³ J² < 0 and ∂_K(I'/I) > 0. So h increases in K between poles. For K < f1(b)² (first K with J(b) = 0) we have J(a), J(b) > 0 and S > 0. So k(a,b) >= f1(b)². If K(L) < f1(b)² we are done.
Let K(L) >= f1(b)². By (2.1) at R = L, J' < 0 on (0,L] for all K <= K(L); so J(b) has no second zero up to K(L). Suppose first J(b) < 0 at K(L), and J(a) > 0 there (Step 4; as J' < 0 on (0,a], J has no zero there, and this persists for smaller K). Then S increases from -∞ on (f1(b)², K(L)] without a pole. **So it is enough that S(K(L)) < 0.**
From now on K = K(L). K(L)² is the minimum over radial functions in H²₀(B_L) (that minimum is a root, and each root gives a mode), so K(L) decreases in L. So K <= K(pi/2) < 7.2 (COMPUTED: trial function in b-n4-cert.py; second code: K(pi/2)² <= 51.25 < 51.84).

**Step 2, lower bound for q_.** q_ > (K/4)sin t for t in (0,pi), K <= 8: q_' = K-3cq_-q_², and the right side g1 has g1'+3cg1+g1²-K = -K(1-C)[1-K(1+C)/16] <= -K(1-C)²/2 < 0, C = cos t [S].

**Step 3, the large cap.** h' = sin³t(2K+p²-q_²) [S], and h(L) = 0. Let v = V(L)-V(b) = V(a), Y = -h(b). While J(b) < 0,
dY/dv = 2K + 2q_Y/s³ + Y²/s⁶ > 2K + KY/2 + Y² (s = sin b), Y(0) = 0.
Let y1 solve y1' = 2K+Ky1/2+y1², y1(0) = 0; it blows up at v* = ∫_0^∞dy/(2K+Ky/2+y²). So Y > y1 for v > 0, and Y blows up at some v_b < v* (strictly). J(b) < 0 means v < v_b.

**Step 4, the small cap.** a <= b gives V(a) <= V(L)/2, so a < pi/2. X1 = h(a) satisfies dX1/dv = 2K+(p-q_)X1/s³, s = sin a. Claim
**(C)** if V(a) < v* and a <= pi/2 then J(a) > 0 and p(1/s³-s³) < K/2+q_(1/s³+s³).
(C) says (p-q_)/s³ < K/2+X1. So (y1-X1)' > (y1-X1)(K/2+X1+y1), and X1 < y1. Then S = X1-Y < y1-Y < 0.
*(C) for sin²a = S1 <= 3/10 (PROVED).* g2 = (K sin t/4)(1+2sin²t) is a supersolution for p' = K+p²-3cp: the residual is at least (K/4)S1(8-16S1-14S1²) > 0 [S], using K <= 8 and sqrt(1-S1) >= 1-S1/2-S1²/2. So J(a) > 0 and p < g2. With Step 2, (C) follows from (1+2S1)(1-S1³) < 2S1+1+S1³. (The notes give the residual as (K/4)S1(8-15S1-11S1²); mine is slightly smaller. Both are positive.)
*(C) for the rest (COMPUTED).* Boxes in (K,x1), 0 < K <= 7.2, x1 = sin²(a/2) in [0.08, 0.5] (at 0.08, sin²a = 0.2944). Tested: R'(1-s⁶) < 2s²+Q'(1+s⁶) with p = (Ks/4)R', q_ = (Ks/4)Q', at box corners through monotonicity: p/K and s³p increase in K and a; q_/K decreases in K; s³q_ increases in a. Reasons: p(t)/K = sin^{-3}t ∫_0^t sin³ exp(∫p) and q_(t)/K = sin^{-3}t ∫_0^t sin³ exp(-∫q_), with p, q_ increasing in K; (s³p)' = s³(K+p²) > 0; (s³q_)' = s³(K-q_²) > 0, as q_' = K-3cq_-q_² > 0 for a <= pi/2; p' > 0 there too. Boxes with V(a) > v* are skipped. J > 0 at the corner excludes an earlier zero, as K < 18, the second radial Dirichlet value of the hemisphere.

**Step 5, the case J(b) = 0 at K(L).** Then V(a) = v_b < v*, so J(a) > 0 by (C). So k(a,b) is not f1(b)² (that needs J(a) = J(b) = 0) and k(a,b) > f1(b)² = K(L).

**Conclusion.** Lam(Omega) >= k(a,b)² >= K(L)², and U on B_L gives Lam(B_L) <= K(L)². With M = S, Omega = B_L this gives Lam(B_L) = K(L)². So Lam(Omega) >= Lam(Omega*).
*Equality:* a > 0 gives k(a,b) > K(L), so a = 0 and u >= 0 a.e. Then (H1) with its equality case gives M = S and Omega a cap. ∎
The half-cap inequality of roundB section 2 is **not** needed for n = 4.

## 8. The joins
- **Fraction 1/2.** Part I covers 0 < R <= pi/2 closed: section 4 allows cot R = 0, and the certificates include t = pi/2. Part II covers pi/2 <= L < pi, also closed. Both cover exactly 1/2; no fraction is missed.
- **Sphere to general M.** M enters Part I in two places only: Bochner (Ric >= 3 gives +3∫|∇u|², which (3.4) consumes exactly) and Levy-Gromov in (3.3). All else is pointwise algebra or one-variable analysis on the round cap. In Part II, M enters only through 7.0, that is through Levy-Gromov.
- **Same constant.** Both parts compare with K(R)², the square of the first radial root, and both show it equals Lam of the cap.
- **No circular use.** Order: 2, 4.1 to 4.10, 5, then 6.1 to 6.6, then 3. M0, G2, G3 do not use each other. Part II uses nothing from sections 3 to 6, only (2.1).
