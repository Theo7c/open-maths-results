# The free-boundary citation in Theorem B: check of the source, and a direct proof that replaces it

## 1. The source against our use
Opened: Caffarelli, Karp, Shahgholian, Ann. of Math. 151 (2000) 269-292, arXiv math/0010016 (only version; source in the journal's style). Read: definitions, sections 1, 2, 3, 5 (proof of Theorem II). Not read: section 4 beyond what section 5 quotes; not compared with the printed journal text.
| Hypothesis (Definition 1.1, Theorem II) | Our w = u0 on D, 0 off D |
|---|---|
| Delta u = chi_Omega in R^N, distributions | w/l: D is open; u0 and grad u0 vanish on the boundary of D, D^2u0 is bounded, so w is C^{1,1}; Lap w = l on D and D^2w = 0 a.e. on {w = 0, grad w = 0}, which contains the complement of D |
| u = grad u = 0 off Omega | yes |
| \|u\| <= M(\|x\|^2+1) | yes, D^2w bounded |
| 0 in the boundary of Omega | after a shift, if D is not R^n |
| "{u = 0} has nonempty interior, or delta_r(u) > 0 for some r > 0" | else {w = 0, grad w = 0}, so K0, lies in a hyperplane in every ball: null |
| no sign, no connectedness, no smoothness of Omega asked | none needed |
Conclusion used: "Omega^c is convex". **Verdict: the use is covered by the statement.** delta_r > 0 with a null complement cannot happen: w would be a quadratic polynomial, whose set {w = 0, grad w = 0} is an affine subspace.
We need much less than convexity. Section 2 proves what is needed, so the citation can go.

## 2. Direct proof
Setting: n >= 3 (n = 2: the same computation with weight 1 in place of |x|^{2-n} in (d); a half circle has g = 1, a quarter circle 2), l > 0, D open in R^n, D not empty, K0 = R^n \ D; w in C^{1,1}(R^n), |D^2w| <= C, w = 0 and grad w = 0 on K0, Lap w = l on D. So Lap w = l 1_D a.e., and w is subharmonic.

**(a) Nondegeneracy.** If x0 is in the boundary of D and r > 0, then sup over B_r(x0) of |w| >= l r^2/(2n).
Proof. If w <= 0 on some ball B_rho(x0): w is subharmonic and w(x0) = 0, so w = 0 there; but B_rho(x0) meets D, where Lap w = l. Contradiction. So there are x in D, x -> x0, w(x) > 0. Let r' < r. For x near x0, h(y) = w(y) - w(x) - l|y-x|^2/(2n) is harmonic in D n B_{r'}(x), h(x) = 0, h < 0 on the boundary of D. By the maximum principle h >= 0 somewhere on D-closure n boundary of B_{r'}(x), so w >= l r'^2/(2n) there. Let x -> x0, r' -> r. QED

**(b) If |K0| > 0, K0 has interior points.** Take a density point x0 of K0. If x0 is not interior to K0, it is in the boundary of D (x0 is in K0 and in the closure of D). Let w_r(X) = w(x0 + rX)/r^2; along a sequence r -> 0, w_r -> w0 locally uniformly. The rescaled K0 fills B_1 up to measure o(1) and w_r = 0 on it, so w0 = 0 on B_1. By (a) sup over B_1 of |w_r| >= l/(2n). Contradiction.

**(c) A touching ball.** Let K0 have interior points. Take p interior to K0, d = dist(p, closure of D) > 0 (finite, as D is not empty), and z in the closure of D with |z-p| = d. Then B_d(p) is in K0 and z is in the boundary of D. Axes: z = 0, p = -d e_n.

**(d) Every blow-up of w at z is (l/2)(x_n)_+^2.** Let w_i(X) = w(rho_i X)/rho_i^2 -> w0 in C^1_loc, rho_i -> 0. Then:
- w0 is C^{1,1}, |D^2w0| <= C, w0 = 0 on x_n < 0, since the rescaled balls fill that half space. w0(0) = 0, grad w0(0) = 0.
- Let O = {w0 != 0 or grad w0 != 0}, open. Near a point of O, w_i or grad w_i is not 0 for large i, so the point has a neighbourhood in D_i := D/rho_i, and Lap w0 = l there. So v = D_e w0 is harmonic in O, continuous, and 0 off O, for every unit vector e. Hence h_1 = v^+, h_2 = v^- are nonnegative, continuous, harmonic where positive, so subharmonic; h_1 h_2 = 0; both vanish for x_n <= 0; h_j(x) <= C|x|, |grad h_j| <= C.
*Claim: h_1 = 0 or h_2 = 0.* Let I_j(r) = int over B_r of |grad h_j|^2 |x|^{2-n}. Then I_j(r) <= C r^2. Let G_j(r) in S^{n-1} be the set where h_j(r .) > 0, lambda_j its first Dirichlet value on the sphere, g_j > 0 the root of g(g+n-2) = lambda_j (g_j = infinity if G_j is empty). h = h_j is Lipschitz, harmonic where positive, so Lap(h^2) = 2|grad h|^2 (h Lap h = 0 as a measure). Testing this with the superharmonic min(|x|^{2-n}, e^{2-n}) on B_r and letting e -> 0 (h(0) = 0, so the origin gives nothing) [R48],
 2 I_j(r) <= r^{2-n} int_{|x|=r} [2 h h_r + (n-2)h^2/r].
With A, B the L^2 norms on |x| = r of the tangential and the radial part of grad h: int h^2 <= r^2 A^2/lambda_j. So, by 2AB/lambda^(1/2) <= B^2/g + A^2 g/lambda and (g+n-2)/lambda = 1/g,
 2 I_j <= r^{3-n}[2AB/lambda^(1/2) + (n-2)A^2/lambda] <= r^{3-n}(A^2+B^2)/g_j = r I_j'(r)/g_j for a.e. r.
G_1, G_2 are disjoint and lie in the open half sphere, whose first value is n-1, that is g = 1. So g_1, g_2 >= 1. One of them has at most a quarter of the area of the sphere, so by Faber-Krahn on the sphere its g is >= 1 + delta, delta = delta(n) > 0 (the cap of a quarter of the area is strictly inside the half sphere). If neither h_j is 0, then I_1 I_2 > 0 for r >= r0, and (log(I_1 I_2))' >= 2(2+delta)/r there. So I_1 I_2 >= c r^{4+2 delta} for r >= r0, against I_1 I_2 <= C r^4. The claim is proved.
- So for every e, D_e w0 >= 0 everywhere or <= 0 everywhere. Let V' be a subspace of dimension >= 2. The sets {e in V', |e| = 1: D_e w0 >= 0} and {... <= 0} are closed, cover the connected unit sphere of V', and are exchanged by e -> -e; so they meet: some e in V' has D_e w0 = 0. Apply this to R^n, then to the complement of the directions found, n-1 times: w0 depends on one linear variable s only.
- By (a), passed to the limit, sup over B_r of |w0| >= l r^2/(2n) for every r > 0. So w0 is not 0, and since w0 = 0 for x_n < 0, s = x_n. w0 = g(x_n), g'' = l where (g,g') != (0,0), g = 0 for x_n <= 0. So g = (l/2)(x_n - c)_+^2 with c >= 0, and c = 0 by the last inequality. QED
(The computation is that of Alt, Caffarelli, Friedman (1984); the half space makes the Friedland-Hayman inequality unnecessary.)

## 3. How Steps 2 and 3 of optimal-note section 7 read now
**Step 2'.** w as there. If |K0| = 0, then Lap w = l a.e. on R^n, w is a quadratic polynomial, u0 = w, and Lemma 2 with Lemma 1 at y_j give the contradiction as there (case D = R^n included). So |K0| > 0 and K0 has interior points, by (b).
**Step 3'.** Take z from (c); z is in the boundary of the component D, so not in Omega0. U_i(X) = u0(z + rho_i X)/rho_i^2 -> u^(0) (Lemma 2); by (d) w_i -> (l/2)(x_n)_+^2 in C^1_loc.
- On a compact part of x_n > 0, w_i > 0 for large i, so it lies in D_i, where U_i = w_i. So **u^(0) = l x_n^2/2 on x_n > 0**, and by continuity u^(0) = 0, grad u^(0) = 0 on the plane. The old argument with Cauchy data is not needed.
- Every plane point y is a limit of points Y_i of the boundary of D_i: near y there are points of D_i (from x_n > 0) and of the rescaled ball in K0. Boundary points of D_i are not in Omega_{U_i}.
- Property (P) for u^(0): as before, with these Y_i. Members of class S, the induction, Steps 4 and 5: unchanged; they never use K0 again.
"Almost every boundary point of a convex set has a unique supporting plane" is no longer needed either.

## 4. What section 7 of optimal-note now cites
Interior elliptic estimates, Liouville, Faber-Krahn on the round sphere (Levy; Sperner). Through Theorem A, Theorem B also uses what sections 1 to 5 there cite (Campanato's lemma, unique continuation). For V >= .86, n >= 7 the argument no longer rests on Caffarelli-Karp-Shahgholian.
