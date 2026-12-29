# hypothesis (U) near fraction 1, on every M that is not the round sphere
Labels: PROVED (by hand here), CITED, COMPUTED.

## 0. Result
**Theorem AL (PROVED, given the citations).** Let M be closed, connected, smooth, dimension n >= 2, Ric >= n-1, not isometric to the unit sphere. Then there is x_M < 1 with **lam_M(x) > lam*(x) for all x in (x_M, 1).** So (U) holds for every x1 in (x_M,1). x_M depends only on n and an upper bound D < pi for the diameter.
With Theorem I3 (round sphere, n >= 5): **(U) holds on every closed connected M with Ric >= n-1, n >= 5**, for every x1 close enough to 1 (depending on M). Theorem C of optimal-note.md then has no hypothesis left for these M.
For n = 2, 3, 4 the round sphere itself is NOT covered here.

**Direction of the author's factor: favourable.** In normalised measure the leading term is lam_M(x) ~ c_n (1-x)^((n-4)/n) vol(M)^(-4/n) for n >= 5, so the factor against the sphere is (vol S^n / vol M)^(4/n) > 1. This is only the heuristic; the proof uses a weaker factor a^4 valid at all scales, and needs no blow-up, no concentration-compactness and nothing from I3.

CITED:
1. Berard-Besson-Gallot, Invent. Math. 80 (1985) 295-308; read as Theorem 4.2 of Ni-Wang, arXiv 1411.2672, and Theorem 4.1 of arXiv 1910.06637 (original opened in R47, same statement and constant, sources-note.md section 1; proofs not checked). I_M, I_S = isoperimetric profiles in normalised measure. If diam M <= D <= pi then
 **I_M(s) >= a I_S(s), 0 < s < 1, a = [ int_0^{pi/2} cos^{n-1} / int_0^{D/2} cos^{n-1} ]^{1/n}.**
2. Myers, Cheng: diam M <= pi, equality only for the round sphere. So here D < pi and a > 1.
3. Lichnerowicz: the first nonzero eigenvalue of -Lap on M is >= n.

## 1. Lower bound by the torsion function (any M, any fraction)
Let u in H^2(M), u = 0 on a set of measure >= 1-x. Choose K inside {u = 0} with |K| = 1-x exactly, and Omega = M \ K (measurable sets; no regularity). f = -Lap u. Then u, grad u and f vanish a.e. on K, and int f = 0.
H = {phi in H^1(M): phi = 0 a.e. on K}. Poincare holds on H (M connected, |K| > 0). Let tau in H be the torsion function: int grad tau . grad phi = int phi for all phi in H. tau >= 0. Put **W_K = min_c int_Omega (tau - c)^2.**
**Lemma 1.** int u^2 <= (W_K + 1/n^2) int (Lap u)^2.
Proof. u is in H, so int u = int grad tau . grad u = int tau f = int_Omega (tau - c) f for every c (int f = 0, f = 0 on K). So (int u)^2 <= W_K int f^2. And |u - int u|_2 <= |f|_2 / n by CITED 3. Add. QED
**No sign of u is used.** This replaces the capacity argument: tau is minus the potential of the equilibrium measure of K, up to a constant.

## 2. Comparison of W_K
On the sphere, let W(x) be W_K for K = the closed cap K* of measure 1-x, Omega* = S^n \ K*.
**Lemma 2.** If I_M >= a I_S then W_K <= a^{-4} W(x).
Proof. nu(t) = |{tau > t}|, t > 0. Testing with min((tau-t)_+/h, 1), which is in H: h^{-1} int_{t<tau<=t+h} |grad tau|^2 <= nu(t). With Cauchy-Schwarz and coarea, for a.e. t > 0: I_M(nu)^2 <= Per({tau>t})^2 <= -nu'(t) nu(t). (CITED 1 passes from smooth regions to sets of finite perimeter by approximation.) Integrating over t (nu is monotone, so the integral of -nu' s/I_M^2 is at most the total change), the decreasing rearrangement tau* on (0,x) satisfies
 0 <= tau*(s1) - tau*(s2) <= int_{s1}^{s2} s/I_M(s)^2 ds <= a^{-2} [T(s1) - T(s2)], 0 < s1 < s2 < x, T(s) = int_s^x r/I_S(r)^2 dr.
On the sphere all steps are equalities, so T is the rearranged torsion function of Omega*. Finally W_K = (1/2x) int int_{(0,x)^2} (tau*(s) - tau*(s'))^2 ds ds', which is monotone in the increments. QED

**Lemma 3 (sphere).** lam*(x) <= 1/W(x).
Proof. tau, c the torsion function of Omega* and its mean over Omega*. Put g = (tau - c) 1_{Omega*}: radial, int g = 0. Let U solve -Lap U = g on S^n. U is radial, and harmonic in the cap K*, hence constant there; choose the free constant so that U = 0 on K*. Then U is in H^2, a radial trial function, int (Lap U)^2 = W(x), and as in Lemma 1 int U = int tau g = W(x). So int U^2 >= (int U)^2 = W(x)^2. QED

**Together: 1/lam_M(x) <= a^{-4} W(x) + 1/n^2 and 1/lam*(x) >= W(x), for every x in (0,1).** So
 **(AL) lam_M(x) >= lam*(x) whenever (1 - a^{-4}) W(x) >= 1/n^2** (strict if strict).
This is an explicit condition. For the round sphere itself (a = 1) one gets 1/W >= lam* and lam_{S^n}(x) >= 1/(W + 1/n^2): the right leading order, without equality.

## 3. n >= 4: end of proof
W(x) -> infinity as x -> 1. Let e = 1-x < d < 1/4, and use co-volume s = 1-r, I_S(s) = I_S(1-s) <= C s^{1-1/n}. Keep in the double integral of Lemma 2 only the pairs s in (e,d), s' in (1/2, 1):
 W(x) >= (1/2) int_e^d ( int_s^{1/2} (1-r)/I_S(r)^2 dr )^2 ds >= c int_e^d s^{-2+4/n} ds for d small,
which diverges as e -> 0 exactly when n >= 4 (log at n = 4). As a > 1, (AL) holds strictly for x near 1. QED for n >= 4.
**n = 5, 6, 7 are not special**: the corrector terms are inside the bounded term 1/n^2, against W -> infinity. The threshold is only later: W grows like (1-x)^{-(n-4)/n}, slowest at n = 4, 5.

## 4. n = 2, 3
Here W stays bounded, so section 3 fails; instead the hole has measure zero in the limit. H^2 embeds in C^0. Let L0 = inf { int (Lap U)^2 / int U^2 : U in H^2(S^n) radial about a point p0, U(p0) = 0 } > 0.
**Lemma 4.** If u is in H^2(M) and u(p) = 0 at one point, then int u^2 <= a^{-4} L0^{-1} int (Lap u)^2.
Proof. h = Lap u, int h = 0; G = Green function of -Lap at p with mean 0 (in L^2 since n <= 3); m = int u, may be taken >= 0. u(p) = 0 gives m = int G h, and u - m = -Th, T the inverse of -Lap on mean zero functions. As in Lemma 2, now on the closed manifold with no set removed: the flux of G through {G = t} is 1 - |{G>t}|, and that of Th through {Th = t} is int_{Th>t} h <= F(|{Th>t}|), F(s) = int_0^s h* >= 0. So the increments of G* and (Th)* are at most a^{-2} times those of the sphere functions G_S and T_S h#, where h# is the radial rearrangement, decreasing from p0. Both functions have mean 0, so |Th|_2 <= a^{-2} |T_S h#|_2. Also
 int G h <= int G* h* = (1/2) int int (G*(s)-G*(s'))(h*(s)-h*(s')) <= a^{-2} int G_S h#.
Put U = int G_S h# - T_S h#. It is radial, U(p0) = 0, Lap U = h#, and int U^2 = (int G_S h#)^2 + |T_S h#|^2 >= a^4 (m^2 + |Th|^2) = a^4 int u^2. Use the definition of L0. QED
Every u in A_x, x < 1, vanishes somewhere, so **lam_M(x) >= a^4 L0 for every x < 1.** And **lam*(x) -> L0 as x -> 1**: a radial U in H^2 with U(p0) = 0 is an H^2 limit of radial functions vanishing near p0 (multiply by a cut-off at scale e; near p0, U'^2/r^2 is integrable for the volume, so |U(r)| = o(r^{(4-n)/2}), and the error terms U'/e and U/e^2 on e < r < 2e tend to 0 in L^2). As a > 1, lam_M(x) > lam*(x) for x near 1. QED
