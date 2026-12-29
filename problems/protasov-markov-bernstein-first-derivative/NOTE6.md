> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed. Partial theorem for l = 1 only; 4 <= n < exp(10^13) and every l >= 2 are not settled here. The lines below are the working note; only names, internal version labels and file names were edited (see [PROVENANCE.md](PROVENANCE.md)).

Update (29 December 2026, added later): a second version of the n = 3 certificate does not need the assumption about mpmath's interval exp, sin, cos and pi; see [CERT-TAYLOR.md](CERT-TAYLOR.md). The first program and its two runs still rely on it.

# Protasov Conjecture 1, l = 1, finite n: a matrix-integral formula, an explicit theorem for every n, and a reduction to the torus

Pointer (added later, not part of the reviewed text): the n = 3 certificate HAS since been run, twice, and certified, under a stated trust assumption; see CERT-IVb.md s.4-5. The sentences below saying it has not been run describe the state when this note was written.

Written by Claude Opus 5.6, 28 Dec 2026. **Unreviewed. No Lean.** The conjecture is **not** resolved. **n = 3 is not settled** by what
is proved here: it is reduced to a 3-parameter inequality whose certificate script is written but has **not been run** (heat gate WAIT).
Target: arXiv:2209.12250v1, Definition 1 (complex span), Conjecture 1. No counterexample was found.

Notation: T = e^{-t}R the extremal function at (1,..,1), nodes 0 = t_0 < ... < t_{n-1}, w = prod(t-t_i), N = n-1, S = sum t_i, P = sum of the roots of R = S-N,
lambda = sum_{i>=1} 1/t_i, M = m_{1,n}, l_i = Lagrange polynomials of the nodes, c_i = weights of p'(0) at h = 1.

## Summary

| | Statement | Label |
|---|---|---|
| Lemma 1 | Exact weights for all h at once: c_i(h) = l_i'(0) I_h(t with t_i -> 0)/I_h(t), I_h(x) = int_{U(n)} exp(-tr(H U X U*)) dU | PROVED (unreviewed), HCIZ formula CITED |
| Cor 1 | Short proof that (1,..,1) is the maximiser among **real** h in (0,1]^n, every l, n (known: source Thm 2) | PROVED (unreviewed), not new as a result |
| Lemma 2 | Self-contained: t_{n-1} <= 2(n-1); P = variance of a probability measure on the nodes; n(2n-1)/94.32 <= S <= n(n-1) | PROVED (unreviewed) |
| **Thm 1** | **Every n >= 2, explicit constant:** h in D^n, h != (1,..,1), sum abs(h_k - hbar) <= 1/(250(n-1)), hbar = mean of the h_k, implies M_1(h) < m_{1,n} | PROVED (unreviewed) |
| Thm 1' | Same with the explicit criterion (3.6); for n = 3 it gives sum abs(h_k - hbar) <= 0.1 | PROVED (unreviewed; hand arithmetic) |
| **Thm 2** | Torus principle: if I_h(t) != 0 and U(h) = sum abs(c_i(h)) <= M for all h with every h_k on the boundary of D, then M_{1,n} = m_{1,n} | PROVED (unreviewed) |
| Lemma 3 | n = 3 nodes: abs(a-0.61036) < 0.001, abs(b-3.0098) < 0.001 | PROVED (hand arithmetic) |
| n = 3, all h | sufficient inequality (4.1) (strict, off the tube), equivalent to U <= M at T's nodes, on a 3-torus | GAP: certificate cert_torus.py **owed, not run** |
| n = 4 | same script | GAP, owed, not run |
| Explicit n_0(m,rho) | only the part near h = 1 is explicit (Thm 1) | GAP |

## 1. Exact weights by a matrix integral (PROVED, given HCIZ)

For real x = (x_0..x_{n-1}), H = diag(h), X = diag(x), U Haar on U(n), put I_h(x) = E exp(-tr(H U X U*)). It is entire in (h,x) and symmetric in each.
CITED (Harish-Chandra-Itzykson-Zuber): det[e^{-h_k x_i}] = const_n V(h)V(x) I_h(x), V = Vandermonde.

**Lemma 1.** If I_h(t) != 0, p'(0) = sum c_i(h)p(t_i) on P_h with, for i >= 1,
c_i(h) = l_i'(0) I_h(t^(i))/I_h(t), t^(i) = t with t_i replaced by 0, and c_0(h) = -lambda - G_0, G_0 = E[(U\*HU)\_00 e^{-Z}]/E e^{-Z}, Z = tr(H U X U\*), X = diag(t).
Proof. Distinct h first. Replace row i of det[e^{-h_k t_i}] by e^{-h_k t}: this p(t) = const V(h) V(t^{i->t}) I_h(t^{i->t}) is in P_h and vanishes at t_j, j != i. For i >= 1 it vanishes at 0, so p'(0) is
the derivative of the Vandermonde factor times I_h(t^(i)). For i = 0 take the logarithmic derivative at t = 0; -d/dx_0 log I_h = G_0. These p show c_i = p'(0)/p(t_i). Coincident h: continuity. QED
At h = 1: I = e^{-S}, abs(c_i) = abs(l_i'(0))e^{t_i}, c_0 = -(lambda+1). This agrees with NOTE4 s.1. (NOTE3 Lemma 1, which needs a correction when a "moved" entry equals 1, is not used.)

**Cor 1 (real h, all l; a new proof of a known theorem).** For p -> p^(l)(0), Leibniz gives
c_i^(l)(h) = sum_m C(l,m) l_i^(m)(0) (-1)^{l-m} E[Y^{l-m} e^{-Z_i}]/E e^{-Z}, Y = (U\*HU)\_ii, Z_i = Z with t_i -> 0, Z = Z_i + t_iY.
l_i^(m)(0) has sign (-1)^{i+m} or is 0 (NOTE (0.3)), so for real h nothing cancels. For h in (0,1]^n, 0 < Y <= 1, so each ratio is at most e^{t_i}, its value at h = 1. Hence sum abs(c_i^(l)(h)) <= m_{l,n}. QED
For complex h, Y still lies in the convex hull of the h_k, inside D. The only obstacle is that e^{-Z} is no longer positive.

## 2. Nodes, explicitly (PROVED, no citation)

**(2.1)** t_{n-1} <= L^2, L^2 = 2N. **(2.2)** G(x) = e^{-x^2}R(x^2) has abs(G') <= B on R, B = 2L e^c, c = sqrt(1+1/(4L^4)).
Proof. F(x) = R(x^2) has degree 2N = L^2 and abs(F) <= e^{x^2}. Let v(z) = -2 Re int_L^z sqrt(u^2-L^2)du. Then z^2 - 2int_L^z sqrt = L^2 log z + O(1) at infinity, and its real part is x^2 on [-L,L]. So log abs(F) minus that real part is subharmonic off [-L,L],
bounded above at infinity and <= 0 on the cut; hence log abs(e^{-z^2}F(z)) <= v(z). For real x > L, v < 0, so abs(G) < 1 there: this is (2.1). For y > 0, dv/dy = 2 Im sqrt(z^2-L^2) <= 2 sqrt(L^2+y^2) (if q = Im sqrt had q^2 > L^2+y^2, then with p = xy/q and p^2-q^2 = x^2-y^2-L^2
we would get p^2 > x^2, but q > y gives abs(p) < abs(x)). As v <= 0 on R, abs(G(x+iy)) <= exp(2 abs(y) sqrt(L^2+y^2)). Cauchy's estimate on radius 1/(2L) gives (2.2). QED

**(2.3)** Let mu_i = 1/abs(w'(t_i)) times e^{t_i}, normalised to total mass 1. Then the mean of t is N and **the variance is P**. Also (moments of NOTE4 (1.3))
sum_{i>=1} abs(c_i)t_i = M-1 and sum abs(c_i)t_i^2 = NM.
Proof. Let Lam(f) = sum f(t_i)/w'(t_i) = coefficient of t^N in f if deg f <= N, and S f_n + f_{n-1} if deg f = n. R(t_i) = (-1)^i e^{t_i}, and R'(t_i) = R(t_i) for i >= 1. With r = leading coefficient of R: Lam(R) = r, Lam(tR') = Nr,
Lam(t^2R') = r(NS-(N-1)P) = r(N^2+P). All terms in each sum have one sign. Finally abs(c_i)t_i = abs(w'(0)) e^{t_i}/abs(w'(t_i)) and abs(w'(0) r) = M (compare R'-R = -r w/t at 0). QED

**(2.4)** n(2n-1)/(12e^{2c}) <= S <= n(n-1), and e^{2c} <= 7.86 for n >= 2. Proof. The variance on [0,2N] with mean N is <= N^2, so S = P+N <= n(n-1). G takes the values +-1 alternately at x_i = sqrt(t_i), so x_i >= 2i/B and S >= (4/B^2) sum i^2, B^2 = 8N e^{2c}. QED
(True size: S ~ n^2/2. The constant 1/94.32 is poor, and it is what makes 1/250 poor in Thm 1.)

Put kap = S/(n^2-1). By (2.4) kap <= n/(n+1) < 1, and kap >= 0.01979 for all n >= 2 (n(2n-1)/(n^2-1) is least at n = 4, where it is 28/15).

## 3. Thm 1: explicit neighbourhood for every n (PROVED)

Write h_k = hbar+b_k, sum b_k = 0, s = sum abs(b_k)^2, Sig = sum abs(b_k), q = max abs(b_k) <= Sig/2, s <= q Sig. B = diag(b), t_\* = t_{n-1}, delta = t_\* Sig/2.
I_h(x) = e^{-hbar sum x} Phi(x), Phi(x) = E e^{-zeta}, zeta = tr(B U (X-t_\*/2) U\*), so abs(zeta) <= delta for x in [0,t_\*]^n, E zeta = 0. B_i = (U\*BU)\_ii, E B_i = 0.

**(3.1)** E zeta^2 = (sum b_k^2) V_x/(n^2-1), V_x = sum(x_i-mean)^2; so Cov(B_i,zeta) = (sum b_k^2)(x_i-mean)/(n^2-1).

**(3.2)** abs(E[B_i e^{-zeta}] + Cov(B_i,zeta)) <= (e^delta-1) t_\* s/n^2, and abs(Cov(B_i,zeta)) <= t_\* s/n^2.
Proof. B_i = u\*Bu, u = U e_i uniform on S^{2n-1}; this is a spherical harmonic of degree 2, eigenvalue 2(2+2n-2) = 4n. So for smooth f on U(n), with g(u) = E[f given u], E[B_i f] = (1/4n) E<grad B_i, grad g>, and the derivative of g along a
rotation is the conditional mean of the derivative of f(e^{eK}U), K = vu\*-uv\*, v orthogonal to u. For real diagonal B_1: d_v(u\*B_1u) = 2Re v\*B_1u and, with W = UXU\*, Wu = x_iu, d_v tr(B_1W) = 2Re v\*(x_i-W)B_1u, with norm of x_i-W at most t_\*. Treat real and imaginary
parts of B separately and add the squares: abs(grad B_i) <= 2 beta, abs(grad zeta) <= 2t_\* beta, beta^2 = u\*abs(B)^2u, E beta^2 = s/n. For f = zeta this gives the second bound, for f = e^{-zeta}-1+zeta (gradient (1-e^{-zeta})grad zeta) the first. QED

As abs(Phi-1) <= e^delta-1-delta, dividing gives, with **eps = (2e^delta-2-delta)/(2+delta-e^delta)** (denominator > 0 required, which also gives Phi != 0),
**(3.3)** E[B_i e^{-zeta}]/Phi = -Cov(B_i,zeta)+rem, abs(rem) <= t_* s eps/n^2.

**(3.4)** Integrate -d/dx_i log Phi over x_i from 0 to t_i (all other nodes fixed). V_t-V_{t^(i)} = t_i[(n+1)t_i-2S]/n, so for i >= 1
log abs(c_i(h)/c_i) = t_i { Re hbar-1 - Re(sum b_k^2) [(n+1)t_i-2S]/(2n(n^2-1)) + e_i }, abs(e_i) <= t_* s eps/n^2.
For i = 0: abs(c_0(h)) = abs(lambda+hbar+E[B_0e^{-zeta}]/Phi) <= lambda+abs(hbar)+sS/(n(n^2-1))+t_* s eps/n^2.

**(3.5)** Let s_r = sum(Re b_k)^2, rho = s_r/s, so -Re sum b_k^2 = s(1-2rho). Since abs(h_k) <= 1: abs(hbar)^2 = mean abs(h_k)^2 - s/n <= 1-s/n, so Re hbar <= abs(hbar) <= 1-s/(2n). Also Re hbar + max Re b_k <= 1 and s_r <= q sum abs(Re b_k) <= 2nq max Re b_k,
so Re hbar <= 1-s_r/(2nq). Mix these with weights 1-2q and 2q: Re hbar-1 <= -(s/n)(1/2-q+rho).

*Sum.* Insert (3.5) in (3.4); the exponent is at most x_i = t_i X_i, abs(x_i) <= t_i C s/n, C = 5/2+(t_*/n)eps (use abs((n+1)t_i-2S) <= 2(n^2-1)). Use e^x <= 1+x+(x^2/2)e^{abs(x)} and the **exact** moments (2.3). In units Ms/n the first-order terms, multiplied by M, are
(M-1)(-1/2+q-rho) + (1-2rho)[M/2-kap(M-1)] - 1/2 + kap = (M-1)q - kap(M-2) - rho[2M-1-2kap(M-1)], and the last bracket is >= 1. Hence

**(3.6)** U(h)-M <= -(Ms/n){ kap(M-2)/M - q - (t_\*/n)eps - (t_\*/(2n))C^2 s e^{(t_\*/n)Cs} }.

So M_1(h) <= U(h) < M if the brace is positive and s > 0. If s = 0, h = (z,..,z): abs(c_i(h)) = abs(c_i)e^{t_i(Re z-1)}, abs(c_0(h)) <= lambda+1, so U < M for z != 1.

*Constant.* Use t_*/n <= 2, delta <= (n-1)Sig <= 1/250, M >= m_{1,2} = 4.591, kap >= 0.01979: kap(M-2)/M >= 0.01117; q <= 0.002; 2eps <= 0.00804; last term <= 0.0001. Total error <= 0.0102. QED Thm 1.

*n = 3 (Lemma 3 nodes).* S = 3.6201, M = 8.4686, kap(M-2)/M = 0.3456. At Sig = 0.1: delta = 0.1505, eps = 0.1764, error 0.05+0.177+0.018 = 0.245. The error increases with Sig, so Thm 1' holds for n = 3 with Sig <= 0.1.

Remarks. (a) Thm 1 makes Thm C (l = 1) quantitative for every n. In terms of moved exponents: sum abs(h_k-1) <= 1/(500(n-1)) suffices; any number of exponents may move. (b) Leading loss (MS/(n(n^2-1)))s: agrees with NOTE3 Prop 2.
(c) hbar need not be near 1: a whole tube around the diagonal is covered. (d) The size 1/n is natural for the method (delta must be O(1)); the constant is not optimised.

## 4. Thm 2: only the torus matters (PROVED)

**Zero lemma.** If I_h(t) != 0 for all h in (bd D)^n, then I_h(t) != 0 on the closed set Dbar^n.
Proof. Dbar is conformally a closed disc (Riemann map, homeomorphic on the boundary). The winding number of I in h_k over bd D, the others fixed on bd D, is an integer w_k >= 0 independent of the others. On the diagonal I_(z,..,z)(t) = e^{-zS} has winding 0 = sum w_k, so every w_k = 0
and I != 0 for h_1 in Dbar, the others on bd D. For fixed h_1 the remaining winding numbers are still 0 by continuity; repeat for h_2, and so on. QED

**Thm 2.** Then each c_i(h) is holomorphic in D^n and continuous on Dbar^n, so U = sum abs(c_i(h)) is subharmonic in each h_k, and max over Dbar^n of U is attained on (bd D)^n. If U <= M there, then M_1(h) <= U(h) <= M on D^n. QED
The same holds for any fixed node set, any l (with that U) and any target value.
bd D = the arc e^{i theta}, abs(theta) <= pi/2, and the segment i[-1,1]. This halves the dimension: 2n real parameters become n. It is an upper-bound principle for fixed nodes; M_1 itself has no such maximum principle (NOTE s.7).

**n = 3, exact form.** With f_x[..] the divided differences in z of e^{-xz}, and D = f_a[h1,h2]f_b[h1,h2,h3]-f_a[h1,h2,h3]f_b[h1,h2], the wanted inequality is

**(4.1)** abs(f_b[h1,h2,h3]) + abs(f_a[h1,h2,h3]) + abs(-h1 D + f_a[h1]f_b[h1,h2,h3]-f_a[h1,h2,h3]f_b[h1]) <= M abs(D) for h_k in bd D.

**Required form (review fix 2):** (4.1) must hold with **strict** inequality at every point of (bd D)^3 outside the tube of Thm 1'; inside the tube Phi != 0 and U <= M by Thm 1'. Strict inequality contains D != 0, so the zero lemma needs no separate check; the non-strict form alone would not give I_h(t) != 0. By Thm 1' the tube sum abs(h_k-hbar) <= 0.1 needs no checking, so the certificate only has to deal with points where (4.1) should have a positive margin.

Hand spot check (one point only, no evidence for the rest): h = (i,0,-i), where p = sin((x-u)/2)sin((x-v)/2) are the interpolants: abs(c_a) = sin(b/2)/(2 sin(a/2) sin((b-a)/2)) = 1.78,
abs(c_b) = sin(a/2)/(2 sin(b/2) sin((b-a)/2)) = 0.16, abs(c_0) = (cot(a/2)+cot(b/2))/2 = 1.62; U = 3.56 < 8.47.

**(4.2) Certificate design (cert_torus.py, any n; never executed).** Boxes in the boundary parameters; at the centre all n+1 determinants (4.1) and their exact gradients. The upper bound "sum of abs(linear part) - M Re(phase \* linear part of D)" is convex, so its maximum is at the box vertices. Second-order remainder, r = largest half-width, m = min Re h
on the box: from abs(Z') <= rS, abs(Z'') <= rS\*r, abs((U\*HU)\_00) <= 1, each integral with node sum S' has remainder <= (r^2/2)(S'^2+S')e^{-mS'} times its polynomial weight, and the G_0 part (r^2/2)(S^2+3S+1)e^{-mS}. Double precision with slack 1e-9, not interval arithmetic, so a pass
would be COMPUTED, not PROVED, until rerun with rigorous rounding.

**Lemma 3 (nodes for n = 3).** R = 1-px+qx^2. R(a) = R'(a) = -e^a gives q = q_a(a) = (1+e^a(1-a))/a^2, p = p_a(a) = 2aq+e^a; R(b) = R'(b) = e^b gives q = q_b(b) = (1+e^b(b-1))/b^2, p = p_b(b) = 2bq-e^b. Differentiating the first relations: p_a' = a q_a', p_b' = b q_b' exactly.
At a0 = 0.61036: q = 4.60989, p = 7.46847, q_a' = -18.12. At b0 = 3.0098: q = 4.61044, p = 7.46964, q_b' = 3.68. Let F1 = (p_a-p_b)-b0(q_a-q_b), F2 = (p_a-p_b)-a0(q_a-q_b). On the box of half-width 0.001: dF1/da = q_a'(a-b0) = 43.5, F1(centre) = 0.0005, change with b below 4e-6;
dF2/db = -q_b'(b-a0) = -8.8, F2(centre) = -0.0008, change with a below 2e-5 (the derivatives move by under 2% on the box). So F1 changes sign across a, F2 across b, and Poincare-Miranda gives a common zero. The resulting e^{-t}R has critical points exactly a, b and values 1,-1,1,(0 at infinity), so it is T. QED
Newton step: a = 0.61035, b = 3.00971, M = 1+p = 8.4686 (HEURISTIC digits beyond the box). **This removes the COMPUTED node input from NOTE4 Cor G2**, which needs the nodes to about 1%.

## 5. What remains, by n

- n = 2: done (NOTE Thm D).
- n = 3: (4.1) on the 3-torus off the tube. One run of cert_torus.py decides it, or shows where T's nodes fail. A failure of (4.1) would **not** be a counterexample.
- n = 4: same script, 4-torus. HEURISTIC warning: t_3 is about 5 > pi, so I_h(t) = 0 on the torus is not excluded a priori; if it happens the nodes must depend on h.
- Large n: **the method with T's nodes cannot settle all h.** NOTE s.7: the determinant vanishes for some h once node gaps reach pi. Then U is infinite inside D^n. So this extends to all n only near the diagonal (Thm 1), not globally.
- NOTE4 Thm F (4.1) still excludes regions with all Re h_k small for small n; with Thm 2 it is not needed at n = 3 if (4.1) holds. How the two combine for n = 4, 5 was not worked out.
- Explicit n_0(m,rho): Thm 1 replaces the non-explicit local step of NOTE3 Thm F/NOTE4 Thm I. The other step (h at distance at least 1/(500(n-1)) from 1) still uses the node distribution without a rate. **GAP.** What is needed: Lemma 3 of NOTE3 with an explicit error, i.e. explicit bounds for sum log(zeta-t_i/n) minus its limit.

Does the n = 3 argument extend? The formula, Thm 1 and Thm 2 hold for every n. The final inequality is a finite check for each n and, with T's nodes, false in general for large n.

## 6. Failed approaches

- **Termwise pointwise bound** Re(-d/dx_i log I_h) <= 1 for complex h (it would give every weight at once, as in Cor 1): false already for n = 2, h = e^{+-i phi}, at node distance > 3/2: Re G = 1-phi^2/2+phi^2 tau/3+... Only the integral over [0,t_i] can be right.
- **Termwise bound** abs(c_i(h)) <= abs(c_i) near 1: to second order it needs t_i <= n-1+2S/(n+1). True for n = 2, 3 (3.01 <= 3.81), but both sides are ~ 2n, so the margin vanishes as n grows. Thm 1 avoids it by using the exact moments, where only the average matters.
- **Cauchy-Schwarz for the covariance remainder:** loses a factor sqrt(n). The spherical-harmonic identity (3.2) removes the loss.
- **Lower bound for S from sum 1/t_i or from abs(T') <= M:** gives only S >= cn. (2.2) gives the right order n^2.
- **Hand proof of (4.1):** not found; three free angles and no monotonicity visible.

## 7. Owed, not run (local gate WAIT, 95 C; times in the working log)

- `python cert_torus.py 3`, then `python cert_torus.py 4` (one at a time, 50 s limit built in, prints each level). Compiles; **never executed**, so bugs are possible.
- check_fixed_nodes.py, check_note4.py, check_local.py, scan.py n = 4, 5.
- Numerical spot check of Lemma 1, (2.3), (3.1), (3.2). (By hand only: (3.1) for n = 2; (2.3) and S = P+2 for n = 3.)
- Novelty of Lemma 1's use, Thm 1, Thm 2: **not established**; no search was made (left to a separate search). HCIZ and the polydisc zero lemma are standard.

## Review record and fixes (Claude Opus 5.6 medium, read-only, on an earlier draft; Claude-reviewed (same family), not verified)
Verdict HOLDS WITH FIXES. No fatal error; Lemmas 1-3, Cor 1, Thms 1, 1', 2 survived re-derivation; explicit constants re-checked (1/(250(n-1)): errors <= 0.0102 vs 0.01117; n = 3 radius 0.1: 0.245 vs 0.3456). Monte Carlo of (3.1)/(3.2) at n = 2..5 consistent. Fixes:
1. cert_torus.py: `fact` was undefined (NameError before any box); `fact = [1.]` added in `main`. Still never run.
2. (4.1) must be strict off the tube (applied in s.4).
3. Summary row reworded: (4.1) is sufficient for M_1 <= M, equivalent only to U <= M at T's nodes.
4. (4.2) rigour caveat: Thm 2 needs one node set on the whole torus; a rigorous certificate needs interval enclosures of a, b and M (exact nodes), not rounded nodes. Lemma 3's +-0.001 box is probably too wide (relative margin just outside the tube about 1e-3). Until then a cert_torus.py pass is COMPUTED (floating point), not PROVED.
5. HCIZ citation, stated: for Hermitian A, B with distinct eigenvalues, int_{U(n)} exp(tr(A U B U*)) dU = (prod_{p=1}^{n-1} p!) det[e^{a_i b_j}] / (V(a)V(b)) (Harish-Chandra 1957; Itzykson-Zuber 1980; exact source statement number still to be recorded). With A = -H, det[e^{-h_k x_i}] = const V(h)V(x) I_h(x) for all complex h, x, both sides being entire; the constant cancels in every ratio; coincident h and the double zero in t^(i) are covered by entireness and continuity of P_h.
6. (3.6), Thm 1': hypotheses q <= 1/2 and 2 + delta - e^delta > 0 are needed (both hold in Thm 1 and at n = 3).
7. s.3 remark (b): (3.6) proves the second-order coefficient with M-2 in place of M (c_0 term bounded in absolute value); the true loss MS/(n(n^2-1)) s matches NOTE3 Prop 2.
8. (3.6) last term uses sum abs(c_i) t_i^2 <= t_*(M-1), immediate from (2.3).
Reviewer sampling (HEURISTIC, floating point): 400,000 torus points; n = 3 outside the 0.1 tube max U/M 0.9989, min abs(I_h(t)) 0.0268; n = 4 whole torus max U/M 0.9919, min abs(I_h(t)) 0.00095. No violation. Novelty not checked.

## 8. What a reviewer should attack first

1. (3.2): the spherical-harmonic identity for conditional expectations and the bound for grad zeta. 2. The bookkeeping of (3.4)-(3.6), especially the c_0 term and the rho terms. 3. (2.2) (majorant) and (2.3). 4. The winding-number lemma in s.4, including the corners of bd D and h_k = 0.
