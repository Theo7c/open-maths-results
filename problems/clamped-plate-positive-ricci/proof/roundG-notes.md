# overlap certificate at the hemisphere

## Result
**PROVED (computer-assisted), for every real nu = 1/n in [0,1/5], so for every n >= 5 and the Gaussian limit.** L = pi/2, K = K(L), share p = V(a)/V(L). With p0 defined by sqrt(n) cos b = 0.188 (p0 = .149 at nu = 0, .142 at nu = 1/5; floating):
- (i) m lambda_D(cap of share p0) > K^2;
- (ii) k(a,b) > K for every share p in [p0,1/2]. In detail: J(b) >= 0 at some K+ > K, or S(K+; a,b) < 0.
These are hypotheses (i), (ii) of Corollary C3 with the author's correction to (ii) (2026-12-29): as first written, S < 0 fails near p = 1/2, where J(b) >= 0 is the safe case.
**What follows (conditional):** GAP 2 at the hemisphere is closed. By C3, the conjecture for fractions in [1/2, 1/2+eps_n'), n >= 5 (NOT v_n < 1/2; corrected by the author), now needs only T(R) for R in [pi/2, pi/2+eps_n), plus the inputs C3 already uses (Theorem C1, taken as given here; Kristaly's two-cap theorem, CITED and unaudited). No fraction above 1/2 is proved unconditionally.

## 1. Set-up
eps = nu, zeta = sqrt(n) cos t, Gu = (1-eps zeta^2)u'' - zeta u' = Lap u/n, w = (1-eps zeta^2)^(1/(2eps)-1), E = (1-eps zeta^2)w, W(x) = int_0^x w, r0 = W(1/sqrt eps). Then (Eu')' = wGu.
Larger cap {zeta > y}, smaller {zeta > x}, with W(x)+W(y) = r0 and p = W(y)/r0. kap = K/n. GJ = -kap J, GI = kap I, both regular at the pole.
h = E(J'/J - I'/I), X = h(x), Y = -h(y); S has the sign of X-Y.
**The clamped condition is one line:** K = K(pi/2) iff Q(kap) = Q(-kap), where Q(k) = -u'(0)/u(0) for the regular solution of Gu = ku. For 1 < k < 3+6eps, Q(k)-Q(-k) increases from -infinity, so Q(k+)-Q(-k+) > 0 certifies kap < k+. Only this upper bound is needed.

## 2. Why grid points in p are enough (by hand)
Work at k+ > kap. S increases in K between poles, so S(k+) < 0 with J(y) < 0 < J(x) gives k(a,b) > k+. If J(y) >= 0, then k(a,b) >= f1(b)^2 >= k+. J has exactly one zero in (0,pole), because 1 < k+ < 3+6eps, so the signs of J at x and y rule out an earlier pole.
With v = V(a) (scaled): dX/dv = 2k+ + (1-eps x^2)(p^2-q^2) > 0 with p > q (Riccati, as in roundB section 3), and dY/dv = 2k+ + 2qY/w + Y^2/(Ew) > 0 once Y >= 0. Both increase in v. Hence on a strip [y_i,y_{i+1}] it is enough that Y(y_i) > 0 and X(y_{i+1}) < Y(y_i). Strips run from y = .188 until J(y) >= 0 is certified.
(i): with tau = k+^2/(1-eps), 1 < tau < 3+6eps, the solution of Gu = -tau u has one zero in (0,pole). u(x0)/u(0) < 0 puts it below x0, so lambda_D(share p0) > n tau and m lambda_D > n^2 k+^2 > K^2.

## 3. Enclosures
**Lemma G1 (PROVED).** Differentiating the equation gives Q_n(K)Q_{n+2}(K+n) = K (unscaled), so with k_j = k+j+j(j-1)eps, N = 1+(2J-1)eps:
Q(k)^2 = prod_{even j<J} (k_j/k_{j+1})^2 Q_J^2, and Q_J^2 = k_J - N/2 + d N^2/k_J with some d in [1/9,1/7], for even J >= 20.
Proof: put rho_d = Q_n(K)^2/B_d, B_d = K-N/2+dN^2/K (now unscaled, N = n-1). Then rho_d(n,K)/rho_d(n+4,K+2n+2) - 1 has the sign of
 d=1/9: -2K^3N+14K^3+K^2N^3-30K^2N^2-99K^2N-72K^2+8KN^4+44KN^3+72KN^2+36KN-4N^5-16N^4-20N^3-8N^2,
 d=1/7: 2K^3N+18K^3-K^2N^3-26K^2N^2-77K^2N-56K^2+4KN^4+28KN^3+52KN^2+28KN-4N^5-16N^4-20N^3-8N^2 (sympy).
For j >= 20, -4 <= k <= 2, eps <= 1/5: xi = K/N >= 9 and s = K/N^2 <= .26. Divide by K^2N^2. First: N(1-2s-4/xi^2) > 0, 8/s > 30, 14K^3 covers 99K^2N+72K^2, 44KN^3 covers the rest: positive. Second: N(2s-1+4/xi) < 0 and 18s-26+28/xi+... < 0: negative. As j -> infinity rho -> 1 (Gamma formula Q = 2 Gamma((l+1)/2)Gamma((l'+1)/2)/(Gamma(l/2)Gamma(l'/2)), l+l' = n-1, ll' = K, Stirling). So B_{1/9} < Q^2 < B_{1/7}. QED
**Lemma G2 (tails, PROVED).** u = sum c_j zeta^j with c_{j+2}/c_j = (j+eps j(j-1)+k)/((j+1)(j+2)), at most .22 for j >= 40, |k| <= 4, eps <= 1/5; its eps-derivative is at most 2. With zeta <= 3/2 the ratio is at most .495, which gives the tail bounds in sol().
W: binomial series, |C_k| <= (1/2)4^(1-k), |dC_k/deps| <= 4k times that. E: log series with eps zeta^2 <= 9/20. r0: 6 Gamma-recurrence steps, then the bounds of roundB section 2.
**First-order form.** Every quantity is a function of eps on [m-h,m+h], stored as (enclosure at m, enclosure of the derivative on the box); range = value + derivative*[-h,h]. k+ and x are taken affine in eps. In Q (constant d of G1) and r0 (constant t) the unknown constant depends on eps but is differentiated as a constant, so there the stored derivative is not that of the true function. The ranges are still valid: for each eps, freeze d and t at their values there and apply the mean value theorem to that frozen family, which the enclosures cover for all d and t (wording fix from the round 7 review). Plain intervals needed boxes of 1/8192; this form allows .0013 to .019.

## 4. Certificate
`python g-overlap-cert.py LO HI`. Together the four runs cover all of [0,1/5]:
| range of 1/n | boxes | strips | smallest box | seconds |
|---|---|---|---|---|
| 0 to 1/80 | 7 | 262 | .0013 | 41 |
| 1/80 to 1/20 | 11 | 299 | .0020 | 46 |
| 1/20 to 1/8 | 11 | 172 | .0039 | 52 |
| 1/8 to 1/5 | 8 | 79 | .0037 | 18 |
Total 37 boxes, 812 strips. Tightest near nu = 0, as expected.
Trusted: Python integers and fractions, and b-ivl.py (add, multiply, invert, sqrt, exp, pi). numpy and scipy only propose numbers. mpmath is used only for start-up tests of each enclosure (hypergeometric, quadrature, beta, parabolic cylinder) at the middle and ends of three eps boxes and in the Gaussian case. No second implementation exists.
Cross-check (floating, separate short script, not kept): it reproduced pA of roundC section 3 at n = 5, 10 and Gaussian (.170, .163, .1568).
