# fractions above 1/2, n >= 5

## 1. Target
Left over: n >= 5, every R in (pi/2, pi), sign-changing first eigenfunction u. Replace u by -u so that N = {u<0} is the smaller part; p = |N|/|Omega| <= 1/2.

## 2. The small-part estimate (PROVED by hand, given T(R))
**T(R)**, the facts taken from the radial profile on the cap of radius R: b, L, D, y' > 0 on (0,R), KK' > 0; the two-point inequality KK(r)-KK(t)-2y(t)(H(r)-H(t)) >= g(t)^2 (H(r)-H(t))^2 for all r, t; y > g^2 H; the centre and edge limits of round 1. (R) implies the inequalities. g > 0 is not needed: only g^2 occurs, and where g = 0 one has |grad F| = yF, which is the contact case.
Put kap = 2|cot R|, P = |grad u|, Psi(v) = sup_t (2H(t)v - KK(t)) and
  c* = inf over 0<t<R of KK - (H+kap)^2.
Then Psi(v) <= v^2 - 2 kap v - c* for v >= 0 (complete the square in each line).

**Theorem C1.** Let R > pi/2 and T(R) hold. If
  (J)  lambda_D(cap of volume share p|Omega|) * ( m(1-cot^2 R) + c* ) > Lambda = K(L)^2   (left bracket positive),
then int (Lap u)^2 >= Lambda int u^2, strictly if N is not null.
Proof. Glue F = P f(u/P) where u > 0 and F = P where u <= 0. Since f(0) = 1 and f_s is bounded, F is a Lipschitz function of (u, grad u), so F lies in H^1_0 and the lower bound int F^2 Psi(|grad F|/F) >= 0 holds as before (it never used R <= pi/2).
(a) On {u>0} the old identity gives int(|D^2u|^2 + mP^2 - Lambda u^2) >= int F^2 Psi - kap int_G P^2, G the nodal set. Only ONE side pays the flux, because no field W is used on N.
(b) On N, |D^2u|^2 - |grad P|^2 = |zeta|^2 + |S|^2, so by the bound on Psi the integrand minus F^2 Psi is at least |S|^2 + 2 kap P|grad P| + (m + c*)P^2 - Lambda u^2.
(c) div(P grad v) = 2PX + P tr S with v = |u|, so kap int_G P^2 <= int_N (2 kap P|X| + kap sqrt(m) P|S|). The first term cancels against (b); the second is at most |S|^2 + m cot^2(R) P^2.
(d) What is left on N is (m(1-cot^2 R)+c*) int P^2 - Lambda int u^2 >= 0 by Faber-Krahn on N (Levy-Gromov, CITED). Bochner (Ric >= m) finishes. Limit (rewritten after review): for u in C_c^infty use one regular level eps > 0, with v = u-eps on {u > eps} and F = P elsewhere. This gives int (Lap u)^2 - Lambda int u^2 >= a int |grad u^-|^2 - Lambda int (u^-)^2 with a = m(1-cot^2 R)+c*. Every term is continuous in H^2, so it passes to all u in H^2_0. Only THEN apply Faber-Krahn, to u^- of the limit (the volumes |{u_k < 0}| need not converge). QED

Why the edge does not hurt: y - H -> h + kap at the edge, h = lim V/w > 0, so the slack of Psi against v^2 beats the flux by exactly h.

**Lemma C2 (PROVED for every n >= 2, R <= pi/2): c* > 0 when kap = 0.** Let M = D/L + m cot t, so KK = HM and H'/H = D/L. KK' = 2yH' gives M' = (D/L)(2y-M). Also L(M-y) = V - n + Lambda s^2 + n c^2 - 2wc (both exact, c-sym.py). This is positive, because lt > 0 and X = nc - Lambda s/V give V - n - 2wc > w Lambda s/V. So y < M, hence (M/H)'/(M/H) = (2D/L)(y/M - 1) < 0. M/H -> 1 at the edge, so M > H and KK > H^2 inside. The limits are nH'(0) > 0 at the centre and +infinity at the edge (leading term (2h-4cot R)/(R-t), h > 2cot R). Beyond the hemisphere the leading term of KK-(H+kap)^2 is 2h/(R-t) > 0, so for fixed n, c* stays positive for R slightly above pi/2 (continuity).

**Hybrid.** p small: C1. Otherwise Kristaly's two-cap theorem (CITED, unaudited; its a, b are the volumes of the two nodal parts, so p is the same number) needs S(K(L); a, b) < 0.
**Corollary C3 (conditional).** Fix n >= 5. Suppose at the hemisphere, for some p0: (i) m lambda_D(share p0) > K^2, (ii) for every share p in [p0, 1/2] (cap volume p|Omega|), either J(b) >= 0 or S(K; a, b) < 0. (S < 0 alone fails near p = 1/2; if J(b) >= 0 then k(a,b) >= lambda_D(b) >= K. K < lambda_D(L0), part B, rules out an earlier pole.) Suppose also T(R) for R in [pi/2, pi/2+eps). Then the conjecture holds for all fractions in [1/2, 1/2+eps'), given the two-cap theorem. (NOT v_n < 1/2: that needs all larger fractions.) ((i), (ii) and c* > 0 are strict, so they persist.) A bound uniform in n also needs the Gaussian limit included in a box.
