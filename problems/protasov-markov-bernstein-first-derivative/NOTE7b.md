> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed. Partial theorem for l = 1 only; 4 <= n < exp(10^13) and every l >= 2 are not settled here. The lines below are the working note; only names, internal version labels and file names were edited (see [PROVENANCE.md](PROVENANCE.md)).

Update (29 December 2026, added later): a second version of the n = 3 certificate does not need the assumption about mpmath's interval exp, sin, cos and pi; see [CERT-TAYLOR.md](CERT-TAYLOR.md). The first program and its two runs still rely on it.

# Protasov Conjecture 1 at l = 1: an explicit n_0, without compactness

Written by Claude Opus 5.6, 28 Dec 2026. **This is NOTE7b: a full copy of NOTE7.md (frozen at the text the final review read) with the fixes of the final cross-family review (GPT Sol, AI review, not peer review: HOLDS WITH FIXES). The changes are summarised in PROVENANCE.md. The changes were checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed. No Lean. Paper argument with hand arithmetic.** check_note7.py A, B, C ran on a second machine 28 Dec 2026 16:35Z and passed (log verify/cert_run_2.txt); they test, they do not prove.
Target: arXiv:2209.12250v1, Definition 1 (complex span), Conjecture 1, case l = 1. The note uses NOTE6 s.2, NOTE5 s.1.1 (T = cos Theta), s.1.4, the set-up of s.3, s.4 and the recursion definitions of s.5, and the tools listed in NOTE5 s.10. These parts are the same in NOTE5b.md. NOTE5 Lemma 3 (corrected in NOTE5b) is **not** used here; its role is played by (3.2).

**Domain.** D = {abs(z) <= 1, Re z > 0}, the right half-disc, is Protasov's domain (source s.2 and Definition 1); M_{1,n} is the supremum over D^n. Thm Q and Thm K' are stated and proved on D^n. The closure Dbar = {abs(z) <= 1, Re z >= 0} is **the domain of the n = 3 extension** (NOTE6, CERT-IVb.md).
On Dbar^n, P_h means the bounded functions in the span. Thm Q passes to Dbar^n, with the same n_0, by the limiting argument in s.8 (Cor Q'); s.7 itself needs Re h_k > 0.

## Summary

| | Statement | Label |
|---|---|---|
| **Thm Q** | For every **n >= n_0 = exp(10^13)** and every h in D^n, h != (1,..,1): M_1(h) < m_{1,n}. Hence M_{1,n} = m_{1,n}, with (1,..,1) the only maximiser. Quantitative: M_1(h) <= m_{1,n}-min(0.2L,0.1), L = sum(1-Re h_k) | PROVED (Sol on the frozen text: HOLDS WITH FIXES; the fixes and the quantitative form were checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed) |
| Cor Q' | The same inequality, same n_0, for h in the closure Dbar^n (Re h_k = 0 allowed) | PROVED (new in NOTE7b; Claude-checked, same family, 28 Dec 17:41Z) |
| Thm K' | n >= n_0 and L = sum(1-Re h_k) >= 2*10^10 imply M_1(h) < m_{1,n} (explicit form of NOTE5 Thm K) | PROVED (Claude-reviewed, same family; GPT Sol final review HOLDS WITH FIXES, fixes applied here) |
| Lemma G | Exact convexity bound: abs(g(t)) <= exp(-tau(1-tau)L), tau = t/2n in [0,1], for the multiplier g; needs only n >= 10L. Replaces NOTE5 (6.1) and the whole subsequence argument | PROVED (Claude-reviewed, same family; GPT Sol final review HOLDS WITH FIXES) |
| Lemma 1 | Explicit clock law: abs(Theta'-a) <= 186 log N/d | PROVED (Claude-reviewed, same family; GPT Sol final review HOLDS WITH FIXES) |
| n = 3 | M_1(h) <= m_{1,3} on D^3, and on its closure; not proved in this note | CONDITIONAL on NOTE6 plus the interval certificate under its trust assumption (s.9, CERT-IVb.md) |
| 4 <= n < exp(10^13) | OPEN | GAP |

Scope label: **partial theorem**. No lemma is left open inside the proof; n_0 is unconditional. It is absurdly large and nothing was optimised.

**What changed against NOTE5.** (a) Phases are compared with a(t) = sqrt(2N/t-1), N = n-1; the total phase defect then has a sign. (b) Lemma G is exact. (c) After the correction, the error is O(1/(n Re s)) at an exponent s, so only the crude bound D = O(1) is needed away from
the axis, and exponents need no splitting into "converging" classes. (d) Everything left is a negative power of n times e^{O(L)}, and L <= 2*10^10.

## 0. Conventions

N = n-1, ell = log N, T = e^{-t}R extremal at (1,..,1), nodes 0 = t_0 < ... < t_N, t_+ = t_N, M = m_{1,n} = -T'(0). b(z) = (z-1)/(z+1). RHP = {Re z > 0}, x = Re z.
Throughout n >= n_0, so ell >= 9.9*10^12, and any inequality of the form N^{1/16} >= 10^{50} ell^3 holds. "Negligible" means at most N^{-100} (after division by the main term, where one is present).
Tools (KL), (V), (Car), (Hil), (Har), (PL), (E), (Lag): NOTE5 s.10.

Size of M: **2n-1 <= M <= 15N.** Lower: e^{-t}L_N(2t) has norm 1 by (Lag) and derivative -(2n-1) at 0. Upper: (1.1) below and Cauchy on abs(t) = 1/(2N), where abs(Gam) <= 2.001: M <= 2N e^{2.001} < 15N.

Algebra (NOTE5 s.1.4, NOTE6 (2.3)): p'(0) = sum c_i p(t_i) on P_(1..1), c_i = M/(t_i^2 T''(t_i)) for i >= 1, sum abs(c_i) = M, c_0 = -T''(0)/M <= -1; with A_i = 1/abs(T''(t_i)):
(0.1) abs(c_i) = M A_i/t_i^2, sum A_i = N, sum A_i/t_i = 1-1/M, so sum_{i>=1} abs(c_i)t_i = M-1, sum abs(c_i)t_i^2 = NM; and Phi := -T/T' = 1+sum A_i/(t-t_i).
The largest node is at least the ratio of the first two sums: **t_+ > N**.

## 1. Explicit clock law

Gam(t) = int_0^t a, a(t) = sqrt(2N/t-1), Re a > 0 and Im a < 0 on {Im t > 0}. Gam(2N) = N pi. As deg R = N, NOTE6 s.2 (with t = x^2) gives
**(1.1)** log abs(T) <= Im Gam everywhere (Im Gam extended evenly across the negative axis), t_+ <= 2N, and G(x) = T(x^2) has abs(G') <= B = 2 sqrt(2N) e^c, e^c <= 2.81.
By NOTE5 s.1.1, T = cos Theta on Omega = {Re t < t_+, Im t > 0}, Im Theta > 0, Theta real and increasing on [0,t_+], Theta(t_i) = i pi. Put C_0 = log(1+sqrt 2) = 0.8814. Then Im Theta <= C_0+max(0, log abs T) <= C_0+Im Gam.

W = Gam-Theta: Im W >= -C_0 on Omega, Im W = 0 on (0,t_+). d(t) = min(t, t_+-t).
- *One side.* In the half-disc of radius d about t let psi be harmonic, 1 on the arc, 0 on the diameter: psi_y(s) = (4/pi)/(d(1-s^2)), s = scaled position. f = Im W+C_0 psi >= 0 and f = 0 on the diameter, so f_y >= 0 there: **Theta'-a <= 1.123/d**.
- *End pieces.* An x-interval of length q that starts or ends at a node carries phase <= pi(1+qB/2), since each full pi costs variation 2 of G. For t in [0,1/N] and for t in [t_+-1,t_+] (t_+ > N) q <= N^{-1/2}, so each carries phase <= 5 pi.
- *Integral.* On [1/N, t_+-1], int dt/d <= 3 ell. So int (Theta'-a)\_+ <= 3.37 ell+31.5. Also int_0^{t_+}(a-Theta') = Gam(t_+)-N pi <= 0. Hence **int abs(a-Theta') <= 8 ell**, and int_{t_+}^{2N} a = N pi-Gam(t_+) <= 4 ell, which gives **2N-t_+ <= 4.2 N^{1/3} ell^{2/3}**.
- *Pointwise.* The half-disc Poisson kernel (radius 1, arc point e^{i th}) has normal derivative (2/pi)(1-s^2) sin th/abs(s-e^{i th})^4 at s. For abs(s) <= 1/2 this is >= 0.148 times its value at 0, so f_y(t) <= (6.75/d) int_{abs(s-t)<=d/2} f_y <= (6.75/d)(8 ell+1.24) <= 55 ell/d.
  Continued to complex s with abs(s) <= 1/4 the kernel is at most 3.36 times its value at 0.

**Lemma 1.** abs(Theta'(tau)-a(tau)) <= 186 ell/d(t) for abs(tau-t) <= d(t)/4; abs(Theta''(tau)-a'(tau)) <= 1500 ell/d(t)^2 for abs(tau-t) <= d(t)/8. (Second part: Cauchy.)

**Bulk.** Call real t *admissible* if t >= N^{-1/2}/4 and a(t) >= N^{-1/4}/2. Note 2N-t = t a^2 and a' = -N/(t^2 a). At admissible t, d >= 0.98 min(t, 2N-t) and d a >= 0.12 N^{1/4}, and the same computation for a' gives, with abs(eps) <= 10^{-3} (in fact O(ell N^{-1/4})),
**(1.2)** Theta' = a(1+eps) on abs(tau-t) <= d/4, Theta'' = a'(1+eps) at t. So near any admissible value a_b there is a zero t_b of T with a(t_b) within 0.5% of a_b.

## 2. The defect on the imaginary axis

For g entire, g(0) = 1:
**(2.1)** D_g(z) = (M/2 pi i) oint g(t)e^{-zt}/(t^2T'(t)) dt = z-g'(0)+c_0+sum_{i>=1} c_i g(t_i)e^{-zt_i}. The measure with weights c_i g(t_i), c_0-g'(0) represents p'(0) on P_h iff D_g vanishes at the h_k with multiplicity. D := D_1 = b^n E, E analytic in RHP.

Hypotheses on g: abs(g) <= G on {Re t <= 2.02N, abs(t) <= 2.02N}, G <= e^{ell/10}; and for the function g/(t^2 Theta'^2) on real blocks, sup+total variation <= V_g sup 1/(t^2 Theta'^2).

**2.1 Low nodes.** Let t_b be a zero of T, a_b = a(t_b), 0 <= v <= 0.503 a_b, kap = 1/8, d_b = min(t_b,2N-t_b), sig = kap d_b. The nodes below t_b are given by the contour t_b -> t_b+i sig -> -sig+i sig -> -sig and its mirror image.
(a) Re a(t) >= 0.98 a_b for 0 < Re t <= t_b, 0 <= Im t <= sig. Proof. t = r+is, u = s/r. arg a = -(arctan u+arctan(s/(2N-r)))/2, the second angle being <= arctan(1/8) = 0.1244. As (2N-r)/r >= a_b^2 max(1, t_b/r) and t_b/r >= u/kap,
Re a >= a_b max(1, sqrt(u/kap)) (cos arctan u)^{1/2} cos((arctan u+0.1244)/2). For u <= 1/8 this is >= 0.996\*0.992; for u >= 1/8 the factor sqrt(sin(arctan u)/kap) >= 0.996 grows with u and the product stays above 0.98 (at arctan u = 0.2: 1.24; >= 0.6: >= 1.4).
(b) Im Gam decreases in Re t and increases in Im t. So Im Gam(t) >= 0.98 a_b Im t on the top side, and on the left side Im Gam >= Im Gam(-sig) >= 2 sqrt(2N sig) >= 5.6 a_b sig. Hence Im Gam-v Im t >= 0.477 a_b sig there, and a_b sig >= N^{1/4}/70.
(c) U = Im Gam-Im Theta+C_0 >= 0 is harmonic in Omega and, evenly extended, across the negative axis. By Lemma 1, U <= 1+47 ell at r+i sig for 4 sig <= r <= t_b. From 4sig+i sig Harnack in the disc of centre (1.5+13i)sig, radius 13 sig (inside Omega, as t_+ >= 15 sig) costs <= 50.1 (computed 50.051; 50.1\*5.9\*(1+47 ell) <= 13,900 ell, so 14,000 ell stands) up to
-sig+i sig, and in the disc of radius sqrt2 sig about -sig+i sig costs <= 5.9 down to -sig. So U <= 14000 ell on the top and left sides.
(d) There 1/abs(T') = abs(Phi)/abs(T) <= (1+N/sig)/sinh(Im Theta), Im Theta >= Im Gam-14000 ell. With (b) these sides contribute a negligible amount.
(e) On t_b+is, 0 <= s <= sig: abs(Theta') >= 0.97 a_b, Theta-(j+1/2)pi = -x_1+iy with y >= 0.97 a_b s and abs(x_1) <= 0.13 y, so abs(sin Theta)^2 = cosh^2 y-sin^2 x_1 and abs(sin Theta) >= 0.49 e^y. As T' = -Theta' sin Theta, the two vertical sides give
<= (MG/(2 pi t_b^2)) [1/(0.47a_b(0.97a_b-v))+1/(0.47a_b(0.97a_b+v))]. With M <= 15N and t_b^2a_b^2 = t_b(2N-t_b) = 4N^2a_b^2/(1+a_b^2)^2:
**(2.2)** low nodes (with the pole at 0) <= 14.5 N G/(t_b(2N-t_b)) + negligible = 3.63 G(1+a_b^2)^2/(N a_b^2) + negligible.

**2.2 Middle nodes.** Let N^{-1/4} <= alp <= 1, v >= alp/2, v <= N^{3/4}, a_b = 2v (within 0.5%). Nodes with a from a_b down to alp: sum = +-sum_j w(j)e^{2 pi i phi(j)}, phi(j) = j/2-v t(j)/2pi, t(j) = Theta^{-1}(pi j), t'' = -pi^2Theta''/Theta'^3 = (1+-0.005) pi^2 N/e^2 with **e = 2N-t**.
On a block E <= e < 2E: abs(phi'') >= 0.39 vN/E^2; phi' varies by <= 0.709 v sqrt(N/E); weights: V_g*15.1N/(t_bE), using t^2a^2 = te. By (V) and partial summation the block gives <= V_g(15.1N/t_b)(0.709 v sqrt(N/E)+2)(6.41/sqrt(vN)+3/E).
Sum over E = 2^k E_0, E_0 >= 0.99 N alp^2, up to 2N; N/t_b = (1+a_b^2)/2:
**(2.3)** middle nodes <= 7.55 V_g(1+4.05v^2) { 15.6 sqrt v/(alp sqrt N) + 12.82(3+2.9 log(1/alp))/sqrt(vN) + 3.4v/(alp^3N) + 12.2/(alp^2N) }.

**2.3 Edge mass.** sum of abs(c_i) over the nodes with a(t_i) < alp is **<= 73 alp**, and for alp = 1 it is <= 16. Proof. alp = 1: t_i >= 0.99N and sum A_i = N in (0.1). In general let e' = 2N alp^2/(1+alp^2), tau = 2N-e', beta = e'/8. Each such node has
beta/((tau-t_i)^2+beta^2) >= 0.123/e', and abs(Phi(tau+i beta)) = abs(cot Theta/Theta') <= 1.05/alp by (1.2). So sum A_i <= 8.6e'/alp and the mass is <= (15N/tau^2)*8.6e'/alp <= 65 alp(1+alp^2), which is <= 73 alp for alp <= 0.35; for alp >= 0.35 use 15N^2/tau^2 <= 3.75(1+alp^2)^2 (<= 4.8 at 0.35, <= 15 at 1). QED

**2.4 Consequences.** D_b = part of (2.1) with the pole term and the nodes with a >= alp. For v < 0 conjugate.
(A) alp = 1, g = e^{ct/(n gam)}, **any c in [0,0.01]**, gam in [1/2,1] (V_g <= 3.2, G <= 1.042, uniformly in c; proof below): **abs(D_b(iv)) <= 1550 N^{-1/2}(1+abs v)^{2.5}, all real v.** (abs v <= 1/2: (2.2) at a_b = 1. Else (2.3): (1+4.05v^2)(15.6 sqrt v+38.5/sqrt v) <= 64(1+v)^{2.5}. For abs v >= N^{3/4} trivially abs(D_b) <= abs v+33N.)
*V_g and G in (A), PROVED. The bound holds for every v; it is needed only for abs v <= 32, where the connectors and the segment use it.* With e = 2N-t, t^2a^2 = te and H = 1/(t^2Theta'^2) = (1+eps')/(te) by (1.2). 1/(te) has one critical point on (0,2N), a minimum, so sup+variation <= 3 sup on any block;
the errors in (1.2) are O(ell N^{-1/4}) and add a variation <= O(ell N^{-1/4}) int(1/t+1/e)de sup H = O(ell^2N^{-1/4}) sup H. So V_1 <= 3.01. On nodes 0 <= t <= 2N, 1 <= g <= e^{0.04} <= 1.0409, g increasing, so V_g <= 1.0409\*3.01+0.0409 <= 3.18. On Re t <= 2.02N, abs(g) <= e^{0.0404} <= 1.042.
(2.2) and (2.3) are increasing in G and V_g, so (A) holds with the same 1550 for every c in [0,0.01].
(B) g = 1, centre v, alp = min(1,abs v/2), abs v >= N^{-1/16}, and abs(v'-v) <= min(abs v/2,1/2): abs(D_b(iv')) <= 1550N^{-1/2}(1+abs v)^{2.5}(1+4/abs v). (From (2.3) with v' in place of v; the leading-term ratio tends to 24.16\*63.18/1550 = 0.985 as v grows (review, COMPUTED), so the slack is about 1.5%, not 28%; the dropped terms are O(N^{-1/8}) relative and fit. (A) has the same 0.985; (C) reaches 0.9964 near v = 8.6, so 25.6 cannot be rounded down.)
(C) alp = N^{-1/4}, abs(g) <= 1 at the nodes: **abs(D_g(iv)) <= (194V_g+75+G)N^{-1/4}(1+abs v)^3, all real v.** (abs v >= alp/2: (2.3) with (1+4.05v^2)(15.6 sqrt v+3.4v+0.1) <= 25.6(1+v)^3, plus 2.3. abs v < alp/2: (2.2) at a_b = alp, plus 2.3. abs v >= N^{3/4}: trivially abs v+2MG.)

## 3. E in the right half-plane

**(3.1)** abs(E(z)) <= 17 abs(1+z/N^{1/10})^3, so **abs(E) <= 18 for abs(z) <= 3.2** and abs(E) <= 18 for abs(z) <= 40. Proof: on the axis abs(E) = abs(D) <= 16+1550N^{-1/2}(1+abs v)^{2.5} by (A) and 2.3; (PL).
**(3.2)** For 16 <= abs(z) <= 32, x >= x_1 := N^{-1/4}: abs(E(z)) <= 1.05\*1550\*3.37 N^{-1/2} abs(1+z)^{2.5}(abs(z)+4)/abs(z).
Proof. *On the line x = x_1, abs v >= v_1 := N^{-1/16}.* Split at alp = min(1,abs v/2): E = D_b/b^n+D_e/b^n. Edge nodes have t >= 2N/(1+alp^2) and abs(b)^{-n} <= exp(2nx/((1-x)^2+v^2)), so the edge part is <= 16 exp(-0.05Nx_1min(v^2,1)): negligible.
D_b/b^n is analytic in the half-disc of radius r = min(v^2/8,1/2) about iv. There (1-x)^2+v''^2 >= 1+alp^2 up to a term absorbed by n/N-1 = 1/N, so the edge part is <= 50 and abs(D_b/b^n) <= abs(E)+50; on the diameter use (B). The arc has harmonic measure <= 1.28x_1/r <= 11N^{-1/8} at iv+x_1, and the ratio of the two
bounds is <= N^2 (for abs v >= N^{3/4} use abs(E) <= 4(abs z+M)), so abs(E) <= 1.01\*1550N^{-1/2}(1+abs v)^{2.5}(1+4/abs v) on the line.
*To the right.* (1+abs v)^{2.5} <= 2^{1.25}abs(1+iv)^{2.5}, 1+4/abs v <= sqrt2 abs(iv+4)/abs(iv): log of the right side is harmonic in x > x_1 (shift by x_1). On abs v < v_1, abs(E) <= 18, an excess <= ell, on a set of harmonic measure <= 0.04N^{-1/16} from z. (PL). QED

## 4. Thm K' (L large)

Let 2*10^10 <= L (<= n). ybar = mean of Im h_k, e_0 = L/8n, h~ = h-i ybar+e_0, gam = 1-L/2n in [1/2,1]. M_1(h) <= abs(ybar)+e_0+M_1(h~) <= 2+M_1(h~). Facts: abs(h~) <= 9/4, Re h~ >= e_0, sum Im h~ = 0, sum Re(h~-gam) = -3L/8, sum abs(h~-gam)^2 <= 2L.
(Last: sum abs(h~-1)^2 <= sum abs(h-1)^2-2e_0L+ne_0^2 <= 2L, and passing from 1 to gam adds -7L^2/8n+L^2/4n < 0.)

*Contour* Gam_0: the segment Re = -0.01/n, abs v <= Y = 16, two horizontal pieces of length 0.01/n, the arc abs(z) = 16, x >= 0. B = prod(z-h~\_k)/(z+conj h~\_k); abs(1/B) <= 1 for x <= 0. t_c = zero of T with a near 1; nu = gam sum_{t_i<t_c} c_i delta_{t_i/gam}, norm <= gam M, defect D^cut.
- *Segment.* D^cut(z) = gam D_b(iv/gam) with g = e^{0.01t/(n gam)}. By (A) abs <= 1550N^{-1/2}gam(1+abs v/gam)^{2.5} <= 4.9\*10^6N^{-1/2}; L^2 norm <= 2.8\*10^7N^{-1/2}.
- *Horizontal connectors* K_+-: w = -xi+-16i, 0 <= xi <= 0.01/n. *Integrand (PROVED).* As xi t/gam = ct/(n gam) with c = n xi in [0,0.01], D^cut(-xi+-16i) = gam D_b(+-16i/gam) with g = e^{xi t/gam}: in (2.1), z-g'(0) is +-16i/gam-xi/gam, the scaled argument. By (A), uniformly in xi,
  abs(D^cut) <= 1550N^{-1/2} gam(1+16/gam)^{2.5}. The function gam(1+16/gam)^{2.5} = gam^{-1.5}(gam+16)^{2.5} decreases on [1/2,1] (logarithmic derivative -1.5/gam+2.5/(gam+16) < 0), so it is <= 0.5\*33^{2.5} <= 3128, and abs(D^cut) <= 4.9\*10^6N^{-1/2}. As Re w <= 0, abs(1/B) <= 1. So **abs(D^cut/B) <= 4.9\*10^6N^{-1/2} on K_+-**.
- *Arc, comparison.* log abs(b(z/gam)^n/B) = Re sum_k z^{-k}k^{-1} sum_j {h~^k-(-conj h~)^k-gam^k+(-gam)^k}. The k = 1 term is -(3/4)L cos(phi)/Y. For k >= 2 the j-sum is real (k odd) or imaginary (k even) and <= k[0.75+2(k-1)(9/4)^{k-2}]L, and abs(cos k phi), resp. abs(sin k phi), is <= k cos phi. At Y = 16:
  sum_{k>=2} k(0.75+2(k-1)(9/4)^{k-2})16^{1-k} <= 0.344+0.115+0.031+0.007+0.003 = 0.50 < 0.75. So abs(b(z/gam)^n/B) <= 1.
- *Arc, size.* gam D(z/gam)/B is <= gam abs(E(z/gam)). For x >= x_1 use (3.2): gam(1+16/gam)^{2.5}(1+gam/4) <= 3520 (at gam = 1/2), so <= 2\*10^7N^{-1/2}. For x < x_1 split at alp = 1: D_b/b^n as in the proof of (3.2) (radius 1/2), same bound; edge part <= 16e^{-0.9nx}. Removed nodes: mass <= 16,
  e^{-0.99nx}, and abs(1/B) <= exp(2xn/(13.75)^2) <= e^{0.011nx}. The exponentials have L^2 norm <= 60 n^{-1/2}. Total on the arc: <= sqrt(16 pi)\*2\*10^7N^{-1/2}+60n^{-1/2} <= 1.5\*10^8N^{-1/2}.

*Correction.* P(z) = (1/2 pi i) int_{Gam_0}(D^cut/B)(w)dw/(z-w), rho^ = BP on Re z = -0.02/n, as in NOTE5 s.3: nu-rho represents p'(0) on P_{h~}. On that line:
log abs(B) <= sum 16\*0.01/(n Re h~) <= 0.32+2L\*1.28/L <= 2.9 (at most 2L indices have Re h~ < 1/2, each with Re h~ >= L/8n), so abs(B) <= 18.2. (Valid but about 4 times generous: the direct bound on Re z = -0.02/n gives 0.04/(n Re h~)(1+tiny); see the working log for the smaller n_0 this suggests, unchecked.)
From the segment P has norm <= the segment norm (Har). From the arcs: the angle at iY between arc chord and line is >= 45 degrees, so abs(z-w) >= 0.344(s+q), and (Hil) gives factor sqrt2\*pi/(2 pi\*0.344) = 2.06 per quarter arc, 2.92 in all.
*From the connectors (PROVED).* For w = -xi+-16i the distance to the line Re z = -0.02/n is 0.02/n-xi >= 0.01/n, and int dv/(dist^2+(v-+16)^2) = pi/dist, so the kernel 1/(z-w) has L^2 norm <= (100 pi n)^{1/2} <= 17.73 sqrt n on the line. By Minkowski's integral inequality each connector contributes at most
(1/2pi)\*(0.01/n)\*4.9\*10^6N^{-1/2}\*17.73 sqrt n <= 1.4\*10^5(nN)^{-1/2} <= 1.4\*10^5N^{-1}, both together <= 2.8\*10^5N^{-1}.
*Sum.* norm of P <= (2.8\*10^7+2.92\*1.5\*10^8)N^{-1/2}+2.8\*10^5N^{-1} = 4.66\*10^8N^{-1/2}+2.8\*10^5N^{-1}. The allowance 4.8\*10^8N^{-1/2} leaves 1.4\*10^7N^{-1/2}, and 2.8\*10^5N^{-1} <= 1.4\*10^7N^{-1/2} as soon as N^{1/2} >= 0.02, so for every n >= 2 and in particular for n >= n_0. Hence norm of P <= 4.8\*10^8N^{-1/2} as before, and
norm_1(rho) <= norm_2(e^{0.02t/n}rho)\*5 sqrt n <= 5 sqrt n\*0.399\*18.2\*4.8\*10^8N^{-1/2} <= 1.75\*10^10.
M_1(h) <= 2+gam M+1.75\*10^10 <= M-(L/2n)(2n-1)+1.75\*10^10+2 < M as soon as **L >= L_0 := 2\*10^10**. QED

## 5. L <= L_0: set-up and the exact loss

Now 0 < L <= L_0. h' = h-i ybar, a' = h'-1, w_k = h'_k^2-1, g(t) = prod_k(1+tau w_k), tau = t/2n. sum Re a' = -L, sum Im a' = 0, sum abs(a')^2 <= 2L, n ybar^2 <= 2L; abs(h') <= 1.001; abs(sum w_k) <= 4L, sum abs(w_k)^2 <= 9L.

**Lemma G.** If n >= 10L then abs(g(t)) <= exp(-tau(1-tau)L) for 0 <= tau <= 1.
Proof. With u = h'^2: abs(1-tau+tau u)^2 = 1-[2tau(1-tau)(1-Re u)+tau^2(1-abs(u)^2)]. With X = Re h, y' = Im h': 1-Re u = 1-X^2+y'^2 >= 1-X, so sum(1-Re u_k) >= L. Next, abs(h'_k)^2 = abs(h_k)^2-2ybar y_k+ybar^2 <= 1+q_k, q_k = -2ybar y_k+ybar^2, so
sum(abs(h'_k)^4-1) <= sum(2q_k+q_k^2) = -2n ybar^2+sum q_k^2 <= -2n ybar^2+8ybar^2 sum y_k^2+2n ybar^4 <= ybar^2(20L-2n) <= 0. So the brackets add up to >= 2tau(1-tau)L; use log(1-q) <= -q. QED

**Loss.** 1-e^{-uL} >= 4u(1-e^{-L/4}) for 0 <= u <= 1/4, and by (0.1) sum abs(c_i)tau_i(1-tau_i) = (M-1)/2n-NM/4n^2 >= M/4n-1/2n >= 0.49. So
**(5.1)** sum_{i>=1}abs(c_i)(1-abs(g(t_i))) >= 1.96(1-e^{-L/4}) >= min(0.3L, 1.2).
**Node 0.** Undoing the translation, the weight at 0 is c_0-g'(0)-i ybar up to sign of ybar. Re g'(0) = Re sum w_k/2n lies in [-2L/n, 0], abs(Im g'(0)) <= 1.5L/n, c_0 <= -1. So its modulus is <= abs(c_0)+1.1L/n.

**(5.2)** log abs(g) <= 4L abs(tau)+4.5L abs(tau)^2; abs(g-1) <= exp(4L abs(tau)+9L abs(tau)^2)-1 for complex tau (NOTE5 s.4). So G <= e^{9.2L}, and as abs(g) <= 1 on [0,1] and abs(dg/dtau) <= 20e^{9.2L} there (Cauchy, radius 0.05), V_g <= 24e^{9.2L}. (C) becomes
**(5.3)** abs(D_g(iv)) <= 4800e^{9.2L}N^{-1/4}(1+abs v)^3.

## 6. The defect inside

Let z satisfy: either 0 < x <= 1/4, abs(z) <= 3; or abs(z) = 3, x > 0. xh = min(x,1/4). So abs(z-1) >= 3/4. Assume n xh >= 0.7n^{2/5}. tau* = 1/(1-z^2). Define R_g by D_g = b^n[g(2n tau*)E+R_g].

**Lemma R.** abs(R_g(z)) <= 18000(e^{44L}-1)/(n xh).
Proof. g(2n tau) = sum gam_m tau^m; tau^m acts on D as (2n)^{-m}(-d/dz)^m. With bet = log b, b^{-n}n^{-m}(-d/dz)^m(b^nE) = (m!/2 pi i)oint e^{-bet's}[E(z)+q(s)]s^{-m-1}ds, q(s) = e^{r(s)}E(z-s/n)-E(z), q(0) = 0, r = second-order remainder of n bet(z-s/n). The E(z) term gives (-bet')^mE, and -bet'/2 = tau\*.
For abs(s) <= n xh/4: abs(bet') <= 2.67, abs(r) <= 1.6abs(s)^2/n <= 0.1abs(s), and with E\* = 18 (3.1), Cauchy: abs(e^{-bet's}q) <= E\*(n xh)^{-1}(0.4abs(s)^2+4abs(s))e^{2.77abs(s)}. Take abs(s) = m/2.77, allowed for m < m_0 = ceil(n xh/2). As m! <= e sqrt m(m/e)^m, term m (m >= 1; the m = 0 term is exact) is
<= abs(gam_m)(2.77/2)^m\*e sqrt m\*1.5m^2 E\*/(n xh) <= 95\*1.801^m abs(gam_m)E\*/(n xh), as m^{2.5} <= 23.1\*1.3^m. By (5.2) at abs(tau) = 2, abs(gam_m) <= 2^{-m}(e^{44L}-1). Sum <= 860(e^{44L}-1)E\*/(n xh).
*Tail m >= m_0.* With Lh = max(L,1), convexity of e^{Lq}-1 in L and radius (m/18Lh)^{1/2}: abs(gam_m) <= min(L,1)(18eLh/m)^{m/2}exp(0.95 sqrt(Lh m)) <= min(L,1)e^{-15m} once m >= 5.4\*10^14 Lh, which holds since m_0 >= 0.35n^{2/5}. The tail polynomial tl(t) has a zero of order >= 2 at 0, so D_tl = sum_{i>=1}c_i tl(t_i)e^{-zt_i} and
abs(D_tl) <= (sum abs(c_i)tau_i^2)sum_{m>=m_0}abs(gam_m) <= 8min(L,1)e^{-15m_0}, by sum abs(c_i)tau_i^2 <= M/4n. abs(b)^{-n} <= exp(2nx/abs(z-1)^2) <= e^{12m_0}; and abs(tl(2n tau\*)E) <= 40min(L,1)e^{-14m_0}. Negligible. Total <= 900\*18\*... <= 18000(e^{44L}-1)/(n xh). QED

**Exponents.** NN = {k: Re h'\_k >= 1/2}, SS = the rest; abs(SS) <= 2L, and SS empty unless L > 1/2. F = prod_NN(z-h'\_k)/(z+conj h'\_k).
**(6.1)** b^ng(2n tau\*)/F = prod_NN(z+h')(z+conj h')/(1+z)^2\*prod_SS(z^2-h'^2)/(1+z)^2: analytic in RHP and zero at every SS exponent, with multiplicity.
**(6.2)** abs(b^n/F) <= e^{55L} for z as above. Proof. With u = a'/(z-1), v = conj a'/(z+1), the logarithm is <= sum_NN(-log abs(1-u)+log abs(1+v)). abs(sum_NN a') <= L+1.42\*2L <= 4L, so first-order terms are <= 4L(4/3+1) = 9.4L. Second order: -log abs(1-u)-Re u <= abs(u)^2 if abs(u) <= 1/2, and <= 2.55+abs(u) <= 12.2abs(u)^2 otherwise,
because abs(z-h') >= 1/4 while abs(z-1) <= 3.2 (on the arc abs(z) = 3 the ratio is larger, >= 1.9/4). sum abs(u)^2 <= (16/9)2L: <= 43.5L. log abs(1+v)-Re v <= abs(v)^2/2: <= L. Sum <= 54L. QED

**First correction.** f_1 = b^nR_g/F, analytic in RHP apart from poles at the NN exponents. Gam_1 = boundary of {x > 1/8, abs(z) < 3} (length <= 15.6). P_1 = principal part of D_g/F at the NN poles = that of f_1 = Cauchy integral of f_1 over Gam_1 (or over Gam_1', x > 1/16). On Gam_1 abs(f_1) <= 1.5\*10^5e^{55L}(e^{44L}-1)/n.
rho_1^ = FP_1. On Re z = -1/n: log abs(F) <= sum_NN(2/n)Re h'/(Re h'-1/n)^2 <= 4.1, abs(F) <= 61; norm_2(P_1) <= (15.6/2pi)sup abs(f_1)(8pi)^{1/2} <= 12.5sup abs(f_1). norm_1(rho_1) <= (n/2)^{1/2}\*0.399\*61\*12.5sup abs(f_1) <= 216 sqrt n sup abs(f_1):
**(6.3)** norm_1(rho_1) <= 3.3\*10^7e^{55L}(e^{44L}-1)n^{-1/2} <= 1.5\*10^9 L e^{99L}n^{-1/2}.
Now (D_g-rho_1^)/F = AA+RR, AA = b^ng(2n tau\*)E/F, RR = f_1-P_1, both analytic in RHP, AA zero at all SS exponents.
**(6.4)** abs(RR(z)) <= 2.4\*10^7e^{99L}/(nx) for 0.7n^{-3/5} <= x <= 0.63, abs(z) <= 1.3. Proof. x >= 3/32: RR = Cauchy integral of f_1 over Gam_1' (distance >= 1/32): <= (15.6\*32/2pi)\*16\*18000e^{99L}/n <= 2.3\*10^7e^{99L}/n (and 1/x > 1). x < 3/32: abs(f_1) <= 18000e^{99L}/(nx), and P_1 by Gam_1 at distance >= 1/32: <= 80\*1.5\*10^5e^{99L}/n. QED

## 7. The exponents with Re h < 1/2

**Lemma 4'.** Let s = x+iy, 0 < x < 1/2, q = 2x/(z+conj s), J a Blaschke product: F times at most k factors with zeros of real part >= x. Then Jq is the transform of f with norm_1(f) <= 8.2 sqrt n x^{3/4}+5.1 sqrt(k+1).
Proof. norm_2(f) = (2x)^{1/2}. (Car) with t_0 = kp(y), kp(v) = sum_NN 2Re h'/abs(iv-h')^2. Each term of kp is <= 4 and has derivative <= 5.2, so abs(kp(v)-kp(y)) <= n min(5.2abs(v-y),4), and int 4x^2/(x^2+u^2)*n^2min(27u^2,16)du <= 333n^2x^2. The other factors and q add
derivative terms <= (2k+1)/x, L^2 size <= (2k+1)(4 pi/x)^{1/2}. So norm_2((t-t_0)f) <= 7.4nx+2.9(k+1)x^{-1/2}, and norm_1(f)^2 <= 2pi(2x)^{1/2}(7.4nx+2.9(k+1)x^{-1/2}) <= 66nx^{3/2}+26(k+1). QED

SS = SS_a (x_j >= n^{-3/5}) and SS_b (x_j < n^{-3/5}), ordered by decreasing x_j; b_j, q_j as in NOTE5 s.5. On discs Q_j = {abs(z-s_j) <= x_j/4}.

**SS_a.** RR_1 = RR, RR_{j+1} = (RR_j-RR_j(s_j)q_j)/b_j = RR_j+2x_j(RR_j-RR_j(s_j))/(z-s_j). Off abs(z-s_j) < x_j/4: abs(RR_{j+1}) <= 9abs(RR_j)+8abs(RR_j(s_j)); inside, maximum principle on the circle, which lies in Q_j. By induction on (6.4), RR_j <= 17^{j-1}\*3.2\*10^7e^{99L}/(nx_i) on Q_i for i >= j (as x_j >= x_i).
The corrections RR_j(s_j)\*F b_1..b_{j-1}q_j cost, by Lemma 4', in total <= 17^{2L}\*3.2\*10^7e^{99L}max_x (8.2 n^{-1/2}x^{-1/4}+5.1 sqrt(2L+1)/(nx)), x >= n^{-3/5}:
**(7.1)** cost_a <= 5\*10^8e^{106L}n^{-7/20}. (8.2+5.1 sqrt(2L+1) <= 14e^L; 17^{2L} = e^{5.67L}.)

**SS_b.** The remainder is F prod_a b_j\*E_1', E_1' = AA/prod_a b_j+RR_{last}, analytic in RHP (AA vanishes at SS_a). On the axis abs(E_1') <= abs(D_g)+norm_1(rho_1)+cost_a <= m_1abs(1+iv)^3 with
m_1 = 1.4\*10^4e^{9.2L}N^{-1/4}+norm_1(rho_1)+cost_a, by (5.3). (PL): the same in RHP with abs(1+z)^3. At s in SS_b abs(1+s)^3 <= 2.9. Continue E'\_{j+1} = (E'\_j-E'\_j(s_j)q_j)/b_j; on the axis abs(b_j) = 1, abs(q_j) <= 2, so the constant grows by <= 1+2\*2.9 = 6.8 per step. With Lemma 4' and x_j < n^{-3/5}:
**(7.2)** cost_b <= 2.9m_1(6.8^{2L}/5.8)(8.2n^{1/20}+5.1 sqrt(2L+1)) <= 7e^{4.9L}n^{1/20}m_1.
After both steps the defect vanishes at every h'\_k with multiplicity (this argument allows repeated exponents).

## 8. Conclusion and n_0

M_1(h)-M <= -min(0.3L,1.2)+1.1L/n+norm_1(rho_1)+[SS nonempty] (cost_a+cost_b).
- norm_1(rho_1)+1.1L/n <= 0.01min(L,1) if n^{1/2} >= 2*10^11 e^{100L}: log n >= 200L_0+60.
- If SS is non-empty, L > 1/2 and the loss is >= 0.15. The costs are <= 5\*10^8e^{106L}n^{-7/20}+10^5e^{14.1L}n^{-1/5}(1+tiny)+4\*10^9e^{112L}n^{-3/10}+2\*10^10e^{105L}n^{-9/20}; the third is the worst and all are <= 0.01 if log n >= 374L_0+100.
- Lemma R needs n^{2/5} >= 1.6\*10^15L_0. Sections 1-4 need only that N^{1/16} beats powers of ell. G <= e^{ell/10} needs log N >= 92L_0. Lemma G: n >= 10L_0.
With L_0 = 2\*10^10: 374L_0+100 < 7.5\*10^12. So n_0 = exp(10^13) suffices. Together with Thm K' this proves **Thm Q** on D^n; m_{1,n} = M_1(1,..,1) is the source's Thm 2 (CITED; also NOTE6 Cor 1). QED

**Uniform deficit.** For n >= n_0 and h in D^n, L = sum(1-Re h_k): **(8.1)** M_1(h) <= M-min(0.2L,0.1). Proof. L = 0 only at (1,..,1). SS empty, L <= L_0: loss minus errors >= min(0.3L,1.2)-0.01min(L,1) >= min(0.2L,0.1). SS non-empty: L > 1/2, the loss is >= 0.15, the errors are <= 0.01+4\*0.01
(four cost terms, each <= 0.01), so the deficit is >= 0.10. L >= L_0: by s.4 the deficit is >= L(2n-1)/(2n)-1.75\*10^10-2 >= 2\*10^9. QED

**Cor Q' (closure).** For n >= n_0 and h in Dbar^n, h != (1,..,1), (8.1) holds, so M_1(h) < m_{1,n}.
Proof. s.7 needs x_j > 0 (at x_j = 0, q_j = 0 and b_j = 1: no correction is made). So approach h from inside: h_eps = (h+eps)/(1+eps) entrywise, eps > 0. Then abs(h_eps,k) <= 1 and Re h_eps,k >= eps/(1+eps) > 0, so h_eps is in D^n, and L(h_eps) = L(h)/(1+eps). If p is in P_h with sup norm <= 1, then
q(t) = e^{-eps t/(1+eps)}p(t/(1+eps)) is in P_{h_eps} (same multiplicities), has sup norm <= 1, and q'(0) = (p'(0)-eps p(0))/(1+eps). So M_1(h) <= (1+eps)M_1(h_eps)+eps <= (1+eps)(M-min(0.2L(h)/(1+eps),0.1))+eps. Let eps -> 0 with n and h fixed. The deficit in (8.1) depends only on L, so it survives. QED
(The same rescaling is used in NOTE4 Prop J, review item 8.)

**Where the size comes from.** log n_0 is about 374 L_0. L_0 is about 36\*2.92\*7.1\*2\*10^7: the factor 2\*10^7 is (1+32)^{2.5}\*1550, i.e. the crude growth exponent in v at the radius Y = 16, and 1550 contains M <= 15N (true value about 4N) and the constants of (V). 374 is (55+44+12.5)/0.3.
HEURISTIC: careful work might bring log n_0 down to thousands, not to a range where finite checks could take over. A different idea is needed for that.

## 9. The small range

- Left open: 4 <= n < exp(10^13). (n = 2: NOTE Thm D. n = 3: conditional, next item. NOTE6 Thm 1 gives, for every n, only the tube sum abs(h_k-mean) <= 1/(250(n-1)).)
- **Torus method (NOTE6 Thm 2)** reduces fixed n to an n-parameter inequality at T's nodes. n = 3: the interval program cert_torus_iv.py (sha256 f153b4cf...) printed CERTIFIED in two full runs with matching results, 60854 boxes certified, 460 in the tube, largest bound -2.308e-06:
  verify/cert_run_1.txt (mpmath 1.4.1) and verify/cert_run_2.txt (mpmath 1.3.0). COMPUTED (interval arithmetic) under a **TRUST ASSUMPTION**: mpmath.iv's exp, sin, cos and pi are correct to within the 2^-120 widening. The mpmath documentation calls its interval support experimental and gives no such bound;
  the agreement of the two releases and the tests support it only empirically (CERT-IVb.md s.5). So n = 3 is CONDITIONAL on NOTE6 (Lemmas 1, 3, Thms 1', 2) plus the certificate under this assumption. (The earlier double-precision cert_torus.py closed 60816 boxes.) n = 4, double precision only: not certified in 50 s (3.2 million boxes left at level 3).
- Box counts by level: n = 3: 364, 2912, 19324, 44312; n = 4: 1365, 21840, 297726, > 3.19 million. So each extra dimension costs a factor of order 10 to 100 or more (HEURISTIC, from two values of n); n = 5 or 6 would already be heavy.
- **Obstruction, not only cost.** If two consecutive nodes are >= pi apart, exponents eps +- i(1-) make the n = 2 determinant vanish (NOTE s.7), and T's nodes can no longer serve all h. Largest gaps: 2.40 (n = 3), 3.08 (n = 4) (COMPUTED nodes in the log); near the edge the gap grows without bound (pi/a), so it probably passes pi at n = 5 (HEURISTIC).
  When other nodes are present this shows danger, not automatic failure, for a given n; for large n failure is certain (NOTE6 s.5). So the torus method can plausibly reach n = 3 and 4, perhaps 5, and **cannot** reach n_0.
- What would close the range: a proof with no loss of constants, for instance an exact version of s.5-7 (Lemma G is already exact) in which the correction is estimated by a sign or positivity argument instead of norms.

## 10. Self-check and what to attack first

Re-derived once by the author (not a review): Lemma 1 constants, (2.2), (2.3), (3.2), the k-sum at Y = 16, Lemma G, Lemma R, (6.2), the exponents in s.8. Consistency with old floating-point output (check_note5, n = 32): Theta'/sqrt(2n/t-1) = 0.985 near 0 against sqrt(N/n) = 0.984, as (1.2) with 2N predicts.
1. Lemma G and (5.1). 2. Lemma R, in particular the choice of abs(s) and the tail. 3. s.7: that AA may be dropped for SS_a but must be kept for SS_b. 4. 2.1(c), Harnack. 5. (3.2), where the half-disc radius v^2/8 matters. 6. Thm K' on the arc for x < x_1.

## 11. Owed, not run

check_note7.py (ran 28 Dec 2026 16:35Z on a second machine, all three parts passed; three independent parts, about a minute each at most): `python check_note7.py A` (Lemma G and (E) on random h), `B` (Lemma 1, moments, edge mass, (2.4 A) and M <= 15N at n = 8, 16, 32), `C` (exact arithmetic of the constants in s.4, 6, 8). Time limit 60 s each. They test, they do not prove.
Re-review of the changes listed in PROVENANCE.md. The interval certificate for n = 3 has run (two receipts, s.9). Novelty: **not established** by this note (for the prior-art search and its limits see the working log, 28 Dec 2026 15:12Z).

## 12. Review record

Final cross-family review (GPT Sol, codex gpt-6.2-sol, read-only, on the frozen text; AI review, not peer review), 28 Dec 2026, about 17:30Z: n_0 = exp(10^13) HOLDS WITH FIXES. F2 (connectors), F3 (domain) and F4 (certificate status) are applied in this file. No constant and no n_0 changed. The new text was checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed.
