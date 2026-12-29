> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed. Partial theorem for l = 1 only; 4 <= n < exp(10^13) and every l >= 2 are not settled here. The lines below are the working note; only names, internal version labels and file names were edited (see [PROVENANCE.md](PROVENANCE.md)).

Update (29 December 2026, added later): a second version of the n = 3 certificate does not need the assumption about mpmath's interval exp, sin, cos and pi; see [CERT-TAYLOR.md](CERT-TAYLOR.md). The first program and its two runs still rely on it.

# Protasov Conjecture 1 at l = 1: equality for all large n

Written by Claude Opus 5.6, 28 Dec 2026. **This is NOTE5b: a full copy of NOTE5.md (frozen at the text the final review read) with the fixes of the final cross-family review (GPT Sol, AI review, not peer review: Thm P HOLDS WITH FIXES). The changes are summarised in PROVENANCE.md. The changes were checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed. No Lean.**
check_note5.py ran on another machine (floating point; log not included here). An explicit n_0, by a shorter route without compactness, is in NOTE7b.md. Everything below is a
paper argument. Notation of NOTE.md; target arXiv:2209.12250v1, Definition 1 and Conjecture 1, complex span.

**Domain.** D = {|z| <= 1, Re z > 0}, the right half-disc, is Protasov's domain (source s.2 and Definition 1), and M_{1,n} is the supremum over D^n. Thm P and Thm K are stated and proved on D^n. The closure Dbar = {|z| <= 1, Re z >= 0} is **the domain of the n = 3 extension** (NOTE6, CERT-IVb.md).
On Dbar^n, P_h means the bounded functions in the span. Thm P passes to Dbar^n by the limiting argument in section 6 (Cor P'); the proof in sections 4-6 itself needs Re h_k > 0.

## Summary

| | Statement | Label |
|---|---|---|
| **Thm P** | There is n_0 such that for every n >= n_0 and every h in D^n (|h_k| <= 1, Re h_k > 0): M_1(h) <= m_{1,n}, with equality only at h = (1,...,1). So **M_{1,n} = m_{1,n} for all n >= n_0** | PROVED (Sol on the frozen text: HOLDS WITH FIXES; the fixes were checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed); n_0 exists by a compactness argument and is **not computed** here |
| Cor P' | The same for h in the closure Dbar^n (Re h_k = 0 allowed), n >= some n_0' | PROVED (new in NOTE5b; Claude-checked, same family, 28 Dec 17:41Z) |
| Thm K | There are absolute C, L_0, n_1: if n >= n_1 and L = sum(1-Re h_k) >= L_0, then M_1(h) <= m_{1,n} - L/2 + C | PROVED (Claude-reviewed, same family; GPT Sol final review HOLDS WITH FIXES, fixes applied here) |
| Prop S | T = cos Theta with Theta analytic in {Re t < t_{n-1}, Im t > 0}; clock law Theta' = a + O(log n/d), a = sqrt(2n/t-1), d = distance to the ends | PROVED (Claude-reviewed, same family; GPT Sol final review HOLDS WITH FIXES, fixes applied here) |
| Prop W | Size of the defect of the extremal measure in the right half-plane | PROVED (Claude-reviewed, same family; GPT Sol final review HOLDS WITH FIXES, fix F1 applied here) |
| n = 3, l = 1 | not proved in this note; see NOTE6 and CERT-IVb.md | CONDITIONAL on NOTE6 plus the interval certificate under its trust assumption |
| 4 <= n < n_0, l = 1; every l >= 2 below l_0(n) | not proved, not refuted | GAP |

Scope label: **partial theorem**. The bar "all n for l = 1" is **not met**: with the explicit n_0 = exp(10^13) of NOTE7b.md, the range 4 <= n < exp(10^13) is OPEN.
Answers to the brief: (a) exponents with Re h -> 0 do not help for large n; (b) nor do many slightly moved exponents; (c) see section 8.

Conventions. C, c > 0 are absolute unless indices are shown. T = e^{-t}R, nodes 0 = t_0 < ... < t_{n-1}, M = m_{1,n} = -T'(0). b(z) = (z-1)/(z+1).
"RHP" = {Re z > 0}. x = Re z, v = Im z. Write v >= 0 in estimates; the case v < 0 follows by conjugation (with conjugate g).
L = sum(1-Re h_k), a_k = h_k-1. As |h_k| <= 1, **|a_k|^2 <= 2(1-Re h_k)**, so sum|a_k|^2 <= 2L.
Known size: 2n-1 <= M <= Cn. (Lower: e^{-t}L_{n-1}(2t) has norm 1 by the classical bound |e^{-x/2}L_m(x)| <= 1, and derivative -(2n-1) at 0. Upper: (1.2) and Cauchy on |t| = 1/n.)

## 1. Structure of T (Prop S)

**1.1 No non-real preimages.** For real t and s != 0, |T(t+is)| = |T(t)| prod|1+is/(t-r_i)| > |T(t)| (n >= 2; read as |e^{-t}R(t+is)| at a root of R). Let i < j and take the
rectangle [t_i,t_j]x[-s_0,s_0], s_0 large. On its boundary |T| >= 1. So for 0 <= lam < 1 the function T^2-lam has as many zeros inside as T^2, namely 2(j-i), and T
runs from +-1 to -+1 between consecutive nodes, which already gives 2(j-i) real ones. So all zeros are real; by Hurwitz the same holds for lam = 1. For Re t < 0, |T(t+is)| >= T(Re t) > 1.
Hence T takes no value in [-1,1] on Omega = {Re t < t_{n-1}, Im t > 0}, and T = cos Theta there with Theta analytic,
Im Theta = log|T+sqrt(T^2-1)| > 0. Im Theta = 0 on (0,t_{n-1}), where Theta is real, increasing, Theta(0) = 0, Theta(t_i) = i pi, Theta' > 0
(at nodes Theta'^2 = |T''(t_i)| != 0, the zeros of T' being simple). Across the negative axis Im Theta extends evenly and harmonically.

**1.2 Comparison function.** Gam(t) = int_0^t a, a(t) = sqrt(2n/t-1), Re a > 0 for Im t > 0. Im Gam = 0 on (0,2n), Im Gam > 0 on {Re t <= 2n, Im t > 0} and on
(-inf,0), Im Gam < 0 on (2n,inf), Gam(2n) = n pi, and Im Gam (extended evenly) is harmonic off [0,2n] with Im Gam = -Re t+n log|t|+O(1) at infinity.
By the maximum principle, for p = e^{-t}(polynomial of degree < n) with |p| <= 1 on R_+:

(1.2) log|p| <= Im Gam everywhere.

So |T| < 1 for t > 2n, hence t_{n-1} < 2n. Also Im Theta <= log((1+sqrt2) max(1,|T|)) <= Im Gam + C_0 on Omega.

**1.3 Clock law.** W = Gam-Theta: Im W >= -C_0 on Omega, Im W = 0 on (0,t_{n-1}), W real there. Let d(t) = min(t, t_{n-1}-t).
In the half-disc of radius d about t let psi be harmonic, 1 on the arc and 0 on the diameter. f = Im W+C_0 psi >= 0 vanishes on the diameter. Differentiating at the centre, psi'(t) <= C/d, so
a-Theta' >= -C/d.
*Integral bound.* int_0^{t_{n-1}}(a-Theta') = Gam(t_{n-1})-(n-1)pi <= pi. For the negative part: the range d >= 1/n near 0 and d >= ell near t_{n-1}
costs C log n, where ell = min(n^{1/3}, 1/a(t_{n-1})). Here ell >= c: the moments (1.5) below are pure algebra and give t_{n-1} >= (n-1)M/(M-1) > n-1 (the largest node is at least the ratio of second to first moment),
so a(t_{n-1}) <= C. In particular t_{n-1} >= cn. In the two end pieces, Im Gam <= C on discs of radius 1/n, resp. ell, so by (1.2) |T'| <= Cn, resp. C/ell, consecutive nodes there are
>= c/n, resp. c ell, apart, and the pieces carry phase <= C. So int|a-Theta'| <= C log n, and
int_{t_{n-1}}^{2n} a <= C log n, i.e. **2n-t_{n-1} <= C n^{1/3}(log n)^{2/3}**.
*Pointwise.* By the Poisson formula for the half-disc, d/ds f is comparable at all diameter points within d/2 of the centre, so it is <= (C/d)(int|a-Theta'|+C) <= C log n/d, and f <= C (log n/d) Im t in
the half-disc of radius d/2. Therefore, for |tau-t| <= d(t)/4 (reflect across the diameter),

**(1.3)** |Theta'(tau)-a(tau)| <= C log n/d, |Theta''(tau)-a'(tau)| <= C log n/d^2.

Put d_* = n^{1/3}log^2 n. For 2n-t >= d_* and t >= log^4 n/n we have log n/d << a and log n/d^2 << |a'| (near 2n: a ~ sqrt(d/2n), |a'| ~ (nd)^{-1/2}, ratio O(1/log^2 n);
near 0: a ~ sqrt(2n/t)). So there Theta' = a(1+o(1)), Theta'' = a'(1+o(1)), a' = -n/(t^2 a). Write a_* = a(2n-d_*) ~ n^{-1/3}log n.

**1.4 Weights.** p'(0) = sum c_i p(t_i) on P_(1,..,1). Residues of p/(t^2T') (all of its poles are 0 and the nodes) give for i >= 1

(1.4) c_i = M/(t_i^2 T''(t_i)), |c_i| = M/(t_i^2 Theta'(t_i)^2), c_0 = -T''(0)/M <= -1, sum|c_i| = M.

With A_i = Theta'(t_i)^{-2}: -T/T' = R/(R-R') = 1+sum A_i/(t-t_i) = cot Theta/Theta'. Values at 0 and at infinity give the exact moments
**(1.5)** sum|c_i|t_i = M-1, sum|c_i|t_i^2 = (n-1)M (also NOTE4 (1.3)).
**(1.6) Edge mass.** For a_\* <= alpha <= 1: sum over nodes with a(t_i) < alpha of |c_i| is <= C alpha. Proof. Take t = tau+i beta with 2n-tau ~ d, beta = d/4, d >= d_\*: |cot Theta/Theta'| <= C/a, and its
imaginary part is -sum A_i beta/((tau-t_i)^2+beta^2). So a window of length ~d at distance ~d from 2n has sum A_i <= Cd/a(tau), hence mass <= Cd/(na) <= Ca. Sum dyadically down to d_\*; the last zone
[2n-d_\*,2n] is caught by the point with 2n-tau = 2d_\*, beta = d_\*/4 and has mass <= Ca_\*. QED
By (1.3), (1.4), the mass of the nodes with t_i/2n in [1/4,3/4] is >= c.

## 2. Weighted defects

For g entire put

(2.1) D_g(z) = (M/2 pi i) oint g(t)e^{-zt}/(t^2T'(t)) dt (contour round all nodes) = z + sum c_i^g e^{-zt_i}, c_i^g = c_i g(t_i) (i >= 1), c_0^g = c_0-g'(0), if g(0) = 1.

So the measure nu_g = sum c_i^g delta_{t_i} represents p'(0) on P_h iff D_g vanishes at the h_k (with multiplicity). Multiplying g by t^m applies (-d/dz)^m to D_g. D := D_1 vanishes to order n at 1, and
**E := D/b^n is analytic in RHP**. (Check n = 1: D = z-1, E = z+1.)

**Lemma 2 (axis).** Let |g| <= G_0, |g'| <= G_0/n on {|t| <= 8n}. Let theta in (0,1], n >= n(theta), eta_n = n^{-1/3}log^2 n, eta_n/2 <= v <= sqrt n, and let t_e be the point with a(t_e) = theta min(v,1).
Split D_g = D_b+D_e, D_e(z) = sum_{t_i >= t_e} c_i^g e^{-zt_i}. Then |D_b(iv)| <= C_theta G_0 (nv)^{-1/2}(1+v)^4. For 0 <= v <= eta_n, |D_g(iv)| <= C G_0 eta_n.

Proof. *Low nodes.* Let t_b be a zero of T next to the point a = 2v, d_b = min(t_b,2n-t_b). The nodes below t_b (with the pole at 0) are given by a contour crossing the axis at t_b. Above the axis: go
up vertically to height kappa d_b, then left along height kappa d(t) to |t| ~ kappa d_b, then along that circle to the negative axis; below the axis the mirror image. On the vertical part |sin Theta| >= c e^{Im Theta} (as cos Theta(t_b) = 0 and Re Theta moves little),
and Im Theta-vs >= (v/2)s by (1.3), so its contribution is <= C G_0 M/(t_b^2 Theta'(t_b) v) <= C G_0 (1+v)^4/(nv^2). Elsewhere Im Gam - v Im t >= c nv^3 (v <= 1), >= cn/v (v >= 1) [on the small circle Gam ~ sqrt(8nt), and
v|t| <= small*sqrt(n|t|)], which is >= c log^6 n, resp. c sqrt n (v <= sqrt n), while Im W <= C log n and |W'| <= C log n/|t| there (Harnack for Im W+C_0 >= 0 along a bounded chain, across the negative axis by 1.1); so the rest is negligible. Below the axis e^{-ivt} only helps.
As nv^3 >= 1, (nv^2)^{-1} <= (nv)^{-1/2}.
*Middle nodes*, t_b < t_i < t_e: sum c_i^g e^{-ivt_i} = +- sum_j w(j) e^{2 pi i phi(j)}, phi(j) = j/2 - v t(j)/2pi, t(j) = Theta^{-1}(pi j), t'' = -pi^2 Theta''/Theta'^3 > 0. Let v <= 2: here t ~ n, a in [theta v/2, 2v],
-Theta'' ~ 1/(na), so |phi''| ~_theta 1/(nv^3), the number of terms is <~ nv^3, |w| <~_theta G_0/(nv^2) with total variation of the same order. Van der Corput's second derivative test (section 10, (V); phi'' has one sign and |phi''| lies between two multiples of 1/(nv^3) depending only on theta, as required) and partial summation give C_theta G_0 (nv^3)^{1/2}/(nv^2) = C_theta G_0 (nv)^{-1/2}. For v > 2 split dyadically in a ~ alpha in [theta,2v]:
|phi''| ~ v/n, <~ n/alpha terms, weight ~ alpha^2/n, sum <= C_theta G_0(alpha v^{1/2}n^{-1/2}+alpha^2(nv)^{-1/2}); add up.
*Small v.* Use the low-node bound with the cut at a = 2eta_n: O(G_0/(n eta_n^2)) << eta_n, plus edge mass C G_0 eta_n by (1.6). QED
Multiplying g by e^{ct/n} changes only constants, so the bounds also hold on lines Re z = O(1/n).

**Lemma 3 (Prop W).** Let F be a Blaschke product of RHP, F = prod(z-u_j)/(z+conj u_j), all Re u_j >= 2delta, at most n factors, |u_j| <= 2, and suppose |1/F(z)| <= C_1|b(z)|^{-n} for 0 <= x <= delta.
Let 𝓔 be analytic in RHP, 𝓔 = D_g/F - P, with g as in Lemma 2 and |P| <= n^{-1/2} on x <= delta, |𝓔| <= n^3(1+|z|)^3 on RHP. Constants may depend on delta, C_1, G_0. Then
(i) |𝓔(z)| <= C(|z|+eta_n)(1+|z|)^5 on RHP;
(ii) if |z| >= eta_n log n and x >= min(|v|,1)/log n, then |𝓔(z)| <= C (n|z|)^{-1/2}(1+|z|)^5; on the curve x = min(|v|,1)/log n, eta_n <= |v| <= sqrt n, the edge part D_e (defined by Lemma 2 with theta = 1/4) satisfies
 |D_e/F| <= C exp(-c n min(|v|^3,1)/log n) <= C exp(-c log^5 n);
(iii) if eta_n log n <= |z| <= Y_1 (any fixed constant; C may depend on it) and 0 < x <= |v|/log n: |𝓔(z)| <= C_theta (n|z|)^{-1/2}+C theta|z| e^{-cnx min(v^2,1)}, every theta <= 1/4, n >= n(theta).
For 𝓔 = E (F = b^n, g = 1, P = 0) take delta = 1/4.

Proof. For x <= delta small, x <= v: log|b|^{-1} = artanh(2x/(1+v^2+x^2)) <= (2x/(1+v^2))(1+x^2/2). A node with a(t_i) <= theta min(v,1) has t_i >= 2n/(1+theta^2 min(v,1)^2), so by (1.6)
|D_e/F| <= C theta min(v,1) exp(-c n x min(v^2,1)). [Exponent: 2nx((1+x^2/2)/(1+v^2) - 1/(1+theta^2v^2)), x <= v, theta <= 1/4, v <= 1; v >= 1 is easier.]
(i) On the axis |F| = 1, and Lemma 2 (theta = 1/4) gives |𝓔(iv)| <= C(|v|+eta_n)(1+|v|)^4; for |v| > sqrt n use |D_g| <= Cn+|v| <= C|v|^2. log|z+eta_n|+5 log|z+1| is harmonic in RHP: Phragmen-Lindelof (section 10, (PL)).
(iii) In the half-disc of radius c min(v,delta) about iv (t_e fixed by its centre), 𝓔_b = D_b/F-P is analytic, <= A = C_theta (nv)^{-1/2}(1+v)^4 on the diameter and <= Cn^4(1+v)^3 on the arc. Two-constants theorem: at distance x <= min(v,1)/log n from
the diameter the arc has harmonic measure <= C/log n, so |𝓔_b| <= C A. Add D_e/F.
(ii) Take theta = 1/4. On the curve x = min(|v|,1)/log n, eta_n <= |v| <= sqrt n, the edge bound above has exponent -c n x min(v^2,1) = -c n min(|v|,1) min(v^2,1)/log n = -c n min(|v|^3,1)/log n.
[For |v| >= 1 directly: 2nx((1+x^2/2)/(1+v^2) - 16/17) <= 2nx(0.51-0.94) <= -0.8 nx, x = 1/log n; the gain is n/log n and does not grow with |v|.] For eta_n <= |v| <= 1, n|v|^3/log n >= n eta_n^3/log n = log^5 n, as eta_n^3 = n^{-1}log^6 n; for |v| >= 1, n/log n >= log^5 n for large n.
So the edge term is <= C exp(-c log^5 n) on the whole curve. This is smaller than every power of n, and the target is >= c n^{-3/4} for |z| <= 2 sqrt n, so with the bound for 𝓔_b from (iii), |𝓔| <= C(n|z|)^{-1/2}(1+|z|)^5 there. For |z| >= sqrt n: on the axis |𝓔(iv)| <= |v|+sum|c_i^g|+|P| <= |v|+C_G n, so (PL) gives |𝓔(z)| <= C(n+|z|) on all of RHP,
and for |z| >= sqrt n this is <= C|z|^2 <= C(n|z|)^{-1/2}(1+|z|)^5, since the right side is >= c n^{-1/2}|z|^{9/2} >= c|z|^{7/2}. So the bound holds on the whole curve |v| >= eta_n. To the right of the curve compare log|𝓔| with the harmonic function
-(1/2)log(n|z|)+5 log|1+z|+C. The only exception on the boundary is |z| <= eta_n, where by (i) the excess is O(log log n); its harmonic measure from z is <= C eta_n/|z| <= C/log n. QED

## 3. Thm K: L large

Let L >= L_0 (>= 32, absolute). Put ybar = (1/n)sum Im h_k, e_0 = L/(8n), h~_k = h_k-i ybar+e_0, gamma = 1-L/(2n) in [1/2,1]. Multiplying p by e^{i ybar t - e_0 t} gives
(3.1) M_1(h) <= |ybar|+e_0+M_1(h~) <= 2+M_1(h~). Here sum Re h~ = n-(7/8)L, sum Im h~ = 0, |h~| <= 9/4, Re h~ >= e_0 >= 4/n, sum|h~_k-1|^2 <= CL.

*Base measure:* let t_c be the zero of T nearest to n (so t_c = n+O(1), and Lemma 2's contour may cross the axis there). Take the scaled extremal measure without its nodes beyond t_c: nu = gamma sum_{t_i < t_c} c_i delta_{t_i/gamma}, ||nu|| <= gamma M.
Its defect is D^cut(z) = z+nu^(z) = gamma D(z/gamma) - gamma sum_{t_i > t_c} c_i e^{-zt_i/gamma}.
*Contour* Gam_0: the segment Re = -1/n, |v| <= Y, joined (by horizontal pieces of length 1/n) to the arc |z| = Y, Re z >= 0. Y is a large absolute constant. B = prod(z-h~\_k)/(z+conj h~\_k). Gam_0 encloses all h~\_k.
*Claim:* ||D^cut/B||\_{L^2(Gam_0)} <= C n^{-1/2}.
- On the segment |1/B| <= 1, because |z+conj h| <= |z-h| for Re z <= 0. And |D^cut| <= C n^{-1/2}: for |v|/gamma <= 1/2 by the low-node contour alone (cut near a = 1), else by low plus middle nodes in Lemma 2 (cut at a = 1).
- On the arc, z = Y e^{i phi}: |b(z/gamma)^n/B(z)| <= 1. Indeed its logarithm is Re sum_{k>=1} z^{-k}(1/k) sum_j { [h~_j^k-(-conj h~_j)^k] - [gamma^k-(-gamma)^k] }. For k = 1 the inner sum is 2(sum Re h~-n gamma) = -(3/4)L. For k >= 2 it is a real number (k odd) or i times a
 real number (k even) of size <= k^2 5^k CL, because sum|Re(h~-1)| + sum|h~-1|^2 <= CL and sum Im h~ = 0. As |cos k phi| (k odd), |sin k phi| (k even) are <= k cos phi, the logarithm is <= (L cos phi/Y)(-3/4+C/Y) <= 0. So by Lemma 3 (theta = 1/4, Y_1 = 2Y, for E)
 |gamma D(z/gamma)/B| <= C n^{-1/2}+C e^{-cnx}. The removed nodes give <= C e^{-nx/2} (t_c >= n/2, total mass O(1)), and |1/B| <= exp(2x sum Re h~/(Y-3)^2) <= e^{nx/4}. Since x = Y cos phi, int e^{-cnx}|dz| <= C/n.
- On the two horizontal pieces, z = -xi +- iY with 0 <= xi <= 1/n: |1/B| <= 1 as on the segment, and D^cut(z) is the defect at +-iY/gamma for the multiplier e^{xi t/gamma}, xi/gamma <= 2/n, so |D^cut/B| <= C n^{-1/2} by Lemma 2, uniformly in xi (Y/gamma >= 1/2, cut at a = 1). Their length is 1/n, so their L^2 norm is <= C/n.
This proves the claim.

*Correction.* Let P(z) = (1/2 pi i) int_{Gam_0} (D^cut/B)(w) dw/(z-w) outside Gam_0, rho^ = B P. Inside, D^cut/B = P+(analytic), so rho^ is rational with poles only at -conj h~\_k, rho in L^1(R_+), and D^cut-rho^ vanishes at all h~\_k.
So nu-rho represents p'(0) on P_{h~}. On Re z = -2/n: |B| <= C, since log|B| <= sum 16/(n Re h~\_k), where the terms with Re h~ >= 1/2 add up to <= 32 and the others (at most 4L of them) are <= 16/(n e_0) = 128/L each.
Cauchy integrals from Gam_0 to this line are bounded on L^2 (parallel lines: Hardy space; the arc leaves the line at a right angle: |z-w| >= c(s+s'), Hilbert's inequality). The horizontal pieces are at distance >= 1/n from this line, so for each w on them the kernel 1/(z-w) has L^2 norm <= (pi n)^{1/2} on the line, and by Minkowski they contribute
<= C n^{-1}\*n^{-1/2}\*n^{1/2} = C/n. So ||e^{2t/n}rho||\_2 <= C n^{-1/2} and
||rho||\_1 <= ||e^{2t/n}rho||\_2 (n/4)^{1/2} <= C. Hence M_1(h) <= 2+gamma M+C <= M-(L/2n)(2n-1)+C <= M - L/2 + C. QED
In particular M_1(h) < M once L >= L_0. No restriction on Re h was used, and NOTE2 Thm E' is not needed.

## 4. L bounded: set-up

Suppose Thm P fails. Then there are n -> infinity and h = h^(n) != (1,..,1) with M_1(h) >= M. By Thm K, L = L_n <= L_0. Order the a_k by size; |a_(i)|^2 <= 2L_0/i. Pass to a subsequence along which every a_(i) converges and L_n converges.
**This subsequence is chosen once, before r, theta or any other constant.** Take r in (0,1/2), different from the countably many limits |lim a_(i)|. Near set N = {|a_k| < r}; the others are at most 2L_0/r^2 many and converge. S = those with Re h_k -> 0; Phi = the other far ones.
S does not depend on r, because Re h_k -> 0 forces |a_k| >= 1/2 eventually. delta does not depend on r either: at most 8L_0 exponents have a limit with |a| >= 1/2 and all others have Re h >= 1/2, so one
delta <= 1/8 gives Re h_k >= 2delta on N and Phi for all large n.
*Order of constants.* The constants below (C_theta of Lemmas 2, 3; C_1; C_delta) may depend on L_0, delta, r, theta and the limit configuration, never on n. Limits are taken in the order n -> infinity, then theta -> 0, then r -> 0.
Translate: h' = h-i ybar, |ybar| <= (2L/n)^{1/2}, sum a'_k = -L (real), a' = h'-1. Going back costs only |c_0^g-i ybar|-|c_0^g| = O(L/n), since |c_0^g| >= 1/2 and Im c_0^g = O(L/n).

**Multiplier.** tau = t/2n, w_k = h'\_k^2-1 = 2a'\_k+a'\_k^2, **g(2n tau) = prod_{k=1}^n (1+tau w_k)**, i.e. factors 1-tau+tau h'\_k^2 as in NOTE4 (3.1).
sum w_k = O(L), sum|w_k|^2 = O(L), and |1+u| <= exp(Re u+|u|^2/2), so |g| <= exp(CL(|tau|+|tau|^2)) for complex tau. For g-1 write g = e^{tau sum w_k} prod_k (1+tau w_k)e^{-tau w_k}. The power series of (1+u)e^{-u}-1 starts at u^2 and |(1+u)e^{-u}-1| <= e^{|u|^2}-1 (section 10, (E)),
and |prod(1+x_k)-1| <= prod(1+|x_k|)-1, so |g-1| <= exp(|tau||sum w_k|+|tau|^2 sum|w_k|^2)-1 <= CL(|tau|+|tau|^2)exp(CL(|tau|+|tau|^2)): the factor L, needed in Case 2, is there. With g(2n tau) = sum gam_m tau^m (Cauchy, radius sqrt m)
(4.1) |gam_m| <= L C^m m^{-m/2+1} for m >= 1, gam_0 = 1. Also |g| <= C, |g'| <= CL/n on |t| <= 8n.

**4.1 The defect away from the axis.** On compact K in RHP\{1}: **D_g = b^n [ g(2n tau*) E + R_g ], tau*(z) = 1/(1-z^2), |R_g| <= eps_n L n^{-1/2}, eps_n -> 0**, where eps_n depends on K (so on delta) and L_0 but **not on h**.
Proof. D_g = sum gam_m (2n)^{-m}(-d/dz)^m (b^nE). With beta = log b near z,
b^{-n} n^{-m}(-d/dz)^m(b^nE) = (m!/2 pi i) oint exp(n beta(z-s/n)-n beta(z)) E(z-s/n) s^{-m-1} ds. For fixed m it is (-beta')^m E+O_m(n^{-1})sup|E|, and -beta'/2 = 1/(1-z^2). For all m <= n it is <= C_K^m sup|E|: take |s| = min(m, c_K n). E = O(n^{-1/2}) on compacts by Lemma 3(ii). The m = 0 term is exact.
Sum with (4.1); g has degree n. QED

**4.2 Exact cancellation.** 1+tau\* w_k = (h'\_k^2-z^2)/(1-z^2). Let F = prod over N and Phi of (z-h'\_k)/(z+conj h'\_k). Then
b^n g(2n tau\*)/F = prod_{N,Phi} (z+h'\_k)(z+conj h'\_k)/(1+z)^2 \* prod_S (z^2-h'\_k^2)/(1+z)^2 (exact, with sign +), **analytic in RHP**.

**4.3 First correction.** Let Gam_1 = boundary of {Re z > delta, |z| < 3}. On it |b^n/F| <= C_delta: over N the logarithm is Re sum(a'/(z-1)+conj a'/(z+1))+O(sum|a'|^2), and sum_N a' is bounded; the far factors are boundedly many.
Let P_1 be the part of D_g/F with poles inside Gam_1, given outside Gam_1 by the Cauchy integral. By 4.1 and 4.2 only b^nR_g/F contributes: |P_1(z)| <= C_delta eps_n L n^{-1/2}/(1+|z|) for x <= delta/2. Put rho_1^ = F P_1. On Re z = -1/n, |F| <= C_delta, so as in section 3
(4.2) ||rho_1||_1 <= C_delta eps_n L. And D_g-rho_1^ vanishes at all h'_k in N and Phi.

## 5. Exponents with Re h -> 0

Let S = {s_1,..,s_k}, x_j = Re s_j, numbered so that x_1 >= x_2 >= ..., all x_j -> 0. E_1 = (D_g-rho_1^)/F is analytic in RHP and satisfies the hypotheses of Lemma 3 (P = P_1, delta replaced by delta/2). With b_j = (z-s_j)/(z+conj s_j), q_j = 2x_j/(z+conj s_j) define
E_{j+1} = (E_j-E_j(s_j)q_j)/b_j = E_j+2x_j(E_j-E_j(s_j))/(z-s_j), analytic. Then D_g-rho_1^-sum_j rho^\_{(j)} = F b_1...b_k E_{k+1} vanishes at every h', where rho^\_{(j)} = F b_1...b_{j-1} E_j(s_j) q_j.

**Lemma 4.** ||rho_{(j)}||\_1 <= C |E_j(s_j)| (sqrt n x_j^{3/4}+1).
Proof. Let f have transform F b_1..b_{j-1}q_j, s_j = x+iy. ||f||\_2 <= C sqrt x. Carlson's inequality with any centre t_0: ||f||\_1 <= C(||f||\_2 ||(t-t_0)f||\_2)^{1/2}. On the axis (t-t_0)f corresponds to a derivative of modulus <= |q_j|(|kappa(v)-t_0|+sum_{i<j}2/x_i+1/|iv+conj s_j|),
kappa(v) = sum 2Re u/|iv-u|^2 over the zeros u of F. Take t_0 = kappa(y). As sum_N a' = O(1), |kappa(v)-kappa(y)| <= C n min(1,|v-y|(|v|+|y|)) + C min(1,|v-y|); with |q_j|^2 = 4x^2/(x^2+(v-y)^2) this contributes <= C n x in L^2. Since x_i >= x, the other terms contribute <= C x^{-1/2}.
So ||f||\_1 <= C(x^{1/2}(nx+x^{-1/2}))^{1/2}. QED

**Costs tend to 0.** Let Q_j = {|z-s_j| <= x_j/4} (the same disc at every step). For |z-s_j| >= x_j/4 the second formula gives |E_{j+1}(z)| <= 9|E_j(z)|+8|E_j(s_j)|. For |z-s_j| < x_j/4 the maximum principle on the circle |z-s_j| = x_j/4, which lies in Q_j, gives
|E_{j+1}(z)| <= 17 sup_{Q_j}|E_j|. So sup_{Q_i}|E_{j+1}| <= 17 max(sup_{Q_i}|E_j|, sup_{Q_j}|E_j|) for i > j, and by induction |E_j(s_j)| <= 17^{k} max_{i<=j} sup_{Q_i}|E_1|. As x_j <= x_i for i <= j,
every cost is <= C_k max_i sup_{Q_i}|E_1| (sqrt n x_i^{3/4}+1).
On Q_j, x ~ x_j, |z| ~ |s_j|. By Lemma 3:
- |z| <= eta_n log n: |E_1| <= C eta_n log n, cost <= C n^{1/2-7/12} polylog(n) -> 0 (x_j <= |s_j|).
- otherwise the term C_theta (n|z|)^{-1/2} costs <= C_theta(x_j^{1/4}+(n|z|)^{-1/2}) -> 0;
- the term C theta|z|e^{-cnx|z|^2} (|z| <= 2) costs <= C theta + C sup_x sqrt n x^{3/4}e^{-cnx|z|^2}|z| <= C theta+C n^{-1/4}|z|^{-1/2} -> C theta.
Let n -> infinity, then theta -> 0: **sum ||rho_{(j)}||_1 -> 0**.

## 6. The loss

Total measure: nu_g-rho_1-sum rho_{(j)}, so M_1(h) <= sum|c_i^g|+C_delta eps_n L+o(1)[only if S is non-empty]+O(L/n), and |c_0^g|-|c_0| = O(L/n).

**(6.1)** For the near factors, 0 <= tau <= 1: log prod_N|1+tau w_k| <= -2tau(1-tau)L_N+C r tau L_N+o(1)tau, L_N = sum_N(1-Re h_k); if there are no far exponents the o(1) term is absent.
Proof. a' = -xi+iy', y' = y-ybar. log|1+u| <= Re u+|u|^2/2 gives per factor -2tau xi+tau xi^2-tau y'^2+2tau^2(xi^2+y'^2)(1+O(r)). Here xi^2 <= C r xi, sum_N y'^2 <= sum_N y^2+o(1) (o(1) absent if N is everything), y^2 <= 2xi. For tau <= 1/2 the y'^2 terms are <= C r tau^2 y'^2, total
<= -2tau L_N+...; for tau >= 1/2 they are <= tau(2tau-1)2xi+..., total <= -4tau(1-tau)L_N+.... QED
A far factor satisfies |1+tau w_k| <= 1+o(1)tau, and in the limit |1-tau+tau h^2| < 1 for 0 < tau < 1, as |h| <= 1, Re h >= 0, h != 1.

*Case 1: L_n does not tend to 0, or far exponents exist for some r.* If some a_(i) has a non-zero limit, that single factor makes sum|c_i|(1-|g(t_i)|) >= c > 0 up to the errors, with c independent of smaller r; otherwise L_N = L_n -> L* > 0 does, by (6.1) (mass of tau in [1/4,3/4], section 1.4).
(In the first case fix that one exponent before choosing r; in the second L* is fixed. So c does not depend on r.) All errors in |g| are <= (C r L_0+o(1))tau, and sum|c_i|tau_i <= C by (1.5). So limsup(M_1(h)-M) <= -c+C r L_0 for every small r: contradiction.

*Case 2: L_n -> 0.* Then no exponent is far (|a_k|^2 <= 2L_n), S and Phi are empty, r -> 0. By (6.1) and 1-e^{-u} >= u-u^2/2,
sum|c_i^g| - M <= -2L sum|c_i|tau_i(1-tau_i)+(Cr+CL+C/n)L. By (1.5) sum|c_i|tau_i(1-tau_i) = (M-1)/2n-(n-1)M/4n^2 >= 1/4 for large n.
So M_1(h)-M <= -L/2+(Cr+CL+C/n+C eps_n)L < 0, as L > 0 for h != (1,..,1): contradiction. **This proves Thm P** (on D^n; section 5 uses x_j = Re s_j > 0: at x_j = 0 its recursion makes no correction).

**Cor P' (closure).** There is n_0' such that for n >= n_0' and h in Dbar^n, h != (1,..,1): M_1(h) < m_{1,n}.
Proof. *Rescaling.* For h in Dbar^n and eps > 0 put h_eps = (h+eps)/(1+eps) (each entry). Then |h_eps,k| <= 1, Re h_eps,k >= eps/(1+eps) > 0, so h_eps is in D^n, and L(h_eps) = L(h)/(1+eps). If p is in P_h, ||p|| <= 1, then q(t) = e^{-eps t/(1+eps)}p(t/(1+eps)) is in P_{h_eps}
(same multiplicities), ||q|| <= 1 and q'(0) = (p'(0)-eps p(0))/(1+eps). Hence **(6.2)** M_1(h) <= (1+eps)M_1(h_eps)+eps.
*Conclusion.* If the claim fails, there are n -> infinity and h in Dbar^n, h != (1,..,1), with M_1(h) >= M. Take eps = L(h)/(n(1+M)) > 0. By (6.2) M_1(h_eps) >= M-eps(1+M)/(1+eps) = M-L(h_eps)/n. So there are h' = h_eps in D^n with L = L(h') > 0 and M_1(h') >= M-L/n.
By Thm K, either L <= L_0 or L/2-C <= L/n, i.e. L <= 4C (n >= 4); so L is bounded, and sections 4-6 apply to h' with L_0 replaced by max(L_0,4C). Case 1 gives limsup(M_1(h')-M) < 0, against M_1(h')-M >= -L/n -> 0. Case 2 gives M_1(h')-M <= -L/2+o(1)L, against >= -L/n. Contradiction. QED

## 7. Re-derivation checks (by hand)

- n = 1: D = z-1, E = z+1. n = 2: T''(t_1) = 1.000 at t_1 = 1.2785, so A_1 = 1 = n-1 as (1.5) requires. n = 3 (nodes of NOTE s.6): (1.5) gives A = (0.167, 1.833), Theta'(t_1) = 2.45 against a(t_1) = 2.97: right size already at n = 3.
- All h_k equal to e^{i phi}, or two halves e^{+-i phi}: the bound (6.1) agrees with NOTE4 (3.1) to second order. The method uses only 2L of the true loss, which is about 4L.
- S-exponent tending to 0: its factor tends to 1-tau, which vanishes at the edge. (An exponent exactly on the imaginary axis is outside D; it is covered only by Cor P', not by section 5.)

- Second pass over sections 1-6 by the author (28 Dec, after the first commit): signs and residues of (1.4), (2.1), (1.5), the factor identity 4.2, the exponent in Lemma 3 (net at most -0.38 v^2/(1+v^2) for v <= 1), the constants 16/(n Re h~) and
  -3L/4 in section 3, the cost exponents in section 5 and (6.1) were recomputed. Only constants and wording changed. This is the author's own check, not a review.

## 8. What is left

- **Small n (GAP).** n_0 comes from a contradiction argument (sections 4-6) and from many untracked constants. Thm K and Lemmas 2-4 are effective in principle; the constants would be large. n = 2 is known (NOTE Thm D). n = 3 is conditional on NOTE6 plus the interval certificate under its trust assumption (CERT-IVb.md s.5). NOTE4 Thm F
  works only away from (1,..,1) and loses n^{1/4}; Thm G covers one moved exponent. So they do **not** close the range 4 <= n < n_0. NOTE7b gives n_0 = exp(10^13), far beyond interval arithmetic for the rest.
- **l >= 2 (GAP, not attempted).** The kernel for p^(l)(0) replaces 1/t^2 in (2.1) by another rational factor; Prop S and the Blaschke corrections do not depend on l. HEURISTIC: the same proof should work for each fixed l.
- Novelty of anything here: **not established** (no sweep was made, by instruction).

## 9. Failed approaches in this session, with the obstacle

- Fixed nodes of T for all h: the leading exponent of the weights is right, but interactions of order L^2/n and the loss of only ~sqrt L (not L) limit it to L << n^{2/3}. Replaced by scaling plus correction (section 3).
- Bernstein's extremal measure (theta function) as base for section 3: the third-order term of log B is off by n Re(z^{-3})/3, which needs L >> n^{1/3}. Replaced by the extremal measure of T itself.
- Shifting h to the right to avoid poles near the imaginary axis: needs a shift of about 2|S|/n, cost 8|S|, more than the gain 4|S|. Replaced by moving the contour to Re z = -1/n, where |1/B| <= 1.
- Solving exactly for the fixed-node polynomial Q when many exponents move: the operator loses a derivative. Replaced by a product ansatz with a small correcting density.
- The bound |D(iv)| <= C n^{-1/2} is **false** on the axis (the last nodes alone have mass about n^{-1/3}); hence the edge term in Lemma 3 and the cut at t = n in section 3.

## 10. Literature

Zenodo 10.5281/zenodo.25514911 was not re-read (NOTE4 s.6 summarises it; proof unchecked); nothing here uses it. Tools, each with a source or a proof:
- (Lag) |e^{-x/2}L_m(x)| <= 1 for x >= 0. CITED: NIST DLMF (18.14.8) with alpha = 0 (page read 28 Dec 2026).
- (KL) Kusmin-Landau: f continuously differentiable, f' monotone, ||f'|| >= theta on the interval (distance to the integers) implies |sum e^{2 pi i f(n)}| <= cot(pi theta/2) <= 2/(pi theta). CITED: Graham-Kolesnik, Van der Corput's Method of Exponential Sums, Thm 2.1
  (number and statement as quoted in arXiv:1205.0090, Thm 1.5; book not opened); a proof is in arXiv:2002.05982, Lemma 2(a) (monotone differences in [theta, 1-theta]; NOTE5's form follows by the mean value theorem, an integer shift and conjugation). Citation check 28 Dec 2026, see the working log (not included here).
- (V) Van der Corput: |f''| >= rho > 0 of one sign implies |sum_{a<n<=b} e^{2 pi i f(n)}| <= (|f'(b)-f'(a)|+2)(4 rho^{-1/2}+3). PROVED from (KL): with eta = (rho/pi)^{1/2} <= 1/2, f' meets at most Delta+2 windows |f'-k| < eta, each holding
  <= 2 eta/rho+1 terms, and at most Delta+2 gaps, each contributing <= 2/(pi eta); add. If eta > 1/2 there are at most Delta/rho+1 <= 1.3 Delta+1 terms. (Same shape: Titchmarsh, Theory of the Riemann Zeta-function, Thm 5.9, number as cited in arXiv:1210.6743; wording not seen. Only a pointer: (V) is proved here.)
- (Car) Carlson: ||f||_1 <= (2 pi ||f||_2 ||(t-t_0)f||_2)^{1/2}. PROVED: Cauchy-Schwarz with the weight mu^2+(t-t_0)^2 gives ||f||_1^2 <= (pi/mu)(mu^2||f||^2+||(t-t_0)f||^2); choose mu.
- (Hil) Hilbert: the kernel 1/(s+q) on (0,inf)^2 has L^2 norm <= pi. PROVED: Schur test with the weight s^{-1/2}.
- (Har) The Cauchy integral of f in L^2 of a vertical line has norm <= ||f|| on every parallel line. PROVED: by Plancherel it is multiplication of the Fourier transform by a factor in [0,1].
- (PL) Phragmen-Lindelof and two-constants: u subharmonic, u(z) <= o(|z|) in the half-plane (up to constants), or u bounded in a half-disc, is at most the harmonic extension of its boundary bound. CITED: Ransford, Potential Theory in the Complex Plane,
  Corollary 2.3.8 (half-plane: u <= A+B|z|, boundary lim sup <= 0 gives u <= L Re z, L = limsup u(x)/x; o(|z|) gives L <= 0; apply to u minus the harmonic extension) and Theorem 4.3.7 (two constants).
  Numbers as cited in Bergweiler-Eremenko (sector.pdf, Lemma 3.3) and arXiv:math/0203064, arXiv:1910.08474; book not opened. The earlier "Thm 2.3.2 ff." is withdrawn.
- (E) |(1+u)e^{-u}-1| <= e^{|u|^2}-1. PROVED: the left side is <= sum_{j>=2} (j-1)|u|^j/j! = 1+(r-1)e^r, r = |u|; and (r-1)e^r+1 = int_0^r se^s ds <= int_0^r 2s e^{s^2} ds, because e^s <= 2e^{s^2} (s-s^2 <= 1/4 < log 2).

## 11. Checks

check_note5.py, COMPUTED in floating point on 28 Dec 2026 for n = 8, 16, 32 (log not included here; no certificate): T by exchange for n = 8..32; (1.5); Theta' against a; axis size of D; formula 4.1 for random h. Also the older owed scripts (check_note4.py, check_local.py, scan.py n = 4, 5).

## Review record and fixes (Claude Opus 5.6 medium, read-only, on an earlier draft; Claude-reviewed (same family), not verified)
Verdict HOLDS WITH FIXES. All six attack lines tried (Prop S, Lemma 2/3, s.3 arc and line bounds, s.5 recursion and limit order, (6.1), compactness coverage); no fatal error. One step false as written (fix 1), repaired in one line. Novelty not checked; cited sources judged from memory. Reviewer's floating-point sanity script (~12 s, not a proof): weights identities to 1e-39 or better at n = 8, 16, 26; arc log-ratio * Y/(L cos phi) max -0.38/-0.62/-0.71 at Y = 10/30/100, consistent with the limit -3/4.
1. Lemma 3(ii), |v| >= sqrt n: the claimed bound does not follow from n^3(1+|z|)^3 or (i). Repair: on the axis |E| <= |v| + sum|c_i^g| + |P| <= |v| + Cn; Phragmen-Lindelof gives |E(z)| <= C(n+|z|) on the right half-plane; for |z| >= sqrt n the target C(n|z|)^{-1/2}(1+|z|)^5 >= c|z|^{7/2} dominates n+|z|. Rest of (ii) unchanged.
2. s.4, bound on |g-1|: does not follow from |1+u| <= exp(Re u + |u|^2/2) (Schwarz gives only sqrt(L)|tau|; the factor L is needed in Case 2). Repair: g = e^{tau sum w_k} prod (1+tau w_k)e^{-tau w_k}; use |(1+u)e^{-u}| <= e^{|u|^2/2} and |(1+u)e^{-u}-1| <= C|u|^2 e^{C|u|^2}, telescope, with sum w_k = O(L), sum|w_k|^2 = O(L).
3. s.4-6, order of constants (uniformity is real; state it): subsequence chosen once, before r; S independent of r for r < 1; delta fixed independently of r (finitely many limits with |a| >= 1/2, the rest Re h >= 1/2); C_1 (so C theta) may depend on delta, r and the limit configuration, harmless since the order is n -> inf, then theta -> 0, then r -> 0; c in Case 1 from one fixed far exponent or L*, independent of r; avoid the countably many r equal to some limit |a_(i)|.
4. s.1.3: "costs C log n" needs ell bounded below and line 47 needs t_{n-1} >= cn. Move (1.5) earlier (it is algebraic): t_{n-1} >= (n-1)M/(M-1) > n-1, so a(t_{n-1}) <= C and ell >= c.
5. s.3: move the cut t_i < n to the nearest zero of T (Lemma 2 contour needs it); changes O(1) nodes of mass O(1/n).
6. s.5: second formula for |z-s_j| >= x_j/4, Cauchy/maximum principle on |z-s_j| < x_j/4 (no disc shrinking); cost j bounded using sup_{Q_i}|E_1| for i <= j with x_j <= x_i.
7. s.10 citations: van der Corput (Titchmarsh Thm 5.9) hypotheses met. Carlson, Hilbert, Hardy-space line bound, Phragmen-Lindelof, two-constants, Laguerre bound still need source and number: CITED-incomplete until added.
8. s.4.1: eps_n depends on K (so delta) and L_0, not on h (Case 2 needs this). In 4.2 drop "up to sign": the identity is exact with sign +.
**Status of the fixes (Claude Opus 5.6, 28 Dec 2026): all eight APPLIED in the text above.** 1: Lemma 3 (i), (ii). 2: s.4 Multiplier, tool (E). 3: s.4 set-up ("Order of constants"), s.6 Case 1. 4: s.1.3. 5: s.3 Base measure. 6: s.5 Costs. 7: s.10 (tools proved or cited; two numbers still
marked UNCHECKED or second-hand). 8: s.4.1, 4.2. Not yet re-reviewed. A cross-family review should attack Lemma 2, Lemma 3 and s.5 hardest, or go straight to NOTE7, which avoids the compactness.

**Final cross-family review (GPT Sol, codex gpt-6.2-sol, read-only, on the frozen text; AI review, not peer review), 28 Dec 2026, about 17:30Z:** Thm P HOLDS WITH FIXES. F1 (Lemma 3(ii)), F2 (section 3 connectors) and F3 (domain, Cor P') are applied in this file; exact old and new text in PROVENANCE.md. The new text was checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed.

## 12. What a reviewer should attack first

1. Section 1.1 and 1.3 (T = cos Theta, clock law): everything rests on it. 2. Lemma 2 (contour for the low nodes, second-derivative test near the edge) and Lemma 3(ii),(iii).
3. Section 3: the inequality |b(z/gamma)^n/B| <= 1 on the arc, and |B| <= C on Re z = -2/n. 4. Section 5: recursion with several exponents near the axis, order of the limits n, theta, r. 5. (6.1).
