# one simple inequality for the AF side, and the corner V -> 1
Units n-1 = 1, |M| = 1, mu = 1/(n-1), nu = 1/n, V = fraction, eps = 1-V, I = I_n. Setting: an optimal set with Lam = r Lam* <= Lam*, k^2 <= r k*^2, Lam <= 1 (optimal-note.md, Theorem C). Claim to reach: p = |{z<0}| = 0. Notation as in roundAK-notes.md, section 2; the lemmas behind the inputs are in [roundAB-notes.md](roundAB-notes.md).

## 0. Result
1. **THE inequality** (section 1): one 3x3 matrix test covers all D/A, all L/A **and all p in (0,p1] at once**, p -> 0 included; about 45 to 140 scalar tests exclude p in [p1,V]. No grid in p, D/A, L/A. PROVED that it suffices. It beats the reviewer's version (2.37 with p-boxes): **margin 2.43** at (n = infinity, .88). COMPUTED.
2. A better loss bound near p = V (kb^2 p <= Lam(1+D)) removes the weak spot there. In the limit n = infinity the AF side now passes down to **V = .82 (1.62)**; at .86: 2.09. For n = 7 it passes from .86 (15.3), so **it overlaps part AG's certified range (n = 7 to .8758)**: gap 6 of AK is gone, in floating point.
3. **Inputs may be crude:** all inputs 5 % worse in the bad direction: 2.03 at the weakest point; 10 %: 1.66.
4. **Two caps: the sharp nu_2 is not needed.** The share min(.003, eps/25) is enough (margin 2.28 at .88). **For eps <= 3e-3 no two-cap condition is needed at all** (section 3). The sharp nu_2 would be very hard to certify: just above it S is only 1e-2 to 1e-9 of its terms.
5. **Corner: the closing holds for all n >= 7, mu = 0 included, and all eps <= 1e-6**, margin at least 9.4 (see CORNER.md). PROVED by hand given the cited facts, apart from floating evaluation of closed formulas (section 4). No two-cap theorem is used there. 1e-5 was not reached.

## 1. THE inequality. PROVED (sufficiency)
Inputs from the cap: Lam*, K = Lam*^(1/2), k*, Lam2, C0 = Lam2/(Lam2-Lam*), M* = int u*, n1 = (V-M*^2)^(1/2), C2, torsion function T(s), and four integrals over the last piece y of the cap: gt(y) = int_{V-y}^V (V-s)/I^2, h(y) = int_{V-y}^V ds/I^2, E(t) = int((-f*-t k*)_+)^2 for t = .5,.35,.25,.15,.08, lambda(p) (Faber-Krahn).
**Step A, losses at p (each is monotone in p).**
- g = min(|G 1_N| on the top share, 1/lambda(p)); B(p) = min( p^(1/2)/lambda(p), (int over the top min(p,share) of (T-T(p))^2)^(1/2) ).
- kB: for p in (0,p1]: k* B. For a box [pa,pb]: min(k*, (Lam*(1+D)/pa)^(1/2)) B(pb), D <= kB^2/lg (a few rounds, starting from D = infinity).
 *Proof.* If kb = Lam mean(z) <= 0 the loss is at most Lam(g^2+B^2/V)A < A, so A = 0. If kb > 0: z < 0 on w0, so p mean(z)^2 <= int(z-mean)^2 = (1+D)/Lam. And D <= 2 kb B A^(1/2) - lg A <= (kb B)^2/lg.
- lg = 1-Lam*(g^2+B^2/V); Am = (2kB/lg)^2; Lm = kB^2/lg; r = 1-Lm/(1-Am); l = (Lm/r)^(1/2); al = (1-Am)^(1/2)-C0^(1/2) l; a1 = (1-Am-C0 l^2)^(1/2); s0 = C0^(1/2) l; MT = M*(1-s0^2)^(1/2)+s0 n1 (or V^(1/2)); Ml = a1 M* - s0 n1.
- q (lower bound for Lam* m): start q = t al k* for the largest listed t with al^2 E(t) > C0 Lam* l^2; then a few rounds: y = least value with min over M in {Ml, MT} of 2 M gt(y)(q - Lam* M h(y)) >= l^2 (**corrected 2026-12-29**, outside reviews 3 and 4: the crossing was written with MT only; the cost is concave in M, so the smaller endpoint bounds the interval; as-lib.py already takes the minimum), **(R38, a)** Cx = sup over 0 < y' <= y of Lam* MT h(y')/cost(y')^(1/2), the limit y' -> 0 included (the closing uses l' = (L/A)^(1/2), which may be smaller than l, so the end point alone is not enough), cost = the smaller of the values at M = Ml and M = MT, q = max(q, a1 k* - (C2+Cx) l). (The layer cost with phi_s = sup_{t>=s} F0(t)/t, which decreases by definition (AK 2.4 as corrected), and phi_s >= F0(s)/s, int_s^V h <= (V-s) h(s).)
**(E) Exclusion** of p in [pa,pb]: 2 q Ml gt(pa) > l^2, or, for pa > .3V, al^2 lambda(V-pa)^2 > Lam*, with losses at pb.
*The term u^2 on {u > 0, z < 0}* (raised in R38) is part of A, because A is the integral of u^2 over the union of {u<0} and {z<0} (roundAB-notes.md, section 0). An earlier line here treated it as a separate term that cancels in the closing; that is not enough for the closeness bound a1.
**(C) Closing for all p in (0,p1].** With x = (D/A)^(1/2), y = (L/A)^(1/2), dbar/A^(1/2) <= b0+b1 y:
 b0 = Lam* B/V + hf(2kB+(1-lg)Am^(1/2)), b1 = C2+Cx+hf(C0-1)l, hf = k*/(1+r^(1/2) a1), ee = Lam* B^2/V, all at p1.
AK's closing K(D+L)+2 int P^2 <= 2 int t delta + int theta delta^2 + K e, with [Z]_+^2 >= 2 y0 Z - y0^2 (any y0 >= 0), Z = (1+x^2+y^2-ee)/2 - Kx/lambda, follows if for each range x0 <= x <= x1 of (0,.15), (.15,.35), (.35,.7), (.7,inf) there is y0 with **S - rho v v^T positive definite**, rho = 1 (rho = margin):
 S11 = 2 lambda(y0(1-ee)-y0^2) - rho(K ee + 2 p1^(1/2) b0), S12 = -(2y0+rho)K, S13 = -rho p1^(1/2) b1, S22 = S33 = K r^(1/2)+2 lambda y0, S23 = 0, lambda = lambda(p1);
 first range: v = (Th1^(1/2) b0 + TH(x1)^(1/2) K x1, 0, Th1^(1/2) b1); others: v = (Th1^(1/2) b0, TH(x0)^(1/2) K, Th1^(1/2) b1), Th1 = int_0^p1 T.
 *Why.* int theta delta^2 <= (|theta^(1/2)(delta-dbar)| + dbar Th1^(1/2))^2; the first square is at most Lam D TH(x), TH = mean of theta* over the top sigma = Lam D/(4k^2). TH decreases in x, x^2 TH increases in x.
**p -> 0 (item 7).** As p falls from p1: lambda rises; B, Am, l, b0, b1, ee, p^(1/2), Th1 fall. Only TH needs an argument, since sigma -> 0:
 theta* at t is at most int min(.)/I^2, so TH <= int min(t/sigma,1) min(t,p)/I^2 dt. Let b = I_g(p1)/(p1 (2 log 1/p1)^(1/2)), I_g the Gaussian profile. Then I >= I_g >= b t (2 log 1/t)^(1/2) for t <= p1 [H = I_g/t as a function of x: H^2 is a convex function of 2 log 1/t, zero at 0, because d(H^2)/d(2 log 1/t) = H' and H is convex (sources-note.md section 3; first Sampford 1953); so H^2/(2 log 1/t) increases]. Hence with lp = log(1/p1)
 **TH(x) <= 1/(b^2 lp) + p1 h(V-p1) + log(3 + log_+(z/x^2)/lp)/(2 b^2)**, z = 16 k*^4/(Lam r^2 lg^2 lambda^2 cg^2), cg = q Ml/I(min(eps+p1,1/2))^2,
 because sigma >= x^2 p^3/z: the gain gives A >= (cg r lg lambda/(2k))^2 p^3 (gt(p) >= p^2/(2I(eps+p)^2), B <= p^(1/2)/lambda). The bound does not depend on p in (0,p1]. QED
**Direction of every input** (which end of its enclosure to use; margin falls when): Lam*, K, k* (in losses, b0, b1), C0, C2, n1, MT, T, B, g, share, h, TH, Th1 are too LARGE; M*, k* (in q), E(t), gt, lambda(p), lambda(V-p), I are too SMALL. **(R38, b)** Three inputs enter both ways, so an enclosure must use both ends: k*; Lam* and K (small K is bad in S22 and S33, small Lam* in z); M* (large is bad in MT). I in cg: LARGE is bad.
**Range:** Lam* <= 1 is needed (Phi needs K <= 1). For n = 7 this starts at about V = .856.

## 2. Table. COMPUTED (an-ineq.py, sharp two-cap share; need > 1)
| eps | infinity | 300 | 100 | 50 | 30 | 20 | 12 | 8 | 7 | 6 |
|---|---|---|---|---|---|---|---|---|---|---|
| .14 | 2.09 | 2.16 | 2.29 | 2.50 | 2.85 | 3.40 | 5.12 | 10.1 | 15.3 | - |
| **.12** | **2.43** | 2.50 | 2.66 | 2.91 | 3.32 | 3.98 | 5.99 | 12.3 | 18.8 | 43 |
| .10 | 2.84 | 2.91 | 3.10 | 3.40 | 3.92 | 4.73 | 7.20 | 15.2 | 23.8 | 58 |
| .05 | 4.73 | 4.87 | 5.20 | 5.67 | 6.68 | 8.16 | 13 | 32 | 53 | 157 |
| .01 | 11.2 | 11.6 | 12.6 | 14.2 | 17 | 22 | 40 | 129 | 280 | 1300 |
| 1e-3 | 30 | 31 | 34 | 40 | 50 | 69 | 153 | 770 | 2200 | 1e4 |
| 1e-6 | 598 | 635 | 726 | 908 | 1270 | 2130 | 8460 | 4e3 (*) | 1e4 (*) | not run |
n = 2000 at .12, .10, .07, .05, .02: 2.45, 2.85, 3.75, 4.75, 8.03. (*) cut off at 1e4 or limited by the p range tried. Further down at n = infinity: V = .85, .84, .82, .80: 1.96, 1.82, 1.62, .67. **The margin grows with eps -> 0 and with 1/n; the only tight place is large n near the join.** Best p1 at .88: .0041; 48 tests.
AK's program (after the fix of M) gives 2.62 at (infinity, .88) and 3.65 at (30, .88): the price of the simple form is 7 to 9 %.

## 3. The share nu_2 at EVERY share, uniformly in mu
**(R38, e)** The share is relative: |N| <= share*V. So the two-cap condition is needed for all a in [share*V, V/2].
Needed: J(b) >= 0 or h(a)+h(b) < 0, a+b = V, for all a in [share*V, V/2]. **Take share = min(.003, eps/25), not the sharp value.** COMPUTED (an-share.py): margin, then S(a)/(2Ka) at the share (it is the largest of 9 points up to 1/2):
| eps | n = infinity | 30 | 7 |
|---|---|---|---|
| .14 | 2.02, -.0036 | 2.59, -.0066 | 6.7, -.012 |
| .12 | 2.28, -.0071 | 2.94, -.0097 | 7.8, -.014 |
| .05 | 4.32, -.022 | 5.72, -.023 | 17, -.023 |
| .01 | 10.1, -.028 | 14.4, -.027 | 65, -.024 |
| 1e-3 | 27, -.032 | 42, -.030 | 317, -.025 |
| 1e-5 | 192, -.036 | 328, -.034 | 3100, -.028 |
**No two caps for eps <= 3e-3.** COMPUTED (`corner` option: the start of section 4, item 4, with true cap data, then (C)): margins
| eps | n = infinity | 30 | 12 | 7 |
|---|---|---|---|---|
| 5e-3 | fails | fails | fails | fails |
| 3e-3 | 20.7 | 36.5 | 132 | 2400 |
| 1e-3 | 32.8 | 60.9 | 259 | 8800 |
So two caps are needed only for eps in [3e-3, .14], where S/(2Ka) at the share is between -.004 and -.03; the rows 1e-3 and 1e-5 above are not needed.
Share .004 at .88 still gives 1.63; .006 gives nothing.
**Plan (GUESS, not run):** (i) from a = .27 to 1/2: the C1-side step S < 1 (AK section 6; AG for n <= 12), same condition; the C1 side stops needing it below its p0, so the AF side needs the extra range [share, p0]. (ii) There divide by a: S/a = 2K - ... has first-order size 1e-2, so h(a)/a and h(b)/a must be enclosed to about 1e-3 relative. For h(a): Lemma K3 (a), (b) with v >= wC/(1+(1+mu)C^2) alone lose O(1/C^2), too much; start the Moebius steps at x = -5 and carry h/v as one ratio. For h(b), b near V: h vanishes at the edge R, so use h(b)/a = -(mean slope of h over the piece a), not the difference. ak-box.py does neither yet. Tightest cell: n = infinity, eps = .14, needs relative width below .0036; from eps = .10 on, .01 is enough.

## 4. The corner. Theorem (PROVED by hand given the citations and the floating evaluation of closed formulas)
**For every n >= 7, n = infinity included, and every eps <= eps0 = 1e-6, an optimal set with Lam <= Lam*, k <= k* has p = 0.** On any M with Ric >= n-1.
Cited: I_M >= I_n >= I_n' >= I_g for n <= n' (Levy-Gromov; the rest proved in sources-note.md section 2); I_n^(n/(n-1)) concave (same place); Gaussian Faber-Krahn; Cheeger; Lichnerowicz (first eigenvalue n/(n-1) >= 1); Lemmas 1 and 3 of roundAL-notes.md; section 1.
Variables: H = I(eps)/eps, X = eps H^4, iota = I(eps). v = co-volume.
1. **Profile.** With C the mean curvature at v, w = I: v >= wC/(1+(1+mu)C^2) [the difference has derivative >= 0: C^2(1+(1+mu)C^2)-(1+mu C^2)(1-(1+mu)C^2) = -1+2C^2+(1+mu)^2C^4 <= (1+(1+mu)C^2)^2]. So vI'/I = vC/w >= 1/(1+mu+C^-2), and C >= [H+(H^2-4(1+mu))^(1/2)]/(2(1+mu)) (the larger root, by continuity from v = 0). This gives al > 3/4 with I(v) >= iota (v/eps)^al on [eps,v1], and I(v) <= iota (v/eps)^((n-1)/n). X increases with eps, H decreases: so eps0 is the worst case.
2. **Lam*.** 1/(W+1) <= Lam* <= 1/W, W = variance integral of the torsion function. W >= w1/X, w1 = (1-v2)^3 int_1^rho (int_s^rho t^(-2(n-1)/n) dt)^2 ds, rho = v2/eps. W <= ((w2/X)^(1/2)+b2^(1/2))^2, w2 = 1/((2al-1)^2(4al-3)), b2 an integral over [v1,1], independent of eps.
3. **k*.** k*V = Lam* int T u*, both factors radially decreasing, so int T u* >= tau M*/V; and int T u* <= tau M*/V + (W Lam*)^(1/2) <= tau/V+1. tau = int T lies between t1 H^2/X and t2 H^2/X + b1. So k*/H^2 lies between two constants. M*^2 >= 1-Lam*. C2 <= (C0 Lam*)^(1/2)/V (1+k*^2 V/M*^2)^(1/2). C0 <= 1/(1-Lam*).
4. **Start without two caps.** Choose the sign of u with int u >= 0. Let v = int(z-mean)^2 = (1+D)/Lam, phi solve -Lap phi = (z-mean)1_Omega on M: int grad z.grad phi = v, |grad phi|^2 <= v, so int uz = |grad z|^2 >= v. Also int uz <= mean(z) int u + (Lam v)^(1/2). So kb >= (1+D) - Lam(1+D)^(1/2), and p kb^2 <= Lam(1+D) gives **p <= Lam/(1-Lam)^2**. Losses use B = p^(1/2)/lambda(p), g = 1/lambda(p) only, kB <= (Lam(1+D))^(1/2)/lambda.
5. **Edge of f*.** -f* >= k*-Lam* y/iota^2, so E(t) >= ((1-t)k*)^3 iota^2/(3 Lam*). Excludes the wrong branch.
6. **Layer.** I(eps+y) <= iota(1+y/eps): with Q = q/H^2, e1 = QX/Lam*, eta = y/eps, cost >= M Q Phi(eta), Phi = 2 int_0^eta s(1-s/(2e1))/(1+s)^2 ds up to e1, constant slope term after it; Lam x <= (Lam/X) H^2 (1-(1+eta)^(1-2al))/(2al-1).
7. **Iterate:** kb >= r q - Lam Am^(1/2) B/V; p <= Lam(1+D)/kb^2; p <= k^2 I(eps+p)^2/(lambda^2 lg q Ml) (the factor r is left out here on purpose: k^2 <= r k*^2 cancels it, R55). p/eps drops from 1e4 to about 1e-4 in four or five rounds.
8. **Close** with (C) of section 1, dropping K r^(1/2) in S22, S33. T has source 1 on the whole cap, not on {z<0}, and Th1/p is about 1/(eps H^2). Here v1 = a eps0 is fixed; al, t2, h2, b1, b2 are taken once, at eps0, and hold for all eps <= eps0 (since C falls as v grows).
 - Th1/p <= t2/(eps H^2) + R, R = h2 + J + 1/(2 b^2 lp) (X R decreases as eps decreases; test and direction in CORNER.md, section 3), h2 = int over co-volume [v1,1/2] of 1/I^2, J = (pi/2)^(1/2) + log(2 log(1/(2p)))/2.
 - The first term grows as eps -> 0, so "worse at eps0" fails for Th1 alone. With k p^(1/2) <= k1 (P X)^(1/2) one gets (Th1 k^2 p)^(1/2) <= H k1 P^(1/2) (t2 + R X/H^2)^(1/2), and lambda >= H^2/4 (Cheeger, p <= eps). With h = H/H(n2,eps0) >= 1: v = h w1 + w2, the lambda terms scale as h^2, all other entries are at their worst at eps0 and have the bad sign. So the form divided by h^2 increases in h on x >= 0, and positivity at h = 1 gives all eps <= eps0. Details: CORNER.md, section 3.
**(R38, c)** For a range n1 < n2, k p^(1/2) is bounded by k1 (P X)^(1/2), k1 >= k*/H^2, P >= p/eps, X from n1 (not by k1 H(n2)^2 p^(1/2)); The table is in Arb (corner-arb2.py, which replaces review-round38/corner_arb.py).
Everything is written in X, H, p/eps, p, k/H^2 and gets worse as X grows or H falls, except Th1 (item 8) and **(R38, d)** the starting P = H^4/(w1(1-Lam)^2), which is harmless: round 1 uses it through p = Lam/(1-Lam)^2, which falls with X, and through the bound lambda >= (H^2/4) P^(-2(1-al)) (R42). There H^2 P^(-2(1-al)) = H^(8al-6) (w1(1-Lam)^2)^(2(1-al)), and al > 3/4, so this grows with H (w1 grows and Lam falls as eps falls): eps0 is again the worst case. So one evaluation per range of n covers all eps <= eps0 (Lo alone is not monotone; only Lo/X and X^4/Lo are used):
| n | X | H | al | Lam* <= | k*/H^2 in | final p/eps | margin |
|---|---|---|---|---|---|---|---|
| 7 | .057 | 15.4 | .833 | .014 | .10 to .37 | 2e-5 | 374 |
| 8 | .029 | 13.0 | .846 | .0087 | .13 to .44 | 2e-5 | 336 |
| 9, 10 | .017 | 10.4 | .853 | .0070 | .15 to .59 | 6e-5 | 178 |
| 11 to 14 | .0084 | 8.15 | .863 | .0046 | .17 to .77 | 1e-4 | 58.9 |
| 15 to 30 | .0038 | 6.13 | .870 | .0030 | .18 to 1.08 | 2e-4 | **9.45** |
| 31 to infinity (mu in [0,1/30]) | .0014 | 4.95 | .899 | .0014 | .23 to 1.34 | 1e-4 | 17.8 |
Real n inside a range is covered too, if the profile comparison is used for real dimension (sources-note.md section 2). Between ranges (7 < n < 8 and so on) it is not evaluated; not needed.
Control: true cap values at eps = 1e-6, 1e-8, n = 7, 9, 14, 31, infinity lie inside items 1 to 3.
