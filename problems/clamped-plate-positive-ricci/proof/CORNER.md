# The near-full-volume corner: the torsion bound and the closing step
Units n-1 = 1, |M| = 1, eps = 1-V, I = I_n, H = I(eps)/eps, X = eps H^4, P = p/eps.

## 2. A true bound. PROVED (by hand)
al, v1, t2 = 1/(2al-1), h2 as in roundAN-notes.md section 4: I(v) >= iota (v/eps)^al for co-volume v in [eps,v1], al > 3/4, and h2 >= int_{v1}^{1/2} dv/I^2. b = I_g(p)/(p (2 log 1/p)^(1/2)), lp = log(1/p), Hg = Gaussian profile over volume. Split Th1/p by the volume v:
- **v <= p:** (1/p) int_0^p v^2/I^2 <= 1/(2 b^2 lp), because I >= I_g >= b v (2 log 1/v)^(1/2) there (section 1 of roundAN).
- **p <= v <= 1/2:** int v/I^2 <= int dv/(v Hg(v)^2). Put v = Phi(-x): this is int_0^{x_p} dx/Hg <= (pi/2)^(1/2) + log max(1, x_p), since 1/Hg <= min((pi/2)^(1/2), 1/x). As Phi(-x) <= exp(-x^2/2)/2, x_p^2 <= 2 log(1/(2p)). So the part is at most J = (pi/2)^(1/2) + log(2 log(1/(2p)))/2.
- **1/2 <= v <= V:** v <= 1; in co-volume, int_eps^{v1} <= (eps/iota^2) int_1^inf s^(-2al) ds = t2/(eps H^2), and the rest is at most h2.

**Th1/p <= t2/(eps H^2) + R, R = h2 + J + 1/(2 b^2 lp).**

## 3. All eps <= eps0 and all n in a range, from one evaluation. PROVED (by hand; it uses the earlier claim that the other entries are at their worst at eps0)
The first term grows as eps -> 0, so the old sentence "everything is worst at eps0" does not cover it.
Here v1 = a eps0 is fixed; al, t2, h2, b1, b2 are taken once, at eps0, and hold for all eps <= eps0. (The elasticity of I_n is at least al on all of (0, v1], so I(v) >= iota (v/eps)^al on [eps, v1] for every eps <= eps0; since C falls as v grows. The extra runs at 1e-7 to 1e-12 use v1 = a eps and are separate evaluations, not instances of this argument.)
- k p^(1/2) <= k1 (P X)^(1/2), so (Th1 k^2 p)^(1/2) <= H k1 P^(1/2) tau, tau = (t2 + R X/H^2)^(1/2).
- **As eps decreases from eps0 to 0, the bound tau decreases** (tau is largest at eps0). R X = X h2 + X J + X/(2 b^2 lp), and H does not decrease. X decreases: X <= X0 (eps/eps0)^(4al-3). h2 is fixed at eps0 and 1/lp decreases, so the first and last terms decrease. J itself increases, but log J only at the rate 1/(2 log(1/(2p)) J) per unit of log(1/eps). That rate is largest at eps0, because log(1/(2p)) and J both increase; the program asserts there that 4al-3 is larger, so X J decreases for all eps <= eps0. In that test J is a full Arb enclosure; the upper end is used only in the bound for Th1. H >= Hl := H(n2,eps0).
- The other part of Th1^(1/2) b0 is Lam p/(lambda V) (Th1/p)^(1/2) <= H tau X^(1/2)/w1 . p/(lambda V), which after division by H also decreases as eps decreases.
- lambda(p) >= H^2/4: Cheeger with p <= eps (P < 1 is asserted). The matrix now uses this value only, not the larger one from the Gaussian half-space; that costs margin for n >= 15.
- Put h = H/Hl >= 1. For x >= 0 (enough, since all off-diagonal entries are <= 0) the form is at least h^2 (d(x) - rho (w1.x)^2) - 2 h rho (w1.x)(w2.x) - r(x), where d comes from the lambda terms, w1 from Th1, and w2, r >= 0 from the unchanged entries. Divided by h^2 it increases in h. So positivity at h = 1 gives all eps <= eps0 and all n in the range. QED

## 4. Closing. CERT (Arb, corner-arb2.py; log records/corner.txt)
The matrix and ranges are those of roundAN-notes.md, sections 1 and 4. Program: `code/corner-arb2.py`; earlier output: `records/corner.txt`.

| n | margin, eps0 = 1e-6 | eps0 = 1.1e-6 (join with AS) |
| --- | --- | --- |
| 7 | **374** | 354 |
| 8 | **336** | 319 |
| 9, 10 | **178** | 157 |
| 11 to 14 | **58.9** | 50.1 |
| 15 to 30 | **9.45** | 8.05 |
| 31 to infinity | **17.8** | 15.4 |

Both evaluations must exceed 1; the proof uses no other.
