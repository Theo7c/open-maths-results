# THE inequality on the whole region, n continuous
Units n-1 = 1, |M| = 1, mu = 1/(n-1), nu = 1/n, V = 1-eps, I = I_n. Notation of roundAN-notes.md (as corrected after R38).

## 0. Result
**COMPUTER-PROVED: the tests (E) and (C) of roundAN section 1 hold with margin at least 1.5 for every real nu in [0, .143] (n >= 7, n = infinity included) and every eps in [1e-6, .14].** Hypotheses:
- eps >= .003: |N| <= min(.003, eps/25) V. This is part AT's theorem (roundAT-notes.md, R39 HOLDS; nu <= 1/7).
- eps <= .003: nothing about two caps; the start p <= Lam/(1-Lam)^2 of roundAN section 4, item 4.
- Lam* <= 1 is checked on every box, not assumed.
The region needed after parts AR and AH (nu <= 1/13, eps <= .085) is inside. Below 1e-6: roundAN section 4 (corner-arb2.py). So, **if AN section 1, AT, the corner and this note all hold, p = |{z<0}| = 0 for every V in [.86, 1), n >= 7.**

| part | eps | boxes tried | passed | open | core time |
|---|---|---|---|---|---|
| 1, with the share | .003 to .14 | 210 | 170 | 0 | 14 s |
| 2, no two caps | 1e-6 to .003 | 1490 | 799 | 0 | 50 s |
No long run was needed: **about one minute in all**, against my guess of 2 to 8 core hours. Largest boxes: nu width .0715; eps width 6 % in part 1, 16 % in part 2.

## 1. Why it is cheap: everything depends on the profile only
**Lemma 1 (PROVED). I_nu increases with nu.** Let mu2 < mu1 and suppose I2/I1 has a maximum > 1. There the log-derivatives agree (= a), and I I'' = -(1+mu I'^2) gives 1/I2^2+mu2 a^2 >= 1/I1^2+mu1 a^2, a contradiction; I2/I1 -> 0 at the ends. (R39, fix b, is the same argument.)
**Lemma 2 (PROVED).** I is concave, so W = 1/I^2 is convex and |W'| <= 2/(c I^2). Hence int W * hat lies between the midpoint tangent and the trapezoid.
A box [n0,n1] x [e0,e1] therefore needs two profiles: I_n0(e0+t) below, I_n1(e1+t) above, t = V-s; on the pole half I_n0(s) and I_n1(s). The middle of the cap has a sliver of unknown width in [0, e1-e0]. Nodes of I and of the volume: Arb, 90 bits. All later sums are directed intervals (rig.py, since 2026-12-29; proofs in ROUNDING.md); the older outward factors 1 -+ 1e-9 are kept on top. No ODE, no derivative in nu or eps, no Taylor model: centred forms were considered and are not needed.
| input | enclosure (PROVED) |
|---|---|
| Lam* | step trial function f; Rayleigh quotient from one side, Temple from the other; residual e in L2 with interval increments |
| u*, M*, n1, k*, E(t) | sin(angle) <= e/(rho-m2), m2 = Lam2^(-1) from above; G f = c u* + s', s' orthogonal to u*, |s'| <= sin * m2^(1/2) |
| C2 | |T - <T,u*>u*| <= |T - a G f| + a |s'| (one difference, not three terms) |
| Lam2 | (second Dirichlet eigenvalue)^2, compression |
| lambda(p), Lam2 | Pruefer phase with 1/I^2 replaced by its cell maximum: zeros come too early. Start at the pole: G' = la + G^2/I^2 has the supersolution la s/(1-2X), X = la s^2/I^2 <= 1/4 |
| B(p) | int (T(s)-T(p))_+^2 directly, as int_s^p of positive terms |
| g = norm of G 1_N | Collatz-Wielandt quotient off the first cell plus the first diagonal block |
| gt, h, Th1, tail of 1/I^2 | sums of cell bounds; index pairs (gt, h) belong to the same point y |
Both ends are used where R38 (b) asks: k*, Lam*, M*. Cx is the supremum over all l' <= l (R38, a), with the first cell by hand: h(y)/cost^(1/2) <= (1+y/eps)/(I(eps)(Ml Q)^(1/2)), Q = q - Lam* MT h. The share enters at its largest value on the box, min(.003, e1/25)(1-e0).

## 4. Gaps, weakest first
1. as-lib.py was read line by line in R42, by the same model family. A second code there agrees at eight points, but is partly floating; there is no fully interval second code.
2. The result is only as good as roundAN section 1 (R38: HOLDS WITH FIX) and the choice of the share in roundAT.
3. **Rounding of the Pruefer phase, new proof (after R54; replaces the 1+1e-13 argument, which was not a proof).** PROVED, with elementary facts of IEEE double arithmetic (+ - * / sqrt correctly rounded, u = 2^-53).
   - *Exact scheme.* For lam > 0, r = lam^(1/2), let G = -I^2 y'/y, so G' = lam + G^2/I^2, G >= 0 from the pole. Let q_j >= sup 1/I on cell j (I increases on (0, 1/2], low() is a lower bound; symmetric beyond 1/2). Put tan th = q_j G/r. On the cell the comparison solution has th' = r q_j; where q jumps by the factor g, tan th' = g tan th in the same quadrant (the axes stay fixed). Both maps increase with th. So if a number >= the exact th is put in, and the exact map at that number is bounded above, the bound stays >= the exact th, and by comparison >= the true phase. Zeros of y are at th = pi/2, 3pi/2, so they are found no later than the true ones; the code records the left end of the cell.
   - *The jump without tan or arctan.* th' - th = arctan w, w = (g-1) sin 2th/(2 + (g-1)(1 - cos 2th)): for f' with tan f' = g tan f, tan(f'-f) = (g-1) tan f/(1 + g tan^2 f) = (g-1) sin f cos f/(1 + (g-1) sin^2 f). It is periodic, so no quadrant is computed. |g-1| <= .05 is asserted, so |w| <= .027. For w > 0, arctan w <= w - w^3/3 + w^5/5; for w <= 0, arctan w <= w - w^3/3 (odd function, arctan t >= t - t^3/3 for t >= 0).
   - *Rounding.* 0 <= th <= 9. sincos2 reduces 2th by k pi/2, |k| <= 12: the double of pi/2 is off by 6.2e-17 and the products are rounded, together < 5e-15; on |y| <= .79 the Taylor sums of ten terms have remainder < 1e-18 and rounding < 1e-15. So sin and cos are within 1e-14. w is then off by less than |g-1| 1e-14 + 1e-16 < 1e-15, and th + w by a rounding of at most 9.1 u < 1.1e-15 (two operations). The exact jump map is exceeded by at least 1e-13 - 4e-15 > 0. On a cell, r q d carries at most 6u relative (r, q, the products) and the difference d at most 2u over the relative cell width .012, below 2e-14 relative; the factor 1+1e-12 covers this, and the sum's rounding is < 1e-13 as long as th < 100. Larger th is cut to 9 only after both zeros are recorded.
   - *Start, which solution (repair after R55, 2026-12-29).* G is the limit, as s0 -> 0, of the solutions G_0 of the same equation with G_0(s0) = 0. Put H = lam s/(1-2X), X = lam s^2/I^2. Then H' >= lam + H^2/I^2 is the same as 2sX' + X - 4X^2 >= 0, true because X increases (s/I does, I being concave) and X <= 1/4. As G_0(s0) = 0 < H(s0), every G_0 lies below H; they increase as s0 falls, so the limit exists and is <= H. A solution with G = O(s) is the one regular at the pole: the regular one has G = lam int_0^s y / y = O(s); if G1, G2 are two solutions, both O(s), then D = G1-G2 has D' = D (G1+G2)/I^2 with |G1+G2|/I^2 <= eps/s near the pole for any eps > 0 (s/I -> 0), so |D(s)| >= |D(a)| (s/a)^eps for s < a, which with eps < 1 and D = O(s) forces D(a) = 0. The word "supersolution" alone is not enough at nu = 0: there the singular solution has G ~ s x^2 (x the Gaussian coordinate), which also tends to 0.
   - *Start.* G <= lam s/(1-2X), X = lam s^2/I^2 <= .24, at s = a[0]; arctan by the alternating series cut after a positive term (x <= 1), plus 1e-13. If X > .24 the zero may lie before a[0]: it is recorded as 0, so lam(p) for small p falls back to a smaller lam. (Before, a[0] was recorded: false for p < 1e-19, never asked for.)
   - *Reading off.* z(lam) = lower bound of the zero, made decreasing in lam; lam(p) = the largest table value with z >= p. The volume nodes 1-b are rounded by u: factor 1-1e-14.
   - as-phase-check.py (a check, not needed for the proof): in Arb, sin and cos within 2.5e-15, least surplus of the jump 9.86e-14; nine full phase runs in Arb: the double zeros never later.
   The code accepts only finite positive numbers (function pos, and a check of every table after build).
4. Rounding elsewhere: doubles with outward factors argued by hand, not interval arithmetic throughout. scipy is used only to place nodes.
5. Tightest place: nu = 0, eps = .14 (outside the region now needed). Inside it: nu = 0, eps near .085.
6. The checks `c`, `p` compare with floating values; they cannot prove anything.
