# two caps near the share, all n >= 7 at once
Units n-1 = 1, |M| = 1, nu = 1/n, V = 1-eps, K = K*(V) = Lam*^(1/2), w = I = I_n.

## 0. Result
**COMPUTER-PROVED, for every real nu in [0,1/7] (n >= 7, n = infinity included) and every eps in [.003,.14]:** for a+b = V and all a in [share V, V/2], share = min(.003, eps/25): J(b) >= 0 or h(a)+h(b) < 0. (Relative share and the "or", as corrected after R38.)
1026 boxes in (eps,nu), none open, about 100 s of core time in total. Also closed: eps in [.14,.16], nu in [0,1/30] (60 boxes, barely: 1.014).
The certified quantity is T2/T1 > 1 (section 1), not S itself, so the .36 % cancellation of roundAN section 3 never appears.

## 1. The reduction. PROVED
In the volume variable v, with p = I'/I, q = J'/J: (wp)' = K-p^2, (wq)' = -K-q^2, h = w(p-q), h(0) = 0, and h(V) = 0 (clamped condition). For a in [0,V/2], b = V-a put
 X = h(a), d = w(-q-p)(a); Y = -h(b), s = w(p+q)(b). Then **both pairs solve the same system in a:**
 X' = 2K + X d/I(a)^2, d' = (X^2+d^2)/(2 I(a)^2), X = d = 0 at a = 0;
 Y' = 2K + Y s/I(eps+a)^2, s' = (s^2+Y^2)/(2 I(eps+a)^2), Y = 0, s = 2P at a = 0, P = w I'/I at V.
So h(a)+h(b) = X-Y = T1-T2, T1 = int X d/I(a)^2, T2 = int Y s/I(eps+a)^2: **the first-order terms 2Ka cancel exactly**, and T1 < T2 is a comparison of two positive terms.
**Scaling.** X = K X^, d = K^2 d^, T1 = K^3 T1^ (same for Y, s, T2): X^' = 2+K^2 X^ d^/I^2, d^' = (X^^2+K^2 d^^2)/(2I^2), s^(0) = 2P/K^2. All right sides increase in the unknowns, in K^2 and in 1/I^2.
**Monotone inputs, so only box corners are needed.**
- I_n(v) increases with nu (proved for real n: sources-note.md section 2). I(eps+a) increases in eps up to 1/2; beyond that use I(1/2).
- K*(V,nu) falls in V (extend by zero) and rises with nu: with g = I^2 u', Lam* = min int g'^2 / int (int_v^V g/I^2)^2, g(0) = g(V) = 0; |g| is as good as g, and the denominator falls when I rises.
- P: P' = K-P^2/I^2, so P rises with I, hence with nu, at fixed K; in v it rises, then falls, so its least value on an interval is at an end.
- P/K^2 = K^(-1) int_0^V I/I(V) falls in K (p rises with K).
Hence on a box [e0,e1] x [n0,n1]: K+ = K(1-e1,n1), K- = K(1-e0,n0); T1^ is bounded above with K+, I_(n0)(a); T2^ below with K-, I_(n1)(e1+a), s^(0) = 2 P(n0,K+)/K+^2, P the least at the two V ends.
**Strips.** T1^ and T2^ increase in a, so T1^(a_(i+1)) < T2^(a_i) covers [a_i,a_(i+1)].
**J(b) >= 0.** As K rises from 0, q(V) falls to -infinity at K = lambda_1(V), returns from +infinity and meets p > 0 at K*. So J' has no zero on (0,V] and J exactly one there. Y -> infinity at that zero; for larger a, J(b) > 0. The zero is bounded with Z = Y+s = 2wq: Z' >= Z^2/(2I^2), so it lies before a + 2 I(1/2)^2/Z. The march runs until this is below V/2, so J(a) > 0 on the part used, and a = b = V/2 falls under J(b) >= 0.

## 2. The code (at-cap.py)
- Corners in Arb, 100 bits: 2F1 by an own series with a geometric tail (python-flint's 2F1 returned nan from n = 300 on), Hermite functions at nu = 0. K+ is accepted if J(V) < 0 and p > q there; K- if J < 0, q > p and K- < 1 (below the second radial eigenvalue of any cap, so not on a later branch).
- I(v): chords below, tangents above (I is concave), nodes in Arb.
- March: a from 1e-7, ratio 1.004. Upper pair: an a-priori box (U,D) checked by one application of the monotone right side, then the step with that box. Lower pair: explicit Euler with I at the right end. Only positive doubles; every step is pushed outward by 1e-14.
- Start: on [0,a0] -q <= K' v/I with K' = K+K'^2 m^2, m = a0/I(a0) (v/I increases); so X^ <= (1+k)a0, d^ <= (1+k^2)a0 m^2, T1^ <= (1+k)(1+k^2)a0 m^4, k = K'/K.

## 3. Runs (at-log.txt)
| eps | nu | boxes | open | least T2/T1 | J(b) = 0 before a = | s |
|---|---|---|---|---|---|---|
| .03 to .14 | 0 to 1/30 | 160 | 0 | **1.251** (eps .1347 to .14, nu 0 to 1/120) | .314 | 16 |
| .003 to .03 | 0 to 1/30 | 117 | 0 | 7.39 | .450 | 16 |
| .03 to .14 | 1/30 to 1/7 | 400 | 0 | 1.728 | .315 | 28 |
| .003 to .03 | 1/30 to 1/7 | 349 | 0 | 10.4 | .450 | 38 |
| .14 to .16 (extra) | 0 to 1/30 | 60 | 0 | 1.014 | .306 | 19 |
The least ratio is always at the share: T1/(2Ka) is nearly constant in a, T2/(2Ka) nearly linear.
A smaller share looks possible where the ratio is large (.05 of the share closed for eps .003 to .004, nu <= 1/30). Below eps = .003 nothing was run (not needed by roundAN section 3).

## 6. Corrections 
- In the table of section 3, "J(b) = 0 before a = .450" is the cutoff in the code, not the true zero.
- The monotonicity of I_n in 1/n needs no citation. Proof: f = ln I, m = n-1, f'' = -1/I^2 - (1+1/m) f'^2. For m1 < m2, at a positive maximum of f2-f1: f1' = f2', I2 > I1, so (f2-f1)'' = 1/I1^2 - 1/I2^2 + (1/m1-1/m2) f'^2 > 0, a contradiction; I2/I1 -> 0 at both ends. Gaussian: 1/m2 = 0.
