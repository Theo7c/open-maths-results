# M0 > 0 for R <= pi/2
Notation: sections 2 to 5 of half-note.md. Also W = U0 - V0, rho = V0/U0, xi = (1-rho)/(1+rho) = K/V, R1 = -U0'/U0, R2 = V0'/V0,
w = (R1-R2)/2 + (R1+R2)/(2 xi), X = (R1-R2)/2 + (R1+R2) xi/2, a = (nc-X)/xi^2, s = sin t, x = 1 - cos t.

## 1. The new pointwise fact: explicit bounds on R1 and R2 (PROVED by hand, every n >= 3; identities exact in d-check2.py)
R1' = K-n+R1^2-(n+1)cR1, and -R2 solves the same equation with -K for K. Put R1 = s r(x). Then x(2-x) r' = K-n + s^2 r^2 - (n+2)(1-x) r, with r(0) = r0 = (K-n)/(n+2) (for R2: r0 = -(K+n)/(n+2)).
Try rb = r0/(1-gx), g constant. Left minus right side equals r0 x br/(1-gx)^2, with
**br(g,x) = (2-x)(g-r0) - (n+2)(1-g)(1-gx), which is LINEAR in x.** So its sign on [0,x] is decided at the two ends.
- br(g,0) >= 0 iff g >= g0 = (n+2+2r0)/(n+4). br(g,x) >= 0 iff g lies between the two roots g-(x), g+(x) of a quadratic.
- Comparison: with e = rb - r, x(2-x)e' >= [s^2(r+rb)-(n+2)(1-x)] e. The integrating factor behaves like x^{(n+2)/2} at 0 and e is bounded, so e >= 0.
- Hence, writing R1 = r0 s/(1-g*x): **g* > g0 together with br(g*,x) > 0 is impossible** (take g = max(g0,g-) < g*). The same holds for R2 with its own r0. These are upper bounds for R1 and R2. If the roots are not real there is no bound (this needs r0 x >= 1).
- g = 0 gives R1 >= r0 s. Also R2 <= sqrt(K+n) and (n+2)cR2 <= K+n.
- Lower bound for R2 (missing here at first, found by review R12; needed for chart A's lower limit of p2; this proof by the author): with r0 = -rho0, rho0 = (K+n)/(n+2), br <= 0 on [0,x] and 1-gx > 0 give R2 >= rho0 s/(1-gx). For g = -2.1 rho0/(n+3), the limit used in the code, br <= 0 for all 0 <= x <= 1: (2-x)(g+rho0) <= 2 rho0 (n+.9)/(n+3) < 2.1 rho0 (n+2)/(n+3) = (n+2)|g| <= (n+2)(1-g)(1-gx). All n >= 3.
These bounds hold at every t < R, so they tie K to t without mentioning R. Floating check on exact R1, R2: 0 violations (d-bounds.py, 6 values of n).

## 2. Static lemma
**Claim S(n).** K^2 >= 2n(n+1), 0 < xi <= 1, 0 < t <= pi/2, X >= 0, lt >= 0, g > 0, 2a >= beta, R1 >= r0 s and the two upper bounds imply M0 > 0. No barrier argument and no edge condition is needed.
- Adversarial search (d-attack2.py): 0 violations, smallest M0/l about 1/15, at n = 4, K = sqrt 40, xi = 1, c = 0.72. Contact version (d-attack.py): no feasible state.
- Every piece is needed: without the R1 bound, the R2 bound or 2a >= beta there are explicit states with M0 <= 0 (d-control.py).
- In sampling, M0 falls in R1 always and in xi almost always, so the worst states sit on R1 = its bound and 2a = beta or xi = 1 (d-mono.py). HEURISTIC; a possible start for a hand proof.

**S(n) is COMPUTER-PROVED for n = 4,...,20** (d-all.py). Outward-rounded interval arithmetic (each float operation widened by a relative 2^-52), mean-value form, bisection. Variables U = 1/K, y = K(1-cos t), xi, and two for R1, R2. U = 0 is included, so **the flat layer R -> 0 is inside the same boxes; no separate expansion is needed.**
| Part | Region |
|---|---|
| A | y <= 2 (to n/6 if n >= 12), xi >= xi0 = 0.05; variables gamma_i/K |
| B | from there to Y(n); variables 1 - r0 s/R1 and R2/(rho0 s), rho0 = (K+n)/(n+2) |
| C | y <= 2, xi <= xi0, blown up by U = xi v, y = xi^3 k. Needed since X and lt vanish together at U = xi = y = 0 |
| y >= Y(n) | by hand: a > 0 gives r0/K <= n/y + sqrt((1+n/y)/y), false for y >= Y(n) (Y(4) = 85.6) |

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| boxes evaluated (million) | .25 | .28 | .34 | .40 | .48 | .56 | .69 | .80 | .96 | 1.04 | 1.13 | 1.24 | 1.35 | 1.47 | 1.58 | 1.79 | 1.95 |

8 to 60 s each on 4 to 8 processes of the test computer. Smallest boxes about 2^-55 of the domain volume.
Checks on the code: formulas agree with direct evaluation to rounding in both charts, n = 4, 5, 20, 1000 (d-check2.py). Negative controls (d-control.py): dropping the R1 bound, the R2 bound or 2a >= beta leaves boxes open in a slab that holds true counterexamples. (My first 2a >= beta control closed wrongly, because the fact is also built into the (tm, Mp) test; dropping it in both places fixed the control.)
