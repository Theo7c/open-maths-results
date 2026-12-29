# G2 > 0 for every real n >= 7, R <= pi/2
Notation: roundL-notes.md (N, c, V, K, xi, w, J, X, lt, a, r = R2/R1, u = J^2/(4K), F1, F2, p0, rho0, P0). q = xi^2, k = n/K, nu = 1/N, H := w G2, m := q a w+n+1, g := V(w+c)-a(1+w^2) > 0.

## 1. Facts used (all for exact states, 0 < t < R <= pi/2, below the first zero of U0)
- As given (round 1, parts A, E): c >= 0, X >= 0, lt >= 0, a >= 0 (so nc >= X), 2a >= beta, g > 0, R2^2 <= K+n, K^2 >= 2n(n+1).
- **F1, F2 of part L, for every real n** (rechecked: the comparison signs do not involve the size of n; "n >= 21" was needed only later in part L). [R20] For K <= 2n+2 put r0 = (K-n)/(n+2) <= 1: then r0 tan t is a supersolution of the R1 equation, so R1 <= r0 tan t, that is (K-n)/R1 >= Nc (F1 with p0 -> 1).
- **F3 (new, by hand).** r <= (K+n)/(K-n). With e = ln r - ln((K+n)/(K-n)): e' = ((K+n)/R2)(1-exp e)-(R1+R2) < 0 where e >= 0, and e(0) = 0.
- **Branch bound.** If R1^2 > (K-n)/(1-p0) then Nc < 2 sqrt((1-p0)(K-n)). (F1 is a quadratic in R1; if it had real roots, R1, which grows from 0 while c falls, would still be below the smaller root.)
- **u <= 9 for K >= 2n+2, u <= 4 for K <= 2n+2 (by hand).** On the large branch X <= nc < 2 sqrt(K-n), so J <= 4 sqrt(K-n)+2 sqrt(K+n) <= 6 sqrt K. Otherwise X <= 2(K-n)/R1 and J <= 2 max(R1,R2) give J <= 4 sqrt K.

## 2. Reduction by hand
1. Fix n, K, xi, R1, R2 and vary c; lam := lt J/K is then affine in c. H is a rational function of (al, y) = (wa, wc) with one bad term, k1 y(1+(al+y)/W)(1-q/n), W = w^2, k1 = w(lt+qa)+n+1.
2. **H*.** Replace that 1/W by 1/W0, W0 = W+(V+1)n/(2(n^2-1)). Since k1, y >= 0, H* <= H.
3. **H* is concave in lam.** H*'' = -(2/(nq))[2(n+1)(n^2+q^2)-2(X/w)(W+W0 n)(n-q)/W0-(n^2-q^2)(V+1-6y)/W0]. As 0 <= X/w <= 1, W <= W0 and y >= 0, it is <= 0 once 2(n+1)(n^2+q^2-n+q)W0 >= (n^2-q^2)(V+1); the worst case is q = 0, and that is the choice of W0.
4. So H > 0 follows if H* > 0 at the upper end 2a = beta and at ONE valid lower bound of lam. Lower bounds: 0; l1 (F1 in lt = y1+(1-xi)[Om/(R1 J)-(R1+R2)/2]); l3 (F1 and F2 in the average identity); lg (g = 0); the branch bound. A lower bound above the upper end excludes the state.
5. **Two exact rewritings for corners where H* itself tends to 0:** H* without its positive first term divided by its denominator; and H* = m-term*g + lam*co + h(u U+sg S), h = nu/u (scaled), where co, U, S stay regular. For xi <= .2 and u small, blown-up charts.

## 3. Certificate (`u-cert.rs`; variables and charts in its header)
Boxes evaluated. Both columns for n >= 21 and n >= 7 are COMPLETE with 0 open; the n >= 4 column is a side test only:
| Chart | n >= 21 | n >= 7 | n >= 4 |
|---|---|---|---|
| XA (K >= 2n+2) | 327,115 | 1,303,935 | not finished (3.1 million, 9,727 starting boxes untouched, none failed) |
| XB | 883,089 | 3,467,161 | stopped |
| ZA | 83,405 | 266,529 | 685,713 |
| ZB | 506,077 | 3,467,241 | not run |
| SC, SD (xi <= .2) | 112 | 726 | 2,920 |
| WA (K <= 2n+2) | 11,701 | 67,489 | 231,409 |
| WB | 79,547 | 257,547 | 513,101 |
| VC, VD (xi <= .2) | 244 | 1,136 | 4,356 |
| **Total** | **1.89 million** | **8.83 million** | NOT complete, nothing claimed |

Time: about two minutes (n >= 21) and nine (n >= 7) of one thread. The held direct run m-all.py (about 17 million boxes, n = 7 to 20 only) was not started and is not needed if this holds.
Coverage: X: p0 >= 1-xi, Z: p0 <= 1-xi. A: f >= 1/4; B: f <= 1/4. A needs xi >= .2, S and V do xi <= .2. K <= 2n+2 is W and V.
