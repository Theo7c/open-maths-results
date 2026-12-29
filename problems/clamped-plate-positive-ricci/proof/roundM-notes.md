# G2 > 0 from part D's bounds
Notation: roundA, roundD, roundE notes.

## 2. The form used (exact, m-sym.py)
sigma = s^2 K = y(2-x), wo = w xi/(sK), Xh = X/(sK), C = cos t, U = 1/K, N0 = nC - sigma Xh = xi^2 s a,
k1 = 1+xi U-2C wo, E = (1-q)(r1+r2)/2, H = C Xh-U(n+1), T0 = C(n-q)-sigma xi E, Y1 = wo(N0-qC), Z1 = wo N0(1-q)-q wo C+q xi H, l1 = sigma wo xi+N0+qC.
**Gam = xi^4 s^4 n w G2/sigma = xi k1 l1 T0 + sigma{ n[2Y1(xi H-wo N0)+k1(2Y1-Z1)] - q k1(Z1+2q k1-2Y1) - n U xi l1 E }.**
Small xi: put N0 = xi^2 A. With the other quantities fixed, Gam/xi^2 is concave in A (second derivative -4 n sigma wo^2 q). So it is enough that it is positive at both ends of an interval holding A:
- lower end A = (1-nU xi)/(2wo), from 2a >= beta;
- upper end A = (sigma wo+C xi)/(Uq+sigma wo^2), from g > 0; or A = 1/wo, from sw < 1 (solver1-notes section 3).
A box is accepted if a listed fact fails on all of it, or Gam > 0 on it, or both ends are positive.

## 3. The computation (COMPUTER-PROVED for n = 4, 5, 6; m-all.py n)
Outward-rounded interval arithmetic, mean-value form, bisection: part D's code copied (m-ivl.py is an unchanged copy of d-boxes.py), with Gam as the target. Same charts as part D: A (y <= 2, xi >= .05), C (y <= 2, xi <= .05), B (2 <= y <= Y(n)); y >= Y(n) by part D's hand argument. U = 0 is included. The slabs are checked to tile the range.
| n | parts | boxes evaluated | open | log |
|---|---|---|---|---|
| 4 | 19 | 654,318 | 0 | m-log-4.txt |
| 5 | 21 | 675,582 | 0 | m-log-5.txt |
| 6 | 22 | 712,449 | 0 | m-log-6.txt |

70 to 150 s each on 2 to 4 processes. The logs list finished parts; m-all.py reuses a log found in the current folder, so rerun in an empty folder.
Checks:
- m-check2.py (evidence for the code): 40-digit direct evaluation, n = 4 and 20: 6109 points, all inside the Gam enclosures; 80,329 sign tests; 6065 points in accepted boxes. 0 failures. Most sampled boxes are easy ones.
- Negative controls (m-control.py, n = 4, 2 <= y <= 40). Dropping the R1 bound, the R2 bound, 2a >= beta, or g > 0 with sw < 1 gives true states with G2 <= 0, and the box around each stays open, as it must. Nothing dropped: 0 of 13,569 feasible samples have G2 <= 0, and the box closes.
- Dropping lt > 0 or X > 0 gave no G2 <= 0 state in that search. These two are therefore not working controls, and perhaps not needed.
