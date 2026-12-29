# mixed signs, and large n

## 1. Notation
Units rho = n-1 = 1, |M| = 1, int u^2 = 1. -Lap z = u, f = -Lap u, Lam = K^2, V = |Omega|, P = |grad u|, t = u_-, N = {u<0}, w0 = {z<0}, p = |w0|, q1 = int z_-, q2 = int z_-^2.
Here **delta := f + k - Lam z**, harmonic, 0 <= delta <= 2k. dbar = its mean, eta = delta - dbar (this is part AB's delta), kb = Lam mean(z) = k - dbar. A = int of u^2 over the union of N and w0 (roundAB-notes.md, section 0), D = ||eta||^2/Lam. L = gain and all other slack of Lemma AB1 (proofs of AB1 and AB2: [roundAB-notes.md](roundAB-notes.md)):
 (1) A + D + L <= 2kb q1 + Lam q2 + e, e = Lam q1^2/V.
lam = Faber-Krahn value for volume p, theta = G_Omega(1_w0).

## 2. The function without trace. PROVED
**Phi = u^2 + 2kz - Lam z^2 - (2/K)(P^2 + u delta)**, K <= 1. Put w = u - f/K. Then
 (2) Lap Phi <= -2 w delta - (4/(nK)) f^2 <= -2 w delta in Omega.
Proof. Lap(u^2+2kz-Lam z^2) = 2P^2 - 2Lam|grad z|^2 - 2u delta. Bochner for P^2 and Lap(u delta) = -f delta + 2 grad u.grad delta: the products grad u.grad delta cancel. The form in (P, |grad z|) is <= 0 iff Lam b^2 - 4b + 4 <= 0; at b = 2/K this is 8 - 8/K <= 0. What is left is (2/K) f delta - 2u delta = -2w delta. QED
**The bad set is small.** **K w_- <= delta/2 in Omega** (Theorem D, 2, of [optimal-note.md](optimal-note.md)), so the source is at most delta^2/K: quadratic, with no n. (This is the step that needs |f| <= k. It is why the sign of delta matters.)
Therefore (Theorem D, 3) Phi >= -G_Omega(2 w_- delta) >= -G_Omega(delta^2)/K in Omega. Integrate over w0 (where u > 0 the term -u delta helps; int_w0 u^2 <= A) and use (1) (written out in roundAB-notes.md, section 1 (h)):
 (3) D + L + (2/K) int_w0 P^2 <= (2/K) int_w0 t delta + (1/K) int theta delta^2 + e.
No max z/c, no ODE, no sup of the torsion function.

## 3. Closing
- int_w0 t delta <= K (A D)^(1/2) + dbar (pA)^(1/2).
- int theta eta^2 <= Lam D . (mean of theta* over the top sigma), sigma = Lam D/(4k^2), since |eta| <= 2k (PROVED, bathtub + Talenti). **Why the mean and not the sup:** in the Gaussian limit sup theta is infinite (log log); the mean is .35 to .63. The gain gives A >= const p^3, so sigma is not too small.
- int_w0 P^2 >= lam A [(1 + (D+L-e)/A)/2 - K (D/A)^(1/2)/lam]_+^2 (Lemma AB2, only L kept).
- **dbar**, the one place where k is used: k <= k* (AE4). The slack L controls both the distance of g = (u 1_{u>0, z>0})* from the cap function and the missing slope of z*. A flat layer of z* at the boundary costs about I^2 k (shift)^2/M, so dbar <= Cd L^(1/2) + terms in q1 and A, Cd = 1.1 Lam (M/(I^2 k))^(1/2) + C2. It is always multiplied by p^(1/2), so its share is at most .40. (By hand; factor 1.1 and the first-order treatment of the layer are **not proved**.)
- |w0| small: q1 <= min(g p^(1/2), (int over the top nu of T_w0*^2)^(1/2)) A^(1/2), nu = two-cap bound for N (CITED Kristaly, u chosen with |N| <= V/2). A value p is excluded if the gain, or the variance of the cap's z on its last p, exceeds the largest loss.
Then (3) is an inequality in D/A, L/A and p. Ratio = left/right, minimum over a grid of D/A, L/A and of p from the largest allowed value down to 1e-10. If > 1 then w0 is empty, and Lemma H1 gives Lam >= Lam*.

COMPUTED (af-limit.py). Ratio, need > 1; "none" = |w0| not shown small, so no result:
| n | none at | ratios |
|---|---|---|
| 5 | - | .90, .95: > 1e4 (K > 1 below .88) |
| 6 | - | .95: 1.2e3 |
| 7 | - | .90: 100, .95: 240 |
| 8 | - | .85: 27, .95: 106 |
| 12 | - | .85: 9.9, .90: 15, .97: 42 |
| 20 | - | .83: 4.2, .90: 8.1 |
| 30 | - | .83: 3.1, .90: 5.9, .97: 14.5 |
| 50 | .82, .83, .84 | .85: 3.1, .97: 11.5, .98: 14.6 |
| 100 | .81, .85 | .86: 2.9, .88: 3.4, .93: 5.6, .95: 7.4, .97: 9.9, .99: 17, .999: 60 |
| 400 | .81, .85 | .88: 3.0, .89: 3.4, .97: 8.8, .99: 15 |
| 1000 | - | .88: 3.0, .89: 3.4, .95: 6.5, .997: 25 |
| limit | .80, .82, .85, .86 | .87: 2.7, .88: 2.9, .90: 3.6, .95: 6.2, .97: 8.5, .99: 15, .999: 38 |
So part AB's holes (n = 30 .96 to .97, n = 50 .97 to .99, n >= 100) would close **for optimal sets**. Only sampled fractions; not intervals.

## 9. Corrections
The precise lemmas for dbar and |w0|, with the missing term O(k(1-r)), are restated in roundAK-notes.md, section 2. Quasi-everywhere is enough in section 2. Item 3 of section 8 (fractions near 1) is answered on the round sphere, n >= 5, by Theorem I3 of roundI-notes.md: r >= 1 for fractions >= 1 - eps_n.
