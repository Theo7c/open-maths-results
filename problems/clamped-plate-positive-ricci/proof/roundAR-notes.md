# the C1 side for all n >= 13 at once (Taylor models in y and nu = 1/n)
Notation as in AO: nu = 1/n, zeta = sqrt(n) cos t, y = zeta at the cap edge, sigma = 1-nu zeta^2, k = K/n, a = 1/zeta^2, t = nu zeta^2, h_j = -zeta u^(j+1)/u^(j).

## 00. Correction, 2026-12-29 06:07Z, after review R40
**The code of commit 514c6fb was WRONG, so its run certified nothing.** The far-zone g^2 (ar-box.py) had t V - nu al where the definition gives t V - t al, and the error was not on the safe side. My checks missed it: ar-sym.py tests a retyped copy of the forms and never this line; ar-check2.py tested the bound one-sided only. Four repairs, each rederived:
- (a) g^2 = sigma ((V(sigma W+nu z) - A(nu+sigma W^2))/(Mh L))^2 with W = om/z, A = z al: the bracket times z is sigma om (V-al om) + t V - nu z^2 al, and nu z^2 = t. The reviewer is right.
- (b) Middle zone: the coefficients of I-J satisfy no ratio bound. The remainder is now tail(I)+tail(J), and twice that for GU = k(I+J), k < 2.
- (c) Cell widening: relative at most 1.1e-13 in length and at both ends, so at most 2.2e-13 max|phi| times length 3. The allowance is now 1e-12 (1+max|phi|), computed from phi itself instead of a guessed constant.
- (d) c* at the edge: for a <= 0 the quotient is now a/b_low when b_low > 0, otherwise -infinity. The old floor 1e-9 was wrong for 0 < b_low < 1e-9.
All 66 boxes were recomputed with the repaired code and close. Everything below refers to that run.

## 0. Result
**COMPUTER-PROVED:** every condition of the C1 side (first root, T(R), lower bound of c*, (J), two caps) for all 0 < nu <= .077 and y in [-1.39, 0]. This contains **every n >= 13 and every volume fraction V from 1/2 to .9177** (V <= .9052 needs only y >= -1.312). So V = .905 is covered for every n >= 13, as asked by the author.
66 boxes, none open, 2.3 minutes of core time. nu = 0 is not itself claimed; boxes touching 0 are used for nu > 0.

## 1. Rederivation of AO's three pieces: all hold
- **Repair of the sweep (PROVED).** The tail conditions (W, W2, E0, M0 > 0) are checked to t1 = t*+.3. If zeta(t) <= t1, monotonicity gives g^2(t) < theta0(t) <= theta0(tau) < Z(tau). The sweep is needed only for zeta(t) >= t1, against theta0(t*) and against Z from t* on. This also explains why margins at n near 13 are larger here than with the old sweep, whose margin at t* itself is O(nu).
- **Lemma O1 (PROVED).** Leibniz gives h_j = k_j/(b_j+a sigma h_(j+1)), k_j = nu j(j-1)+k+j, b_j = 1+2 nu j. Signs come from a maximum principle argument from the pole; for J they hold for j >= 2 if k < 2 and for j >= 3 if lam < 3. **J' > 0 beyond 1.25 also for lam > 2+2nu:** there k_2 < 0 but h_3 >= 0, so h_2 >= -(lam-2-2nu)/(1+4nu) > -1; as a sigma < .64, the denominator 1+2nu+a sigma h_2 of h_1 = -zeta J''/J' stays positive, so J' has no zero up to the pole, where J' > 0. This is what makes the scaling at 1.25 legitimate. AO's plain interval start blows up on wide boxes. Here h_j = H_j theta_j, H_j a polynomial, theta_j an interval.
- **Compact far zone (PROVED), with a simpler form.** (The code of its g^2 was wrong in 514c6fb, see 00; the reduction itself holds.) The logarithmic derivative splits exactly as a psi_a + rho psi_rho, so the growth of F2 on zeta >= 3 is bounded by a_X/2 max|psi_a| + rho_X max|psi_rho|/min(h_0(I)-h_0(J)). No ray argument is needed.

## 2. First root (PROVED, new here, simpler)
I'/I decreases and J'/J increases in k between poles, so their difference is strictly monotone. Hence the clamped first root is the only root for which J has exactly one zero in (y, pole). On every box this follows from P > 0 and J/J_R < 0 at zeta = 1.25, both checked. No separate search in k.

## 3. Method
- ar-tm.py: Taylor models, total degree 5 in (x, y, nu), double coefficients, remainder including rounding. Far zone: degree 3 in (a, t, rho, k).
- Zones: edge (E = zeta-y <= .45, powers of E divided out), middle (series at 0, to 1.25), continued fraction (1.25 to 3), far (zeta >= 3).
- k(y, nu) is a polynomial with an error tube, by a sign change of the clamped determinant.
- (J): a0 fixed per box, J_lam(a0) > 0 checked. For lam < 3 J has at most one zero on zeta > 0 (hemisphere Dirichlet values: degree 1 and 3), so J > 0 on [a0, pole).
- Two caps: big-to-small split a = half + tau (a0-half); shown J(b) >= 0 or h(a)+h(b) < 0. The volume constant uses 1+1/(4x) <= x(Gamma(x)/Gamma(x+1/2))^2 <= 1+1/(4x)+1/(32x^2) (PROVED, monotone ratio; ar-gam.py).
- **Not from r35.py; no ao-*.py or aa-*.py code imported or copied.** (While developing I compared a few printed values with the older aa-map.py.) AO's formulas are shared, so this is a second code, not a second derivation from scratch.

## 5. Least margins and tables
Sweep .123 (y -.867..-.778, nu < .019), next .137 (y -1.39..-1.312, nu .058..077); far sweep .236 (y -.689..-.6, nu < .019); two caps .059 relative (y -.257..-.171, nu < .019); c*/n >= -.0413 (y -1.39..-1.312, nu .058..077); largest a0 1.08; largest lam 2.284.
p0 = share of the smaller cap at a0; (J) covers shares up to p0, two caps from p0 to 1/2. p0 > 1/2 means (J) alone is enough. V is the enclosure over the box.

| y | nu | V | k=K/n | t* | sweep | far | c*/n >= | a0 | p0 |
|---|---|---|---|---|---|---|---|---|---|
| -1.390..-1.312 | 0.0000..0.0192 | 0.8970..0.9271 | 0.7383 | -0.90 | 0.464 | 0.546 | 0.0176 | 0.04 | 0.531 |
| -1.390..-1.312 | 0.0192..0.0385 | 0.9053..0.9207 | 0.7330 | -0.90 | 0.514 | 0.553 | 0.0053 | 0.04 | 0.530 |
| -1.390..-1.312 | 0.0385..0.0577 | 0.9067..0.9213 | 0.7276 | -0.90 | 0.385 | 0.572 | -0.0142 | 0.04 | 0.530 |
| -1.390..-1.312 | 0.0577..0.0770 | 0.9076..0.9225 | 0.7221 | -0.90 | 0.137 | 0.611 | -0.0413 | 0.04 | 0.529 |
| -1.312..-1.223 | 0.0000..0.0192 | 0.8812..0.9145 | 0.7764 | -0.77 | 0.604 | 0.728 | 0.0233 | 0.04 | 0.539 |
| -1.312..-1.223 | 0.0192..0.0385 | 0.8892..0.9079 | 0.7716 | -0.77 | 0.651 | 0.737 | 0.0118 | 0.04 | 0.539 |
| -1.312..-1.223 | 0.0385..0.0577 | 0.8903..0.9084 | 0.7667 | -0.77 | 0.670 | 0.754 | -0.0058 | 0.04 | 0.538 |
| -1.312..-1.223 | 0.0577..0.0770 | 0.8910..0.9093 | 0.7617 | -0.77 | 0.544 | 0.782 | -0.0301 | 0.04 | 0.538 |
| -1.223..-1.134 | 0.0000..0.0192 | 0.8636..0.8983 | 0.8188 | -0.48 | 0.665 | 0.745 | 0.0311 | 0.04 | 0.550 |
| -1.223..-1.134 | 0.0192..0.0385 | 0.8712..0.8916 | 0.8145 | -0.63 | 0.657 | 0.824 | 0.0205 | 0.04 | 0.549 |
| -1.223..-1.134 | 0.0385..0.0577 | 0.8721..0.8918 | 0.8102 | -0.63 | 0.706 | 0.836 | 0.0048 | 0.04 | 0.549 |
| -1.223..-1.134 | 0.0577..0.0770 | 0.8726..0.8924 | 0.8058 | -0.63 | 0.723 | 0.856 | -0.0165 | 0.04 | 0.549 |
| -1.134..-1.045 | 0.0000..0.0192 | 0.8440..0.8802 | 0.8632 | -0.07 | 0.646 | 0.768 | 0.0403 | 0.04 | 0.561 |
| -1.134..-1.045 | 0.0192..0.0385 | 0.8514..0.8734 | 0.8595 | -0.20 | 0.682 | 0.850 | 0.0306 | 0.04 | 0.561 |
| -1.134..-1.045 | 0.0385..0.0577 | 0.8520..0.8733 | 0.8558 | -0.20 | 0.743 | 0.862 | 0.0166 | 0.04 | 0.561 |
| -1.134..-1.045 | 0.0577..0.0770 | 0.8523..0.8737 | 0.8521 | -0.20 | 0.791 | 0.879 | -0.0020 | 0.04 | 0.561 |
| -1.045..-0.956 | 0.0000..0.0192 | 0.8226..0.8603 | 0.9097 | 0.33 | 0.580 | 0.758 | 0.0511 | 0.04 | 0.575 |
| -1.045..-0.956 | 0.0192..0.0385 | 0.8297..0.8533 | 0.9067 | 0.20 | 0.691 | 0.862 | 0.0423 | 0.04 | 0.575 |
| -1.045..-0.956 | 0.0385..0.0577 | 0.8301..0.8530 | 0.9036 | 0.20 | 0.783 | 0.881 | 0.0298 | 0.04 | 0.575 |
| -1.045..-0.956 | 0.0577..0.0770 | 0.8301..0.8532 | 0.9005 | 0.06 | 0.806 | 0.926 | 0.0135 | 0.04 | 0.575 |
| -0.956..-0.867 | 0.0000..0.0192 | 0.7992..0.8386 | 0.9584 | 1.13 | 0.388 | 0.517 | 0.0636 | 0.04 | 0.591 |
| -0.956..-0.867 | 0.0192..0.0385 | 0.8059..0.8315 | 0.9561 | 1.01 | 0.703 | 0.833 | 0.0556 | 0.04 | 0.591 |
| -0.956..-0.867 | 0.0385..0.0577 | 0.8061..0.8310 | 0.9538 | 0.77 | 0.815 | 0.933 | 0.0447 | 0.04 | 0.592 |
| -0.956..-0.867 | 0.0577..0.0770 | 0.8060..0.8309 | 0.9514 | 0.65 | 0.866 | 0.955 | 0.0303 | 0.08 | 0.573 |
| -0.867..-0.778 | 0.0000..0.0192 | 0.7738..0.8150 | 1.0093 | 1.71 | 0.123 | 0.297 | 0.0776 | 0.04 | 0.609 |
| -0.867..-0.778 | 0.0192..0.0385 | 0.7803..0.8078 | 1.0078 | 1.71 | 0.755 | 0.877 | 0.0702 | 0.08 | 0.590 |
| -0.867..-0.778 | 0.0385..0.0577 | 0.7803..0.8071 | 1.0063 | 1.71 | 0.904 | 0.967 | 0.0608 | 0.16 | 0.551 |
| -0.867..-0.778 | 0.0577..0.0770 | 0.7800..0.8068 | 1.0048 | 1.42 | 0.938 | 0.986 | 0.0484 | 0.20 | 0.532 |
| -0.778..-0.689 | 0.0000..0.0192 | 0.7467..0.7895 | 1.0626 | 1.82 | 0.163 | 0.289 | 0.0932 | 0.16 | 0.568 |
| -0.778..-0.689 | 0.0192..0.0385 | 0.7530..0.7823 | 1.0620 | 1.82 | 0.682 | 0.793 | 0.0864 | 0.20 | 0.549 |
| -0.778..-0.689 | 0.0385..0.0577 | 0.7529..0.7815 | 1.0614 | 1.82 | 0.846 | 0.910 | 0.0784 | 0.24 | 0.530 |
| -0.778..-0.689 | 0.0577..0.0770 | 0.7524..0.7810 | 1.0608 | 1.82 | 0.919 | 0.952 | 0.0678 | 0.28 | 0.510 |
| -0.689..-0.600 | 0.0000..0.0192 | 0.7180..0.7622 | 1.1183 | 1.94 | 0.179 | 0.236 | 0.1107 | 0.28 | 0.527 |
| -0.689..-0.600 | 0.0192..0.0385 | 0.7240..0.7550 | 1.1188 | 1.94 | 0.634 | 0.716 | 0.1044 | 0.32 | 0.507 |
| -0.689..-0.600 | 0.0385..0.0577 | 0.7238..0.7540 | 1.1193 | 1.94 | 0.803 | 0.853 | 0.0977 | 0.36 | 0.488 |
| -0.689..-0.600 | 0.0577..0.0770 | 0.7233..0.7534 | 1.1197 | 1.94 | 0.886 | 0.917 | 0.0887 | 0.40 | 0.469 |
| -0.600..-0.514 | 0.0000..0.0192 | 0.6888..0.7331 | 1.1754 | 1.94 | 0.195 | 0.288 | 0.1301 | 0.36 | 0.506 |
| -0.600..-0.514 | 0.0192..0.0385 | 0.6947..0.7260 | 1.1771 | 1.94 | 0.577 | 0.673 | 0.1243 | 0.40 | 0.486 |
| -0.600..-0.514 | 0.0385..0.0577 | 0.6945..0.7250 | 1.1788 | 1.94 | 0.748 | 0.811 | 0.1189 | 0.44 | 0.467 |
| -0.600..-0.514 | 0.0577..0.0770 | 0.6939..0.7243 | 1.1804 | 1.94 | 0.841 | 0.888 | 0.1111 | 0.48 | 0.448 |
| -0.514..-0.429 | 0.0000..0.0192 | 0.6584..0.7036 | 1.2338 | 1.94 | 0.200 | 0.305 | 0.1505 | 0.48 | 0.464 |
| -0.514..-0.429 | 0.0192..0.0385 | 0.6641..0.6966 | 1.2369 | 2.06 | 0.558 | 0.600 | 0.1452 | 0.52 | 0.445 |
| -0.514..-0.429 | 0.0385..0.0577 | 0.6639..0.6956 | 1.2400 | 1.94 | 0.698 | 0.772 | 0.1411 | 0.56 | 0.426 |
| -0.514..-0.429 | 0.0577..0.0770 | 0.6634..0.6949 | 1.2429 | 2.06 | 0.826 | 0.854 | 0.1342 | 0.56 | 0.427 |
| -0.429..-0.343 | 0.0000..0.0192 | 0.6269..0.6728 | 1.2947 | 1.94 | 0.203 | 0.313 | 0.1729 | 0.60 | 0.422 |
| -0.429..-0.343 | 0.0192..0.0385 | 0.6325..0.6660 | 1.2994 | 2.06 | 0.518 | 0.558 | 0.1680 | 0.60 | 0.424 |
| -0.429..-0.343 | 0.0385..0.0577 | 0.6324..0.6650 | 1.3040 | 2.06 | 0.685 | 0.722 | 0.1651 | 0.64 | 0.405 |
| -0.429..-0.343 | 0.0577..0.0770 | 0.6319..0.6643 | 1.3085 | 2.06 | 0.789 | 0.826 | 0.1591 | 0.68 | 0.386 |
| -0.343..-0.257 | 0.0000..0.0192 | 0.5945..0.6408 | 1.3582 | 1.94 | 0.205 | 0.317 | 0.1971 | 0.68 | 0.402 |
| -0.343..-0.257 | 0.0192..0.0385 | 0.6001..0.6343 | 1.3647 | 2.06 | 0.484 | 0.523 | 0.1926 | 0.72 | 0.383 |
| -0.343..-0.257 | 0.0385..0.0577 | 0.6000..0.6334 | 1.3712 | 2.06 | 0.647 | 0.688 | 0.1910 | 0.76 | 0.364 |
| -0.343..-0.257 | 0.0577..0.0770 | 0.5996..0.6327 | 1.3775 | 2.06 | 0.755 | 0.799 | 0.1857 | 0.76 | 0.365 |
| -0.257..-0.171 | 0.0000..0.0192 | 0.5614..0.6079 | 1.4243 | 1.94 | 0.207 | 0.318 | 0.2233 | 0.80 | 0.363 |
| -0.257..-0.171 | 0.0192..0.0385 | 0.5669..0.6016 | 1.4330 | 2.06 | 0.455 | 0.493 | 0.2193 | 0.84 | 0.344 |
| -0.257..-0.171 | 0.0385..0.0577 | 0.5669..0.6008 | 1.4415 | 2.06 | 0.612 | 0.657 | 0.2189 | 0.84 | 0.345 |
| -0.257..-0.171 | 0.0577..0.0770 | 0.5667..0.6003 | 1.4499 | 2.06 | 0.722 | 0.773 | 0.2142 | 0.88 | 0.326 |
| -0.171..-0.086 | 0.0000..0.0096 | 0.5339..0.5683 | 1.4902 | 1.42 | 0.256 | 0.594 | 0.2549 | 0.92 | 0.325 |
| -0.171..-0.086 | 0.0096..0.0192 | 0.5339..0.5680 | 1.4959 | 1.94 | 0.316 | 0.374 | 0.2525 | 0.92 | 0.325 |
| -0.171..-0.086 | 0.0192..0.0385 | 0.5333..0.5683 | 1.5042 | 1.94 | 0.405 | 0.508 | 0.2479 | 0.92 | 0.325 |
| -0.171..-0.086 | 0.0385..0.0577 | 0.5335..0.5676 | 1.5152 | 2.06 | 0.580 | 0.628 | 0.2488 | 0.96 | 0.306 |
| -0.171..-0.086 | 0.0577..0.0770 | 0.5334..0.5672 | 1.5261 | 2.06 | 0.691 | 0.749 | 0.2447 | 0.96 | 0.307 |
| -0.086..0.000 | 0.0000..0.0096 | 0.4998..0.5343 | 1.5611 | 1.42 | 0.254 | 0.585 | 0.2849 | 1.00 | 0.307 |
| -0.086..0.000 | 0.0096..0.0192 | 0.4999..0.5341 | 1.5681 | 1.94 | 0.305 | 0.357 | 0.2827 | 1.04 | 0.288 |
| -0.086..0.000 | 0.0192..0.0385 | 0.4995..0.5345 | 1.5786 | 1.94 | 0.385 | 0.486 | 0.2785 | 1.04 | 0.288 |
| -0.086..0.000 | 0.0385..0.0577 | 0.4998..0.5340 | 1.5925 | 2.06 | 0.552 | 0.601 | 0.2808 | 1.04 | 0.288 |
| -0.086..0.000 | 0.0577..0.0770 | 0.4999..0.5337 | 1.6062 | 2.06 | 0.662 | 0.725 | 0.2771 | 1.08 | 0.269 |

## 6. What this rests on
- Inputs not reproved here: Theorem C1, Lemma T1, the two-cap step (Kristaly), Talenti, Faber-Krahn, Levy-Gromov, in the form used by the campaign.
- Double precision with hand-derived rounding constants, not Arb; numpy exp and log must be accurate to 1e-14 relative. *After the final review (2026-12-29 09:18Z):* this is no longer assumed. elem.py tests every single call at its own argument against a reference that uses only + - * and ldexp (error bound by hand in the file); elem-check.py ran all 66 boxes with it: all close, worst error seen 2.2e-16, and with the original batches the log lines come out the same (32 of 32 tried; t* depends on the batch, no other column does). Powers (CHECK-1, fix 3, 2026-12-29): elem.py does **not** check them. Every power inside a used bound has an integer exponent and is now formed by multiplication (ipow in ar-tm.py, relative error <= (k-1) 2^-53; used in ar-tm.py, ar-box.py, ar-cap.py), inside the paddings used before. Left as `**`: powers of 2 and of -1 and x**m with x = +-1 (exact), integer squares, and the two fractional powers (ar-box.py 107 and 124), which only place grid nodes.
- The code asserts |y| < 1.4 and nu <= .08; both ranges are nearly used up.
