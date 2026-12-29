# n = 5, fractions .5 to .81, and the theorem for every fraction

## Statement
**Candidate Theorem Y.** For n = 5 and every fraction from .5 to .8146: every smooth open Omega in S^5 has Lambda(Omega) >= Lambda(cap of the same volume), equality only for a cap. Computer-assisted, given the cited theorems of section 5.

## 1. The split (PROVED by hand from C1 and the two-cap theorem)
[R19] Omega connected first; a disconnected Omega is reduced to this case by the enlargement argument in roundO-notes.md, section 3.
u = first eigenfunction, p = share of Omega where u has the sign with the smaller volume; p <= 1/2. Fix p0 = 1/20.
- p <= p0: Theorem C1 with N that part. lambda_D(cap of share p) decreases in p, so (J) at p0 is enough. Strict unless p = 0.
- p0 < p <= 1/2: S(K*;a,b) < 0 or J(b) >= 0, so the two-cap minimum is above K*^2. Strict.
- p = 0: u has one sign; the equality argument is Kristaly's (CITED; n4-note.md section 7 has the sketch).
There is much room: C1 alone would reach p = .32 to .41 (floating), the two-cap step goes down to 2.5e-4 or less.

## 2. c* >= -1 for pi/2 <= R <= 1.985 (COMPUTER-PROVED, y-cstar.py)
z = 1-cos t, sigma = z(2-z), C = 1-z, F2 = f^2 sigma, forms D', L, W, V, A of t-box.py:
  KK = (D'+4CL)/F2,  H = L sqrt(sigma)/F2,  d log F2/dz = phi = 2(W(A+C)-1-V)/L,  F2(zR) = sigma(zR).
phi is finite at the edge, so the integral starts AT the edge, where f = 1, and runs to the centre.
- Edge zone, eta = zR-z <= .15 (slightly less): Q(eta) = eta^2 [KK-(H+kap)^2] is smooth and Q(0) = 0, because there D' = sigma^2, eta L = sigma, F2 = sigma. The code bounds dQ/deta below on each cell and adds up from eta = 0. So the cancelling 1/eta^2 terms are never subtracted. Result: Q >= 0.
- The rest, centre included: direct interval evaluation (mean-value form for D', L, phi).
400 slices of zR in [1,1.404], 160,000 cells, 0 open, 140 s. Lowest bound -.556, at the upper end; true value there about -.53 (floating). Only c* >= -1 is used.

## 3. Hypothesis (J) with p0 = 1/20, c* >= -1 (COMPUTER-PROVED, y-cap.py)
On a box [Ra,Rb]: K* <= K*(Ra); 4(1-cot^2 R) and lambda_D(share p0) are smallest at Rb. lambda_D by p-ball.lam1_low (sign of an explicit elementary function).
Ratio lambda_D (4(1-cot^2 R)-1)/K*^2: at least 1.406 (at the hemisphere), up to 2.8.

## 4. Two-cap step for shares in [p0,1/2] (COMPUTER-PROVED, y-cap.py with p-cap.py unchanged)
p-cap.py assumed K <= 6 in one place, the series tail for the small cap. For K <= 9: |J_k| <= I_k and I_(k+1)/I_k <= (k^2+4k+9)/((k+2.5)(k+1)) < 1.02 for k >= 44, because .02k^2-.43k-6.45 > 0 there. The rest of the tail bound does not use K. The search for K* now goes up to 10 instead of 8; the verification of K* is the same.
48 boxes in R from 1.570 to 1.985 (width .005 up to 1.62, then .01), no gaps, 233 s. Each certifies all shares from at most 2.41e-4 (hemisphere) or 2.6e-8 (upper end) to 1/2. At width .01 the first four boxes failed; at .005 all close.

## 5. The theorem for n = 5 and all its inputs
| Fractions | Route | Inputs | Status |
|---|---|---|---|
| (0,.5] | round 1 conditional theorem | (R): round-1 facts, part A lemmas, G3, M0, G2 | reviewed; second codes for M0 and G2 at n = 5 (R18) |
| [.5,.8146] | C1 and two caps | T(R) (part T), C1, sections 2 to 4 here | T(R): R17 says HOLDS, as entered in roundT-notes.md; C1 reviewed; this file: R19 |
| [.806,1) | Theorem P | roundP, roundO | reviewed (R13, R15); two-cap step: second code on all 78 boxes [R19] |
CITED, not re-proved: Kristaly's two-cap theorem and equality argument; Faber-Krahn; Talenti; Levy-Gromov; a cap's first eigenfunction is positive and radial. All reviews are by the same model family.
[R19] "Every fraction" is for the round S^5. For other M with Ric >= 4, sections 1 to 4 still apply (up to .8146), but Theorem P is written for the round sphere only, so above .8146 they are open.
The ranges overlap: this file reaches R = 1.985 (fraction .8146), Theorem P starts at .80595.
