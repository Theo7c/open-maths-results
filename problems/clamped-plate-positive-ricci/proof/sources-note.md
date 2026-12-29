# Cited isoperimetric theorems: exact statements, and what replaces a citation

## 1. What is cited, and from where
| Fact used | Source for our use | Status |
|---|---|---|
| (LG) Per(E)/vol(M) >= I_n(fraction), E of finite perimeter, every n, no orientability | Cavalletti, Mondino, arXiv 1610.05044, Thm 1.1: "for every Borel subset E of X, calling m(E) = v in [0,1], it holds P(E) >= I_{K,N,D}(v)", for m(X) = 1, essentially non-branching, CD_loc(K,N). M with normalised volume and Ric >= n-1 is such a space with K = n-1, N = n (standard); their P, by relaxation with Lipschitz functions, is the usual perimeter over vol(M) (standard); D <= pi, and I_{n-1,n,D} >= I_{n-1,n,pi} = I_n. Original, smooth domains only: Gromov, "Paul Levy's isoperimetric inequality", IHES preprint; smooth approximation in perimeter gives the rest, as I_n is continuous | both opened; the reprint (Gromov's book, Appendix C) not opened |
| (Rig) equality for one E, fraction in (0,1): M = S, E a cap up to a null set | Cavalletti, Maggi, Mondino, arXiv 1707.04326, Thm 1.1, (1.4), (1.5): every real N > 1, every v in (0,1), every Borel E, **perimeter**; then Myers and Cheng. As in half-note 1.2 | opened. arXiv 1502.06465, cited in n4-note and n5-note, speaks of Minkowski content, not of finite perimeter: **replaced by this row, in every dimension** |
| diam(M) = pi forces M = S | Cheng, Math. Z. 143 (1975), Thm 3.1 | opened |
| diam(M) <= pi | Myers 1941 | statement in arXiv 2308.01592, Thm 0.4.1; original not opened |
| diam(M) = d < pi: profile of M >= a I_n, a = (int_0^{pi/2} cos^{n-1} / int_0^{d/2} cos^{n-1})^{1/n} > 1 (roundAL) | Berard, Besson, Gallot, Invent. Math. 80 (1985) 295-308, Thm (2), Remark (3)(i): smooth compact M without boundary, r_min >= n-1. To finite perimeter by smooth approximation, a I_n being continuous | opened |

(1610.05044, Thm 1.2 iii also treats equality, but describes the sets in one fixed suspension; on the round sphere every cap is optimal, so 1707.04326 is the clean source for the shape of E.)
Talenti on M, Faber-Krahn with its Gaussian form, Cheeger and Lichnerowicz are not separate citations: the usual proofs need only (LG), section 2 and coarea, or Bochner (R47, item 6).

cks-note.md also uses Faber-Krahn on the round sphere S^{n-1}, that is (LG) for S^{n-1} itself (Levy).

**Standard analysis, cited from general knowledge, sources not opened:** interior elliptic estimates for metrics close to flat, Campanato's lemma, unique continuation (Aronszajn) (optimal-note, Theorem A; so V >= .86 for n >= 7, and all-note 6.3); Liouville (cks-note); Cheeger (roundAN 4); Temple and Collatz-Wielandt bounds (roundAS); Green function bounds on S^n (Theorem I3).

## 2. Profiles for real dimension: no citation needed
Units n-1 = 1, mu = 1/(n-1) in [0, infinity), mu = 0 the Gaussian: I = c cos^{1/mu}(mu^{1/2} x), I' = -tan(mu^{1/2} x)/mu^{1/2} (derivative in the volume), so **I I'' = -(1 + mu I'^2)**.
**(a) I_n >= I_n' >= I_g for real 1 < n <= n'.** Let mu2 < mu1. Near volume 0, and near volume 1 by symmetry, I2/I1 -> 0. If I2/I1 had a maximum > 1, there I1'/I1 = I2'/I2 = a and (log I2/I1)'' <= 0 gives 1/I2^2 + mu2 a^2 >= 1/I1^2 + mu1 a^2; but I2 > I1 and mu2 < mu1. So I2 <= I1. (roundAS, Lemma 1.)
**(b) I_n^{n/(n-1)} is concave.** With p = 1 + mu, (I^p)'' = p I^{p-2}(I I'' + mu I'^2) = -p I^{p-2} < 0.
Replaces Milman and Bakry-Ledoux in roundAN section 4, roundAT section 1 and gap 2. (Milman 1108.4609, Cor. 1.4, does not state the comparison of two models for real n.)

## 3. Convexity of the Gaussian hazard rate: no citation needed (roundAN section 1 cited Sampford 1953)
H = phi/(1-Phi), so H' = H(H-x). Let d = H - x > 0 and g = d(d+H) - 1; then H'' = H g. **Claim: g > 0.**
At a zero of g: dH = 1 - d^2, d' = dH - 1 = -d^2, H' = 1 - d^2, so g' = d'(d+H) + d(d'+H') = -d + d(1 - 2d^2) = -2d^3 < 0. So once g <= 0 at some x1, g < 0 for all x > x1. Then H is concave there, and dH < 1 - d^2 < 1, so H' < 1, and H' decreases: H - x falls below 0 in the end, against H > x. QED

## 4. Still unread
Gromov's book, Appendix C; Myers 1941; Sampford 1953 (no longer needed); journal versions of the arXiv papers.
