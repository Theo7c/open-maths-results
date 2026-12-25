**Work in progress. AI-assisted (section 4). Not peer reviewed, not checked by a human mathematician, not formally verified in Lean. Novelty is not established and no priority is claimed.**

# A sine bound for changes in Ritz values of three-dimensional subspaces

25 December 2026. Author line: not yet decided. See [PROVENANCE](../PROVENANCE.md). Left to Solve catalogue ID: `g-knyazev-argentati-sine` (that entry asks for every k; this note treats k = 3 only).

**Summary.** Let A be a Hermitian matrix and let X, Y span two subspaces of dimension k. Knyazev and Argentati conjectured that the absolute changes in the Ritz values of A between the two subspaces are weakly majorised by the products of the spectral spreads of A and the sines of the principal angles. This note gives a proof on paper for **k = 3 only**, in every ambient dimension, over the complex or real numbers, with no condition on the angles or on repeated eigenvalues. The proof assumes that the bound fails, takes a worst case, reduces it to dimension 6 with third spread zero, derives one pair of multiplier equations, and rules out every sign and tie pattern.

**Not claimed.** Nothing is claimed for k >= 4. The squared-sine inequality (2.4) of the same conjecture is not addressed. One AI review from a different model family has checked the source argument; no human expert has read it, and it has not been formally verified.

---

## 1. Statement, notation and earlier work

### 1.1 Statement

Field: complex. Real symmetric A with real X, Y is a special case.

- d >= 3; A is a d x d Hermitian matrix.
- X, Y are d x 3 matrices with X\*X = Y\*Y = I_3.
- Principal angles pi/2 >= theta_1 >= theta_2 >= theta_3 >= 0. The singular values of X\*Y are c_i = cos theta_i, so c_1 <= c_2 <= c_3. Put sigma_i = sin theta_i, so sigma_1 >= sigma_2 >= sigma_3 >= 0.
- Eigenvalues are always listed decreasingly: lambda_1 >= lambda_2 >= ...
- Spread: s_j = lambda_j(A) - lambda_(d-j+1)(A) if j <= d/2, and s_j = 0 if j > d/2.
- Delta_i = lambda_i(X\*AX) - lambda_i(Y\*AY), i = 1,2,3.
- F_m = sum of the m largest of the numbers |Delta_i|. F = F_3.

**(KA)** F_m <= s_1 sigma_1 + ... + s_m sigma_m for m = 1, 2, 3.

Degenerate cases included: repeated Ritz values, repeated eigenvalues of A, equal angles, zero angles, right angles, d = 3, 4, 5. (d = 3 forces X, Y to have the same range.)

This is the case k = 3 of inequality (2.3) in Conjecture 2.1 of Knyazev and Argentati [KA10]. As stated there it uses the spread of the compression of A to range X + range Y. It follows from (KA) applied to that compression (its dimension is at least 3, and Ritz values and angles do not change).

### 1.2 Fixed notation

In principal bases, C := X\*Y = diag(c_1,c_2,c_3). Put

    H = X*AX,   K = Y*AY,   T = Y*AX,   R = s_1 sigma_1 + s_2 sigma_2 + s_3 sigma_3.

L\* = supremum of F/R over all d >= 3, all A and all X, Y with R > 0. If R = 0 then either A is scalar or theta_1 = 0 (since R >= s_1 sigma_1 and s_1 = 0 only for scalar A), and F = 0.

At an extremiser: l0 = L\*/2, g_i = l0 s_i sigma_i, G = diag(g_1,g_2,g_3), S = g_1 + g_2.

### 1.3 Relation to published results

The literature check behind this section read many of the papers only in part, mostly in their arXiv versions, so theorem numbers may differ in the journal versions. It found no public proof or refutation of the case k = 3. A search cannot establish novelty.

**The conjecture.** Conjecture 2.1 of [KA10] has two parts: (2.3), the sine bound for any two subspaces of equal dimension, and (2.4), a squared-sine bound when one of the subspaces is A-invariant. Only (2.3) with k = 3 is treated here.

**Weaker bounds already proved for every k:**

- **One spread for all terms.** Knyazev and Argentati [KA06, Theorem 4.2] proved the weak majorisation with every s_j replaced by the largest spread, lambda_max - lambda_min. This already contains the m = 1 inequality of (KA).
- **An extra factor.** Massey, Stojanoff and Zarate [MSZ20, Corollary 3.14] proved the bound with the individual spreads and an extra factor 2/cos(theta_1), for theta_1 < pi/2.
- **Angles in place of sines.** The same authors [MSZ21, Theorem 3.4] proved the bound with the individual spreads and theta_j in place of sin(theta_j).

**One invariant subspace.** Argentati, Knyazev, Paige and Panayotov [AKPP08] proved squared-sine bounds with a single spread under conditions on the invariant subspace, and a weaker bound in general. Knyazev and Argentati [KA10, Theorem 2.2] proved (2.4) when the invariant subspace belongs to the k largest (or k smallest) eigenvalues. A preprint of Fang [F] claims (2.4) for every invariant subspace, and notes that the sine bound follows in that case. We have not checked its proof. None of these covers two general subspaces.

**Zhu dissertation.** Peizhen Zhu's 2012 dissertation [Z] was read in part (Chapters 6 and 7, with keyword searches of the remaining chapters). Theorem 6.4.2 (p. 128) quotes the known bound with a single full spectral spread. Conjectures 6.3.5 (p. 122) and 6.3.11 (p. 124) concern residual-based bounds. We did not find a proof or refutation of the exact k = 3 spread-times-sine case in the parts examined. This does not establish novelty.

---

## 2. Structure of the proof

Step 0 lists textbook facts, quoted without proof; every other step is proved in section 3. The step numbers are labels; the order of proof is given in 2.1.

| Step | Statement | Uses |
|---|---|---|
| 0 | Textbook matrix and convexity facts | - |
| 1 | Transport lemma | 0 |
| 2 | Trace criterion | 0 |
| 3 | Lemmas B, C, counting rule | 0 |
| 4 | Level sigma_1 bound, incl. zero angles | 1,2,3 |
| 5 | (KA) for m = 1, 2 and any k <= 3 | 1,2,3 |
| 6 | (KA) if at most two distinct angles | 1,2,3 |
| 7 | Angle-profile bound | 6 |
| 8 | Extremiser exists with d = 6, s_3 = 0 | 7, 10 |
| 9 | Distinct angles, mixed signs, s_2 > 0, all Delta_i != 0 | 2,4,5,6,8 |
| 10 | Determinant reduction: s_3 = 0 if sigma_3 > 0 | 0 |
| 11 | One multiplier pair (M,N) | 0, 9 |
| 12 | Decoupling | 5 |
| 13 | Prefix pattern, odd value simple on both sides | 9,11,12 |
| 14 | Middle pattern, both simple, theta_1 < pi/2 | 9,11,12 |
| 15 | Odd value tied on exactly one side | 9,11,12 |
| 16a | Odd value tied on both sides | 9,11,12 |
| 16b | Middle, both simple, theta_1 = pi/2 | 9,11,12 |
| 17 | Case split and conclusion | 5, 8, 9, 11, 13-16 |

### 2.1 Order of proof

Order of proof: 0 -> 1,2,3 -> 4,5,6 -> 7 -> 10 -> 8 -> 9 -> 11, 12 -> 13-16 -> 17. Step 10 uses only textbook facts. Steps 4-7 use no extremiser. Steps 13-16 use only 9, 11, 12 and do not use one another.

### 2.2 The case split is exhaustive

After step 9 the extremiser has theta_1 > theta_2 > theta_3 >= 0 (theta_1 <= pi/2 arbitrary), and all Delta_i nonzero with not all of one sign. The six mixed sign vectors are:

- **prefix class:** (++-), (--+), (+--), (-++);
- **middle class:** (+-+), (-+-).

The *odd* index is the one with the minority sign: 3 or 1 in the prefix class, 2 in the middle class. Its Ritz value is *simple* or *tied* (multiplicity >= 2) in H, and independently in K.

| Class | odd value in H / in K | theta_1 | closed by |
|---|---|---|---|
| prefix, normalised to (++-) | H value automatically simple; K simple | any | step 13 |
| prefix (++-) | K double or triple tie | any | step 15 |
| middle, normalised to (+-+) | simple / simple | < pi/2 | step 14 |
| middle | simple / simple | = pi/2 | step 16b |
| middle | tied on exactly one side | any | step 15 |
| middle | tied on both | any | step 16a |

Other degeneracies: equal angles (step 6); zero angle theta_3 = 0 is allowed inside steps 13-16 (c_3 = 1); right angle theta_1 = pi/2 (c_1 = 0) is treated in each step; s_3 = 0 is produced by step 8; s_2 = 0 is excluded by step 9; s_1 = s_2 is allowed (still g_1 > g_2); small d is padded to 6 in step 8.

---

## 3. The argument

### 3.0 Textbook facts used (Horn-Johnson, *Matrix Analysis*; Bhatia, *Matrix Analysis*, GTM 169)

- (T1) For Hermitian A, D of size d: tr(AD) <= sum_i lambda_i(A) lambda_i(D).
- (T2) If lambda(D) is majorised by a decreasing v in R^d (partial sums no larger, totals equal), then sum lambda_i(A) lambda_i(D) <= sum lambda_i(A) v_i (summation by parts).
- (T3) Courant-Fischer, Ky Fan maximum principle, Cauchy interlacing.
- (T4) Sylvester's law of inertia; Haynsworth additivity In[[P,Q],[Q\*,R]] = In(P) + In(R - Q\*P^-1 Q) for invertible Hermitian P, and the same with the roles of P and R exchanged.
- (T5) If H(t) = H + tH_1 + o(t) is Hermitian and l is an eigenvalue of H of multiplicity n at positions j+1..j+n, with E an isometry onto its eigenspace, then lambda_(j+i)(H(t)) = l + t lambda_i(E\*H_1E) + o(t) as t decreases to 0.
- (T6) For a compact convex set Q0 of Hermitian matrices and h(A) = max over Q in Q0 of tr(AQ), the one-sided derivative of h at A0 in direction E is the maximum of tr(EQ) over the maximisers Q at A0.
- (T7) A compact convex set not containing 0 can be strictly separated from 0.
- (T8) The product of positive numbers is Schur-concave: if x is majorised by y then prod x_i >= prod y_i.

### 3.1 Transport lemma and trace criterion

**Lemma A** (a form of Wielandt's principle; see Wielandt [W], Helmke and Rosenthal [HR], and Fang [F], Lemma 2, whose statement we follow; a proof is included for completeness). Let U, U' be k-dimensional subspaces, J: U -> U' a linear isomorphism, lambda_i and mu_i the Ritz values of A on U and U'. For indices i_1 < ... < i_m there is an m-dimensional L in U with

    sum_j (lambda_(i_j) - mu_(i_j)) <= tr A (P_L - P_(JL)).

*Proof.* Let F_i be the span of the first i Ritz vectors of U, and G_i the span of Ritz vectors i..k of U'. For g in GL(U') the flags (J F_p) and (g G_q) are transverse, meaning dim(J F_p ∩ g G_q) = max(0, p - q + 1), on a nonempty Zariski-open, hence dense, set of g (real or complex). (This holds over the reals too, where GL(U') has two components: for each (p, q) the bad g are those at which all minors of a certain size vanish, and a g taking the flag (G_q) to a flag opposite to (J F_p) is good for every pair. A nonzero real polynomial cannot vanish on an open set, so transverse g lie arbitrarily near I.) For such g near I pick 0 != w_j in J F_(i_j) ∩ g G_(i_j). Since J F_(i_(j-1)) ∩ g G_(i_j) = 0, w_j is not in J F_(i_(j-1)), which contains the earlier w's; so the w_j are independent. Their span W_g satisfies dim(W_g ∩ J F_(i_j)) >= j and dim(W_g ∩ g G_(i_j)) >= m - j + 1. Let g -> I along a subsequence on which W_g converges in the Grassmannian to W; these lower bounds on intersection dimensions survive the limit. Put L = J^-1 W. Then dim(L ∩ F_(i_j)) >= j, so lambda_j(A on L) >= lambda_(i_j) by max-min; and dim(W ∩ G_(i_j)) >= m - j + 1, so lambda_j(A on W) <= mu_(i_j) by min-max. Sum over j. QED

**Signed form.** Let J: range X -> range Y be one isomorphism and I a set of m indices, split into I+ (Delta_i >= 0) and I- (the rest). Apply Lemma A to J for I+ and to J^-1 for I-. This gives subspaces L+, L- of range X of dimensions m+, m- with

    sum_(i in I) |Delta_i| <= tr(A D),    D = P_(L+) - P_(J L+) - P_(L-) + P_(J L-).        (1)

No relation between L+ and L- is assumed. D has trace 0, is supported on range X + range Y, and has at most m positive and at most m negative eigenvalues (on the kernel of P_(L+) + P_(J L-), whose codimension is at most m, D equals -P_(J L+) - P_(L-) and so is nonpositive; hence D has at most m positive eigenvalues. Exchange the signs for the negative ones).

**Lemma T (trace criterion).** Let tau_1 >= ... >= tau_h >= 0 with 2h <= d. Let D be Hermitian d x d, trace 0, with at most h positive and h negative eigenvalues and lambda_j(D), lambda_j(-D) <= tau_j for j <= h. Then tr(AD) <= sum_(j<=h) s_j tau_j.

*Proof.* Let v = (tau_1..tau_h, 0..0, -tau_h..-tau_1) in R^d. For j <= d/2 the sum of the top j eigenvalues of D is at most tau_1 + ... + tau_min(j,h), the j-th partial sum of v. For j > d/2 it equals, by trace 0, the sum of the top d - j eigenvalues of -D, at most tau_1 + ... + tau_min(d-j,h), again the partial sum of v. So lambda(D) is majorised by v. Apply (T1), (T2); sum lambda_i(A) v_i = sum s_j tau_j. QED

### 3.2 The fixed map and the eigenvalue counts (k >= 1 general)

Assume c_1 > 0. Put t_i = c_i/c_1 + sqrt((c_i/c_1)^2 - 1) >= 1, Sg = diag(t_i), Phi = Y Sg, and J(Xa) = Phi a. Then c_i = (c_1/2)(t_i + 1/t_i), so

    X*Phi = C Sg = (c_1/2)(I + Sg^2),    Phi*Phi = Sg^2.                                  (2)

**Lemma B.** Let 0 < sig <= 1, c = sqrt(1 - sig^2), A0 and B0 any Hermitian forms on a space V, and L+, L- subspaces of V of dimensions m+, m-. For a+, b+ in L+ and a-, b- in L-, with x = a+ + a-, y = b+ + b-, let

    q = A0(x,x) + B0(y,y) + c Re[A0(x,y) + B0(x,y)] - sig [A0(a+,a+) - B0(b+,b+) - A0(a-,a-) + B0(b-,b-)].

Then q has at most m+ + m- positive squares.

*Proof.* Let kappa_0 = c/(1+sig), so kappa_0 c = 1 - sig, kappa_0^2 (1+sig) = 1 - sig, c (1 + kappa_0^2) = 2 kappa_0. Restrict to a+ = a, b+ = -kappa_0 a, b- = b, a- = -kappa_0 b (a in L+, b in L-), a space of dimension m+ + m-. Then x = a - kappa_0 b, y = b - kappa_0 a. The A0-part of q has coefficients (1 - kappa_0 c - sig) on A0(a,a), (kappa_0^2 (1+sig) - kappa_0 c) on A0(b,b), (c(1+kappa_0^2) - 2 kappa_0) on Re A0(a,b): all zero. The B0-part is the same with a and b exchanged. So q vanishes on a space of dimension m+ + m- inside a space of dimension 2(m+ + m-), and a positive definite subspace meets it only in 0. QED

**Lemma C.** Let J and Phi be as above (any positive diagonal Sg), L± given in coordinates C^k, and sig > 0. Let q_sig(a+,b+,a-,b-) = |X(a+ + a-) + Phi(b+ + b-)|^2 - sig [ |X a+|^2 - |Phi b+|^2 - |X a-|^2 + |Phi b-|^2 ]. Then

    #{eigenvalues of D greater than sig} = pos(q_sig) - (m+ + m-).

*Proof.* Choose bases of L± that are orthonormal for a\*b in the X-blocks and for a\*Sg^2 b in the Phi-blocks, so D = W Gm W\* with W the matrix of the four blocks and Gm = diag(I, -I, -I, I). q_sig is represented by W\*W - sig Gm. By (T4) applied twice to [[sig I_d, W], [W\*, Gm]]: In(sig I_d) + In(Gm - W\*W/sig) = In(Gm) + In(sig I_d - D). Compare negative parts: pos(W\*W - sig Gm) = (m+ + m-) + neg(sig I - D). QED

**Counting rule.** Let c in (0,1), sig = sqrt(1 - c^2), r0 > 0, and suppose (on C^k, or on a subspace V containing L±)

    x* (X*Phi/r0) y = (c/2) x*(I + Sg^2/r0^2) y + x* E y,

with E diagonal (in the basis used) with e nonzero real entries. Then D and -D each have at most e eigenvalues above sig.

*Proof.* Replacing Sg by Sg/r0 does not change the subspaces J L±, so D is unchanged. Then q_sig equals the Lemma B form with A0 = a\*b, B0 = a\*(Sg/r0)^2 b, plus 2 Re x\*Ey. The latter has e positive squares on pairs (x,y), so at most e after pulling back. pos(q + q') <= pos(q) + pos(q'), so Lemmas B and C give at most e. Exchanging L+ and L- turns D into -D. QED

**Model for continuity.** The nonzero spectrum of D is that of Gm W\*W, so depends only on C, Sg, L±. Realise it by X = [I;0], Y = [C; diag(sigma_i)] in C^(2k). For fixed L±, D is then continuous in c on the ordered cone 0 < c_1 <= ... <= c_k <= 1, where c_i/c_1 >= 1 and so the t_i are real. So bounds lambda_j(±D) <= sigma_j proved for points of this cone with c_k < 1 hold on the whole cone (zero angles), and then in the physical space.

**Right angles** (c_1 = 0): replace each y_i with c_i = 0 by sin(eps) x_i + cos(eps) y_i. This stays in the physical space, Ritz values and angles move continuously, and every inequality F_m <= sum s_j sigma_j proved for eps > 0 passes to eps = 0.

### 3.3 The inequalities that need no extremiser

**Step 6: k = 3, at most two distinct angle values (zero counts as a value).** Then (KA) holds for m = 1, 2, 3.

*Proof.* Equal angles all zero: trivial. First take all angles in (0, pi/2). Let c_i = c_1 for i <= p and c_i = c' > c_1 for i > p, so Sg = 1 on the first p coordinates and a constant t on the rest. Take J from 3.2 for any I, with (1).
- Level sigma_1: r0 = 1, c = c_1, E = 0 by (2). So no eigenvalue of ±D exceeds sigma_1.
- Level sigma_k (if p < k): r0 = t, c = c'. For i > p the diagonal entry of X\*Phi/r0 is c' t/t = c' and the reference is (c'/2)(1+1) = c', so E_ii = 0. Hence e <= p: at most p eigenvalues of ±D exceed sigma_k.

So lambda_j(±D) <= sigma_j for all j <= k. Zero angles, with c_1 > 0 still: the same bounds hold by the model limit of 3.2 (two values stay two values). Now D has at most min(m, r) positive and negative eigenvalues, where r = number of positive angles (because sigma_(r+1) = 0), and 2r <= d. Lemma T with h = min(m,r), tau = sigma gives tr(AD) <= sum_(j<=m) s_j sigma_j. With (1) this is (KA) whenever c_1 > 0. Right angles (c_1 = 0): D is not defined there, so take the right-angle limit of 3.2 in the inequality just proved, not in D (again two values stay two values). QED

**Step 5: (KA) for m = 1, 2, any k <= 3** (k = 1, 2 are what decoupling needs).

*Proof.* First take all angles in (0, pi/2).
- m = 1: level sigma_1 above (E = 0).
- m = 2, the two indices of opposite signs: use the fixed map J; L+ and L- are lines. Choose a 2-dimensional V in C^k containing both. Take a basis of V orthonormal for a\*b that diagonalises a\*Sg^2 b on V, with values w_1 <= w_2. By interlacing t_2^2 <= w_2 <= t_k^2. Let r0 = sqrt(w_2), c\* = (c_1/2)(r0 + 1/r0); as this increases with r0 >= 1, c_2 <= c\* <= c_k < 1. In this basis x\*X\*Phi y = (c_1/2) x\*(I + Sg^2) y, and the second diagonal entry of E at (r0, c\*) is c_1(1 + w_2)/(2 r0) - c\* = 0. So e <= 1 on V, and lambda_2(±D) <= sqrt(1 - c\*^2) <= sigma_2. With level sigma_1, lambda_1(±D) <= sigma_1.
- m = 2, the two indices of the same sign: use instead J = P_Y restricted to range X (invertible since c_1 > 0) in Lemma A; then D = ±(P_L - P_(JL)) with dim L = 2. The cosines of the angles between L and JL are the singular values of C restricted to L, and by interlacing the j-th smallest is >= c_j. So lambda_j(±D) <= sigma_j.

Zero angles: in the first two cases by the model; in the third case the argument already allows them. Right angles: by the limit. Lemma T with h = min(m, r) concludes. QED

**Step 4: level sigma_1 bound.** For k = 3 and d >= 6: F <= sigma_1 (s_1 + s_2 + s_3). In particular F <= s_1 sigma_1 = R if s_2 = 0.

*Proof.* First all angles in (0, pi/2): fixed map, m = 3, level sigma_1 gives lambda_j(±D) <= sigma_1; D has at most 3 positive and 3 negative eigenvalues; Lemma T with h = 3, tau = (sigma_1, sigma_1, sigma_1). **Zero angles:** let r be the number of positive angles. Then dim(range X + range Y) = 3 + r and d >= 6, so the orthogonal complement of range X + range Y has dimension d - 3 - r >= 3 - r. Hence for the 3 - r indices with y_i = x_i we can choose unit vectors u_i in that complement that are also mutually orthonormal; replace y_i by cos(eps) x_i + sin(eps) u_i, apply the bound, let eps -> 0. A right angle is treated as in 3.2, applied after or together with this. If all angles are zero, F = 0. QED

**Equal signs.** If all Delta_i >= 0 then F = tr A (XX\* - YY\*), and XX\* - YY\* has nonzero eigenvalues ±sigma_i, one pair per principal plane; Lemma T gives F <= R. If all <= 0, exchange X and Y.

**Step 7: angle-profile bound.** F <= sum_(i<=3) s_i b_i with b_i = sum_(j=i)^3 sin(theta_j - theta_(j+1)), theta_4 = 0. Consequently F <= (theta_1 / sin theta_1) R when theta_1 > 0.

*Proof.* Put delta_j = theta_j - theta_(j+1) >= 0. In each principal plane with theta_i > 0 let z_i = (y_i - c_i x_i)/sigma_i. Let W_0 = X, and let W_j arise from W_(j-1) by rotating its first j columns by the further angle delta_j inside span(x_i, z_i) (nothing to rotate when theta_i = 0, since then delta_j = 0 for j >= i). W_3 spans range Y. W_(j-1), W_j have angles delta_j (j times) and 0, so by step 6 their total Ritz difference is at most sin(delta_j) (s_1 + ... + s_j). The signed differences telescope; take absolute values and add. This gives sum s_i b_i. Finally b_i <= theta_i, and theta_i <= (theta_1/sin theta_1) sin theta_i because theta/sin theta increases on (0, pi/2]. QED

### 3.4 Reduction to an extremiser (step 8)

Suppose L\* > 1. We produce one extremiser with d = 6 and s_3 = 0, and show in 3.6-3.12 that it cannot exist. Only existence is needed; no statement about *every* extremiser in every dimension is used.

**d = 6.** If d > 6, compress A to a 6-dimensional W containing range X + range Y: H, K, angles unchanged, and s_j does not increase (interlacing). If d < 6, let A' = A plus mu I_(6-d), with mu a median eigenvalue of A (the middle one if d is odd; any value between lambda_(d/2+1) and lambda_(d/2) if even), and extend X, Y by zero rows. Then s_j(A') = s_j(A) for j <= d/2 and s_j(A') = 0 for d/2 < j <= 3. F is unchanged, so F > 0 is preserved, and F > 0 forces R > 0 because R = 0 gives F = 0 (section 1.2). So for the points with F > 0, the only ones that matter here, the ratio stays defined; F/R never decreases, and L\* is the supremum over d = 6.

**Existence.** By shift and positive scaling normalise tr A = 0, s_1 = 1; this set is compact, as are the pairs (X,Y). By step 7, F/R <= theta_1/sin theta_1 <= pi/2, so L\* is finite. Along a maximising sequence with limit ratio L\* > 1, theta_1 stays away from 0. A limit point therefore has theta_1 > 0, R >= s_1 sigma_1 > 0, and ratio L\*.

**s_3 = 0.** If sigma_3 > 0 at this maximiser (A0,X,Y), then A0 maximises F/R over A for the fixed X, Y, with value L\* > 1, so s_3(A0) = 0 by step 10 (3.5). If sigma_3 = 0, then dim(range X + range Y) <= 5: compress A to a 5-dimensional space containing it and pad with a median eigenvalue. F is unchanged and positive, so R > 0 as before, and R does not increase (the third term of R is zero anyway), so this is again a maximiser, now with s_3 = 0.

### 3.5 Determinant reduction (step 10)

Let d = 6, sigma_3 > 0, X, Y fixed, and L = max over non-scalar A of F(A)/R(A) (attained by compactness). **If L > 1 then every maximiser A0 has s_3(A0) = 0.**

*Proof.* Suppose s_3(A0) > 0. Put eps_i = +1 if Delta_i(A0) >= 0, else -1, and G0(A) = sum eps_i Delta_i(A) - L R(A). Then G0 <= F - LR <= 0 and G0(A0) = 0, so every one-sided directional derivative of G0 at A0 is <= 0.

*Derivative.* On a cluster of equal eigenvalues of H (indices I, value h0), Delta_i = h0 - lambda_i(K) is nondecreasing in i, so the signs on I are p minuses then pluses. With Kc the compression of X\*EX to the eigenspace, (T5) gives sum_(i in I) eps_i lambda_i' = tr Kc - 2 (sum of the p largest eigenvalues of Kc) = min { tr Kc (I - 2 rr) : 0 <= rr <= I, tr rr = p }. On a cluster of K the signs are p pluses then minuses, and the contribution -sum eps_i lambda_i'(K) is the same kind of minimum. Hence the derivative of the first part of G0 is min over (M,N) of tr E (XMX\* - YNY\*), where M, N run over compact convex sets of Hermitian contractions (M block I - 2rr, N block 2rr - I on the clusters). Also R(A) = max { tr(AQ) : lambda(Q) majorised by v }, v = (sigma_1,sigma_2,sigma_3,-sigma_3,-sigma_2,-sigma_1); use (T6). So G0'(E) is the minimum of tr(EZ) over one compact convex set of Z = XMX\* - YNY\* - LQ. By (T7), 0 lies in it: there are such M, N, Q with

    D0 = X M X* - Y N Y* = L Q,     Q maximising for A0.

*A spectral gap.* Let a_i = lambda_i(A0), q_j and V_j the partial sums of lambda(Q) and v. Equality in (T1)-(T2) gives sum_j (a_j - a_(j+1))(V_j - q_j) = 0 with nonnegative terms. s_3(A0) > 0 means a_3 > a_4, so q_3 = V_3 = sigma_1 + sigma_2 + sigma_3, the largest value any V_j takes. Hence the positive eigenvalues of D0 sum to exactly L(sigma_1+sigma_2+sigma_3), and by trace 0 so do the negative ones in modulus.

*Determinant.* If D0 had only r < 3 positive eigenvalues their sum would be at most L(sigma_1+...+sigma_r), too small since sigma_3 > 0. So D0 has at least three positive eigenvalues. The same argument for -D0 gives at least three negative eigenvalues, so in d = 6 there are exactly three of each sign: positive p_i and negative -n_i. Both p and n are majorised by L sigma with equal totals, so by (T8) prod p_i, prod n_i >= L^3 prod sigma_i. But D0 = W diag(M,-N) W\* with W = [X Y] invertible 6 x 6 and det W\*W = det [[I,C],[C,I]] = prod sigma_i^2. Hence prod p_i prod n_i = |det M| |det N| prod sigma_i^2 <= prod sigma_i^2. So L^6 <= 1, contradiction. QED

### 3.6 Facts about the extremiser (step 9)

Fix the extremiser of 3.4: d = 6, s_3 = 0, F = L\* R, L\* > 1.

- Angles distinct: otherwise step 6 gives F <= R. So theta_1 > theta_2 > theta_3 >= 0, 0 <= c_1 < c_2 < c_3 <= 1; in particular c_2, c_3 > 0 even if c_1 = 0.
- s_2 > 0: otherwise step 4 gives F <= R.
- All Delta_i != 0: otherwise F = F_2 <= s_1 sigma_1 + s_2 sigma_2 <= R by step 5.
- Signs mixed: by "equal signs".
- Since s_1 >= s_2 > 0 and sigma_1 > sigma_2 > 0: **g_1 > g_2 > 0 = g_3**.

### 3.7 One multiplier pair (step 11)

**Claim.** There are Hermitian contractions M, N with [M,H] = 0, [N,K] = 0 and

    T M = C (H M - G),     N T = (N K + G) C,     tr(HM) - tr(KN) = 2S.                   (E)

In cluster eigenbases M has, on each cluster of H, the form I - 2rr with tr rr = number of minus signs there, and N, on each cluster of K, the form 2rr - I with tr rr = number of plus signs there. On a simple eigenvalue both equal the sign.

*Proof.* Keep A fixed. F(X',Y') - L\* R(X',Y') <= 0 for **all** isometry pairs, with equality at (X,Y). With the signs eps_i frozen, G1 = sum eps_i Delta_i - L\* R has a maximum value 0 at (X,Y). R = s_1 sigma_1 + s_2 sigma_2 near (X,Y), and sigma_1, sigma_2 are differentiable there: sigma_1^2 > sigma_2^2 > sigma_3^2 are simple eigenvalues of I - (X'\*Y')\*(X'\*Y') and the first two are positive (sigma_1 = 1 is allowed; no smoothness of sigma_3 is needed). Every horizontal tangent (h,k), X\*h = 0 = Y\*k, is realised by the curves (X + th)(I + t^2 h\*h)^(-1/2), (Y + tk)(I + t^2 k\*k)^(-1/2), so the one-sided derivative of G1 along them is <= 0. As in 3.5 that derivative is

    min over (M,N) of [ tr(M H'(h)) - tr(N K'(k)) ] - L* dR(h,k),

with H' = h\*AX + X\*Ah, K' = k\*AY + Y\*Ak, and dR linear. It is a minimum of linear functionals over a compact convex set and is <= 0 in every direction, so by (T7) **one** pair (M,N) makes the functional vanish identically.

*Derivatives of sigma.* Put z_i = (y_i - c_i x_i)/sigma_i for sigma_i > 0 and w_i = -sigma_i x_i + c_i z_i; then z_i is orthogonal to range X, w_i to range Y. For i = 1, 2, first-order perturbation of the simple eigenvalue c_i^2 gives d(sigma_i) = -c_i Re(h_i\* z_i) and d(sigma_i) = +c_i Re(k_i\* w_i). (Both vanish when c_1 = 0.) With kap_i = s_i c_i, kap_3 = 0, Z and Wm the matrices of z_i, w_i (third columns may be set to zero, as kap_3 = 0), and tr(M H') = 2 Re tr(h\*AXM), vanishing for all h and k gives

    (I - P_X) A X M = -l0 Z diag(kap),     (I - P_Y) A Y N = -l0 Wm diag(kap).

Multiply the first on the left by Y\*, using Y\*z_i = sigma_i e_i: TM - CHM = -CG. Multiply the second by X\*, using X\*w_i = -sigma_i e_i: T\*N - CKN = CG; take adjoints (G and C commute). Finally the frozen signs and cluster forms give sum eps_i lambda_i(H) = tr(HM), similarly for K, and F = L\* R = 2S. QED

**Shift.** (E) is unchanged in form under A -> A + mu I: T becomes T + mu C, H and K gain mu I, and tr M = tr N = sum eps_i.

**Symmetries.** Both A -> -A and X <-> Y keep the extremiser property and C, G. They act on the sign vector by (e1,e2,e3) -> (-e3,-e2,-e1) and (e1,e2,e3) -> (-e1,-e2,-e3). We apply them to the extremiser first and then take (M,N) from the claim.

### 3.8 Decoupling (step 12)

**If for some i, H_ij = K_ij = T_ij = T_ji = 0 for all j != i, then F <= R**, a contradiction.

*Proof.* Let H_i = span(x_i,y_i) and V' = sum of the other two planes; the H_j are mutually orthogonal. The four vanishing sets say A has no matrix entries between H_i and V'. So on V = range X + range Y, A is a direct sum A_1 + A_2 with a k = 1 problem and a k = 2 problem. F is the sorted-pairing sum of |Delta|, which is the smallest over all pairings, so F <= F(block 1) + F(block 2). By step 5 each is at most its own sum of (block spread) x (block sine). For each block choose Q_b on it, diagonal in an eigenbasis of A_b, with eigenvalues the block's positive sines, zeros, their negatives, so that tr(A_b Q_b) equals that sum. Q = Q_1 + Q_2 has spectrum ±sigma_i and zeros, so tr(A_V Q) <= sum s_j(A_V) sigma_j <= R by (T1) and interlacing. QED

### 3.9 Odd value simple on both sides (steps 13 and 14)

Here M and N are reflections. For the odd index: M = I - 2aa\*, N = I - 2bb\*, with a, b unit eigenvectors of H, K for the odd Ritz values l, l' (in the prefix class normalise to (++-); the two majority values may coincide, and then the block of M or N is I, consistent with the formula). Since M^2 = N^2 = I, (E) gives

    T = C (H - G M) = (K + N G) C,   hence   c_i H_ij - c_j K_ij = c_i g_i M_ij + c_j g_j N_ij.    (3)

**Step 13: prefix pattern (++-), any theta_1.** l = lambda_3(H), l' = lambda_3(K), l' > l, and lambda_2(H) > lambda_2(K) >= l'. From (E) and T = C(H - GM): N (CH - KC) = CG + N C G M. Apply to a (Ha = la, Ma = -a): N (l - K) C a = 2 bb\* C G a. For an eigenvector h of K with value u > l': h\*b = 0, h\*N = h\*, so (l - u) h\*Ca = 0, hence h\*Ca = 0. So Ca is a multiple of b. Mirror: (CH - KC) M = CG + N C G M; apply to b and take the adjoint form to get M (H - l') C b = 2 aa\* C G b. For an eigenvector h of H orthogonal to a, its value u >= lambda_2(H) > l', so h\*Cb = 0. So Cb is a multiple of a. If Ca != 0 and Cb != 0, a is an eigenvector of C^2, so a = e_i up to phase, and b is proportional to Ca, so also e_i. If Ca = 0 then c_1 = 0, a = e_1; Cb is a multiple of e_1 but has zero first entry, so Cb = 0, b = e_1. Cb = 0 is symmetric. In all cases a, b are multiples of the same e_i. Then M, N are diagonal; (3) together with its conjugate transpose is a 2 x 2 system with determinant c_j^2 - c_i^2 != 0, so H_ij = K_ij = 0 off the diagonal (also when c_1 = 0), and T = C(H - GM) is diagonal. Decoupling. Contradiction. QED

**Step 14: c_1 > 0, both reflections** (needed for the middle pattern (+-+); the argument does not use the pattern). Solving (3) with the conjugate of its (j,i) entry, for i != j,

    H_ij = p_ij M_ij - c_i c_j q_ij N_ij,        K_ij = c_i c_j q_ij M_ij - p_ij N_ij,        (4)
    q_ij = (g_j - g_i)/(c_j^2 - c_i^2),          p_ij = (c_j^2 g_j - c_i^2 g_i)/(c_j^2 - c_i^2),

and on the diagonal H_ii - K_ii = g_i (M_ii + N_ii) = g_i (2 - 2 tau_i), with tau_i = |a_i|^2 + |b_i|^2, sum tau_i = 2. Since g strictly decreases and c strictly increases, **every q_ij < 0**. The value equation reads tr H - tr K + 2(l' - l) = 2S, so l' - l = sum g_i tau_i.

For i with a_i b_i != 0, divide the i-th entry of Ha = la by a_i and of Kb = l'b by b_i, using (4):

    l  = H_ii - 2 sum_(j!=i) p_ij |a_j|^2 + 2 sum c_i c_j q_ij (b_i/a_i) conj(b_j) a_j,
    l' = K_ii + 2 sum_(j!=i) p_ij |b_j|^2 - 2 sum c_i c_j q_ij (a_i/b_i) conj(a_j) b_j.

Subtract, take real parts, insert l' - l and the diagonal relation. Using sum tau = 2, the coefficient of tau_i cancels and that of tau_j is (g_i+g_j)/2 - p_ij = -q_ij (c_i^2+c_j^2)/2. With e_i = 2|a_i b_i|/tau_i in [0,1] (e_i = 0 if tau_i = 0) and phi_i the phase of b_i/a_i, multiplying by |a_i b_i| gives

    sum_(j!=i) |q_ij| tau_i tau_j [ e_i (c_i^2+c_j^2) - 2 c_i c_j e_j cos(phi_i - phi_j) ] = 0.

(Terms with a_j b_j = 0 have e_j = 0 and need no phase.) Multiply by e_i and sum over i (rows with e_i = 0 contribute 0):

    0 = sum_(i<j) |q_ij| tau_i tau_j [ (c_i^2+c_j^2)(e_i^2+e_j^2) - 4 c_i c_j e_i e_j cos(phi_i-phi_j) ]
      >= sum_(i<j) |q_ij| tau_i tau_j (c_i - c_j)^2 (e_i^2 + e_j^2).

So e_i = e_j = 0 whenever i != j and tau_i tau_j > 0. Either only one tau_i is nonzero, and a, b are multiples of the same e_i; or every a_i b_i = 0, so a and b have disjoint supports among three coordinates and one of them has a single coordinate, say a = e_i and b_i = 0 (or the same with a, b exchanged). In both outcomes M_ij = N_ij = 0 for all j != i, so H_ij = K_ij = 0 by (4) and T_ij = T_ji = 0 from T = C(H - GM). Decoupling. Contradiction. QED

### 3.10 Odd value tied on exactly one side (step 15)

**Normalisation.** Signs (++-) or (+-+), H's odd value l simple, K's odd value l' tied. (The other middle arrangements map to this by A -> -A, by X <-> Y, or both: the composite fixes (+-+) and exchanges the sides.) In (++-), H's odd value is automatically simple, so a prefix tie is always on K. Shift so l' = 0 and put r = l' - l > 0. Then

- M = I - 2aa\*, |a| = 1, Ha = -ra.
- N = I - 2v with v >= 0, tr v = 1, supported on ker K; so tr N = 1.
- K = q hh\* with |h| = 1, vh = 0, Nh = h (double tie), or K = 0 (triple tie, "q = 0", h absent).

*Why.* (+-+): K cannot tie positions 2 and 3, since lambda_3(H) > lambda_3(K) = lambda_2(K) > lambda_2(H) is impossible; so lambda_1(K) = lambda_2(K) = 0 > q. On that 2-space the multiplier is 2rr - I with tr rr = 1; put v = I - rr there. (++-): double tie lambda_2 = lambda_3 = 0, q = lambda_1(K) > 0, same construction. Triple tie K = 0: the multiplier is 2rr - I with tr rr = 2 on C^3; v = I - rr.

Put p = Ch, alpha_i = |a_i|^2, pi_i = |p_i|^2, z_i = conj(p_i) a_i, B = H - GM.

**Identities.** As M^2 = I, T = CB, with B_ij = H_ij - g_i (delta_ij - 2 a_i conj(a_j)). Then N C B = (NK + G) C = q h p\* + CG.

- **(a)** Apply to a: -N(rCa - CGa) = q h (h\*Ca) + CGa, so 2v(rCa - CGa) = rCa + q h h\*Ca. Left-multiply by h\*: (r+q) h\*Ca = 0. q = -r is impossible: in (++-) q > 0 when nonzero; in (+-+) it would give lambda_3(K) = lambda_2(H) >= lambda_3(H) > lambda_3(K). So for q != 0, h\*Ca = 0, that is z_1+z_2+z_3 = 0.
- **(R)** Row h of the identity (h\*N = h\*): p\*B = q p\* + p\*G, so Hp = qp + 2(I - aa\*) G p.
- **(Sym)** B\*CNCB is Hermitian and equals B\*C (q h p\* + CG) = q (qp + Gp) p\* + (H - MG) C^2 G. Writing f_i = g_i c_i^2 and taking entry (i,j) of (that) minus (its adjoint):

      H_ij (f_j - f_i) + 2 a_i conj(a_j)(g_j f_j - g_i f_i) + q (g_i - g_j) p_i conj(p_j) = 0.

- **(e)** If c_1 > 0, (Sym) with j = 3 (f_3 = 0) gives H_i3 = -2 g_i a_i conj(a_3) + q p_i conj(p_3)/c_i^2 for i = 1,2. Then column 3 of the identity gives CBe_3 = q conj(p_3) h + c_3 (H_33 - q|h_3|^2) e_3, hence (H_33 - q|h_3|^2) N e_3 = 0.
- **(f)** If q != 0 and N kills a nonzero u, then h = e_2 up to phase. Indeed h\*u = h\*Nu = 0 and vu = u/2; v has trace 1 and vh = 0, so its third eigenvalue is 1/2; so v = (I - hh\*)/2 and N = hh\*. Column 2 reads h (h\*Te_2 - q conj(p_2)) = c_2 g_2 e_2 != 0, so h is parallel to e_2. If moreover c_1 > 0, column 1 makes e_1 parallel to h too: impossible.
- **(g)** tr(HM) = tr H + 2r and tr(KN) = q, so tr H + 2r - q = 2S.

**15A: c_1 > 0, q != 0, all a_i != 0.** By (f) N e_3 != 0 (else column 1 and 2 give the contradiction in (f)), so H_33 = q|h_3|^2 = q pi_3/c_3^2 by (e). A common diagonal unitary change of X and Y makes a_i > 0 and preserves C, G, (E). Row 3 of Ha = -ra times a_3:

    -2 alpha_3 (g_1 alpha_1 + g_2 alpha_2) - q conj(z_1+z_2) (z_1/c_1^2 + z_2/c_2^2) + H_33 alpha_3 = -r alpha_3.      (*3)

Its imaginary part is q(1/c_2^2 - 1/c_1^2) Im(conj(z_1) z_2) up to sign, so conj(z_1) z_2 is real. z_1 = z_2 = 0 would give z = 0, p = 0, h = 0. So after a phase on h all z_i, p_i are real. Row 1 of Ha = -ra, with H_11, H_13, r real and a_i > 0, makes H_12 real. Put nu = alpha_1 + alpha_2 and y = H_12 + 2 a_1 a_2 S. Solving rows 1 and 2 for H_11, H_22, inserting in (g) and using nu + alpha_3 = 1 and sum p_i^2/c_i^2 = 1:

    y = q p_1 p_2 (alpha_2/c_1^2 + alpha_1/c_2^2)/nu.                                     (Y)

(Sym) for (1,2), times a_1 a_2, with H_12 = y - 2 a_1 a_2 S, and using g_2 f_2 - g_1 f_1 - S(f_2 - f_1) = -g_1 g_2 (c_2^2 - c_1^2):

    q z_1 z_2 W0 = 2 alpha_1 alpha_2 g_1 g_2 (c_2^2 - c_1^2) > 0,
    W0 = [alpha_2 g_2 (c_2^2-c_1^2)/c_1^2 + alpha_1 g_1 (c_2^2-c_1^2)/c_2^2]/nu > 0.

So z_1 z_2 != 0. Now take a_1 x (component 1 of (R)) - p_1 x (component 1 of Ha = -ra):

    H_12 (a_1 p_2 - p_1 a_2) + H_13 (a_1 p_3 - p_1 a_3) - (q+r) z_1 - 2 g_1 z_1 + 2 alpha_1 (g_1 z_1 + g_2 z_2) = 0.

Insert H_12 = y - 2a_1a_2 S, H_13 from (e), p_i = z_i/a_i, z_3 = -(z_1+z_2), and from (*3) r = 2(g_1 alpha_1 + g_2 alpha_2) + q(z_1+z_2)(z_1/c_1^2+z_2/c_2^2)/alpha_3 - q pi_3/c_3^2. The coefficient of 2g_1 is -alpha_1(z_2+z_3) + (alpha_2+alpha_3-1) z_1 = 0 and that of 2g_2 is -(alpha_1 z_2 - alpha_2 z_1) - alpha_2 z_1 + alpha_1 z_2 = 0. Using pi_3/c_3^2 - 1 = -(z_1^2/(alpha_1 c_1^2) + z_2^2/(alpha_2 c_2^2)), the q-terms collect to

    q z_1 z_2 (z_1+z_2) (1/c_1^2 - 1/c_2^2) / (nu alpha_3) = 0.                            (K)

(Coefficient of q/c_1^2: z_1(z_1+z_2) z_2/alpha_3 + z_1^2 z_2 (1 - alpha_2/nu)/alpha_1 + z_1 z_2^2/nu = z_1z_2(z_1+z_2)(1/alpha_3 + 1/nu). Coefficient of q/c_2^2: the negative of this.) Hence z_2 = -z_1, z_3 = 0, p_3 = 0.

**(W).** Nh = h and tr N = 1 mean N induces a traceless map on C^3/span(h). With om(u,u') = det(h,u,u'), om(Nu,u') + om(u,Nu') = 0. Take u = Te_1, u' = Te_2; by the identity N T e_i = c_i g_i e_i mod h. Expanding the two determinants,

    g_1 (p_3 B_22 - p_2 c_3^2 B_32/c_2^2) + g_2 (p_3 B_11 - p_1 c_3^2 B_31/c_1^2) = 0.

With p_3 = 0: B_3i = H_3i = -2 a_3 a_i g_i (i = 1,2), so 2 a_3 g_1 g_2 c_3^2 (z_1/c_1^2 + z_2/c_2^2) = 0, forcing z_1 = 0 since z_2 = -z_1. Contradiction.

**15B: c_1 > 0, q = 0, all a_i != 0.** (Sym) for (1,2): if f_1 = f_2 then a_1 a_2 = 0. So f_1 != f_2 and H_12 = -2 a_1 conj(a_2) rho0, rho0 = (g_2 f_2 - g_1 f_1)/(f_2 - f_1); H_i3 = -2 a_i conj(a_3) g_i; H_33 N e_3 = 0. Rows 1, 2 give H_11 = -r + 2 rho0 alpha_2 + 2 g_1 alpha_3, H_22 = -r + 2 rho0 alpha_1 + 2 g_2 alpha_3; row 3 gives H_33 = 2(g_1 alpha_1 + g_2 alpha_2) - r.
- H_33 = 0: then (g) gives 2 rho0 nu + 2 alpha_3 S = 2S, so rho0 = S, which means g_1 g_2 (c_1^2 - c_2^2) = 0. Contradiction.
- H_33 != 0: N e_3 = 0, so N = diag(N', 0) with tr N' = 1, and N' C' B' = C' G' on the leading 2 x 2 blocks. C'G' is invertible, so B' is, and tr N' = tr(G' B'^-1). From (g), H_33 = 2 nu (S - rho0) and -r = 2 alpha_1 (g_2 - rho0) + 2 alpha_2 (g_1 - rho0), whence B'_11 = g_1 + 2 alpha_1 (g_2 - rho0), B'_22 = g_2 + 2 alpha_2 (g_1 - rho0), B'_12 B'_21 = 4 alpha_1 alpha_2 (g_1-rho0)(g_2-rho0). So det B' = g_1 B'_22 + g_2 B'_11 - g_1 g_2 and tr N' = 1 + g_1 g_2/det B' != 1. Contradiction.

**15C: c_1 > 0, some a_i = 0** (q zero or not). (e) still holds. Note M_ij = 0 when a_i a_j = 0 (i != j).
- a = e_i: H_ij = 0 (j != i), and for q != 0, (a) gives h_i = 0, so K_ij = 0; T_ij = c_i(H_ij - g_i M_ij) = 0 = T_ji. Decoupled.
- only a_3 = 0: row 3 reads H_31 a_1 + H_32 a_2 = 0, that is q p_3 (z_1/c_1^2 + z_2/c_2^2) = 0, and z_2 = -z_1 by (a); so q p_3 z_1 = 0. If q = 0 or p_3 = 0, H_3j = K_3j = 0. If z_1 = 0 (q != 0) then z = 0, so p_1 = p_2 = 0, h = e_3, and again H_3j = K_3j = 0. Plane 3 decouples.
- only a_1 = 0: if q p_1 = 0 then H_13 = 0, row 1 gives H_12 = 0, K_1j = 0: plane 1 decouples. Otherwise H_13 = q p_1 conj(p_3)/c_1^2, and row 1 gives H_12 a_2 = q p_1 z_2/c_1^2 (z_3 = -z_2). (Sym) for (1,2) times a_2 gives q p_1 z_2 g_2 (c_2^2-c_1^2)/c_1^2 = 0. So z_2 = z_3 = 0, p_2 = p_3 = 0, h = e_1; then H_13 = 0, H_12 = 0, K_1j = 0: plane 1 decouples.
- only a_2 = 0: row 2 gives H_21 a_1 = q p_2 z_1/c_2^2. If q p_2 = 0, H_2j = K_2j = 0. Otherwise (Sym) for (2,1) times a_1 gives -q p_2 z_1 g_1 (c_2^2-c_1^2)/c_2^2 = 0, so h = e_2 and H_2j = K_2j = 0. Plane 2 decouples.

In each, T entries vanish because M_ij = 0 and H_ij = 0.

**15D: right angle c_1 = 0.** Now p_1 = 0, row 1 of T = CB is zero, f_1 = f_3 = 0. (Sym) gives H_12 = -2 a_1 conj(a_2) g_2 and H_23 = -2 a_2 conj(a_3) g_2 + q p_2 conj(p_3)/c_2^2. Then Te_1 = c_3 H_31 e_3, and columns 1 and 3 of the identity give

    H_31 N e_3 = 0,      c_3 (H_33 - q|h_3|^2) N e_3 = q conj(p_3) h_1 N e_1.            (Z2)

(Read q = 0 as: the right side is zero and the left is c_3 H_33 N e_3.)

**Fact (Z).** q h_1 h_3 != 0 is impossible, whether or not N e_3 = 0. Pairing (Z2) with h\* (h\*N = h\*) gives H_33 = q(|h_1|^2+|h_3|^2); then (Z2) says N(conj(h_1) e_3 - conj(h_3) e_1) = 0, a nonzero vector; (f) gives h = e_2, contradicting h_1 != 0. (Valid in every branch.)

*N e_3 = 0.* If q != 0, h = e_2 by (f), a_2 = 0 by (a), so H_12 = 0, H_23 = 0 (p_3 = 0), K_2j = 0, M_2j = 0: plane 2 decouples. If q = 0 and a_2 = 0: H_12 = H_23 = 0, plane 2 decouples. If q = 0 and a_2 != 0: row 2 gives H_22 = -r + 2 g_2 (1 - alpha_2), so B_22 = g_2 - r. Column 2 reads N C B e_2 = c_2 g_2 e_2, and N e_3 = 0 leaves (g_2 - r) N e_2 = g_2 e_2. So N_22 = g_2/(g_2 - r). But v_33 = 1/2 and tr v = 1 give v_22 <= 1/2, so N_22 is in [0,1], forcing r <= 0. Contradiction.

*N e_3 != 0, so H_31 = 0.*
- All a_i != 0. Row 1: H_11 = -r + 2 alpha_2 g_2. Since z_1 = 0, (a) gives z_3 = -z_2 (q != 0), and rows 2, 3 give H_22 = -r + 2 g_2 (1-alpha_2) + q pi_2/c_2^2 and H_33 = -r + 2 alpha_2 g_2 + q pi_3/c_2^2. Then (g) gives

      -r + 2 alpha_2 g_2 + q (pi_2+pi_3)/c_2^2 - q = 2 g_1.                                (V)

  - q = 0: H_33 = 2 g_1 != 0, so N e_3 = 0 by (Z2). Contradiction.
  - q != 0, p_3 != 0: pairing (Z2) with h\* gives H_33 = q(1 - |h_2|^2) = q - q pi_2/c_2^2. Put H_33 into (V): 0 = 2 g_1. Contradiction.
  - q != 0, p_3 = 0: z_3 = 0 so z_2 = 0, p_2 = 0, h = e_1. (Z2) gives H_33 = 0, and (V) gives -q = 2 g_1, so q < 0: the middle pattern. Then r = 2 alpha_2 g_2 and H is tridiagonal with H_11 = H_33 = 0, H_22 = 2 g_2 (1 - 2 alpha_2), H_12, H_23 as above; its eigenvalues are 2 g_2 (1-alpha_2) > 0 > -r. So -r is the **lowest** eigenvalue of H, but in (+-+) it is the simple second one. Contradiction.
- a_1 = 0: H_12 = H_13 = 0, M_1j = 0. If q = 0, or h_1 = 0, or h = e_1: K_1j = 0, plane 1 decouples. Otherwise h_1 != 0 and h is not e_1; by (Z) h_3 = 0, so h_2 != 0, and (a) gives a_2 = 0, a = e_3. Then H_3j = 0, K_3j = 0, M_3j = 0: plane 3 decouples.
- a_2 = 0, a_1 a_3 != 0: (a) with z_1 = z_2 = 0 gives q p_3 = 0, so H_23 = 0; H_31 = 0; K_3j = 0. T_32 = c_3 H_32 = 0 (g_3 = 0), T_31 = c_3 H_31 = 0, T_13 = c_1(...) = 0, T_23 = 0 (M_23 = 0). Plane 3 decouples (M_13 itself need not vanish).
- a_3 = 0, a_1 a_2 != 0: (a) with z_1 = z_3 = 0 gives q p_2 = 0. Row 3 gives H_32 a_2 = 0, H_32 = 0. If q h_1 h_3 = 0 then K_3j = 0 and plane 3 decouples; otherwise (Z).
- a = e_1: H_1j = 0, M diagonal. If q h_1 h_2 = q h_1 h_3 = 0, plane 1 decouples. Otherwise by (Z) h_3 = 0, and H_23 = 0 (a_2 = 0, p_3 = 0), H_31 = 0, K_3j = 0: plane 3 decouples.

These patterns are all the nonempty zero sets of a. Step 15 is complete. QED

### 3.11 Odd value tied on both sides, middle pattern (step 16a)

Normalise to (+-+). The order lambda_1(H) > lambda_1(K) >= lambda_2(K) > lambda_2(H) >= lambda_3(H) > lambda_3(K) shows H can tie only positions {2,3} and K only {1,2}. Shift so lambda_2(K) = 0:

    H = -r I + P ff*,   K = -Q hh*,   |f| = |h| = 1,   r > 0, P > r, Q > r,
    M = I - 2u,  Mf = f,  tr M = 1;     N = I - 2v,  Nh = h,  tr N = 1,

u, v densities on the orthogonal complements of f, h. The value equation is P + Q - r = 2S.

**Mirror.** (X, Y, A) -> (Y, X, -A - rI) preserves the pattern, C, G and (E), and exchanges (f,P,M) with (h,Q,N).

Let phi_i = |f_i|^2, psi_i = |h_i|^2, w_i = conj(h_i) f_i, E_i = P phi_i + Q psi_i >= 0; sum E_i = P + Q = 2S + r.

**(I).** h\*Tf from the first equation is (P-r) h\*Cf - h\*GCf; from the second, -Q h\*Cf + h\*GCf. So h\*(S - G)Cf = 0:

    g_2 c_1 w_1 + g_1 c_2 w_2 + S c_3 w_3 = 0.

**Relation.** M has eigenvalues 1, m, -m, so it is singular only if M = ff\*; then (E) on u orthogonal to f gives CGu = 0, but CG has rank 2 when c_1 > 0. Same for N. When M, N are invertible let U = M^-1, V = N^-1 (Hermitian, Uf = f, Vh = h, tr U = tr V = 1). Then T = C(H - GU) = (K + VG)C, so

    c_i g_i U_ij + c_j g_j V_ij = P c_i f_i conj(f_j) + Q c_j h_i conj(h_j) - r c_i delta_ij.        (5)

**Case 1: c_1 > 0, f_3 h_3 != 0.** Diagonal: g_i (U_ii + V_ii) = E_i - r. So E_3 = r, and E_1 + E_2 = 2S. Entries (i,3) and (3,i), i = 1,2:

    U_i3 = [P f_i conj(f_3) + Q (c_3/c_i) h_i conj(h_3)]/g_i,     V_i3 = [Q h_i conj(h_3) + P (c_3/c_i) f_i conj(f_3)]/g_i.

Row 3 of Uf = f and of Vh = h, with s = w_1/(c_1 g_1) + w_2/(c_2 g_2):

    U_33 = 1 - sum_(j=1,2) P phi_j/g_j - c_3 Q (h_3/f_3) s,    V_33 = 1 - sum_(j=1,2) Q psi_j/g_j - c_3 P (f_3/h_3) conj(s).

U_33 is real, so conj(w_3) s is real. Insert in tr U + tr V = 2; the E_j cancel, leaving c_3 conj(w_3) s (Q/phi_3 + P/psi_3) = -r (1/g_1 + 1/g_2). The bracket is E_3/|w_3|^2 = r/|w_3|^2. So s = -S w_3/(g_1 g_2 c_3):

    g_2 w_1/c_1 + g_1 w_2/c_2 + S w_3/c_3 = 0.                                           (II)

With k_1 = g_2 w_1/c_1, k_2 = g_1 w_2/c_2, k_3 = S w_3/c_3 and C_i = c_i^2, (II) and (I) say sum k_i = 0 and sum C_i k_i = 0. Put d_1 = C_2 - C_1 > 0, d_2 = C_3 - C_2 > 0. Then (k_1,k_2,k_3) = t(-d_2, d_1+d_2, -d_1), t != 0 since w_3 != 0. So every w_i != 0, all ratios w_i/w_j are real, w_1/w_2 < 0, and every phi_i, psi_i, E_i > 0.

Let e = g_1 - g_2 > 0 and Th = C_1 g_1^2 - C_2 g_2^2.
- Th = 0: c_1 g_1 = c_2 g_2. Entry (1,2) of (5) and the conjugate of entry (2,1) have equal left sides; subtracting, (c_2 - c_1)(P f_1 conj(f_2) - Q h_1 conj(h_2)) = 0. So w_1 conj(w_2) = (Q/P)|h_1 h_2|^2 > 0, contradicting w_1/w_2 < 0.
- Th != 0: the same two equations give

      U_12 = P rho f_1 conj(f_2) + Q om h_1 conj(h_2),   V_12 = Q rho h_1 conj(h_2) + P om f_1 conj(f_2),
      rho = (C_1 g_1 - C_2 g_2)/Th,    om = c_1 c_2 e/Th.

  Divide row 1 of Uf = f by f_1 and row 1 of Vh = h by h_1 and add; because w_j/w_1 is real the terms combine into E_j:
  U_11 + V_11 = 2 - rho E_2 - E_3/g_1 - (om w_2/w_1 + c_3 w_3/(c_1 g_1 w_1)) E_1. Set equal to (E_1 - r)/g_1 and use E_3 = r. Row 2 likewise. Result:

      k_1' E_1 + rho E_2 = 2,      rho E_1 + k_2' E_2 = 2,
      k_1' = 1/g_1 + c_3 w_3/(c_1 g_1 w_1) + om w_2/w_1,     k_2' = 1/g_2 + c_3 w_3/(c_2 g_2 w_2) + om w_1/w_2.

  Using the ratios from t, and 1/g_1 - rho = C_2 g_2 e/(g_1 Th), 1/g_2 - rho = C_1 g_1 e/(g_2 Th):

      k_1' - rho = [g_2 d_1/(g_1 d_2)] j0,     k_2' - rho = -[g_1 d_1/(g_2 (d_1+d_2))] (C_1/C_2) j0,     j0 = C_3/(S C_1) - C_2 e/Th.

  Subtracting the two equations, (k_1' - rho) E_1 = (k_2' - rho) E_2 with E_1, E_2 > 0 and opposite-signed coefficients, so j0 = 0, k_1' = k_2' = rho, and rho (E_1+E_2) = 2, rho S = 1. But S(C_1 g_1 - C_2 g_2) - Th = g_1 g_2 (C_1 - C_2) != 0. Contradiction.

**Case 2: c_1 > 0, f_3 h_3 = 0.** E_3 = r > 0 still, so by the mirror take f_3 = 0, h_3 != 0. Row 3 of Uf = f gives Q c_3 h_3 s = 0, so g_2 w_1/c_1 + g_1 w_2/c_2 = 0; (I) gives g_2 c_1 w_1 + g_1 c_2 w_2 = 0. As c_1 != c_2, w_1 = w_2 = 0, so f, h have disjoint supports.
- f_1 f_2 != 0: h = e_3 (up to phase). H_3j = K_3j = 0, T_j3 = 0 from T = (K + VG)C, T_3j = 0 from T = C(H - GU) (g_3 = 0). Plane 3 decouples.
- f = e_i (i = 1 or 2, up to phase): h_i = 0, so H_ij = K_ij = 0; Ue_i = e_i gives U_ij = U_ji = 0, so T_ij = T_ji = 0. Plane i decouples.

**Case 3: c_1 = 0.**
(a) M, N invertible: (5) holds, and row 1 and column 1 of T vanish. Entries (3,1), (1,3), (3,3) of (5) give f_3 conj(f_1) = 0, h_1 conj(h_3) = 0, E_3 = r > 0.
- f_3 h_3 != 0: f_1 = h_1 = 0, plane 1 decouples.
- f_3 = 0, h_3 != 0 (or the mirror): h_1 = 0 and (I) gives w_2 = 0. If f_2 = 0 then f = e_1 and plane 1 decouples. If h_2 = 0 then h = e_3, and plane 3 decouples as in case 2.

(b) M singular (nothing assumed on N): M = ff\*, so CG = diag(0, c_2 g_2, 0) vanishes on the complement of f: f = e_2 (up to phase). (I) gives h_2 = 0. Te_2 = c_2 (P - r - g_2) e_2. Column 2 of NT = (NK+G)C, with Ke_2 = 0: (P - r - g_2) N e_2 = g_2 e_2 != 0, so N e_2 = n e_2 with n != 0 real. Row 2 of the same equation: n e_2\*T = c_2 g_2 e_2\*. So T_2j = T_j2 = 0 (j != 2), H_2j = K_2j = 0. Plane 2 decouples.

(c) N singular: the mirror of (b). QED

### 3.12 Middle pattern, both simple, theta_1 = pi/2 (step 16b)

c_1 = 0 < c_2 < c_3 <= 1. Signs (+-+). l = lambda_2(H), l' = lambda_2(K), de = l' - l > 0. M = I - 2aa\*, N = I - 2bb\*.

**(Ord)** H has exactly one eigenvalue above l and one below; the same for K and l'.

Notation: alpha_i = |a_i|^2, beta_i = |b_i|^2, tau_i = alpha_i + beta_i (sum 2), Dc = c_3^2 - c_2^2, kap = g_2 c_2^2/Dc, eta = g_2 c_2 c_3/Dc, kap' = g_2 c_3^2/Dc. So 0 < kap < eta < kap', kap kap' = eta^2, kap' = kap + g_2.

**Entries, from (3).** Row 1 and column 1 of T vanish. So H_13 = K_13 = 0, H_12 = g_2 M_12 = -2 g_2 a_1 conj(a_2), K_12 = -g_2 N_12 = 2 g_2 b_1 conj(b_2). Entry (3,3): H_33 = K_33. Entry (2,2): H_22 - K_22 = 2 g_2 (1 - tau_2). Entries (2,3), (3,2) (determinant c_3^2 - c_2^2):

    H_23 = 2 kap a_2 conj(a_3) - 2 eta b_2 conj(b_3),      K_23 = 2 eta a_2 conj(a_3) - 2 kap b_2 conj(b_3).     (6)

The value equation tr H - tr K + 2 de = 2S gives

    H_11 - K_11 = 2 g_1 + 2 g_2 tau_2 - 2 de.                                              (7)

(D1) If a_1 conj(a_2) = 0 = b_1 conj(b_2), plane 1 decouples. (D3) If a_2 conj(a_3) = 0 = b_2 conj(b_3), plane 3 decouples: H_23 = K_23 = 0, and T_23 = T_32 = 0 since M_23 = 0 and g_3 = 0.

**Signature lemma.** Let Kt be Hermitian 3 x 3 with Kt_13 = 0, Kt x = t x, all x_i != 0, and W12 = conj(x_1) Kt_12 x_2, W23 = conj(x_2) Kt_23 x_3 real. Then with y_i = x_i ph_i,

    y*(Kt - t) y = -W12 |ph_1 - ph_2|^2 - W23 |ph_2 - ph_3|^2.

*Proof.* The matrix Z_ij = conj(x_i)(Kt - t)_ij x_j is Hermitian with zero row sums, off-diagonal entries W12, W23, 0: a weighted path Laplacian with weights -W12, -W23. QED. Since ph -> y is invertible and (ph_1 - ph_2, ph_2 - ph_3) are free coordinates, the numbers of eigenvalues of Kt above and below t are the numbers of positive and negative values among -W12, -W23. The 2 x 2 version is the same with one weight.

**Case A: a_2 a_3 != 0 and b_2 b_3 != 0.** Put w = a_2 conj(a_3) conj(b_2) b_3, so |w|^2 = alpha_2 alpha_3 beta_2 beta_3 != 0. Row 3 of Ha = la and of Kb = l'b:

    H_33 = l - 2 kap alpha_2 + 2 eta w/alpha_3,       K_33 = l' + 2 kap beta_2 - 2 eta conj(w)/beta_3.

The first shows w is real. As H_33 = K_33,

    de + 2 kap tau_2 = 2 eta w (1/alpha_3 + 1/beta_3),                                     (8)

so **w > 0**. Row 2:

    H_22 = l + 2 g_2 alpha_1 - 2 kap alpha_3 + 2 eta w/alpha_2,     K_22 = l' - 2 g_2 beta_1 + 2 kap beta_3 - 2 eta w/beta_2.

In H_22 - K_22 = 2 g_2 (1 - tau_2), with alpha_1 + beta_1 = 2 - tau_2 - tau_3:

    2 eta w (1/alpha_2 + 1/beta_2) = de - 2 g_2 + 2 kap' tau_3.                            (9)

Weights of H at (l,a): W12 = -2 g_2 alpha_1 alpha_2, W23 = 2 (kap alpha_2 alpha_3 - eta w). Of K at (l',b): W12 = 2 g_2 beta_1 beta_2, W23 = 2 (eta w - kap beta_2 beta_3). Consider

    (P) eta w < kap alpha_2 alpha_3,        (R) eta w < kap beta_2 beta_3.

Both together give eta^2 w^2 < kap^2 alpha_2 alpha_3 beta_2 beta_3 = kap^2 w^2, false since eta > kap.

- **a_1 b_1 != 0.** For H, -W12 > 0: one eigenvalue above l, so by (Ord) -W23 < 0: (P). For K, -W12 < 0: one below l', so -W23 > 0: (R). Contradiction.
- **Exactly one of a_1, b_1 zero.** Multiply (8)/2 by (9)/2; with D2 = de/2 and w^2 = alpha_2 alpha_3 beta_2 beta_3,

      eta^2 tau_2 tau_3 = (D2 + kap tau_2)(D2 - g_2 + kap' tau_3),
      that is  0 = D2 (D2 - g_2) + D2 kap' tau_3 + kap tau_2 (D2 - g_2).

  If D2 >= g_2 the right side is positive. So D2 < g_2 < g_1.
  - a_1 = 0: H_12 = H_13 = 0. Row 1 of Kb = l'b gives K_11 = l' - 2 g_2 beta_2, and (7) gives H_11 - l = 2(g_1 - D2 + g_2 alpha_2) > 0. So H_11 is the eigenvalue above l, and the other eigenvalue of the (2,3) block is below l: (P). K gives (R) as above. Contradiction.
  - b_1 = 0: K_12 = K_13 = 0. Row 1 of Ha = la gives H_11 = l + 2 g_2 alpha_2, and (7) gives K_11 - l' = 2(D2 - g_1 - g_2 beta_2) < 0. So the (2,3) block of K has its other eigenvalue above l': (R). H gives (P) as above. Contradiction.
- **a_1 = b_1 = 0.** Plane 1 decouples by (D1).

**Case B: a_2 a_3 = 0 or b_2 b_3 = 0.** Both: plane 3 decouples by (D3).
- a_2 a_3 = 0, b_2 b_3 != 0. H_23 = -2 eta b_2 conj(b_3) != 0. If a_2 = 0, row 2 of Ha = la gives a_3 = 0; if a_3 = 0, row 3 gives a_2 = 0. So a = e_1, H_12 = 0. If b_1 = 0, (D1). If b_1 != 0, rows 3 and 2 of Kb = l'b give K_33 = l' + 2 kap beta_2 and K_22 = l' - 2 g_2 beta_1 + 2 kap beta_3, so H_33 = K_33 and H_22 = K_22 + 2 g_2 (1 - beta_2) = l' + 2 kap' beta_3. The (2,3) block of H is l' I + 2 [[kap' beta_3, -eta b_2 conj(b_3)], [-eta b_3 conj(b_2), kap beta_2]], whose bracket has determinant 0 and positive trace. So H has eigenvalues l = H_11, l', l' + 2(kap' beta_3 + kap beta_2): two above l, contradicting (Ord).
- b_2 b_3 = 0, a_2 a_3 != 0. Likewise b = e_1. If a_1 = 0, (D1). Otherwise K_11 = l', H_33 = l - 2 kap alpha_2 = K_33, H_22 = l + 2 g_2 alpha_1 - 2 kap alpha_3, K_22 = H_22 - 2 g_2 (1 - alpha_2) = l - 2 kap' alpha_3, K_23 = 2 eta a_2 conj(a_3). So K has eigenvalues l', l and l - 2(kap' alpha_3 + kap alpha_2): two below l', contradicting (Ord). QED

### 3.13 Conclusion

Under the assumption L\* > 1 the extremiser of 3.4 has the properties of 3.6, carries multipliers as in 3.7, and falls in one of the rows of 2.2, each of which is contradictory. So L\* <= 1, which is the m = 3 inequality; with step 5 (m = 1, 2) this gives (KA) for k = 3. QED

Section 4 says what checking this argument has and has not had.

---

## 4. Status and use of AI

- **AI assistance.** The argument and this text were produced by Claude, an AI model made by Anthropic. A reader should treat it as machine-written mathematics that needs expert checking.
- **What was checked.** An AI reviewer from a different model family (Gemini) re-derived the source argument from which this note was written, on paper, and found no mathematical gap. It asked for five clarifications of wording and made one remark about the real case.
- **What was not checked independently.** This write-up includes those clarifications. The new wording and the citations have had only a targeted check by the authors' own model family (Claude), which is not independent.
- **Not done.** No human expert has read the proof. There is no formal (Lean) verification. The textbook facts (T1)-(T8) are cited from memory, without page references.
- **Novelty.** Unknown.

---

## References

Publication details of the journal articles were checked against Crossref records, and those of [F] against Zenodo and the Hexagon PDF, on 25 December 2026. The texts of [W] and [HR] have not been read. Theorem numbers for the textbook facts in 3.0 have not been confirmed.

- **[AKPP08]** M. E. Argentati, A. V. Knyazev, C. C. Paige, I. Panayotov, "Bounds on changes in Ritz values for a perturbed invariant subspace of a Hermitian matrix", SIAM J. Matrix Anal. Appl. 30(2) (2008), 548-559. arXiv math/0610498.
- **[F]** Y. Fang, "Sharp spectral-spread bounds for changes in Ritz values", preprint, 27 November 2026. hexagon:2612.00737v1, Zenodo 10.5281/zenodo.24591352. (The arXiv paper numbered 2612.00737 is unrelated.)
- **[HR]** U. Helmke, J. Rosenthal, "Eigenvalue inequalities and Schubert calculus", Math. Nachr. 171 (1995), 207-225. DOI 10.1002/mana.19951710113.
- **[KA06]** A. V. Knyazev, M. E. Argentati, "Majorization for changes in angles between subspaces, Ritz values, and graph Laplacian spectra", SIAM J. Matrix Anal. Appl. 29(1) (2006), 15-32. DOI 10.1137/060649070, arXiv math/0508591.
- **[KA10]** A. V. Knyazev, M. E. Argentati, "Rayleigh-Ritz majorization error bounds with applications to FEM", SIAM J. Matrix Anal. Appl. 31(3) (2010), 1521-1537. DOI 10.1137/08072574X, arXiv math/0701784.
- **[MSZ20]** P. Massey, D. Stojanoff, S. Zarate, "Majorization bounds for Ritz values of self-adjoint matrices", SIAM J. Matrix Anal. Appl. 41(2) (2020), 554-572. arXiv 1905.06998.
- **[MSZ21]** P. Massey, D. Stojanoff, S. Zarate, "Absolute variation of Ritz values, principal angles and spectral spread", SIAM J. Matrix Anal. Appl. 42(4) (2021), 1506-1527. arXiv 2012.09018.
- **[W]** H. Wielandt, "An extremum property of sums of eigenvalues", Proc. Amer. Math. Soc. 6 (1955), 106-110. DOI 10.1090/S0002-9939-1955-0067842-9.
- **[Z]** P. Zhu, "Angles between subspaces and the Rayleigh-Ritz method", Ph.D. thesis, University of Colorado Denver, 2012. [Archived thesis](https://web.archive.org/web/20200321151834/http://math.ucdenver.edu/theses/Zhu_PhdThesis.pdf), Chapters 6–7, pp. 122, 124 and 128.
