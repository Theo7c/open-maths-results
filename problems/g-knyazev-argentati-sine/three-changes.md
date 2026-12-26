# Changes in Ritz values and sines of principal angles: three selected changes with alternating signs, for every k (partial result)

*Work in progress, 26 December 2026. **Partial result.** AI-written and **paper-reviewed by AI, not Lean-verified.** Not read by a human expert, novelty not established. See section 10 and the [provenance](THREE-CHANGES-PROVENANCE.md). Left to Solve catalogue ID: `g-knyazev-argentati-sine`; that entry asks for the full conjecture, which this note does not prove.*

**Summary.** Knyazev and Argentati conjectured that the changes in Ritz values between two subspaces of equal dimension k are weakly majorised by the products of the spectral spreads of the operator with the sines of the principal angles. This note proves the sine bound for every selection of three changes with alternating signs, (+,-,+) or (-,+,-), for every k. Together with an earlier note in the same repository on selections whose signs change at most once ([note](one-sign-change.md); AI-reviewed, Lean-verified only for full sums, not peer reviewed), and using the k = 3 case as an input, this gives the conjectured inequality for m <= 3 and every k. **The conjecture is not solved:** for general pairs of subspaces, this note and the earlier one leave open selections of m >= 4 changes with two or more sign changes. Some special cases are already known, for example when one subspace is invariant [2, 4] or when at most one principal angle is nonzero (from [1], Theorem 4.2).

## 1. Statement

**Conventions.** All matrices are complex and `*` is the conjugate transpose. Eigenvalues of a Hermitian B are listed in decreasing order with multiplicity, lambda_1(B) >= lambda_2(B) >= ... . Let d >= k >= 1. Let A be a Hermitian d x d matrix with eigenvalues a_1 >= ... >= a_d, and let X, Y be d x k matrices with orthonormal columns. Put

    H = X*AX,   K = Y*AY,   h_r = lambda_r(H),   kap_r = lambda_r(K),   Delta_r = h_r - kap_r     (r = 1..k).

Let 0 <= c_1 <= ... <= c_k <= 1 be the singular values of X\*Y, that is, the cosines of the principal angles between ran X and ran Y, and let sigma_r = sqrt(1 - c_r^2), so sigma_1 >= ... >= sigma_k are the sines of these angles. The *spectral spread* of A is

    s_j = a_j - a_(d+1-j)  for 1 <= j <= d/2,      s_j = 0  for j > d/2.

**Conjecture (Knyazev and Argentati; [2], Conjecture 2.1, inequality (2.3), here with the spread of A).** For all such data and every m with 1 <= m <= k, the sum of the m largest of |Delta_1|, ..., |Delta_k| is at most s_1 sigma_1 + ... + s_m sigma_m.

In [2] the spread is that of the compression of A to ran X + ran Y. Section 1 of the one-sign-change note (see below) explains why that form and the form above, taken over all data, are equivalent; the same remark applies to the results here.

**Theorem.** Let k >= 3 and 1 <= i < j < l <= k, and put R_3 = s_1 sigma_1 + s_2 sigma_2 + s_3 sigma_3. Then for all d, A, X, Y as above

    Delta_i - Delta_j + Delta_l <= R_3      and      -Delta_i + Delta_j - Delta_l <= R_3.

Ties, right angles, zero angles and equal angles are allowed.

**Corollary.** For every k and every m <= min(k, 3), the sum of the m largest |Delta_r| is at most s_1 sigma_1 + ... + s_m sigma_m.

**What stays open.** For general pairs of subspaces, the inequality for m >= 4 (so k >= 4) when the selected nonzero changes have two or more sign changes in index order. Some special cases are already known (see the Summary and section 10). Nothing below treats any such case.

### 1.1 The two inputs

Both are AI-assisted results posted in the same public repository; neither is peer reviewed, and neither is re-proved here.

- **[K3]** `problems/g-knyazev-argentati-sine/proof.md`: the conjectured inequality for k = 3, for every d >= 3, every Hermitian A, all pairs X, Y and every m <= 3, over the complex numbers. What is used: for two 3-dimensional subspaces, lambda-differences satisfy Delta_1 - Delta_2 + Delta_3 <= s_1 gam_1 + s_2 gam_2 + s_3 gam_3, where gam_1 >= gam_2 >= gam_3 are the sines of their principal angles. (This follows from the case m = 3, since the left side is at most the sum of the three |Delta_r|.) The repository's README for this problem reports a Lean verification of the k = 3 specialization, in `problems/g-knyazev-argentati-sine/lean/`.
- **[WP]** `problems/g-knyazev-argentati-sine/one-sign-change.md`, Theorem 1: if S_+ and S_- are disjoint subsets of {1..k}, one lying entirely before the other (one or both may be empty), and m = |S_+| + |S_-|, then the sum of Delta_r over S_+ minus the sum of Delta_r over S_- is at most s_1 sigma_1 + ... + s_m sigma_m. It is paper-reviewed by AI; only its full-sum case m = k is Lean-verified. It is used **only for the Corollary**.

The Theorem depends on [K3] and not on [WP].

### 1.2 Standard facts used without proof

Courant-Fischer and Cauchy interlacing; von Neumann's trace inequality tr BE <= sum_r lambda_r(B) lambda_r(E) for Hermitian B, E, with its consequence for majorisation; strict separation of disjoint compact convex sets [5]; and for complex vector bundles over a compact complex manifold: the Whitney product formula ([6], (14.7); [7], (20.10.3)), the cohomology of a projective bundle ([7], (20.7)), the identity of the top Chern class with the Euler class ([6], section 14; [7], (20.10.6)), and its vanishing when there is a continuous section without zeros ([6], Property 9.7).

## 2. Reductions and the target

**Real case and exchange.** Real symmetric A with real X, Y is a special case. Exchanging X and Y changes the sign of every Delta_r and leaves every s_r and sigma_r unchanged. So it is enough to prove the pattern (+,-,+).

**Padding: we may assume d >= 2k.** If d < 2k, let mu = a_((d+1)/2) for odd d, and let mu be any number in [a_(d/2+1), a_(d/2)] for even d. Replace A by the direct sum of A and mu I of size 2k-d, and add 2k-d zero rows to X and Y. Then H, K and X\*Y do not change. The ordered eigenvalues of the new matrix are those of A with 2k-d further copies of mu in the middle. So the spreads with j <= d/2 do not change, and those with d/2 < j <= k are 0, as in the convention.

**Angles: we may assume 0 < c_1 <= ... <= c_k < 1.** By the singular value decomposition replace X, Y by XU_1, YU_2 with unitary U_1, U_2 so that X\*Y = diag(c_r). This changes no h_r or kap_r. The columns satisfy y_r = c_r x_r + sigma_r w_r, where x_r are the columns of X and the w_r with sigma_r > 0 are orthonormal and orthogonal to ran X. As d - k >= k, the remaining w_r can be chosen so that w_1..w_k are orthonormal and orthogonal to ran X. (If p of the angles are zero, then dim(ran X + ran Y) = 2k - p <= d - p, which leaves room for p further vectors.) Put c_r(eps) = (1-eps)c_r + eps/2, sigma_r(eps) = sqrt(1 - c_r(eps)^2) and y_r(eps) = c_r(eps) x_r + sigma_r(eps) w_r. For 0 < eps <= 1 the columns y_r(eps) are orthonormal, the cosines are ordered and lie in (0,1), and as eps -> 0 both sides of the inequality converge. Repeated cosines are allowed throughout: nothing below divides by a difference c_r - c_s.

**Coordinates.** From now on d >= 2k and C := X\*Y = diag(c_r) with 0 < c_1 <= ... <= c_k < 1. Then C is invertible and sigma_1 = sqrt(1 - c_1^2) < 1. A subspace V of C^k gives the subspace XV of ran X, and a subspace W of C^k gives the subspace YW of ran Y. Let f_1..f_k be orthonormal eigenvectors of H for h_1..h_k, and e_1..e_k orthonormal eigenvectors of K for kap_1..kap_k. Let H_(<=r) and H_(>=r) be the spans of the f's with those indices, and K_(<=r), K_(>=r) the same for the e's.

**Majorisation vector.** For numbers v_1 >= v_2 >= v_3 >= 0 write v^ for the vector (v_1, v_2, v_3, 0, ..., 0, -v_3, -v_2, -v_1) of length d >= 6. A Hermitian D is *majorised by v^* if its decreasing eigenvalue vector is majorised by v^ (partial sums no larger, totals equal). Then for every Hermitian A' with spreads s_r(A') we have tr A'D <= s_1(A') v_1 + s_2(A') v_2 + s_3(A') v_3, and the maximum of the left side over such D equals the right side.

**Target (T).** Let t_0 = 0 and, for 1 <= r <= k, let t_r = 0 if r < i, 1 if i <= r < j, 0 if j <= r < l, and 1 if r >= l. For Hermitian M on C^k let S_r(M) be the sum of its first r diagonal entries in the basis (f); for Hermitian N let S_r(N) be the same in the basis (e). Suppose that D = XMX\* - YNY\* is majorised by (sigma_1, sigma_2, sigma_3)^, that

    S_r(M) >= t_r,     S_r(N) <= t_r     for all r,          S_k(M) = S_k(N) = 1.                  (T)

Then Delta_i - Delta_j + Delta_l <= R_3. So it suffices to find such M, N.

*Proof.* The differences t_r - t_(r-1) are +1 at r = i, -1 at r = j, +1 at r = l and 0 elsewhere. As S_k(M) = t_k = 1, summation by parts gives

    tr HM - (h_i - h_j + h_l) = sum_(r=1)^(k-1) (h_r - h_(r+1)) (S_r(M) - t_r) >= 0,
    tr KN - (kap_i - kap_j + kap_l) = sum_(r=1)^(k-1) (kap_r - kap_(r+1)) (S_r(N) - t_r) <= 0.

Subtracting, Delta_i - Delta_j + Delta_l <= tr HM - tr KN = tr AD <= R_3. QED

## 3. The easy case

Suppose there are unit vectors x in H_(<=i) and y in K_(>=l) with |x\*Cy| >= c_1. Put D_0 = Xxx\*X\* - Yyy\*Y\*. It is Hermitian of rank at most 2, with trace 0 and tr D_0^2 = 2(1 - |x\*Cy|^2). So its nonzero eigenvalues are ±sqrt(1 - |x\*Cy|^2), of modulus at most sqrt(1 - c_1^2) = sigma_1. Since x\*Hx >= h_i and y\*Ky <= kap_l,

    h_i - kap_l <= x*Hx - y*Ky = tr AD_0 <= s_1 sigma_1 <= R_3.

Also Delta_i - Delta_j + Delta_l = (h_i - kap_l) - (h_j - h_l) - (kap_i - kap_j) <= h_i - kap_l, because h_j >= h_l and kap_i >= kap_j. So the Theorem holds in this case. **From now on assume**

    |x*Cy| < c_1   for all unit x in H_(<=i) and y in K_(>=l).                                     (Far)

Under (Far), Cx is never a multiple of y: if Cx = al y then |al| = |Cx| >= c_1 and |x\*Cy| = |(Cx)\*y| = |al| >= c_1. So x and C^-1 y are linearly independent.

## 4. Two lemmas

Let x, y be unit vectors as in (Far), and let V be a 3-dimensional subspace of C^k containing x and C^-1 y. Then CV contains y and Cx. Put F = V ⊖ x and G = CV ⊖ y (orthogonal complements; both are planes). Below M' is regarded as an operator on C^k vanishing on the orthogonal complement of F, and N' likewise for G.

Let gam_1 >= gam_2 >= gam_3 be the sines of the principal angles between XV and YCV.

**Interlacing: gam_r <= sigma_r.** The orthogonal projection of XV onto ran Y is YY\*XV = YCV, of dimension 3. Let U_1, U_2 be k x 3 matrices with orthonormal columns spanning V and CV. As the columns of CU_1 lie in CV, U_2U_2\*CU_1 = CU_1, so

    (U_1* C U_2)(U_1* C U_2)* = U_1* C^2 U_1.

Hence the squared cosines of the principal angles between XV and YCV are the eigenvalues of the compression of C^2 = diag(c_r^2) to V. By Cauchy interlacing the r-th smallest of them is at least c_r^2. So gam_r <= sigma_r for r = 1, 2, 3.

**Lemma 1.** There are traceless Hermitian contractions M' on F and N' on G such that, for M = xx\* + M' and N = yy\* + N', the matrix D = XMX\* - YNY\* is majorised by (gam_1, gam_2, gam_3)^, and hence by (sigma_1, sigma_2, sigma_3)^.

*Proof.* The second claim follows from gam_r <= sigma_r, since the partial sums of v^ do not decrease when v_1, v_2, v_3 increase. For the first, note that M' is a traceless Hermitian contraction on the plane F if and only if U = (proj(F) - M')/2 is a density matrix on F (positive semidefinite, trace 1); then M = 1_V - 2U. Similarly N = 1_(CV) - 2W with a density matrix W on G. The set of all

    D = X(1_V - 2U)X* - Y(1_(CV) - 2W)Y*

and the set of Hermitian d x d matrices majorised by (gam_1, gam_2, gam_3)^ are nonempty, compact and convex. Suppose they are disjoint. By strict separation there is a Hermitian A_1 with tr A_1D > sum_(r<=3) s_r(A_1) gam_r for all density matrices U, W.

Let H_1 be the compression of A_1 to the 3-space XV, and K_1 that to YCV. The span of the top two eigenvectors of H_1 meets the plane XF in dimension at least 2 + 2 - 3 = 1. So there is a unit u_0 in F with Xu_0 in that intersection, and Xu_0 has H_1-value at least lambda_2(H_1). Taking U = u_0u_0\*,

    tr H_1 (1 - 2U) <= lambda_1(H_1) - lambda_2(H_1) + lambda_3(H_1).

In the same way, using the bottom two eigenvectors of K_1, there is a unit w_0 in G such that Yw_0 has K_1-value at most lambda_2(K_1), and with W = w_0w_0\*,

    tr K_1 (1 - 2W) >= lambda_1(K_1) - lambda_2(K_1) + lambda_3(K_1).

(Here the operators 1 - 2U and 1 - 2W are transported to XV and YCV.) Since tr A_1D is the difference of the two traces on the left, with Delta_r = lambda_r(H_1) - lambda_r(K_1) we get

    Delta_1 - Delta_2 + Delta_3 >= tr A_1 D > sum_(r<=3) s_r(A_1) gam_r.

This contradicts [K3] applied to A_1 and the two 3-dimensional subspaces XV, YCV. QED

Nothing here requires x or y to be an eigenvector.

**Lemma 2.** For every pair M', N' as in Lemma 1: <M'Cy, Cy> > 0 and <N'Cx, Cx> > 0. In particular proj(F) Cy != 0 and proj(G) Cx != 0.

*Proof.* Multiply y by a phase so that r = x\*Cy is in [0, c_1); this uses (Far). Let om = sqrt(1 - r^2). Then om > sqrt(1 - c_1^2) = sigma_1 (also for r = 0, as c_1 > 0). Let al = -r/(1 + om), which equals -(1 - om)/r for r > 0; then al is in (-1, 0]. We have 1 + al r = om and r + al = -om al, so

    v_+ = Xx + al Yy,        v_- = al Xx + Yy

are eigenvectors of D_0 = Xxx\*X\* - Yyy\*Y\* for the eigenvalues om and -om. They are nonzero, since Xx and Yy are linearly independent (r < 1). Next,

    X* v_- = al x + Cy,     Y* v_- = al Cx + y,
    X* v_+ = x + al Cy,     Y* v_+ = Cx + al y,

and D - D_0 = XM'X\* - YN'Y\* with M'x = 0 and N'y = 0. So with m = <M'Cy, Cy> and n = <N'Cx, Cx>,

    v_-* (D - D_0) v_- = m - al^2 n,        v_+* (D - D_0) v_+ = al^2 m - n.

By Lemma 1 the norm of D is at most gam_1 <= sigma_1 < om. Hence

    -om |v_-|^2 + m - al^2 n >= -sigma_1 |v_-|^2 > -om |v_-|^2,
     om |v_+|^2 + al^2 m - n <=  sigma_1 |v_+|^2 <  om |v_+|^2.

So m > al^2 n and n > al^2 m. Therefore m > al^4 m, so m > 0, and then n > al^2 m >= 0. QED

## 5. Four conditions on V that imply (T)

Take x, y, V as in section 4. By Lemmas 1 and 2 the vectors proj(F)Cy and proj(G)Cx are nonzero. Define lines u, w and u', w' by

    u  = span(proj(F) Cy),     u' = F ⊖ u,
    w  = span(proj(G) Cx),     w' = G ⊖ w.

Then V = x + u + u' and CV = y + w + w' are orthogonal decompositions into lines (here x, y also denote the lines they span). Equivalently, u' = V ⊖ span(x, proj(V)Cy) and w' = CV ⊖ span(y, Cx).

**Lemma 3.** Suppose x is in H_(<=i), y is in K_(>=l), and

    (a) u' in H_(>=j),    (b) u in H_(<=l),    (c) w' in K_(<=j),    (d) w in K_(>=i).            (F)

Then (T) holds for every M, N from Lemma 1.

*Proof.* Use u, u', w, w' also for unit vectors in these lines. By Lemma 2, mu := <M'u, u> > 0, and as M' is traceless on F,

    M' = mu uu* - mu u'u'* + be uu'* + conj(be) u'u*

for some number be. Similarly N' on (w, w') has diagonal (nu, -nu) with nu > 0. Let P_r and Q_r be the orthogonal projections onto H_(<=r) and K_(<=r). Then tr P_rM' = mu(|P_r u|^2 - |P_r u'|^2) + 2 Re(be u'\* P_r u). If P_r u' is 0 or u', or P_r u is 0 or u, then u'\*P_r u = 0, because u is orthogonal to u', and there is no cross term. The same holds for N'. Also, a traceless Hermitian contraction on a plane is la(v v\* - v'v'\*) with 0 <= la <= 1 and orthonormal v, v'; hence tr PM' and tr PN' lie in [-1, 1] for every orthogonal projection P.

*H side,* S_r(M) = |P_r x|^2 + tr P_rM'.

- r < i: P_r u' = 0 by (a), so S_r = |P_r x|^2 + mu |P_r u|^2 >= 0.
- i <= r < j: P_r x = x, and P_r u' = 0 by (a), so S_r = 1 + mu |P_r u|^2 >= 1.
- j <= r < l: P_r x = x, so S_r = 1 + tr P_rM' >= 0.
- r >= l: P_r x = x, and P_r u = u by (b), so S_r = 1 + mu(1 - |P_r u'|^2) >= 1, with equality for r = k.

*K side,* S_r(N) = |Q_r y|^2 + tr Q_rN'.

- r < i: Q_r y = 0, and Q_r w = 0 by (d), so S_r = -nu |Q_r w'|^2 <= 0.
- i <= r < j: Q_r y = 0, so S_r = tr Q_rN' <= 1.
- j <= r < l: Q_r y = 0, and Q_r w' = w' by (c), so S_r = nu(|Q_r w|^2 - 1) <= 0.
- r >= l: Q_r w' = w' by (c), so S_r = |Q_r y|^2 + nu(|Q_r w|^2 - 1) <= 1, with equality for r = k. QED

## 6. The conditions can always be met

**Parameter space.** Let B be the set of triples (x, y, V): x a line in H_(<=i), y a line in K_(>=l), and V a 3-space containing E := x + C^-1 y. Let M_0 = P(H_(<=i)) x P(K_(>=l)), a product of projective spaces of dimensions i-1 and k-l, with tautological line bundles x, y. By (Far), E is a holomorphic subbundle of rank 2 of the trivial bundle C^k over M_0. So V corresponds to the line V/E in the bundle C^k/E, of rank k-2 >= 1, and B = P(C^k/E) is a projective bundle over M_0 with fibre P^(k-3). It is a compact connected complex manifold of dimension

    n = (i-1) + (k-l) + (k-3).

**Line bundles.** Pull x, y, E back to B, and let q = V/E be the tautological line bundle of P(C^k/E). Condition (Far) holds at every point of B, so Lemmas 1 and 2 apply at **every** point of B. Hence proj(F)Cy and proj(G)Cx never vanish, and u, u', w, w' are continuous (smooth) complex line bundles on B. Moreover:

- *u is isomorphic to y,* by v -> proj(F) Cv for v in y. *w is isomorphic to x,* by v -> proj(G) Cv for v in x. Both maps are complex linear and nowhere zero.
- *u' is isomorphic to q,* by the quotient map V -> V/E restricted to u'. It is enough that u' meets E only in 0. Fix unit vectors in the lines x and y, and let v = a x + b C^-1 y lie in u'. Then v is orthogonal to x and, being in V and orthogonal to proj(V)Cy, to Cy. So a + b <C^-1 y, x> = 0 and a <x, Cy> + b = 0. The determinant of this system is 1 - <C^-1 y, x><x, Cy>. It is not zero, since |<C^-1 y, x>| <= 1/c_1 and |<x, Cy>| < c_1. So a = b = 0. (Alternatively: V = x + u + u' is isomorphic to x + y + u', and also to E + q, hence to x + y + q; so c_1(u') = c_1(q).)
- *w' is isomorphic to q.* C induces an isomorphism of V/E onto CV/(Cx + y). Since CV is the orthogonal sum of span(Cx, y) and w', the quotient map restricts to an isomorphism of w' onto CV/(Cx + y).

**The section.** Each condition in (F) says that a certain bundle map vanishes.

- (a) Since i < j, x lies in H_(<=j-1). As u' is orthogonal to x, the projection of u' to H_(<=j-1) is orthogonal to x. So it is a section of Z_a = Hom(u', H_(<=j-1) ⊖ x), isomorphic to q\* ⊗ (C^(j-1)/x), of rank j-2.
- (b) The projection of u to H_(>=l+1) is a section of Z_b = Hom(u, C^(k-l)), isomorphic to (y\*)^(k-l), of rank k-l.
- (c) Since j < l, y lies in K_(>=j+1). As w' is orthogonal to y, the projection of w' to K_(>=j+1) is orthogonal to y. So it is a section of Z_c = Hom(w', K_(>=j+1) ⊖ y), isomorphic to q\* ⊗ (C^(k-j)/y), of rank k-j-1.
- (d) The projection of w to K_(<=i-1) is a section of Z_d = Hom(w, C^(i-1)), isomorphic to (x\*)^(i-1), of rank i-1.

Here (y\*)^(m) means the direct sum of m copies of y\*. Together these form a continuous section of Z = Z_a + Z_b + Z_c + Z_d, whose rank is

    (j-2) + (k-l) + (k-j-1) + (i-1) = (i-1) + (k-l) + (k-3) = n.

All four ranks are >= 0 because 1 <= i < j < l <= k.

**The top Chern class.** Let a = c_1(x\*), b = c_1(y\*), z = c_1(q\*). The ranks add up to n, so by the Whitney formula c_n(Z) is the product of the four top Chern classes:

    c_n(Z) = a^(i-1) . b^(k-l) . c_(j-2)( q* ⊗ (C^(j-1)/x) ) . c_(k-j-1)( q* ⊗ (C^(k-j)/y) ).

The class a^(i-1) b^(k-l) is Poincare dual to one fibre of B -> M_0 (orientations agree, as this is a holomorphic bundle). On a fibre, x and y are trivial and q is the tautological line of a projective space P^(k-3). So the other two factors restrict to z^(j-2) and z^(k-j-1), with product z^(k-3), which evaluates to 1. Hence c_n(Z) evaluates to 1 on B.

The same follows algebraically. From c(C^(j-1)/x) = (1-a)^(-1),

    c_(j-2)( q* ⊗ (C^(j-1)/x) ) = sum_(p=0)^(j-2) z^(j-2-p) a^p,

and a^i = 0, so after multiplication by a^(i-1) only p = 0 survives. In the same way b^(k-l+1) = 0 leaves only z^(k-j-1) from the last factor. So c_n(Z) = a^(i-1) b^(k-l) z^(k-3), which evaluates to 1.

**Conclusion.** If the section had no zero, c_n(Z) would be 0; the section need only be continuous for this. So the section vanishes at some point of B. At that point (F) holds, so by Lemma 3 (T) holds for the M, N of Lemma 1, and by section 2 Delta_i - Delta_j + Delta_l <= R_3. With the easy case of section 3 and the exchange of X and Y this proves the Theorem. QED

## 7. Boundary cases

The argument above covers these without change; they are listed as a check.

- **k = 3** (i, j, l = 1, 2, 3): n = 0 and B is the single point (f_1, e_3, C^3). All four ranks are 0, so (a)-(d) hold automatically there.
- **i = 1:** P(H_(<=1)) is a point, Z_d has rank 0 and (d) is empty.
- **l = k:** P(K_(>=k)) is a point, Z_b has rank 0 and (b) is empty.
- **j = i+1:** if i = 1, then H_(<=1) ⊖ x = 0, so Z_a has rank 0 and (a) is automatic. If i > 1, the rank of Z_a is i-1.
- **l = j+1:** if l = k, then K_(>=k) ⊖ y = 0, so Z_c has rank 0 and (c) is automatic. If l < k, the rank of Z_c is k-l.
- **i = 1, l = k, k >= 4:** M_0 is a point, B = P^(k-3), Z_b and Z_d have rank 0, and c_(k-3)(Z) = z^(k-3) evaluates to 1.

## 8. Proof of the Corollary

Choose indices of m largest |Delta_r|, m <= min(k, 3). If the signs of the nonzero chosen Delta_r, read in index order, change at most once, drop the zeros and let S_+, S_- be the chosen indices with positive and negative change. [WP] Theorem 1 applies, with m' <= m elements, and all terms s_j sigma_j are nonnegative. Otherwise there are three nonzero chosen changes, so m = 3 and the pattern is (+,-,+) or (-,+,-). Then apply the Theorem. QED

## 9. Numerical checks (not part of the proof)

These are floating-point tests on random data. They prove nothing and do not show sharpness.

**By the author of the proof** (Claude). For random complex flags satisfying (Far), condition (F) was solved by Newton's method starting from the solution for C = I; a pair (M', N') was then found by a local solver that imposes neither the signs of Lemma 2 nor (T); Lemma 2 and (T) were then tested.

| Run | Triples covered | Cases | No zero of (F) found | No certificate found | smallest m, n | worst violation of (T) |
|---|---|---|---|---|---|---|
| k = 5, seed 1 | all 10 | 13 | 0 | 0 | 0.28, 0.31 | 1.1e-15 |
| k = 5, seed 2 | all 10 | 107 | 0 | 0 | 0.15, 0.14 | 1.8e-15 |
| k = 5, seed 5, near the edge of (Far) (norm of the compressed C is 0.98 c_1) | all 10 | 69 | 0 | 0 | 0.098, 0.071 | 2.2e-15 |
| k = 6, seed 3 | all 20 | 92 | 0 | 0 | 0.23, 0.26 | 2.2e-15 |
| k = 7, seed 4 | all 35 | 86 | 0 | 0 | 0.34, 0.28 | 1.8e-15 |

Here m, n are the values of Lemma 2 on unit vectors of u and w. No random restart was needed. Limits: the samples are small (at most 107 cases per run). Except in the run near the edge, the K flag was a perturbation of the H flag, because (Far) is rare for independent flags. The final inequality was not re-tested in these runs. A first attempt at k = 5, seed 2 ran out of time without output and was re-run with the same seed. The script changed between runs, and only its last version was kept.

**By the reviewer** (Gemini), separately:

- the inequality of the Theorem, both sign patterns, on 250 random complex configurations with k = 3..6 and d in {k, k+1, 2k-1, 2k, 2k+3}, including repeated eigenvalues, repeated cosines, right and zero angles (4,214 triples tested): the largest value of left side minus R_3 was 1.55e-15, and the largest ratio of left side to R_3 was 0.528, so these samples are far from the bound;
- Lemma 3 and (T), on 105 cases with k = 3..6 including the boundary cases, with nonzero cross terms: violations at most 8.9e-16;
- interlacing and the geometry of section 6 on 300 random points of B: violations of gam_r <= sigma_r at most 1.0e-15; smallest |proj(F)Cy| 9.7e-2, smallest |proj(G)Cx| 1.4e-1, smallest distance from u' to E 4.3e-1.

## 10. Status

- **Authorship.** AI-assisted work. The proof was written by Claude Opus 5.6, an AI model made by Anthropic. This manuscript text was prepared from that proof by Claude Sonnet 5.6, also an Anthropic AI model.
- **Review.** The proof was independently reviewed by Gemini 4 Neon, an AI model made by Google, and passed. That was a review of the paper proof, which took the two inputs [K3] and [WP] as given. It did not audit their proofs, did not inspect the author's numerical script, and did not assess novelty. Gemini 4 Neon then reviewed sections 1 to 8 of this text against that note and the two inputs, and passed them with no required repair. Afterwards only status wording, links and two small clarifications (in 1.1 and section 6) were changed.
- **Not checked in Lean.** Nothing in this note has been formalised. (The Lean verification mentioned in 1.1 concerns only the input [K3].)
- **No human expert has read it.** It is not peer reviewed.
- **Novelty is not established** and no priority is claimed.
- **Partial result.** For general pairs of subspaces, the conjecture stays open for m >= 4 with two or more sign changes. Some special cases are already known.

**Credit and earlier work.** The conjecture is due to Knyazev and Argentati [2]. The case m = 1 is contained in their weak majorisation with the scalar spread a_1 - a_d ([1], Theorem 4.2; also [2], Theorem 2.1). Massey, Stojanoff and Zarate proved the bound for all m with the angles in place of their sines ([3], Theorem 3.4). When one of the two subspaces is A-invariant, Knyazev and Argentati conjectured a stronger bound with squared sines ((2.4) of [2]) and proved it when that subspace belongs to the largest eigenvalues ([2], Theorem 2.2). A preprint of Fang states it for every case where one subspace is invariant, which implies the sine bound there ([4], Theorem 1); its proof was not checked. For arbitrary subspaces, the selections whose changes all have one sign also follow from Lemma 2 of [4] and the trace inequality, although [4] does not state this. Further related results are listed in `problems/g-knyazev-argentati-sine/proof.md`, section 1.3.

Using Schubert calculus and intersection theory to prove eigenvalue inequalities is a long-established method; see Helmke and Rosenthal [8] and the references there. No priority is claimed for that approach. We have not read that article; its bibliographic data were checked.

## References

1. A. V. Knyazev and M. E. Argentati, Majorization for changes in angles between subspaces, Ritz values, and graph Laplacian spectra, SIAM J. Matrix Anal. Appl. 29(1), 15-32, 2006/07, doi:10.1137/060649070. arXiv:math/0508591. Theorem number from arXiv version 3.
2. A. V. Knyazev and M. E. Argentati, Rayleigh-Ritz majorization error bounds with applications to FEM, SIAM J. Matrix Anal. Appl. 31(3), 1521-1537, 2010, doi:10.1137/08072574X. arXiv:math/0701784. Statement numbers from arXiv version 6.
3. P. Massey, D. Stojanoff and S. Zárate, Absolute variation of Ritz values, principal angles and spectral spread, SIAM J. Matrix Anal. Appl. 42(4), 1506-1527, 2021, doi:10.1137/20M1386906. arXiv:2012.09018. Theorem number from arXiv version 2.
4. Y. Fang, Sharp spectral-spread bounds for changes in Ritz values, preprint, 27 November 2026, doi:10.5281/zenodo.24591352. Also hexagon:2612.00737v1.
5. R. A. Horn and C. R. Johnson, Matrix Analysis, second edition, Cambridge University Press, 2013.
6. J. W. Milnor and J. D. Stasheff, Characteristic Classes, Annals of Mathematics Studies 76, Princeton University Press and University of Tokyo Press, 1974.
7. R. Bott and L. W. Tu, Differential Forms in Algebraic Topology, Graduate Texts in Mathematics 82, Springer-Verlag, New York, 1982.
8. U. Helmke and J. Rosenthal, Eigenvalue inequalities and Schubert calculus, Math. Nachr. 171, 207-225, 1995, doi:10.1002/mana.19951710113.
