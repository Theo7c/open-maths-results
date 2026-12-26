# Changes in Ritz values and sines of principal angles: the case of at most one sign change

*Work in progress, 26 December 2026. AI-assisted. **Paper-reviewed by AI, not Lean-verified.** Not peer reviewed and not checked by a human mathematician. Novelty is not established and no priority is claimed. See [provenance](ONE-SIGN-CHANGE-PROVENANCE.md). Left to Solve catalogue ID: `g-knyazev-argentati-sine`; that entry asks for the full conjecture, which this note does not prove.*

**Summary.** Knyazev and Argentati conjectured that the changes in Ritz values between two subspaces of equal dimension are weakly majorised by the products of the spectral spreads of the operator with the sines of the principal angles. We prove the inequalities of this conjecture for every selection of Ritz values whose changes, read in index order, change sign at most once. In particular the first two of the k partial-sum inequalities hold in all dimensions. The conjecture itself is not proved here: for k >= 4, selections with two or more sign changes stay open. For k = 3 a [separate note](proof.md) treats the full conjecture.

## 1. The conjecture and the results

**Notation.** All matrices are complex; `*` is the conjugate transpose; proj(L) is the orthogonal projection on L. Eigenvalues lambda_1(B) >= lambda_2(B) >= ... of a Hermitian B are in decreasing order with multiplicity. An inequality between Hermitian matrices is in the sense of quadratic forms, and a scalar t stands for tI. pos(B) and neg(B) are the numbers of positive and negative eigenvalues of B.

Let d >= k >= 1. Let A be a Hermitian d x d matrix with eigenvalues a_1 >= ... >= a_d, and let X, Y be d x k matrices with orthonormal columns. Put

    H = X*AX,   K = Y*AY,   eta_i = lambda_i(H),   kap_i = lambda_i(K),   Delta_i = eta_i - kap_i     (i = 1..k).

Let 0 <= c_1 <= ... <= c_k <= 1 be the singular values of X\*Y, that is, the cosines of the principal angles between ran X and ran Y, and let sigma_i = sqrt(1 - c_i^2), so sigma_1 >= ... >= sigma_k. The *spectral spread* of A is

    s_j = a_j - a_(d+1-j)  for 1 <= j <= d/2,      s_j = 0  for j > d/2.

**Conjecture (Knyazev and Argentati; Conjecture 2.1, inequality (2.3), of [2]).** For all d, k, A, X, Y as above and every m with 1 <= m <= k,

    the sum of the m largest of |Delta_1|, ..., |Delta_k|   is at most   sum_(j=1..m) s_j sigma_j.        (1)

In [2] the spread is that of the compression of A to ran X + ran Y. By interlacing this spread is entrywise at most that of A. Conversely, (1) applied to the compression gives the form in [2]. (Let D = dim(ran X + ran Y), and let r be the number of nonzero sigma_j. Then D = k + r >= 2r, so sigma_j = 0 for every j > D/2. So the value given to a spread of the compression beyond D/2 does not matter.) So the two forms, taken over all data, are equivalent. The same remark applies to each result below.

**Theorem 1.** Let S_+ and S_- be disjoint subsets of {1..k} such that every element of S_+ is smaller than every element of S_-, or every element of S_- is smaller than every element of S_+. One or both may be empty. Put m = |S_+| + |S_-|. Then

    sum_(i in S_+) Delta_i - sum_(i in S_-) Delta_i  <=  sum_(j=1..m) s_j sigma_j.                    (2)

**Corollary 1.** Inequality (1) holds for m = 1 and m = 2, for all d, k, A, X, Y.

**Corollary 2.** Let w be a real vector with w_i >= 0 for i <= i_0 and w_i <= 0 for i > i_0, or with both inequalities reversed. Let |w|_1 >= ... >= |w|_k be the numbers |w_i| in decreasing order. Then sum_i w_i Delta_i <= sum_j s_j sigma_j |w|_j.

**Corollary 3.** Suppose (1) fails for some m. Choose indices of m largest |Delta_i| and list the signs of the nonzero chosen Delta_i in index order. This list changes sign at least twice. In particular m >= 3.

**What was known.** The case m = 1 of (1), |Delta_i| <= (a_1 - a_d) sigma_1, was already known: it is contained in the weak majorisation of Knyazev and Argentati with the scalar spread a_1 - a_d ([1], Theorem 4.2; also [2], Theorem 2.1). It is included in Corollary 1 for completeness only. Massey, Stojanoff and Zarate [3, Theorem 3.4] proved (1) for all m with the angles theta_j in place of sin theta_j.

When one of the two subspaces is A-invariant, Knyazev and Argentati conjectured a stronger bound with sin^2 theta_j ((2.4) of [2]) and proved it when that subspace belongs to the largest eigenvalues ([2], Theorem 2.2). A preprint of Fang [4, Theorem 1] states this bound for every invariant subspace and every m; it implies (1) in that case. We have not checked its proof. The case of Theorem 1 in which S_+ or S_- is empty, for arbitrary subspaces, also follows from Lemma 2 of [4] and the trace inequality (F2), although [4] does not state it. The proof in section 6.2 is a different one. So the part of Theorem 1 for which we found no earlier source is the case in which both signs occur.

**What stays open.** Inequality (1) for k >= 4 and m >= 3, when the selected nonzero changes have two or more sign changes in index order. For m = 3 these are the patterns (+,-,+) and (-,+,-). Nothing below settles any such case. For k = 3 all patterns are covered by a [separate proof](proof.md), which uses a different method.

**Plan.** We look for a Hermitian D of the form XMX\* - YNY\*, with tr AD at least the left side of (2) and with eigenvalues controlled by the sines. Sections 3-5 build such an N from M, using only the angles. This N need not be adapted to the eigenvectors of K. In section 6 an intersection-number argument shows that M can be chosen so that N is adapted.

## 2. Standard facts used

Textbook sources: (F1)-(F3) are in [5], Chapters 0, 4 and 7; for (F1) and (F2) see also [6], Corollary 9.2 and Theorem 5.18. (F4) is in [7], Section 9.4, and [8], Chapter 9, Section 5. (F5)(a),(b) are in [7], Appendix B, and [8], Appendix A, Section 3. The relative Mayer-Vietoris sequence of (F5)(c) is in [9], Section 3.1, page 204.

**(F1) Courant-Fischer.** For a Hermitian B on an n-dimensional space, lambda_j(B) = min over subspaces L of dimension n-j+1 of max_(x in L, |x|=1) x\*Bx = max over subspaces L of dimension j of min_(x in L, |x|=1) x\*Bx. Consequences: if B_1 <= B_2 then lambda_j(B_1) <= lambda_j(B_2) and pos(B_1) <= pos(B_2); the compression B_L of B to an m-dimensional subspace L satisfies lambda_(j+n-m)(B) <= lambda_j(B_L) <= lambda_j(B); if B is negative semidefinite on a subspace of codimension l then pos(B) <= l; if x\*Bx >= t|x|^2 on a subspace of dimension l then at least l eigenvalues of B are >= t.

**(F2) von Neumann's trace inequality, Hermitian case.** tr BE <= sum_i lambda_i(B) lambda_i(E) for Hermitian B, E.

**(F3) Sylvester's law and Schur complements.** pos and neg are unchanged under B -> R\*BR with R invertible. If a diagonal block B_11 of a Hermitian block matrix B is invertible, then pos(B) = pos(B_11) + pos(B_22 - B_21 B_11^-1 B_12), and the same holds for neg.

**(F4) Schubert varieties.** Let Gr(p,k) be the Grassmannian of p-dimensional subspaces of C^k, a compact complex manifold of dimension p(k-p). Let F_1 < F_2 < ... < F_k and G_1 < ... < G_k be full flags (dim F_i = dim G_i = i), and let S = {s_1 < ... < s_p} be a subset of {1..k}. Put

    Sig(S,F) = {P : dim(P n F_(s_j)) >= j for all j},      Om(S,G) = {P : dim(P n G_(k+1-s_j)) >= p+1-j for all j}.

Both are irreducible closed algebraic subvarieties. dim Sig(S,F) = codim Om(S,G) = sum_j (s_j - j). Their homology classes do not depend on the flags, and their intersection number is 1 (Schubert duality).

**(F5) Topology.** Cohomology has integer coefficients.
- *(a)* An irreducible compact complex variety Z of dimension n has a fundamental class [Z] in H_(2n)(Z).
- *(b)* Let G be a compact complex manifold and Om a closed subvariety of codimension n. By Alexander-Lefschetz duality, H^(2n)(G, G\Om) is isomorphic to H_(2 dim G - 2n)(Om), compatibly with Poincare duality for G. So the Poincare dual of [Om] in H^(2n)(G) is the image of a class om in H^(2n)(G, G\Om). If i : Z -> G is the inclusion of a compact subvariety of dimension n, first map om to its image in the absolute group H^(2n)(G), then restrict to Z. The pairing of this class in H^(2n)(Z) with [Z] is the intersection number of [Z] and [Om]. Below, "the pairing of i\*om with [Z]" always means this.
- *(c)* If T_1, T_2 are disjoint closed subsets of a space Q and T is their union, the relative Mayer-Vietoris sequence (a form of excision) for the open sets Q\T_1 and Q\T_2, whose union is Q and whose intersection is Q\T, gives H^j(Q, Q\T) = H^j(Q, Q\T_1) + H^j(Q, Q\T_2) (direct sum).

## 3. Reductions

**Order.** Exchanging X and Y changes the sign of all Delta_i and leaves the right side of (2) unchanged. So we may assume that every element of S_+ is smaller than every element of S_-, and that S_+ is not empty. (If both sets are empty, (2) reads 0 <= 0. If only S_- is nonempty, exchange X and Y.)

**Dimension.** We may assume d >= 2k. If d < 2k, let mu = a_((d+1)/2) for odd d, and let mu be any number in [a_(d/2+1), a_(d/2)] for even d. Replace A by the direct sum of A and mu I of size 2k-d, and add 2k-d zero rows to X and Y. Then H, K and X\*Y do not change. The ordered eigenvalues of the new matrix are those of A with 2k-d further copies of mu in the middle. So the spreads with j <= d/2 do not change, and those with d/2 < j <= k are 0.

**Angles.** We may assume 0 < c_i < 1 for all i. By the singular value decomposition we can replace X, Y by XU_1, YU_2 with unitary U_1, U_2 so that X\*Y = diag(c_i). This changes neither eta_i nor kap_i. The columns satisfy y_i = c_i x_i + sigma_i e_i, where the e_i with sigma_i > 0 are orthonormal and orthogonal to ran X. As d - k >= k, the remaining e_i can be chosen so that all k vectors are orthonormal and orthogonal to ran X. Put c_i(eps) = (1-eps)c_i + eps/2, sigma_i(eps) = sqrt(1 - c_i(eps)^2), y_i(eps) = c_i(eps)x_i + sigma_i(eps)e_i. For 0 < eps <= 1 all cosines are in (0,1), and as eps -> 0 both sides of (2) converge.

**From now on:** d >= 2k; C := X\*Y = diag(c_i) with 0 < c_1 <= ... <= c_k < 1; every element of S_+ is smaller than every element of S_-; |S_+| = p >= 1, |S_-| = q >= 0, m = p + q. No assumption is made on repeated eigenvalues of A, H or K, or on repeated cosines.

**Angles inside a subspace.** Let V be a subspace of C^k of dimension m. Let gam_1 <= ... <= gam_m be the positive square roots of the eigenvalues of the compression of C^2 to V, with orthonormal eigenvectors v_1..v_m in V. Then w_i = C v_i/gam_i are orthonormal and span CV, and (Xv_i)\*(Yw_j) = v_i\*Cw_j = gam_j if i = j, and 0 otherwise. Put tau_i = sqrt(1 - gam_i^2). By interlacing (F1), c_i <= gam_i <= c_(i+k-m). Hence

    c_1 <= gam_i <= c_k   and   tau_i <= sigma_i     (i = 1..m).                                        (3)

Let W_V : V -> CV be the unitary map v_i -> w_i. As W_V is C composed with the inverse square root of the compression of C^2 to V, it does not depend on the choice of the v_i and it is continuous in V.

## 4. The certificate for one subspace

In this section p, q >= 1 and m = p + q. Fix numbers 0 < gam_1 <= ... <= gam_m < 1, **repetitions allowed**, and let Gam = diag(gam_i) and tau_i = sqrt(1 - gam_i^2). Let P be a rank-q orthogonal projection on C^m and M = I - 2P. So M has p eigenvalues +1 and q eigenvalues -1, and tr M = p - q. Let x_1..x_m and y_1..y_m be orthonormal systems in C^d with x_i\*y_j = gam_i if i = j and 0 otherwise. Write X_0 = [x_i], Y_0 = [y_i]. For Hermitian N put

    D(M,N) = X_0 M X_0* - Y_0 N Y_0*.

**Goal.** A Hermitian contraction N with p positive and q negative eigenvalues such that, whenever tr N = tr M, the positive eigenvalues of D and those of -D are both weakly majorised by tau_1..tau_m.

### 4.1 A class of matrices

Put z_i = 1/gam_i^2, so z_1 >= ... >= z_m > 1, Z = diag(z_i) and g_r = z_r - z_(r+1) >= 0 for r < m. Write P = AA\* here, where A is an m x q matrix with orthonormal columns. (In section 4 the matrix A of section 1 does not occur.) Let a_i be the rows of A. For x in C^m let u_r = sum_(i>=r) a_i\* x_i in C^q, and u_(m+1) = 0. Let chi_r be the coordinate projection on the indices i >= r. Since u_r = A\*chi_r x, we have |u_r| <= |chi_r x|.

Take Hermitian q x q matrices Dl_1..Dl_(m-1) with 0 <= Dl_r <= g_r. Put T_1 = z_1 I, T_(r+1) = T_r - Dl_r, and

    G_ij = a_i T_min(i,j) a_j*,      E = Gam G Gam,      N = (I - 2E)^-1.

By telescoping, T_r >= z_r. The drop Dl_r enters T_min(i,j) exactly when i, j >= r+1. Therefore

    x*Gx = z_1|u_1|^2 - sum_(r<m) u_(r+1)* Dl_r u_(r+1),      x*Zx = z_1|x|^2 - sum_(r<m) g_r |chi_(r+1)x|^2.   (4)

**Lemma 1.** N exists, is a contraction, and has exactly p positive and q negative eigenvalues.

*Proof.* If Px = 0, then u_1 = A\*x = 0 and x\*Gx <= 0. If x is in ran P, then |u_1| = |x|, and by (4)

    x*(G - Z)x >= sum_(r<m) g_r(|chi_(r+1)x|^2 - |u_(r+1)|^2) >= 0.

Put x = Gam y. Then y\*Ey = x\*Gx and x\*Zx = |y|^2. So y\*Ey <= 0 on a space of dimension p and y\*Ey >= |y|^2 on a space of dimension q. By (F1), E has at least p eigenvalues <= 0 and at least q eigenvalues >= 1. These are all. So I - 2E has p eigenvalues >= 1 and q eigenvalues <= -1. QED

### 4.2 Counting eigenvalues of D

For 0 < c < 1 put sigma = sqrt(1-c^2), s = 1/c^2, lam = 2 sigma/(1-sigma), and p(c) = #{i : gam_i < c} = #{i : z_i > s}. Let n_+(c) and n_-(c) be the numbers of eigenvalues > sigma of D = D(M,N) and of -D.

**Lemma 2.** D has m positive and m negative eigenvalues, and

    n_+(c) = pos[ (1+sigma)(Z - s) - 2 sigma (G - sP) ],     n_-(c) = pos F_c,   F_c = (Z - s)/lam + G - sP.

*Proof.* Let W = [X_0 Y_0]. The eigenvalues of W\*W are 1 ± gam_i > 0, so W is injective. Let J = diag(M, -N), so D = WJW\*. By Lemma 1, J has m positive and m negative eigenvalues. By (F3), using a thin QR factorisation of W, so does D. Put B = N^-1 = I - 2E, so J^-1 = diag(M, -B). Compute neg of [[sigma I, W], [W\*, J^-1]] in two ways with (F3):

    neg(J^-1) + neg(sigma I - WJW*) = m + n_+(c),     and     0 + neg(J^-1 - W*W/sigma) = pos(W*W - sigma J^-1).

So n_+(c) = pos(R) - m, with R = [[I - sigma M, Gam], [Gam, I + sigma B]]. The block I - sigma M is positive definite, with inverse (I + sigma M)/c^2 because M^2 = I. By (F3), n_+(c) = pos(I + sigma B - s Gam(I + sigma M)Gam). Apply the congruence with Gam^-1, and use Gam^-1 Gam^-1 = Z, Gam^-1 B Gam^-1 = Z - 2G and M = I - 2P:

    (1+sigma)Z - 2 sigma G - s(1+sigma)I + 2 sigma sP = (1+sigma)(Z - s) - 2 sigma(G - sP).

For -D replace (M,N,B) by their negatives. The signature of J is still (m,m), and the same computation gives (1-sigma)(Z - s) + 2 sigma(G - sP). Divide by 2 sigma. QED

**Lemma 3.** n_+(c) <= p(c) for every c in (0,1). Hence lambda_j(D) <= tau_j for j = 1..m.

*Proof.* Let l = p(c). If l = m nothing is to be proved. Let l < m, and let x be supported on the indices i > l, where z_i <= s. Then u_1 = ... = u_(l+1). By (4), T_(l+1) >= z_(l+1), Dl_r <= g_r and |u_r| <= |chi_r x|,

    x*(G - sP)x = u_(l+1)*(T_(l+1) - s)u_(l+1) - sum_(l<r<m) u_(r+1)* Dl_r u_(r+1)
               >= (z_(l+1) - s)|x|^2 - sum_(l<r<m) g_r|chi_(r+1)x|^2 = x*(Z - s)x <= 0.

(The inequality uses z_(l+1) - s <= 0.) So the first form in Lemma 2 is at most (1 + sigma - 2 sigma) x\*(Z-s)x <= 0 on a subspace of codimension l, and n_+(c) <= l. If lambda_j(D) > tau_j, choose sigma < 1 with tau_j < sigma < lambda_j(D). Then c < gam_j, so p(c) <= j-1, while n_+(c) >= j. This is a contradiction. QED

### 4.3 The choice of the drops

For a Hermitian q x q matrix V >= 0, a number b > 0 and a row a, let J(V; a, b) be the matrix of the quadratic form

    u -> min over xi in C of [ b|xi|^2 + (u + a*xi)* V (u + a*xi) ],   that is   J(V; a, b) = V - V a* a V/(b + a V a*).

*Properties.* (i) J is increasing in V and in b, since every value inside the minimum is. (ii) J(tV; a, tb) = t J(V; a, b) for t > 0. (iii) 0 <= J(V; a, b) <= V (take xi = 0). (iv) The bracket equals u\*J(V;a,b)u + (b + a V a\*)|xi + (b + a V a\*)^-1 a V u|^2.

Fix c\* in (0,1), with sigma\*, s\* and lam\* as in 4.2. Put h_r = z_r - s\*. For a real number t write t_+ = max(t,0). Start with V_1 = (h_1)_+ I. For r = 1, ..., m-1:

- if h_r > 0:  Y_r = J(V_r; a_r, h_r/lam\*),  Dl_r = min(Y_r, g_r),  V_(r+1) = (Y_r - g_r)_+  (functions of the Hermitian matrix Y_r);
- if h_r <= 0:  Dl_r = 0 and V_(r+1) = 0.

If h_m > 0 define also Y_m = J(V_m; a_m, h_m/lam\*). By induction,

    0 <= V_r <= (h_r)_+   and   0 <= Y_r <= h_r  when h_r > 0,                                          (5)

because (Y_r - g_r)_+ <= (h_r - g_r)_+ = (h_(r+1))_+. If h_r > 0 >= h_(r+1), then g_r >= h_r >= Y_r, so Dl_r = Y_r and V_(r+1) = 0. In all cases 0 <= Dl_r <= g_r. So Lemmas 1-3 apply. Call the resulting matrices G(c\*) and N(c\*).

**Lemma 4 (one crossing).** For N = N(c\*): n_-(c) >= p(c) if c > c\*, and n_-(c) <= p(c) if c < c\*.

*Proof.* Put b_i = (z_i - s)/lam. For a Hermitian V let

    Q_r(V)(x_r..x_m) = sum_(i>=r) b_i|x_i|^2 + u_r* V u_r - sum_(r<=i<m) u_(i+1)* Dl_i u_(i+1).

By (4), F_c = Q_1((z_1 - s)I). Since u_r = u_(r+1) + a_r\*x_r and u_(r+1) does not involve x_r, property (iv) gives, for V >= 0 and b_r > 0,

    pos Q_r(V) = 1 + pos Q_(r+1)( J(V; a_r, b_r) - Dl_r )   for r < m,       pos Q_m(V) = 1.            (6)

Also pos Q_r(V) is non-decreasing in V. The function sigma -> 2 sigma/(1-sigma) is increasing.

*Case c > c\*.* Here s < s\* and lam < lam\*. Let e = #{i : h_i > 0}. For r <= e we have b_r >= h_r/lam\* > 0. We show pos F_c >= r - 1 + pos Q_r(V_r) for r <= e. This holds for r = 1 since z_1 - s >= h_1. If it holds for some r < m, r <= e, then by (6) and (i), pos Q_r(V_r) >= 1 + pos Q_(r+1)(Y_r - Dl_r), and Y_r - Dl_r = V_(r+1). If e = m, then after the last step pos F_c >= m >= p(c). If e < m, then pos F_c >= e + pos Q_(e+1)(0), where Dl_i = 0 for i > e. So Q_(e+1)(0) = sum_(i>e) b_i|x_i|^2 has #{i > e : z_i > s} positive squares. All i <= e satisfy z_i > s\* > s. The total is p(c). (If e = 0, then V_1 = 0 and F_c >= Q_1(0) because z_1 - s >= 0 or p(c) = 0. In the latter case there is nothing to prove.)

*Case c < c\*.* Here s > s\* and lam > lam\*. Let l = p(c). If l = m there is nothing to prove. If l = 0, all b_i <= 0 and z_1 - s <= 0, so F_c <= 0. Let 1 <= l < m. For r <= l, z_r > s > s\*, and we put

    rho_r = (z_r - s)/h_r in (0,1).

*Claim:* pos F_c <= r - 1 + pos Q_r(rho_r V_r) for 1 <= r <= l. For r = 1 there is equality, since rho_1 V_1 = (z_1 - s)I. Let the claim hold for r <= l. As b_r = rho_r h_r/lam <= rho_r h_r/lam\*, (i) and (ii) give J(rho_r V_r; a_r, b_r) <= rho_r Y_r. So by (6),

    pos F_c <= r + pos Q_(r+1)( rho_r Y_r - Dl_r ).                                                      (7)

- *r < l.* We need rho_r Y_r - min(Y_r, g_r) <= rho_(r+1)(Y_r - g_r)_+. All terms are functions of the one matrix Y_r, so it is enough to check an eigenvalue y in [0, h_r]. Write h = h_r, g = g_r, dl = s - s\* > 0, so rho_r = 1 - dl/h, rho_(r+1) = 1 - dl/(h-g), and h - g = h_(r+1) > dl because z_(r+1) > s. If y <= g, the left side is (rho_r - 1)y <= 0. If y > g, right side minus left side is dl y/h - dl(y-g)/(h-g) = dl g(h-y)/(h(h-g)) >= 0.
- *r = l.* Here z_(l+1) <= s, so g_l >= z_l - s = rho_l h_l. For y in [0, h_l], rho_l y <= y and rho_l y <= rho_l h_l <= g_l. So rho_l Y_l - Dl_l <= 0. In Q_(l+1) of this matrix b_i <= 0 for i > l, and the other terms are <= 0. So its pos is 0, and (7) gives pos F_c <= l. QED

### 4.4 Majorisation at the right trace

**Lemma 5.** Let N = N(c\*) and tr N = tr M. Let lambda_1 >= ... >= lambda_m and mu_1 >= ... >= mu_m be the positive eigenvalues of D and of -D. Then for j = 1..m

    lambda_1 + ... + lambda_j <= tau_1 + ... + tau_j   and   mu_1 + ... + mu_j <= tau_1 + ... + tau_j.

*Proof.* The first part is Lemma 3. If c\* < gam_1, then s\* > z_1 and all drops are 0. The same is true for c\* = gam_1. So N(c\*) = N(gam_1), and we may assume c\* >= gam_1.

For c < gam_1 we have c < c\* and p(c) = 0. So n_-(c) = 0 by Lemma 4, and letting c -> gam_1 gives mu_1 <= tau_1 < 1. For x in [0,1] put

    phi(x) = sum_i (mu_i - x)_+ - sum_i (tau_i - x)_+ = integral from x to 1 of (n_-(c) - p(c)) dsigma,    c = sqrt(1 - sigma^2).

By Lemma 4 the integrand is <= 0 for sigma > sigma\* and >= 0 for sigma < sigma\*. So phi <= 0 on [sigma\*,1], and phi is non-increasing on [0,sigma\*]. Moreover phi(0) = sum mu_i - sum tau_i. As tr D = tr M - tr N = 0, sum mu_i = sum lambda_i <= sum tau_i by Lemma 3. So phi(0) <= 0 and phi <= 0 on [0,1]. With x = tau_j,

    sum_(i<=j) mu_i <= jx + sum_i (mu_i - x)_+ <= jx + sum_i (tau_i - x)_+ = sum_(i<=j) tau_i.  QED

### 4.5 The two ends of the family

**Lemma 6.** (a) If c\* <= gam_1, then tr N(c\*) >= tr M.
(b) Let 0 < al <= be < 1. There is c° < 1, depending only on al, be, m, such that for all data with al <= gam_1 and gam_m <= be, and all c\* in [c°,1), N(c\*) = N_1, where N_1^-1 is the matrix with entries

    M_ij max(gam_i,gam_j)/min(gam_i,gam_j).                                                             (8)

*Proof.* (a) All drops are 0 and E = z_1 Gam P Gam >= 0 has rank q. So N has p eigenvalues equal to 1, and q in [-1,0) by Lemma 1. Hence tr N >= p - q.

(b) First, V - J(V; a, b) = V a\*a V/(b + aVa\*) <= |V|^2/b if |a| <= 1. Here |V_r| <= z_1 <= al^-2, and b = h_r/lam\* with h_r >= be^-2 - s\*. As c\* -> 1 we have s\* -> 1 and lam\* -> 0. So there is a number eps -> 0, depending only on c\*, al, be, with Y_r >= V_r - eps. We show V_r >= h_r - (r-1)eps by induction. This is clear for r = 1. If it holds for r < m, then Y_r >= h_r - r eps. If c\* is so close to 1 that be^-2 - s\* > m eps, then Y_r - g_r >= h_(r+1) - r eps > 0. So Dl_r = g_r and V_(r+1) = Y_r - g_r >= h_(r+1) - r eps. Thus all drops are equal to g_r, T_r = z_r and G_ij = P_ij max(z_i,z_j). Since gam_i gam_j max(z_i,z_j) = max(gam_i,gam_j)/min(gam_i,gam_j) =: rho_ij and rho_ii = 1, I - 2E has entries delta_ij - 2 rho_ij P_ij = rho_ij M_ij. QED

## 5. A continuous family over pairs of subspaces

Let p, q >= 1. Let 𝒫 be the compact space of pairs (P_+,P_-) of mutually orthogonal subspaces of C^k with dim P_+ = p, dim P_- = q. For such a pair put V = P_+ + P_-, M = proj(P_+) - proj(P_-) restricted to V, and use the principal vectors v_i, w_i of section 3. In the basis (v_i), M is a matrix I - 2P as in section 4, with x_i = Xv_i, y_i = Yw_i. By (3) all gam_i are in [c_1, c_k], a compact subset of (0,1). For c\* in (0,1) let N(c\*; P_+,P_-) be the operator on V whose matrix in the basis (v_i) is N(c\*).

**Lemma 7.** N(c\*; P_+,P_-) does not depend on the choices made (the basis v_i, the matrix A), and it is continuous in (c\*,P_+,P_-).

*Proof.* *Independence.* Replacing A by AR with a unitary q x q matrix R replaces all V_r, Y_r, Dl_r, T_r by their conjugates under R and does not change G. The orthonormal eigenvectors v_i can only be changed by a unitary matrix that is block diagonal over the sets of equal gam_i. Consider a block r_0 <= i <= r_1 of equal z_i, and suppose its value satisfies h > 0. Inside the block g_r = 0, so Dl_r = 0 and V_(r+1) = Y_r. The value of b is the same, namely h/lam\*. Carrying out the minimisations one after the other, Y_(r_1) is the matrix of

    u -> min over xi in C^(r_1-r_0+1) of [ b|xi|^2 + (u + A_0* xi)* V_(r_0) (u + A_0* xi) ],

where A_0 consists of the rows r_0..r_1 of A. Replacing A_0 by RA_0 with R unitary does not change this. So the nonzero drops, which occur only at block ends r, are unchanged. By (4),

    G = z_1 P - sum_r chi_(r+1) A Dl_r A* chi_(r+1),                                                      (9)

where only block ends r contribute. For those, chi_(r+1) is a spectral projection of Gam. So the operator is independent of the basis.

*Continuity.* Let data (c\*_n, P_+^n, P_-^n) converge. By compactness every subsequence has a further subsequence along which ordered bases v_i^n and matrices A^n converge. The limits are an ordered eigenbasis and an admissible A for the limit data. We show that all V_r, Y_r (where defined), Dl_r converge to those of the limit data. Let h_r denote the limit values. As long as h_r > 0, then h_r^n > 0 for large n, and Y_r^n, Dl_r^n, V_(r+1)^n converge, because J, min(Y,g) and (Y-g)_+ are continuous in all their arguments (b stays away from 0). If h_r <= 0, then by (5) V_r^n <= (h_r^n)_+ -> 0, and 0 <= Dl_r^n <= Y_r^n <= h_r^n if h_r^n > 0, while Dl_r^n = 0 otherwise. So V_r^n, Dl_r^n and V_(r+1)^n tend to 0, as they should. Hence G^n and E^n converge. Since |(I-2E^n)^-1| <= 1, N^n converges to N of the limit data. By independence the limit does not depend on the subsequence. QED

**The family.** Choose c° by Lemma 6(b) for al = c_1, be = c_k, with c° > c_1. This c° serves both for (P_+,P_-) and for the exchanged pair (P_-,P_+). For u in [0,1] put c\*(u) = (1-u)c° + u c_1, and

    N^u = N(c*(u); P_+,P_-)   for u in [0,1],       N^u = -N(c*(|u|); P_-,P_+)   for u in [-1,0].

At u = 0 both definitions give N_1, because the right side of (8) is odd in M. So N^u is well defined and continuous on 𝒫 x [-1,1].

**Lemma 8.** For all (P_+,P_-) in 𝒫 and u in [-1,1]:
(a) N^u is a Hermitian contraction on V with exactly p positive and q negative eigenvalues.
(b) tr N^u <= p - q at u = -1 and tr N^u >= p - q at u = 1.
(c) If tr N^u = p - q, let D = X M X\* - Y W_V N^u W_V\* Y\*, where M and N^u are extended by 0 on the orthogonal complement of V. Then tr A'D <= sum_(j<=m) s_j(A') sigma_j for every Hermitian d x d matrix A' with spreads s_j(A').

*Proof.* (a) is Lemma 1, applied to the exchanged pair if u < 0.

(b) By (3), c\*(1) = c_1 <= gam_1, so Lemma 6(a) applies. For u = 1 it gives tr N^1 >= p - q. For u = -1 it gives -tr N^(-1) >= q - p.

(c) In the frames x_i = Xv_i, y_i = Yw_i, D is D(M,N^u). If u >= 0, Lemma 5 applies to D. If u < 0, then -D = D(-M,-N^u), and -N^u = N(c\*(|u|);P_-,P_+) has trace q - p = tr(-M). So Lemma 5 applies to -D. In both cases the positive eigenvalues lambda_j of D and mu_j of -D satisfy the two conclusions of Lemma 5, which are symmetric in lambda and mu. D has exactly m of each. Let a'_1 >= ... >= a'_d be the eigenvalues of A'. As d >= 2k >= 2m, there is t with a'_(d+1-m) <= t <= a'_m. As tr D = 0, applying (F2) to the positive and to the negative part of D gives

    tr A'D = tr (A'-t)D <= sum_(j<=m) (a'_j - t)lambda_j + sum_(j<=m) (t - a'_(d+1-j)) mu_j.

Both sequences of coefficients are nonnegative and non-increasing in j. By Abel summation and Lemma 5 we may replace lambda_j and mu_j by tau_j. The result is at most sum_(j<=m) (a'_j - a'_(d+1-j)) tau_j, and tau_j <= sigma_j by (3). QED

## 6. Proof of Theorem 1

Let f_1..f_k and e_1..e_k be orthonormal eigenvectors of H and K for eta_1..eta_k and kap_1..kap_k. For a set I of indices write H_I = span{f_i : i in I} and K_I = span{e_i : i in I}. Let S_+ = {s_1 < ... < s_p} and S_- = {t_1 < ... < t_q}, with s_p < t_1 if q >= 1. (The indexed s_j here are indices; spreads appear only in the final bounds.) Define subsets of Gr(p,k) and Gr(q,k):

    Sig_+ = {P : dim(P n H_[1,s_j]) >= j, all j},           Om_+ = {E : dim(E n K_[s_j,k]) >= p+1-j, all j},
    Sig_- = {P : dim(P n H_[t_j,k]) >= q+1-j, all j},       Om_- = {E : dim(E n K_[1,t_j]) >= j, all j}.

These are the Schubert varieties of (F4). For Sig_+, Om_+ take S = S_+ and the flags F_i = H_[1,i], G_i = K_[k+1-i,k]. For Sig_-, Om_- take S = {k+1-t_q < ... < k+1-t_1} and the flags F_i = H_[k+1-i,k], G_i = K_[1,i]. So the intersection numbers [Sig_+].[Om_+] and [Sig_-].[Om_-] are both 1.

### 6.1 The case q >= 1

Let Z = Sig_+ x Sig_-. If (P_+,P_-) is in Z, then P_+ is contained in H_[1,s_p] and P_- in H_[t_1,k]. These are orthogonal since s_p < t_1. So Z is a subset of 𝒫, and section 5 applies on Z. Define

    Phi : Z x [-1,1] -> G = Gr(p,k) x Gr(q,k),     Phi(P_+,P_-,u) = (E_+, E_-),

where E_+ and E_- are the spans of the eigenvectors with positive and with negative eigenvalue of the operator W_V N^u W_V\*, which acts on CV in C^k. By Lemma 8(a) their dimensions are p and q. By compactness and Lemma 7 the nonzero eigenvalues stay away from 0. So Phi is continuous.

**Step 1. There are (P_+,P_-) in Z and u in [-1,1] with tr N^u = p - q, E_+ in Om_+ and E_- in Om_-.**

Let n = dim Z, which by (F4) is the codimension of Om := Om_+ x Om_- in G.

*Phi(.,u) is homotopic to the inclusion i : Z -> G for every u.* Moving u to 0 gives a homotopy to Phi(.,0). At u = 0 the operator is W_V N_1 W_V\*, with N_1 given by (8). For t in [0,1) replace C by C_t = (1-t)C + tI, keeping Z fixed, and form V, gam_i(t), W_(V,t) and N_(1,t) with C_t. The matrix N_(1,t) corresponds to the drops Dl_r = g_r. So it is continuous in (P_+,P_-,t): by (9), G = z_1 P - sum_r g_r chi_(r+1)P chi_(r+1), and g_r -> 0 where eigenvalues merge. By Lemma 1 it has signature (p,q) on V and |N_(1,t)| <= 1. All gam_i(t) are in [(1-t)c_1 + t, (1-t)c_k + t]. So the ratios in (8) tend to 1 uniformly on Z as t -> 1. Hence N_(1,t)^-1 -> M and N_(1,t) -> M uniformly, and W_(V,t) tends uniformly to the inclusion of V. So the homotopy extends continuously to t = 1, where E_+ = P_+ and E_- = P_-.

*Conclusion of Step 1.* Let Q = Z x [-1,1], let T = Phi^-1(Om), a compact set, and let f = tr N^u - (p - q), a continuous function on Q. Suppose f has no zero on T. Then T is the disjoint union of the compact sets T_1 = T n {f < 0} and T_2 = T n {f > 0}. By Lemma 8(b), T_1 does not meet Z x {1} and T_2 does not meet Z x {-1}. Take the class om in H^(2n)(G, G\Om) of (F5)(b). Its pull-back Phi\*om lies in H^(2n)(Q, Q\T). By (F5)(c) it is the sum of the images of classes w_i in H^(2n)(Q, Q\T_i), i = 1, 2. Let w'_i be the image of w_i in H^(2n)(Q). The restriction of w'_1 to Z x {1} is 0, because Z x {1} lies in Q\T_1. Restriction to a slice is an isomorphism H^(2n)(Q) -> H^(2n)(Z). So w'_1 = 0. In the same way, with the slice Z x {-1}, w'_2 = 0. So the image of Phi\*om in H^(2n)(Q) is 0. But its restriction to Z x {0}, paired with [Z], equals the pairing of i\*om with [Z], by the homotopy. That is the intersection number [Z].[Om] = 1 in G, the product of the two numbers above. This is a contradiction. So f has a zero on T.

**Step 2. The inequality.** Take (P_+,P_-,u) as in Step 1, and M, V, W_V, D as in Lemma 8(c). Put N = W_V N^u W_V\*, a Hermitian contraction on C^k with tr N = p - q, positive on E_+, negative on E_-, and 0 on the rest.

*The H side.* By (F1), P_+ in Sig_+ gives lambda_j(H compressed to P_+) >= eta_(s_j), since P_+ contains a j-dimensional subspace of H_[1,s_j]. P_- in Sig_- gives lambda_j(H compressed to P_-) <= eta_(t_j), since P_- has a subspace of dimension q+1-j in H_[t_j,k]. So

    tr HM >= sum_(S_+) eta_i - sum_(S_-) eta_i.                                                          (10)

*The K side.* In the same way E_+ in Om_+ gives lambda_j(K compressed to E_+) <= kap_(s_j), and E_- in Om_- gives lambda_j(K compressed to E_-) >= kap_(t_j). As s_p < t_1, there is a number th with kap_(t_1) <= th <= kap_(s_p). Then kap_(s_j) - th >= 0 and th - kap_(t_j) >= 0 for all j. Let nu_1 >= ... >= nu_p be the positive eigenvalues of N, all in (0,1], and N_+ the positive part of N. By (F2) on E_+,

    tr (K - th)N_+ <= sum_j nu_j (lambda_j(K compressed to E_+) - th) <= sum_j nu_j (kap_(s_j) - th) <= sum_j (kap_(s_j) - th).

Let N_- >= 0 be the negative part, N = N_+ - N_-. Its eigenvalues on E_- are also in (0,1]. The eigenvalues of th - K compressed to E_- are, in decreasing order, th - lambda_(q+1-j)(K compressed to E_-) <= th - kap_(t_(q+1-j)). So in the same way tr (th - K)N_- <= sum_j (th - kap_(t_j)). Adding,

    tr KN - th(p - q) = tr (K - th)N <= sum_(S_+) kap_i - sum_(S_-) kap_i - th(p - q).                    (11)

*End.* By (10), (11), H = X\*AX, K = Y\*AY and Lemma 8(c) with A' = A,

    sum_(S_+) Delta_i - sum_(S_-) Delta_i <= tr HM - tr KN = tr A(XMX* - YNY*) = tr AD <= sum_(j<=m) s_j sigma_j.

### 6.2 The case q = 0

Here m = p. For V in Sig_+ consider CV in Gr(p,k). The map V -> CV is homotopic to the inclusion of Sig_+ through V -> C_t V, 0 <= t <= 1, as each C_t is invertible. If CV were never in Om_+, the class om of Om_+ would pull back to 0. This contradicts [Sig_+].[Om_+] = 1. So there is V in Sig_+ with CV in Om_+. Take M = proj(V) and N = proj(CV). As before tr HM >= sum_(S_+) eta_i, and tr KN <= sum_(S_+) kap_i. With the principal vectors of V, D = XMX\* - YNY\* = sum_i (x_i x_i\* - y_i y_i\*). The planes span{x_i,y_i} are mutually orthogonal, and in each of them the eigenvalues are ±tau_i. So D has positive eigenvalues tau_1..tau_m, and so does -D. The computation in the proof of Lemma 8(c) gives tr AD <= sum_(j<=m) s_j sigma_j. QED (Theorem 1)

## 7. Proofs of the corollaries

**Corollary 1.** Choose indices of m largest |Delta_i|, m <= 2. Drop those with Delta_i = 0. Let S_+ and S_- be the sets of the remaining indices with Delta_i > 0 and Delta_i < 0. They have at most two elements together, so one of the two orders in Theorem 1 holds. The left side of (1) equals that of (2), with m' <= m elements, and the right side of (1) does not decrease with m because all terms are nonnegative. QED

**Corollary 2.** For r >= 0 let S_+(r) = {i : w_i > r}, S_-(r) = {i : w_i < -r} and m(r) = |S_+(r)| + |S_-(r)|. By the hypothesis on w, Theorem 1 applies to these sets for every r. We have w_i = integral over r >= 0 of (1[w_i > r] - 1[w_i < -r]) dr. So

    sum_i w_i Delta_i <= integral of sum_(j<=m(r)) s_j sigma_j dr = sum_j s_j sigma_j |{r >= 0 : m(r) >= j}| = sum_j s_j sigma_j |w|_j,

as m(r) >= j exactly when |w|_j > r. QED

**Corollary 3.** If the list of signs changed at most once, the argument for Corollary 1 would apply and give (1). A list with two sign changes has at least three entries. QED

## 8. Remarks

**What is open.** The conjecture (1) for k >= 4 and m >= 3 when the selected nonzero changes have at least two sign changes. This paper neither proves nor refutes any such case.

**Where one sign change is used.** First, P_+ and P_- are orthogonal because they lie in complementary spectral subspaces of H. Secondly, N has eigenvalues of modulus less than 1 in general. In (11) this costs nothing because a single number th separates the selected kap_i with index in S_+ from those with index in S_-. For a pattern such as (+,-,+) no such number exists in general, and the argument does not apply.

**What is not used.** No simplicity of eigenvalues, no gap condition, and no assumption that one of the subspaces is invariant.

## References

1. A. V. Knyazev and M. E. Argentati, Majorization for changes in angles between subspaces, Ritz values, and graph Laplacian spectra, SIAM J. Matrix Anal. Appl. 29(1), 15-32, 2006/07, doi:10.1137/060649070. arXiv:math/0508591. Theorem number from arXiv version 3.
2. A. V. Knyazev and M. E. Argentati, Rayleigh-Ritz majorization error bounds with applications to FEM, SIAM J. Matrix Anal. Appl. 31(3), 1521-1537, 2010, doi:10.1137/08072574X. arXiv:math/0701784. Statement numbers from arXiv version 6.
3. P. Massey, D. Stojanoff and S. Zarate, Absolute variation of Ritz values, principal angles and spectral spread, SIAM J. Matrix Anal. Appl. 42(4), 1506-1527, 2021, doi:10.1137/20M1386906. arXiv:2012.09018. Theorem number from version 2.
4. Y. Fang, Sharp spectral-spread bounds for changes in Ritz values, preprint, 27 November 2026, [doi:10.5281/zenodo.24591352](https://doi.org/10.5281/zenodo.24591352).
5. R. A. Horn and C. R. Johnson, Matrix Analysis, second edition, Cambridge University Press, 2013.
6. J. A. Tropp, [ACM 204: Matrix Analysis](https://tropp.caltech.edu/notes/Tro22-Matrix-Analysis-LN.pdf), Caltech lecture notes, 2022.
7. W. Fulton, Young Tableaux, Cambridge University Press, 1997.
8. D. Anderson and W. Fulton, Equivariant Cohomology in Algebraic Geometry, Cambridge University Press. Section numbers from the [draft of 31 August 2021](https://people.math.osu.edu/anderson.2804/ecag/bookECAG.2021.8.31.pdf); the ordinary statements are the non-equivariant case.
9. A. Hatcher, [Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002.
