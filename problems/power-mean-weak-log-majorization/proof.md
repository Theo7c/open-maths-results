# Monotonicity of negative-order Lim-Palfia power means under weak log-majorization

Status: paper proof, reviewed by AI only (see PROVENANCE.md). The theorem is also [proved in Lean](lean/README.md), by a different argument from the one written here; the written argument itself has not been checked in Lean. Not human-peer-reviewed. Novelty is not established; the monotone convergence was announced without proof in S. Kim's ICIAM 2023 abstract (see Remarks).

**Theorem.** Let A_1..A_n be positive definite m x m matrices, w positive probability weights, t in [-1,0). For 0 < p <= q and every k = 1..m,
 prod_{i<=k} lambda_i^down( P_t(w;A^q)^{1/q} ) <= prod_{i<=k} lambda_i^down( P_t(w;A^p)^{1/p} ).
This is the statement left open in Jeong-Kim, ELA 39 (2023) 607-620, Remark 3.11.

## Notation and cited facts
For t in [-1,0) the Lim-Palfia mean is P_t(w;A) = P_{-t}(w;A^{-1})^{-1}, where A^{-1} = (A_1^{-1},..,A_n^{-1}); A^p = (A_1^p,..,A_n^p); lambda_i^down are the eigenvalues in decreasing order. s = -t in (0,1], B_j = A_j^{-1}. For s in (0,1], P_s(B) is the unique X > 0 with X = sum w_j X #_s B_j, X #_s B = X^{1/2}(X^{-1/2}BX^{-1/2})^s X^{1/2}. g_k(Z) = sum of the k smallest eigenvalues of log Z.
- (F1) CITED, Lim-Palfia (J. Funct. Anal. 262 (2012)): existence, uniqueness, congruence invariance P_s(CBC*) = C P_s(B) C*, homogeneity.
- (F2) CITED, textbook: x^s (0<s<=1) and log are operator monotone; x log x is operator convex; #_s is jointly monotone, and X #_s B = B #_{1-s} X.
- (F3) CITED, Hiai-Petz, "The Golden-Thompson trace inequality is complemented", Linear Algebra Appl. 181 (1993) 153-185: for positive definite A, Q and p > 0,
 (1/p) Tr A log(A^{p/2} Q^p A^{p/2}) >= Tr A (log A + log Q).
 This is the RIGHT-hand inequality of eq. (1.6) in E. A. Carlen, E. H. Lieb, "Some trace inequalities for exponential and logarithmic functions", arXiv:1709.05450, Bull. Math. Sci. 9 (2019), no. 2, 1950008, which attributes both sides to Hiai-Petz: for all X, Y > 0 and all p > 0,
 (1/p) Tr[X log(Y^{p/2} X^p Y^{p/2})] <= Tr[X(log X + log Y)] <= (1/p) Tr[X log(X^{p/2} Y^p X^{p/2})].
 We use it with X = A, Y = Q. Read in Carlen-Lieb (journal version); the 1993 original was not opened.

## Step 0. Reduction to a derivative
Since P_t(A^p) = P_s(B^p)^{-1}, the theorem says that for each k
 phi(r) = (1/r) g_k(P(r)), P(r) := P_s(B_1^r,..,B_n^r), is nondecreasing on r > 0.
Step 1 shows that P(r) is smooth. g_k(Z) is the minimum of Tr Pi log Z over rank-k orthogonal projections Pi, so phi(r) = min_Pi h(r,Pi) with h(r,Pi) = (1/r) Tr Pi log P(r). The set of rank-k projections is compact, and h is C^1 in r uniformly over it: h and dh/dr are jointly continuous in (r,Pi), hence bounded and uniformly continuous for r in compact intervals. Danskin's theorem therefore applies: phi is continuous and has a right derivative everywhere, equal to the minimum of dh/dr over ALL minimisers Pi at that r. Ties lambda_k = lambda_{k+1} (k-th and (k+1)-th smallest eigenvalues) are allowed: there are then many minimisers, and (*) below is proved for each of them. A continuous function with nonnegative right derivative is nondecreasing. Replacing B by B^{r0} (phi_B(r0 x) = phi_{B^{r0}}(x)/r0), it is enough to treat r = 1.

Write P = P(1). A minimiser Pi is a projection onto a span of eigenvectors for k smallest eigenvalues, so it commutes with P. Hence Tr Pi (d/dr log P(r)) = Tr Pi P^{-1} P'(1) = Tr Pi K with
 K := P^{-1/2} P'(1) P^{-1/2}.
So we must prove, for every such Pi,
 (*) Tr Pi K >= Tr Pi log P.

**Normalisation.** Let c be the k-th smallest eigenvalue of P. Replacing every B_j by B_j/c replaces P(r) by c^{-r}P(r) and phi by phi - k log c, so assume c = 1. Then H := Pi log P <= 0, H = Pi H Pi, and P = e^H on ran Pi while P >= I on ran Pi^perp. Therefore P >= e^H.

## Step 1. The linearised equation
Put D_j = P^{-1/2}B_jP^{-1/2}; then sum w_j D_j^s = I. By congruence invariance Q(r) := P^{-1/2}P(r)P^{-1/2} solves Q = sum w_j Q #_s D_j(r), D_j(r) = P^{-1/2}B_j^r P^{-1/2}, Q(1) = I, Q'(1) = K. Differentiating,
 (I - T) K = sum w_j L_j[E_j],
where
- T[Z] = sum w_j d/dX (X #_s D_j)|_{X=I}[Z];
- L_j = Frechet derivative of x -> x^s at D_j;
- E_j = D_j'(1) = P^{-1/2} B_j log B_j P^{-1/2} = D_j^{1/2} log(D_j^{1/2} P D_j^{1/2}) D_j^{1/2}. (With R = D_j^{1/2}P^{1/2}, B_j = R*R, and R f(R*R) = f(RR*) R; here P^{-1/2}B_j log(B_j)P^{-1/2} = P^{-1/2}R* log(RR*) R P^{-1/2}.)

Facts:
- (a) T is a positive map, because #_s is monotone in X. From X #_s D = D #_{1-s} X, in an eigenbasis of D (eigenvalues d_i, a_i = 1/d_i) the j-th part of T is the entrywise multiplier (a_i^{1-s} - a_l^{1-s})/(a_i - a_l), real and symmetric (the prefactors d_i^{1/2}d_l^{1/2}a_i^{1/2}a_l^{1/2} cancel). So T is self-adjoint for the trace inner product.
- (b) T[I] = (1-s) sum w_j D_j^s = (1-s) I. By the Russo-Dye theorem a positive map on matrices attains its operator norm at the identity, ||T|| = ||T[I]||, so ||T|| = 1-s < 1, I - T is invertible, and Psi := (I-T)^{-1} = sum_n T^n is positive, self-adjoint, with Psi[I] = I/s.

Invertibility (at every r, by the same computation) and the implicit function theorem give a smooth local solution, equal to P(r) by uniqueness. So P(r) is smooth.

Let M := Psi[Pi]. Since 0 <= Pi <= I, 0 <= M <= I/s, and
 Tr Pi K = Tr Pi Psi[sum w_j L_j[E_j]] = sum w_j Tr M L_j[E_j].

## Step 2. Truncation
P >= e^H, log is operator monotone and L_j is a positive map (x^s is operator monotone). With
 E_j^H := D_j^{1/2} log(D_j^{1/2} e^H D_j^{1/2}) D_j^{1/2}
we get E_j >= E_j^H and Tr Pi K >= sum w_j Tr M L_j[E_j^H].

## Step 3. Split off H = 0
Let E_j^0 = D_j log D_j.
- L_j[E_j^0] = s D_j^s log D_j = D_j^s log D_j^s, and operator Jensen for x log x gives sum w_j D_j^s log D_j^s >= (sum w_j D_j^s) log(sum w_j D_j^s) = 0. As M >= 0, sum w_j Tr M L_j[E_j^0] >= 0.
- H <= 0 gives E_j^0 - E_j^H >= 0, hence L_j[E_j^0 - E_j^H] >= 0. As M <= I/s and Tr L_j[Z] = s Tr D_j^{s-1} Z,
 Tr M L_j[E_j^0 - E_j^H] <= Tr D_j^{s-1}(E_j^0 - E_j^H) = Tr D_j^s ( log D_j - log(D_j^{1/2} e^H D_j^{1/2}) ).

Hence Tr Pi K >= sum w_j Tr D_j^s ( log(D_j^{1/2} e^H D_j^{1/2}) - log D_j ).

## Step 4. Hiai-Petz
(F3) with A = D_j^s, p = 1/s, Q^p = e^H reads
 s Tr D_j^s log(D_j^{1/2} e^H D_j^{1/2}) >= Tr D_j^s ( s log D_j + s H ).
Divide by s and sum:
 Tr Pi K >= sum w_j Tr D_j^s H = Tr H = Tr Pi log P.
This is (*). QED

## Remarks
- k was arbitrary. For k = m, H = log P after normalisation and M = I/s; for k = 1, H = 0 and Hiai-Petz is not used.
- With Jeong-Kim's limit (p -> 0 gives the log-Euclidean mean), P_t(A^p)^{1/p} increases to the log-Euclidean mean in the weak log-majorization sense as p decreases to 0, for t in [-1,0).
- Prior announcement: S. Kim's ICIAM 2023 abstract (talk 03621, https://iciam2023.org/registered_data?id=00484) announced this monotone convergence without proof; the journal paper (Jeong-Kim, Remark 3.11) still lists the inequality as open. Any statement about novelty must cite it.
- Not claimed: anything for t > 0, log-majorization (determinants differ in general), infinite dimensions, or novelty (see PRIOR-ART.md).
