# Partial subadditivity of quantum Tsallis entropy: 1 < q <= 2 and all integers q

Status: reviewed by AI only (final review by GPT Sol; see PROVENANCE.md); not peer reviewed; the claim, not each step, is checked in Lean (see lean/README.md). Finite dimensions throughout; r = q - 1 > 0.
This file proves 1 < q <= 2 and every integer q; the remaining case, non-integer q > 2, is proved in proof2.md.

Target. For a state rho on H1 (x) H2 with marginals rho1, rho2 and T >= 0 on H1,

  F_T(rho) := Tr T rho1 + Tr (T(x)I) rho^q - Tr T rho1^q - Tr (T (x) rho2^r) rho >= 0.     (P_q)

This is (q-1) times the conjectured trace.

**Theorem 1.** (P_q) holds for all dimensions, all rho and all T >= 0 when 1 < q <= 2.
**Theorem 2.** (P_q) holds for all dimensions, all rho and all T >= 0 when q >= 2 is an integer.
**Theorem 3.** (P_q) holds for every real q > 1, all dimensions and all rho when T commutes with rho1.

## 1. Reformulation (PROVED)

**Proposition A.** Fix r = q-1 > 0. (P_q) for all rho, T and all dimensions follows from

  L_r(w) := I + I_A (x) w_B^r - w_A^r (x) I_B - w^r >= 0  for every state w on A (x) B.        (L_r)

Conversely (P_q) in all dimensions gives L_r(w) >= 0 for every w (first full rank, then by continuity).

Proof. Let psi in H1 (x) H2 (x) C purify rho; put A = H2, B = C, w = rho_{2C}. By the Schmidt decomposition,
rho^r psi = rho_C^r psi and rho1^r psi = w^r psi. Hence
Tr(T(x)I)rho^q = <psi|T (x) rho_C^r|psi>, Tr T rho1^q = <psi|T (x) w^r|psi>,
Tr(T(x)rho2^r)rho = <psi|T (x) rho2^r|psi>, Tr T rho1 = <psi|T|psi>. So
F_T(rho) = <psi| T (x) L_r(w) |psi>, and T (x) L_r(w) >= 0.
Conversely, for full-rank w and a purifying H1 with dim H1 = rank w, Tr_1 (T (x) I)|psi><psi| runs over all
operators w^{1/2} S w^{1/2}, S >= 0, that is over all positive operators, as T varies. QED

## 2. Theorem 1: (L_r) for 0 < r <= 1 (PROVED)

**Lemma B.** For every r > 0 and every full-rank state w with a = w_A, b = w_B,
  w <= Z_r := ( I - a^r (x) I + I (x) b^r )^{1/r}.

Z_r is a function of the commuting operators a(x)I, I(x)b. It is positive definite, as a <= I and b > 0.

Proof. Use product eigenbases of a, b with eigenvalues a_j, b_k. Write w = sum_i |M_i><M_i|, M_i matrices with
entries (M_i)\_{jk}, so sum_i M_i M_i\* = diag(a) and sum_i M_i\* M_i = diag(b) (up to a complex conjugation that
does not affect a diagonal matrix). With G = (|M_1>, |M_2>, ...), w = GG\*, and w <= Z_r iff G\* Z_r^{-1} G <= I,
i.e. iff for each unit vector c the matrix M = sum c_i M_i satisfies
  sum_{jk} |M_jk|^2 / Z_r(a_j,b_k) <= 1.                                                      (1)
By Cauchy-Schwarz, MM\* <= diag(a) and M\*M <= diag(b). The first gives sum_k |M_jk|^2 <= a_j. The second gives
M = W diag(b)^{1/2} with ||W|| <= 1, so sum_k |M_jk|^2 / b_k = sum_k |W_jk|^2 <= 1.
Now Z_r^r = (1-a_j^r)\*1 + a_j^r\*(b_k/a_j)^r is a convex combination, and y -> y^{-1/r} is convex on (0,inf), so
  1/Z_r(a_j,b_k) <= (1 - a_j^r) + a_j^r \* a_j/b_k.
The left side of (1) is therefore at most sum_j [ (1-a_j^r) a_j + a_j^{r+1} ] = sum_j a_j = 1. QED

For 0 < r <= 1, x -> x^r is operator monotone (Loewner-Heinz, CITED), so w^r <= Z_r^r = I - a^r + b^r, which is
(L_r). For singular w use continuity in w (r > 0). With Proposition A this proves Theorem 1. QED

Where r <= 1 is used: only in the last step. Lemma B holds for all r > 0 but does not give w^r <= Z_r^r for r > 1.

## 3. Theorem 2: integer q >= 2 (PROVED, using standard S_q characters)

Let Z in C[S_q] be the average of all q-cycles; it is central and self-adjoint. On (H1 (x) H2)^{(x)q}, let S_q x S_q
permute the H1 factors and the H2 factors separately. Let Z_1, Z_2 be the actions of Z on the H1, H2 factors,
D = average of pi (x) pi over q-cycles pi, and Tbar = (1/q) sum_i T_i on the H1 factors. Put
  N = I - Z_1 - Z_2 + D.
For each q-cycle pi and each i (standard permutation trace identities):
 Tr rho^{(x)q} T_i = Tr T rho1;            Tr rho^{(x)q} T_i pi_1 = Tr T rho1^q;
 Tr rho^{(x)q} T_i pi_2 = Tr (T (x) rho2^{q-1}) rho;   Tr rho^{(x)q} T_i (pi(x)pi) = Tr (T(x)I) rho^q.
(The products with T_i in another order give the same values, being cyclic products or their adjoints.)
So F_T(rho) = Tr rho^{(x)q} Tbar N.

Tbar commutes with N, since Tbar is invariant under permutations of the H1 factors. Claim: N >= 0. Then
Tbar N >= 0 and F_T(rho) >= 0.

Proof of claim. Z_1, Z_2, D commute (Z is central, and D commutes with Z_1, Z_2). On the lambda (x) mu isotypic part
Z_1 = r_lambda, Z_2 = r_mu, and D has eigenvalues r_nu with nu a constituent of lambda (x) mu (diagonal action), where
r_lambda = chi_lambda(q-cycle)/dim lambda. By Murnaghan-Nakayama (CITED), r_lambda = 0 unless lambda is a hook
(q-k,1^k), and then r_lambda = (-1)^k / binom(q-1,k). We need e = 1 - r_lambda - r_mu + r_nu >= 0. Let
s = (-1)^{q-1} be the sign of a q-cycle.
- lambda trivial: nu = mu, e = 0. Same for mu trivial.
- lambda = sign: nu = mu', r_nu = s r_mu, e = (1-s)(1-r_mu) >= 0. Same for mu = sign.
- Neither one-dimensional (so q >= 3): |r_lambda|, |r_mu| <= 1/(q-1).
  * nu trivial: e >= 2 - 2/(q-1) >= 0.
  * nu = sign: since irreducible representations of S_q are self-dual, sign occurs in lambda (x) mu only if
    mu = lambda (x) sign = lambda', and then r_mu = s r_lambda. If s = 1, e >= 0 as in the trivial case. If s = -1,
    e = 1 - r_lambda + r_lambda - 1 = 0.
  * nu not one-dimensional: e >= 1 - 3/(q-1) >= 0 for q >= 4. For q = 3 all three are (2,1) with r = -1/2, e = 3/2.
QED

By linearity (P) also holds for f(t) = c_1 t + sum_{k>=2} c_k t^k, c_k >= 0 for k >= 2 and sum_{k>=2} c_k < infinity, in place of t^q
(with t f(1), f(t)/t in the matching places). This does not reach non-integer powers.

## 4. Theorem 3: T commuting with rho1, all q > 1 (PROVED)

By linearity, in a common eigenbasis, take T = |x><x| with rho1 x = p x, |x| = 1. Put A = <x|rho|x> on H2,
S = rho2, D = S - A >= 0, Tr A = p. With the isometry K = x (x) I, the trace Jensen inequality (CITED,
Hansen-Pedersen; it holds for any convex f and any isometry K, operator convexity is not needed; here f = t^q) gives Tr K* rho^q K >= Tr (K* rho K)^q = Tr A^q. So it is enough that
  p - p^q + Tr A^q - Tr A S^{q-1} >= 0.                                                       (2)

**Lemma C.** For A, D >= 0 with traces p, d and r > 0:  Tr A(A+D)^r - Tr A^{r+1} <= p (p+d)^r - p^{r+1}.
With p + d = 1 this is (2).

Proof. Restrict to the support of A+D. For s in (0,1] put S = A + sD > 0, eigenvalues l_i, t = Tr S = p + sd. Both sides
agree at s = 0 and are continuous, so compare s-derivatives. In the eigenbasis of S, with
k_ij = (l_i^r - l_j^r)/(l_i - l_j) > 0 when l_i != l_j and k_ij = r l_i^{r-1} when l_i = l_j,
  d/ds Tr A S^r = sum_ij A_ij D_ji k_ij.
Write A = S^{1/2} M S^{1/2}, sD = S^{1/2}(I-M)S^{1/2}, 0 <= M <= I, x_i = M_ii in [0,1]. Off-diagonal terms equal
-l_i l_j |M_ij|^2 k_ij / s <= 0. The diagonal gives (r/s) sum_i l_i^{r+1} x_i(1-x_i). As l_i <= t, this is at most
(r/s) t^r sum_i l_i x_i(1-x_i) <= (r/s) t^{r+1} X(1-X) with X = sum l_i x_i / t = p/t (concavity). Since
1 - X = sd/t, the bound equals r p d t^{r-1} = d/ds [p (p+sd)^r]. QED

## 5. The remaining case: non-integer q > 2, T not commuting with rho1

Equivalent to (L_r) for non-integer r > 1. It is proved in proof2.md.
