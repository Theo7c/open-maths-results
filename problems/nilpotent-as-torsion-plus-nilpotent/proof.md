# Nilpotent = torsion + nilpotent of bounded index, characteristic 0

Status: work in progress. AI-written and AI-reviewed (a Claude review and a GPT review, both found it sound); not peer reviewed; novelty not established. The theorem also has a [Lean proof](lean/README.md), partly by other routes. This text answers Open Question 2 of arXiv:2301.06106 v2,
using two CITED cases from that paper (k = 2; positive characteristic), which the Lean proof also proves. The case char F = 0, k >= 3 is proved here.

**Theorem.** Let F be a field, k >= 2, n >= 1, A in M_n(F) nilpotent. Then A = T + N with T^s = I for some s >= 1 and
N^k = 0 if and only if rank A >= n/k. For char F = 0, k >= 3, A in Jordan form, T and N can be taken rational.

**Necessity (PROVED, standard).** N^k = 0 gives dim ker N >= n/k, so rank N <= n - n/k. T is invertible, so
n <= rank A + rank N, hence rank A >= n/k.

**Sufficiency.** CITED: k = 2, any field: Theorem 3.14; char p, any k: Theorem 2.8
(both arXiv:2301.06106 v2; both are also proved in the Lean proof). From here **char F = 0 and k >= 3**. All claims below are PROVED here.

## 1. Reduction to one nonzero Jordan block
Let A have blocks J_{m_1},...,J_{m_q} with m_i >= 2 and z zero blocks. rank A = sum(m_i - 1) >= n/k > 0 gives q >= 1
and z <= sum(k(m_i-1) - m_i). Every term k(m_i-1) - m_i is >= 0. So the zeros can be shared out: s_i zeros to block i,
m_i + s_i <= k(m_i-1). A direct sum of torsion (resp. k-nilpotent) matrices is torsion (resp. k-nilpotent).
So it suffices to treat A = J_{r+1} + 0 of size n with r >= 1 and **r+1 <= n <= kr**.

## 2. The model
Choose integers k_1,...,k_r with 1 <= k_l <= k, k_1 >= 2, sum k_l = n. Basis: x_1..x_r (level 1) and, for each l,
w_{l,j} (level j), 2 <= j <= k_l. (Throughout, every formula or sum involving w_{l,j} runs only over 2 <= j <= k_l; a chain with k_l = 1 has only x_l.) Let C be a strictly lower triangular r x r matrix with nonzero subdiagonal. Put
- A x_i = sum_l C_{li} x_l;  A w_{l,k_l} = x_l;  A w_{l,j} = 0 for j < k_l.
- T x_i = sum_l C_{li} x_l + sum_{l,j} M^{(j)}\_{li} w_{l,j} (the M^{(j)}\_{li} are **free** scalars);
  T w_{l,j} = w_{l,j+1} for j < k_l;  T w_{l,k_l} = x_l.

**(a) A ~ J_{r+1} + 0.** im C = span(x_2..x_r) and x_1 = A w_{1,k_1} (k_1 >= 2), so im A = span(x_1..x_r). A acts there
as C, regular nilpotent. So rank A^j = r - j + 1 for 1 <= j <= r+1: one block of size r+1, all others of size 1.

**(b) N = A - T has N^k = 0.** N x_i is a combination of vectors of level >= 2; N w_{l,j} = -w_{l,j+1} or 0.
So N strictly raises the level, and levels lie in 1..k.

**(c) Characteristic polynomial.** det(λ - T) = det P(λ), where P is r x r with
P_{li} = λ^{k_l - 1}(λ δ_{li} - C_{li}) - m_{li}(λ), and m_{li}(λ) = sum_{j=2}^{k_l} M^{(j)}\_{li} λ^{j-2} is an
**arbitrary** polynomial of degree <= k_l - 2 (zero if k_l = 1).
Proof: Schur complement over F(λ). On W = span(w), T is a nilpotent shift, det(λ - T_WW) = λ^{n-r}, and the
x_l-coefficient of T_XW (λ - T_WW)^{-1} w_{l,j} is λ^{-(k_l - j + 1)}. Multiply row l by λ^{k_l - 1}; these factors
multiply to λ^{n-r}.

If C and the m's are block lower triangular for consecutive row blocks, det P is the product over diagonal blocks.
The link entry of C between blocks may be 1 and does not matter for det P.
**Goal:** det P = product of pairwise coprime polynomials λ^a ± 1. These are squarefree in char 0, so det P divides some
λ^s - 1, and Cayley-Hamilton gives T^s = I.

## 3. Three diagonal blocks (ε = +1 or -1 as we like)

**Block S(ρ), ρ odd, all k_l = k: det = λ^{kρ} - ε.** Write ρ = 2e+1 and use the space F[t]/(t^ρ) with basis
1,t,...,t^{2e}. J = multiplication by t (subdiagonal ones). Define S by
S(1) = γ t^{2e};  S(t^{2i}) = i t^{2i-1} for 1 <= i <= e;  S(t^{2i+1}) = (i - e) t^{2i} for 0 <= i <= e-1.
S is a weighted ρ-cycle, so det(x - S) = x^ρ - γ (-1)^e (e!)^2. Take γ = ε(-1)^e/(e!)^2: det(x - S) = x^ρ - ε.
*Claim [S, t^2] = J* (t^2 meaning multiplication).
On t^{2i}: S t^{2i+2} - t^2 S t^{2i} = (i+1)t^{2i+1} - i t^{2i+1} = t^{2i+1}; for i = 0 the term t^2·γt^{2e} is 0 when
e >= 1; for i = e it is 0 - e t^{2e+1} = 0 = t^{2e+1}. On t^{2i+1}: (i+1-e) - (i-e) = 1 times t^{2i+2}; for i = e-1 the
first term is S(0) = 0 and the second gives +t^{2e}, as needed. (e = 0: J = 0, S = γ, trivial.)
Since [J, t^2] = 0, exp(-μ t^2) S exp(μ t^2) = S + μJ. So **det(x - S - μJ) = x^ρ - ε for every μ.**
Take C = J on this block, M^{(2)} = S, other M = 0: P = λ^k - λ^{k-1}J - S, det P = (λ^k)^ρ - ε.

**Block B(ρ; a), 2 <= a <= k, lengths (a,1,...,1), C = subdiagonal ones: det = λ^{a+ρ-1} - ε.**
Free: m_{1ρ} = ε, the rest 0. Rows l >= 2 of P are -x_{l-1} + λx_l. Replacing the last column by P·(λ^{ρ-1},...,λ,1)^T
makes it (λ^{a+ρ-1} - ε, 0,...,0)^T; the cofactor is 1.

**Block B'(ρ; b), ρ >= 2, 2 <= b <= k, lengths (k,b,1,...,1), C = subdiagonal ones: det = λ^{k+b+ρ-2} + ε.**
Put e = ρ-1 >= 1, L = b+e-1. Replace the last column by P·(0,λ^{e-1},...,λ,1)^T; rows l >= 3 vanish there, and
det P = det [[λ^k - h1, -g], [-u, λ^L - h2]],
where h1 is any polynomial of degree <= k-2, u is λ^{b-1} + any polynomial of degree <= b-2,
g = sum_{i>=2} m_{1i} λ^{ρ-i} is any polynomial of degree <= k+e-3, and h2 may be any constant (use m_{2ρ}).
- b >= 3: h1 = 1, h2 = ε, u = λ^{b-1}, g = -ελ^{k-b+1} - λ^e. Degrees: k-b+1 <= k-2 <= k+e-3 and e <= k+e-3 as k >= 3.
  gu = -ελ^k - λ^L, and (λ^k - 1)(λ^L - ε) - gu = λ^{k+L} + ε.
- b = 2 (L = e+1): h1 = -ε, h2 = 0, u = λ - 1, g = ε(λ^L - 1)/(λ - 1), degree e <= k+e-3.
  (λ^k + ε)λ^L - ε(λ^L - 1) = λ^{k+L} + ε.
(g and u enter with product gu because (-g)(-u) = gu is subtracted.)

## 4. Assembly
Let D = n - r, 1 <= D <= (k-1)r, and r1 = ceil(D/(k-1)) - 1. Then 0 <= r1 <= r-1 and b := D - (k-1)r1 + 1 is in [2,k].
- r1 = 0: one block B(r; b), size b + r - 1 = n, det = λ^n - 1. T^n = I.
- r1 odd: S(r1) then B(r - r1; b). Sizes: k r1 + b + r - r1 - 1 = n.
- r1 even, >= 2: S(r1 - 1) then B'(r - r1 + 1; b). Sizes: k(r1-1) + k + b + (r - r1 + 1) - 2 = n.
In each case k_1 >= 2 and C is strictly lower triangular with nonzero subdiagonal, so (a)-(c) apply.
In the last two cases let α be the degree of the S block (kρ), β that of the other. If v_2(α) <= v_2(β) use λ^α - 1 and
λ^β + 1; otherwise λ^α + 1 and λ^β - 1. They are coprime: z^β = -1 forces v_2(ord z) = v_2(β)+1, while z^α = 1 forces
v_2(ord z) <= v_2(α); symmetric otherwise. So T has finite order. ∎

## 5. Worked example k = 3, A = J_3 + 0_3 (checked by hand)
Basis x1,w12,w13,x2,w22,w23.  A: w13→x1→x2→0, w23→x2, w12,w22→0 (rank 2, A^2 ≠ 0, A^3 = 0: J_3 + 0_3).
T: x1→x2+w12, w12→w13→x1, x2→-w22, w22→w23→x2.  N = A-T: x1→-w12, w12→-w13, w13→0, x2→w22, w22→-w23, w23→0, so N^3=0.
T^3 = -1 on x2,w22,w23, and T^3 x1 = x1 - w23, so T^6 x1 = x1 - w23 + w23 = x1; T^6 commutes with T and
x1, w12, w13 lie in the T-span of x1 and x2, so T^6 = I.

## 6. Remarks
- T and N are rational, and nilpotent matrices over a division ring have a Jordan form (cited in the source), so the
  char 0, k >= 3 argument also applies over division rings of characteristic 0 (using the central copy of Q, which contains all coefficients of the construction).
- The S-block needs e! invertible; k >= 3 is used in the degree bounds for B'.

## 7. Hand checks of the other block types (k = 3)
- S(3): e = 1, γ = -ε, S + μJ = [[0,-1,0],[μ,0,1],[γ,μ,0]]: trace 0, sum of principal 2-minors μ - μ = 0, det = -γ = ε. So x^3 - ε.
- B'(2;2): det [[λ^3+ε, -ε(λ+1)],[-(λ-1), λ^2]] = λ^5 + ελ^2 - ε(λ^2-1) = λ^5 + ε.
- B'(2;3): det [[λ^3-1, (ε+1)λ],[-λ^2, λ^3-ε]] = λ^6 - (ε+1)λ^3 + ε + (ε+1)λ^3 = λ^6 + ε.
