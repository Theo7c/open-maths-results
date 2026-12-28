# Initial degrees of symbolic powers: Questions 4.6 and 4.7 of arXiv:2612.31989v1

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). [Theorem A](lean-theorem-a/README.md) and [Theorem B](lean/README.md) are Lean-verified; the Lean proof of Theorem A differs from the one below in several places. Theorem 1 as worded, the corollary in section 4 and the computed checks are not in Lean. Not peer reviewed. Novelty and priority are not established.

Setting (as in the paper): S = k[x_0..x_N], k perfect, I a proper nonzero graded ideal,
I^(n) = ⋂_{P ∈ Ass(I)} (I^n S_P ∩ S) (associated primes, embedded ones included), I^(n) = S for n ≤ 0,
α = least degree of a nonzero form.

**Theorem A (Q4.7: yes). PROVED.** Put A = max(1, N−1). Then α(I^(n−A)) < α(I^(n)) for every such I and every n ≥ 1.
In particular Q4.6 (A = 1) holds when N ≤ 2.

**Theorem B (Q4.6: no for N ≥ 3 in every characteristic p > 0). PROVED.** Let N ≥ 3, r = N−1, k any field of
characteristic p, q ≥ r a power of p, e ≥ q. In S = k[x,y_1..y_r,w] let P = (x,y_1..y_r) and
I = (x w^{re−1} + y_1^e⋯y_r^e, y_1^{eq}, …, y_r^{eq}) S_P ∩ S. This is P-primary and
α(I^(n)) = q⌈n/r⌉ for all n ≥ 1.
So α(I^((m−1)r+1)) = … = α(I^(mr)) for every m: no constant A < N−1 works, even for large n. Hence A = N−1 in
Theorem A is best possible for N ≥ 3, p > 0.

*Check by hand (N = 3, p = 2).* f = xw³+y²z², I = (f, y⁴, z⁴)S_P ∩ S. w⁶x² = f² + y⁴z⁴ ∈ I², so x² ∈ I^(2). I has no
linear form (Theorem B), so α(I) = α(I^(2)) = 2.

## 1. Local theorem
**Theorem 1. PROVED.** Let char k = p, P a prime of S, R = S_P, 𝔪 = PR, D = dim R ≥ 2, R/𝔪 infinite. Let J ⊆ 𝔪 be an ideal,
H ∈ R, q a power of p (q = 1 allowed), n ≥ 1, H^q ∈ J^n. Then H^{q−1}∂H ∈ J^{n−D+1} for every k-derivation ∂ of R.

*(a) Trace maps.* R/𝔪 is separable over the perfect field k, so a regular system of parameters z_1..z_D of R extends by
elements z_{D+1}..z_M of R (M = N+1) to a system whose differentials are a basis of Ω_{R/k}. Then R is essentially étale over
k[z_1..z_M], so for Q = p^a, R is free over R^Q on the monomials z^b, 0 ≤ b_i < Q [CITED, standard: p-bases, Matsumura
*Commutative Ring Theory* §26]. Let ∂_1..∂_M be the dual derivations; they span Der_k(R). Let κ_a(g) be the Q-th root of the
coefficient of (z_1⋯z_M)^{Q−1} in g. Then κ_a is additive, κ_a(c^Q g) = c κ_a(g), and κ_a = κ_1∘κ_{a−1}.

*(b) Formula.* For h ∈ R, Z_j = ∏_{i≠j} z_i:  κ_a(h^{Q−1} ∂_j h · Z_j^{Q−1}) = ∂_j h.
Case a = 1. Let X = h^{p−1}∂_j h = Σ c_b^p z^b. Multiplying by Z_j^{p−1}, a term with some b_i > 0 (i ≠ j) becomes a p-th power
times a monomial with z_i-exponent b_i − 1 ≠ p−1, so κ_1 gives c_b for b = (p−1)ε_j. Differential identity: for any derivation D of a ring of
characteristic p, D^{p−1}(h^{p−1}Dh) = h^{p−1}D^p h − (Dh)^p. Proof: over Z, for independent symbols h_0, h_1, … with D h_i = h_{i+1},
D^p(h_0^p) = Σ p!/(a_1!⋯a_p!) · h_{a_1}⋯h_{a_p} over ordered a ∈ N^p with Σa_i = p. Dividing by p gives D^{p−1}(h_0^{p−1}h_1) as an
integral differential polynomial. Grouping terms by the multiset of the a_i, the coefficient (p!/∏a_i!)·(number of orderings)/p is
divisible by p except when one a_i = p (coefficient 1, term h^{p−1}D^p h) or all a_i = 1 (coefficient (p−1)! ≡ −1, term (Dh)^p). Reducing
mod p and specialising h_i = D^i h gives the identity. (Compare Katz, *Nilpotent connections*, Theorem 7.2, eq. 7.2.3, the Cartier
identity.) Here D = ∂_j and ∂_j^p = 0. The left side is (p−1)! Σ_{b_j=p−1} c_b^p z^{b−(p−1)ε_j}
with (p−1)! = −1. Comparing coefficients of 1, c_{(p−1)ε_j} = ∂_j h.
Induction: Q−1 = p(Q/p −1) + (p−1), so κ_1 sends the argument for a to the argument for a−1.

*(c) Consequence.* Let F = H^q, Q ≥ q. Since q(Q−1) + q − 1 = Q(q−1) + Q − 1,
κ_a(F^{Q−1}·H^{q−1}∂_j H·Z_j^{Q−1}) = H^{q−1}κ_a(H^{Q−1}∂_jH·Z_j^{Q−1}) = H^{q−1}∂_j H.

*(d) J 𝔪-primary.* We may take ∂ = ∂_j. As D ≥ 2, some parameter z_i (i ≤ D, i ≠ j) divides Z_j, and z_i^c ∈ J for some c, so
Z_j^{Q−1} ∈ J^{⌊(Q−1)/c⌋}. As the residue field is infinite, J has a reduction 𝔞 with D generators and J^{m+g} ⊆ 𝔞^m for a
fixed g and all m ≥ 0 [CITED: Huneke–Swanson, §8.3]. So the argument of κ_a in (c) lies in 𝔞^m with
m = n(Q−1) + ⌊(Q−1)/c⌋ − g ≥ nQ for Q large. A monomial of degree ≥ nQ in the D generators with exponents b_i has
Σ⌊b_i/Q⌋ ≥ (nQ − D(Q−1))/Q > n − D, so it is a multiple of the Q-th power of an element of 𝔞^{n−D+1}. Applying κ_a,
H^{q−1}∂_jH ∈ 𝔞^{n−D+1} ⊆ J^{n−D+1}.

*(e) General J.* For T ≥ 1, J_T = J + 𝔪^T is 𝔪-primary and H^q ∈ J_T^n. By (d), H^{q−1}∂H ∈ J_T^{n−D+1} ⊆ J^{n−D+1} + 𝔪^T
for all T; Krull's intersection theorem finishes. (If n−D+1 ≤ 0 there is nothing to prove.) ∎

**Lemma 2 (D = 1). PROVED.** If dim R = 1 and H^q ∈ J^n, 0 ≠ J ⊆ 𝔪, then H^{q−1}∂H ∈ J^{n−1}. R is a DVR; let v(J) = c ≥ 1.
v(∂H) ≥ v(H) − 1, so v(H^{q−1}∂H) ≥ q v(H) − 1 ≥ cn − 1 ≥ c(n−1). ∎

## 2. Proof of Theorem A
Characteristic 0: A = 1 works [CITED: arXiv:2612.31989v1, last appendix, "Strict Increase of Initial Degrees": derivations map
I^(n) to I^(n−1), plus Euler], and I^(n−A) ⊇ I^(n−1).
Let char k = p. If 𝔫 = (x_0..x_N) ∈ Ass(I), then I^(n) = I^n and α(I^n) = nα(I) (S is a domain), strictly increasing.
Otherwise every P ∈ Ass(I) has 1 ≤ D = ht P ≤ N, and S_P/PS_P has transcendence degree ≥ 1 over k, so it is infinite.
Let F ∈ I^(n) be a form of degree d = α(I^(n)) ≥ 1. Write F = H^q with q the largest power of p for which F is a q-th power in S.
k is perfect and H is not a p-th power, so ∂H ≠ 0 for some ∂ = ∂/∂x_i. L = H^{q−1}∂H is a nonzero form of degree d−1.
For each P ∈ Ass(I), H^q ∈ I^nS_P, so L ∈ I^{n−max(1,D−1)}S_P by Theorem 1 or Lemma 2. Since max(1,D−1) ≤ A, L ∈ I^(n−A).
So α(I^(n−A)) ≤ d−1. ∎

## 3. Proof of Theorem B
Put Y = y_1⋯y_r and f = xw^{re−1} + Y^e, a form of degree re. The ideal 𝔧 = (f, y_j^{eq})S_P is PS_P-primary (w is a unit), so I is
P-primary and I^(n) = 𝔧^n ∩ S.
I is homogeneous: in S[1/w] the elements f, y_1^{eq}, …, y_r^{eq} form a regular sequence with radical P·S[1/w] (there x is, up to the
unit w^{re−1}, equal to f − Y^e), so the ideal J_0 they generate in S[1/w] is P-primary and I = J_0 ∩ S, the saturation of
(f, y_j^{eq}) by w. A saturation of a homogeneous ideal by a form is homogeneous.

*Upper bound.* ±w^{q(re−1)}x^q = ±f^q ± Y^{eq}, with f^q ∈ 𝔧^q ⊆ 𝔧^r and Y^{eq} = ∏y_j^{eq} ∈ 𝔧^r. So x^q ∈ I^(r),
x^{qm} ∈ I^(rm), and α(I^(n)) ≤ q⌈n/r⌉.

*Lower bound.* Let K = k(w). S_P is a localisation of K[f, y_1..y_r] at (f, y_1..y_r), where x = w^{−(re−1)}(f − Y^e). There 𝔧^n is a
monomial ideal, primary to (f,y), so 𝔧^n ∩ K[f,y] is the monomial ideal (f, y_j^{eq})^n: a polynomial lies in it iff each of its
monomials f^i y^b satisfies i + Σ_j⌊b_j/(eq)⌋ ≥ n.

Let 0 ≠ G ∈ I^(n) be a form. Repeatedly replacing Y^e by f − xw^{re−1} writes G = Σ_{i≥0} f^i g_i, where g_i is a form of degree
deg G − re·i in x,y,w with no monomial divisible by Y^e. (It terminates: the y-degree drops.) Let i_0 be least with g_{i_0} ≠ 0. Then G = f^{i_0}G' and G' ∈ I^(n−i_0), as
𝔧^n : f^{i} = 𝔧^{n−i} by the monomial description.

*Claim.* If G' ∈ I^(ν), ν ≥ 1, has g'_0 ≠ 0, then deg G' ≥ q⌈ν/r⌉. Let m = ⌈ν/r⌉, so ν ≥ (m−1)r+1. Modulo f, x ↦ −w^{−(re−1)}Y^e, and
x^j y^a ↦ (unit of K)·y^{a+(ej,…,ej)}. As min_l⌊a_l/e⌋ = 0, the image determines j and a, so different x^jy^a have different images and
nothing cancels. So each x^j y^a in g'_0 has Σ_l ⌊(ej+a_l)/(eq)⌋ ≥ ν. Write m_l for these floors, j = qt+s, 0 ≤ s < q.
All m_l ≥ t, and one m_l = t (an l with a_l < e). If t ≥ m then j ≥ qm: done. If t < m, then
Σ_l (m_l − t) ≥ (m−1)r + 1 − rt = r(m−1−t) + 1. When u = m_l − t ≥ 1, a_l ≥ eq(t+u) − e(qt+s) = e(qu − s) ≥ eu (as s ≤ q−1). So
deg G' ≥ j + Σa_l ≥ qt + e(r(m−1−t)+1) ≥ qt + q(m−1−t) + q = qm, using e ≥ q. ∎(Claim)

If n − i_0 ≥ 1: deg G ≥ re·i_0 + q⌈(n−i_0)/r⌉ ≥ q⌈i_0/r⌉ + q⌈(n−i_0)/r⌉ ≥ q⌈n/r⌉. If i_0 ≥ n: deg G ≥ re·i_0 ≥ qn ≥ q⌈n/r⌉.
So α(I^(n)) = q⌈n/r⌉. ∎

## 4. Consequence for the source paper
**Corollary. PROVED given the paper's Theorem 4.8 (CITED, not re-proved here).** For every graded I without embedded primes over a
perfect field of any characteristic, v(I^(n)) and α(I^(n)) differ by the bounds stated there, and lim v(I^(n))/n = lim α(I^(n))/n.

## 5. Computed checks (COMPUTED, `check.py`)
- Formula (b): 144 random polynomial cases, p = 2,3,5, D = 2,3.
- Theorem 1: 1701 cases with random 𝔪-primary monomial ideals, D = 2,3, p = 2,3, no failure.
- Theorem B by exact linear algebra over F_p, (p,q,r,e; n ≤ max): (2,2,2,2;6), (3,3,2,3;4), (5,5,2,5;2), (3,3,3,3;6), (2,4,3,4;3): all equal
  q⌈n/r⌉. Also (2,2,2,1;6) agrees although e < q is outside the theorem.
