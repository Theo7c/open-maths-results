# Property (B) implies Lipschitzian

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The Theorem, and the Corollary without property (B*), are [Lean-verified](lean/README.md), in places by a different argument. Not peer reviewed. Novelty and priority are not established.

## 0. Statement and conventions

For real n×n A and q ∈ R^n, S(q,A) = {z ≥ 0 : w = Az+q ≥ 0, zᵀw = 0} and K(A) = {q : S(q,A) ≠ ∅}. A is *Lipschitzian* if some λ works for all p,q ∈ K(A): each z ∈ S(q,A) has x ∈ S(p,A) with |z−x| ≤ λ|p−q|.

**Property (B)** (Murthy–Parthasarathy–Sriparna, SIMAX 19 (1998), Definition 3.1): every principal pivot transform (PPT) M of A is, after a principal rearrangement, a block matrix with M_11,…,M_ll negative N-matrices (all entries and all principal minors negative), zero blocks between different ones of these, and positive diagonal in the last block M_{l+1,l+1}.

We only use a formally weaker property.

**(B0)** All principal minors of A are nonzero, and for every PPT M, with N = {i : M_ii < 0}, all entries of M_NN are ≤ 0.

(B) ⇒ (B0): under (B) every PPT has nonzero diagonal, and ℘_γ(A)_ii = det A_{γΔi,γΔi} / det A_γγ. Adding one index at a time from γ = ∅ shows that each PPT is defined and that all principal minors are nonzero. The indices with M_ii < 0 are those of the negative blocks, so M_NN is block diagonal with negative blocks, hence ≤ 0.

**Theorem.** If A satisfies (B0), in particular if A has property (B), then A is Lipschitzian.

*PPTs.* For γ ⊂ [n], M = ℘_γ(A) has M_γγ = A_γγ⁻¹, M_γγ' = −A_γγ⁻¹A_γγ', M_γ'γ = A_γ'γA_γγ⁻¹, M_γ'γ' = the Schur complement (γ' is the complement of γ). At q=0 it exchanges w_γ and z_γ in w = Az. Standard facts: ℘_α℘_γ = ℘_{αΔγ}; ℘_γ(A)_{σσ} = ℘_{γ}(A_σσ) for γ ⊂ σ; and with s(γ) = sign det A_γγ, s(∅)=1,

  sign det ℘_γ(A)_{SS} = s(γ)·s(γΔS).  (1)

So (B0) passes to PPTs and to principal submatrices.

*The map.* f = f_A : R^n → R^n, f(x) = x⁺ − A x⁻. Then x ↦ z = x⁻ (with w = x⁺) is a bijection from f⁻¹(q) to S(q,A), and K(A) = f(R^n). Let O_γ = {x : x_i ≤ 0 (i∈γ), x_i ≥ 0 (i∉γ)}. On O_γ, f(x) = C_γ|x| (|·| entrywise), where column i of C_γ is −A_·i for i∈γ and e_i for i∉γ. Each C_γ is nonsingular. Put Λ = max_γ ‖C_γ⁻¹‖, so |x| ≤ Λ|f(x)|. Since |x⁻−y⁻| ≤ |x−y|, it is enough to prove the Lipschitz property for f⁻¹.

*Change of basis.* If M = ℘_γ(A) and x̃ is x with the signs of the coordinates in γ reversed, then f_M(x̃) = C_γ⁻¹ f_A(x). Orthant O_δ goes to O_{γΔδ}.

*Folds.* For i and γ, the open facet F(γ,i) is {x : x_i = 0, x_j < 0 for j ∈ γ\{i}, x_j > 0 for j ∉ γ∪{i}}; it separates O_γ and O_{γΔi}. It is a *fold* if s(γ)s(γΔi) = −1, i.e. ℘_γ(A)_ii < 0. At a point of an open orthant, or of an open facet that is not a fold, f is a local homeomorphism (the two linear pieces agree on the common hyperplane, and the matrices with columns A_·i for i∈γ and e_i for i∉γ, which give them in the coordinates x, have determinants det A_γγ of the same sign).

## 1. Key Lemma

**Lemma 1.** Let A satisfy (B0) and A_11 < 0. There are no nonempty β ⊂ [n]\{1} and z ∈ R^β with z > 0, A_ββ z < 0, A_1β z > 0.

**Lemma 1'.** If A satisfies (B0) and F(γ,i) is a fold, then f(F(γ,i)) is disjoint from f(int O_δ) for every δ.

*Reduction of 1' to 1.* F(γ,i) = F(γΔi,i), so we may choose γ with i ∉ σ := γΔδ. Pass to M = ℘_γ(A), with M_ii < 0. A common point becomes q with q_i = 0 and q_j > 0 for j ≠ i, and it has a solution z with support exactly σ and w_i > 0. So M_σσ z_σ = −q_σ < 0 and M_iσ z_σ = w_i > 0 (hence σ ≠ ∅). This violates Lemma 1 for the principal submatrix of M on σ∪{i}. Therefore:

  (R) if a fold F(γ,i) of A meets int O_δ in the image, then Lemma 1 fails for a matrix with (B0) of order |(γΔδ)∪{i}|.

*Proof of Lemma 1.* Take a counterexample of least order n. Restricting to β∪{1}, we get β = [n]\{1}. Write C = A_ββ, r = A_1β.

**Step 1: for some k ∈ β, the vector y = −C⁻¹e_k satisfies y > 0 and ry > 0.**
For p ∈ R^β put z(p) = −C⁻¹p, ρ(p) = r z(p), T' = {p > 0 : ρ(p) > 0} (convex), T = {p ∈ T' : z(p) > 0} (nonempty, open).
Suppose T ≠ T'. On a segment in T' from a point of T to a point outside T there is a first p with z = z(p) ≥ 0 and some z_j = 0. Let σ be the support of z; σ ≠ ∅ as rz > 0, and σ ≠ β. Then A_σσ z_σ = −p_σ < 0 and A_1σ z_σ = rz > 0, a counterexample of order |σ|+1 < n. Contradiction. So p > 0 and ρ(p) > 0 imply z(p) > 0.
The linear form ρ is positive somewhere on the positive orthant, so ρ(e_k) > 0 for some k. For small ε > 0, e_k + ε𝟏 ∈ T' = T; letting ε → 0, y = z(e_k) ≥ 0, and ry > 0. Let σ be the support of y, nonempty. A_σσ y_σ = −(e_k)_σ, so k ∈ σ, since otherwise A_σσ is singular. If σ ≠ β, then for small ε > 0 the vector z' = −A_σσ⁻¹(e_k+ε𝟏)_σ is positive with A_σσ z' < 0, A_1σ z' > 0: a smaller counterexample. So σ = β.

Put E = β\{k}, g = [n]\{k} = E∪{1}, ρ = ry > 0. In w = Az:

  z = (z_1, z_E, z_k) = (0, y_E, y_k),  w = (w_1, w_E, w_k) = (ρ, 0, −1).  (2)

Let x be given by x_1 = ρ and x_β = −y. Then x ∈ int O_β and, by (2), f(x) = ρe_1 − A_·β y = e_k. So **e_k lies in the open set U = f(int O_β)**.

**Step 2: s({1}) = −1 and s(γ) = +1 for every other γ ⊂ g.**
Let γ ⊂ g, i ∈ g. F(γ,i) has points x arbitrarily near e_k (x_k > 0, all other coordinates small), and f(e_k) = e_k ∈ U. So if F(γ,i) is a fold, its image meets U, and by (R) and minimality (γΔβ)∪{i} = [n]. So each j ∈ g\{i} lies in exactly one of γ, β: j ∉ γ if j ∈ E, and 1 ∈ γ if i ≠ 1. So either i = 1 and γ ⊂ {1}, or i ∈ E and γ\{i} = {1}. In both cases {1} is one of the two sets γ, γΔi. Hence s does not change along any edge of the cube 2^g not incident to the vertex {1}. A cube minus one vertex is connected, so s = s(∅) = 1 on it. And s({1}) = −1 as A_11 < 0.

**Step 3: contradiction.** Let M = ℘_{1}(A). By (1) and Step 2, every nonempty principal minor of M_gg is negative. So M_ii < 0 for i ∈ g, and (B0) gives M_gg ≤ 0. For i ≠ j in g, M_iiM_jj − M_ijM_ji < 0 with M_iiM_jj > 0 forces M_ij, M_ji ≠ 0. So **M_gg < 0 entrywise**.
Exchanging w_1 and z_1 in (2), with Y = (ρ, y_E) > 0 indexed by g:

  M_gg Y + M_gk y_k = 0,  M_kg Y + M_kk y_k = −1.  (3)

The first gives M_gk = −M_gg Y / y_k **> 0**. If M_kk < 0, then (B0) applied to M and an i ∈ g gives M_ik ≤ 0, false. M_kk ≠ 0, so M_kk > 0.
Let G = M_gg − M_gk M_kg / M_kk = ℘_{k}(M)_gg. *All G_ii < 0:* G_ii ≠ 0 by nondegeneracy. If G_ii > 0, then M_iiM_kk − M_ikM_ki = M_kk G_ii > 0. The PPT ℘_{i}(M) has i-th diagonal entry 1/M_ii < 0 and k-th diagonal entry M_kkG_ii/M_ii < 0, so (B0) says its (i,k) entry −M_ik/M_ii is ≤ 0. But M_ik > 0 and M_ii < 0 make it positive. Contradiction.
So by (B0) for ℘_{k}(M), G ≤ 0 entrywise, and GY ≤ 0. By (3),

  GY = −M_gk y_k + M_gk (1 + M_kk y_k)/M_kk = M_gk / M_kk > 0.

Contradiction. ∎ (E may be empty; then g = {1} and the same argument applies.)

## 2. Near a solution, the range of f is what that solution sees

Let x̄ ∈ R^n, γ = {j : x̄_j < 0}, ν = {j : x̄_j = 0}. Changing basis by ℘_γ, assume x̄ ≥ 0, so f(x̄) = x̄ =: q̄, and let L = A_νν and τ = [n]\ν. For x near x̄, x⁻ is supported on ν, so

  f(x)_ν = f_L(x_ν),  f(x)_τ = x_τ − A_τν (x_ν)⁻.  (4)

**Lemma 2.** There is r > 0 such that q ∈ K(A), |q−q̄| < r imply q_ν ∈ K(L).

*Proof.* Trivial if ν = ∅. Otherwise suppose q^m → q̄ with q^m ∈ K(A) and q^m_ν ∉ K(L). Pass to a subsequence with all q^m in one closed cone f(O_δ). K(L) is closed and f(O_δ) is the closure of its interior, so we may move the q^m slightly and assume q^m ∈ f(int O_δ). Also q̄ ∈ f(O_δ), say q̄ = C_δ s with s ≥ 0.
Put b = q̄ + εC_δ t with t_i = 1 for i ∈ ν and t_j = η for j ∈ τ. For ε, η > 0, b ∈ f(int O_δ). As q̄_ν = 0, b_ν = ε[(C_δ)_νν 𝟏 + O(η)], and (C_δ)_νν 𝟏 lies in the open set f_L(int O_{δ∩ν}). So for η small and fixed, b_ν ∈ int K(L), for every ε > 0. Take ε small and a = q^m with m large, so that a and b are as near q̄ as we like. The segment [b,a] lies in f(int O_δ), which is convex.
Both a and b may be moved in small open sets. The f_L-images of the faces of codimension ≥ 2 form a finite union of cones of codimension ≥ 2 in R^ν, so for generic such a, b the segment [b_ν,a_ν] misses it. K(L) is closed, b_ν ∈ K(L), a_ν ∉ K(L), so there is c ∈ [b,a] with c_ν ∈ K(L)\int K(L). Write c_ν = f_L(u). Then u lies in an open orthant or open facet of R^ν. f_L is not a local homeomorphism at u (otherwise it would map a neighbourhood of u onto a neighbourhood of c_ν, which would then lie in K(L)), so u is in a fold F(γ',i) of L, γ' ⊂ ν, i ∈ ν. Moreover |u| ≤ Λ_L|c_ν| is small.
Define x by x_ν = u, x_τ = c_τ + A_τν u⁻. As c_τ is near q̄_τ > 0 and u is small, x_τ > 0. By (4)'s formulas f(x) = c, and x ∈ F(γ',i), which is a fold of A because ℘_{γ'}(A)_ii = ℘_{γ'}(L)_ii < 0. So c ∈ f(F(γ',i)) ∩ f(int O_δ), contradicting Lemma 1'. ∎

## 3. The uniform constant

Induct on n; order 0 is trivial. Let A of order n ≥ 1 satisfy (B0), and assume the theorem for smaller orders. If A is not Lipschitzian, then for each m there are x^m, q^m = f(x^m) and p^m ∈ K(A) with

  dist(x^m, f⁻¹(p^m)) > m|p^m − q^m|.

Not both of p^m, q^m are 0, and f is positively homogeneous, so scale to |p^m|+|q^m| = 1. The left side is at most Λ(|q^m|+|p^m|) = Λ, so |p^m−q^m| → 0. Pass to a subsequence: x^m → x̄, and p^m, q^m → q̄ = f(x̄), |q̄| = 1/2, so x̄ ≠ 0.
Change basis as in Section 2 (one fixed linear isomorphism and a sign change, which alter constants only). Now |ν| < n, so L = A_νν is Lipschitzian for f_L⁻¹ with some constant λ, by the induction hypothesis (see the remark). By Lemma 2, p^m_ν ∈ K(L) for large m, and by (4) q^m_ν = f_L(x^m_ν). So there is u^m with f_L(u^m) = p^m_ν and |u^m − x^m_ν| ≤ λ|p^m−q^m|. Define x̂^m by x̂_ν = u^m, x̂_τ = p^m_τ + A_τν(u^m)⁻. Since x^m_τ = q^m_τ + A_τν(x^m_ν)⁻, we get |x̂^m − x^m| ≤ λ'|p^m−q^m| with λ' independent of m. So x̂^m → x̄, x̂^m_τ > 0 for large m, and f(x̂^m) = p^m. This contradicts the choice for all large m (the change of basis alters the constants by a factor independent of m). ∎

*Remark.* The induction is on the Lipschitz property of f⁻¹ on K(A), which is what the argument proves; it gives the property for z = x⁻.

## 4. Consequences

(INS: the number of solutions |S(q,A)| is the same for every q in the interior of K(A). Nondegenerate: all principal minors are nonzero.)

CITED: Lipschitzian matrices are nondegenerate INS (Stone 1997). Nondegenerate INS-matrices have (B) (Murthy–Parthasarathy–Sriparna 1998, Theorem 3.2). With the Theorem:

**Corollary (conditional only on the published theorems used here: the 1998 Theorem 3.2, Stone 1997, and, for property (B*), Theorem 8 of the 1999 follow-up).** For a real square matrix these are equivalent: Lipschitzian; nondegenerate INS; property (B); property (B0); property (B*) of Murthy–Neogy–Thuijsman (Definition 7). In particular Stone's conjecture that nondegenerate INS-matrices are Lipschitzian holds, and the Lipschitzian property can be decided by checking signs in the at most 2^n PPTs.

(B*) fits in because B* ⇒ B (its clause (i) is B), and nondegenerate INS ⇒ B* is their Theorem 8. (B0) ⇒ (B) follows by going round through Lipschitzian.

Example 3.5 of the 1998 paper, [[−1,−2,−2],[−2,−1,1],[1,0,1]], listed there as undecided, has (B) and so is Lipschitzian.
