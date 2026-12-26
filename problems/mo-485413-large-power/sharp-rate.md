# The true order of the failure probability in the random projection problem

*Work in progress, 26 December 2026. AI-assisted. **Paper-reviewed by AI, not Lean-verified.** Not peer reviewed and not checked by a human mathematician. Novelty is not established. See [provenance](SHARP-RATE-PROVENANCE.md). Left to Solve catalogue ID: `mo-485413-large-power`.*

## 1. Result

Let v₁,…,v_d be independent uniform unit vectors in ℝ^d, A = (I − v_d v_dᵀ)⋯(I − v₁v₁ᵀ), p_{d,s} = P(tr A^s < ‖A^s‖\_F²) and F(d) = limsup_{s→∞} p_{d,s}. Good_d is the event that A has a simple real eigenvalue in (0,1) strictly larger in modulus than all others. N_d is the event that the eigenvalues of largest modulus are exactly one simple nonreal conjugate pair.

Put

c\* = (1/3)·E[(χ²₅/(1+χ²₅))²] = 1/2 − (4/9)·√(πe/2)·erfc(1/√2) = 0.2085869…,

where χ²₅ is a chi-squared variable with 5 degrees of freedom and erfc is the complementary error function.

> **Theorem 1 (exact asymptotics).** As d → ∞, the three quantities d·P(N_d), d·(1−P(Good_d)) and 2d·F(d) all converge to c\*. In particular
>
> **lim_{d→∞} d·F(d) = c\*/2 = 1/4 − (2/9)·√(πe/2)·erfc(1/√2) = 0.1042934….**
>
> **Corollary (order, for every d ≥ 3).** There are absolute constants 0 < c < C such that **c/d ≤ F(d) ≤ C/d** for every integer d ≥ 3.

So F(d) has exact order 1/d, with no logarithm.

**How to read these statements.**

* Theorem 1 is a limit. It says that for every ε > 0 there is a d₀(ε) with |d·F(d) − c\*/2| < ε for all d ≥ d₀(ε). We give no value of d₀(ε), so Theorem 1 gives no numerical bound on F(d) at any particular d.
* The Corollary holds at every d ≥ 3, but the proof gives no values for c and C. In particular c and C are not claimed to be close to c\*/2.
* In F(d) the limit s → ∞ is taken first, for fixed d. Nothing is claimed when s and d grow together.
* F(2) = 0, so d ≥ 3 is needed for the lower bound.
* For a bound with explicit constants, but of weaker order, see the [explicit rate note](rate.md).

**What the proof relies on.**

* The proof uses the [manuscript](proof.md) of this folder, and standard facts that are cited and not proved: the Wishart density and its normalisation, the independence of its Haar eigenvectors, the Davidson–Szarek norm tail, hypercontractivity on SO(d), and the law of hᵀΩ^{−1}h for a Wishart matrix Ω.
* This is not the catalogue problem, which asks only for the limit 0.

## 2. An exact formula for F

> **Proposition 2.** Let Neg_d be the event that a simple negative real eigenvalue strictly dominates. For d ≥ 2, Good_d, N_d, Neg_d are disjoint and cover everything up to probability 0. Along even s, p_{d,s} → ½P(N_d). Along odd s, p_{d,s} → ½P(N_d)+P(Neg_d). Hence **F(d) = ½P(N_d) + P(Neg_d)**.

So F(2) = 0 (eigenvalues 0 and cos²α), and F(d) > 0 for d ≥ 3: take a 3-vector configuration with a nonreal pair (they exist, §7) and complete it by vectors orthogonal to it and to each other; N_d is open. Parity of s matters only through P(Neg_d), which is o(1/d) by §6. Parity of d plays no role. 

*Proof.* **An example with pairwise distinct moduli.** Claim: for each d ≥ 2 some v₁,…,v_d has all |λ_i| distinct and g_{i,i+1} := v_i·v_{i+1} ≠ 0 for 1 ≤ i ≤ d−1. For d = 2 use a generic angle. Given such an example in R^d, take v_{d+1} = cosφ·u + sinφ·e_{d+1}, with u·v_d ≠ 0 and u·v₁ ≠ 0. At φ = π/2 the eigenvalues are the old ones and an extra 0. For any n vectors, the characteristic polynomial of A is det(λ(I+L)+Lᵀ), L the strictly lower Gram part, because A is similar to I−(I+L)^{-1}(I+L+Lᵀ) = −(I+L)^{-1}Lᵀ. Its constant term is 0. Its linear coefficient is tr(adj(Lᵀ)(I+L)) = ±g₁₂g₂₃⋯g_{n−1,n}·g_{n1}, since adj(Lᵀ) has only the (1,n) entry. For n = d+1 and φ near π/2 this is nonzero, so exactly one eigenvalue is 0 and one more is small and nonzero. The others move little. So all moduli are distinct. ∎(claim)

**Ties are null.** In the example, products over distinct indices of (λ_i−λ_j), (λ_i²−λ_j²), (λ_i²−λ_jλ_k), (λ_iλ_j−λ_kλ_l) can also be made nonzero by the same induction: only one eigenvalue is 0, and the new small one can be taken as small as we like. These products are symmetric in the eigenvalues, hence rational in the unnormalised vectors, and not identically zero. So they are nonzero almost surely. This excludes every tie of largest modulus other than one conjugate pair.

**The angle.** On N_d let the pair be re^{±iθ}, 0<θ<π. For fixed c in (0,π), ∏\_{i≠j}(λ_i−e^{2ic}λ_j) is nonzero at the example (its squared modulus is a real rational function of the vectors), so {θ=c} is null. Thus the real-analytic function θ is nonconstant on every component of N_d, dθ ≠ 0 almost everywhere, and θ has an absolutely continuous law on N_d. By Riemann–Lebesgue sθ mod 2π equidistributes on N_d.

**Conclusion.** On N_d, tr A^s = 2r^s cos(sθ)+o(r^s) and ‖A^s‖\_F² = O(r^{2s}) with 0<r<1. So the failure indicator differs from 1{cos sθ<0} only where |cos sθ| = o(1), and P(N_d, failure) → ½P(N_d). On Neg_d, failure holds for large odd s and not for large even s. On Good_d it fails to occur for large s (manuscript, Corollary 2). Here r<1 almost surely, because ‖A‖ ≤ 1 and Re ν>0 in the [manuscript](proof.md)'s (1). ∎

## 3. Notation

From the manuscript: W = XᵀX/d = QΛQᵀ, Q Haar on O(d) independent of Λ = diag(ℓ₁<…<ℓ_d); D = diag W; K the skew part; w = ℓ_d; g_d = ⌈log₂ d⌉; ‖K‖ ≤ g_d w. A is governed by B = H+J with |λ| decreasing in φ(z) = 2ℓ₁a/(|z|²+ℓ₁²), z = a+ib. So the dominant eigenvalue is the one with the largest

Φ(z) = 2ℓ₁/φ(z) = a + b²/a + ℓ₁²/a.

New notation:

* g = 1−ℓ₁/ℓ₂, Λ⁻ = (ℓ₂,…,ℓ_d), m = tr W/d − 1.
* T(W) = D + 2K − (tr W/d)I, R = Qᵀ T(W) Q = S+A', where S is the symmetric part and A' = 2QᵀKQ the skew part. T is linear and ‖T(W)‖\_F ≤ ‖W‖\_F.
* In the eigenbasis of W, with h_i = ℓ₁/ℓ_i and H₀ = diag(h_i),

  B = (1+m)H₀ + P, P_ij = √(h_ih_j) R_ij, ξ := ‖P‖\_F.
* A tilde means: ℓ₁ replaced by ℓ₂ everywhere (W̃ = W+(ℓ₂−ℓ₁)q₁q₁ᵀ, h̃₁ = 1, h̃\_i = ℓ₂/ℓ_i). Tilde quantities depend on (Λ⁻,Q) only. Since h_i ≤ h̃\_i ≤ 1 and ‖T(W̃−W)‖\_F ≤ ℓ₂,

  (1) ξ ≤ X₀ := ξ̃ + ℓ₂, and every entry of R, S, A' changes by at most ℓ₂.

**The key structural fact.** Given (Λ⁻,Q), the variable ℓ₁ still has its conditional law given Λ⁻, because Q is independent of Λ. So the gap g is random *after* X₀ is fixed.

C denotes absolute constants, C_p constants depending on p, and similarly for other subscripts.

## 4. Four lemmas

### Lemma 3 (conditional gap)

Let ψ(δ) = P(g ≤ δ | Λ⁻).

(a) ψ(δ) ≤ δ² for 0<δ≤1, and the conditional density of g at δ is at most 2δ/(1−δ²).
(b) For d ≥ 3 and ε ≤ 1/4, P(1−ℓ₂/ℓ₃ < ε) ≤ 320 ε².
(c) Let κ = lim_{δ→0} ψ(δ)/δ² (a function of Λ⁻). Then κ ≤ 1 and κδ² ≤ ψ(δ) ≤ κδ² e^{CδL} for δ ≤ 1/2, where L = 1+dℓ₂+Σ_{j≥3} ℓ₂/(ℓ_j−ℓ₂).

*Proof.* Given Λ⁻, u = ℓ₁/ℓ₂ has density (1−u)G(u)/Z on (0,1), with G(u) = u^{−1/2}e^{−dℓ₂u/2}∏\_{j≥3}(ℓ_j−uℓ₂) decreasing.

(a) Z ≥ G(1−δ)∫₀^{1−δ}(1−u)du = G(1−δ)(1−δ²)/2, which gives the density bound. Also ∫\_{1−δ}^1(1−u)G ≤ G(1−δ)δ²/2. A ratio x/(x+y) with x ≤ Gδ²/2 and y ≥ G(1−δ²)/2 is at most δ².

(c) κ = G(1)/(2Z). For u ≥ 1/2, 1 ≤ G(u)/G(1) = u^{−1/2}e^{dℓ₂(1−u)/2}∏\_{j≥3}(1+(1−u)ℓ₂/(ℓ_j−ℓ₂)) ≤ e^{C(1−u)L}. Integrate.

(b) Given ℓ₃,…, (u,v) = (ℓ₁,ℓ₂)/ℓ₃ has density proportional to (v−u)(1−u)(1−v)E(u)E(v) on 0<u<v<1, E decreasing. Compare the region v>1−ε with a region of small v.
* For fixed u ≤ 1/2: ∫\_{1−ε}^1(v−u)(1−v)E(v)dv ≤ E(3/4)ε²/2, while ∫\_{1/2}^{3/4}(v−u)(1−v)E(v)dv ≥ E(3/4)/128. Ratio ≤ 64ε².
* The part u>1/2, v>1−ε has mass at most E(1/2)E(3/4)ε²/8, while (1/4,1/2)×(5/8,3/4) has mass at least E(1/2)E(3/4)/2048. Ratio ≤ 256ε². ∎

(a) says P(g ≤ δ) ≤ δ². This is a direct consequence of the classical density.

### Lemma 4 (moments)

Let S₊ = 1+Σ_{j≥2}ℓ₂/ℓ_j = Σ_i h̃\_i. For every p: E(d²ℓ₂)^p ≤ C_p, E S₊^p ≤ C_p, E w^p ≤ C_p.

*Proof.* The bound on w is the Davidson–Szarek tail. For M ≥ 1 put t = M/d², y_i = t/(ℓ_i+t), τ = τ_M = Σy_i, τ₂ = Σy_i². Integrate Σ_i∂\_{ℓ_i}[(1−y_i)φ(τ)·density] = 0, with φ a polynomial. The justification is that of the manuscript's (5); φ(τ) is bounded and smooth. This gives

(2) E[φ(τ)(τ²+τ₂−τ+(M/d)τ−M)] = 2E[φ'(τ)Σ(1−y_i)y_i²].

(φ = 1 is the manuscript's (5).)

* *Upper.* φ = τ^{2p−2} and Σ(1−y_i)y_i² ≤ τ give, with n = ‖τ‖\_{2p}, n² ≤ M+n+4p, so ‖τ_M‖\_{2p} ≤ C_p√M for all M ≥ 1, including M > d.
* *Concentration.* Let M ≤ d and Y = τ²−M. Then |τ₂−τ+(M/d)τ| ≤ τ. With φ = Y^{2p−1}, E Y^{2p} ≤ E|Y|^{2p−1}τ + C_pE Y^{2p−2}τ². By Hölder ‖Y‖\_{2p} ≤ C_p‖τ‖\_{2p} ≤ C_p√M. So P(τ_M² < M/2) ≤ C_pM^{−p}.
* *ℓ₂.* Let 16 ≤ M ≤ d and suppose ℓ₂ > M^{3/2}/d² = √M t. For i ≥ 2, t/(ℓ_i+t) ≤ 2t/(ℓ_i+√M t), so τ_M ≤ 1+(2/√M)τ_{M^{3/2}}. Either τ_M < √(M/2), or τ_{M^{3/2}} ≥ 0.2M. By the two previous points P(d²ℓ₂ > M^{3/2}) ≤ C_pM^{−p/2}. This gives all moments of d²ℓ₂ truncated at d^{3/2}. Above that level use ℓ₂ ≤ w, Cauchy–Schwarz and the case M = d with p large. For d < 16 use ℓ₂ ≤ w.
* *S₊.* With t = d^{−2}, ℓ₂/ℓ_j ≤ (ℓ₂+t)/(ℓ_j+t), so S₊ ≤ 1+(1+d²ℓ₂)τ₁. ∎

### Lemma 5 (angles)

Let d ≥ 5. Conditionally on Λ (any fixed nonnegative Λ, repeated entries allowed):

(a) E A'\_ij² ≤ 8w²/(d−3) for i ≠ j.
(b) E S_ij² ≤ Cw²/d² for all i, j.
(c) ‖R_ij‖\_{L^q} ≤ C_q‖R_ij‖\_{L²} for q ≥ 2, and the same for A'\_ij.
(d) |d·E A'₁₂² − v/3| ≤ w²ε_d + Cℓ₂², with v = tr Λ²/d−(tr Λ/d)² and ε_d → 0 absolute.

*Proof.* (a) is Lemma 5 of the manuscript.

(b) Use the manuscript's decomposition: for a matrix N built from q_i, q_j, ⟨W,N⟩ = (explicit part)+F with E F² ≤ Cw²E‖N‖\_F²/d.
* i ≠ j: S_ij = ⟨W,N⟩, N = diag(q_i(a)q_j(a)), tr N = 0, E‖N‖\_F² ≤ 3/d. The explicit part is (ℓ_i−m₀)α+(ℓ_j−m₀)β, with α = Σq_i³q_j, and E α² ≤ E Σq_i⁶/(d−1) ≤ C/d³; likewise β.
* i = j: N = diag(q_i(a)²), tr N = 1. Let m₀ be the mean of the ℓ_k, k≠i. The explicit part of S_ii is (ℓ_i−m₀)Σq_i⁴ + (m₀−tr W/d). The second bracket is at most w/(d−1), and E(Σq_i⁴)² ≤ C/d².

(c) For fixed Λ, R_ij is a polynomial of degree ≤ 4 in the entries of Q. On SO(d) with the Hilbert–Schmidt metric Ric = (d−2)/4, so the heat semigroup is hypercontractive with that log-Sobolev constant (Bakry–Émery). The polynomials of degree ≤ k form an invariant space on which −Δ ≤ Ck²d: on Q^{⊗k} it acts by a sum of k² terms, each of norm at most (d+1)/2. Running the semigroup for time 2 log(q−1)/(d−2) and undoing it on this space costs a factor C_q independent of d. Changing the sign of one column of Q only changes signs of R_ij, so the other component of O(d) gives the same moments.

(d) A'₁₂ = 2K'₁₂, K'₁₂ = ⟨W,N⟩, N_ab = ½sgn(a−b)q₁(a)q₂(b), n = d−2. By the manuscript K'₁₂ = (ℓ₁−m₀)α+(ℓ₂−m₀)β+F with F conditionally centred, α = ½Σf₁q₁q₂, β = −½Σf₂q₁q₂, f_i(b) = Σ_a sgn(b−a)q_i(a)² up to a common sign.
* *The explicit part is negligible.* Let f̄(b) = (2b−d−1)/d. Fourth moments of f_i−f̄ are O(d^{−2}). Hence E(α+β)² ≤ C/d². The explicit part equals −m₀(α+β)+ℓ₁α+ℓ₂β, with second moment ≤ C(w²/d²+ℓ₂²/d).
* *F.* E F² = 2‖Λ'₀‖\_F²·E‖N₀‖\_F²/((n−1)(n+2)), and ‖Λ'₀‖\_F²/d = v+O(w²/d). It remains to show E‖N₀‖\_F² → 1/24. The symmetric part of N is N_s(a,b) = ¼sgn(a−b)(q₁(a)q₂(b)−q₁(b)q₂(a)), and ‖N_s‖\_F² = 1/8 exactly. Compressing to span(q₁,q₂)^⊥ gives ‖N_s‖²−2|N_sq₁|²−2|N_sq₂|²+(q₁ᵀN_sq₁)²+(q₂ᵀN_sq₂)²+2(q₁ᵀN_sq₂)². Now N_sq₁(a) = ¼[q₁(a)r(a)±q₂(a)f₁(a)] with r(a) = Σ_b sgn(a−b)q₁(b)q₂(b), E r² ≤ C/d. So E|N_sq₁|² → (1/16)·lim(1/d)Σf̄² = 1/48, and the same for q₂. The last three terms tend to 0, since Σf̄ = 0. Removing the trace costs (α+β)²/n. Total 1/8−4/48 = 1/24.
* Therefore d·E A'₁₂² = 4d·E K'₁₂² → 4·2·v/24 = v/3. ∎

**Consequence.** By Minkowski in L^p for ξ̃² = Σh̃\_ih̃\_jR̃\_ij², E[ξ̃^{2p}|Λ⁻] ≤ C_p(wS₊)^{2p}d^{−p}. With Lemma 4,

(3) E X₀^{2p} ≤ C_p d^{−p}, for every p.

### Lemma 6 (deterministic)

Let 𝒢 be the event min D ≥ 1/2, w ≤ 9, |m| ≤ 1/100, X₀ ≤ 10^{−4}/g_d.

(a) On 𝒢, if g > 8X₀ then Good_d holds.
(b) Let 0<ε<1/4. On 𝒢, if g ≤ 8X₀, 1−ℓ₂/ℓ₃ ≥ ε and X₀ ≤ ε/100, then there is
ẽ = C(|S̃₁₁|+|S̃₂₂|+|S̃₁₂|+ℓ₂+m̃²+X₀²/ε), a function of (Λ⁻,Q), such that with Ã = |Ã'₁₂|:
g < 2Ã−ẽ implies N_d, and g > 2Ã+ẽ implies Good_d.

*Proof.* *Common facts.* Every eigenvalue of B is within ξ ≤ X₀ of (1+m)h_i for some i, with the right count when clusters are separated. For z = a+ib, |b| ≤ ‖J‖ ≤ ξ and |b| ≤ κa with κ ≤ 36g_d, as in Proposition 3 of the manuscript. Also a ≥ ℓ₁ min D/w. Hence:
* if a < 1/2 then Φ(z) ≤ ½+κξ+18ℓ₁ < 0.51;
* if a ≥ 1/2 then Φ(z) ≤ a+2ξ²+2ℓ₁².

(a) The eigenvalue z₁ near 1+m is simple and real, and z₁ ≥ 1+m−ξ > 0.98. Any other z with a ≥ 1/2 has Φ(z) ≤ (1+m)(1−g)+ξ+2ξ²+2ℓ₁² < 1+m−ξ, because 0.99g > 7.9X₀. So z₁ dominates. As z₁ > ℓ₁, its λ lies in (0,1).

(b) Split indices as {1,2} and the rest, B = [[E, P₁₂],[P₂₁, C₀]]. Seek a real invariant subspace {(x,Yx)}: YE−C₀Y = P₂₁−YP₁₂Y. The Sylvester operator on the left has inverse of norm ≤ 1.2/ε, since the two diagonal parts are at least 0.91ε apart and the perturbation is ≤ 2ξ ≤ 0.02ε. The contraction principle, in the Frobenius norm, gives a solution with ‖Y‖ ≤ 2ξ/ε. So the two eigenvalues near 1+m are those of the real 2×2 matrix E' = E+P₁₂Y, ‖P₁₂Y‖ ≤ 2ξ²/ε.

With G = E'₁₁−E'₂₂, s = (E'₁₂+E'₂₁)/2 and k = (E'₁₂−E'₂₁)/2, the discriminant is G²+4s²−4k². Up to a total error of the form ẽ, G = g, |k| = Ã and s = 0: use h₂ ≥ 1−8X₀, |m|X₀ ≤ m²+X₀², |m−m̃| ≤ ℓ₂ and (1) to pass to tildes. So the discriminant is negative if g < 2Ã−ẽ and positive if g > 2Ã+ẽ, after enlarging C.

All other eigenvalues have a ≤ (1+m)(1−ε)+ξ, hence Φ < 1+m−ε/2. The two near 1+m have real part ≥ 1+m−0.1ε, so one of them dominates. If they are a nonreal pair, N_d holds. If they are real and distinct, Φ(z) = z+ℓ₁²/z is strictly increasing for z>ℓ₁, so the larger one strictly dominates and Good_d holds. ∎

## 5. Upper bound of the right order

> **Theorem 7.** 1−P(Good_d) ≤ C/d for all d ≥ 2. So F(d) ≤ C/d.

*Proof.* By Lemma 6(a), 1−P(Good_d) ≤ P(𝒢ᶜ)+P(g ≤ 8X₀). Given (Λ⁻,Q), X₀ is fixed and Lemma 3(a) applies:

**P(g ≤ 8X₀) ≤ 64 E X₀² ≤ C/d.**

The first three conditions in 𝒢 fail with exponentially small probability. By (3) with p = 2, the last fails with probability at most Cg_d⁴/d². Small d are absorbed in C. ∎

The logarithm from ‖K‖ ≤ g_d w enters only through 𝒢, where a fourth moment beats it.

## 6. Proof of Theorem 1 and the lower bound

Fix ε<1/4 and let d → ∞. Lemma 6(b) covers everything except these events:

* 𝒢ᶜ or X₀ > ε/100: probability O_ε(g_d⁴/d²).
* g ≤ 8X₀ and 1−ℓ₂/ℓ₃ < ε: at most 64E[X₀²; 1−ℓ₂/ℓ₃<ε] ≤ 64(E X₀⁴)^{1/2}(320ε²)^{1/2} ≤ Cε/d.
* |g−2Ã| ≤ ẽ. By Lemma 3(a) the density of g at δ ≤ 1/2 is at most 3δ. So the probability is at most C·E[(Ã+ẽ)ẽ], plus the probability O_ε(d^{−2}) that Ã or ẽ is not small. By Lemma 5(b), (3), Lemma 4 and E m̃⁴ ≤ Cd^{−4}, E ẽ² ≤ C_ε d^{−2}. By Cauchy–Schwarz the total is O_ε(d^{−3/2}).

Moreover Ã ≤ ξ̃ ≤ X₀, so g < 2Ã forces g ≤ 8X₀. Letting ε → 0 after d → ∞, both P(N_d) and 1−P(Good_d) equal P(g<2Ã)+o(1/d). In particular P(Neg_d) = o(1/d).

**Main term.** P(g<2Ã) = E ψ(min(2Ã,1)), and 2Ã > 1 has probability O(d^{−2}). The variables d·Ã² are bounded in L² (Lemmas 4, 5), hence uniformly integrable. L in Lemma 3(c) is tight: dℓ₂ → 0, and Σ_{j≥3}ℓ₂/(ℓ_j−ℓ₂) ≤ S₊/ε' when 1−ℓ₂/ℓ₃ ≥ ε', which holds outside probability 320ε'². So Lemma 3(c) gives d·Eψ(2Ã) = 4d·E[κÃ²]+o(1). Here κ depends on Λ⁻ only, so Lemma 5(d) gives

d·P(g<2Ã) = (4/3)E[κv]+o(1) = (4/3)E κ+o(1),

because v → 1 in L¹ (E tr W²/d = 2+1/d, E tr W/d = 1, vanishing variances) and κ ≤ 1.

> **Lemma 8.** κ_d := E κ = ((d−1)/(16d)) ∫₀^∞ y e^{−y/2} E[(1+y/(dχ²₅))^{−(d−2)/2}] dy, and κ_d → ¼E[(χ²₅/(1+χ²₅))²].

*Proof.* Use M = XᵀX unscaled, with ordered density c_d∏μ_i^{−1/2}e^{−μ_i/2}∏\_{i<j}(μ_j−μ_i). Then κ_d is ½∫x²·(density with the factor μ₂−μ₁ removed, at μ₁ = μ₂ = x)dx. Substitute μ_j = x+m_j for j ≥ 3 and n = d−2. The integrand becomes ½x·e^{−xd/2}·c_d∏m_j^{3/2}e^{−m_j/2}(1+x/m_j)^{−1/2}·∏\_{i<j}(m_j−m_i). The m_j have the law of the eigenvalues of an n×n Wishart matrix Ω with n+4 degrees of freedom, up to a constant c'\_n. For h ~ N(0,I_n) independent of Ω,

E det(1+xΩ^{−1})^{−1/2} = E exp(−½x·hᵀΩ^{−1}h) = E(1+x/χ²₅)^{−n/2},

since hᵀΩ^{−1}h = |h|²/χ²₅ with |h|² ~ χ²_n independent (a standard fact for Wishart matrices). The standard normalisations give c_d/c'\_n = 2^{−2}·π·Γ((d+1)/2)Γ((d+2)/2)/[Γ(1/2)Γ(1)Γ(3/2)Γ(2)Γ((d−1)/2)Γ(d/2)] = d(d−1)/8. Put x = y/d. By dominated convergence κ_d → (1/16)E∫y e^{−y(1+1/χ²₅)/2}dy = ¼E(1+1/χ²₅)^{−2}. ∎

Check: for d = 2 the formula gives 1/8. Directly, u = ℓ₁/ℓ₂ has density u^{−1/2}(1−u)(1+u)^{−2}, whose total mass is 1, so κ₂ = (1/4)/2 = 1/8.

So d·P(N_d) → (4/3)·¼·E[…] = c\*, and Proposition 2 gives d·F(d) → c\*/2.

**Closed form.** Put q = √(πe/2)·erfc(1/√2) = 0.655680. From E e^{−sχ²₅} = (1+2s)^{−5/2}, E 1/(1+χ²₅) = ∫₀^∞e^{−s}(1+2s)^{−5/2}ds = q/3 and E 1/(1+χ²₅)² = ∫₀^∞s e^{−s}(1+2s)^{−5/2}ds = ½−2q/3 (integrate by parts). So E(χ²₅/(1+χ²₅))² = 3/2−4q/3 = 0.625761 and c\* = ½−4q/9. ∎

**Corollary.** d·F(d) is positive for each d ≥ 3 and has a positive limit, so it is bounded below by some c>0. This and Theorem 7 give c/d ≤ F(d) ≤ C/d.

**Mechanism.** The two largest eigenvalues of B behave like those of [[1, k],[−k, 1−g]], with k ≈ N(0,1/(3d))-sized and independent of g. (Only the variance of k matters.) They are nonreal exactly when g < 2|k|, and P(g ≤ δ) ≈ κδ². So P ≈ 4κE k².

## 7. Numerical checks

These are sanity checks, not part of the proof. ± is one standard error. The scripts are not included here.

**d = 3.** The nonzero eigenvalues solve x²−(σ−p)x+p = 0, with a, b, c the pairwise inner products, σ = a²+b²+c², p = abc. Since |p| ≤ σ, Neg₃ is empty and N₃ = {p>0, σ−p<2√p}. Quadrature gives P(N₃) = 0.06584 (100 nodes) and 0.06582 (200 nodes), so F(3) ≈ 0.0329, with error about 10⁻⁵ judged from the two grids, not proved.

**Simulation.** "Weighted" redraws g near 0 with importance weights. It is unbiased and agrees with plain counting.

| d | samples | d·P(N_d), weighted | d·P(N_d), direct | (4/3)κ_d·3dE A'₁₂² (leading prediction) | d·E A'₁₂² (limit 1/3) |
|---|---|---|---|---|---|
| 3 | 1244320 | 0.1978 ± 0.0005 | 0.1975 ± 0.0007 | 0.1613 | 0.2803 ± 0.0005 |
| 4 | 525000 | 0.2309 ± 0.0008 | 0.2306 ± 0.0013 | 0.1339 | 0.2234 ± 0.0005 |
| 5 | 436000 | 0.2378 ± 0.0009 | 0.2379 ± 0.0016 | 0.1375 | 0.2256 ± 0.0006 |
| 6 | 291375 | 0.2383 ± 0.0012 | 0.2392 ± 0.0022 | 0.1456 | 0.2369 ± 0.0007 |
| 8 | 218400 | 0.2381 ± 0.0015 | 0.2360 ± 0.0029 | 0.1600 | 0.2581 ± 0.0008 |
| 12 | 182850 | 0.2259 ± 0.0019 | 0.2249 ± 0.0038 | 0.1739 | 0.2791 ± 0.0010 |
| 20 | 78250 | 0.2231 ± 0.0035 | 0.2257 ± 0.0076 | 0.1873 | 0.2997 ± 0.0016 |
| 40 | 18480 | 0.2198 ± 0.0098 | 0.2251 ± 0.0220 | 0.1986 | 0.3175 ± 0.0033 |
| 80 | 12120 | 0.2166 ± 0.0122 | 0.1848 ± 0.0349 | 0.2026 | 0.3238 ± 0.0041 |
| 160 | 2080 | 0.2312 ± 0.0308 | 0.0769 ± 0.0769 | 0.2021 | 0.3230 ± 0.0105 |
| ∞ | | **0.2086** (Theorem 1) | | 0.2086 | 0.3333 |

F(d) is half of the P(N_d) column, since no negative dominant eigenvalue occurred.

**Other checks.**

* κ_d by simulation against Lemma 8: 0.14405±0.00014 against 0.14387 (d=3); 0.15560±0.00023 against 0.15550 (d=10); 0.1563±0.0008 against 0.15639 (d=40, interpolated).
* The closed forms for E 1/(1+χ²₅) and E 1/(1+χ²₅)² agree with quadrature to 9 digits or better.

## 8. Relation to earlier work

In a search of public sources on 25 and 26 December 2026 we found no published rate, limit constant or c/d lower bound for F(d). That is not a novelty claim; no journal database was searched.

* **Reported before.** A reviewer on [PR 297321](https://github.com/lefttosolve2/open-math-agents/pull/297321) reports simulations in which the dominant eigenvalue is nonreal with probability about 0.2/d for 6 ≤ d ≤ 48. This agrees with c\*. [Issue 182404](https://github.com/lefttosolve2/open-math-agents/issues/182404) reports a positive lower bound for each fixed d ≥ 3, and the case d = 3 of the formula in Proposition 2. The [catalogue page](https://lefttosolve.com/p/mo-485413-large-power) states that formula without the term P(Neg_d).
* **Classical or known.** Lemma 3(a) follows directly from the real Wishart density (Edelman's [thesis](https://math.mit.edu/~edelman/publications/eigenvalues_and_condition_numbers.pdf), eq. (3.10)). Moments of the second smallest eigenvalue, as in Lemma 4, are known ([Wei, Theorem 1.6](https://arxiv.org/abs/1606.03931)). The moment comparison in Lemma 5(c) is also in [Ellis, Kindler, Lifshitz and Minzer](https://arxiv.org/abs/2401.15456) (Theorems 4.8 and 7.9 with Lemma 4.7).
* **The question** is due to Yaroslav Bulatov ([MathOverflow 485413](https://mathoverflow.net/questions/485413)).
