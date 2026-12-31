# Epperly–Webber Conjecture 7.1 and the generalized Nyström conjecture

Source: arXiv:2605.19096v2 (TeX read directly).

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Lean-verified for parts (a) and (b) ([details](lean/README.md)) and for the exact list in (c) and the fixed-size statement (d) ([details](lean-c-d/REPORT.md)); Theorem D2 and the separate error formulas are not. Not peer reviewed. Novelty and priority are not established.

**Notation.** K = R or C, α = 1 or 0. Haar = invariant law on the orthogonal/unitary group. Π_X = projection onto range X. ‖·‖ is Frobenius or Euclidean, ‖·‖_* nuclear. H/Ω = H − HΩ(Ω*HΩ)⁺Ω*H. "tail" = tail_q = the squared Frobenius error (for A) or trace error (for H) of the best rank-q approximation. ALG is assumed measurable, so that the expectations are defined (they may be infinite); it may also use independent randomness.

| Part | Statement | Result |
|---|---|---|
| (a) | sketch-and-solve is optimal | TRUE as stated |
| (b) | randomized SVD is optimal | TRUE as stated |
| (c) | Nyström is optimal in nuclear norm | FALSE as stated. For given (n,ℓ,q,r) it holds iff r = ℓ, or q = 0 and 2r ≤ n |
| (d) | generalized Nyström is not worst-case optimal | TRUE: explicit improvement for every fixed d, and a dimension-free version |

**Reduction used in (a), (b) and the true cases of (c).** Fix Ω and draw the input at random, independently of Ω. If the average loss ratio is ≥ β for every fixed full-rank Ω, Tonelli gives sup_input E_Ω[ratio] ≥ β for every random Ω, whatever its distribution or internal correlations. If Ω is rank deficient, extend its range to ℓ dimensions; the sketch is a function of the extended sketch, so the bound still holds. If Ω = ΨR with Ψ orthonormal and R invertible, the sketches by Ω and Ψ determine each other. So take Ω fixed and orthonormal.

## (b) Randomized SVD: PROVED

Here q + α < ℓ ≤ r; if ℓ = r the bound is 0 and there is nothing to prove, and if q = 0 no limit in a is needed. Let A = U D V*, with U, V independent Haar and D fixed with singular values √a (q times), 1 (r−q times), 0. Let P = Π_{AΩ} and T(A) = (2P − I)A.

1. T(A) has the same data as A. (2P−I)AΩ = AΩ, and 2P−I is unitary, so T(A)*T(A)Ω = A*AΩ.
2. T(A) has the same law as A. P = U P₀ U* with P₀ = Π_{DV*Ω} depending only on V, so T(A) = U(2P₀−I)DV*. Given V, U(2P₀−I) is Haar.
3. For G = ALG(data), 2E‖A−G‖² = E[‖A−G‖² + ‖T(A)−G‖²] ≥ ½E‖A−T(A)‖² = 2E‖(I−P)A‖².

So no algorithm beats the randomized SVD on this prior. Also ‖(I−P)A‖² = tr((A*A)/Ω), and V*Ω is random orthonormal. By CITED Lemma 6.2 of the source, E tr((A*A)/Ω)/(r−q) → ((r−ℓ)/(r−q))(1+q/(ℓ−q−α)) as a → ∞. ∎

## (a) Sketch-and-solve: PROVED

Here r + α < ℓ ≤ n, as the source's formula needs. Here the data have p ≥ 1 columns, as in the source and in Lean (with p = 0 no input has a nonzero residual). Take A = Q[I_r 0] with [Q Q_⊥] Haar, and B = b e₁*, b = Qx + Q_⊥z, with z uniform on the unit sphere of K^{n−r} and x uniform on the ball B_τ of K^r, all independent. Then rank A = r and ‖B−AA⁺B‖ = 1. The error is at least 1 + ‖x−g‖², where g is the top r-block of the first column of ALG.

Put M = Ω*Q, N = Ω*Q_⊥, so MM* + NN* = I; M has rank r a.s. Let Π = Π_M. It commutes with NN* = I − MM*. Hence N⁺ΠN is an orthogonal projection and W = I − 2N⁺ΠN is a unitary involution with NW = (I−2Π)N. Let δ = 2M⁺Nz and T(Q,x,z) = (Q, x+δ, Wz).

1. Same data: M(x+δ) + NWz = Mx + 2ΠNz + (I−2Π)Nz = Mx + Nz, and Ω*A is unchanged.
2. T is an involution (δ changes sign under z → Wz), and W is determined by the full frame [Q Q_⊥], so conditionally on the frame it is a fixed unitary and Wz is uniform.
3. Condition on the whole frame [Q Q_⊥], which T leaves fixed. Pair x ∈ B_τ ∩ (B_τ−δ) with x+δ. With L = ‖x−g‖², 2E L ≥ E[ (|B_τ∩(B_τ−δ)|/|B_τ|)·½‖δ‖² ].

As τ → ∞, Fatou gives liminf E L ≥ E‖M⁺Nz‖². This is the excess error of sketch-and-solve with a random orthonormal embedding, equal to ((n−ℓ)/(n−r))·r/(ℓ−r−α) by CITED Theorem 2.1 of the source. The supremum is at least the average for every τ. ∎

## (c) Randomized Nyström

β = ((r−ℓ)/(r−q))(1+q/(ℓ−q−α)), always with q+α < ℓ ≤ r ≤ n.

### True cases: PROVED
r = ℓ: β = 0, so the bound is empty. Now let q = 0, 2r ≤ n, and let H = P be a Haar-random rank-r projection, Ω fixed. A.s. PΩ and (I−P)Ω have rank ℓ, so K₀ = span(Ω,PΩ) has dimension 2ℓ. Also P = Π_{PΩ} + Π_F with F = range P ∩ Ω^⊥, dim F = r−ℓ, F ⊥ K₀. Unitaries that fix K₀ pointwise preserve the data and the law of P, so given the data F is Haar in K₀^⊥ (disintegrate over PΩ: the fibre is the set of subspaces of that dimension in K₀^⊥, on which the stabiliser acts transitively; conditional invariance by equivariant disintegration under the compact group fixing Ω pointwise, then restricted to the stabiliser of PΩ), of dimension n−2ℓ ≥ 2(r−ℓ). Choose F' ⊥ F in K₀^⊥ so that both are Haar given the data. For any G(data), with G' = G − Π_{PΩ},
2E‖P−G‖_* = E[‖Π_F−G'‖_* + ‖Π_{F'}−G'‖_*] ≥ E‖Π_F−Π_{F'}‖_* = 2(r−ℓ). Divide by tr P = r. ∎

### False cases: PROVED
Let r > ℓ, and let q ≥ 1, or q = 0 and 2r > n. Let Ω be random orthonormal. We give an ALG whose supremum is strictly below β. This refutes (c), which is claimed for every Ω and ALG.

**Setup.** Everything below is unitarily equivariant, so take H = diag(Λ, D, 0), with Λ the top q eigenvalues, D the other m = r−q ≥ 2, and tr D = 1 (tail = 1). E, Q, M are the coordinate spaces of the first r, first q and next m coordinates. When q = 0 there is no Λ, and every statement or condition about λ_q below (in Lemma 1, the perturbation principle and its neighbourhood) is omitted. F = E ∩ Ω^⊥ has dimension r−ℓ, with orthonormal basis B = [B_Q; B_M]. A.s. B_M is injective, since ℓ ≥ q gives Q ∩ Ω^⊥ = 0. Then
S := H/Ω = B(B_Q*Λ⁻¹B_Q + B_M*D⁻¹B_M)⁻¹B*,  range S = F.  (1)
Let f(Λ,D) = E tr S and h(D) = sup_Λ f, the case Λ⁻¹ = 0. S is increasing and concave in H, so h is concave, and symmetric in the entries of D.

**Lemma 1.** f ≤ β, and f(Λ_k,D_k) → β forces D_k → I/m and λ_q → ∞.
*Proof.* Averaging over permutations gives h(D) ≤ h(I/m) = β (Lemma 6.2 of the source).
- *Strictness.* Let D' = diag(x,y,…,y), x > y > 0, trace 1. If h(D') = β, then h is constant on the segment to I/m. By Gauss–Markov, (B_M*D⁻¹B_M)⁻¹ = min{W*DW : W*B_M = I}, with unique minimiser D⁻¹B_M(B_M*D⁻¹B_M)⁻¹. Equality in concavity forces a.s. a common minimiser for D' and I/m, so range B_M is D'-invariant, i.e. contains e₁ or is orthogonal to it. But range B_M is a Haar subspace of M of dimension r−ℓ, with 0 < r−ℓ < m as ℓ > q (if q = 0, as ℓ ≥ 1). Contradiction.
- *D_k.* If the largest entry of D is ≥ 1/m+ε, averaging the others gives h(D) ≤ h(diag(x,y,…)), x ≥ 1/m+ε. This is concave in x with maximum at 1/m, hence nonincreasing, so it is ≤ its value at 1/m+ε (small ε), which is < β.
- *Λ_k.* If λ_q ≤ L along a subsequence, (1) with Λ = diag(∞,…,∞,L) and D_k → I/m gives a limit E tr(B_Q*Λ⁻¹B_Q + mB_M*B_M)⁻¹ < β by dominated convergence. ∎

**Perturbation principle.** Let N = HΩ(Ω*HΩ)⁺Ω*H and let G be a Hermitian function of the data, supported on Ω^⊥, with ‖G‖_* ≤ C·tail. Suppose that a.s. S and G converge to S_∞, G_∞ whenever D → I/m and λ_q → ∞ (the condition on λ_q is omitted when q = 0), and that
Γ := E[tr(P_F G_∞) − ‖(I−P_F)G_∞(I−P_F)‖_*] > 0.
Then ALG = N + λG has supremum < β for small λ > 0.
*Proof.* φ_λ(H) = E‖S−λG‖_* is convex in λ, φ₀ ≤ β, φ_λ ≤ φ₀ + Cλ. The bracket is minus the one-sided derivative at λ = 0 of ‖S_∞−λG_∞‖_*. By dominated convergence the limit value φ_λ^∞ is ≤ β − λΓ/2 for some λ = λ₀. Near the limit, S ≤ 2S_{I/m,∞}, which is integrable, so φ_{λ₀} ≤ β − λ₀Γ/4 whenever D is close to I/m and λ_q is large. Convexity gives φ_λ ≤ β − λΓ/4 there for 0 < λ ≤ λ₀. Elsewhere φ₀ ≤ β−η by Lemma 1, so φ_λ ≤ β−η+Cλ. Take λ < min(λ₀, η/C). ∎

**Case q ≥ 1.** Let Q̂ span the top-q eigenspace of N, ν = λ_{q+1}(N), σ₁ ≥ … ≥ σ_q the singular values of Ω*Q̂, x̂ the right singular vector for σ_q, and v = (I−Π_Ω)Q̂x̂. Put G = ν vv* on the event 𝓔 = {σ_q < δ, σ_{q−1} ≥ δ₀} (second condition dropped if q = 1), 0 < δ < δ₀ < 1, and G = 0 otherwise or if Q̂ is not unique. Since N ≤ H, ν ≤ λ_{q+1}(H) ≤ tail.
- *Limits.* By (1) S converges, so N = H−S has Q̂ → Q. By a Schur complement, λ_{q+1}(N) tends to the top eigenvalue of I/m − (S_∞)_{MM}. This is ≤ 1/m, and equals 1/m because (S_∞)_{MM} vanishes on M ⊖ P_M F, of dimension ℓ−q ≥ 1. So ν → 1/m. The boundary of 𝓔 has probability 0.
- *P(𝓔) > 0.* Exactly min(q, n−ℓ) ≥ 1 of the σ_i are not identically 1, and they have a positive joint density on the ordered part of (0,1)^{min(q,n−ℓ)}.
- *Gain.* N, G and S are unitarily equivariant and the norms invariant, so Γ is unchanged if, instead of H diagonal and Ω random, Ω is fixed and the eigenframe (Q, M, …) of H is independently Haar. In that representation condition on Ω and Q; then M is Haar in Q^⊥, and M₀ is Haar in (Q ⊕ Ω₀)^⊥, which gives the uniform small-ball bound. Take principal vectors ω_i ∈ range Ω with ⟨ω_i,Qx_j⟩ = σ_iδ_ij; ω_i for i > q span Ω₀ = Ω ∩ Q^⊥. M₀ = M ∩ Ω₀^⊥ has dimension ≥ (r−q)−(ℓ−q) = r−ℓ ≥ 1. Let s = σ_q, p = Π_{M₀}ω_q, m₀ = −s p/‖p‖², ξ_i = −⟨ω_i,m₀⟩/σ_i for i < q, and f = Qx_q + Σ_{i<q} ξ_iQx_i + m₀. Then f ∈ E and f ⊥ Ω, so f ∈ F. Also ‖f−Qx_q‖² ≤ (s²/‖p‖²)(1+q/δ₀²). The law of ‖p‖/√(1−s²) does not depend on s, and ‖p‖ > 0 a.s. So for δ small, on 𝓔, ‖f‖² ≤ 4/3 with conditional probability ≥ 0.9. Since ⟨f,v⟩ = ⟨f,Qx_q⟩ = 1, then ‖P_F v‖² ≥ 3/4, while ‖v‖² ≤ 1. The bracket in Γ is ν(2‖P_F v‖² − ‖v‖²), with conditional mean ≥ (1/m)(0.9·½ − 0.1) > 0. So Γ > 0. ∎

**Case q = 0, 2r > n.** Let j = min(ℓ, n−r), Û the top-j left singular space of (I−Π_Ω)HΩ, ν = λ₁(N) ≤ tail, G = ν(I−Π_Ω−Π_Û) (G = 0 if Û is not unique). At H = I/r on E, (I−Π_Ω)HΩ has rank exactly j, so G is continuous there; ν → 1/r and F ⊂ (Ω ⊕ Û)^⊥, of dimension n−ℓ−j. So Γ = (1/r)(2(r−ℓ) − (n−ℓ−j)), i.e. (2r−n)/r if j = ℓ and (r−ℓ)/r if j = n−r. Both are positive. ∎

Example: K = C, n = r = 2, ℓ = 1, q = 0 (r = n is allowed by "ℓ ≤ r ≤ n"). By hand: for D = diag(1,μ)/(1+μ) with 0 < μ < 1, tr S = (μ/(1+μ))/T with T uniform on [μ,1], so h(D) = μ ln(1/μ)/(1−μ²) < 1/2 = β; at μ = 1 the gain term is strict. This example is not used in the proof.

## (d) Generalized Nyström

Let GN = AΩ(Ψ*AΩ)⁺Ψ*A, k > ℓ+α.

### Theorem D1 (fixed d): PROVED
All comparisons in (d) are within full-rank embeddings. Let Ω be full rank and rotation invariant, Ψ ∈ K^{d×k} an independent random orthonormal embedding, and
GN⁺ = GN + Ψ(Ψ*A − Ψ*GN).
For every A of rank ≥ ℓ, with R = (I−Π_{AΩ})A,
E‖A−GN⁺‖² = ((d−k)/(d−ℓ))·((k−α)/(k−ℓ−α))·E‖R‖²,
while E‖A−GN‖² = (1 + ((d−k)/(d−ℓ))·ℓ/(k−ℓ−α))·E‖R‖².
The factors differ by exactly (k−ℓ)/(d−ℓ) > 0. So for r ≥ k the worst-case ratio over rank-r A drops strictly below the generalized Nyström value for the same embeddings. By Theorem 4.2(b) of the source that value is the least generalized Nyström can reach with any embeddings, so GN is not worst-case optimal.

*Proof.* A−GN⁺ = (I−ΨΨ*)(A−GN), so ‖A−GN‖² − ‖A−GN⁺‖² = ‖Ψ*(A−GN)‖². With Y = AΩ, A = YY⁺A + R and Ψ*GN = Π_{Ψ*Y}Ψ*A, so Ψ*(A−GN) = (I−Π_{Ψ*Y})Ψ*R. Let [Q Q_⊥] be unitary with range Q = range Y, M = Ψ*Q, N = Ψ*Q_⊥. Conditionally on Ω, rotation invariance on Q^⊥ gives E‖(I−Π_M)NQ_⊥*R‖² = ‖R‖²·E tr((I−Π_M)NN*)/(d−ℓ). Since NN* = I−MM*, the trace is k−ℓ. The GN formula is CITED (Theorem 2.1 applied given Ω). Finally 1 + ((d−k)/(d−ℓ))ℓ/(k−ℓ−α) − (k−ℓ)/(d−ℓ) = ((d−k)/(d−ℓ))(1+ℓ/(k−ℓ−α)). ∎

The correction is the projection onto {X : Ψ*X = Ψ*A}. That projecting onto a convex set containing A never hurts is known (Tropp–Yurtsever–Udell–Cevher, arXiv:1609.00048, §5.1). For fixed sketch widths this gain vanishes as d → ∞, hence D2.

### Theorem D2 (dimension-free): PROVED
Let q+α < ℓ, ℓ+α < k, Ω and Ψ independent Gaussian (full rank), GN_q the best rank-q approximation of GN, and C = (1+q/(ℓ−q−α))(1+ℓ/(k−ℓ−α)). There are λ, η > 0 depending only on (q,ℓ,k,K) such that for all d ≥ k, n ≥ ℓ and all A of rank > q,
E‖A − (1−λ)GN − λGN_q‖² ≤ (C−η)‖A−[[A]]_q‖².
C is the supremum for GN over all dimensions, and by the source's Theorem 4.2(b) no embeddings do better with GN.

*Proof.* Normalise tail = 1; by invariance A = diag(Λ,D), Λ the top q singular values, ‖D‖ = 1.

*Step 1 (near-extremal inputs).* Inputs with rank A ≤ ℓ are recovered exactly by GN, so assume rank A > ℓ. When q = 0, the statements about σ_q in Steps 1 and 3 are omitted and GN₀ = 0. E‖A−GN‖² ≤ (1+ℓ/(k−ℓ−α))·E tr(A*A/Ω) (by the formula for E‖A−GN‖² in Theorem D1, which for a Gaussian Ψ is the Gaussian case of the source's Theorem 2.1 applied conditionally on the right sketch and has no larger factor; since (d−k)/(d−ℓ) ≤ 1 and E‖R‖² = E tr(A*A/Ω)). Let Ω₁ be the top q rows of Ω, Ω₂ the rest, T = Ω₂*D²Ω₂, so E T = I. The variational formula tr(H/Ω) = min_X tr((I−ΩX)*H(I−ΩX)) gives two bounds.
 (i) With X = 0 on the D-columns, and since replacing T by T+εI only raises the minimum over the top columns (T may be singular): E tr(A*A/Ω) ≤ 1 + E tr(Λ⁻² + Ω₁(T+εI)⁻¹Ω₁*)⁻¹ ≤ 1 + E tr(Λ⁻² + Ω₁Ω₁*/(1+ε))⁻¹, by Jensen, as T ↦ (Λ⁻²+Ω₁(T+εI)⁻¹Ω₁*)⁻¹ is concave, T is independent of Ω₁ and E(T+εI) = (1+ε)I. Let ε ↓ 0: E tr(A*A/Ω) ≤ 1 + E tr(Λ⁻² + Ω₁Ω₁*)⁻¹. If σ_q(A) ≤ L this is below 1+q/(ℓ−q−α) by a margin depending only on L, q, ℓ, K.
 (ii) With Λ = ∞ and D-columns of X in ker Ω₁ (orthonormal basis Z₀, dimension ℓ−q ≥ 1): Z₀*TZ₀ is invertible since rank D > ℓ−q; the D-columns cost 1 − tr((Z₀*TZ₀)⁻¹Z₀*Ω₂*D⁴Ω₂Z₀). If D² has an entry x, let w₀ be the matching Gaussian vector in K^{ℓ−q}. Jensen over the other rows bounds the expected subtracted term below by E[x²|w₀|²/(1−x+x|w₀|²)] > 0, a bound that stays away from 0 for x ∈ [ε,1].
So if E‖A_j−GN‖² → C along inputs of any dimensions, then σ_q(A_j) → ∞ and σ_{q+1}(A_j) → 0.

*Step 2 (limit).* Along such a sequence Ω₂*D²Ω₂ → I_ℓ and Ψ₂*D²Ψ₂ → I_k in probability. Given Ω₂, the k×ℓ matrix g = Ψ₂*DΩ₂ has iid rows of covariance Ω₂*D²Ω₂ → I, so g tends in law to an iid standard Gaussian matrix independent of (Ω₁,Ψ₁). So DΩ₂ and DΨ₂ are asymptotically isometries: their Gram matrices tend to the identity, which justifies taking Frobenius norms in the coordinates below. The inner product of D with DΩ₂XΨ₂*D is tr(XΨ₂*D³Ω₂) → 0 for tight X, since E|(Ψ₂*D³Ω₂)_ij|² = ‖D³‖² ≤ ‖D‖_op⁴. Let g₀ = gZ₀, Φ = [Ψ₁* g₀] (k×ℓ, iid Gaussian in the limit) and Φ' = Φ + [gΩ₁⁺Λ⁻¹ 0] → Φ. As Ψ*AΩ = Φ' diag(Λ,I)[Ω₁; Z₀*], in the isometric coordinates
GN = [[I, 0],[Ω₁⁺Λ⁻¹, Z₀]]·Φ'⁺·[Ψ₁*Λ, I],  Φ'⁺Ψ₁*Λ = [Λ;0] − Φ'⁺gΩ₁⁺.
So GN has blocks X₁₁ = Λ + O(1), X₁₂ → (Φ⁺)₁, X₂₁ → Ω₁⁺ − Z₀(Φ⁺)₂gΩ₁⁺, X₂₂ → Z₀(Φ⁺)₂, and
‖A−GN‖² → 1 + ‖Ω₁⁺‖² + ‖Φ⁺gΩ₁⁺‖² + ‖Φ⁺‖² in law. As gΩ₁⁺ is independent of Φ given Ω₁, the limit has mean C.

*Step 3 (truncation).* Write GN = R₀ + E₀, with R₀ = [[X₁₁,X₁₂],[X₂₁,X₂₁X₁₁⁻¹X₁₂]] of rank q and E₀ → [[0,0],[0,X₂₂]] bounded in probability. Let Π, Π' project onto the top-q left and right singular spaces of GN. As σ_{q+1}(GN) ≤ ‖E₀‖, both (I−Π)R₀ and R₀(I−Π') are bounded by 2‖E₀‖. Then (I−Π)R₀(I−Π') = [(I−Π)R₀]·R₀⁺·[R₀(I−Π')] → 0, as ‖R₀⁺‖_op → 0. Since σ_q(R₀) → ∞, Π and Π' tend to the first-block projections. So GN−GN_q = (I−Π)GN(I−Π') → [[0,0],[0,X₂₂]]. Hence ‖A−GN_q‖² converges in law to the limit in Step 2 without ‖(Φ⁺)₂‖², with mean C − (ℓ−q)/(k−ℓ−α).

*Step 4 (expectations).* ‖A−GN‖² converges in law with means tending to C, the mean of its limit, so it is uniformly integrable. As ‖GN−GN_q‖ ≤ ‖GN−[[A]]_q‖ ≤ ‖GN−A‖+1, so is ‖A−GN_q‖². So E‖A−GN_q‖² → C − (ℓ−q)/(k−ℓ−α). Therefore there is η₁ > 0 such that every A has either E‖A−GN‖² ≤ C−η₁, or E‖A−GN_q‖² ≤ C − (ℓ−q)/(2(k−ℓ−α)). Always E‖A−GN_q‖² ≤ 6C+4. The error is convex in λ, so a small λ gives a uniform η. ∎

## Checks: COMPUTED (`check.py`, `check_cond.py`, fixed seeds; illustration only)
- (a), (b): data preserved to rounding error; half-gaps match the constants (complex 0.3816±0.0031 vs 0.3810 and 0.2500 vs 0.2500; real 0.642±0.084 vs 0.571, heavy-tailed, and 0.2656±0.0012 vs 0.2667).
- (c), q = 0: gain/λ equals 2r−n or r−ℓ in six cases, including 0 at 2r = n.
- (c), q ≥ 1: with a loose cutoff δ = 0.35 the gain was positive in four cases and negative in one (complex n,q,ℓ,r = 12,1,3,4). The proof needs δ small. Conditional on σ_q = 0.1 and 0.03, gain/λ is 0.58 to 0.96 in all three q = 1 cases tried, including that one. At σ_q = 0.35 it is zero or negative.
- (d): D1 factors 1.3824 / 0.9549 vs 1.3810 / 0.9524 (complex), 1.590 / 1.165 vs 1.571 / 1.143 (real). D2 at tail rank 150: 2.356 / 1.781 vs limits 2.400 / 1.800 (complex), 2.88 / 2.18 vs 3.00 / 2.25 (real).

## Not settled
- The true minimax constant in (c) when the conjecture fails; the proof gives no explicit gap.
- Whether GN⁺ or any other estimator is minimax for two-sided sketches; no explicit η in D2.
- (c) in other norms.
