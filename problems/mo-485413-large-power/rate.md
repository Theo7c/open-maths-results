# An explicit rate for the random projection problem

*Work in progress, 26 December 2026. AI-assisted. **Paper-reviewed by AI, not fully Lean-verified.** Not peer reviewed and not checked by a human mathematician. Novelty is not established. See [provenance](RATE-PROVENANCE.md). Left to Solve catalogue ID: `mo-485413-large-power`.*

This note adds a rate to the limit theorem in this folder. The limit itself is [verified in Lean](lean/README.md). The rate below is not.

## 1. Result

Let v₁,…,v_d be independent uniform unit vectors in ℝ^d, A = (I − v_d v_dᵀ)⋯(I − v₁v₁ᵀ), and

p_{d,s} = Pr( tr(A^s) < ‖A^s‖\_F² ), F(d) = limsup_{s→∞} p_{d,s}, Λ = 1 + log d (natural logarithm).

**Main theorem.** For every integer d ≥ 1,

> **F(d) ≤ 4.7·10⁶ · (1 + log d) · d^(−1/2).**

The proof gives three bounds. They differ only in the eigenvalue-gap estimate used.

| | Gap estimate used, P(no δ-gap) ≤ | Bound on F(d), all d ≥ 1 | Below 1 from about |
|---|---|---|---|
| **C1** | √(2δ), Lean-verified in this folder | 190 Λ^(2/5) d^(−1/5) | d = 10^14.5 |
| **C2** | (3/2)δ, Theorem L | 4200 Λ^(2/3) d^(−1/3) | d = 10^13.9 |
| **C3** | 1125 δ², Theorem Q | 4.7·10⁶ Λ d^(−1/2) | d = 10^16.5 |

**Limits.**

* A bound above 1 is trivially true. So these bounds say nothing for d below about 10^14, and the main theorem says nothing for d below about 10^16.5. Only the order in d is of interest.
* The exponent 1/2 is not optimal: the later [sharp rate note](sharp-rate.md), which is also only paper-reviewed by AI, shows that F(d) has exact order 1/d. The constants here are not optimised.
* The earlier [manuscript](proof.md) gives O(d^(−1/4)(log d)^(1/2)), without explicit constants, for the probability that A has no dominant simple real eigenvalue in (0,1). That probability is an upper bound for F(d). This note states its bounds for F(d) only.

## 2. Setup and facts used

X is d×d with independent N(0,1) entries and columns x₁,…,x_d. M = XᵀX, W = M/d, λ = λ_min(M), R = M⁻¹, Sig = λ tr R, w = ‖W‖. U is the off-diagonal part of W, and K_W is the antisymmetric matrix with entries K_W(b,c) = ½ sg(b,c) U_bc, where sg(b,c) = 1 for c < b, −1 for b < c and 0 for b = c. Put

η² = 4(λ/d)² ‖W^(−1/2) K_W W^(−1/2)‖\_F².

For 0<δ<1, "δ-gap" means that the smallest eigenvalue of W is at most (1−δ) times every other eigenvalue. Almost surely X is invertible and all eigenvalues in this note are distinct and nonzero, because a non-zero polynomial vanishes with probability 0.

**Facts with a Lean proof in this folder.** Names refer to [B301Solution.lean](lean/B301Solution.lean).

* (S1) `fin_limsup_le`: if every X in an event 𝒢 has independent columns and satisfies the conclusion `PencilDom` of (S2), then F(d) ≤ P(𝒢ᶜ).
* (S2) `criterion`, with `fin_skew_bound` (which gives ‖K_W‖ ≤ Λ‖W‖). `PencilDom` holds if for some 0<δ≤1/2 there is a δ-gap, max|W_ii−1| ≤ ρ, w ≤ w₀, and with m = 1−ρ

  (1) ρ+η < δ/4 and 2ρ + 2Λw₀η/m + (λ/d)w₀/m ≤ δ/2.

* (S3) `diag_union`: P(max|W_ii−1| ≥ u) ≤ 2d e^(−du²/8), 0<u≤1.
* (S4) `gap_bound`: P(no δ-gap) ≤ √(2δ), 0<δ≤1/2, d ≥ 2.
* (S5) `lamMin_le_inv_col`: λ ≤ R_ii / Σ_j R_ji². (Use the i-th column of R as a test vector for M.)

**(S6) Permutation average.** The average over σ ∈ S_d of η², with the columns relabelled by σ, is at most

(λ²/3)[2Σ_a (‖x_a‖²/d)² R_aa² + Σ_{a,c} R_aa R_cc U_ac²].

*Proof.* This computation is inside the Lean proof of `etaSq_perm_average`, whose final statement is slightly weaker. As W⁻¹ = dR, η² = λ² Σ_{a,b,c,e} R_ab U_bc R_ce U_ae sg(b,c) sg(a,e). Relabelling the columns only replaces the order used in sg by a random one. For b≠c and a≠e the average of sg(b,c)sg(a,e) over all orders is

⅓( 1[a=b] + 1[c=e] − 1[b=e] − 1[a=c] + 1[a=b, c=e] − 1[b=e, a=c] ).

So the average of η² is (λ²/3)[2Σ_a R_aa (URU)\_aa − 2Σ_a ((RU)\_aa)² + Σ_{a,c} R_aa R_cc U_ac² − Σ_{a,b} R_ab² U_ab²]. Drop the two negative sums. Let D be the diagonal part of W, so U = W−D. Since WR = I/d, URU = DRD + (W−2D)/d, and its (a,a) entry is D_aa² R_aa − D_aa/d ≤ D_aa² R_aa, with D_aa = ‖x_a‖²/d. ∎

**(S7) Norm bound.** P(w > 36) ≤ e^(−d/4) for every d ≥ 1.

*Proof.* Take a maximal 1/2-separated set 𝒩 in the unit sphere. The balls of radius 1/4 around its points are disjoint and lie in the ball of radius 5/4, so |𝒩| ≤ 5^d. By maximality 𝒩 is a 1/2-net, so ‖X‖ ≤ 2 max_{c∈𝒩} ‖Xc‖. For a fixed unit vector c, ‖Xc‖² ~ χ²_d and E e^(χ²_d/4) = 2^(d/2), so P(‖Xc‖² ≥ 9d) ≤ 2^(d/2) e^(−9d/4). The union bound gives exp(d(log 5 + ½ log 2 − 9/4)) ≤ e^(−d/4). Off this event ‖X‖² ≤ 36d. ∎

## 3. Direct second-moment bound for η

### 3.1 Block lemma

Fix i. Write x_i = Σ_{j≠i} a_j x_j + g n, where n is a unit normal to the other columns, and a = a^(i).

**Lemma A.** For d ≥ 6 and N = ⌊(d−1)/5⌋, E|a^(i)|⁻⁴ ≤ 320/N². For d ≥ 1000 this is at most 8100/d².

*Proof.* Choose N disjoint blocks B of five indices j ≠ i. Fix one. Let O be the columns outside B∪{i} and P the orthogonal projection onto (span O)^⊥, which has dimension 6. As n ⟂ O, Pn = n, so P x_i = Σ_{j∈B} a_j P x_j + g n. Let E_B = span{P x_j : j∈B}, of dimension 5 and orthogonal to n. Projecting onto E_B,

P_{E_B} x_i = Σ_{j∈B} a_j P x_j, so |P_{E_B} x_i|² ≤ |a_B|² Γ² with Γ² = Σ_{j∈B}|P x_j|² (Cauchy–Schwarz).

* Given all columns except x_i, E_B and Γ are fixed and |P_{E_B}x_i|² ~ χ²₅. From z⁻² = ∫₀^∞ s e^(−sz) ds and E e^(−sχ²₅) = (1+2s)^(−5/2), E(χ²₅)⁻² = ∫₀^∞ s(1+2s)^(−5/2) ds = 1/3.
* Given O, Γ² ~ χ²₃₀, so EΓ⁴ = 30·32 = 960.

Hence E|a_B|⁻⁴ ≤ 960/3 = 320. Since |a|² ≥ Σ_B|a_B|² and t ↦ t⁻² is convex, |a|⁻⁴ ≤ N⁻²·(average over B of |a_B|⁻⁴). Take expectations. Finally N ≥ (d−5)/5 gives 320/N² ≤ 8000/(d−5)² ≤ 8100/d² for d ≥ 1000. ∎

### 3.2 The key inequality

**Lemma B.** Almost surely λR_ii ≤ 1/(1+|a^(i)|²) ≤ |a^(i)|⁻². Hence for d ≥ 1000,

(2) E[λ² Σ_i R_ii²] ≤ 8100/d, and E Sig² ≤ 8100.

*Proof.* The i-th column of R is proportional to (1 at i, −a_j at j≠i), because X times that vector is g n, which is orthogonal to every x_j, j≠i. So Σ_j R_ji² = R_ii²(1+|a|²), and (S5) gives the first claim. Square, take expectations with Lemma A and sum over i. Then Sig² = (Σ_i λR_ii)² ≤ d Σ_i λ²R_ii². ∎

### 3.3 Row version of the permutation average

Let G = {‖x_a‖² ≤ 1.05 d for all a, and w ≤ 36}. It does not change when columns are relabelled.

**Lemma C.** For d ≥ 1000, E[1_G η²] ≤ 13.335·8100/d ≤ 108,014/d.

*Proof.* On G, Σ_c U_ac² ≤ (W²)\_aa ≤ w W_aa ≤ 36·1.05 = 37.8, using W² ≤ wW. By 2R_aa R_cc ≤ R_aa²+R_cc² and the symmetry of U,

Σ_{a,c} R_aa R_cc U_ac² ≤ Σ_a R_aa² Σ_c U_ac² ≤ 37.8 Σ_a R_aa².

By (S6) the permutation average of η² is at most (2·1.05²+37.8)/3 = 13.335 times λ²ΣR_aa². The law of X, the set G and λ²ΣR_aa² are all invariant under relabelling. So E[1_Gη²] = E[1_G·average] ≤ 13.335 E[λ²ΣR_aa²]. Apply (2). ∎

**Lemma D.** On G, λ ≤ 1.05 Sig.

*Proof.* Cauchy–Schwarz for M gives 1 ≤ M_ii R_ii ≤ 1.05 d R_ii. Multiply by λ, sum over i and divide by d. ∎

## 4. Gap estimates

### 4.1 One-column identities

For K ≥ 1 let X_K be a d×(d−K+1) standard Gaussian matrix, S = X_K X_Kᵀ, with nonzero eigenvalues μ₁<μ₂<…. Put Q_K(δ) = P(μ₁ ≥ (1−δ)μ₂). For K = 1 the nonzero eigenvalues are those of M, so **P(no δ-gap) ≤ Q₁(δ)**.

Remove one column x. The rest, Y, is d×(d−K). YYᵀ has nonzero eigenvalues m₁<m₂<… with unit eigenvectors w_i, and a K-dimensional kernel. Let b_i = ⟨w_i,x⟩ and r = |projection of x onto the kernel|. Given Y, the b_i are iid N(0,1), r ~ χ_K, and all are independent. Define 𝒴 = m₂/(m₂−m₁) ≥ 1. Since Y has the law of X_{K+1},

(3) P(𝒴 > y) ≤ Q_{K+1}(1/y).

Almost surely μ₁<m₁<μ₂<m₂, and μ = μ₁, μ₂ both solve

(4) r²/μ − Σ_i b_i²/(m_i−μ) = 1.

**Lemma E.** If μ₁ ≥ (1−δ)μ₂ then

* (G1) b₁² ≤ r² 𝒴 δ² / (4(1−δ)),
* (G2) b₁² ≤ r² δ/(1−δ). This also holds when Y has only one column.

*Proof.* (G2): the terms i ≥ 2 of (4) at μ₁ are positive, so b₁²/(m₁−μ₁) ≤ r²/μ₁. Use m₁−μ₁ ≤ μ₂−μ₁ ≤ δμ₂ ≤ μ₁δ/(1−δ).

(G1): put p = m₁−μ₁ and q = μ₂−m₁. Subtract the two equations (4) and divide by μ₂−μ₁:

(5) b₁² = pq [ r²/(μ₁μ₂) + Σ_{i≥2} b_i²/((m_i−μ₁)(m_i−μ₂)) ].

As m_i ≥ m₂, the sum is at most (m₂−μ₁)⁻¹ Σ_{i≥2} b_i²/(m_i−μ₂), and by (4) at μ₂ the last sum equals r²/μ₂ − 1 + b₁²/q. Drop the −1 and collect b₁²:

b₁² (1 − p/(m₂−μ₁)) ≤ pq (r²/μ₂)(1/μ₁ + 1/(m₂−μ₁)) = pq r² m₂ / (μ₁μ₂(m₂−μ₁)).

The bracket on the left is (m₂−m₁)/(m₂−μ₁), so b₁² ≤ pq r²𝒴/(μ₁μ₂). Finally pq ≤ (μ₂−μ₁)²/4. With g = 1−μ₁/μ₂ ≤ δ, (μ₂−μ₁)²/(μ₁μ₂) = g²/(1−g) ≤ δ²/(1−δ). ∎

**Constants.** e_K = E χ_K: 0.7979, 1.2534, 1.5958, 1.8800, 2.1277, 2.3500 for K = 1,…,6. a = √(2/π)·√(4/3) < 0.92132. For independent b₁ and r, P(|b₁| ≤ t r) ≤ √(2/π) t e_K.

**Lemma F.** For 0<δ≤1/4:

* (i) Q_K(δ) ≤ a e_K √δ, if d ≥ K+1.
* (ii) Q_K(δ) ≤ ½ a e_K δ · E√(min(𝒴, 4/δ)), if d ≥ K+2.

*Proof.* 1/(1−δ) ≤ 4/3. (i) is (G2). For (ii), (G1) and (G2) together give b₁² ≤ (4/3) r² δ min(1, 𝒴δ/4). Condition on Y. ∎

### 4.2 Linear gap theorem

**Theorem L.** For d ≥ 4 and 0<δ≤1/2, **P(no δ-gap) ≤ (3/2) δ**. For δ ≤ 1/4 the constant is 1.212.

*Proof.* For L ≥ 4, E√(min(𝒴,L)) ≤ 2 + ½∫₄^L y^(−1/2) P(𝒴>y) dy, and (3) applies with 1/y ≤ 1/4.

1. (i): Q₃(η) ≤ 1.4703 √η.
2. (ii) with K = 2: Q₂(η) ≤ 0.57736 η (2 + 0.7352 log(1/η)).
3. For K = 1: E√𝒴 ≤ 2 + ½·0.57736·(2∫₄^∞ y^(−3/2)dy + 0.7352∫₄^∞ y^(−3/2) log y dy) ≤ 3.2961. The integrals are 1 and 2+log 4.
4. (ii) with K = 1: Q₁(δ) ≤ ½·0.92132·0.7979·3.2961 δ ≤ 1.212 δ for δ ≤ 1/4.

For 1/4<δ≤1/2, (G1) holds with 1/(1−δ) ≤ 2, so a becomes √(2/π)√2 and the constant is 1.484. ∎

### 4.3 Quadratic gap theorem

(G1) says b₁ is small. The second eigenvalue equation also forces r into a narrow window.

**Lemma G.** Let D_K = sup_r (r²/2) f_{χ_K}(r), where f is the density of χ_K. D₁ ≤ 0.2936, D₂ ≤ 0.5798, D₃ ≤ 0.8640. For 0<δ≤1/4 and d ≥ K+2,

Q_K(δ) ≤ 2.3034 D_K δ² E[𝒴^(3/2); 𝒴 ≤ 1/(4δ)] + a e_K √δ · P(𝒴 > 1/(4δ)).

*Proof.* The second term is (G2) on {𝒴 > 1/(4δ)}. Now let 𝒴 ≤ 1/(4δ), i.e. m₂−m₁ ≥ 4δm₂. Put c(λ) = 1+Σ_{i≥2} b_i²/(m_i−λ) and Φ(λ) = λc(λ), increasing on (0,m₂). Equation (4) times μ reads r² − b₁²μ/(m₁−μ) = Φ(μ). At μ₁<m₁ this gives r² > Φ(μ₁), and at μ₂>m₁ it gives r² < Φ(μ₂). On the event, μ₁ ≥ (1−δ)μ₂ > (1−δ)m₁ and μ₂ ≤ μ₁/(1−δ) < m₁/(1−δ). The last number is below m₂, since m₁ ≤ (1−4δ)m₂. So

Φ((1−δ)m₁) < r² < Φ(m₁/(1−δ)).

These end points depend on Y and (b_i)\_{i≥2} only, not on b₁ or r. The logarithm of their ratio is at most the sum of two parts:

* from the factor λ: 2 log(1/(1−δ)) ≤ 2.302 δ ≤ 2.302 δ𝒴;
* from c: log[(m₂−(1−δ)m₁)/(m₂−m₁/(1−δ))], because (m_i−λ₀)/(m_i−λ₁) is largest at i = 2. Scale m₂ = 1 and put D = 1−m₁ = 1/𝒴 ≥ 4δ. The ratio is 1 + m₁δ(2−δ)/(D−δ) ≤ 1 + 2δ/(3D/4), so the log is at most (8/3)δ𝒴.

The total is at most 5δ𝒴. The density of log r² at log ϱ² is (ϱ/2)f(ϱ). By (G1), given r = ϱ, the probability that b₁ is small enough is at most √(2/π)·ϱ·δ√(𝒴/(4(1−δ))) ≤ ½aϱδ√𝒴. Integrating over the window gives at most ½aδ√𝒴 · 5δ𝒴 · D_K, and ½·5·a ≤ 2.3034. ∎

**Theorem Q.** For d ≥ 7 and 0<δ<1, **P(no δ-gap) ≤ 1125 δ²**.

*Proof.* Six levels. log⁺ = max(log, 0). A tail bound P(𝒴>y) ≤ τ(y) is used from the point y₀ on, with E𝒴^(3/2) ≤ y₀^(3/2) + (3/2)∫\_{y₀} y^(1/2) τ(y) dy.

1. (i): Q₆(η) ≤ 2.1652 √η.
2. (ii), K = 5: Q₅(η) ≤ 0.98015 η (2 + 1.0826 log(1/η)) for η ≤ 1/4.
3. (ii), K = 4: E√𝒴 ≤ 2 + ½·0.98015·(2 + 1.0826(2+log 4)) ≤ 4.7767, so Q₄(η) ≤ 4.14 η. For η>1/4 this is trivial.
4. Lemma G, K = 3, y₀ = 4.14: E[𝒴^(3/2); 𝒴≤1/(4δ)] ≤ 3·4.14·√(1/(4δ)). So Q₃(δ) ≤ (2.3034·0.8640·1.5·4.14 + 1.4703·4·4.14) δ^(3/2) ≤ 36.8 δ^(3/2), trivial for δ>1/4.
5. Lemma G, K = 2, y₀ = 36.8^(2/3) ≥ 11: E[…] ≤ 36.8 + 55.2 log⁺(1/(44δ)). So Q₂(δ) ≤ δ²(390 + 74 log⁺(1/(44δ))), trivial for δ>1/4.
6. K = 1, y₀ = √390: E𝒴^(3/2) ≤ 390^(3/4) + 3·390/390^(1/4) + 1.5·74·4/√44 ≤ 418.1.
7. Lemma G, K = 1: Q₁(δ) ≤ 2.3034·0.2936·418.1 δ² + 0.7352·√δ·16δ²(390 + 74 log⁺(1/(176δ))). We may assume δ ≤ 1125^(−1/2). Also √δ log(1/(176δ)) ≤ 2/(e√176). The total is at most 1124 δ². ∎

In simulations at d = 7, 20 and 50 the frequency of no δ-gap was about 0.2 δ², so we do not expect the exponent 2 to improve. This is numerical evidence only.

## 5. Proof of the rate theorems

Let d ≥ 1000 and 0<δ≤1/2. In (1) take w₀ = 36, ρ = δ/20 (so m ≥ 0.975), and require

η ≤ δ/(211Λ), λ/d ≤ δ/739.

Then 2ρ = 0.1δ, 2Λ·36η/m ≤ 0.34999δ and 36(λ/d)/m ≤ 0.04997δ. The sum is below 0.5δ, and ρ+η ≤ 0.055δ < δ/4. So (1) holds. As ρ ≤ 0.025, max|W_ii−1| ≤ ρ and w ≤ 36 imply G. The failure probabilities are:

| Event | Cost |
|---|---|
| no δ-gap | γ(δ), from (S4), Theorem L or Theorem Q |
| max\|W_ii−1\| > δ/20 | 2d exp(−dδ²/3200) |
| w > 36 | e^(−d/4) |
| G and η > δ/(211Λ) | 211²Λ²·108,014/(dδ²) ≤ **𝓑Λ²/(dδ²), 𝓑 = 4.81·10⁹** (Markov for η²) |
| G and λ/d > δ/739 | ≤ P(Sig > dδ/775.95) ≤ 4.88·10⁹/(d²δ²) |

By (S1), F(d) ≤ γ(δ) + 𝓑Λ²/(dδ²) + leftovers, where the leftovers are rows 2, 3 and 5. Minimise the first two terms:

| | δ | Two main terms | Stated |
|---|---|---|---|
| C1 | (2√2 𝓑Λ²/d)^(2/5) ≥ 11310 d^(−2/5) | ≤ 188.1 Λ^(2/5)d^(−1/5) | 190 |
| C2 | (4𝓑Λ²/(3d))^(1/3) ≥ 1857 d^(−1/3) | ≤ 4180.4 Λ^(2/3)d^(−1/3) | 4200 |
| C3 | (𝓑Λ²/(1125d))^(1/4) ≥ 45.4 d^(−1/4) | ≤ 4.6525·10⁶ Λd^(−1/2) | 4.7·10⁶ |

*Range.* If the stated bound is at least 1 there is nothing to prove, because F(d) ≤ 1. Otherwise d > 190⁵, 4200³ or (4.7·10⁶)² respectively, so d ≥ 1000. Moreover δ < 0.33, 0.45 and 0.022 respectively, because the gap term alone is below 1 in C1 and C2, and δ² = 2068Λd^(−1/2) in C3. So δ ≤ 1/2.

*Leftovers.* In each case dδ²/3200 ≥ 15 d^(1/5) ≥ 3 log d, so row 2 is at most 2/d². Row 3 is at most 1/d². Row 5 is at most 39 d^(−6/5), 1420 d^(−4/3) and 2.4·10⁶ d^(−3/2) respectively. The room left by rounding up is at least 1.9 d^(−1/5), 19 d^(−1/3) and 4.7·10⁴ d^(−1/2). In the stated ranges the leftovers are far smaller. ∎

**What limits the rate.** Given a second moment of η of order Λ²/d and a gap term δ², no choice of δ beats d^(−1/2), up to logs. Higher moments of η could help. None are proved here.

## 6. Relation to earlier work

* **The rate.** In a search on 26 December 2026 we found no published explicit rate for F(d). That is not a novelty claim: the search was limited, and no journal database was searched. A reviewer on [PR 297321](https://github.com/lefttosolve2/open-math-agents/pull/297321) reports simulations in which the dominant eigenvalue is nonreal with probability about 0.2/d for 6 ≤ d ≤ 48. We have not checked them. They suggest that the bounds here are far from sharp.
* **The gap theorems are not new in substance.** The classical joint density of real Wishart eigenvalues (see Edelman's [thesis](https://math.mit.edu/~edelman/publications/eigenvalues_and_condition_numbers.pdf), eq. (3.10)) gives the stronger bound P(no δ-gap) ≤ δ². Given ℓ₂<…<ℓ_d, the density of ℓ₁ on (0,ℓ₂) is (ℓ₂−ℓ)G(ℓ) with G positive and decreasing, so the top part of relative length δ has at most the mass δ² that it has under the density proportional to ℓ₂−ℓ. The linear bound P(no δ-gap) ≤ δ is already Lemma 4(a) of the [manuscript](proof.md). Theorems L and Q are weaker, but their proofs avoid the joint density. Using δ² would improve the constant in C3, not its exponent. We keep the version that was reviewed.
* **Moments.** That E Sig² is bounded, without an explicit constant, should also follow from Szarek's theorem on the singular values of a Gaussian matrix, as quoted in [Nguyen, Theorem 1.2](https://arxiv.org/abs/1709.06682).
* **Known techniques.** Rank-one updates and the secular equation (4) (Golub 1973; Bunch, Nielsen and Sorensen 1978; texts not opened), interlacing and column norms of the inverse ([Tao, Vu and Krishnapur, Lemmas A.1 and A.4](https://arxiv.org/abs/0807.4898)), and nets for Gaussian norms.
* **The limit theorem.** An independent Lean proof of the limit, by another author, is in [PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732). Its stated theorem has no rate. Nothing here is taken from it.
* **The question** is due to Yaroslav Bulatov ([MathOverflow 485413](https://mathoverflow.net/questions/485413)).

## 7. What is and is not verified

| Part | Lean | Paper review |
|---|---|---|
| Limit theorem, (S1) to (S5) | verified, in this folder | the quoted statements were compared with the Lean source |
| (S6) | computed inside a verified proof; not a separate statement | passed; the proof in words above was added afterwards |
| (S7) norm bound | proved in Lean separately; that file is not part of this folder's Lean package | passed; the constant ½ log 2 replaces a slightly larger one |
| Lemmas A to G, Theorems L and Q, bounds C1 to C3 | **not verified** | passed by Gemini, an AI model made by Google, after five constants were rounded up |

If Lemma G failed, C1 and C2 would stand. If all of Section 4 failed, C1 would stand.
