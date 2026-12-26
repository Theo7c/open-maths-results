# The failure probability, uniformly in the power

*Work in progress, 26 December 2026. AI-assisted. **Paper-reviewed by AI, not Lean-verified.** Not peer reviewed and not checked by a human mathematician. Novelty is not established. See [provenance](UNIFORM-POWER-PROVENANCE.md). Left to Solve catalogue ID: `mo-485413-large-power`.*

Let v₁,…,v_d be independent uniform unit vectors in ℝ^d and A = (I − v_d v_dᵀ)⋯(I − v₁v₁ᵀ). The registry problem, [verified in Lean](lean/README.md) here and proved by others in the registry, lets s → ∞ first and d → ∞ afterwards. This note treats all powers s ≥ 2 together. It is a different statement, not a new proof of the registry problem, although it implies that limit.

Labels: **[P]** proved here; **[C]** cited theorem (C1 to C5 checked against the linked source statements; C6 uses the earlier Lean-verified bound); **[N]** computed. The two scripts for section 9 and their outputs are in [uniform-power-checks](uniform-power-checks/).

## 0. Result

> **Theorem [P, using the cited results C1 to C6].** sup_{s≥2} p(d,s) → 0 as d → ∞, where p(d,s) = P( tr A^s < ‖A^s‖_F² ).

No rate is claimed. The argument bounds P(fail at s) for each s, uniformly in s; it does not give one event good for all s.

| Range | Mechanism | Section |
|---|---|---|
| 2 ≤ s < S₀ (finitely many s) | explicit limits a_s > b_s, for every s ≥ 2 | 2 |
| S₀ ≤ s ≤ M d² (includes the middle range) | A^s is close to a symmetric A₀^s in operator norm; Nash inequality turns this into trace bounds | 3 to 6 |
| s ≥ M d² | top eigenvalue gap, uniformly in s | 7 |

Concentration is used only for finitely many s, so the size of the gap as s grows does not matter. The middle range does not need second moments of the antisymmetric part; it needs its **operator norm on low-lying spectral subspaces** (Lemma 3).

**Cited.**
* **C1** Gaussian norm: for X d×d standard Gaussian, P(‖X‖ > 2√d + t) ≤ e^{−t²/2} (Davidson–Szarek). [Davidson and Szarek, Theorem II.13](https://case.edu/artsci/math/szarek/TeX/DavSzaHB.pdf) and [corrigendum, item 5](https://case.edu/artsci/math/szarek/TeX/AddendumDavSza.pdf).
* **C2** Rudelson–Vershynin (2009), smallest singular value of a rectangular matrix: for N×n standard Gaussian, N ≥ n, P(σ_min ≤ η(√N − √(n−1))) ≤ (Cη)^{N−n+1} + e^{−cN}. [Rudelson and Vershynin, Theorem 1.1](https://arxiv.org/abs/0802.3956).
* **C3** Concentration on SO(d): if F is L-Lipschitz for the Hilbert–Schmidt distance, P(|F − EF| ≥ t) ≤ 2 exp(−c d t²/L²), d ≥ 3 (Gromov–Milman). [Meckes, Theorem 5.17](https://case.edu/artsci/math/mwmeckes/elizabeth/Haar_book.pdf), applied to SO(d) and both signs.
* **C4** Crouzeix–Palencia (2017): ‖f(B)‖ ≤ (1+√2) sup_{W(B)}|f| for f holomorphic near the closed numerical range W(B). [Crouzeix and Palencia, The numerical range is a spectral set](https://arxiv.org/abs/1702.00668).
* **C5** Bidiagonal form (Householder; Silverstein, Dumitriu–Edelman): the singular values of X have the law of those of an upper bidiagonal matrix with independent entries b_i ~ χ_{d−i+1} on the diagonal and c_i ~ χ_{d−i} above it. [Dumitriu and Edelman, Theorem 3.1 and Section 3.2](https://arxiv.org/abs/math-ph/0206043); transpose the lower bidiagonal model.
* **C6** Gap ((S4) in the [rate note](rate.md); Lean-verified in this folder): with g₁<g₂ the two smallest eigenvalues of W below, P(g₁ > (1−δ)g₂) ≤ √(2δ), 0<δ≤1/2.

## 1. Model [P]

Let X be d×d standard Gaussian with columns x_i, v_i = x_i/|x_i|, W = XᵀX/d, Δ = diag(W), ℓ = the lower triangle of W with its diagonal, S = ℓ − ℓᵀ (skew). Expanding the product, I − A = Xℓ^{-1}Xᵀ/d, and 2ℓ = W + Δ + S. With the polar form X/√d = U W^{1/2}, U orthogonal, (I−A)^{-1} = ½U[I + W^{-1/2}(Δ+S)W^{-1/2}]Uᵀ. So, up to conjugation by U, which changes neither tr A^s nor ‖A^s‖_F,

(1) A = (Z−1)(Z+1)^{-1} = 1 − 2(Z+1)^{-1}, Z = H₀ + H₀^{1/2} T H₀^{1/2}, H₀ = W^{-1}, T = Δ − 1 + S.

Work in the eigenbasis of W: eigenvalues g₁<g₂<…<g_d, h_j = 1/g_j. Put H = Re Z = H₀^{1/2}ΔH₀^{1/2} and A₀ = (H₀−1)(H₀+1)^{-1} = diag(a_j), a_j = (1−g_j)/(1+g_j). Π_h is the projection on {h_j ≥ h}. A and A₀ are contractions.

**Standing event 𝒢** (constants w₀ = 5, C₀ absolute; c_ε, K_ε depend on ε):
* (E1) ‖W‖ ≤ 5, ‖T‖ ≤ C₀, ½ ≤ Δ ≤ 2.
* (E2) g_k ≥ c_ε k²/d² for all 1 ≤ k ≤ d, and g₁ ≤ K_ε/d².
* (E3) for all k,l ≤ d, with P_k the projection on the k smallest eigenvalues of W: ‖P_kTP_l‖ ≤ K√((max(k,l)+log d)/d).

**Lemma 1 [P].** For every ε>0 there are c_ε, K_ε with P(𝒢) ≥ 1−ε for d ≥ d(ε). Also, there are absolute C₁, c₁, k₀ such that for each k with k₀ ≤ k ≤ c₁d, P(g_k > C₁k²/d²) ≤ e^{−c₁k}.

*Proof.*

*(E1).* ‖W‖ ≤ 5 by C1, and Δ by χ² tails. For ‖ℓ‖ fix unit u,v. The off-diagonal part of uᵀℓv is d^{-1}Σ_a u_a⟨x_a,Y_{a−1}⟩ with Y_{a−1} = Σ_{b<a}v_bx_b, a martingale whose increments are Gaussian given the past, with conditional variances u_a²|Y_{a−1}|²/d². On ‖X‖² ≤ 5d, |Y_a|² ≤ 5d. Stop when |Y_a|² first exceeds 5d; the exponential supermartingale gives P(|·| ≥ t, ‖X‖² ≤ 5d) ≤ 2e^{−t²d/10}. Use ¼-nets of total size 9^{2d} ≤ e^{4.4d} and t = 7. So ‖T‖ ≤ C₀ outside probability e^{−cd}.

*(E2), lower.* Deleting k−1 columns can only lower the smallest singular value: σ_{d−k+1}(X) ≥ σ_min(X') with X' of size d×(d−k+1). As √d−√(d−k) ≥ k/(2√d), C2 gives P(σ_{d−k+1}(X) ≤ ηk/(2√d)) ≤ (Cη)^k + e^{−cd}. Sum over k and take η small.

*Upper.* Use C5; the matrix B acts by (Bu)_i = b_iu_i + c_iu_{i+1}. In rows i ≤ d/2 take 2k disjoint index blocks of length L = ⌊d/(8k)⌋. In a block let w start at 1 and w_{i+1} = −(b_i/c_i)w_i. The increments log b_i − log c_i are independent with mean O(1/d) and variance O(1/d). Over a block the means add up to O(L/d) = O(1/k), and Kolmogorov's inequality applies to the centred sums; so sup|log|w|| ≤ C with probability ≥ 0.9; and Σc_i² ≤ CdL with probability ≥ 0.9. Call such a block good. Take c₁ ≤ 1/24, so that L ≥ 3 and φ below is not zero. Let φ be a tent function on the block, zero at its ends, with slope ≤ 2/(L−1), and u = φw. Then (Bu)_i = c_iw_{i+1}(φ_{i+1}−φ_i), so |Bu|² ≤ Cd/L while |u|² ≥ cL. Blocks are independent, so at least k are good with probability ≥ 1−e^{−ck}. The vectors u of different blocks, and also the Bu, have disjoint supports, so |Bu| ≤ C(√d/L)|u| on a k-dimensional space. Hence σ_{d−k+1} ≤ Ck/√d. With k large depending on ε this also bounds g₁.

*(E3).* Write W = OΓOᵀ, with O Haar and independent of Γ. Flipping the sign of one eigenvector changes neither W nor ‖P_kTP_l‖, so take O Haar on SO(d). Condition on Γ with ‖Γ‖ ≤ 5, |trΓ/d − 1| ≤ √(log d/d) and P(‖T‖>C₀ | Γ) ≤ e^{−cd/2}; this fails with probability o(1). Let T̂(O) be T in the original coordinates, so T̂_ab = ±W_ab off the diagonal (fixed signs) and W_aa − 1 on it. For unit u,v in eigen-coordinates put F(O) = (Ou)ᵀT̂(O)(Ov).

 Lipschitz: for O,O' both in 𝒪 = {‖T̂‖ ≤ C₀}, |F(O)−F(O')| ≤ 2C₀‖O−O'‖ + |Σ±(O'u)_a(Ov)_b(W−W')_ab| ≤ (2C₀+10)‖O−O'‖_F. Extend F from 𝒪 to a bounded Lipschitz F̃ with the same constant (McShane). C3 applies to F̃.

 Mean: |EF−EF̃| ≤ Cd e^{−cd/2}. The matrix E OᵀT̂O is computed as follows. The S part is zero: replace O by QO with Q an even permutation matrix; A_d is 2-transitive (d ≥ 4), so the average sign of each ordered pair is 0. The Δ−1 part has zero off-diagonal entries (flip eigenvector j and a third one), and its j-th diagonal entry is (trΓ+2γ_j)/(d+2) − 1 = O(√(log d/d)).

 Net: for k ≥ l, ¼-nets in the ranges of P_k, P_l (coordinate spaces, fixed given Γ) have total size ≤ e^{Ck}. With t = K'√((k+log d)/d) the failure probability is ≤ e^{Ck}·2e^{−cK'²(k+log d)} ≤ d^{−4} for K' large. Sum over k,l. ∎

## 2. Fixed s ≥ 2

**Proposition 2 [P].** For fixed s, tr(A^s)/d → a_s and ‖A^s‖_F²/d → b_s in probability, with a_s = e^{−s}s^s/s!, and

b_s = Σ_{k=0}^{s} c_k π_s(s−k)², π_s(j) = e^{−s}s^j/j!, Σ_k c_kz^k = (1−z)/(1−ze^{1−z}).

Moreover **a_s > b_s for every s ≥ 2** (and a₁ = b₁).

*Limits.* Let A_n be the product of the first n factors, τ = tr/d, R = (1−xA_n)^{-1}, R̄ = (1−yA_nᵀ)^{-1} as formal power series. For a new factor 1−vvᵀ, exactly,

R' = R − Rvvᵀ(R−1)/(vᵀRv), R̄' = R̄ − (R̄−1)vvᵀR̄/(vᵀR̄v).

Each coefficient involves finitely many vᵀMv with ‖M‖ ≤ 1 and v independent of A_n, and E|vᵀMv − τ(M)|² ≤ 2/d. Let α(x) = τ(R), B(x,y) = τ(RR̄). Using x∂_xR = R²−R, the coefficients of degree ≤ s form a finite closed system: one step changes them by d^{-1}·(polynomial drift) + O_s(d^{−3/2}) in conditional mean, with increments O_s(1/d). The martingale part has variance O_s(1/d); by Gronwall the coefficients converge in L² to the solution on 0≤t≤1 of

∂_tα = −xα_x/α, ∂_tB = −xB_x/α(x) − yB_y/α(y) + B(B−α(x)−α(y)+1)/(α(x)α(y)),

with α = 1/(1−x), B = 1/((1−x)(1−y)) at t=0.

*Solution.* On the characteristics x = pe^{t(1−p)}, y = qe^{t(1−q)}, α(x) = 1/(1−p) and α(y) = 1/(1−q) are constant, and the equation for B is logistic. At t=1

B = (1−pq) / ((1−p)(1−q)(1−pq e^{1−pq})), pe^{−p} = x/e, qe^{−q} = y/e.

By Lagrange inversion [x^s] F(p)/(1−p) = e^{−s}[p^s]F(p)e^{sp}. This gives a_s and b_s.

*Bound c_k ≤ e^{e−2} < 2.051 for k ≥ 1; c₀ = 1.* 1/(1−ze^{1−z}) has coefficients U(k), where U(t) = Σ_{0≤j≤t}(−1)^j(t−j)^je^{t−j}/j!. Termwise, U'(t) = U(t)−U(t−1) for t>1, so c_k = U(k)−U(k−1) = u(k) with u = U' on t>1 (right limit at 1). For t ∈ [1,2], u(t) = e^{t−1}(e−t), with maximum e^{e−2} at t = e−1. For t>2, u(t) = ∫_{t−1}^t u, an average of earlier values on [1,∞), so it never exceeds that maximum.

*Strict gap.* For 0≤i≤s−1, π_s(s+i)/π_s(s−1−i) = Π_{l=1}^{i} s²/(s²−l²) ≥ 1. So 2Σ_{j<s}π_s(j)² ≤ Σ_{j≥0}π_s(j)² = e^{−2s}I₀(2s), and

(2) b_s ≤ a_s² + ½e^{e−2} e^{−2s}I₀(2s).

* s=2: b₂ = e^{−4}(e²+2e) < 2e^{−2} = a₂, as 2e < e².
* s=3: a₃ = 0.224042, right side of (2) = 0.221094.
* s≥4: Stirling gives (2πs)^{−1/2}e^{−1/(12s)} ≤ a_s ≤ (2πs)^{−1/2}. From e^{−x}I₀(x) = (2/π)∫₀¹e^{−2xv²}(1−v²)^{−1/2}dv and (1−v²)^{−1/2} ≤ 1+0.829v² for v² ≤ ½, e^{−2s}I₀(2s) ≤ (4πs)^{−1/2}(1+0.104/s) + ½e^{−2s}. Multiply a_s − a_s² and the last term of (2) by √(2πs). The first is at least e^{−1/(12s)}(1−(2πs)^{−1/2}), increasing in s, and ≥ 0.783 at s=4. The second is at most 1.0255[0.7072(1+0.104/s)+½√(2πs)e^{−2s}], decreasing in s, and ≤ 0.746 at s=4. ∎

**Consequence.** For every fixed S₀, max_{2≤s<S₀} p(d,s) → 0.

## 3. Deterministic tools on 𝒢 [P]

From here to §6, C denotes constants depending only on ε, never on d or s.

**(3a) Energy identity.** 1 − AᵀA = 4(Z+1)^{−T}H(Z+1)^{-1} and 1 − AAᵀ = 4(Z+1)^{-1}H(Z+1)^{−T}. Hence Σ_{m≥0}‖2H^{1/2}(Zᵀ+1)^{-1}(Aᵀ)^my‖² ≤ |y|².

**(3b) Coercivity.** ‖W^{1/2}x‖² ≤ C(|x|²−|Ax|²), and the same for Aᵀ. *Proof.* Let y = (Z+1)^{-1}x. Then W^{1/2}x = W^{1/2}y + (Δ+S)H₀^{1/2}y has norm ≤ C|H₀^{1/2}y| ≤ C'|H^{1/2}y|.

**(3c) Nash bound.** ‖A^m‖_F² ≤ Cd/√m for all m ≥ 1, and the same for A₀. *Proof.* Let N_m = ‖A^m‖_F². By (E2) rank Π_h ≤ Cd/√h for all h>0. As A^m is a contraction and g_j > 1/h off Π_h,

N_m ≤ rank Π_h + h‖W^{1/2}A^m‖_F² ≤ Cd/√h + Ch(N_m − N_{m+1}).

Take √h = 2Cd/N_m. Then N_m − N_{m+1} ≥ cN_m³/d², so N_{m+1}^{−2} ≥ N_m^{−2} + c/d². A₀ is the case T=0. ∎
Consequently the trace norm satisfies ‖A^m‖_{S₁} ≤ ‖A^{⌊m/2⌋}‖_F‖A^{⌈m/2⌉}‖_F ≤ Cd/√m for m ≥ 2.

**(3d) Sector estimates.** W(Z) lies in {Re z ≥ 1/10, |Im z| ≤ C Re z}, since |⟨Sq,q⟩| ≤ C⟨Δq,q⟩ with q = H₀^{1/2}x. There |(z−1)/(z+1)|² = 1 − 4Re z/|z+1|² ≤ e^{−c/(1+|z|)}. By C4, ‖A^m(1−A)‖ ≤ C/m and ‖A^mZ^{-1}‖ ≤ C/m. With (3b) for Aᵀ,

‖A^mW^{1/2}‖² ≤ C sup_{|y|=1}(|(Aᵀ)^my|²−|(Aᵀ)^{m+1}y|²) ≤ 2C‖(1−Aᵀ)(Aᵀ)^m‖ ≤ C'/m.

**(3e) Decay off the top.** ‖A^m(1−Π_h)‖ ≤ C√(h/m) for 1 ≤ h ≤ m. *Proof.* 1−Π_h = Z^{-1}Z(1−Π_h) = Z^{-1}H₀(1−Π_h) + W^{1/2}(Δ+S)^{-1}TH₀^{1/2}(1−Π_h), because Z^{-1}H₀^{1/2} = W^{1/2}(Δ+S)^{-1}. Apply (3d): the norm is ≤ Ch/m + C√h/√m. The same holds for A₀.

## 4. Key estimate [P]

**Lemma 3.** On 𝒢, for every s ≥ 1, D_s = A^s − A₀^s satisfies ‖D_s‖ ≤ ϑ(s) := C(s^{−1/8} + √(log d/d)).

*Proof.* We may take s large. Let h* = s^{3/4}, h' = s^{1/2}. Then

D_s = D_sΠ_{h*} + A^s(1−Π_{h*}) − A₀^s(1−Π_{h*}),

and the last two terms are ≤ C√(h*/s) = Cs^{−1/8} by (3e). For the first, since A − A₀ = 2(Z+1)^{-1}H₀^{1/2}TH₀^{1/2}(H₀+1)^{-1},

D_sΠ_{h*} = Σ_{i=0}^{s−1} A^{s−1−i}·2(Z+1)^{-1}H₀^{1/2}T·R_i, R_i = Π_{h*}H₀^{1/2}(H₀+1)^{-1}A₀^i.

Insert 1 = Π_{h'} + (1−Π_{h'}) to the left of T.

*High part.* Pair with unit y and x. By Cauchy–Schwarz over i, (3a) and ‖H^{−1/2}H₀^{1/2}‖² = ‖Δ^{-1}‖ ≤ 2, it is at most √2‖Π_{h'}TΠ_{h*}‖(Σ_i|R_ix|²)^{1/2}. Since 1−a_j² = 4h_j/(h_j+1)², Σ_i|R_ix|² ≤ ¼|x|². By (E3) and rank Π_{h'} ≤ Cds^{−1/4}, ‖Π_{h'}TΠ_{h*}‖ ≤ C(s^{−1/8}+√(log d/d)).

*Low part.* 2(Z+1)^{-1} = 1−A, so with Y_i = (1−Π_{h'})H₀^{1/2}TR_i the sum is, by Abel summation,

Y_{s−1} − A^sY₀ + Σ_{i=1}^{s−1}A^{s−i}(Y_{i−1}−Y_i).

Here ‖Y_i‖ ≤ C√h'·h*^{−1/2} and ‖Y_{i−1}−Y_i‖ ≤ C√h' sup_{h≥h*}h^{−3/2}e^{−(i−1)/h} ≤ C√h' min(h*^{−3/2}, i^{−3/2}), with sum ≤ C√(h'/h*) = Cs^{−1/8}. ∎

**Corollary 4.** On 𝒢, for all s ≥ 4,

|tr A^s − tr A₀^s| ≤ Cϑ(⌊s/2⌋) d/√s and |‖A^s‖_F² − ‖A₀^s‖_F²| ≤ Cϑ(⌊s/2⌋) d/√s.

*Proof.* With p = ⌊s/2⌋, q = s−p: D_s = A^pD_q + D_pA₀^q. So |tr D_s| ≤ ‖A^p‖_{S₁}‖D_q‖ + ‖D_p‖‖A₀^q‖_{S₁}, and ‖D_s‖_F ≤ ‖A^p‖_F‖D_q‖ + ‖D_p‖‖A₀^q‖_F. Use (3c), and |‖A^s‖²−‖A₀^s‖²| ≤ ‖D_s‖_F(‖A^s‖_F+‖A₀^s‖_F). ∎

## 5. Range S₀ ≤ s ≤ c₀d² [P]

tr A₀^s − ‖A₀^s‖_F² = Σ_j(a_j^s − a_j^{2s}). Terms with g_j ≤ 1 are ≥ 0; the others have |a_j| ≤ 2/3 and sum to at least −2d(2/3)^s. Let J = ⌊d/√(C₁s)⌋. For S₀ large and c₀ = c₀(ε) small, J lies in the range of Lemma 1 and e^{−c₁J} ≤ ε. Outside an event of probability ≤ ε (depending on s, which is allowed), g_J ≤ 1/s. For J/2 ≤ j ≤ J, (E2) gives c/s ≤ g_j ≤ 1/s with c = c(ε)>0, so a_j^s lies in a fixed compact part of (0,1) and the term is ≥ c'. Hence

tr A₀^s − ‖A₀^s‖_F² ≥ (c''−2√s(2/3)^s) d/√s.

By Corollary 4 the errors are ≤ Cϑ(⌊s/2⌋)d/√s. Choose S₀(ε) and then d₀(ε) with Cϑ + 2√s(2/3)^s < c''/2 for s ≥ S₀, d ≥ d₀. So **p(d,s) ≤ 2ε for S₀(ε) ≤ s ≤ c₀(ε)d², d ≥ d₀(ε).**

## 6. Range c₀d² ≤ s ≤ Md², any fixed M [P]

On 𝒢, c_ε ≤ d²g₁ ≤ K_ε; take d² ≥ 2K_ε, so that a₁ > 0. So sg₁ ∈ [c₀c_ε, MK_ε] and a₁^s − a₁^{2s} ≥ c(ε,M) > 0. All other terms with g_j ≤ 1 are ≥ 0 and the rest is exponentially small. The errors are ≤ Cϑ(⌊s/2⌋)c₀^{−1/2} → 0 uniformly in this range. So p(d,s) ≤ ε for d ≥ d₀(ε,M).

## 7. Range s ≥ Md², all s [P]

Intersect 𝒢 with {g₁ ≤ (1−δ)g₂}, δ = ε²/2; by C6 this costs ≤ ε. Constants now depend on ε. Let κ = √(log d/d).

**Scaled closeness.** ‖Z/h₁ − H₀/h₁‖ ≤ Cκ. *Proof.* By (E2), h_j/h₁ = g₁/g_j ≤ C/j². Cut the indices into dyadic blocks 2^i ≤ j < 2^{i+1}. By (E3) block (i,i') of h₁^{-1}H₀^{1/2}TH₀^{1/2} has norm ≤ C2^{−i−i'}((2^{max(i,i')+1}+log d)/d)^{1/2}. Sum over i,i'. ∎

H₀/h₁ is symmetric, with simple eigenvalue 1 and the rest ≤ 1−δ. So for d large Z has exactly one eigenvalue z₁ with |z₁/h₁−1| < δ/2; it is real, z₁ = h₁(1+O(κ)), and its Riesz projection P has rank one with ‖P−P₀‖ ≤ Cκ, so tr P = 1 and ‖P‖_F ≤ 1+Cκ. Put μ = (z₁−1)/(z₁+1); then μ^s = exp(−2sg₁(1+o(1))), with o(1) uniform in s.

**The rest.** Let E₂ = Ran(1−P), invariant under Z. For unit x ∈ E₂, |P₀x| ≤ Cκ, so z = ⟨Zx,x⟩ = r+iy satisfies 1/10 ≤ r ≤ h₁(1−δ+Cκ), |y| ≤ Cr and |y| ≤ Cκh₁. If r ≥ √κh₁, then |y| ≤ C√κ r and

r/|z+1|² ≥ (1−C√κ)/(r+2+1/r) ≥ g₁(1+δ)(1−o(1)).

If r < √κh₁, then r/|z+1|² ≥ c/(1+√κh₁), which is much larger than g₁. So |(z−1)/(z+1)|^n ≤ exp(−2ng₁(1+δ/2)) on W(Z|E₂), and by C4

‖A^n(1−P)‖ ≤ C exp(−2ng₁(1+δ/2)) for all n ≥ 0.

(A one-step contraction estimate would not suffice here; C4 is needed.)

Let s₀ = d², n = s−s₀ and A^s(1−P) = A^n(1−P)A^{s₀}. By (3c) ‖A^{s₀}‖_F and ‖A^{s₀}‖_{S₁} are ≤ C. As c_ε ≤ d²g₁ ≤ K_ε,

β := μ^{−s} max(|tr A^s(1−P)|, ‖A^s(1−P)‖_F) ≤ C exp(−sg₁(δ−o(1)) + 4s₀g₁) ≤ C' exp(−Mδc_ε/2).

This is uniform over all s ≥ Md². Take M = M(ε) ≥ 1 (so n ≥ 0) with β ≤ 1/8 and e^{−Mc_ε} ≤ 1/4. Then μ^s ≤ 1/4 and

tr A^s − ‖A^s‖_F² ≥ μ^s(1−β) − μ^{2s}(1+Cκ+β)² ≥ μ^s(7/8 − ¼·(5/4)²) > 0.

So P(∃ s ≥ Md²: failure) ≤ 2ε for d ≥ d₀(ε).

## 8. Conclusion [P]

Given ε, fix in this order: the constants of 𝒢; c₀(ε), S₀(ε); M(ε); then d₀. Sections 2 (s<S₀), 5, 6 and 7 give sup_{s≥2}p(d,s) ≤ 2ε for d ≥ d₀. ∎

## 9. Numerical checks [N]

Scripts [`checks.py`](uniform-power-checks/checks.py) and [`middle.py`](uniform-power-checks/middle.py), seeded; outputs beside them. Evidence only.

* Model (1): tr A^s and ‖A^s‖_F² agree with the direct product to 1e-14 (d = 6, 30; s = 1, 2, 5, 20).
* c_k = 1, 1.71828, 1.95249, 1.99579, 2.00004, 2.00006, … (the simpler bound 2 is false).
* One sample at d=400 against the limits: s=2: 0.27184, 0.23580 (limits 0.27067, 0.23491); s=10: 0.12508, 0.09488 (limits 0.12511, 0.09515).
* d=100, 300, one matrix each: ‖T‖ about 2.24; ‖P_kTP_k‖/√(k/d) between 0.4 and 1.2 for k = 2 to 50; ‖D_s‖ falls about like s^{−1/4}, faster than Lemma 3 needs; |tr D_s|√s/d below 0.013 for s ≥ 16.
* Failures at s = 2, 4, 8, …, up to between 8d² and 16d²:

| d | samples | failures for s ≤ d²/4 | largest failure count at one s |
|---|---|---|---|
| 10 | 3000 | 1 at s=2, 3 at s=16 | 34 (1.1%) |
| 20 | 2000 | 0 for s ≤ 64 | 11 (0.55%) |
| 40 | 800 | 0 | 2 |
| 80 | 250 | 0 | 0 |
| 160 | 50 | 0 | 0 |

No sign of a counter-mechanism.

## 10. Limits, and relation to earlier work

* No rate is given, and no dimension from which the bound says anything.
* The theorem excludes s = 1. The expectations of the trace and squared Frobenius norm agree there, and simulations suggest a failure probability near 1/2; neither fact alone establishes a nonvanishing failure probability.
* The theorem bounds the probability for each s, uniformly in s. It does not say that, with high probability, the inequality holds for all s ≥ 2 at the same time.
* A limited search of public sources on 26 December 2026 found no proof or refutation of this statement. No journal database was searched. [Issue 182404](https://github.com/lefttosolve2/open-math-agents/issues/182404) in the registry lists the regime where d and s grow together as open in that work. This is not a novelty claim.
* The limit with s → ∞ first was proved in the registry by @pankajarm ([PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137)) and @mjkang-estrella ([PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732)). The question is due to Yaroslav Bulatov ([MathOverflow 485413](https://mathoverflow.net/questions/485413)).
