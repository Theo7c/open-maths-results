# All powers at once: failure probability of order 1/d

*Work in progress, 27 December 2026. AI-assisted. **Paper-reviewed by AI. The upper bound is [Lean-verified](lean-uniform-power-rate/README.md), with a different argument for section 7; this text itself is not machine-checked.** Not peer reviewed and not checked by a human mathematician. Novelty is not established and no priority is claimed. See [provenance](UNIFORM-POWER-RATE-PROVENANCE.md). Left to Solve catalogue ID: `mo-485413-large-power`.*

## 0. Result

Let v₁,…,v_d be independent uniform unit vectors in ℝ^d and A = (I − v_d v_dᵀ)⋯(I − v₁v₁ᵀ). For an integer s ≥ 1 let E_s be the event tr A^s < ‖A^s‖\_F².

> **Theorem.** There is an absolute constant C such that, for all sufficiently large d, with probability at least 1 − C/d **the same sample** satisfies tr A^s ≥ ‖A^s‖\_F² for **every integer s ≥ 2**. That is, P(⋃\_{s≥2} E_s) ≤ C/d.
>
> **Corollary.** Both sup_{s≥2} P(E_s) and P(⋃\_{s≥2} E_s) are of exact order 1/d as d → ∞.

The corollary needs a lower bound, which comes from the [sharp rate note](sharp-rate.md). Put F(d) = limsup_{s→∞} P(E_s). Then

F(d) ≤ sup_{s≥2} P(E_s) ≤ P(⋃\_{s≥2} E_s), and d·F(d) → 0.1042934….

**How to read this.**

* No value of C is given, and no dimension from which the bound holds.
* The constant 0.1042934… belongs to F(d) alone. No limit constant is claimed for the other two quantities.
* Nothing is asserted for s = 1.
* The upper bound is [Lean-verified](lean-uniform-power-rate/README.md) for every d ≥ 1, using a different argument for section 7 (so this note's section 7 is not verified). The lower comparison uses the limit of d·F(d), whose exact formula is [Lean-verified](lean-sharp-rate/README.md); the decimal is a numerical approximation. The upper and lower bounds are not combined into one Lean theorem.
* This is not the catalogue problem, which asks only that F(d) → 0. That limit was already proved in the registry by other authors (section 9).

**Relation to the earlier notes.** The [uniform-in-the-power note](uniform-power.md) proves sup_{s≥2} P(E_s) → 0, with no rate and one power at a time. This note uses its model and several of its lemmas, and gives a rate and one event that serves all powers.

## 1. What is used, and notation

**[U]** is the [uniform-in-the-power note](uniform-power.md) and **[L]** is the [sharp rate note](sharp-rate.md). We use:

* from [U]: the model in §1, the proof of Lemma 1 (not only its statement), Proposition 2, the identities (3a) and (3b), and the argument of Lemma 3 and Corollary 4. Through them we use the cited theorems C1, C2, C3 and C5 of [U], but **not** C4 (Crouzeix–Palencia) or C6;
* from [L], for the upper bound: Lemma 3(a), Lemma 4, and the moment bound (3), which rests on Lemma 5(a)–(c), including hypercontractivity on SO(d);
* from [L], for the lower comparison only: Theorem 1.

Everything else is proved below, up to standard finite-dimensional facts (Cauchy's formula, the resolvent identity, trace duality, bounded differences).

**Notation.** As in [U]: X is a d×d standard Gaussian matrix with columns x_i, v_i = x_i/|x_i|, W = XᵀX/d, Δ = diag(W), S_K = ℓ − ℓᵀ with ℓ the lower triangle of W (this skew matrix is called S in [U]). Form Δ and S_K before changing basis. We then express all matrices in the eigenbasis of W, with eigenvalues g₁<…<g_d. Put h_j = 1/g_j,

D = W^{-1} = diag(h_j) (called H₀ in [U]), T = Δ − I + S_K, Z = D + D^{1/2}TD^{1/2}, f_n(z) = ((z−1)/(z+1))^n.

Up to an orthogonal conjugation A = f₁(Z), so A^n = f_n(Z). Put A₀ = f₁(D) = diag(a_j), a_j = (1−g_j)/(1+g_j). Both A and A₀ are contractions. Π_h is the projection on {h_j ≥ h}, and H = Re Z = D^{1/2}ΔD^{1/2} is the symmetric part.

‖·‖ is the operator norm, ‖·‖\_F the Frobenius norm and ‖·‖₁ the trace norm. Write l = log d (natural). C, c > 0 denote absolute constants that may change from line to line, and d is taken sufficiently large. We often use |tr M| ≤ ‖M‖₁ and |‖M‖\_F² − ‖N‖\_F²| ≤ ‖M−N‖₁(‖M‖+‖N‖).

## 2. One good event for all powers

Fix K = ⌈C_K l⌉ with C_K a large constant. Let G be the event that all of the following hold. None of them depends on s.

| | Condition | Probability of failure |
|---|---|---|
| G1 | ‖W‖ ≤ 5, ‖T‖ ≤ C, ½ ≤ Δ ≤ 2 | e^{−cd} |
| G2 | g_j ≥ c j²/d² for j ≥ K, and g_j ≤ C₁j²/d² for K ≤ j ≤ c₁d | O(d^{−2}) |
| G3 | ‖P_kTP_m‖ ≤ C√((max(k,m)+l)/d) for all k, m ≤ d, with P_k the projection on the first k coordinates; and max_{ij}\|T_ij\| ≤ C√(l/d) | O(d^{−2}) |
| G4 | g₁ ≥ d^{−5} | O(d^{−3/2}) |
| G5 | g₄₀ > d^{−1/10}/s_\*, where s_\* = c_\*d²/l² and c_\* is fixed in section 3 | o(1/d) |
| G6 | γ := 1 − g₁/g₂ > H₁ e S⁴, with e, S, H₁ from section 6 | O(1/d) |
| G7 | no failure at any s with 2 ≤ s < S₀, where S₀ is an absolute constant fixed in section 3 | O(e^{−cd}) |

So P(Gᶜ) = O(1/d), and **only G6 needs an error allowance of order 1/d**. The rest of the note shows that on G there is no failure at any s ≥ 2.

*G1 to G3.* These are the bounds in the proof of [U] Lemma 1, now with absolute constants and only from index K on. For the lower bound in G2, let X' be X restricted to d−k+1 of the columns. The (d−k+1)-th largest singular value is a maximum of min_{|x|=1}|Xx| over subspaces of dimension d−k+1, so it is at least σ_min(X'). (This displayed comparison in [U] is right; the sentence introducing it there, about deleting columns, is worded the wrong way round.) By C2,

(1) P(g_k ≤ η²k²/(4d²)) ≤ (C_RV η)^k + e^{−cd} for 1 ≤ k ≤ d.

Take η a small constant and sum over k ≥ K. For the upper bound sum the tails e^{−c₁k} of [U] over k ≥ K. For G3, the exceptional conditioning set {P(‖T‖>C | spectrum) > e^{−cd/2}} costs at most e^{−cd/2} by Markov's inequality; the condition on tr W costs at most e^{−cdl}, since d·tr W is a χ² variable with d² degrees of freedom; and the nets cost O(d^{−2}). The entry bound uses the same conditional concentration estimate for the d² pairs of coordinate vectors.

*G4 and G5.* Use (1) with k = 1, η = 2d^{−3/2}, and with k = 40, η = C l d^{−1/20}. The second gives O(l^{40}d^{−2}) + e^{−cd}.

*G7.* Fix s ≥ 2. By [U] Proposition 2, tr A^s/d and ‖A^s‖\_F²/d converge in probability to limits α_s > β_s (called a_s and b_s in that proposition). They are bounded, so their expectations converge too. Changing one v_i changes A by a matrix of rank at most 2 and norm at most 1 (the difference of two orthogonal projections lies between −I and I, and the other factors are contractions), so by telescoping it changes A^s by at most 2s in trace norm, and (tr A^s − ‖A^s‖\_F²)/d by at most 6s/d. The bounded differences inequality gives P(E_s) ≤ e^{−c_s d} for d ≥ d(s). There are finitely many s < S₀.

*G6* is proved in section 6.

## 3. The range S₀ ≤ s ≤ s_\*

Work on G.

**Rank and Nash bounds.** By G2, rank Π_h ≤ K + Cd/√h for every h > 0. Hence, for m ≥ 1 in the first bound and m ≥ 2 in the second,

(2) ‖A^m‖\_F² ≤ C(K + d/√m), ‖A^m‖₁ ≤ C(K + d/√m), and the same for A₀.

*Proof.* Let N_m = ‖A^m‖\_F². By coercivity (3b) of [U], N_m ≤ K + Cd/√h + Ch(N_m − N_{m+1}). While N_m > 4K take √h = 4Cd/N_m; the first two terms are then at most N_m/2, so N_m − N_{m+1} ≥ cN_m³/d² and N_{m+1}^{−2} ≥ N_m^{−2} + c/d². So N_m ≤ Cd/√m as long as N_m > 4K. Afterwards N_m stays below 4K, because it does not increase. For the trace norm split the power into two halves. A₀ is the case T = 0. ∎

**Comparison with A₀.** For s ≥ 1,

(3) ‖A^s − A₀^s‖ ≤ ϑ(s) := C(s^{−1/8} + √(l/d)),

and for s ≥ 4 the numbers tr A^s and ‖A^s‖\_F² differ from those of A₀ by at most Cϑ(⌊s/2⌋)(K + d/√s).

*Proof.* This is [U] Lemma 3 and Corollary 4. Use the cutoffs h′ = √s and h\* = s^{3/4} of [U]. In the high part, rank Π_{√s} ≤ K + Cds^{−1/4}, so G3 gives ‖Π_{h′}TΠ_{h\*}‖ ≤ C√((K + ds^{−1/4} + l)/d), which is still at most C(s^{−1/8}+√(l/d)). For the low part the Abel sum in [U] still costs C√(h′/h\*) by G1. To pass to the trace and squared norm, split into halves as in Corollary 4, using (2) with its added K. The proof there uses the estimates (3d) and (3e) of [U]; they hold with absolute constants on G1, by section 4 below. ∎

**The margin.** Let J = ⌊d/√(C₁s)⌋. Fix c_\* so small that for s ≤ s_\* = c_\*d²/l² we have J/2 ≥ K and d/√s ≥ K. For s ≥ S₀ with S₀ large, J ≤ c₁d. For J/2 ≤ j ≤ J, G2 gives c/s ≤ g_j ≤ 1/s, so a_j^s lies in a fixed compact subset of (0,1). These j contribute at least c·d/√s to

tr A₀^s − ‖A₀^s‖\_F² = Σ_j a_j^s(1 − a_j^s).

Terms with g_j ≤ 1 are nonnegative. The others have |a_j| ≤ 2/3 and sum to at least −2d(2/3)^s. By (3) the margin for A is therefore at least

(c − 2√s(2/3)^s − Cϑ(⌊s/2⌋))·d/√s.

Choose S₀ absolute and large; then for d large this is positive for all S₀ ≤ s ≤ s_\* at once.

## 4. Two power estimates without Crouzeix–Palencia

On G1, for m ≥ 0 in the first two bounds, and m ≥ 1, h > 0 in the last two,

(4) ‖A^m(I−A)‖ ≤ C/(m+1), ‖A^mZ^{−1}‖ ≤ C/(m+1), ‖A^mW^{1/2}‖ ≤ C/√m, ‖A^m(I−Π_h)‖ ≤ C√(h/m).

*Proof.* Let R = (Z+I)^{−1}, so I − A = 2R = 2R(Z+I)R, and R commutes with A. Also Z + I = D^{1/2}(W + Δ + S_K)D^{1/2}. With M = ‖W+Δ+S_K‖ ≤ C, for unit x, y and each i = 0,…,m,

|⟨y, A^m(I−A)x⟩| = 2|⟨Rᵀ(Aᵀ)^{m−i}y, (Z+I)RA^i x⟩| ≤ 2M ‖D^{1/2}Rᵀ(Aᵀ)^{m−i}y‖·‖D^{1/2}RA^i x‖.

Since D ≤ 2H, the energy identities (3a) of [U] give Σ_i‖D^{1/2}RA^i x‖² ≤ ½, and the same for Aᵀ. Sum over i and use Cauchy–Schwarz: (m+1)|⟨y, A^m(I−A)x⟩| ≤ M.

The second bound follows from Z^{−1} = ½(I−A)(I+Z^{−1}) and ‖Z^{−1}‖ ≤ 10, which holds as H ≥ D/2 ≥ I/10. For the third, (3b) of [U] for Aᵀ gives, for unit y, ‖W^{1/2}(Aᵀ)^m y‖² ≤ C(|(Aᵀ)^m y|² − |(Aᵀ)^{m+1}y|²) ≤ 2C‖(I−Aᵀ)(Aᵀ)^m‖ ≤ C/m. The fourth follows from I − Π_h = W^{1/2}·D^{1/2}(I−Π_h) and ‖D^{1/2}(I−Π_h)‖ ≤ √h. ∎

## 5. Frobenius comparison for large powers

On G:

(5) ‖A^n − A₀^n‖\_F ≤ C‖Z − D‖\_F/n for n ≥ 1;

(6) ‖A^n − A₀^n‖\_F ≤ d^{−2/5} for n ≥ c₂d²/l³, for any fixed c₂ > 0 and d ≥ d(c₂).

*Proof.* The numerical ranges of Z and D lie in {Re z ≥ 1/10, |Im z| ≤ C Re z}. Enclose this set between two slightly wider rays arg z = ±θ, θ < π/2, cut off inside by the arc |z| = 1/20 and outside by an arc whose radius tends to infinity. The pole −1 of f_n is outside the region. On the rays, at radius r ≥ 1/20:

* the distance to the numerical ranges is at least cr, so both resolvents have norm at most C/r;
* |(z−1)/(z+1)|² = 1 − 4Re z/|z+1|², so |f_n(z)| ≤ e^{−cn/r}.

On the inner arc the resolvents are bounded and |f_n| ≤ e^{−cn}. By the resolvent identity the difference of the two resolvents is O(r^{−2}) for a fixed sample, so the outer arc contributes 0 to the Cauchy integral for f_n(Z) − f_n(D).

*(5).* The difference of the resolvents has Frobenius norm at most C‖Z−D‖\_F/r². Integrate e^{−cn/r}r^{−2}dr, which gives C/n, and add e^{−cn} for the inner arc.

*(6), radii below r₀ = d²/l⁵.* Here use the crude bound C√d/r for the difference. As |f_n| ≤ e^{−c'l²}, this part, with the inner arc, costs O(√d·l·e^{−c'l²}).

*Radii from r₀ to d⁶.* Put B = (r+D)^{−1/2}. By G3 and G2,

‖B(Z−D)B‖\_F ≤ C√(l/d) Σ_j h_j/(r+h_j) ≤ C√(l/d)(K + Cd/√r),

since the terms with j ≥ K are at most min(1, Cd²/(rj²)). For r ≥ r₀ this is at most Cl³/√d, hence small. The diagonal matrix B(z−D)B has entries (z−h_j)/(r+h_j), of modulus at least c by the angle of the rays. So B(z−Z)B is invertible by a Neumann series, and since ‖B‖² ≤ 1/r the two resolvents differ in Frobenius norm by at most C√(l/d)(K + Cd/√r)/r. The integral from r₀ to d⁶ is at most C√(l/d)(Kl + d/√r₀) ≤ Cd^{−1/2}l⁴.

*Radii above d⁶.* By G4, ‖Z−D‖\_F ≤ C√d·h₁ ≤ C√d·d⁵. The integrand of (5) gives at most C√d·d⁵/d⁶ = Cd^{−1/2}. Adding up proves (6). ∎

**Consequence.** For n ≥ c₂d²/l³ and d large,

(7) ‖A^n − A₀^n‖₁ ≤ d^{−1/3} and |‖A^n‖\_F² − ‖A₀^n‖\_F²| ≤ d^{−1/3}.

*Proof.* Write A^n − A₀^n = A^p(A^q − A₀^q) + (A^p − A₀^p)A₀^q with p = ⌊n/2⌋, q = n−p. By (2) the Frobenius norms of A^p and A₀^q are at most Cl^{3/4}. Apply (6) to the halves with c₂/3 in place of c₂. For the squared norms multiply the Frobenius difference by the sum of the two Frobenius norms. Both errors are O(l^{3/4}d^{−2/5}). ∎

All these estimates hold on G for all n in the stated range at once.

**The remaining range** is s ≥ s_\*. Write t = sg₁. Section 6 treats t ≥ 10 and section 7 treats t < 10.

## 6. The range s ≥ s_\*, sg₁ ≥ 10

**The gap event G6.** Let S = 1 + Σ_{j≥2} g₂/g_j (this is S₊ in [L]) and m = tr W/d − 1. With X₀ and the tilde convention of [L] (replace g₁ by g₂ everywhere), put

e = X₀ + |m̃| + 2g₂.

*Matching the two notes.* The skew matrix S_K is twice the matrix K of [L]. So T = T(W) + mI with T(W) = Δ + S_K − (tr W/d)I as in [L], and therefore, exactly,

Z/h₁ − D/h₁ = P_L + m·D/h₁,

where P_L is the weighted perturbation called P in [L] (not a projection). By (1) of [L], ‖P_L‖\_F ≤ X₀. Also |m − m̃| ≤ g₂/d and ‖D/h₁‖\_F ≤ √S. Hence

(8) ‖Z − D‖\_F ≤ C h₁ e S.

*Probability of G6.* X₀, m̃, g₂ and S depend only on (g₂,…,g_d) and the eigenvectors, and the eigenvectors are independent of the spectrum. So [L] Lemma 3(a) applies conditionally on all these variables, and P(γ ≤ δ | g₂,…,g_d, eigenvectors) ≤ δ² for 0 < δ ≤ 1, where δ may be a function of the conditioning variables. For δ > 1 the bound follows from 1 ≤ δ². (An unconditional gap bound would not be enough here, because the threshold is random.) Thus, for each constant H₁ ≥ 1,

P(γ ≤ H₁eS⁴) ≤ H₁² E[e²S⁸] ≤ H₁² (E e⁴)^{1/2}(E S^{16})^{1/2} = O(1/d).

Here E S^{16} and E(d²g₂)⁴ are bounded by [L] Lemma 4, E X₀⁴ = O(d^{−2}) by [L] (3), and E m⁴ = O(d^{−4}) by the χ² law of d·tr W. The other conditions in G are combined with this one by a union bound, not by conditioning.

On G6, since γ ≤ 1 and S ≥ 1, we have eS ≤ γ/H₁ and eS⁴ ≤ 1/H₁.

**Blocks.** By G2, g₁ ≤ g_K ≤ Cl²/d², so h₁ ≥ cd²/l². Split s into k = ⌊t⌋ integer lengths that differ by at most one. As s = th₁, each length n satisfies h₁/2 ≤ n ≤ 3h₁, so a₁^n ≥ c. Put

B_n = A^n/a₁^n, B_n⁰ = A₀^n/a₁^n.

* *Differences.* By (5) and (8), ‖B_n − B_n⁰‖\_F ≤ CeS.
* *Sizes.* Since |a_j| ≤ e^{−cg_j} on [0,5] and e^{−ch₁g_j} ≤ Cg₁/g_j, the half powers satisfy ‖A₀^{n'}‖\_F² ≤ CS for n' ≥ h₁/6; by (5) and (8) the same holds for A. Splitting into halves gives ‖B_n − B_n⁰‖₁ ≤ CeS², and ‖B_n‖₁, ‖B_n⁰‖₁ ≤ CS.
* *Gap.* B_n⁰ is diagonal with first entry 1. The derivative of log((1−x)/(1+x)) is at most −2 on [0,1), so an entry with g_j < 1 is at most e^{−2n(g₂−g₁)} ≤ e^{−h₁g₂γ} ≤ e^{−γ} ≤ 1−γ/2. Entries with g_j ≥ 1 are at most C(2/3)^n in modulus, which is smaller than ½.

Let L₀ be a large absolute constant, and choose H₁ large after L₀.

**Case k ≤ L₀ log(2S)/γ.** Replace the factors B_n by B_n⁰ one at a time. In trace norm,

‖A^s − A₀^s‖₁/a₁^s ≤ C k eS² exp(CkeS) =: η.

By G6, keS² ≤ L₀ log(2S)/(H₁S²), so η is as small as we like once H₁ is large. After division by a₁^s the margin of A₀ is at least

(1−a₁^s)Σ_{g_j<1}(a_j/a₁)^s − 2d((2/3)/a₁)^s ≥ 1 − e^{−20} − o(1),

because a₁^s ≤ e^{−2t} ≤ e^{−20}. The traces differ by at most ηa₁^s. The squared Frobenius norms differ by at most ηa₁^s·(‖A^s‖+‖A₀^s‖) ≤ 3ηa₁^{2s}. So tr A^s > ‖A^s‖\_F².

**Case k > L₀ log(2S)/γ.** Take one of the blocks B_n and let P be its spectral projection for the disc |z−1| < γ/4. On the circle the resolvent of B_n⁰ has norm at most 4/γ, and ‖B_n − B_n⁰‖ ≤ CeS ≤ Cγ/H₁ ≤ γ/8. So the resolvent of B_n has norm at most 8/γ and

‖P − P₀‖ ≤ CeS/γ ≤ C/H₁, with P₀ the projection on the first coordinate.

By continuity along the segment from B_n⁰ to B_n, P has rank one. It is real, since the disc is symmetric under conjugation. It commutes with A, so its range and kernel are invariant under **every** block, whatever its length.

For H₁ large, the range of P is a graph {(ξ, pξ)} over the first coordinate and the kernel is a graph {(qy, y)} over the others, with |p|, |q| ≤ 1/10. In the coordinate y, a block B_{n'} acts on the kernel as its lower right part plus its lower left part times q, so with norm at most 1 − γ/2 + CeS ≤ 1 − γ/4. On the range it acts as a scalar b_{n'} = 1 + O(eS), read off from its first row. Passing to and from the coordinate y costs a constant factor **once** for the whole product, not once per block. Keep one factor in trace norm:

A^sP = λP, λ = a₁^s∏b_{n'} > 0, ‖A^s(I−P)‖₁/λ ≤ CS exp(−γ(k−1)/4 + CkeS) ≤ CS e^{−c'kγ} ≤ CS(2S)^{−c'L₀} < 1/8

for L₀ large; here CkeS ≤ Ckγ/H₁ is absorbed, and c' does not depend on H₁. Moreover λ ≤ exp(−2t + CkeS) < 1/4, tr P = 1 and ‖P‖\_F = ‖P‖ ≤ 5/4. Hence

tr A^s − ‖A^s‖\_F² ≥ λ(1 − 1/8) − λ²(5/4 + 1/8)² ≥ λ(7/8 − ¼·(11/8)²) > 0.

No bound for a single step on the kernel is claimed; only whole blocks contract.

## 7. The range s ≥ s_\*, sg₁ < 10

Let b = 1/40.

**A term in the middle.** Suppose d^{−1/10} ≤ sg_j ≤ bl for some j. Then g_j is small and e^{−3sg_j} ≤ a_j^s ≤ e^{−2sg_j}, so a_j^s(1−a_j^s) ≥ c·d^{−1/10}. Indeed, for sg_j ≤ 1 the first factor is bounded below and the second is at least c·sg_j. Above 1 the second is bounded below and the first is at least d^{−3/40}. The negative terms of A₀ sum to at least −2d(2/3)^s, which is negligible, and by (7) passing from A₀ to A costs at most 2d^{−1/3}. So there is no failure.

**Otherwise** there is a nonempty *slow* group of indices 1,…,r with

u := sg_r < d^{−1/10}, and v := sg_{r+1} > bl.

Indeed sg₁ < 10 < bl for d large, so sg₁ < d^{−1/10}. By G5 and s ≥ s_\*, sg₄₀ > d^{−1/10}, so r < 40. By G4, u ≥ s_\*d^{−5} ≥ d^{−4}. The margin may be as small as order u, so the absolute error in (7) alone cannot ensure positivity; the errors below are either relative to u, or relative to a_{r+1}^s, or smaller than d^{−4}.

Put q = h_{r+1}/h_r = u/v, which tends to 0. Let P₀ be the projection on the slow coordinates.

### 7.1 The slow part

Write Z in blocks for the slow and the other coordinates: Z₁₁ = D₁^{1/2}(I+T₁₁)D₁^{1/2}, and so on.

*The projection.* Let |z| = h_r/4. Since Re(I+T₁₁) = Δ₁₁ ≥ ½ and D₁ ≥ h_r,

Re⟨(Z₁₁−z)x, x⟩ ≥ ½|D₁^{1/2}x|² − ¼h_r|x|² ≥ ¼|D₁^{1/2}x|²,

so ‖D₁^{1/2}(z−Z₁₁)^{−1}D₁^{1/2}‖ ≤ 4. Also ‖Z₂₂‖ ≤ Ch_{r+1}, so ‖h_r(z−Z₂₂)^{−1}‖ ≤ C. Multiply z − Z on both sides by G = diag(D₁^{−1/2}, h_r^{−1/2}I). The diagonal blocks then have bounded inverses and the off-diagonal blocks are O(√q). Undoing the scaling costs ‖G‖² ≤ 1/h_r. So on this circle the resolvent of Z differs from that of diag(Z₁₁, Z₂₂) by O(√q/h_r).

Let P be the spectral projection of Z for the spectrum outside the circle. The eigenvalues of Z₁₁ have real part at least h_r/2 and those of Z₂₂ lie inside. Integrating the resolvents, ‖P − P₀‖ ≤ C√q, and P has rank r. P is real and commutes with A.

*The perturbation of the identity.* Let F = A^sP − P. The function f_s − 1 vanishes at infinity and its only pole, −1, lies inside the circle. So F is the integral of (f_s−1) times the resolvent of Z over the circle, with negative orientation. On the circle |f_s − 1| ≤ Cs/h_r = Cu, by the binomial expansion of (1 − 2/(z+1))^s. Therefore

F = diag(f_s(Z₁₁) − I, 0) + O(u√q), f_s(Z₁₁) − I = −2sZ₁₁^{−1} + O(u²),

where the second formula expands (I − 2(Z₁₁+I)^{−1})^s and uses ‖Z₁₁^{−1}‖ ≤ 2/h_r. As r < 40, all ranks here are bounded, and the errors hold in trace norm too.

The real part of (I+T₁₁)^{−1} is (I+T₁₁)^{−T}Δ₁₁(I+T₁₁)^{−1} ≥ cI. So tr Z₁₁^{−1} ≥ c·tr D₁^{−1} ≥ cg_r, and

tr F ≤ −cu + C(u√q + u²), ‖F‖ ≤ Cu.

*The margin.* P is a real idempotent of rank r, so ‖P‖\_F² − r = ½‖P − Pᵀ‖\_F² ≤ Cq. As PF = F, tr(PᵀF) = tr F + tr((Pᵀ−P)F) = tr F + O(u√q). Hence

(9) tr(A^sP) − ‖A^sP‖\_F² = r + tr F − ‖P‖\_F² − 2tr(PᵀF) − ‖F‖\_F² ≥ cu − C(q + u√q + u²) ≥ c'u,

because q/u = 1/v ≤ 1/(bl) → 0.

### 7.2 The fast part

Let R = A^s(I−P), so A^s = A^sP + R. Let B be a large absolute constant.

**Case bl < v ≤ Bl.** Split s into ⌊v⌋ lengths n that differ by at most one. As s = vh_{r+1}, h_{r+1}/2 ≤ n ≤ 3h_{r+1}. Now **r+1 ≤ 40 ≤ K, so G2 gives g_{r+1} ≤ g_K ≤ Cl²/d², and hence n ≥ cd²/l². By (2), therefore, ‖A^n‖\_F² ≤ Cl.** (The weaker bound n ≥ cd²/l³ alone would give l^{3/2}, which would also be enough.) Also (6) and (7) apply.

*P from one block.* The slow entries a_j^n of A₀^n tend to 1, since ng_j ≤ 3q. The others have modulus at most ½, since n ≥ s/⌊v⌋ − 1 gives ng_{r+1} ≥ 1−g_{r+1}, and for g_j ≥ 1 we have the separate bound (2/3)^n. By (6) and comparison of resolvents on |z−1| = 1/4, the spectral projection of A^n for this disc has rank r and differs from P₀ by O(d^{−2/5}). It equals P: on Ran P the eigenvalues z of Z have |z| ≥ h_r/4 and positive real part, so f_n(z) − 1 = O(n/h_r) = O(q), and this accounts for all r eigenvalues of A^n in the disc, with multiplicity.

*Normalised blocks.* Put a = a_{r+1}; then a^n ≥ c. The projections P and P₀ differ by a matrix of rank at most 2r, so with (7)

‖A^n(I−P)/a^n − A₀^n(I−P₀)/a^n‖₁ ≤ Cd^{−1/3}.

The matrices A₀^n(I−P₀)/a^n have norm at most 1. Telescoping over at most Bl blocks, ‖R − A₀^s(I−P₀)‖₁ ≤ C l d^{−1/3}a^s. Consequently

tr R ≥ (1 − d((2/3)/a)^s − Cld^{−1/3})a^s = (1−o(1))a^s.

For the squared norm, estimate one normalised block by ‖A^n‖\_F² ≤ Cl and the others by 1+O(d^{−1/3}) in operator norm: ‖R‖\_F² ≤ C l a^{2s}. This is o(a^s), since a^s ≤ e^{−2v} ≤ d^{−1/20}.

*Cross term.* As (A^sP)R = 0 and A^sP = P + F,

|tr((A^sP)ᵀR)| = |tr(((A^sP)ᵀ − A^sP)R)| ≤ ‖(A^sP)ᵀ − A^sP‖\_F‖R‖\_F ≤ C(√q + u)√l·a^s = o(a^s).

With (9), tr A^s − ‖A^s‖\_F² ≥ c'u + (1−o(1))a^s > 0.

**Case v > Bl.** Split s into ⌈20l⌉ nearly equal lengths n. Then n ≥ cd²/l³, n/h_r ≤ u → 0 and n/h_{r+1} ≥ B/21. For B large, |a_j|^n ≤ e^{−cng_j} ≤ 1/4 for all j > r. The same comparison on |z−1| = 1/4 identifies P and gives ‖A^n(I−P)‖ ≤ ½. So

‖R‖₁ ≤ d·‖R‖ ≤ d·2^{−20l} = o(d^{−4}).

Since ‖A^sP‖\_F is bounded, tr R, ‖R‖\_F² and the cross term are all o(d^{−4}), hence o(u), and (9) gives a positive margin.

## 8. Conclusion

The constants are chosen in this order: C_K, C₁, c₁; then c_\* and S₀; then L₀, H₁ and B; then d large. All of them are absolute.

On G there is no failure for 2 ≤ s < S₀ (G7), for S₀ ≤ s ≤ s_\* (section 3), for s ≥ s_\* with sg₁ ≥ 10 (section 6), or for s ≥ s_\* with sg₁ < 10 (section 7). The case distinctions in sections 6 and 7 depend on s, but they are made on the one event G and cost no probability. As P(Gᶜ) = O(1/d), the Theorem follows. ∎

For the Corollary, P(E_s) ≤ P(⋃\_{s'≥2}E_{s'}) for each s ≥ 2, so F(d) ≤ sup_{s≥2}P(E_s) ≤ P(⋃\_{s≥2}E_s) ≤ C/d. By Theorem 1 of the [sharp rate note](sharp-rate.md), d·F(d) has a positive limit, which gives the lower bound of order 1/d. ∎

## 9. Numerical checks, limits and relation to earlier work

**Numerical check.** Evidence only, not part of the proof. The script is not included here. Failure at some s was tested on a grid (s = 2 to 15, then m·2^k with 8 ≤ m ≤ 15, up to at least 400d²), which can miss failures between grid points. For the displayed estimate x the approximate binomial standard error is √(x(d−x)/samples).

| d | samples | d · (fraction of samples with a failure) | standard error |
|---|---|---|---|
| 5 | 30000 | 0.341 | 0.007 |
| 10 | 20000 | 0.259 | 0.011 |
| 20 | 5000 | 0.204 | 0.028 |
| 40 | 700 | 0.23 | 0.11 (4 failures) |

This is consistent with order 1/d. These dimensions are far too small to test the asymptotic argument.

**Limits.**

* The constant C and the starting dimension are not explicit. For F(d) alone the [explicit rate note](rate.md) has explicit constants, with a weaker order.
* s = 1 is excluded.
* The result depends on the cited parts of the two earlier notes. Apart from the Lean-verified statements listed on the [folder page](README.md), those are AI-reviewed paper arguments too.

**Earlier work.**

* The registry problem, the limit F(d) → 0, was **already solved upstream by other authors**: @pankajarm ([PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137)) and @mjkang-estrella ([PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732)). This note answers a different question, and we claim no registry credit for it.
* A limited search of public sources on 27 December 2026 found no bound for all powers at once, here or in the registry. It covered the registry's proposals and issues, general web and arXiv searches, and nearby papers at abstract level. That is not a novelty or priority claim.
* The motivating question is due to Yaroslav Bulatov ([MathOverflow 485413](https://mathoverflow.net/questions/485413)).
