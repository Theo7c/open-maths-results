/-
PARTIAL (k = 3 only). Compiles, no `sorry`. Finite and linear-algebra tools for the k = 3 proof.
Lemma A, Lemma T, Weyl and compression are proved in `Spectral.lean`; step 13 in `Core.lean`.
-/
import Mathlib
import RitzK3.Statement

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Registry to paper: the lists -/

/-- PROOF DRAFTED. The registry list is the list of Mathlib's ordered eigenvalues. -/
theorem eigs_eq_ofFn {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    eigs B hB = List.ofFn hB.eigenvalues₀ := by
  unfold eigs
  apply List.Perm.eq_of_sortedGE
  · rw [List.sortedGE_reverse]
    exact List.sortedLE_iff_pairwise.2 (Multiset.pairwise_sort _ _)
  · exact hB.eigenvalues₀_antitone.sortedGE_ofFn
  · refine (List.reverse_perm _).trans (Multiset.coe_eq_coe.1 ?_)
    rw [Multiset.sort_eq, ← Fin.univ_val_map]
    have h : hB.eigenvalues =
        hB.eigenvalues₀ ∘ (Fintype.equivOfCardEq (Fintype.card_fin _)).symm := rfl
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- PROOF DRAFTED. -/
theorem eigs_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    (eigs B hB).length = n := by
  rw [eigs_eq_ofFn, List.length_ofFn, Fintype.card_fin]

/-- PROOF DRAFTED. `getD` never reaches its default value on the indices the statement uses. -/
theorem eigs_getD {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) (i : ℕ)
    (hi : i < n) :
    (eigs B hB).getD i 0 = hB.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact hi⟩ := by
  have hl : i < (eigs B hB).length := by rw [eigs_length]; exact hi
  rw [List.getD_eq_getElem _ _ hl]
  simp only [eigs_eq_ofFn, List.getElem_ofFn]

/-- PROOF DRAFTED. An isometry `Fin 3 → Fin d` needs `3 ≤ d`; so `d < 3` is vacuous. -/
theorem three_le_of_isometry {d : ℕ} (X : Matrix (Fin d) (Fin 3) ℂ) (hX : Xᴴ * X = 1) :
    3 ≤ d := by
  have h := Matrix.rank_conjTranspose_mul_self X
  rw [hX, Matrix.rank_one, Fintype.card_fin] at h
  exact h.le.trans (Matrix.rank_le_height X)

/-- PROOF DRAFTED. The registry spread vanishes beyond `d / 2`, as in the paper. -/
theorem spread_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ)
    (h : ¬ 2 * j ≤ d) : spread A hA j = 0 := by
  unfold spread
  exact if_neg fun hh => h hh.2

/-! ## 2. Lemma A for k = 3 (Wielandt-type transport)

ROUTE CHANGE. The paper proves Lemma A for every `k` with generic flags and a limit in the
Grassmannian. For `k = 3` a dimension count is enough. In the 3-dimensional target write
`F₁ ⊆ F₂` for the images of the spans of the first one or two Ritz vectors, and `G₂ ⊇ G₃` for the
spans of the Ritz vectors `2..3` and `3..3`. The subspace `W` needed for each index set is:

* `{i}`: a nonzero vector of `Fᵢ ∩ Gᵢ` (`exists_common_vector`);
* `{1,2}`: `F₂`;   `{2,3}`: `G₂`;   `{1,2,3}`: everything;
* `{1,3}`: a plane containing `F₁` and `G₃` (`transport_one_three`).
-/

section Transport

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- PROOF DRAFTED. -/
theorem exists_common_vector (F G : Submodule ℂ V)
    (h : Module.finrank ℂ V < Module.finrank ℂ F + Module.finrank ℂ G) :
    ∃ w : V, w ∈ F ∧ w ∈ G ∧ w ≠ 0 := by
  have hne : F ⊓ G ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.2 hbot)
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, (Submodule.mem_inf.1 hw).1, (Submodule.mem_inf.1 hw).2, hw0⟩

/-- PROOF DRAFTED. The only index set that needs a construction. -/
theorem transport_one_three (F₁ F₂ G₃ : Submodule ℂ V) (h12 : F₁ ≤ F₂)
    (hF₁ : Module.finrank ℂ F₁ = 1) (hF₂ : Module.finrank ℂ F₂ = 2)
    (hG₃ : Module.finrank ℂ G₃ = 1) :
    ∃ W : Submodule ℂ V, Module.finrank ℂ W = 2 ∧ F₁ ≤ W ∧ G₃ ≤ W := by
  by_cases hle : G₃ ≤ F₂
  · exact ⟨F₂, hF₂, h12, hle⟩
  · refine ⟨F₁ ⊔ G₃, ?_, le_sup_left, le_sup_right⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq F₁ G₃
    have h2 : Module.finrank ℂ (F₁ ⊓ G₃ : Submodule ℂ V) = 0 := by
      by_contra hne
      have h3 : F₁ ⊓ G₃ = G₃ :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact hle (le_trans (le_of_eq h3.symm) (inf_le_left.trans h12))
    omega

end Transport

/-- PROOF DRAFTED. A vector in the span of the first `i + 1` eigenvectors has Rayleigh quotient
at least `lam i`; `w j` is the squared modulus of coordinate `j`. -/
theorem rayleigh_lower {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) (hs : ∀ j, i < j → w j = 0) :
    lam i * ∑ j, w j ≤ ∑ j, lam j * w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact mul_le_mul_of_nonneg_right (hlam hj) (hw j)
  · rw [hs j hj]; simp

/-- PROOF DRAFTED. The mirror bound on the span of the eigenvectors `i, i + 1, ...`. -/
theorem rayleigh_upper {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) (hs : ∀ j, j < i → w j = 0) :
    ∑ j, lam j * w j ≤ lam i * ∑ j, w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt i j with hj | hj
  · exact mul_le_mul_of_nonneg_right (hlam hj) (hw j)
  · rw [hs j hj]; simp

/-! ## 3. Lemma T (trace criterion) -/

/-- PROOF DRAFTED. Summation by parts as an inequality. -/
theorem abel_lower (a x : ℕ → ℝ) (n : ℕ) :
    (∀ i, i < n → a (i + 1) ≤ a i) →
    (∀ p, p ≤ n + 1 → 0 ≤ ∑ i ∈ Finset.range p, x i) →
    a n * ∑ i ∈ Finset.range (n + 1), x i ≤ ∑ i ∈ Finset.range (n + 1), a i * x i := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro ha hS
    have h1 := ih (fun i hi => ha i (by omega)) (fun p hp => hS p (by omega))
    have h2 := ha n (by omega)
    have h3 := hS (n + 1) (by omega)
    rw [Finset.sum_range_succ (fun i => a i * x i) (n + 1), Finset.sum_range_succ x (n + 1)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h3]

/-- PROOF DRAFTED. If the partial sums of `x` are at most those of `v`, with equal totals, and
`a` decreases, then `∑ a x ≤ ∑ a v` (T2). -/
theorem abel_majorisation (a x v : ℕ → ℝ) (n : ℕ) (ha : ∀ i, i < n → a (i + 1) ≤ a i)
    (hp : ∀ p, p ≤ n + 1 → ∑ i ∈ Finset.range p, x i ≤ ∑ i ∈ Finset.range p, v i)
    (ht : ∑ i ∈ Finset.range (n + 1), x i = ∑ i ∈ Finset.range (n + 1), v i) :
    ∑ i ∈ Finset.range (n + 1), a i * x i ≤ ∑ i ∈ Finset.range (n + 1), a i * v i := by
  have h := abel_lower a (fun i => v i - x i) n ha (fun p hp' => by
    rw [Finset.sum_sub_distrib]; exact sub_nonneg.2 (hp p hp'))
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [ht] at h
  linarith

/-- PROOF DRAFTED. Weights in `[0,1]` with the same total as the indicator of `top` cannot beat
`top`, if a level `t` separates `top` from the rest. This is the Ky Fan step, and with the row sums
of a doubly stochastic matrix it replaces Birkhoff's theorem in (T1). -/
theorem weighted_le_top {ι : Type*} [Fintype ι] (top : ι → Prop) [DecidablePred top]
    (x w : ι → ℝ) (t : ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)
    (hsum : ∑ j, w j = ∑ j, if top j then (1 : ℝ) else 0)
    (htop : ∀ j, top j → t ≤ x j) (hrest : ∀ j, ¬ top j → x j ≤ t) :
    ∑ j, w j * x j ≤ ∑ j, (if top j then (1 : ℝ) else 0) * x j := by
  have key : 0 ≤ ∑ j, ((if top j then (1 : ℝ) else 0) - w j) * (x j - t) := by
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : top j
    · rw [if_pos hj]
      exact mul_nonneg (sub_nonneg.2 (h1 j)) (sub_nonneg.2 (htop j hj))
    · rw [if_neg hj]
      nlinarith [mul_nonneg (h0 j) (sub_nonneg.2 (hrest j hj))]
  have expand : ∑ j, ((if top j then (1 : ℝ) else 0) - w j) * (x j - t) =
      ∑ j, (if top j then (1 : ℝ) else 0) * x j - ∑ j, w j * x j
        - t * (∑ j, (if top j then (1 : ℝ) else 0) - ∑ j, w j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [expand, hsum] at key
  linarith

/-! ## 4. Lemmas B and C and the counting rule

ROUTE CHANGE. The paper uses Sylvester's law and Haynsworth additivity. Only the inequality
"number of eigenvalues above `sig` is at most `pos(q) - m`" is needed, and an explicit positive
subspace gives it by dimension count. No inertia theory is used.
-/

/-- PROOF DRAFTED. **Lemma B** as an identity: the form vanishes on
`a₊ = a, b₊ = -κa, b₋ = b, a₋ = -κb`. `A₀`, `B₀` are the real parts of the Hermitian forms. -/
theorem lemmaB_null {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A₀ B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hA : ∀ x y, A₀ x y = A₀ y x) (hB : ∀ x y, B₀ x y = B₀ y x)
    (sig c kappa : ℝ) (hsig : 0 ≤ sig) (hc : c ^ 2 = 1 - sig ^ 2)
    (hk : kappa * (1 + sig) = c) (a b : V) :
    A₀ (a - kappa • b) (a - kappa • b) + B₀ (b - kappa • a) (b - kappa • a)
      + c * (A₀ (a - kappa • b) (b - kappa • a) + B₀ (a - kappa • b) (b - kappa • a))
      - sig * (A₀ a a - B₀ (kappa • a) (kappa • a) - A₀ (kappa • b) (kappa • b) + B₀ b b) = 0 := by
  have hne : (1 + sig) ≠ 0 := by positivity
  have h1 : kappa * c = 1 - sig := by
    apply mul_right_cancel₀ hne
    linear_combination c * hk + hc
  have h2 : kappa ^ 2 * (1 + sig) = 1 - sig := by linear_combination kappa * hk + h1
  have h3 : c * (1 + kappa ^ 2) = 2 * kappa := by linear_combination kappa * h1 - hk
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hA b a, hB b a]
  linear_combination (-(A₀ a a) - B₀ b b) * h1 + (A₀ b b + B₀ a a) * (h2 - h1)
    + (A₀ a b + B₀ a b) * h3

section Counting

variable {𝕜 E V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The form `q_sig` of Lemma C, `q(u) = |W u|² - sig ⟨Γ u, u⟩`. -/
noncomputable def qForm (W : E →ₗ[𝕜] V) (Γ : E →ₗ[𝕜] E) (sig : ℝ) (u : E) : ℝ :=
  ‖W u‖ ^ 2 - sig * RCLike.re (inner 𝕜 (Γ u) u)

/-- PROOF DRAFTED. **Lemma C**, algebraic core, with `D = W Γ W*`. For `Γ v = -v`,
`q(Γ W* z + v) = |(D - sig) z + W v|² + sig ⟨(D - sig) z, z⟩ + sig |v|²`. -/
theorem lemmaC_identity (W : E →ₗ[𝕜] V) (Ws : V →ₗ[𝕜] E) (Γ : E →ₗ[𝕜] E)
    (hadj : ∀ u z, inner 𝕜 (W u) z = inner 𝕜 u (Ws z))
    (hΓs : ∀ u w, inner 𝕜 (Γ u) w = inner 𝕜 u (Γ w)) (hΓ2 : ∀ u, Γ (Γ u) = u)
    (sig : ℝ) (z : V) (v : E) (hv : Γ v = -v) :
    qForm W Γ sig (Γ (Ws z) + v) =
      ‖(W (Γ (Ws z)) - (sig : 𝕜) • z) + W v‖ ^ 2
        + sig * RCLike.re (inner 𝕜 (W (Γ (Ws z)) - (sig : 𝕜) • z) z) + sig * ‖v‖ ^ 2 := by
  have e1 : RCLike.re (inner 𝕜 (Ws z) (Γ (Ws z))) = RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) := by
    rw [hadj, hΓs]
  have e2 : RCLike.re (inner 𝕜 (Ws z) v) = RCLike.re (inner 𝕜 (W v) z) := by
    rw [hadj, inner_re_symm]
  have e3 : RCLike.re (inner 𝕜 v (Γ (Ws z))) = -RCLike.re (inner 𝕜 (W v) z) := by
    rw [← hΓs, hv, inner_neg_left, map_neg, hadj]
  have e4 : RCLike.re (inner 𝕜 (Γ (Γ (Ws z) + v)) (Γ (Ws z) + v)) =
      RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) + 2 * RCLike.re (inner 𝕜 (W v) z) - ‖v‖ ^ 2 := by
    rw [map_add, hΓ2, hv, inner_add_left, inner_add_right, inner_add_right, inner_neg_left,
      inner_neg_left]
    simp only [map_add, map_neg]
    rw [e1, e2, e3, inner_self_eq_norm_sq]
    ring
  have e5 : ‖(W (Γ (Ws z)) - (sig : 𝕜) • z) + W v‖ ^ 2 =
      ‖W (Γ (Ws z)) + W v‖ ^ 2
        - 2 * (sig * (RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) + RCLike.re (inner 𝕜 (W v) z)))
        + sig ^ 2 * ‖z‖ ^ 2 := by
    have h : (W (Γ (Ws z)) - (sig : 𝕜) • z) + W v = (W (Γ (Ws z)) + W v) - (sig : 𝕜) • z := by
      abel
    rw [h, norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, inner_add_left, map_add,
      norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have e6 : RCLike.re (inner 𝕜 (W (Γ (Ws z)) - (sig : 𝕜) • z) z) =
      RCLike.re (inner 𝕜 (W (Γ (Ws z))) z) - sig * ‖z‖ ^ 2 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq]
  unfold qForm
  rw [e4, e5, e6, map_add]
  ring

/-- PROOF DRAFTED. A positive and a nonpositive subspace meet in `0`. -/
theorem finrank_add_le_of_pos_nonpos [FiniteDimensional 𝕜 E] (q : E → ℝ) (P N : Submodule 𝕜 E)
    (hP : ∀ x ∈ P, x ≠ 0 → 0 < q x) (hN : ∀ x ∈ N, q x ≤ 0) :
    Module.finrank 𝕜 P + Module.finrank 𝕜 N ≤ Module.finrank 𝕜 E := by
  refine Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 ?_)
  intro x hx hx'
  by_contra h0
  exact absurd (hP x hx h0) (not_lt.2 (hN x hx'))

/-- PROOF DRAFTED. **Counting rule.** `Z`: span of eigenvectors of `D = W Γ W*` with eigenvalue
above `sig`. `Em`: the `-1` space of `Γ`, of dimension `m`. `N`: a subspace on which `q ≤ 0`
(Lemma B gives dimension at least `m - e`). Then `dim Z ≤ dim E - m - dim N`, which is `e` when
`dim E = 2 m` and `dim N = m - e`. -/
theorem counting_rule [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
    (W : E →ₗ[𝕜] V) (Ws : V →ₗ[𝕜] E) (Γ : E →ₗ[𝕜] E)
    (hadj : ∀ u z, inner 𝕜 (W u) z = inner 𝕜 u (Ws z))
    (hΓs : ∀ u w, inner 𝕜 (Γ u) w = inner 𝕜 u (Γ w)) (hΓ2 : ∀ u, Γ (Γ u) = u)
    (sig : ℝ) (hsig : 0 < sig) (Z : Submodule 𝕜 V) (Em N : Submodule 𝕜 E)
    (hZ : ∀ z ∈ Z, z ≠ 0 → 0 < RCLike.re (inner 𝕜 (W (Γ (Ws z)) - (sig : 𝕜) • z) z))
    (hEm : ∀ v ∈ Em, Γ v = -v) (hN : ∀ u ∈ N, qForm W Γ sig u ≤ 0) :
    Module.finrank 𝕜 Z + Module.finrank 𝕜 Em + Module.finrank 𝕜 N ≤ Module.finrank 𝕜 E := by
  let φ : (Z × Em) →ₗ[𝕜] E := (Γ ∘ₗ Ws ∘ₗ Z.subtype).coprod Em.subtype
  have hφ : ∀ p : Z × Em, φ p = Γ (Ws (p.1 : V)) + (p.2 : E) := fun _ => rfl
  have hpos : ∀ p : Z × Em, p ≠ 0 → 0 < qForm W Γ sig (φ p) := by
    rintro ⟨z, v⟩ hne
    rw [hφ, lemmaC_identity W Ws Γ hadj hΓs hΓ2 sig (z : V) (v : E) (hEm v v.2)]
    have hsq := sq_nonneg ‖(W (Γ (Ws (z : V))) - (sig : 𝕜) • (z : V)) + W (v : E)‖
    by_cases hz : (z : V) = 0
    · have hv : (v : E) ≠ 0 := by
        intro hv
        exact hne (Prod.ext (Subtype.ext hz) (Subtype.ext hv))
      have h1 : 0 < ‖(v : E)‖ := norm_pos_iff.2 hv
      have h2 : RCLike.re (inner 𝕜 (W (Γ (Ws (z : V))) - (sig : 𝕜) • (z : V)) (z : V)) = 0 := by
        rw [hz, inner_zero_right, map_zero]
      rw [h2]
      have h3 : 0 < sig * ‖(v : E)‖ ^ 2 := by positivity
      linarith
    · have h1 := mul_pos hsig (hZ z z.2 hz)
      have h2 : 0 ≤ sig * ‖(v : E)‖ ^ 2 := by positivity
      linarith
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    have h1 := hpos p hne
    rw [hp] at h1
    simp [qForm] at h1
  have hrange : Module.finrank 𝕜 (LinearMap.range φ) =
      Module.finrank 𝕜 Z + Module.finrank 𝕜 Em := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]
  rw [← hrange]
  refine finrank_add_le_of_pos_nonpos (qForm W Γ sig) (LinearMap.range φ) N ?_ hN
  rintro x ⟨p, rfl⟩ hx
  refine hpos p fun hp => hx ?_
  rw [hp, map_zero]

end Counting

/-! ## 5. Step 7 without angles

ROUTE CHANGE. The paper gets `F ≤ (theta₁ / sin theta₁) R`. The same telescoping gives
`F ≤ (3 - 2 cos theta₁) R`, because `sin (theta_j - theta_{j+1}) = s_j c_{j+1} - c_j s_{j+1}`.
The factor still tends to 1 as `theta₁ → 0`, which is all that step 8 needs, and no `arcsin`
is involved. -/

/-- PROOF DRAFTED. The three coefficients of step 7. Here `x, y, z` are the sines and
`c₁ ≤ c₂ ≤ c₃` the cosines. -/
theorem angle_profile_factor (x y z c₁ c₂ c₃ : ℝ) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (h12 : c₁ ≤ c₂) (h23 : c₂ ≤ c₃) (h3 : c₃ ≤ 1) :
    (x * c₂ - c₁ * y) + (y * c₃ - c₂ * z) + z ≤ (3 - 2 * c₁) * x ∧
    (y * c₃ - c₂ * z) + z ≤ (3 - 2 * c₁) * y ∧
    z ≤ (3 - 2 * c₁) * z := by
  have hy : 0 ≤ y := hz.trans hyz
  have hx : 0 ≤ x := hy.trans hxy
  have h1 : 0 ≤ 1 - c₁ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hx (show 0 ≤ 1 - c₂ by linarith),
      mul_nonneg (sub_nonneg.2 hxy) h1, mul_nonneg hy (sub_nonneg.2 h3),
      mul_nonneg (show 0 ≤ x - z by linarith) h1, mul_nonneg hz (sub_nonneg.2 h12)]
  · nlinarith [mul_nonneg hy (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 hyz) h1,
      mul_nonneg hz (sub_nonneg.2 h12), mul_nonneg hy h1]
  · nlinarith [mul_nonneg hz h1]

/-! ## 6. Steps 10 and 11: multipliers without differentiable eigenvalues -/

/-- PROOF DRAFTED. **One multiplier for all directions.** If for every linear functional `f` some
point `z` of a compact convex set satisfies `f z ≤ 0`, then the set contains `0`. This is the only
separation argument steps 10 and 11 need. -/
theorem zero_mem_of_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hconv : Convex ℝ S) (hcomp : IsCompact S)
    (hdir : ∀ f : StrongDual ℝ E, ∃ z ∈ S, f z ≤ 0) : (0 : E) ∈ S := by
  by_contra h0
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed h0
  obtain ⟨z, hz, hfz⟩ := hdir f
  have h1 := hf z hz
  rw [map_zero] at hu
  linarith

/-- PROOF DRAFTED. **Quadratic gap bound.** `lam j` are the eigenvalues of `H`, `l` one of them,
`gam` a gap, `w j` squared coordinates of a unit vector `u`. It says
`gam |⟨(H - l) u, u⟩| ≤ ‖(H - l) u‖²`. For an eigenvector `u` of `H + t H'` at the matching
position, Weyl's inequality makes the right side `O(t²)`, so
`lam_i (H + t H') = l + t ⟨H' u, u⟩ + O(t²)`. This replaces the perturbation theorem (T5). -/
theorem quadratic_gap {ι : Type*} [Fintype ι] (lam w : ι → ℝ) (l gam : ℝ)
    (hgam : 0 ≤ gam) (hw : ∀ j, 0 ≤ w j) (hgap : ∀ j, lam j = l ∨ gam ≤ |lam j - l|) :
    gam * |∑ j, (lam j - l) * w j| ≤ ∑ j, (lam j - l) ^ 2 * w j := by
  have h1 : |∑ j, (lam j - l) * w j| ≤ ∑ j, |lam j - l| * w j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)]
  refine (mul_le_mul_of_nonneg_left h1 hgam).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases hgap j with hj | hj
  · rw [hj]; simp
  · rw [← sq_abs (lam j - l)]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (lam j - l)) (sub_nonneg.2 hj)) (hw j)]

/-- PROOF DRAFTED. (T8) for three numbers, as step 10 uses it. Only the range `[c, a]` and the total
are needed, not a sorted majorisation. -/
theorem prod_three_ge (a b c x y z : ℝ) (hc : 0 ≤ c) (hbc : c ≤ b) (hab : b ≤ a)
    (hx : c ≤ x) (hx' : x ≤ a) (hy : c ≤ y) (hy' : y ≤ a) (hz : c ≤ z) (hz' : z ≤ a)
    (hs : x + y + z = a + b + c) : a * b * c ≤ x * y * z := by
  have hx0 : 0 ≤ x := hc.trans hx
  have ha0 : 0 ≤ a := (hc.trans hbc).trans hab
  rcases le_total b x with hbx | hxb
  · have h1 : c * (a + b - x) ≤ y * z := by
      have e : a + b - x = y + z - c := by linarith
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hz)]
    have h2 : a * b ≤ x * (a + b - x) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hbx)]
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    have h4 := mul_le_mul_of_nonneg_left h1 hx0
    nlinarith [h3, h4]
  · have h1 : a * (b + c - x) ≤ y * z := by
      have e : b + c - x = y + z - a := by linarith
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 hy') (sub_nonneg.2 hz')]
    have h2 : b * c ≤ x * (b + c - x) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hxb) (sub_nonneg.2 hx)]
    have h3 := mul_le_mul_of_nonneg_left h2 ha0
    have h4 := mul_le_mul_of_nonneg_left h1 hx0
    nlinarith [h3, h4]

/-! ## 7. The 3 x 3 core: step 13 and reusable identities -/

/-- PROOF DRAFTED. Action of `I - 2 a a*` on a vector. -/
theorem reflection_apply (a w : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, ((if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j)) * w j =
      w i - 2 * a i * ∑ j, (starRingEnd ℂ) (a j) * w j := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- PROOF DRAFTED. **Step 13, algebraic core** (prefix pattern, odd value simple on both sides).

`h3` is equation (3), `C H - C G M = K C + N G C`, entry by entry; `M = I - 2 a a*`,
`N = I - 2 b b*`; `H a = l a`, `K b = l' b`. The order facts of the prefix pattern enter only as:
`l ≠ l'`, `l` is not an eigenvalue of `K`, `l'` is not an eigenvalue of `H`. Conclusion: every
off-diagonal entry of `H`, `K`, `T` vanishes, so every principal plane decouples. The case
`c 0 = 0` is included: only the squares of the `c i` must differ.

ROUTE CHANGE. The paper tests against eigenvectors of `K`; here `C a - s b` is shown to be in the
kernel of `K - l`, so no eigenbasis is needed. -/
theorem prefix_core (c g : Fin 3 → ℝ) (H K T M N : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3 → ℂ)
    (l l' : ℝ) (hll : l ≠ l')
    (hc : ∀ i j, i ≠ j → c i ^ 2 ≠ c j ^ 2)
    (hHs : ∀ i j, (starRingEnd ℂ) (H i j) = H j i) (hKs : ∀ i j, (starRingEnd ℂ) (K i j) = K j i)
    (hMs : ∀ i j, (starRingEnd ℂ) (M i j) = M j i) (hNs : ∀ i j, (starRingEnd ℂ) (N i j) = N j i)
    (hM : ∀ i j, M i j = (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hN : ∀ i j, N i j = (if i = j then (1 : ℂ) else 0) - 2 * b i * (starRingEnd ℂ) (b j))
    (ha1 : ∑ j, (starRingEnd ℂ) (a j) * a j = 1) (hb1 : ∑ j, (starRingEnd ℂ) (b j) * b j = 1)
    (hHa : ∀ i, ∑ j, H i j * a j = (l : ℂ) * a i) (hKb : ∀ i, ∑ j, K i j * b j = (l' : ℂ) * b i)
    (h3 : ∀ i j, (c i : ℂ) * H i j - (c i : ℂ) * ((g i : ℂ) * M i j) =
      K i j * (c j : ℂ) + N i j * ((g j : ℂ) * (c j : ℂ)))
    (hT : ∀ i j, T i j = (c i : ℂ) * (H i j - (g i : ℂ) * M i j))
    (hKl : ∀ v : Fin 3 → ℂ, (∀ i, ∑ j, K i j * v j = (l : ℂ) * v i) → ∀ i, v i = 0)
    (hHl : ∀ v : Fin 3 → ℂ, (∀ i, ∑ j, H i j * v j = (l' : ℂ) * v i) → ∀ i, v i = 0) :
    ∀ i j, i ≠ j → H i j = 0 ∧ K i j = 0 ∧ T i j = 0 := by
  -- the adjoint of (3): `H C - M G C = C K + C G N`
  have h3' : ∀ i j, H i j * (c j : ℂ) - M i j * ((g j : ℂ) * (c j : ℂ)) =
      (c i : ℂ) * K i j + (c i : ℂ) * ((g i : ℂ) * N i j) := by
    intro i j
    have e := congrArg (starRingEnd ℂ) (h3 j i)
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, hHs, hKs, hMs, hNs] at e
    linear_combination e
  -- `M a = -a`, `N b = -b`
  have hMa : ∀ i, ∑ j, M i j * a j = -a i := by
    intro i
    simp only [hM]
    rw [reflection_apply, ha1]
    ring
  have hNb : ∀ i, ∑ j, N i j * b j = -b i := by
    intro i
    simp only [hN]
    rw [reflection_apply, hb1]
    ring
  obtain ⟨β, hβ⟩ : ∃ β : ℂ,
      β = ∑ j, (starRingEnd ℂ) (b j) * ((g j : ℂ) * (c j : ℂ) * a j) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℂ,
      α = ∑ j, (starRingEnd ℂ) (a j) * ((g j : ℂ) * (c j : ℂ) * b j) := ⟨_, rfl⟩
  have hNw : ∀ i, ∑ j, N i j * ((g j : ℂ) * (c j : ℂ) * a j) =
      (g i : ℂ) * (c i : ℂ) * a i - 2 * b i * β := by
    intro i
    simp only [hN]
    rw [reflection_apply b (fun j => (g j : ℂ) * (c j : ℂ) * a j) i, ← hβ]
  have hMw : ∀ i, ∑ j, M i j * ((g j : ℂ) * (c j : ℂ) * b j) =
      (g i : ℂ) * (c i : ℂ) * b i - 2 * a i * α := by
    intro i
    simp only [hM]
    rw [reflection_apply a (fun j => (g j : ℂ) * (c j : ℂ) * b j) i, ← hα]
  -- (K - l) C a = 2 β b   and   (H - l') C b = -2 α a
  have key1 : ∀ i, ∑ j, K i j * ((c j : ℂ) * a j) =
      (l : ℂ) * ((c i : ℂ) * a i) + 2 * β * b i := by
    intro i
    have e1 := hHa i
    have e2 := hMa i
    have e3 := hNw i
    simp only [Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination -(a 0 * h3 i 0 + a 1 * h3 i 1 + a 2 * h3 i 2) + (c i : ℂ) * e1
      - (c i : ℂ) * (g i : ℂ) * e2 - e3
  have key2 : ∀ i, ∑ j, H i j * ((c j : ℂ) * b j) =
      (l' : ℂ) * ((c i : ℂ) * b i) - 2 * α * a i := by
    intro i
    have e1 := hKb i
    have e2 := hNb i
    have e3 := hMw i
    simp only [Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination (b 0 * h3' i 0 + b 1 * h3' i 1 + b 2 * h3' i 2) + (c i : ℂ) * e1
      + (c i : ℂ) * (g i : ℂ) * e2 + e3
  have hne : (l' : ℂ) - (l : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hll (Complex.ofReal_injective h).symm
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s * ((l' : ℂ) - (l : ℂ)) = 2 * β :=
    ⟨2 * β / ((l' : ℂ) - (l : ℂ)), div_mul_cancel₀ _ hne⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℂ, s' * ((l' : ℂ) - (l : ℂ)) = 2 * α :=
    ⟨2 * α / ((l' : ℂ) - (l : ℂ)), div_mul_cancel₀ _ hne⟩
  -- `C a = s b` and `C b = s' a`
  have k1 : ∀ i, (c i : ℂ) * a i - s * b i = 0 := by
    refine hKl (fun j => (c j : ℂ) * a j - s * b j) ?_
    intro i
    have e1 := key1 i
    have e2 := hKb i
    simp only [Fin.sum_univ_three] at e1 e2 ⊢
    linear_combination e1 - s * e2 - b i * hs
  have k2 : ∀ i, (c i : ℂ) * b i - s' * a i = 0 := by
    refine hHl (fun j => (c j : ℂ) * b j - s' * a j) ?_
    intro i
    have e1 := key2 i
    have e2 := hHa i
    simp only [Fin.sum_univ_three] at e1 e2 ⊢
    linear_combination e1 - s' * e2 + a i * hs'
  -- `a` has a single nonzero coordinate `i₀`, and `b` vanishes elsewhere too
  have hsq : ∀ i, a i ≠ 0 → (c i : ℂ) ^ 2 = s * s' := fun i hi =>
    mul_right_cancel₀ hi (by linear_combination (c i : ℂ) * k1 i + s * k2 i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall
    push_neg at hall
    simp [hall] at ha1
  have za : ∀ j, j ≠ i₀ → a j = 0 := by
    intro j hj
    by_contra hja
    have h1 : (c j : ℂ) ^ 2 = (c i₀ : ℂ) ^ 2 := (hsq j hja).trans (hsq i₀ hi₀).symm
    exact hc j i₀ hj (by exact_mod_cast h1)
  have zb : ∀ j, j ≠ i₀ → b j = 0 := by
    intro j hj
    by_contra hjb
    have e1 := k2 j
    rw [za j hj, mul_zero, sub_zero] at e1
    have hcj : (c j : ℂ) = 0 := (mul_eq_zero.1 e1).resolve_right hjb
    have e2 := k1 j
    rw [za j hj, mul_zero, zero_sub, neg_eq_zero] at e2
    have hs0 : s = 0 := (mul_eq_zero.1 e2).resolve_right hjb
    have e3 := k1 i₀
    rw [hs0, zero_mul, sub_zero] at e3
    have hci : (c i₀ : ℂ) = 0 := (mul_eq_zero.1 e3).resolve_right hi₀
    refine hc j i₀ hj ?_
    rw [Complex.ofReal_eq_zero.1 hcj, Complex.ofReal_eq_zero.1 hci]
  have hM0 : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    rw [hM, if_neg hij]
    by_cases hi : i = i₀
    · rw [za j fun h => hij (hi.trans h.symm)]; simp
    · rw [za i hi]; simp
  have hN0 : ∀ i j, i ≠ j → N i j = 0 := by
    intro i j hij
    rw [hN, if_neg hij]
    by_cases hi : i = i₀
    · rw [zb j fun h => hij (hi.trans h.symm)]; simp
    · rw [zb i hi]; simp
  intro i j hij
  have e1 := h3 i j
  have e2 := h3' i j
  rw [hM0 i j hij, hN0 i j hij] at e1 e2
  have hd : (c i : ℂ) ^ 2 - (c j : ℂ) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hc i j hij (by exact_mod_cast h)
  have hH0 : H i j = 0 := by
    refine (mul_eq_zero.1 (?_ : ((c i : ℂ) ^ 2 - (c j : ℂ) ^ 2) * H i j = 0)).resolve_left hd
    linear_combination (c i : ℂ) * e1 - (c j : ℂ) * e2
  have hK0 : K i j = 0 := by
    refine (mul_eq_zero.1 (?_ : ((c i : ℂ) ^ 2 - (c j : ℂ) ^ 2) * K i j = 0)).resolve_left hd
    linear_combination (c j : ℂ) * e1 - (c i : ℂ) * e2
  refine ⟨hH0, hK0, ?_⟩
  rw [hT, hH0, hM0 i j hij]
  ring

/-- PROOF DRAFTED. The pair inequality that closes step 14; `t = cos (phi_i - phi_j)`. -/
theorem step14_pair (x y e f t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ht : t ≤ 1) :
    (x - y) ^ 2 * (e ^ 2 + f ^ 2) ≤ (x ^ 2 + y ^ 2) * (e ^ 2 + f ^ 2) - 4 * x * y * e * f * t := by
  have h1 : 0 ≤ x * y * (e - f) ^ 2 := mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)
  have h2 : 0 ≤ x * y * (e * f) * (1 - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg hx hy) (mul_nonneg he hf)) (sub_nonneg.2 ht)
  nlinarith [h1, h2]

/-- PROOF DRAFTED. Step 15A: the identity behind the sign of `q z₁ z₂ W₀`. `C₁, C₂` are the
squared cosines, `f_i = g_i C_i`. -/
theorem step15_identity (g₁ g₂ C₁ C₂ : ℝ) :
    g₂ * (g₂ * C₂) - g₁ * (g₁ * C₁) - (g₁ + g₂) * (g₂ * C₂ - g₁ * C₁) =
      -(g₁ * g₂ * (C₂ - C₁)) := by
  ring

/-- PROOF DRAFTED. Step 16a, case 1: the identity that gives the last contradiction. -/
theorem step16a_identity (g₁ g₂ C₁ C₂ : ℝ) :
    (g₁ + g₂) * (C₁ * g₁ - C₂ * g₂) - (C₁ * g₁ ^ 2 - C₂ * g₂ ^ 2) = g₁ * g₂ * (C₁ - C₂) := by
  ring

/-- PROOF DRAFTED. Signature lemma of step 16b: a path Laplacian is a sum of two squares.
`star p * p` is the squared modulus. -/
theorem step16b_laplacian (r s : ℝ) (p₀ p₁ p₂ : ℂ) :
    star p₀ * (-(r : ℂ)) * p₀ + star p₀ * r * p₁ + star p₁ * r * p₀
      + star p₁ * (-(r : ℂ) - s) * p₁ + star p₁ * s * p₂ + star p₂ * s * p₁
      + star p₂ * (-(s : ℂ)) * p₂ =
    -(r : ℂ) * (star (p₀ - p₁) * (p₀ - p₁)) - (s : ℂ) * (star (p₁ - p₂) * (p₁ - p₂)) := by
  simp only [star_sub]
  ring

end OMA.S_g_knyazev_argentati_sine.K3
