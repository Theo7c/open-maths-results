/-
Deterministic half of (E2): if `|∑ u_i x_i|² ≤ σ|u|²` on a large subspace, then many columns in
succession are close to the span of the remaining ones.
-/
import Mathlib
import SmallBall

set_option autoImplicit false

namespace B301

open scoped RealInnerProductSpace

variable {d n : ℕ}

/-- A subspace of dimension `≥ r > 0` of `ℝ^n` has a vector with `u_j = 1`, `|u|² ≤ n/r`. -/
lemma exists_spread_vector (E : Submodule ℝ (Eu n)) {r : ℝ} (hr : 0 < r)
    (hE : r ≤ Module.finrank ℝ E) :
    ∃ j : Fin n, ∃ u ∈ E, u j = 1 ∧ ‖u‖ ^ 2 ≤ n / r := by
  let b := stdOrthonormalBasis ℝ E
  let τ : Fin n → ℝ := fun j => ∑ i, ((b i : Eu n) j) ^ 2
  have hsum : ∑ j, τ j = Module.finrank ℝ E := by
    simp only [τ]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, ((b i : Eu n) j) ^ 2 = 1 := fun i => by
      rw [← EuclideanSpace.real_norm_sq_eq]
      have := b.orthonormal.1 i
      rw [Submodule.norm_coe, this, one_pow]
    simp [this]
  obtain ⟨j, hj⟩ : ∃ j, r / n ≤ τ j := by
    by_contra! hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hsum
      rw [← hsum] at hE; linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : ∑ j, τ j < ∑ _j : Fin n, r / n :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ => hc j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne', hsum] at this
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hτ : 0 < τ j := lt_of_lt_of_le (by positivity) hj
  let u : E := (τ j)⁻¹ • ∑ i, ((b i : Eu n) j) • b i
  refine ⟨j, u, u.2, ?_, ?_⟩
  · have : (u : Eu n) j = (τ j)⁻¹ * τ j := by simp [u, τ, sq]
    rw [this, inv_mul_cancel₀ hτ.ne']
  · have h1 : ‖∑ i, ((b i : Eu n) j) • b i‖ ^ 2 = τ j := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      simp [τ, sq]
    have h2 : ‖(u : Eu n)‖ ^ 2 = (τ j)⁻¹ := by
      rw [Submodule.norm_coe, norm_smul, mul_pow, h1, Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [h2, ← inv_div]
    exact inv_anti₀ (by positivity) hj

/-- Insert a zero coordinate at position `j`. -/
def insertZero (j : Fin (n + 1)) : Eu n →ₗ[ℝ] Eu (n + 1) where
  toFun u := WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) 0 u.ofLp)
  map_add' u v := by
    ext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp
  map_smul' c u := by
    ext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp

lemma insertZero_norm (j : Fin (n + 1)) (u : Eu n) : ‖insertZero j u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ j]
  simp [insertZero]

lemma insertZero_injective (j : Fin (n + 1)) : Function.Injective (insertZero j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have := insertZero_norm j u
  rw [hu] at this
  simpa using this.symm

lemma finrank_comap_insertZero (j : Fin (n + 1)) (E : Submodule ℝ (Eu (n + 1))) :
    Module.finrank ℝ E ≤ Module.finrank ℝ (E.comap (insertZero j)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq E (LinearMap.range (insertZero j))
  have h2 : Module.finrank ℝ (LinearMap.range (insertZero j)) = n := by
    rw [LinearMap.finrank_range_of_inj (insertZero_injective j)]; simp
  have h3 : Module.finrank ℝ ↥(E ⊔ LinearMap.range (insertZero j)) ≤ n + 1 := by
    simpa using Submodule.finrank_le (E ⊔ LinearMap.range (insertZero j))
  have h4 : Module.finrank ℝ ↥(E ⊓ LinearMap.range (insertZero j))
      = Module.finrank ℝ (E.comap (insertZero j)) := by
    rw [inf_comm, ← Submodule.map_comap_eq]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (insertZero_injective j) _)).symm
  omega

/-- **Greedy step.** -/
theorem cascade_of_subspace {σ ρ N : ℝ} {r : ℕ} (hσ : 0 ≤ σ) (hρ : σ * (N / (r + 1)) < ρ) :
    ∀ (l n : ℕ) (x : Fin n → Fin d → ℝ) (E : Submodule ℝ (Eu n)), (n : ℝ) ≤ N →
      l + r ≤ Module.finrank ℝ E →
      (∀ u ∈ E, (∑ i, u i • x i) ⬝ᵥ (∑ i, u i • x i) ≤ σ * ‖u‖ ^ 2) → x ∈ Cascade ρ l n
  | 0, _, _, _, _, _, _ => Set.mem_univ _
  | l + 1, 0, _, E, _, h, _ => by
    have : Module.finrank ℝ E ≤ 0 := by simpa using Submodule.finrank_le E
    omega
  | l + 1, n + 1, x, E, hN, h, hE => by
    have hr : (0 : ℝ) < r + 1 := by positivity
    obtain ⟨j, u, hu, huj, hun⟩ := exists_spread_vector E hr (by exact_mod_cast (by omega))
    refine Set.mem_iUnion.2 ⟨j, ⟨fun i => -u (j.succAbove i), ?_⟩, ?_⟩
    · have e : x j - ∑ i, -u (j.succAbove i) • x (j.succAbove i) = ∑ i, u i • x i := by
        rw [Fin.sum_univ_succAbove _ j, huj]
        simp [sub_eq_add_neg]
      rw [e]
      refine (hE u hu).trans_lt (lt_of_le_of_lt ?_ hρ)
      refine mul_le_mul_of_nonneg_left (hun.trans ?_) hσ
      gcongr
    · refine cascade_of_subspace hσ hρ l n _ (E.comap (insertZero j)) ?_ ?_ fun v hv => ?_
      · push_cast at hN; linarith
      · have := finrank_comap_insertZero j E
        omega
      · have h1 := hE _ hv
        rw [insertZero_norm, Fin.sum_univ_succAbove _ j] at h1
        simpa [insertZero] using h1

end B301

#print axioms B301.cascade_of_subspace
