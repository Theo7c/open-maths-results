/-
The lower bound in (E2) for `j ≥ K`, `K ≥ 8 log d`, as used in section 1 of
`../uniform-power-rate-20261227.md`: `g_j ≥ j²/(12000 d²)` outside probability `d⁻⁴`.
No singular-value theorem is assumed. Then the Nash bound for Gaussian matrices with no
event assumed.
-/
import Mathlib
import GaussianE1
import Greedy

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- On some `(k+1)`-dimensional subspace `|Bu|² ≤ g_{k+1}|u|²`. -/
lemma exists_low_subspace (B : Mat) (k : Fin d) :
    ∃ E : Submodule ℝ (Eu d), (k : ℕ) + 1 ≤ Module.finrank ℝ E ∧
      ∀ u ∈ E, (B *ᵥ u.ofLp) ⬝ᵥ (B *ᵥ u.ofLp) ≤ gEig B k * ‖u‖ ^ 2 := by
  have hG := isHermitian_gram B
  set b := hG.eigenvectorBasis
  set I := Finset.univ.filter fun i => hG.eigenvalues i ≤ gEig B k
  have hI : (k : ℕ) + 1 ≤ I.card := by
    rw [card_eigenvalues_le, ← Fin.card_Iic k]
    exact Finset.card_le_card fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, gEig_mono B (Finset.mem_Iic.1 hj)⟩
  let E := Submodule.span ℝ (Set.range fun i : I => b i)
  have hdim : Module.finrank ℝ E = I.card :=
    (finrank_span_eq_card (b.orthonormal.linearIndependent.comp (fun i : I => (i : Fin d))
      Subtype.val_injective)).trans (by simp)
  refine ⟨E, by rw [hdim]; exact hI, fun u hu => ?_⟩
  have h0 : ∀ i, i ∉ I → ⟪b i, u⟫ = 0 := by
    intro i hi
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact b.orthonormal.2 fun h => hi (h ▸ j.2)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h1 : ∀ i, ⟪b i, WithLp.toLp 2 (gram B *ᵥ u.ofLp)⟫ = hG.eigenvalues i * ⟪b i, u⟫ := by
    intro i
    have hs : (gram B)ᵀ = gram B := by rw [gram, transpose_mul, transpose_transpose]
    have := hG.mulVec_eigenvectorBasis i
    rw [inner_dot, inner_dot, dotProduct_mulVec, ← mulVec_transpose, hs, this, smul_dotProduct,
      smul_eq_mul]
  have h2 : (B *ᵥ u.ofLp) ⬝ᵥ (B *ᵥ u.ofLp) = ⟪u, WithLp.toLp 2 (gram B *ᵥ u.ofLp)⟫ := by
    rw [inner_dot, gram, ← mulVec_mulVec, dotProduct_mulVec u.ofLp, vecMul_transpose]
  rw [h2, ← b.sum_inner_mul_inner, ← b.sum_sq_inner_right u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h1, real_inner_comm]
  by_cases hi : i ∈ I
  · have := (Finset.mem_filter.1 hi).2
    nlinarith [sq_nonneg ⟪b i, u⟫]
  · simp [h0 i hi]

lemma mat_mulVec (x : Fin d → Fin d → ℝ) (u : Fin d → ℝ) : mat x *ᵥ u = ∑ i, u i • x i := by
  ext a
  simp [mulVec, dotProduct, mat, mul_comm]

/-- If `g_{k+1}` is too small, there is a long cascade of near-dependencies. -/
lemma cascade_of_small (hd : 0 < d) (x : Fin d → Fin d → ℝ) (k : Fin d)
    (h : gEig ((1 / √d : ℝ) • mat x) k < 1 / 12000 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) :
    x ∈ Cascade (((k : ℝ) + 1) / 6000) (((k : ℕ) + 2) / 2) d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨E, h1, h2⟩ := exists_low_subspace ((1 / √d : ℝ) • mat x) k
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine cascade_of_subspace (σ := 1 / 12000 * ((k : ℝ) + 1) ^ 2 / d) (N := d)
    (r := ((k : ℕ) + 1) / 2) (by positivity) ?_ _ d x E le_rfl (by omega) fun u hu => ?_
  · have h3 : ((k : ℝ) + 1) < 2 * ((((k : ℕ) + 1) / 2 : ℕ) + 1 : ℝ) := by
      exact_mod_cast (by omega : (k : ℕ) + 1 < 2 * (((k : ℕ) + 1) / 2 + 1))
    set r1 : ℝ := (((k : ℕ) + 1) / 2 : ℕ) + 1
    have hr1 : 0 < r1 := by positivity
    have e : 1 / 12000 * ((k : ℝ) + 1) ^ 2 / d * (d / r1)
        = 1 / 12000 * ((k : ℝ) + 1) ^ 2 / r1 := by field_simp
    rw [e, div_lt_iff₀ hr1]
    nlinarith
  · have h4 := h2 u hu
    have hs : (1 / √d : ℝ) * (1 / √d) = 1 / d := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hd0.le, one_mul]
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs,
      mat_mulVec, one_div, inv_mul_le_iff₀ hd0] at h4
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_right h.le (sq_nonneg ‖u‖)
    calc (d : ℝ) * (gEig ((1 / √d : ℝ) • mat x) k * ‖u‖ ^ 2)
        ≤ d * (1 / 12000 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 * ‖u‖ ^ 2) := by gcongr
      _ = _ := by field_simp

/-- **(E2), lower half, for `j ≥ K ≥ 8 log d`**, columns form. -/
theorem eventE2_colLaw (hd : 0 < d) {K : ℝ} (hK : 8 * Real.log d ≤ K) :
    colLaw d {x | ¬ EventE2 K (1 / 12000) (mat x)} ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 4) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  let A : Fin d → Set (Fin d → Fin d → ℝ) := fun k =>
    {x | K ≤ (k : ℝ) + 1 ∧
      gEig ((1 / √d : ℝ) • mat x) k < 1 / 12000 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
  have hsub : {x : Fin d → Fin d → ℝ | ¬ EventE2 K (1 / 12000) (mat x)} ⊆ ⋃ k, A k := by
    intro x hx
    have hx' : ¬ EventE2 K (1 / 12000) (mat x) := hx
    unfold EventE2 at hx'
    push Not at hx'
    obtain ⟨k, h1, h2⟩ := hx'
    exact Set.mem_iUnion.2 ⟨k, h1, h2⟩
  have hA : ∀ k, colLaw d (A k) ≤ ex (-5 * Real.log d) := by
    intro k
    by_cases hk : K ≤ (k : ℝ) + 1
    swap
    · refine (measure_mono_null (fun x hx => ?_) measure_empty).le.trans zero_le
      exact hk hx.1
    refine (measure_mono fun x hx => cascade_of_small hd x k hx.2).trans
      ((cascade_prob hd (ρ := ((k : ℝ) + 1) / 6000) (by positivity) _ d 0 (by omega)).trans (ex_mono ?_))
    set l : ℕ := ((k : ℕ) + 2) / 2
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ ((k : ℕ) + 2) / 2)
    have hl2 : (k : ℝ) + 1 ≤ 2 * l := by
      exact_mod_cast (by omega : (k : ℕ) + 1 ≤ 2 * (((k : ℕ) + 2) / 2))
    have h3 : 4 * Real.log d ≤ l := by linarith
    have h4 : (l : ℝ) * (1491 * (((k : ℝ) + 1) / 6000)) ≤ l * (l / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : (l : ℝ) * (4 * Real.log d) ≤ l * l := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : 1 * Real.log d ≤ l * Real.log d := mul_le_mul_of_nonneg_right hl1 hlog
    push_cast
    nlinarith
  calc _ ≤ colLaw d (⋃ k, A k) := measure_mono hsub
    _ ≤ ∑ k, colLaw d (A k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin d, ex (-5 * Real.log d) := Finset.sum_le_sum fun k _ => hA k
    _ = ex (Real.log d) * ex (-5 * Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rw [ex, Real.exp_log hd0, ENNReal.ofReal_natCast]
    _ = _ := by
        rw [← ex_add, ex]
        congr 1
        have : Real.log d + -5 * Real.log d = -((4 : ℕ) * Real.log d) := by push_cast; ring
        rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hd0, one_div]

section RandomMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **(E2), lower half, for `j ≥ K`, any `K ≥ 8 log d`**: `g_j ≥ j²/(12000 d²)` for all such `j`
at once, outside probability `d⁻⁴`. -/
theorem gaussian_E2 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 0 < d) {K : ℝ}
    (hK : 8 * Real.log d ≤ K) :
    P {ω | ¬ EventE2 K (1 / 12000) (X ω)} ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 4) :=
  (gaussian_transfer hX _).trans (eventE2_colLaw hd hK)

/-- **The Nash bound for Gaussian matrices, no event assumed.** For `d ≥ 22000` and
`K ≥ 8 log d`, outside probability `5 exp(-d/200) + d⁻⁴`, for every `m ≥ 1` at once,
`‖A^m‖_F², ‖A₀^m‖_F² ≤ 4K + C d/√m` with the explicit absolute constant `C`. -/
theorem gaussian_nash {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d) {K : ℝ}
    (hK : 8 * Real.log d ≤ K) :
    P {ω | ¬ ∀ m : ℕ, 1 ≤ m →
        frobSq (projProduct (X ω) ^ m)
            ≤ 4 * K + 2 * √2 * (6 + 41) / √(1 / 12000) * (d / √m) ∧
          frobSq (symA ((1 / √d : ℝ) • X ω) ^ m)
            ≤ 4 * K + 2 * √2 * (6 + 41) / √(1 / 12000) * (d / √m)}
      ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ)) + 1 / (d : ℝ) ^ 4) := by
  have hK0 : 0 ≤ K := le_trans (by have := Real.log_natCast_nonneg d; positivity) hK
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono (t := {ω | ¬ EventE1 41 (X ω)} ∪ {ω | ¬ EventE2 K (1 / 12000) (X ω)})
    fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add (gaussian_E1 hX hd) (gaussian_E2 hX (by omega) hK)))
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  obtain ⟨h1, h2⟩ := hn
  refine hω fun m hm => ?_
  have hc : (1 / √d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  exact paper_nash (X ω) hc hK0 (by norm_num) (fun i => (h1.2.2 i).1) h1.1 h1.2.1 h2 hm

end RandomMatrix

end B301

#print axioms B301.gaussian_E2
#print axioms B301.gaussian_nash
