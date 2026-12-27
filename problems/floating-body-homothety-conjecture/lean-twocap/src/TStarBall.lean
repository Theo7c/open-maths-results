import Mathlib

/-! Ball facts for the two-cap test: trace-free forms integrate to 0 over the unit ball of `ℝ³`;
volume of a cap of the unit ball. -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace TStar

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The quadratic form `∑ q i j y_i y_j`. -/
def quad (q : Fin 3 → Fin 3 → ℝ) (y : E3) : ℝ := ∑ i, ∑ j, q i j * (y i * y j)

lemma continuous_quad (q) : Continuous (quad q) := by unfold quad; fun_prop

lemma quad_smul (q) (r : ℝ) (y : E3) : quad q (r • y) = r ^ 2 * quad q y := by
  simp only [quad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ball_comp (R : E3 ≃ₗᵢ[ℝ] E3) (f : E3 → ℝ) :
    ∫ y in closedBall (0 : E3) 1, f (R y) = ∫ y in closedBall (0 : E3) 1, f y := by
  have h := R.measurePreserving.setIntegral_preimage_emb
    R.toHomeomorph.measurableEmbedding f (closedBall (0 : E3) 1)
  have e : (R : E3 → E3) ⁻¹' closedBall (0 : E3) 1 = closedBall 0 1 := by
    ext y; simp
  rw [← h, e]

lemma ball_offdiag {i j : Fin 3} (h : i ≠ j) :
    ∫ y in closedBall (0 : E3) 1, y i * y j = 0 := by
  let R : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
  have h1 := ball_comp R (fun y => y i * y j)
  have h2 : ∀ y : E3, (R y) i * (R y) j = -(y i * y j) := by
    intro y
    simp [R, LinearIsometryEquiv.piLpCongrRight_apply, h.symm]
  simp only [h2, integral_neg] at h1
  linarith

lemma ball_diag (i j : Fin 3) :
    ∫ y in closedBall (0 : E3) 1, y i * y i = ∫ y in closedBall (0 : E3) 1, y j * y j := by
  let R : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h1 := ball_comp R (fun y => y j * y j)
  have h2 : ∀ y : E3, (R y) j * (R y) j = y i * y i := by
    intro y
    simp [R, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.symm_swap]
  simpa only [h2] using h1

theorem ball_quad {q : Fin 3 → Fin 3 → ℝ} (hq : ∑ i, q i i = 0) :
    ∫ y in closedBall (0 : E3) 1, quad q y = 0 := by
  have hi : ∀ i j : Fin 3, IntegrableOn (fun y : E3 => q i j * (y i * y j)) (closedBall 0 1) :=
    fun i j => (by fun_prop : Continuous fun y : E3 => q i j * (y i * y j)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  unfold quad
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have : ∀ i, ∫ y in closedBall (0 : E3) 1, ∑ j, q i j * (y i * y j) =
      q i i * ∫ y in closedBall (0 : E3) 1, y 0 * y 0 := by
    intro i
    rw [integral_finsetSum _ fun j _ => hi i j, Finset.sum_eq_single i]
    · rw [integral_const_mul, ball_diag i 0]
    · intro j _ hj
      rw [integral_const_mul, ball_offdiag hj.symm, mul_zero]
    · simp
  simp only [this, ← Finset.sum_mul, hq, zero_mul]

/-- area of the section of the unit ball at height `x` -/
lemma slice (x : ℝ) : volume {w : Fin 2 → ℝ | x ^ 2 + (w 0 ^ 2 + w 1 ^ 2) ≤ 1} =
    ENNReal.ofReal (Real.pi * max (1 - x ^ 2) 0) := by
  by_cases hx : 0 ≤ 1 - x ^ 2
  · have h := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
        (ε := √(1 - x ^ 2))).nullMeasurableSet
    have e : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' closedBall 0 (√(1 - x ^ 2)) =
        {w : Fin 2 → ℝ | x ^ 2 + (w 0 ^ 2 + w 1 ^ 2) ≤ 1} := by
      ext w
      simp only [mem_preimage, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mem_ofPred_eq]
      rw [Real.sqrt_le_sqrt_iff hx]
      constructor <;> intro h <;> linarith
    rw [← e, h, EuclideanSpace.volume_closedBall_fin_two, max_eq_left hx,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx, mul_comm,
      ENNReal.ofReal_mul Real.pi_pos.le]
  · have e : {w : Fin 2 → ℝ | x ^ 2 + (w 0 ^ 2 + w 1 ^ 2) ≤ 1} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rw [e, max_eq_right (by linarith)]; simp

lemma exists_frame {u : E3} (hu : ‖u‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = u := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => u) := by
    refine ⟨fun _ => hu, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

theorem cap_volume {u : E3} (hu : ‖u‖ = 1) (a : ℝ) :
    volume.real {y : E3 | y ∈ closedBall (0 : E3) 1 ∧ a ≤ ⟪y, u⟫} =
      ∫ x in Ici a, Real.pi * max (1 - x ^ 2) 0 := by
  obtain ⟨b, rfl⟩ := exists_frame hu
  let S : Set (ℝ × (Fin 2 → ℝ)) := {p | a ≤ p.1 ∧ p.1 ^ 2 + (p.2 0 ^ 2 + p.2 1 ^ 2) ≤ 1}
  have hS : MeasurableSet S := by
    refine (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le
        (by fun_prop : Measurable fun p : ℝ × (Fin 2 → ℝ) => p.1 ^ 2 + (p.2 0 ^ 2 + p.2 1 ^ 2))
        measurable_const)
  have hT := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    ((PiLp.volume_preserving_ofLp (Fin 3)).comp b.repr.measurePreserving)
  have h := hT.measure_preimage hS.nullMeasurableSet
  have e : {y : E3 | y ∈ closedBall (0 : E3) 1 ∧ a ≤ ⟪y, b 0⟫} =
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘
        (@WithLp.ofLp 2 (Fin 3 → ℝ)) ∘ b.repr) ⁻¹' S := by
    ext y
    have h0 : ⟪y, b 0⟫ = b.repr y 0 := by rw [b.repr_apply_apply, real_inner_comm]
    have hn : ‖y‖ ≤ 1 ↔ (b.repr y 0) ^ 2 + ((b.repr y 1) ^ 2 + (b.repr y 2) ^ 2) ≤ 1 := by
      rw [← b.repr.norm_map y, EuclideanSpace.norm_eq, Real.sqrt_le_one]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
    simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right, h0, hn, mem_preimage, S,
      Function.comp_apply]
    exact and_comm
  have hs : ∀ x, volume (Prod.mk x ⁻¹' S) =
      (Ici a).indicator (fun x => ENNReal.ofReal (Real.pi * max (1 - x ^ 2) 0)) x := by
    intro x
    by_cases hx : a ≤ x
    · rw [indicator_of_mem (mem_Ici.2 hx), ← slice x]
      congr 1; ext w; simp [S, hx]
    · rw [indicator_of_notMem (by simpa using hx)]
      have : Prod.mk x ⁻¹' S = ∅ := by ext w; simp [S, hx]
      rw [this, measure_empty]
  rw [measureReal_def, e, h, Measure.volume_eq_prod, Measure.prod_apply hS]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Ici, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun x => mul_nonneg Real.pi_pos.le (le_max_right _ _)
  · exact (by fun_prop : Continuous fun x : ℝ => Real.pi * max (1 - x ^ 2) 0).aestronglyMeasurable

lemma integrable_section : Integrable fun x : ℝ => Real.pi * max (1 - x ^ 2) 0 := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_
  have : 1 - x ^ 2 ≤ 0 := by
    by_contra h
    exact hx ⟨by nlinarith, by nlinarith⟩
  rw [max_eq_right this, mul_zero]

/-- Difference of two cap volumes (the caps may have different directions). -/
theorem cap_sub {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    volume.real {y : E3 | y ∈ closedBall (0 : E3) 1 ∧ a ≤ ⟪y, u⟫} -
      volume.real {y : E3 | y ∈ closedBall (0 : E3) 1 ∧ b ≤ ⟪y, v⟫} =
      Real.pi * ∫ x in a..b, max (1 - x ^ 2) 0 := by
  rw [cap_volume hu, cap_volume hv, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_Ioi_sub_Ioi' integrable_section.integrableOn
    integrable_section.integrableOn

end TStar
