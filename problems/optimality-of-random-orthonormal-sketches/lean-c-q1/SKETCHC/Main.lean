import SKETCHC.Err
import SKETCHC.Tail
import SKETCHC.Expect

/-! Conjecture 7.1(c) fails over `ℂ` with `q ≥ 1`: `n = r = 3`, `ℓ = 2`, `q = 1`. -/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ComplexOrder ComplexConjugate

namespace SKETCHC

/-- Size of the correction. -/
noncomputable def cc : ℝ := kap / 4

/-- The scalar error, averaged over the Gaussian vector, for every spectrum. -/
theorem scalar_expect {l0 l1 l2 : ℝ} (h2 : 0 < l2) (h12 : l2 ≤ l1) (h01 : l1 ≤ l0) :
    ∫⁻ z : E3, ENNReal.ofReal (eN cc l0 l1 l2 (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2)) ∂P3 ≤
      ENNReal.ofReal ((1 - kap ^ 2 / 64) * (l1 + l2)) := by
  have k0 := kap_pos
  have k1 := kap_le
  have h1 : 0 < l1 := by linarith
  have hc0 : 0 ≤ cc := by unfold cc; positivity
  have hm : Measurable fun z : E3 => eN cc l0 l1 l2 (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2) := by
    unfold eN sN gN; fun_prop
  have hn : ∀ z : E3, 0 ≤ eN cc l0 l1 l2 (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2) := fun z =>
    abs_nonneg _
  rcases le_total (cc * l1) l2 with h | h
  · have hm' : Measurable fun z : E3 =>
        eN cc l0 l1 l2 (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2) + cc * l2 / 2 := hm.add_const _
    have key := expect_le hm' (fun z => add_nonneg (hn z) (by positivity)) le_rfl h1.le h2.le le_rfl
      (by
        filter_upwards [ae_pos 0, ae_pos 1, ae_pos 2] with z q0 q1 q2
        have := eN_big hc0 h2 h12 h01 q0 q1 q2 h
        simpa [a1, a2] using this)
    have e : ∫⁻ z : E3, ENNReal.ofReal
        (eN cc l0 l1 l2 (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2) + cc * l2 / 2) ∂P3 =
        ∫⁻ z : E3, ENNReal.ofReal (eN cc l0 l1 l2 (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2)) ∂P3 +
          ENNReal.ofReal (cc * l2 / 2) := by
      simp_rw [ENNReal.ofReal_add (hn _) (by positivity : 0 ≤ cc * l2 / 2)]
      rw [lintegral_add_left (by fun_prop)]; simp
    rw [e] at key
    have k2 := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top key
    rw [← ENNReal.ofReal_sub _ (by positivity)] at k2
    refine k2.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold cc at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h k0.le, mul_le_mul_of_nonneg_right k1 h2.le,
      mul_pos k0 h2]
  · have key := expect_le (b := (1 - cc) ^ 2 * l1) (d := cc * l1) hm hn (by positivity) h1.le h2.le
      (by positivity) (by
        filter_upwards [ae_pos 0, ae_pos 1, ae_pos 2] with z q0 q1 q2
        have := eN_small hc0 (by unfold cc; linarith) h2 h12 h01 q0 q1 q2 h
        simpa [a1, a2, w12] using this)
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : (225 / 256 : ℝ) ≤ (1 - cc) ^ 2 := by unfold cc; nlinarith
    have h4 : 225 / 256 * (l1 * kap) ≤ (1 - cc) ^ 2 * (l1 * kap) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : kap ^ 2 * (l1 + l2) ≤ (1 / 4 * kap) * (2 * l1) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      nlinarith
    unfold cc at h4 ⊢
    nlinarith [mul_pos k0 h1]

theorem posDef_of_rank (H : M3) (hH : H.PosSemidef) (hr : H.rank = 3) : H.PosDef := by
  have hdet : H.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 := H.mulVecLin.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℂ H.mulVecLin.range = 3 := hr
    have h3 : H.mulVecLin.ker = ⊥ := by
      rw [← Submodule.finrank_eq_zero]; simp at h1; omega
    have h4 : v ∈ H.mulVecLin.ker := hv0
    rw [h3] at h4
    exact hv h4
  exact hH.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet.isUnit)

/-- The corrected Nyström approximation beats the conjectured constant, uniformly in `H`. -/
theorem uniform_bound (H : M3) (hH : H.PosDef) :
    ∫⁻ z : E3, ENNReal.ofReal (nuclearNorm (H - alg cc (Om z) (H * Om z))) ∂P3 ≤
      ENNReal.ofReal (1 - kap ^ 2 / 64) * ENNReal.ofReal (tailNuc 1 H) := by
  obtain ⟨U, l, hU, rfl, hl, h01, h12⟩ := exists_diag H hH
  have k0 := kap_pos
  have k1 := kap_le
  have hk : 0 ≤ 1 - kap ^ 2 / 64 := by nlinarith
  have hUs : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU]
  let F : E3 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (eN cc (l 0) (l 1) (l 2) (‖z 0‖ ^ 2) (‖z 1‖ ^ 2) (‖z 2‖ ^ 2))
  have hF : Measurable F := by unfold F eN sN gN; fun_prop
  have hae : ∀ i, ∀ᵐ z ∂P3, 0 < ‖(app Uᴴ z) i‖ ^ 2 := by
    intro i
    have h := ae_pos i
    rw [P3, ← std_matrix Uᴴ hUs] at h
    exact ae_of_ae_map (app Uᴴ).continuous.aemeasurable h
  calc _ ≤ ∫⁻ z : E3, F (app Uᴴ z) ∂P3 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos 0, hae 0, hae 1, hae 2] with z h0 p0 p1 p2
        refine ENNReal.ofReal_le_ofReal (err_le cc U hU l hl z ?_ ?_)
        · intro h; simp [h] at h0
        · intro i; fin_cases i
          · exact p0
          · exact p1
          · exact p2
    _ = ∫⁻ z, F z ∂P3 := unitary_inv Uᴴ hUs F hF
    _ ≤ ENNReal.ofReal ((1 - kap ^ 2 / 64) * (l 1 + l 2)) := scalar_expect (hl 2) h12 h01
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hk]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (tail_ge U hU l h01 h12) hk)

/-- The conjecture fails at `n = 3`, `ℓ = 2`, `r = 3`, `q = 1`. -/
theorem not_at : ¬ NystromOptimalAt.{0} ℂ 3 2 3 1 := by
  intro hN
  have hm : Measurable fun z : E3 => Om z := Om_meas.comp (by fun_prop)
  have h := hN E3 P3 (fun z => Om z) hm (by
    filter_upwards [ae_pos 0] with z h0
    exact Om_rank z (by intro h; simp [h] at h0)) (alg cc) (alg_meas cc)
  have hle := h.trans (iSup_le fun H => iSup_le fun hH => iSup_le fun hr =>
    ENNReal.div_le_of_le_mul (uniform_bound H (posDef_of_rank H hH hr)))
  have k0 := kap_pos
  have k1 := kap_le
  rw [ENNReal.ofReal_le_ofReal_iff (by nlinarith)] at hle
  norm_num [alpha_complex] at hle
  nlinarith

/-- Conjecture 7.1(c) is false over `ℂ` even when `q ≥ 1`. -/
theorem fullStatement : FullStatement :=
  fullStatement_of le_rfl (by norm_num) (by norm_num) le_rfl not_at

end SKETCHC

#print axioms SKETCHC.fullStatement
