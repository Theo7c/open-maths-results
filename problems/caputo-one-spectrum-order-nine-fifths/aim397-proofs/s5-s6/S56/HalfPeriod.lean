import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# The Fourier integral of a decreasing positive function

`|∫_0^∞ φ(y) e^{iωy} dy| ≤ ∫_0^{π/|ω|} φ`.  This replaces Stirling's formula in Lemma 6.2.
-/

open MeasureTheory Set

namespace AIM397.S56

lemma half_period {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ioi 0)) (h0 : ∀ y, 0 < y → 0 ≤ φ y)
    (hi : IntegrableOn φ (Ioi 0)) {ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ y in Ioi (0 : ℝ), (φ y : ℂ) * Complex.exp ((ω * y : ℝ) * Complex.I)‖ ≤
      ∫ y in Ioc (0 : ℝ) (Real.pi / |ω|), φ y := by
  set h := Real.pi / |ω| with hh
  have hh0 : 0 < h := div_pos Real.pi_pos (abs_pos.2 hω)
  let e : ℝ → ℂ := fun y => Complex.exp ((ω * y : ℝ) * Complex.I)
  have he1 : ∀ y, ‖e y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I _
  have hem : Continuous e := by fun_prop
  have heh : ∀ y, e (y + h) = -e y := by
    intro y
    have h1 : Complex.exp ((ω * h : ℝ) * Complex.I) = -1 := by
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · have : ω * h = -Real.pi := by
          rw [hh, abs_of_neg hneg]; field_simp
        rw [this]; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · have : ω * h = Real.pi := by
          rw [hh, abs_of_pos hpos]; field_simp
        rw [this, Complex.exp_pi_mul_I]
    simp only [e]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, h1]; ring
  have hie : ∀ {s : Set ℝ} {f : ℝ → ℝ}, IntegrableOn f s → IntegrableOn (fun y => (f y : ℂ) * e y) s :=
    fun hf => hf.ofReal.mul_bdd (c := 1) hem.aestronglyMeasurable (.of_forall fun y => (he1 y).le)
  -- the shifted function
  have hsh : IntegrableOn (fun y => φ (y - h)) (Ioi h) := by
    have := (measurePreserving_sub_right volume h).integrableOn_comp_preimage
      (MeasurableEquiv.subRight h).measurableEmbedding (f := φ) (s := Ioi 0)
    have hs : (fun x => x - h) ⁻¹' Ioi 0 = Ioi h := by ext x; simp
    rw [hs] at this
    exact this.2 hi
  have shift : ∀ F : ℝ → ℂ, ∫ y in Ioi h, F (y - h) = ∫ y in Ioi (0 : ℝ), F y := by
    intro F
    have := (measurePreserving_sub_right volume h).setIntegral_preimage_emb
      (MeasurableEquiv.subRight h).measurableEmbedding F (Ioi 0)
    have hs : (fun x => x - h) ⁻¹' Ioi 0 = Ioi h := by ext x; simp
    rwa [hs] at this
  have shiftR : ∫ y in Ioi h, φ (y - h) = ∫ y in Ioi (0 : ℝ), φ y := by
    have := (measurePreserving_sub_right volume h).setIntegral_preimage_emb
      (MeasurableEquiv.subRight h).measurableEmbedding φ (Ioi 0)
    have hs : (fun x => x - h) ⁻¹' Ioi 0 = Ioi h := by ext x; simp
    rwa [hs] at this
  set J := ∫ y in Ioi (0 : ℝ), (φ y : ℂ) * e y with hJ
  have e1 : ∫ y in Ioi h, (φ (y - h) : ℂ) * e y = -J := by
    have := shift fun y => (φ y : ℂ) * e (y + h)
    simp only [sub_add_cancel] at this
    rw [this, hJ, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only; rw [heh]; ring
  have hsplit : Ioc 0 h ∪ Ioi h = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hh0.le
  have hd : Disjoint (Ioc 0 h) (Ioi h) := Ioc_disjoint_Ioi le_rfl
  have i1 : IntegrableOn φ (Ioc 0 h) := hi.mono_set Ioc_subset_Ioi_self
  have i2 : IntegrableOn φ (Ioi h) := hi.mono_set (Ioi_subset_Ioi hh0.le)
  have e2 : J = (∫ y in Ioc 0 h, (φ y : ℂ) * e y) + ∫ y in Ioi h, (φ y : ℂ) * e y := by
    rw [hJ, ← hsplit, setIntegral_union hd measurableSet_Ioi (hie i1) (hie i2)]
  have e3 : 2 * J = (∫ y in Ioc 0 h, (φ y : ℂ) * e y) +
      ∫ y in Ioi h, ((φ y - φ (y - h) : ℝ) : ℂ) * e y := by
    have : ∫ y in Ioi h, ((φ y - φ (y - h) : ℝ) : ℂ) * e y =
        (∫ y in Ioi h, (φ y : ℂ) * e y) - ∫ y in Ioi h, (φ (y - h) : ℂ) * e y := by
      rw [← integral_sub (hie i2) (hie hsh)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only; push_cast; ring
    rw [this, e1]
    linear_combination e2
  have e4 : ∫ y in Ioi (0 : ℝ), φ y = (∫ y in Ioc 0 h, φ y) + ∫ y in Ioi h, φ y := by
    rw [← hsplit, setIntegral_union hd measurableSet_Ioi i1 i2]
  have n1 : ‖∫ y in Ioc 0 h, (φ y : ℂ) * e y‖ ≤ ∫ y in Ioc 0 h, φ y := by
    refine norm_integral_le_of_norm_le i1 ((ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun y hy => ?_))
    rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 y hy.1)]
  have n2 : ‖∫ y in Ioi h, ((φ y - φ (y - h) : ℝ) : ℂ) * e y‖ ≤
      ∫ y in Ioi h, (φ (y - h) - φ y) := by
    refine norm_integral_le_of_norm_le (hsh.sub i2) ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun y hy => ?_))
    have hy : h < y := hy
    have : φ y ≤ φ (y - h) := hφ (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
    rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  rw [integral_sub hsh i2, shiftR, e4] at n2
  have n3 : ‖2 * J‖ ≤ 2 * ∫ y in Ioc 0 h, φ y := by
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    linarith
  rw [norm_mul] at n3
  simp only [Complex.norm_ofNat] at n3
  linarith

/-- `(1-e^{-y})^{β-1} e^{-σy}`. -/
noncomputable def phi (β σ y : ℝ) : ℝ := (1 - Real.exp (-y)) ^ (β - 1) * Real.exp (-(σ * y))

lemma one_sub_exp_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - Real.exp (-y) := by
  have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

lemma phi_nonneg {β σ y : ℝ} (hy : 0 < y) : 0 ≤ phi β σ y := by
  have := one_sub_exp_pos hy
  unfold phi; positivity

lemma phi_antitone {β σ : ℝ} (hβ : β < 1) (hσ : 0 < σ) : AntitoneOn (phi β σ) (Ioi 0) := by
  intro x hx y hy hxy
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have h1 := one_sub_exp_pos hx
  have h2 := one_sub_exp_pos hy
  unfold phi
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos h1 ?_ (by linarith)) ?_ (by positivity)
    (by positivity)
  · have : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    linarith
  · exact Real.exp_le_exp.2 (by nlinarith)

/-- `φ(y) ≤ y^{β-1} e^{-κy}` with `κ = σ + β - 1`. -/
lemma phi_le {β σ y : ℝ} (hβ : β < 1) (hy : 0 < y) :
    phi β σ y ≤ y ^ (β - 1) * Real.exp (-((σ + β - 1) * y)) := by
  have h1 : y * Real.exp (-y) ≤ 1 - Real.exp (-y) := by
    have h2 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-y)]
  have h4 : 0 < y * Real.exp (-y) := by positivity
  unfold phi
  calc _ ≤ (y * Real.exp (-y)) ^ (β - 1) * Real.exp (-(σ * y)) := by
        gcongr ?_ * _
        exact Real.rpow_le_rpow_of_nonpos h4 h1 (by linarith)
    _ = _ := by
        rw [Real.mul_rpow hy.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring

lemma measurable_phi (β σ : ℝ) : Measurable (phi β σ) := by unfold phi; fun_prop

lemma integrable_phi {β σ : ℝ} (h0 : 0 < β) (hβ : β < 1) (hσ : 0 < σ + β - 1) :
    IntegrableOn (phi β σ) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β - 1) (b := σ + β - 1)
    (by linarith) one_pos hσ
  refine Integrable.mono' h (measurable_phi β σ).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => ?_))
  rw [Real.norm_of_nonneg (phi_nonneg hy)]
  have h2 := phi_le (σ := σ) hβ hy
  rwa [Real.rpow_one, neg_mul]

/-- The symbol bound `|∫ φ e^{iωy}| ≤ (π/|ω|)^β/β`. -/
lemma phi_symbol {β σ : ℝ} (h0 : 0 < β) (hβ : β < 1) (hσ : 0 < σ + β - 1) {ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ y in Ioi (0 : ℝ), (phi β σ y : ℂ) * Complex.exp ((ω * y : ℝ) * Complex.I)‖ ≤
      (Real.pi / |ω|) ^ β / β := by
  have hi := integrable_phi h0 hβ hσ
  refine (half_period (phi_antitone hβ (by linarith)) (fun y => phi_nonneg) hi hω).trans ?_
  have hh0 : 0 < Real.pi / |ω| := div_pos Real.pi_pos (abs_pos.2 hω)
  have h2 : IntegrableOn (fun y : ℝ => y ^ (β - 1)) (Ioc 0 (Real.pi / |ω|)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh0.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  calc _ ≤ ∫ y in Ioc (0 : ℝ) (Real.pi / |ω|), y ^ (β - 1) := by
        refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) h2 measurableSet_Ioc
          fun y hy => (phi_le hβ hy.1).trans ?_
        have : Real.exp (-((σ + β - 1) * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hy.1])
        exact mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) this
    _ = _ := by
        rw [← intervalIntegral.integral_of_le hh0.le, integral_rpow (.inl (by linarith)),
          sub_add_cancel, Real.zero_rpow h0.ne', sub_zero]

end AIM397.S56
