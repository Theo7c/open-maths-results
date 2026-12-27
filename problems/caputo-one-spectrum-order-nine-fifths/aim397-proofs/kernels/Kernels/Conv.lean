import Kernels.Mittag

/-! **Lemma 1.1**, first part: for `1 < α < 2` and any potential `q`, equation (0.1) is equivalent,
for continuous `u`, to `u = w + e * (qu)`.

`cv f g x = ∫_0^x f(x-t) g(t) dt` is the convolution on `(0,1)`.  The two resolvent identities
`e = k - λ k*e` and `w = x - λ k*w` are proved termwise. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.Foundations

/-- `(f * g)(x) = ∫_0^x f(x-t) g(t) dt`. -/
noncomputable def cv (f g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in Ioo (0 : ℝ) x, f (x - t) * g t

/-- Truncation to `(0,1)`. -/
noncomputable def tr (f : ℝ → ℂ) : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator f

/-- Measurable and essentially bounded on `(0,1)`. -/
def Bd (h : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable h (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖h t‖ ≤ M

lemma bd_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) : Bd f := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨(hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo, M,
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hM t (Ioo_subset_Icc_self ht)⟩

lemma Bd.smul {h : ℝ → ℂ} (hh : Bd h) (z : ℂ) : Bd fun t => z * h t := by
  obtain ⟨h1, M, hM⟩ := hh
  exact ⟨aestronglyMeasurable_const.mul h1, ‖z‖ * M, hM.mono fun t ht => by
    rw [norm_mul]; gcongr⟩

lemma Bd.sub {f g : ℝ → ℂ} (hf : Bd f) (hg : Bd g) : Bd fun t => f t - g t := by
  obtain ⟨h1, M, hM⟩ := hf
  obtain ⟨h2, N, hN⟩ := hg
  exact ⟨h1.sub h2, M + N, by
    filter_upwards [hM, hN] with t a b using (norm_sub_le _ _).trans (add_le_add a b)⟩

lemma bd_mul {q : ℝ → ℝ} (hq : IsPotential q) {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) :
    Bd fun t => (q t : ℂ) * u t := by
  obtain ⟨h1, M, hM⟩ := bd_of_continuousOn hu
  obtain ⟨m, Q, hQ⟩ := hq
  refine ⟨(Complex.measurable_ofReal.comp_aemeasurable m).aestronglyMeasurable.mul h1, |Q| * M, ?_⟩
  filter_upwards [hM, hQ] with t a b
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (b.trans (le_abs_self Q)) a (norm_nonneg _) (abs_nonneg _)

lemma Bd.integrableOn {h : ℝ → ℂ} (hh : Bd h) : IntegrableOn h (Ioo 0 1) := by
  obtain ⟨h1, M, hM⟩ := hh
  exact Integrable.of_bound h1 M hM

lemma tr_integrable {h : ℝ → ℂ} (hh : Bd h) : Integrable (tr h) :=
  (integrable_indicator_iff measurableSet_Ioo).2 hh.integrableOn

lemma tr_bound {f : ℝ → ℂ} (hf : Continuous f) : ∃ M, ∀ t, ‖tr f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, fun t => ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [tr, indicator_of_mem ht]; exact hM t (Ioo_subset_Icc_self ht)
  · rw [tr, indicator_of_notMem ht, norm_zero]; exact hM0

lemma tr_pt (f g : ℝ → ℂ) {x : ℝ} (hx : x ≤ 1) (t : ℝ) :
    (Ioo (0 : ℝ) x).indicator (fun t => f (x - t) * g t) t = tr f (x - t) * tr g t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) x
  · have h1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx⟩
    have h2 : x - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [indicator_of_mem ht, tr, tr, indicator_of_mem h1, indicator_of_mem h2]
  · rw [indicator_of_notMem ht]
    by_cases h1 : t ∈ Ioo (0 : ℝ) 1
    · have h2 : x - t ∉ Ioo (0 : ℝ) 1 := fun h => ht ⟨h1.1, by linarith [h.1]⟩
      rw [tr, indicator_of_notMem h2, zero_mul]
    · rw [tr, tr, indicator_of_notMem h1, mul_zero]

lemma cv_tr (f g : ℝ → ℂ) {x : ℝ} (hx : x ≤ 1) : cv f g x = ∫ t, tr f (x - t) * tr g t := by
  rw [cv, ← integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (Eventually.of_forall (tr_pt f g hx))

lemma cv_integrable {f h : ℝ → ℂ} (hf : Continuous f) (hh : Bd h) {x : ℝ} (hx : x ≤ 1) :
    IntegrableOn (fun t => f (x - t) * h t) (Ioo 0 x) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  have h1 : IntegrableOn h (Ioo 0 x) := hh.integrableOn.mono_set (Ioo_subset_Ioo_right hx)
  refine Integrable.mono' (h1.norm.const_mul M)
    ((hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul h1.1) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (norm_nonneg _)

lemma cv_congr {f f' g g' : ℝ → ℂ} {x : ℝ} (hf : ∀ t ∈ Ioo 0 x, f t = f' t)
    (hg : ∀ t ∈ Ioo 0 x, g t = g' t) : cv f g x = cv f' g' x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht => by
    try dsimp only
    rw [hg t ht, hf (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]

lemma cv_sub {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Bd g) (hh : Bd h) {x : ℝ} (hx : x ≤ 1) :
    cv f (fun t => g t - h t) x = cv f g x - cv f h x := by
  rw [cv, cv, cv, ← integral_sub (cv_integrable hf hg hx) (cv_integrable hf hh hx)]
  congr 1; funext t; ring

lemma cv_smul (f g : ℝ → ℂ) (z : ℂ) (x : ℝ) : cv f (fun t => z * g t) x = z * cv f g x := by
  rw [cv, cv, ← integral_const_mul]; congr 1; funext t; ring

lemma cv_sub_left {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Bd h) {x : ℝ}
    (hx : x ≤ 1) : cv (fun t => f t - g t) h x = cv f h x - cv g h x := by
  rw [cv, cv, cv, ← integral_sub (cv_integrable hf hh hx) (cv_integrable hg hh hx)]
  congr 1; funext t; ring

lemma cv_smul_left (f g : ℝ → ℂ) (z : ℂ) (x : ℝ) : cv (fun t => z * f t) g x = z * cv f g x := by
  rw [cv, cv, ← integral_const_mul]; congr 1; funext t; ring

lemma cv_comm (f g : ℝ → ℂ) {x : ℝ} (hx : x ≤ 1) : cv f g x = cv g f x := by
  rw [cv_tr f g hx, cv_tr g f hx, ← integral_sub_left_eq_self _ volume x]
  congr 1; funext t; rw [sub_sub_cancel, mul_comm]

/-- Associativity of the convolution on `(0,1)`. -/
lemma cv_assoc {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Bd h) {x : ℝ}
    (hx : x ≤ 1) : cv f (cv g h) x = cv (cv f g) h x := by
  obtain ⟨M, hM⟩ := tr_bound hg
  have hF := tr_integrable (bd_of_continuousOn (hf.continuousOn (s := Icc 0 1)))
  have hG := tr_integrable (bd_of_continuousOn (hg.continuousOn (s := Icc 0 1)))
  have hH := tr_integrable hh
  have hFx : Integrable fun s => tr f (x - s) := hF.comp_sub_left x
  have hint : Integrable (Function.uncurry fun s t => tr f (x - s) * (tr g (s - t) * tr h t))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => tr f (x - p.1) * tr h p.2) (volume.prod volume) :=
      hFx.mul_prod hH
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => tr g (p.1 - p.2)) (volume.prod volume) :=
      hG.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    refine Integrable.mono' (h1.norm.const_mul M) ((h2.mul h1.1).congr ?_) ?_
    · refine Eventually.of_forall fun p => ?_
      simp only [Function.uncurry, Pi.mul_apply]; ring
    · refine Eventually.of_forall fun p => ?_
      try simp only [Function.uncurry]
      calc _ = ‖tr g (p.1 - p.2)‖ * ‖tr f (x - p.1) * tr h p.2‖ := by simp only [norm_mul]; ring
        _ ≤ _ := by gcongr; exact hM _
  have hl : cv f (cv g h) x = ∫ s, ∫ t, tr f (x - s) * (tr g (s - t) * tr h t) := by
    rw [cv, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    try dsimp only
    rw [integral_const_mul]
    by_cases hs : s ∈ Ioo (0 : ℝ) x
    · have h2 : x - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [indicator_of_mem hs, cv_tr g h (hs.2.le.trans hx)]
      conv_rhs => rw [tr, indicator_of_mem h2]
    · rw [indicator_of_notMem hs]
      by_cases h2 : x - s ∈ Ioo (0 : ℝ) 1
      · have h3 : s ≤ 0 := by
          by_contra h4; exact hs ⟨not_le.1 h4, by linarith [h2.1]⟩
        rw [← cv_tr g h (h3.trans zero_le_one), cv, Ioo_eq_empty (not_lt.2 h3)]; simp
      · conv_rhs => rw [tr, indicator_of_notMem h2, zero_mul]
  have hr : cv (cv f g) h x = ∫ t, ∫ s, tr f (x - s) * (tr g (s - t) * tr h t) := by
    rw [cv, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    try dsimp only
    have e : ∫ s, tr f (x - s) * (tr g (s - t) * tr h t) =
        (∫ s, tr f (x - t - s) * tr g s) * tr h t := by
      rw [← integral_sub_right_eq_self (fun s => tr f (x - t - s) * tr g s) t, ← integral_mul_const]
      congr 1; funext s; rw [show x - t - (s - t) = x - s by ring]; ring
    rw [e]
    by_cases ht : t ∈ Ioo (0 : ℝ) x
    · have h1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx⟩
      rw [indicator_of_mem ht, cv_tr f g (by linarith [ht.1])]
      conv_rhs => rw [tr, tr, tr, indicator_of_mem h1]
      rfl
    · rw [indicator_of_notMem ht]
      by_cases h1 : t ∈ Ioo (0 : ℝ) 1
      · have h3 : x - t ≤ 0 := by
          by_contra h4; exact ht ⟨h1.1, by linarith [not_le.1 h4]⟩
        rw [← cv_tr f g (h3.trans zero_le_one), cv, Ioo_eq_empty (not_lt.2 h3)]; simp
      · conv_rhs => rw [tr, tr, tr, indicator_of_notMem h1, mul_zero]
  rw [hl, hr, integral_integral_swap hint]

/-! ### The kernels -/

/-- `k(x) = x^{α-1} / Γ(α)`. -/
noncomputable def kK (α : ℝ) (x : ℝ) : ℂ := ((x ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)

/-- `x^{b-1} E_{α,b}(-λ x^α)`; `b = α` gives `e` and `b = 2` gives `w`. -/
noncomputable def PK (α : ℝ) (lam : ℂ) (b x : ℝ) : ℂ :=
  ((x ^ (b - 1) : ℝ) : ℂ) * ML α b (-lam * ((x ^ α : ℝ) : ℂ))

lemma eK_eq (α : ℝ) (lam : ℂ) : eK α lam = PK α lam α := rfl

lemma wK_eq (α : ℝ) (lam : ℂ) : wK α lam = PK α lam 2 := by
  funext x; rw [wK, PK, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]

variable {α : ℝ} (hα : 1 < α) (lam : ℂ)
include hα

lemma kK_continuous : Continuous (kK α) :=
  Complex.continuous_ofReal.comp
    ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).div_const _)

lemma PK_continuous {b : ℝ} (hb : 1 ≤ b) : Continuous (PK α lam b) :=
  (Complex.continuous_ofReal.comp
    (continuous_id.rpow_const fun _ => Or.inr (by linarith))).mul
    ((ML_continuous hα hb).comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.rpow_const fun _ => Or.inr (by linarith)))))

lemma eK_continuous : Continuous (eK α lam) := PK_continuous hα lam hα.le

lemma wK_continuous : Continuous (wK α lam) := by
  rw [wK_eq]; exact PK_continuous hα lam (by norm_num)

/-- `k * [x^{b-1} E_{α,b}(-λx^α)] = x^{α+b-1} E_{α,α+b}(-λx^α)`, termwise. -/
lemma cv_kK_PK {b : ℝ} (hb : 1 ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    cv (kK α) (PK α lam b) x = PK α lam (α + b) x := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hxa : 0 ≤ x ^ α := Real.rpow_nonneg hx _
  -- the real integrand of the `j`-th term
  set R : ℕ → ℝ → ℝ := fun j t =>
    (x - t) ^ (α - 1) * t ^ (α * j + b - 1) / (Real.Gamma α * Real.Gamma (α * j + b)) with hR
  have hRc : ∀ j, Continuous (R j) := fun j =>
    ((((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith)).mul
      (continuous_id.rpow_const fun _ => Or.inr (by
        have : (0 : ℝ) ≤ α * j := by positivity
        linarith)))).div_const _
  have hRi : ∀ j, IntegrableOn (R j) (Ioo 0 x) := fun j =>
    ((hRc j).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hRv : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) x, R j t =
      x ^ (α + b - 1) * ((x ^ α) ^ j / Real.Gamma (α * j + (α + b))) := fun j => by
    have hGj := gam_pos hα hb j
    have hbj : 0 < α * j + b := by positivity
    simp only [hR]
    rw [integral_div, beta_integral hα hbj hx]
    have e1 : x ^ (α + (α * j + b) - 1) = x ^ (α + b - 1) * (x ^ α) ^ j := by
      rcases hx.eq_or_lt with rfl | hx0
      · rw [Real.zero_rpow (by nlinarith), Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_add hx0]; congr 1; ring
    rw [e1, show α + (α * j + b) = α * j + (α + b) by ring]
    field_simp
  have hF : ∀ j, IntegrableOn (fun t => (-lam) ^ j * (R j t : ℂ)) (Ioo 0 x) := fun j =>
    (hRi j).ofReal.const_mul _
  have hsum : Summable fun j => ∫ t in Ioo (0 : ℝ) x, ‖(-lam) ^ j * (R j t : ℂ)‖ := by
    have h := (ml_summable_real hα (by linarith : 1 ≤ α + b)
      (mul_nonneg (norm_nonneg lam) hxa)).mul_left (x ^ (α + b - 1))
    refine h.congr fun j => ?_
    have e : ∀ t ∈ Ioo (0 : ℝ) x, ‖(-lam) ^ j * (R j t : ℂ)‖ = ‖lam‖ ^ j * R j t := fun t ht => by
      have : 0 ≤ R j t := by
        have h1 := gam_pos hα hb j
        have h2 : 0 ≤ x - t := by linarith [ht.2]
        have h3 := ht.1.le
        simp only [hR]; positivity
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg this]
    rw [setIntegral_congr_fun measurableSet_Ioo e, integral_const_mul, hRv, mul_pow]
    ring
  have h := hasSum_integral_of_summable_integral_norm hF hsum
  have e1 : ∫ t in Ioo (0 : ℝ) x, ∑' j, (-lam) ^ j * (R j t : ℂ) = cv (kK α) (PK α lam b) x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    try dsimp only
    rw [kK, PK, ML, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have e2 : t ^ (α * j + b - 1) = t ^ (b - 1) * (t ^ α) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1; ring
    simp only [hR]
    rw [e2, mul_pow]; push_cast; field_simp
  have e2 : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) x, (-lam) ^ j * (R j t : ℂ) =
      ((x ^ (α + b - 1) : ℝ) : ℂ) *
        ((-lam * ((x ^ α : ℝ) : ℂ)) ^ j / ((Real.Gamma (α * j + (α + b)) : ℝ) : ℂ)) := fun j => by
    rw [integral_const_mul, integral_complex_ofReal, hRv, mul_pow]; push_cast; ring
  rw [e1] at h
  simp_rw [e2] at h
  exact h.unique ((ml_hasSum hα (by linarith) _).mul_left _)

/-- `E_{α,b}(z) = 1/Γ(b) + z E_{α,α+b}(z)`. -/
lemma ML_rec {b : ℝ} (hb : 1 ≤ b) (z : ℂ) :
    ML α b z = 1 / (Real.Gamma b : ℂ) + z * ML α (α + b) z := by
  rw [ML, (ml_summable hα hb z).of_norm.tsum_eq_zero_add, ML, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun j => ?_
    rw [show α * ((j + 1 : ℕ) : ℝ) + b = α * j + (α + b) by push_cast; ring, pow_succ]; ring

/-- `x^{b-1}E_{α,b}(-λx^α) = x^{b-1}/Γ(b) - λ k * [x^{b-1}E_{α,b}(-λx^α)]`. -/
lemma PK_resolvent {b : ℝ} (hb : 1 ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    PK α lam b x = ((x ^ (b - 1) / Real.Gamma b : ℝ) : ℂ) - lam * cv (kK α) (PK α lam b) x := by
  rw [cv_kK_PK hα lam hb hx, PK, PK, ML_rec hα hb]
  have e : x ^ (α + b - 1) = x ^ (b - 1) * x ^ α := by
    rcases hx.eq_or_lt with rfl | hx0
    · rw [Real.zero_rpow (by linarith : α + b - 1 ≠ 0), Real.zero_rpow (by linarith : α ≠ 0),
        mul_zero]
    · rw [← Real.rpow_add hx0]; congr 1; ring
  rw [e]; push_cast; ring

/-- `e = k - λ k * e` (paper, proof of Lemma 1.1). -/
theorem eK_resolvent {x : ℝ} (hx : 0 ≤ x) :
    eK α lam x = kK α x - lam * cv (kK α) (eK α lam) x := PK_resolvent hα lam hα.le hx

/-- `w = x - λ k * w`. -/
theorem wK_resolvent {x : ℝ} (hx : 0 ≤ x) :
    wK α lam x = (x : ℂ) - lam * cv (kK α) (wK α lam) x := by
  have h := PK_resolvent hα lam (b := 2) (by norm_num) hx
  rw [← wK_eq, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, Real.Gamma_two, div_one] at h
  exact h

/-- `λ (e * h) = k * h - ... `: `(k - e) * h = λ (k * e) * h`. -/
lemma cv_eK_split {h : ℝ → ℂ} (hh : Bd h) {x : ℝ} (hx : x ≤ 1) :
    lam * cv (cv (kK α) (eK α lam)) h x = cv (kK α) h x - cv (eK α lam) h x := by
  rw [← cv_sub_left (kK_continuous hα) (eK_continuous hα lam) hh hx, ← cv_smul_left]
  refine cv_congr (fun t ht => ?_) fun _ _ => rfl
  rw [eK_resolvent hα lam ht.1.le]; ring

/-- `w = x - λ e * x` (paper, proof of Lemma 1.1). -/
theorem wK_eq_sub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    wK α lam x = (x : ℂ) - lam * cv (eK α lam) (fun t => (t : ℂ)) x := by
  have hk := kK_continuous hα
  have he := eK_continuous hα lam
  have hw := wK_continuous hα lam
  have bw : Bd (wK α lam) := bd_of_continuousOn hw.continuousOn
  have bi : Bd fun t : ℝ => (t : ℂ) := bd_of_continuousOn Complex.continuous_ofReal.continuousOn
  have h1 : cv (eK α lam) (wK α lam) x = cv (eK α lam) (fun t => (t : ℂ)) x -
      cv (eK α lam) (fun t => (t : ℂ) - wK α lam t) x := by
    rw [cv_sub he bi bw hx.2]; ring
  have h2 : cv (eK α lam) (fun t => (t : ℂ) - wK α lam t) x =
      lam * cv (cv (kK α) (eK α lam)) (wK α lam) x := by
    rw [← cv_congr (f := cv (eK α lam) (kK α)) (g := wK α lam)
      (fun t ht => cv_comm _ _ (ht.2.le.trans hx.2)) (fun _ _ => rfl),
      ← cv_assoc he hk bw hx.2, ← cv_smul]
    refine cv_congr (fun _ _ => rfl) fun t ht => ?_
    rw [wK_resolvent hα lam ht.1.le]; ring
  rw [h2, cv_eK_split hα lam bw hx.2] at h1
  have h3 := wK_resolvent hα lam hx.1
  linear_combination h3 - lam * h1

omit hα in
lemma volterra_eq_cv (q : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :
    ((1 / Real.Gamma α : ℝ) : ℂ) * ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam u x t =
      cv (kK α) (fun t => (q t : ℂ) * u t - lam * u t) x := by
  rw [cv, ← integral_const_mul]
  congr 1; funext t; rw [volterraIntegrand, kK]; push_cast; ring

/-- **Lemma 1.1, the equivalence.**  A function is a solution of (0.1) exactly when it is a
continuous solution of `u = w + e * (qu)`. -/
theorem lemma_1_1_equiv {q : ℝ → ℝ} (hq : IsPotential q) (u : ℝ → ℂ) :
    IsSolution α q lam u ↔ ContinuousOn u (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, u x = wK α lam x + cv (eK α lam) (fun t => (q t : ℂ) * u t) x := by
  have hk := kK_continuous hα
  have he := eK_continuous hα lam
  have hw := wK_continuous hα lam
  refine and_congr_right fun hu => ?_
  have bw : Bd (wK α lam) := bd_of_continuousOn hw.continuousOn
  have bi : Bd fun t : ℝ => (t : ℂ) := bd_of_continuousOn Complex.continuous_ofReal.continuousOn
  have bu : Bd u := bd_of_continuousOn hu
  have bqu := bd_mul hq hu
  have bh : Bd fun t => (q t : ℂ) * u t - lam * u t := bqu.sub (bu.smul lam)
  have com : ∀ {h : ℝ → ℂ} {x : ℝ}, x ≤ 1 →
      cv (cv (eK α lam) (kK α)) h x = cv (cv (kK α) (eK α lam)) h x := fun hx =>
    cv_congr (fun t ht => cv_comm _ _ (ht.2.le.trans hx)) fun _ _ => rfl
  simp_rw [volterra_eq_cv]
  constructor
  · intro H x hx
    -- apply `h ↦ h - λ e * h`
    have h1 : cv (eK α lam) (fun t => u t - (t : ℂ)) x =
        cv (cv (kK α) (eK α lam)) (fun t => (q t : ℂ) * u t - lam * u t) x := by
      rw [← com hx.2, ← cv_assoc he hk bh hx.2]
      refine cv_congr (fun _ _ => rfl) fun t ht => ?_
      rw [H t ⟨ht.1.le, ht.2.le.trans hx.2⟩]; ring
    have h2 := cv_eK_split hα lam bh hx.2
    rw [← h1, cv_sub he bu bi hx.2, cv_sub he bqu (bu.smul lam) hx.2, cv_smul] at h2
    have h3 := H x hx
    have h4 := wK_eq_sub hα lam hx
    linear_combination h3 - h4 - h2
  · intro H x hx
    -- apply `h ↦ h + λ k * h`
    have h1 : cv (kK α) (fun t => u t - wK α lam t) x =
        cv (cv (kK α) (eK α lam)) (fun t => (q t : ℂ) * u t) x := by
      rw [← cv_assoc hk he bqu hx.2]
      refine cv_congr (fun _ _ => rfl) fun t ht => ?_
      rw [H t ⟨ht.1.le, ht.2.le.trans hx.2⟩]; ring
    have h2 := cv_eK_split hα lam bqu hx.2
    rw [← h1, cv_sub hk bu bw hx.2] at h2
    rw [cv_sub hk bqu (bu.smul lam) hx.2, cv_smul]
    have h3 := H x hx
    have h4 := wK_resolvent hα lam hx.1
    linear_combination h3 + h4 + h2

/-- **Lemma 1.1, existence and uniqueness**, for both equations. -/
theorem lemma_1_1_unique (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q) :
    ∃ u : ℝ → ℂ, IsSolution α q lam u ∧
      ∀ v : ℝ → ℂ, ContinuousOn v (Icc 0 1) →
        (∀ x ∈ Icc (0 : ℝ) 1, v x = wK α lam x + cv (eK α lam) (fun t => (q t : ℂ) * v t) x) →
        EqOn v u (Icc 0 1) := by
  obtain ⟨⟨u, hu⟩, huniq⟩ := theorem_A α hα hα₂ q hq lam
  exact ⟨u, hu, fun v hv hv' => huniq v u ((lemma_1_1_equiv hα lam hq v).2 ⟨hv, hv'⟩) hu⟩

end AIM397.Kernels
