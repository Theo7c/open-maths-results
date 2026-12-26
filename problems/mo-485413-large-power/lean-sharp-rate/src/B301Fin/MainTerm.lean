/- F4, "inserting C5", part 2 (section 4 of C-SUFFICES-F3-F4-20261226.md, last row of TARGET.md section 5):
`4 d E[κ Ã²; B] - (4/3) E κ → 0`, with `B` the event `‖W‖ ≤ 36` and `d = m + 2`. No open hypotheses.
Form fixed in B301Sharp/MAIN-TERM-FORM.md. Inputs: `A_two` (C5), `varTilde_tendsto_density` (C6),
`norm_tail` (C1), `kap_le_one` (B3). -/
import B301Fin.MainAvg
import B301Sharp.ATwo
import B301Sharp.VarOne

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace B301Fin

open B301Sharp

variable {m : ℕ}

/-! ### The average of `Ã²` over the eigenvectors -/

noncomputable def meanA (b : Fin (m + 1) → ℝ) : ℝ := ∫ O, Ab b O ^ 2 ∂haarO (m + 1 + 1)

lemma continuous_Ab (b : Fin (m + 1) → ℝ) : Continuous fun O : OGrp (m + 1 + 1) => Ab b O := by
  simp only [Ab_formula]
  exact (((continuous_Rmat (Nat.succ_pos _) (lamT b) 0 1).sub
    (continuous_Rmat (Nat.succ_pos _) (lamT b) 1 0)).div_const 2).abs

lemma meanA_nonneg (b : Fin (m + 1) → ℝ) : 0 ≤ meanA b := integral_nonneg fun _ => sq_nonneg _

lemma lint_A (b : Fin (m + 1) → ℝ) :
    ∫⁻ O, ENNReal.ofReal (Ab b O ^ 2) ∂haarO (m + 1 + 1) = ENNReal.ofReal (meanA b) :=
  (ofReal_integral_eq_lintegral_ofReal (int_cont ((continuous_Ab b).pow 2))
    (ae_of_all _ fun O => sq_nonneg (Ab b O))).symm

lemma measurable_Ab_swap (m : ℕ) :
    Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) => Ab q.2 q.1 := by
  have g : Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) =>
      ((q.2, q.1) : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1)) := measurable_snd.prodMk measurable_fst
  have h : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Ab q.1 q.2 := measurable_Ab
  have e := h.comp g
  simp only [Function.comp_def] at e
  exact e

set_option maxHeartbeats 1000000 in
/-- The main term with the average over the eigenvectors inside. -/
lemma mainI_eq (m : ℕ) :
    mainI m = kE fun b : Fin (m + 1) → ℝ => ENNReal.ofReal (meanA b) * iB b := by
  let f : OGrp (m + 1 + 1) → (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun O b =>
    kw b * (ENNReal.ofReal (Ab b O ^ 2) * iB b)
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) => Ab q.2 q.1 :=
      measurable_Ab_swap m
    have h2 : Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) => kw q.2 :=
      measurable_kw.comp measurable_snd
    have h3 : Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) => iB q.2 :=
      measurable_iB.comp measurable_snd
    have h4 : Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) =>
        ENNReal.ofReal (Ab q.2 q.1 ^ 2) := (h1.pow_const 2).ennreal_ofReal
    have h5 : Measurable fun q : OGrp (m + 1 + 1) × (Fin (m + 1) → ℝ) =>
        kw q.2 * (ENNReal.ofReal (Ab q.2 q.1 ^ 2) * iB q.2) := h2.mul (h4.mul h3)
    exact h5
  have h1 : ∫⁻ O, (∫⁻ b in ordPos (m + 1), f O b) ∂haarO (m + 1 + 1) =
      ∫⁻ b in ordPos (m + 1), (∫⁻ O, f O b ∂haarO (m + 1 + 1)) :=
    lintegral_lintegral_swap hf.aemeasurable
  have h2 : ∀ b : Fin (m + 1) → ℝ, ∫⁻ O, f O b ∂haarO (m + 1 + 1) =
      kw b * (ENNReal.ofReal (meanA b) * iB b) := by
    intro b
    have hm : Measurable fun O : OGrp (m + 1 + 1) => ENNReal.ofReal (Ab b O ^ 2) :=
      ENNReal.measurable_ofReal.comp ((continuous_Ab b).pow 2).measurable
    have e1 : ∀ O, f O b = kw b * iB b * ENNReal.ofReal (Ab b O ^ 2) := fun O => by
      change kw b * (ENNReal.ofReal (Ab b O ^ 2) * iB b) = _
      ring
    rw [lintegral_congr e1, lintegral_const_mul _ hm, lint_A]
    ring
  have h3 : mainI m = wishC (m + 1 + 1) (m + 1 + 1) *
      ∫⁻ O, (∫⁻ b in ordPos (m + 1), f O b) ∂haarO (m + 1 + 1) := rfl
  rw [h3, h1, lintegral_congr h2]
  rfl

/-! ### The estimate for fixed `b` -/

/-- The free parameter of `A_two`. -/
noncomputable def eta (m : ℕ) : ℝ := (√((m + 1 + 1 : ℕ) : ℝ))⁻¹

lemma eta_pos (m : ℕ) : 0 < eta m := inv_pos.2 (Real.sqrt_pos.2 (dpos m))

lemma eta_le (m : ℕ) : eta m ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.succ_pos (m + 1))))

/-- The error of `A_two` with `w = 36`. -/
noncomputable def errC (m : ℕ) : ℝ :=
  3000 * (eta m + 1 / (eta m * ((m + 1 + 1 : ℕ) : ℝ))) * 36 ^ 2

lemma errC_eq (m : ℕ) : errC m = 7776000 * eta m := by
  have h1 : eta m * (eta m * ((m + 1 + 1 : ℕ) : ℝ)) = 1 := by
    unfold eta
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (dpos m).le, inv_mul_cancel₀ (dpos m).ne']
  have h2 : 1 / (eta m * ((m + 1 + 1 : ℕ) : ℝ)) = eta m := by
    rw [div_eq_iff (mul_pos (eta_pos m) (dpos m)).ne']
    exact h1.symm
  unfold errC
  rw [h2]
  ring

lemma point_A (hm : 2 ≤ m) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (hB : b ∈ BS m) :
    |((m + 1 + 1 : ℕ) : ℝ) * meanA b - varL (lTil b) / 3| ≤ errC m := by
  have h01 : (0 : Fin (m + 1 + 1)) ≠ 1 := (Fin.succ_ne_zero (0 : Fin (m + 1))).symm
  have h := A_two (d := m + 1 + 1) (by omega) (l := lamT b) (w := 36)
    (fun k => (lamT_pos hb k).le) (lamT_le hB) h01 ((lamT_zero b).trans (lamT_one b).symm)
    (eta_pos m) (eta_le m)
  have hM : meanA b = ∫ O : OGrp (m + 1 + 1),
      Apart (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ
        ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ * Matrix.diagonal (lamT b) *
          ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ) 0 1 ^ 2 ∂haarO (m + 1 + 1) :=
    integral_congr_ae (ae_of_all _ fun O => Ab_sq b O)
  rw [hM]
  exact h

lemma varErr_mem {b : Fin (m + 1) → ℝ} (hB : b ∈ BS m) :
    varErr b = ENNReal.ofReal |varL (lTil b) - 1| := by
  unfold varErr
  exact Set.indicator_of_mem hB _

lemma iB_mem {b : Fin (m + 1) → ℝ} (hB : b ∈ BS m) : iB b = 1 := Set.indicator_of_mem hB _

lemma iB_notMem {b : Fin (m + 1) → ℝ} (hB : b ∉ BS m) : iB b = 0 := Set.indicator_of_notMem hB _

lemma iC_notMem {b : Fin (m + 1) → ℝ} (hB : b ∉ BS m) : iC b = 1 :=
  Set.indicator_of_mem (s := (BS m)ᶜ) hB _

/-- `4 d Ã²`, averaged over the eigenvectors, is at most `4/3` up to the two errors. -/
lemma point_le (hm : 2 ≤ m) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) :
    ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * (ENNReal.ofReal (meanA b) * iB b) ≤
      ENNReal.ofReal (4 / 3) * 1 +
        (ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b) := by
  by_cases hB : b ∈ BS m
  · have h := abs_le.1 (point_A hm hb hB)
    have hv := abs_le.1 (le_refl |varL (lTil b) - 1|)
    have he : 0 ≤ errC m := (abs_nonneg _).trans (point_A hm hb hB)
    have hd : 0 ≤ 4 * ((m + 1 + 1 : ℕ) : ℝ) := mul_nonneg (by norm_num) (dpos m).le
    have hq : (0 : ℝ) ≤ 4 / 3 := by norm_num
    have hav := abs_nonneg (varL (lTil b) - 1)
    have he4 : 0 ≤ 4 * errC m := mul_nonneg (by norm_num) he
    rw [iB_mem hB, varErr_mem hB, mul_one, mul_one, mul_one, ← ENNReal.ofReal_mul hd,
      ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add he4 (mul_nonneg hq hav),
      ← ENNReal.ofReal_add hq (add_nonneg he4 (mul_nonneg hq hav))]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [h.2, hv.2, mul_assoc (4 : ℝ) ((m + 1 + 1 : ℕ) : ℝ) (meanA b)]
  · rw [iB_notMem hB, mul_zero, mul_zero]
    exact bot_le

/-- The reverse inequality; outside `B` it costs `4/3`. -/
lemma point_ge (hm : 2 ≤ m) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) :
    ENNReal.ofReal (4 / 3) * 1 ≤
      ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * (ENNReal.ofReal (meanA b) * iB b) +
        ((ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b) +
          ENNReal.ofReal (4 / 3) * iC b) := by
  by_cases hB : b ∈ BS m
  · have h := abs_le.1 (point_A hm hb hB)
    have hv := abs_le.1 (le_refl |varL (lTil b) - 1|)
    have he : 0 ≤ errC m := (abs_nonneg _).trans (point_A hm hb hB)
    have hd : 0 ≤ 4 * ((m + 1 + 1 : ℕ) : ℝ) := mul_nonneg (by norm_num) (dpos m).le
    have hq : (0 : ℝ) ≤ 4 / 3 := by norm_num
    have hav := abs_nonneg (varL (lTil b) - 1)
    have he4 : 0 ≤ 4 * errC m := mul_nonneg (by norm_num) he
    have h1 : ENNReal.ofReal (4 / 3) * 1 ≤
        ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * (ENNReal.ofReal (meanA b) * iB b) +
          (ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b) := by
      rw [iB_mem hB, varErr_mem hB, mul_one, mul_one, mul_one, ← ENNReal.ofReal_mul hd,
        ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add he4 (mul_nonneg hq hav),
        ← ENNReal.ofReal_add (mul_nonneg hd (meanA_nonneg b))
          (add_nonneg he4 (mul_nonneg hq hav))]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [h.1, hv.1, mul_assoc (4 : ℝ) ((m + 1 + 1 : ℕ) : ℝ) (meanA b)]
    exact h1.trans (add_le_add le_rfl le_self_add)
  · rw [iC_notMem hB]
    exact le_add_self.trans le_add_self

/-! ### The estimate for fixed `d` -/

/-- The total error. -/
noncomputable def errS (m : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (4 * errC m) +
    ENNReal.ofReal (4 / 3) * pE (varErr : (Fin (m + 1) → ℝ) → ℝ≥0∞)) +
    ENNReal.ofReal (4 / 3) * ENNReal.ofReal (Real.exp (-((m + 1 + 1 : ℕ) : ℝ) / 4))

lemma kE_err (m : ℕ) : kE (fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b) ≤
    ENNReal.ofReal (4 * errC m) +
      ENNReal.ofReal (4 / 3) * pE (varErr : (Fin (m + 1) → ℝ) → ℝ≥0∞) := by
  rw [kE_add (fun _ : Fin (m + 1) → ℝ => ENNReal.ofReal (4 * errC m) * 1)
      (measurable_varErr.const_mul (ENNReal.ofReal (4 / 3))),
    kE_mul ENNReal.ofReal_ne_top (fun _ : Fin (m + 1) → ℝ => 1),
    kE_mul ENNReal.ofReal_ne_top varErr, ← kapM_eq_kE]
  exact add_le_add ((mul_le_mul' le_rfl (kapM_le_one m)).trans (mul_one _).le)
    (mul_le_mul' le_rfl (kE_le measurable_varErr))

lemma main_le (hm : 2 ≤ m) : ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * mainI m ≤
    ENNReal.ofReal (4 / 3) * B301Lim.kapM m + errS m := by
  have hE : Measurable fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b :=
    measurable_const.add (measurable_varErr.const_mul (ENNReal.ofReal (4 / 3)))
  rw [mainI_eq, ← kE_mul ENNReal.ofReal_ne_top]
  refine (kE_mono fun b hb => point_le hm hb).trans ?_
  rw [kE_add (fun _ : Fin (m + 1) → ℝ => ENNReal.ofReal (4 / 3) * 1) hE,
    kE_mul ENNReal.ofReal_ne_top (fun _ : Fin (m + 1) → ℝ => 1), ← kapM_eq_kE]
  exact add_le_add le_rfl ((kE_err m).trans le_self_add)

lemma main_ge (hm : 2 ≤ m) : ENNReal.ofReal (4 / 3) * B301Lim.kapM m ≤
    ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * mainI m + errS m := by
  have hE : Measurable fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b :=
    measurable_const.add (measurable_varErr.const_mul (ENNReal.ofReal (4 / 3)))
  have hC : Measurable fun b : Fin (m + 1) → ℝ => ENNReal.ofReal (4 / 3) * iC b :=
    measurable_iC.const_mul (ENNReal.ofReal (4 / 3))
  have hS : Measurable fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b +
        ENNReal.ofReal (4 / 3) * iC b := hE.add hC
  rw [kapM_eq_kE, ← kE_mul ENNReal.ofReal_ne_top]
  refine (kE_mono fun b hb => point_ge hm hb).trans ?_
  rw [kE_add (fun b : Fin (m + 1) → ℝ => ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) *
      (ENNReal.ofReal (meanA b) * iB b)) hS,
    kE_mul ENNReal.ofReal_ne_top (fun b : Fin (m + 1) → ℝ => ENNReal.ofReal (meanA b) * iB b),
    ← mainI_eq, kE_add (fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 * errC m) * 1 + ENNReal.ofReal (4 / 3) * varErr b) hC,
    kE_mul ENNReal.ofReal_ne_top iC]
  exact add_le_add le_rfl (add_le_add (kE_err m)
    (mul_le_mul' le_rfl ((kE_le measurable_iC).trans (pE_iC m))))

/-! ### The limit -/

lemma tendsto_dim : Tendsto (fun m : ℕ => ((m + 1 + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

lemma tendsto_errS : Tendsto errS atTop (𝓝 0) := by
  have h1 : Tendsto eta atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_dim)
  have h2 : Tendsto (fun m => 4 * errC m) atTop (𝓝 0) := by
    have h := h1.const_mul (4 * 7776000 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    rw [errC_eq, mul_assoc]
  have h3 := ENNReal.tendsto_ofReal h2
  have h4 : Tendsto (fun m : ℕ => ENNReal.ofReal (4 / 3) *
      pE (varErr : (Fin (m + 1) → ℝ) → ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal (4 / 3) * 0)) :=
    ENNReal.Tendsto.const_mul varTilde_tendsto_density (Or.inr ENNReal.ofReal_ne_top)
  have h5 : Tendsto (fun m : ℕ => Real.exp (-((m + 1 + 1 : ℕ) : ℝ) / 4)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_dim.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    refine h.congr fun m => ?_
    exact congrArg Real.exp (neg_div _ _).symm
  have h6 : Tendsto (fun m : ℕ => ENNReal.ofReal (4 / 3) *
      ENNReal.ofReal (Real.exp (-((m + 1 + 1 : ℕ) : ℝ) / 4))) atTop
        (𝓝 (ENNReal.ofReal (4 / 3) * ENNReal.ofReal 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h5) (Or.inr ENNReal.ofReal_ne_top)
  have h7 := (h3.add h4).add h6
  rw [ENNReal.ofReal_zero, mul_zero, add_zero, add_zero] at h7
  exact h7

lemma toReal_squeeze {T Q S : ℕ → ℝ≥0∞} (hQ : ∀ m, Q m ≠ ∞) (hS : Tendsto S atTop (𝓝 0))
    (h1 : ∀ᶠ m in atTop, T m ≤ Q m + S m) (h2 : ∀ᶠ m in atTop, Q m ≤ T m + S m) :
    Tendsto (fun m => (T m).toReal - (Q m).toReal) atTop (𝓝 0) := by
  have h3 : Tendsto (fun m => (S m).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
    rw [ENNReal.toReal_zero] at h
    exact h
  have h4 : ∀ᶠ m in atTop, S m < 1 := hS.eventually_lt_const zero_lt_one
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [h1, h2, h4] with m a1 a2 a3
  have s : S m ≠ ∞ := (a3.trans ENNReal.one_lt_top).ne
  have q : Q m + S m ≠ ∞ := ENNReal.add_ne_top.2 ⟨hQ m, s⟩
  have t : T m ≠ ∞ := ne_top_of_le_ne_top q a1
  have b1 := ENNReal.toReal_mono q a1
  have b2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, s⟩) a2
  rw [ENNReal.toReal_add (hQ m) s] at b1
  rw [ENNReal.toReal_add t s] at b2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Inserting C5.** `4 d E[κ Ã²; ‖W‖ ≤ 36] - (4/3) E κ → 0`, with `d = m + 2`. -/
theorem main_term : Tendsto (fun m : ℕ =>
    4 * ((m + 2 : ℕ) : ℝ) * (B301Sharp.mainI m).toReal - 4 / 3 * (B301Lim.kapM m).toReal)
    atTop (𝓝 0) := by
  have hQ : ∀ m, ENNReal.ofReal (4 / 3) * B301Lim.kapM m ≠ ∞ := fun m =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (kapM_le_one m))
  have h := toReal_squeeze (T := fun m : ℕ =>
      ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * mainI m) hQ tendsto_errS
    ((eventually_ge_atTop 2).mono fun m hm => main_le hm)
    ((eventually_ge_atTop 2).mono fun m hm => main_ge hm)
  refine h.congr fun m => ?_
  have hd4 : 0 ≤ 4 * ((m + 1 + 1 : ℕ) : ℝ) := mul_nonneg (by norm_num) (dpos m).le
  have hq : (0 : ℝ) ≤ 4 / 3 := by norm_num
  have e1 : (ENNReal.ofReal (4 * ((m + 1 + 1 : ℕ) : ℝ)) * mainI m).toReal =
      4 * ((m + 1 + 1 : ℕ) : ℝ) * (mainI m).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd4]
  have e2 : (ENNReal.ofReal (4 / 3) * B301Lim.kapM m).toReal =
      4 / 3 * (B301Lim.kapM m).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]
  exact congrArg₂ (fun x y : ℝ => x - y) e1 e2

/-- The same, indexed by the dimension `d`, as in `MainLower` and `MainUpper`. -/
theorem main_term_dim : Tendsto (fun d : ℕ =>
    4 * (d : ℝ) * (B301Sharp.mainI (d - 2)).toReal - 4 / 3 * (B301Lim.kapM (d - 2)).toReal)
    atTop (𝓝 0) := by
  refine (main_term.comp (tendsto_sub_atTop_nat 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have h : ((d - 2 + 2 : ℕ) : ℝ) = d := by rw [Nat.sub_add_cancel hd]
  exact congrArg (fun x : ℝ => 4 * x * (B301Sharp.mainI (d - 2)).toReal -
    4 / 3 * (B301Lim.kapM (d - 2)).toReal) h

end B301Fin

#print axioms B301Fin.main_term
#print axioms B301Fin.main_term_dim
