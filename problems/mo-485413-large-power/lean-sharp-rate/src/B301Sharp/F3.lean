/- Bridge F3: `1 - P(Good_d) ≤ C / d` for every `d ≥ 1`, with an absolute constant `C`.
Section 3 of C-SUFFICES-F3-F4-20261226.md with the corrections of
C-SUFFICES-CORRECTIONS-20261226.md (the trivial bound covers `d ≤ 3`; the threshold in the gap
inequality is `8 |X₀|`, which is nonnegative everywhere). -/
import B301Sharp.Model
import B301Sharp.Tilde
import B301Sharp.SumMoments

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_485413_large_power

namespace B301Sharp

/-! ### Real inequalities -/

lemma pow_four_exp {S : ℝ} (hS : 0 ≤ S) : (2 + S) ^ 4 ≤ 205 * Real.exp (S / 2) := by
  have h1 : (2 + S) / 8 ≤ Real.exp ((2 + S) / 8 - 1) := by
    have h := Real.add_one_le_exp ((2 + S) / 8 - 1)
    linarith
  have h2 : ((2 + S) / 8) ^ 4 ≤ Real.exp ((2 + S) / 8 - 1) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h3 : Real.exp ((2 + S) / 8 - 1) ^ 4 = Real.exp (S / 2 - 3) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : Real.exp (S / 2) = Real.exp (S / 2 - 3) * Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h5 : (20 : ℝ) ≤ Real.exp 1 ^ 3 := by
    have h6 : (2.7182 : ℝ) ≤ Real.exp 1 := by
      have h7 := Real.exp_one_gt_d9
      linarith
    have h8 : (2.7182 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h6 3
    have h9 : (20 : ℝ) ≤ 2.7182 ^ 3 := by norm_num
    linarith
  have h6 : (2 + S) ^ 4 = 4096 * ((2 + S) / 8) ^ 4 := by ring
  have h7 : 0 < Real.exp (S / 2 - 3) := Real.exp_pos _
  rw [h3] at h2
  have h8 : Real.exp (S / 2 - 3) * 20 ≤ Real.exp (S / 2) := by
    rw [h4]
    exact mul_le_mul_of_nonneg_left h5 h7.le
  rw [h6]
  linarith

lemma four_combine {y t D : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) (hD : 4 ≤ D) (h : t * D ≤ 72 * y) :
    8 * (451251 * y ^ 4 * 36 ^ 4 / D ^ 2 + t ^ 4) ≤ 8 * 36 ^ 4 * 451252 * y ^ 4 / D ^ 2 := by
  have hD0 : 0 < D := by linarith
  have h1 : (t * D) ^ 4 ≤ (72 * y) ^ 4 := pow_le_pow_left₀ (mul_nonneg ht hD0.le) h 4
  have h2 : (16 : ℝ) ≤ D ^ 2 := by nlinarith
  have h3 : 0 ≤ t ^ 4 * D ^ 2 := by positivity
  have h4 : t ^ 4 * D ^ 2 * 16 ≤ t ^ 4 * D ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left h2 h3
  have h5 : t ^ 4 * D ^ 2 ≤ 36 ^ 4 * y ^ 4 := by
    have e1 : (t * D) ^ 4 = t ^ 4 * D ^ 2 * D ^ 2 := by ring
    have e2 : (72 * y) ^ 4 = 16 * (36 ^ 4 * y ^ 4) := by ring
    rw [e1, e2] at h1
    linarith
  have h6 : t ^ 4 ≤ 36 ^ 4 * y ^ 4 / D ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact h5
  have h7 : 8 * 36 ^ 4 * 451252 * y ^ 4 / D ^ 2 =
      8 * (451251 * y ^ 4 * 36 ^ 4 / D ^ 2 + 36 ^ 4 * y ^ 4 / D ^ 2) := by ring
  rw [h7]
  linarith

variable {m : ℕ}

/-! ### The fourth moment of `X₀` on the norm event -/

lemma sum_lamT {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1)) :
    ∑ k, b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / lamT b k = 2 + sumR b := by
  have hD := (dpos (m + 1)).ne'
  have h0 : b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / lamT b 0 = 1 := by
    rw [lamT_zero]
    exact div_self (div_pos (hb.2 0) (dpos (m + 1))).ne'
  have h1 : b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / lamT b (Fin.succ 0) = 1 := by
    rw [lamT_succ]
    exact div_self (div_pos (hb.2 0) (dpos (m + 1))).ne'
  have h2 : ∀ j : Fin (m + 1), b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / lamT b j.succ.succ =
      b 0 / b j.succ := by
    intro j
    rw [lamT_succ]
    exact div_div_div_cancel_right₀ hD _ _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0, h1, Finset.sum_congr rfl fun j _ => h2 j]
  unfold sumR
  ring

/-- `8 · 36⁴ · 451252 · 205`. -/
noncomputable def cX : ℝ := 8 * 36 ^ 4 * 451252 * 205

lemma cX_pos : 0 < cX := by
  unfold cX
  norm_num

/-- `ℓ₂ d ≤ 72 S` on the norm event. -/
lemma second_BS (hm : 1 ≤ m) {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1))
    (hB : b ∈ BS (m + 1)) : b 0 ≤ 72 * sumR b := by
  have h1 := second_le hb (w := 36 * ((m + 1 + 1 + 1 : ℕ) : ℝ)) fun j => hB j.succ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS := sumR_nonneg hb
  push_cast at h1
  have h2 : sumR b * (36 * ((m : ℝ) + 1 + 1 + 1)) ≤ sumR b * (72 * ((m : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hS
  have h3 : ((m : ℝ) + 1) * b 0 ≤ ((m : ℝ) + 1) * (72 * sumR b) := by linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

lemma X_four_fix (hm : 1 ≤ m) {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1))
    (hB : b ∈ BS (m + 1)) :
    ∫⁻ O : OGrp (m + 1 + 1 + 1), ENNReal.ofReal (Xb b O ^ 4) ∂haarO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (cX / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) *
        ENNReal.ofReal (Real.exp (sumR b / 2)) := by
  have hD0 := dpos (m + 1)
  have hD4 : (4 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
    have h : 4 ≤ m + 1 + 1 + 1 := by omega
    exact_mod_cast h
  have hS := sumR_nonneg hb
  have ht : 0 < b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := div_pos (hb.2 0) hD0
  have h1 : ∫ O : OGrp (m + 1 + 1 + 1), Xb b O ^ 4 ∂haarO (m + 1 + 1 + 1) ≤
      8 * (451251 * (∑ k, b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) / lamT b k) ^ 4 * 36 ^ 4 /
        ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 + (b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) ^ 4) := by
    have h := X0_four (d := m + 1 + 1 + 1) (by omega) (lamT b) 0 (w := 36) ht
      (fun k => by rw [update_lamT]; exact lamT_pos hb k)
      (fun k => by rw [update_lamT]; exact lamT_le hB k)
    rw [update_lamT] at h
    exact h
  rw [sum_lamT hb] at h1
  have h2 : b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) * ((m + 1 + 1 + 1 : ℕ) : ℝ) ≤ 72 * (2 + sumR b) := by
    rw [div_mul_cancel₀ _ hD0.ne']
    have h := second_BS hm hb hB
    linarith
  have h3 := h1.trans (four_combine (by linarith) ht.le hD4 h2)
  have h4 : 8 * 36 ^ 4 * 451252 * (2 + sumR b) ^ 4 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
      cX / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (sumR b / 2) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h5 := mul_le_mul_of_nonneg_left (pow_four_exp hS)
      (by norm_num : (0 : ℝ) ≤ 8 * 36 ^ 4 * 451252)
    unfold cX
    linarith
  have hi : Integrable (fun O : OGrp (m + 1 + 1 + 1) => Xb b O ^ 4) (haarO (m + 1 + 1 + 1)) :=
    int_cont ((continuous_Xb b).pow 4)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun O => by positivity),
    ← ENNReal.ofReal_mul (div_nonneg cX_pos.le (by positivity))]
  exact ENNReal.ofReal_le_ofReal (h3.trans h4)

/-- The norm event as a weight on pairs. -/
noncomputable def wB (p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) : ℝ≥0∞ :=
  (BS m).indicator 1 (tl p.1)

lemma measurable_wB :
    Measurable (wB : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) → ℝ≥0∞) :=
  (measurable_one.indicator (measurableSet_BS m)).comp (measurable_tl.comp measurable_fst)

lemma measurable_Xp :
    Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => Xb (tl p.1) p.2 := by
  have h : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Xb q.1 q.2 := measurable_Xb
  have g : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => (tl p.1, p.2) :=
    (measurable_tl.comp measurable_fst).prodMk measurable_snd
  have e := h.comp g
  simp only [Function.comp_def] at e
  exact e

lemma tl_ordPos {a : Fin (m + 1 + 1) → ℝ} (ha : a ∈ ordPos (m + 1 + 1)) :
    tl a ∈ ordPos (m + 1) :=
  ⟨fun _ _ hij => ha.1 (Fin.succ_lt_succ_iff.2 hij), fun j => ha.2 j.succ⟩

/-- **The moment bound (M).** `E[X₀⁴ ; ‖W‖ ≤ 36] ≤ 10¹⁶ / d²`. -/
theorem X_moment_four (hm : 1 ≤ m) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) := by
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := dpos (m + 1)
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have hE : Measurable fun μ : Fin (m + 1 + 1 + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (sumR (tl μ) / 2)) :=
    (Real.measurable_exp.comp
      ((measurable_sumR.comp measurable_tl).div_const 2)).ennreal_ofReal
  have h1 : ∫⁻ p, wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) ∂eigO (m + 1 + 1 + 1) =
      ∫⁻ μ, ∫⁻ O, wB (μ, O) * ENNReal.ofReal (Xb (tl μ) O ^ 4) ∂haarO (m + 1 + 1 + 1)
        ∂eigD (m + 1 + 1 + 1) := lintegral_prod _ hf.aemeasurable
  have h2 : ∫⁻ μ, ∫⁻ O, wB (μ, O) * ENNReal.ofReal (Xb (tl μ) O ^ 4) ∂haarO (m + 1 + 1 + 1)
        ∂eigD (m + 1 + 1 + 1) ≤
      ∫⁻ μ, ENNReal.ofReal (cX / D ^ 2) * ENNReal.ofReal (Real.exp (sumR (tl μ) / 2))
        ∂eigD (m + 1 + 1 + 1) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ordPos] with μ hμ
    by_cases hB : tl μ ∈ BS (m + 1)
    · have h3 : ∀ O : OGrp (m + 1 + 1 + 1), wB (μ, O) = 1 := fun O =>
        Set.indicator_of_mem hB _
      simp only [h3, one_mul]
      exact X_four_fix hm (tl_ordPos hμ) hB
    · have h3 : ∀ O : OGrp (m + 1 + 1 + 1), wB (μ, O) = 0 := fun O =>
        Set.indicator_of_notMem hB _
      simp only [h3, zero_mul, lintegral_zero]
      exact zero_le
  have h4 : ∫⁻ μ, ENNReal.ofReal (Real.exp (sumR (tl μ) / 2)) ∂eigD (m + 1 + 1 + 1) ≤
      ENNReal.ofReal 8 := by
    have h5 := law_exp_sumR (n := m + 1 + 1 + 1) (le_refl _) (by omega)
      (H := fun _ : Fin (m + 1) → ℝ => (1 : ℝ≥0∞)) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at h5
    rw [lint_eigD hE]
    exact h5
  rw [h1]
  refine h2.trans ?_
  rw [lintegral_const_mul _ hE]
  refine (mul_le_mul' le_rfl h4).trans ?_
  rw [← ENNReal.ofReal_mul (div_nonneg cX_pos.le (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cX
  norm_num

/-- `E[X₀² ; ‖W‖ ≤ 36] ≤ 10⁸ / d`. -/
theorem X_moment_two (hm : 1 ≤ m) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2) ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (10 ^ 8 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have h4 := X_moment_four hm
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := dpos (m + 1)
  set c : ℝ := D / (2 * 10 ^ 8) with hc
  set e : ℝ := 10 ^ 8 / (2 * D) with he
  have hc0 : 0 ≤ c := by positivity
  have he0 : 0 ≤ e := by positivity
  have hp : ∀ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2) ≤
        ENNReal.ofReal c * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) +
          ENNReal.ofReal e := by
    intro p
    by_cases hB : tl p.1 ∈ BS (m + 1)
    · have h3 : wB p = 1 := Set.indicator_of_mem hB _
      rw [h3, one_mul, one_mul, ← ENNReal.ofReal_mul hc0,
        ← ENNReal.ofReal_add (mul_nonneg hc0 (by positivity)) he0]
      refine ENNReal.ofReal_le_ofReal ?_
      set x := Xb (tl p.1) p.2
      have h5 : c * x ^ 4 + e - x ^ 2 = (D * x ^ 2 - 10 ^ 8) ^ 2 / (2 * 10 ^ 8 * D) := by
        rw [hc, he]
        field_simp <;> ring
      have h6 : 0 ≤ (D * x ^ 2 - 10 ^ 8) ^ 2 / (2 * 10 ^ 8 * D) := by positivity
      linarith
    · have h3 : wB p = 0 := Set.indicator_of_notMem hB _
      rw [h3, zero_mul]
      exact zero_le
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hf, lintegral_const,
    measure_univ, mul_one]
  refine (add_le_add (mul_le_mul' le_rfl h4) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_add (mul_nonneg hc0 (by positivity)) he0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hc, he]
  field_simp <;> ring

/-! ### The gap inequality on pairs -/

/-- An inequality for each fixed `O` integrates. -/
lemma eigO_fiber {d : ℕ} {F G : (Fin d → ℝ) × OGrp d → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G)
    (h : ∀ O, ∫⁻ μ, F (μ, O) ∂eigD d ≤ ∫⁻ μ, G (μ, O) ∂eigD d) :
    ∫⁻ p, F p ∂eigO d ≤ ∫⁻ p, G p ∂eigO d := by
  have e1 : ∫⁻ p, F p ∂eigO d = ∫⁻ O, ∫⁻ μ, F (μ, O) ∂eigD d ∂haarO d :=
    lintegral_prod_symm' F hF
  have e2 : ∫⁻ p, G p ∂eigO d = ∫⁻ O, ∫⁻ μ, G (μ, O) ∂eigD d ∂haarO d :=
    lintegral_prod_symm' G hG
  rw [e1, e2]
  exact lintegral_mono h

/-- The event `gap ≤ X(b, O)` on pairs. -/
def gapP (X : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ) :
    Set ((Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) :=
  {p | (1 - X (tl p.1) p.2) * tl p.1 0 ≤ p.1 0}

lemma measurableSet_gapP {X : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => X q.1 q.2) :
    MeasurableSet (gapP X) := by
  have h1 : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => X (tl p.1) p.2 :=
    hX.comp ((measurable_tl.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => tl p.1 0 :=
    (measurable_pi_apply 0).comp (measurable_tl.comp measurable_fst)
  exact measurableSet_le ((measurable_const.sub h1).mul h2)
    ((measurable_pi_apply 0).comp measurable_fst)

/-- **B1 on pairs.** `E[1{gap ≤ X} H] ≤ E[X² H]` with `X`, `H` functions of `(b, O)`. -/
theorem gapP_le {X : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => X q.1 q.2)
    (h0 : ∀ b O, 0 ≤ X b O) {H : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ≥0∞}
    (hH : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => H q.1 q.2) :
    ∫⁻ p, (gapP X).indicator (fun p => H (tl p.1) p.2) p ∂eigO (m + 1 + 1) ≤
      ∫⁻ p, ENNReal.ofReal (X (tl p.1) p.2 ^ 2) * H (tl p.1) p.2 ∂eigO (m + 1 + 1) := by
  have hc : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => (tl p.1, p.2) :=
    (measurable_tl.comp measurable_fst).prodMk measurable_snd
  have hHp := hH.comp hc
  have hXp := hX.comp hc
  refine eigO_fiber (hHp.indicator (measurableSet_gapP hX))
    ((hXp.pow_const 2).ennreal_ofReal.mul hHp) fun O => ?_
  have hXO : Measurable fun b => X b O := hX.comp measurable_prodMk_right
  have hHO : Measurable fun b => H b O := hH.comp measurable_prodMk_right
  have h1 := prob_gap_le (n := m + 1 + 1) (le_refl _) (by omega) hXO (fun b => h0 b O) hHO
  have e1 := lint_eigD (((hHO.comp measurable_tl).indicator (measurableSet_gapSet hXO)))
  have e2 := lint_eigD (((hXO.comp measurable_tl).pow_const 2).ennreal_ofReal.mul
    (hHO.comp measurable_tl))
  exact (le_of_eq e1).trans (h1.trans (le_of_eq e2.symm))

/-! ### The criterion outside the exceptional events -/

/-- The eigenvalues of `P diag(e) Pᵀ` are among the `e i`. -/
lemma eig_conj_le {d : ℕ} {P W : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {w : ℝ}
    (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1) (hW : W = P * Matrix.diagonal e * Pᵀ)
    (h : W.IsHermitian) (he : ∀ i, e i ≤ w) (i : Fin d) : h.eigenvalues i ≤ w := by
  let v : Fin d → ℝ := ⇑(h.eigenvectorBasis i)
  have hv : W *ᵥ v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
  let y : Fin d → ℝ := Pᵀ *ᵥ v
  have h1 : Matrix.diagonal e *ᵥ y = h.eigenvalues i • y := by
    have h2 : Pᵀ * W = Matrix.diagonal e * Pᵀ := by
      rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    calc Matrix.diagonal e *ᵥ y = (Matrix.diagonal e * Pᵀ) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = Pᵀ *ᵥ (W *ᵥ v) := by rw [← h2, Matrix.mulVec_mulVec]
      _ = h.eigenvalues i • y := by rw [hv, Matrix.mulVec_smul]
  have h3 : y ≠ 0 := by
    intro hy
    have h4 : v = 0 := by
      have h5 : P *ᵥ y = v := by
        change P *ᵥ (Pᵀ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
      rw [← h5, hy, Matrix.mulVec_zero]
    refine h.eigenvectorBasis.orthonormal.ne_zero i ?_
    ext k
    exact congrFun h4 k
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h3
  have h6 : e k * y k = h.eigenvalues i * y k := by
    have h7 := congrFun h1 k
    rwa [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h7
  rw [← mul_right_cancel₀ hk h6]
  exact he k

lemma Wp_eq (p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) :
    Wp p = (p.2 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ *
      Matrix.diagonal (fun i => p.1 i / ((m + 1 + 1 : ℕ) : ℝ)) *
        ((p.2 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ := by
  have h1 : Matrix.diagonal (fun i => p.1 i / ((m + 1 + 1 : ℕ) : ℝ)) =
      ((m + 1 + 1 : ℕ) : ℝ)⁻¹ • Matrix.diagonal p.1 := by
    rw [← Matrix.diagonal_smul]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [h1, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
  rfl

lemma Wp_posDef {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)}
    (hp : p.1 ∈ ordPos (m + 1 + 1)) : (Wp p).PosDef := by
  set O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ := p.2.1 with hO
  have hdiag : (Matrix.diagonal fun i => p.1 i / ((m + 1 + 1 : ℕ) : ℝ)).PosDef :=
    Matrix.PosDef.diagonal fun i => div_pos (hp.2 i) (dpos m)
  have hinj : Function.Injective O.mulVec := by
    intro x y hxy
    have h1 := congrArg (fun z => Oᵀ *ᵥ z) hxy
    simp only [Matrix.mulVec_mulVec] at h1
    have h2 : Oᵀ * O = 1 := ogrp_left p.2
    rwa [h2, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  have h3 := hdiag.conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h3
  rw [Wp_eq, Matrix.transpose_transpose]
  exact h3

/-- Outside the exceptional events the matrix criterion holds. -/
lemma dom_off {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (hp : p.1 ∈ ordPos (m + 1 + 1))
    (hn : ∀ i, p.1 i ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)) (hd : ∀ i, |Wp p i i - 1| ≤ 1 / 100)
    (hX : Xb (tl p.1) p.2 ≤ 1 / 10000 / (1 + Real.log ((m + 1 + 1 : ℕ) : ℝ)))
    (hg : p.1 0 < (1 - 8 * Xb (tl p.1) p.2) * tl p.1 0) : B301.PencilDom (Wp p) := by
  have hD := dpos m
  have hb := tl_ordPos hp
  have hb0 : 0 < tl p.1 0 := hb.2 0
  have hP : ((p.2 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ *
      (p.2 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact ogrp_right p.2
  have hP' : (p.2 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ *
      ((p.2 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact ogrp_left p.2
  have hx := X0_eq_Xb p.1 p.2
  have hr : p.1 0 / tl p.1 0 < 1 - 8 * Xb (tl p.1) p.2 := (div_lt_iff₀ hb0).2 hg
  refine pencilDom_of_gap (Nat.succ_pos _) (Wp_posDef hp) hP hP' (Wp_eq p) (i₀ := 0)
    (δ := 1 - p.1 0 / tl p.1 0) (l' := tl p.1 0 / ((m + 1 + 1 : ℕ) : ℝ))
    (fun i => div_pos (hp.2 i) hD) ?_ ?_ (div_pos hb0 hD) (fun i => ?_)
    (eig_conj_le hP hP' (Wp_eq p) _ fun i => (div_le_iff₀ hD).2 (hn i))
    (trace_near (Nat.succ_pos _) hd) ?_ ?_
  · refine le_of_eq ?_
    have h1 : 1 - (1 - p.1 0 / tl p.1 0) = p.1 0 / tl p.1 0 := by ring
    rw [h1, div_mul_div_cancel₀ hb0.ne']
  · intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    change tl p.1 0 / ((m + 1 + 1 : ℕ) : ℝ) ≤ tl p.1 j / ((m + 1 + 1 : ℕ) : ℝ)
    refine div_le_div_of_nonneg_right ?_ hD.le
    exact hb.1.monotone (Fin.zero_le j)
  · have h1 := (abs_le.1 (hd i)).1
    linarith
  · rw [hx]
    exact hX
  · rw [hx]
    linarith

/-! ### The four probabilities -/

/-- Markov for `X₀` on the norm event. -/
lemma prob_X_large (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    eigO (m + 1 + 1 + 1) {p | tl p.1 ∈ BS (m + 1) ∧ a < Xb (tl p.1) p.2} ≤
      ENNReal.ofReal (10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 / a ^ 4) := by
  have ha4 : 0 < a ^ 4 := by positivity
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have h1 := meas_ge_le_lintegral_div (μ := eigO (m + 1 + 1 + 1)) hf.aemeasurable
    (ε := ENNReal.ofReal (a ^ 4)) (ENNReal.ofReal_pos.2 ha4).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos ha4]
  refine (measure_mono ?_).trans (h1.trans (ENNReal.div_le_div_right (X_moment_four hm) _))
  rintro p ⟨hB, hX⟩
  have h3 : wB p = 1 := Set.indicator_of_mem hB _
  change ENNReal.ofReal (a ^ 4) ≤ wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)
  rw [h3, one_mul]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hX.le 4)

/-- `P(‖W‖ ≤ 36, gap ≤ 8 X₀) ≤ 64 · 10⁸ / d`. -/
lemma prob_gap_small (hm : 1 ≤ m) :
    eigO (m + 1 + 1 + 1) ({p | tl p.1 ∈ BS (m + 1)} ∩ gapP fun b O => 8 * |Xb b O|) ≤
      ENNReal.ofReal (64 * 10 ^ 8 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hX : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      8 * |Xb q.1 q.2| := (continuous_abs.measurable.comp measurable_Xb).const_mul 8
  have hBm : MeasurableSet {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      tl p.1 ∈ BS (m + 1)} := (measurable_tl.comp measurable_fst) (measurableSet_BS (m + 1))
  have hH : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) q.1 :=
    (measurable_one.indicator (measurableSet_BS (m + 1))).comp measurable_fst
  have h1 := gapP_le (X := fun b O => 8 * |Xb b O|) hX
    (fun b O => mul_nonneg (by norm_num) (abs_nonneg _))
    (H := fun b _ => (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) b) hH
  have h2 : eigO (m + 1 + 1 + 1)
      ({p | tl p.1 ∈ BS (m + 1)} ∩ gapP fun b O => 8 * |Xb b O|) ≤
      ∫⁻ p, (gapP fun b O => 8 * |Xb b O|).indicator
        (fun p => (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) (tl p.1)) p
          ∂eigO (m + 1 + 1 + 1) := by
    rw [← lintegral_indicator_one (hBm.inter (measurableSet_gapP hX))]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
        tl p.1 ∈ BS (m + 1)} ∩ gapP fun b O => 8 * |Xb b O|
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.2,
        Set.indicator_of_mem (show tl p.1 ∈ BS (m + 1) from hp.1)]
      exact le_rfl
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  have h3 : ∀ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal ((8 * |Xb (tl p.1) p.2|) ^ 2) *
        (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) (tl p.1) =
      ENNReal.ofReal 64 * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2)) := by
    intro p
    have h4 : (8 * |Xb (tl p.1) p.2|) ^ 2 = 64 * Xb (tl p.1) p.2 ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    rw [h4, ENNReal.ofReal_mul (by norm_num), mul_assoc,
      mul_comm (ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2))]
    rfl
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2) :=
    measurable_wB.mul (measurable_Xp.pow_const 2).ennreal_ofReal
  refine h2.trans (h1.trans ?_)
  rw [lintegral_congr h3, lintegral_const_mul _ hf]
  refine (mul_le_mul' le_rfl (X_moment_two hm)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]

/-! ### Real bounds for the four terms -/

lemma exp_quarter_le {D : ℝ} (hD : 0 < D) : Real.exp (-D / 4) ≤ 4 / D := by
  have h1 : D / 4 ≤ Real.exp (D / 4) := by
    have h := Real.add_one_le_exp (D / 4)
    linarith
  have h2 : Real.exp (-D / 4) * Real.exp (D / 4) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  rw [le_div_iff₀ hD]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-D / 4)).le
  linarith

lemma diag_term_le {D : ℝ} (hD : 0 < D) :
    2 * D * Real.exp (-(D * (1 / 100) ^ 2) / 8) ≤ 10 ^ 11 / D := by
  have h1 : D / 160000 ≤ Real.exp (D / 160000) := by
    have h := Real.add_one_le_exp (D / 160000)
    linarith
  have h2 : (D / 160000) ^ 2 ≤ Real.exp (D / 80000) := by
    have h3 : Real.exp (D / 80000) = Real.exp (D / 160000) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h3]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h4 : Real.exp (-(D * (1 / 100) ^ 2) / 8) * Real.exp (D / 80000) = 1 := by
    have h41 : -(D * (1 / 100) ^ 2) / 8 + D / 80000 = 0 := by ring
    rw [← Real.exp_add, h41, Real.exp_zero]
  rw [le_div_iff₀ hD]
  have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(D * (1 / 100) ^ 2) / 8)).le
  rw [h4] at h5
  have h6 : 2 * D * Real.exp (-(D * (1 / 100) ^ 2) / 8) * D =
      2 * 160000 ^ 2 * (Real.exp (-(D * (1 / 100) ^ 2) / 8) * (D / 160000) ^ 2) := by ring
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2 * 160000 ^ 2)
  refine h7.trans ?_
  norm_num

lemma log_pow_le {D : ℝ} (hD : 1 ≤ D) : (1 + Real.log D) ^ 4 ≤ 256 * D := by
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : 1 + Real.log D ≤ 4 * Real.exp (Real.log D / 4) := by
    have h := Real.add_one_le_exp (Real.log D / 4)
    linarith
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log D) h1 4
  have h3 : (4 * Real.exp (Real.log D / 4)) ^ 4 = 256 * D := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h4 : ((4 : ℕ) : ℝ) * (Real.log D / 4) = Real.log D := by
      push_cast
      ring
    rw [h4, Real.exp_log (by linarith)]
    norm_num
  rwa [h3] at h2

lemma X_term_le {D : ℝ} (hD : 1 ≤ D) :
    10 ^ 16 / D ^ 2 / (1 / 10000 / (1 + Real.log D)) ^ 4 ≤ 256 * 10 ^ 32 / D := by
  have hD0 : 0 < D := by linarith
  have hL : 0 < 1 + Real.log D := by
    have h := Real.log_nonneg hD
    linarith
  have h1 : 10 ^ 16 / D ^ 2 / (1 / 10000 / (1 + Real.log D)) ^ 4 =
      10 ^ 32 * (1 + Real.log D) ^ 4 / D ^ 2 := by
    field_simp <;> ring
  rw [h1, div_le_div_iff₀ (by positivity) hD0]
  have h2 := mul_le_mul_of_nonneg_right (log_pow_le hD) (by positivity : 0 ≤ 10 ^ 32 * D)
  calc 10 ^ 32 * (1 + Real.log D) ^ 4 * D = (1 + Real.log D) ^ 4 * (10 ^ 32 * D) := by ring
    _ ≤ 256 * D * (10 ^ 32 * D) := h2
    _ = 256 * 10 ^ 32 * D ^ 2 := by ring

/-! ### The theorem -/

/-- The four exceptional events together. -/
def excZ (m : ℕ) : Set ((Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) :=
  ({p | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < p.1 i} ∪ {p | ∃ i, 1 / 100 ≤ |Wp p i i - 1|}) ∪
    ({p | tl p.1 ∈ BS m ∧ 1 / 10000 / (1 + Real.log ((m + 1 + 1 : ℕ) : ℝ)) <
      Xb (tl p.1) p.2} ∪ ({p | tl p.1 ∈ BS m} ∩ gapP fun b O => 8 * |Xb b O|))

lemma measurableSet_norm (m : ℕ) :
    MeasurableSet {μ : Fin (m + 1 + 1) → ℝ | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < μ i} := by
  have h1 : {μ : Fin (m + 1 + 1) → ℝ | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < μ i} =
      ⋃ i, {μ : Fin (m + 1 + 1) → ℝ | 36 * ((m + 1 + 1 : ℕ) : ℝ) < μ i} := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [h1]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

lemma measurableSet_excZ (m : ℕ) : MeasurableSet (excZ m) := by
  have hBm : MeasurableSet {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) | tl p.1 ∈ BS m} :=
    (measurable_tl.comp measurable_fst) (measurableSet_BS m)
  exact ((measurable_fst (measurableSet_norm m)).union (measurableSet_diag _)).union
    ((hBm.inter (measurableSet_lt measurable_const measurable_Xp)).union
      (hBm.inter (measurableSet_gapP
        ((continuous_abs.measurable.comp measurable_Xb).const_mul 8))))

/-- The norm event on pairs. -/
lemma eigO_norm (m : ℕ) :
    eigO (m + 1 + 1) {p | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < p.1 i} ≤
      ENNReal.ofReal (Real.exp (-((m + 1 + 1 : ℕ) : ℝ) / 4)) := by
  have h1 : MeasurePreserving Prod.fst (eigO (m + 1 + 1)) (eigD (m + 1 + 1)) :=
    measurePreserving_fst
  exact (h1.measure_preimage (measurableSet_norm m).nullMeasurableSet).le.trans
    (eigD_norm (Nat.succ_pos _))

lemma prob_excZ (hm : 1 ≤ m) :
    (eigO (m + 1 + 1 + 1) (excZ (m + 1))).toReal ≤
      3 * 10 ^ 34 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
  have h1 := eigO_norm (m + 1)
  have h2 := eigO_diag (d := m + 1 + 1 + 1) (Nat.succ_pos _) (u := 1 / 100) (by norm_num)
    (by norm_num)
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    have h : 1 ≤ m + 1 + 1 + 1 := by omega
    rw [hD]
    exact_mod_cast h
  have hD0 : 0 < D := by linarith
  have hL : 0 < 1 + Real.log D := by
    have h := Real.log_nonneg hD1
    linarith
  have h3 := prob_X_large hm (a := 1 / 10000 / (1 + Real.log D)) (by positivity)
  have h4 := prob_gap_small hm
  have h5 : eigO (m + 1 + 1 + 1) (excZ (m + 1)) ≤
      (ENNReal.ofReal (4 / D) + ENNReal.ofReal (10 ^ 11 / D)) +
        (ENNReal.ofReal (256 * 10 ^ 32 / D) + ENNReal.ofReal (64 * 10 ^ 8 / D)) := by
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · exact h1.trans (ENNReal.ofReal_le_ofReal (exp_quarter_le hD0))
      · exact h2.trans (ENNReal.ofReal_le_ofReal (diag_term_le hD0))
    · refine (measure_union_le _ _).trans (add_le_add ?_ h4)
      exact h3.trans (ENNReal.ofReal_le_ofReal (X_term_le hD1))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h5
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h5).trans ?_
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hD0.le

lemma dom_off_excZ {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (hZ : p ∉ excZ m)
    (hp : p.1 ∈ ordPos (m + 1 + 1)) : B301.PencilDom (Wp p) := by
  have h1 : ∀ i, p.1 i ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ) := fun i =>
    not_lt.1 fun h => hZ (Or.inl (Or.inl ⟨i, h⟩))
  have h2 : ∀ i, |Wp p i i - 1| ≤ 1 / 100 := fun i =>
    (not_le.1 fun h => hZ (Or.inl (Or.inr ⟨i, h⟩))).le
  have hB : tl p.1 ∈ BS m := fun i => h1 i.succ
  have h3 : Xb (tl p.1) p.2 ≤ 1 / 10000 / (1 + Real.log ((m + 1 + 1 : ℕ) : ℝ)) :=
    not_lt.1 fun h => hZ (Or.inr (Or.inl ⟨hB, h⟩))
  have h4 : p.1 0 < (1 - 8 * |Xb (tl p.1) p.2|) * tl p.1 0 :=
    not_le.1 fun h => hZ (Or.inr (Or.inr ⟨hB, h⟩))
  rw [abs_of_nonneg (Xb_nonneg (tl_ordPos hp) p.2)] at h4
  exact dom_off hp h1 h2 h3 h4

/-- **F3.** `1 - P(Good_d) ≤ C / d` for every `d ≥ 1`, with `C` independent of `d`. -/
theorem one_sub_good_bound {d : ℕ} (hd : 1 ≤ d) :
    1 - (law d (B301Angle.GoodSet d)).toReal ≤ 3 * 10 ^ 34 / (d : ℝ) := by
  rcases le_or_gt d 3 with h3 | h3
  · have h4 : (0 : ℝ) < d := by exact_mod_cast hd
    have h5 : (d : ℝ) ≤ 3 := by exact_mod_cast h3
    have h6 : 1 ≤ 3 * 10 ^ 34 / (d : ℝ) := by
      rw [le_div_iff₀ h4]
      refine (one_mul (d : ℝ)).le.trans (h5.trans ?_)
      norm_num
    have h7 : 0 ≤ (law d (B301Angle.GoodSet d)).toReal := ENNReal.toReal_nonneg
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 + 1 + 1 := ⟨d - 3, by omega⟩
    exact (one_sub_good_le (Nat.succ_pos _) (measurableSet_excZ (m + 1))
      fun p hZ hp => dom_off_excZ hZ hp).trans (prob_excZ (by omega))

end B301Sharp

#print axioms B301Sharp.X_moment_four
#print axioms B301Sharp.X_moment_two
#print axioms B301Sharp.gapP_le
#check @B301Sharp.one_sub_good_bound
#print axioms B301Sharp.one_sub_good_bound
