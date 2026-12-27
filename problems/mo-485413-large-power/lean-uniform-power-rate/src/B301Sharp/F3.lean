/- PORT to Lean 4.34.1 of `B301Sharp/F3.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge F3: `1 - P(Good_d) ≤ C / d` for every `d ≥ 1`, with an absolute constant `C`.
Section 3 of C-SUFFICES-F3-F4-20261226.md with the corrections of
C-SUFFICES-CORRECTIONS-20261226.md (the trivial bound covers `d ≤ 3`; the threshold in the gap
inequality is `8 |X₀|`, which is nonnegative everywhere). -/
import B301Sharp.Model
import B301Sharp.Tilde
import B301Sharp.SumMoments

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators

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

lemma measurableSet_norm (m : ℕ) :
    MeasurableSet {μ : Fin (m + 1 + 1) → ℝ | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < μ i} := by
  have h1 : {μ : Fin (m + 1 + 1) → ℝ | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < μ i} =
      ⋃ i, {μ : Fin (m + 1 + 1) → ℝ | 36 * ((m + 1 + 1 : ℕ) : ℝ) < μ i} := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [h1]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The norm event on pairs. -/
lemma eigO_norm (m : ℕ) :
    eigO (m + 1 + 1) {p | ∃ i, 36 * ((m + 1 + 1 : ℕ) : ℝ) < p.1 i} ≤
      ENNReal.ofReal (Real.exp (-((m + 1 + 1 : ℕ) : ℝ) / 4)) := by
  have h1 : MeasurePreserving Prod.fst (eigO (m + 1 + 1)) (eigD (m + 1 + 1)) :=
    measurePreserving_fst
  exact (h1.measure_preimage (measurableSet_norm m).nullMeasurableSet).le.trans
    (eigD_norm (Nat.succ_pos _))

end B301Sharp
