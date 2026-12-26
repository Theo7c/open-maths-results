/- Bridge F4, part 2: the exceptional set `excF` has probability at most `(C ε + o(1)) / d`.
Section 4 of C-SUFFICES-F3-F4-20261226.md. The Cauchy–Schwarz steps are replaced by
`x ≤ c x² + 1/(4c)`, and `u = d^(-1/3)`. The dimension is `m + 1 + 1 + 1`. -/
import B301Sharp.F4Events
import B301Sharp.STwo

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_485413_large_power

namespace B301Sharp

variable {m : ℕ}

/-! ### Tools -/

lemma lint_six {α : Type*} [MeasurableSpace α] {μ : Measure α} {f1 f2 f3 f4 f5 f6 : α → ℝ≥0∞}
    (h2 : Measurable f2) (h3 : Measurable f3) (h4 : Measurable f4) (h5 : Measurable f5)
    (h6 : Measurable f6) :
    ∫⁻ a, ((f1 a + f2 a) + (f3 a + f4 a)) + (f5 a + f6 a) ∂μ =
      ((∫⁻ a, f1 a ∂μ + ∫⁻ a, f2 a ∂μ) + (∫⁻ a, f3 a ∂μ + ∫⁻ a, f4 a ∂μ)) +
        (∫⁻ a, f5 a ∂μ + ∫⁻ a, f6 a ∂μ) := by
  have hA : Measurable fun a => f3 a + f4 a := h3.add h4
  have hB : Measurable fun a => f5 a + f6 a := h5.add h6
  have e1 : ∫⁻ a, ((f1 a + f2 a) + (f3 a + f4 a)) + (f5 a + f6 a) ∂μ =
      ∫⁻ a, (f1 a + f2 a) + (f3 a + f4 a) ∂μ + ∫⁻ a, f5 a + f6 a ∂μ :=
    lintegral_add_right (fun a => (f1 a + f2 a) + (f3 a + f4 a)) hB
  have e2 : ∫⁻ a, (f1 a + f2 a) + (f3 a + f4 a) ∂μ =
      ∫⁻ a, f1 a + f2 a ∂μ + ∫⁻ a, f3 a + f4 a ∂μ :=
    lintegral_add_right (fun a => f1 a + f2 a) hA
  have e3 : ∫⁻ a, f1 a + f2 a ∂μ = ∫⁻ a, f1 a ∂μ + ∫⁻ a, f2 a ∂μ := lintegral_add_right f1 h2
  have e4 : ∫⁻ a, f3 a + f4 a ∂μ = ∫⁻ a, f3 a ∂μ + ∫⁻ a, f4 a ∂μ := lintegral_add_right f3 h4
  have e5 : ∫⁻ a, f5 a + f6 a ∂μ = ∫⁻ a, f5 a ∂μ + ∫⁻ a, f6 a ∂μ := lintegral_add_right f5 h6
  rw [e1, e2, e3, e4, e5]

/-- A function of the eigenvalues only. -/
lemma lint_eigO_fst {d : ℕ} {F : (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p.1 ∂eigO d = ∫⁻ μ, F μ ∂eigD d := by
  have h1 : MeasurePreserving Prod.fst (eigO d) (eigD d) := measurePreserving_fst
  exact h1.lintegral_comp hF

/-- A set inside an event `T` with weight 1 has measure at most the integral. -/
lemma measure_le_ind {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T : Set α}
    {H : α → ℝ≥0∞} (hT : MeasurableSet (S ∩ T)) (hH : ∀ p ∈ S, H p = 1) :
    μ (S ∩ T) ≤ ∫⁻ p, T.indicator H p ∂μ := by
  rw [← lintegral_indicator_one hT]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ S ∩ T
  · have e1 : (S ∩ T).indicator (1 : α → ℝ≥0∞) p = 1 := Set.indicator_of_mem hp _
    have e2 : T.indicator H p = 1 := (Set.indicator_of_mem hp.2 H).trans (hH p hp.1)
    rw [e1, e2]
  · have e1 : (S ∩ T).indicator (1 : α → ℝ≥0∞) p = 0 := Set.indicator_of_notMem hp _
    rw [e1]
    exact zero_le

/-! ### The second moment of `ẽ` -/

/-- The weight of `BV`. -/
noncomputable def wV (q : ℝ) (p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)) : ℝ≥0∞ :=
  (BV m q).indicator 1 (tl p.1)

lemma wB_mem {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (h : tl p.1 ∈ BS m) : wB p = 1 :=
  Set.indicator_of_mem h _

lemma wB_notMem {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (h : tl p.1 ∉ BS m) :
    wB p = 0 := Set.indicator_of_notMem h _

lemma wV_mem {q : ℝ} {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (h : tl p.1 ∈ BV m q) :
    wV q p = 1 := Set.indicator_of_mem h _

lemma wV_notMem {q : ℝ} {p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1)} (h : tl p.1 ∉ BV m q) :
    wV q p = 0 := Set.indicator_of_notMem h _

lemma measurable_wV (q : ℝ) :
    Measurable (wV q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) → ℝ≥0∞) :=
  (measurable_one.indicator (measurableSet_BV q)).comp (measurable_tl.comp measurable_fst)

lemma measurable_Sb (i j : Fin (m + 1 + 1)) :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Sb q.1 q.2 i j := by
  simp only [Sb_formula]
  exact ((measurable_Rb i j).add (measurable_Rb j i)).div_const 2

lemma continuous_Sb (b : Fin (m + 1) → ℝ) (i j : Fin (m + 1 + 1)) :
    Continuous fun O : OGrp (m + 1 + 1) => Sb b O i j := by
  simp only [Sb_formula]
  exact ((continuous_Rmat (Nat.succ_pos _) (lamT b) i j).add
    (continuous_Rmat (Nat.succ_pos _) (lamT b) j i)).div_const 2

lemma measurable_wS (i j : Fin (m + 1 + 1)) :
    Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) =>
      wB p * ENNReal.ofReal (Sb (tl p.1) p.2 i j ^ 2) := by
  have h1 : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) =>
      Sb (tl p.1) p.2 i j :=
    meas_tl (F := fun b O => Sb b O i j) (measurable_Sb i j)
  exact measurable_wB.mul (h1.pow_const 2).ennreal_ofReal

/-- `E[S̃_ij² ; ‖W‖ ≤ 36] ≤ 27384 · 36² / d²`. -/
lemma S_moment (hm : 1 ≤ m) (i j : Fin (m + 1 + 1 + 1)) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      wB p * ENNReal.ofReal (Sb (tl p.1) p.2 i j ^ 2) ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (27384 * 36 ^ 2 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      wB p * ENNReal.ofReal (Sb (tl p.1) p.2 i j ^ 2) ∂eigO (m + 1 + 1 + 1) =
      ∫⁻ μ, ∫⁻ O, wB (μ, O) * ENNReal.ofReal (Sb (tl μ) O i j ^ 2) ∂haarO (m + 1 + 1 + 1)
        ∂eigD (m + 1 + 1 + 1) := lintegral_prod _ (measurable_wS i j).aemeasurable
  have h2 : ∫⁻ μ, ∫⁻ O, wB (μ, O) * ENNReal.ofReal (Sb (tl μ) O i j ^ 2) ∂haarO (m + 1 + 1 + 1)
        ∂eigD (m + 1 + 1 + 1) ≤
      ∫⁻ _ : Fin (m + 1 + 1 + 1) → ℝ,
        ENNReal.ofReal (27384 * 36 ^ 2 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2)
        ∂eigD (m + 1 + 1 + 1) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ordPos] with μ hμ
    by_cases hB : tl μ ∈ BS (m + 1)
    · have h3 : ∀ O : OGrp (m + 1 + 1 + 1), wB (μ, O) = 1 := fun O => wB_mem hB
      simp only [h3, one_mul]
      have hi : Integrable (fun O : OGrp (m + 1 + 1 + 1) => Sb (tl μ) O i j ^ 2)
          (haarO (m + 1 + 1 + 1)) := int_cont ((continuous_Sb (tl μ) i j).pow 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun O => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact S_two (d := m + 1 + 1 + 1) (by omega) (l := lamT (tl μ)) (w := 36)
        (fun k => (lamT_pos (tl_ordPos hμ) k).le) (fun k => lamT_le hB k) i j
    · have h3 : ∀ O : OGrp (m + 1 + 1 + 1), wB (μ, O) = 0 := fun O => wB_notMem hB
      simp only [h3, zero_mul, lintegral_zero]
      exact zero_le
  rw [h1]
  refine h2.trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- `E S² ≤ 64`. -/
lemma sumR_moment (m : ℕ) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal (sumR (tl p.1) ^ 2) ∂eigO (m + 1 + 1 + 1) ≤ ENNReal.ofReal 64 := by
  have hF : Measurable fun μ : Fin (m + 1 + 1 + 1) → ℝ => ENNReal.ofReal (sumR (tl μ) ^ 2) :=
    ((measurable_sumR.comp measurable_tl).pow_const 2).ennreal_ofReal
  have h1 := law_pow_sumR (n := m + 1 + 1 + 1) (le_refl _) (by omega) 2
    (H := fun _ : Fin (m + 1) → ℝ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h1
  have h2 : ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal (sumR (tl p.1) ^ 2) ∂eigO (m + 1 + 1 + 1) =
      ∫⁻ G, ENNReal.ofReal (sumR (tl (eigG (le_refl (m + 1 + 1 + 1)) G)) ^ 2)
        ∂(Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN (m + 1 + 1 + 1)) :=
    (lint_eigO_fst hF).trans (lint_eigD hF)
  rw [h2]
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  norm_num [Nat.factorial]

lemma six_sq (a b c d e f : ℝ) : (20 * (a + b + c + d + e + f)) ^ 2 ≤
    2400 * (((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)) + (e ^ 2 + f ^ 2)) := by
  have h : 2400 * (((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)) + (e ^ 2 + f ^ 2)) -
      (20 * (a + b + c + d + e + f)) ^ 2 = 400 * ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
        (a - e) ^ 2 + (a - f) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (b - e) ^ 2 + (b - f) ^ 2 +
        (c - d) ^ 2 + (c - e) ^ 2 + (c - f) ^ 2 + (d - e) ^ 2 + (d - f) ^ 2 + (e - f) ^ 2) := by
    ring
  have h2 : 0 ≤ 400 * ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
        (a - e) ^ 2 + (a - f) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (b - e) ^ 2 + (b - f) ^ 2 +
        (c - d) ^ 2 + (c - e) ^ 2 + (c - f) ^ 2 + (d - e) ^ 2 + (d - f) ^ 2 + (e - f) ^ 2) := by
    positivity
  linarith

/-- The bound for `E[ẽ² ; V]`. -/
noncomputable def eM (D ε q : ℝ) : ℝ :=
  2400 * (2 * 10 ^ 8 / D ^ 2 + q ^ 4 + 10 ^ 16 / (ε ^ 2 * D ^ 2))

lemma eM_nonneg (D ε q : ℝ) : 0 ≤ eM D ε q := by
  unfold eM
  positivity

lemma Eb_sq_le (hm : 1 ≤ m) {ε q : ℝ} {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1))
    (hV : b ∈ BV (m + 1) q) (O : OGrp (m + 1 + 1 + 1)) :
    Eb ε b O ^ 2 ≤ 2400 * (((Sb b O 0 0 ^ 2 + Sb b O 1 1 ^ 2) + (Sb b O 0 1 ^ 2 +
      5184 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 * sumR b ^ 2)) +
        (q ^ 4 + 1 / ε ^ 2 * Xb b O ^ 4)) := by
  have hD := dpos (m + 1)
  rw [Eb_formula]
  refine (six_sq _ _ _ _ _ _).trans ?_
  rw [sq_abs, sq_abs, sq_abs]
  have h1 : (b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤
      5184 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 * sumR b ^ 2 := by
    have h := pow_le_pow_left₀ (hb.2 0).le (second_BS hm hb hV.1) 2
    rw [div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have e : (72 * sumR b) ^ 2 = 5184 * sumR b ^ 2 := by ring
    linarith
  have h2 : (mT b ^ 2) ^ 2 ≤ q ^ 4 := by
    have hq : |mT b| ≤ q := hV.2
    have h := pow_le_pow_left₀ (abs_nonneg (mT b)) hq 4
    have e : |mT b| ^ 4 = (mT b ^ 2) ^ 2 := by
      have e1 : |mT b| ^ 4 = (|mT b| ^ 2) ^ 2 := by ring
      rw [e1, sq_abs]
    rw [← e]
    exact h
  have h3 : (Xb b O ^ 2 / ε) ^ 2 = 1 / ε ^ 2 * Xb b O ^ 4 := by
    rw [div_pow]
    ring
  rw [h3]
  linarith

/-- `E[ẽ² ; V] ≤ eM`. -/
theorem E_moment (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2) ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (eM ((m + 1 + 1 + 1 : ℕ) : ℝ) ε q) := by
  have hD0 : (0 : ℝ) < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have hS0 := S_moment hm 0 0
  have hS1 := S_moment hm 1 1
  have hS2 := S_moment hm 0 1
  have hX := X_moment_four hm
  have hR := sumR_moment m
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  let f1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun p =>
    wB p * ENNReal.ofReal (Sb (tl p.1) p.2 0 0 ^ 2)
  let f2 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun p =>
    wB p * ENNReal.ofReal (Sb (tl p.1) p.2 1 1 ^ 2)
  let f3 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun p =>
    wB p * ENNReal.ofReal (Sb (tl p.1) p.2 0 1 ^ 2)
  let f4 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (5184 / D ^ 2) * ENNReal.ofReal (sumR (tl p.1) ^ 2)
  let f5 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun _ =>
    ENNReal.ofReal (q ^ 4)
  let f6 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 / ε ^ 2) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4))
  have m4' : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (sumR (tl p.1) ^ 2) :=
    ((measurable_sumR.comp (measurable_tl.comp measurable_fst)).pow_const 2).ennreal_ofReal
  have m6' : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have m1 : Measurable f1 := measurable_wS 0 0
  have m2 : Measurable f2 := measurable_wS 1 1
  have m3 : Measurable f3 := measurable_wS 0 1
  have m4 : Measurable f4 := m4'.const_mul _
  have m5 : Measurable f5 := measurable_const
  have m6 : Measurable f6 := m6'.const_mul _
  have hT : Measurable fun p => ((f1 p + f2 p) + (f3 p + f4 p)) + (f5 p + f6 p) :=
    ((m1.add m2).add (m3.add m4)).add (m5.add m6)
  have hpt : ∀ᵐ p ∂eigO (m + 1 + 1 + 1), wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2) ≤
      ENNReal.ofReal 2400 * (((f1 p + f2 p) + (f3 p + f4 p)) + (f5 p + f6 p)) := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hV : tl p.1 ∈ BV (m + 1) q
    · have hw : wB p = 1 := wB_mem hV.1
      have g1 : f1 p = ENNReal.ofReal (Sb (tl p.1) p.2 0 0 ^ 2) := by
        change wB p * _ = _
        rw [hw, one_mul]
      have g2 : f2 p = ENNReal.ofReal (Sb (tl p.1) p.2 1 1 ^ 2) := by
        change wB p * _ = _
        rw [hw, one_mul]
      have g3 : f3 p = ENNReal.ofReal (Sb (tl p.1) p.2 0 1 ^ 2) := by
        change wB p * _ = _
        rw [hw, one_mul]
      have g4 : f4 p = ENNReal.ofReal (5184 / D ^ 2 * sumR (tl p.1) ^ 2) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      have g6 : f6 p = ENNReal.ofReal (1 / ε ^ 2 * Xb (tl p.1) p.2 ^ 4) := by
        change _ * (wB p * _) = _
        rw [hw, one_mul, ← ENNReal.ofReal_mul (by positivity)]
      rw [wV_mem hV, one_mul, g1, g2, g3, g4, g6]
      refine (ENNReal.ofReal_le_ofReal (Eb_sq_le hm (tl_ordPos hp) hV p.2)).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num)]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add
        (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le ENNReal.ofReal_add_le))
        ENNReal.ofReal_add_le))
    · rw [wV_notMem hV, zero_mul]
      exact zero_le
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul _ hT, lint_six m2 m3 m4 m5 m6]
  have i4 : ∫⁻ p, f4 p ∂eigO (m + 1 + 1 + 1) ≤ ENNReal.ofReal (5184 / D ^ 2 * 64) := by
    have e : ∫⁻ p, f4 p ∂eigO (m + 1 + 1 + 1) = ENNReal.ofReal (5184 / D ^ 2) *
        ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
          ENNReal.ofReal (sumR (tl p.1) ^ 2) ∂eigO (m + 1 + 1 + 1) := lintegral_const_mul _ m4'
    rw [e, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hR
  have i5 : ∫⁻ p, f5 p ∂eigO (m + 1 + 1 + 1) ≤ ENNReal.ofReal (q ^ 4) := by
    have e : ∫⁻ p, f5 p ∂eigO (m + 1 + 1 + 1) =
        ENNReal.ofReal (q ^ 4) * eigO (m + 1 + 1 + 1) univ := lintegral_const _
    rw [e, measure_univ, mul_one]
  have i6 : ∫⁻ p, f6 p ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (1 / ε ^ 2 * (10 ^ 16 / D ^ 2)) := by
    have e : ∫⁻ p, f6 p ∂eigO (m + 1 + 1 + 1) = ENNReal.ofReal (1 / ε ^ 2) *
        ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
          wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) ∂eigO (m + 1 + 1 + 1) :=
      lintegral_const_mul _ m6'
    rw [e, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hX
  have hsum := add_le_add (add_le_add (add_le_add hS0 hS1) (add_le_add hS2 i4)) (add_le_add i5 i6)
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold eM
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have k1 : 27384 * 36 ^ 2 / D ^ 2 + 27384 * 36 ^ 2 / D ^ 2 +
      (27384 * 36 ^ 2 / D ^ 2 + 5184 / D ^ 2 * 64) = 106800768 / D ^ 2 := by ring
  have k2 : (106800768 : ℝ) / D ^ 2 ≤ 2 * 10 ^ 8 / D ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have k3 : 1 / ε ^ 2 * (10 ^ 16 / D ^ 2) = 10 ^ 16 / (ε ^ 2 * D ^ 2) := by
    rw [div_mul_div_comm, one_mul]
  rw [k1, k3]
  linarith

/-! ### `ẽ > 1/4` -/

lemma prob_E_large (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    eigO (m + 1 + 1 + 1) {p | tl p.1 ∈ BV (m + 1) q ∧ 1 / 4 < Eb ε (tl p.1) p.2} ≤
      ENNReal.ofReal (16 * eM ((m + 1 + 1 + 1 : ℕ) : ℝ) ε q) := by
  have hE : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      Eb ε (tl p.1) p.2 := meas_tl (F := Eb ε) (measurable_Eb ε)
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2) :=
    (measurable_wV q).mul (hE.pow_const 2).ennreal_ofReal
  have h1 := meas_ge_le_lintegral_div (μ := eigO (m + 1 + 1 + 1)) hf.aemeasurable
    (ε := ENNReal.ofReal (1 / 16)) (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top
  have e : 16 * eM ((m + 1 + 1 + 1 : ℕ) : ℝ) ε q =
      eM ((m + 1 + 1 + 1 : ℕ) : ℝ) ε q / (1 / 16) := by ring
  rw [e, ENNReal.ofReal_div_of_pos (by norm_num)]
  refine (measure_mono ?_).trans (h1.trans (ENNReal.div_le_div_right (E_moment hm hε q) _))
  rintro p ⟨hV, hp⟩
  change ENNReal.ofReal (1 / 16) ≤ wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2)
  rw [wV_mem hV, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hp.le 2
  refine le_trans (le_of_eq ?_) h2
  norm_num

/-! ### The window -/

lemma clip_sq {A e ε : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    4 / 3 * (min (2 * A + e) (1 / 2) ^ 2 - min (max (2 * A - e) 0) (1 / 2) ^ 2) ≤
      6 * ε * A ^ 2 + 6 * ε⁻¹ * e ^ 2 := by
  set P := 2 * A + e with hP
  set Q := max (2 * A - e) 0 with hQ
  have hQ0 : 0 ≤ Q := le_max_right _ _
  have hQ1 : 2 * A - e ≤ Q := le_max_left _ _
  have hQP : Q ≤ P := max_le (by linarith) (by linarith)
  have h1 : min Q (1 / 2) ≤ min P (1 / 2) := min_le_min hQP le_rfl
  have h2 : min P (1 / 2) - min Q (1 / 2) ≤ P - Q := by
    rcases le_total Q (1 / 2) with h | h
    · rw [min_eq_left h]
      have h' := min_le_left P (1 / 2 : ℝ)
      linarith
    · rw [min_eq_right h, min_eq_right (h.trans hQP)]
      linarith
  have h3 : min P (1 / 2) ≤ P := min_le_left _ _
  have h4 : min Q (1 / 2) ≤ Q := min_le_left _ _
  have h5 : 0 ≤ min Q (1 / 2) := le_min hQ0 (by norm_num)
  have h6 : min P (1 / 2) ^ 2 - min Q (1 / 2) ^ 2 ≤ P ^ 2 - Q ^ 2 := by
    have h := mul_le_mul h2 (add_le_add h3 h4) (by linarith) (by linarith)
    have e1 : min P (1 / 2) ^ 2 - min Q (1 / 2) ^ 2 =
        (min P (1 / 2) - min Q (1 / 2)) * (min P (1 / 2) + min Q (1 / 2)) := by ring
    have e2 : P ^ 2 - Q ^ 2 = (P - Q) * (P + Q) := by ring
    rw [e1, e2]
    exact h
  have h7 : P ^ 2 - Q ^ 2 ≤ 8 * (A * e) + 2 * e ^ 2 := by
    rcases le_total e (2 * A) with h | h
    · have h8 := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * A - e) hQ1 2
      have e1 : P ^ 2 = (2 * A - e) ^ 2 + 8 * (A * e) := by
        rw [hP]
        ring
      have h9 := sq_nonneg e
      linarith
    · have h8 := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * A) h 2
      have e1 : P ^ 2 = (2 * A) ^ 2 + 4 * (A * e) + e ^ 2 := by
        rw [hP]
        ring
      have h9 := sq_nonneg Q
      have h10 := mul_nonneg hA he
      linarith
  have hi : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hi0 : 0 < ε⁻¹ := inv_pos.2 hε
  have hi4 : 4 ≤ ε⁻¹ := by nlinarith
  have h11 : 0 ≤ 4 * ε⁻¹ * (ε * A - e) ^ 2 := by positivity
  have h12 : 4 * ε⁻¹ * (ε * A - e) ^ 2 =
      4 * (ε * A ^ 2) - 8 * (A * e) + 4 * (ε⁻¹ * e ^ 2) := by
    linear_combination (4 * ε * A ^ 2 - 8 * A * e) * hi
  have h13 := mul_le_mul_of_nonneg_right hi4 (sq_nonneg e)
  have h14 : 0 ≤ ε * A ^ 2 := by positivity
  have e3 : 6 * ε * A ^ 2 + 6 * ε⁻¹ * e ^ 2 = 6 * (ε * A ^ 2) + 6 * (ε⁻¹ * e ^ 2) := by ring
  rw [e3]
  linarith

/-- **B1 on pairs, window form.** -/
theorem winP_le {X Y : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => X q.1 q.2)
    (hY : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Y q.1 q.2)
    (h0 : ∀ b O, 0 ≤ X b O) (hXY : ∀ b O, X b O ≤ Y b O) (h1 : ∀ b O, Y b O ≤ 1 / 2)
    {H : (Fin (m + 1) → ℝ) → OGrp (m + 1 + 1) → ℝ≥0∞}
    (hH : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => H q.1 q.2) :
    ∫⁻ p, (winP X Y).indicator (fun p => H (tl p.1) p.2) p ∂eigO (m + 1 + 1) ≤
      ∫⁻ p, ENNReal.ofReal (4 / 3 * (Y (tl p.1) p.2 ^ 2 - X (tl p.1) p.2 ^ 2)) *
        H (tl p.1) p.2 ∂eigO (m + 1 + 1) := by
  have hHp : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => H (tl p.1) p.2 :=
    meas_tl hH
  have hXp : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => X (tl p.1) p.2 :=
    meas_tl hX
  have hYp : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1) => Y (tl p.1) p.2 :=
    meas_tl hY
  refine eigO_fiber (hHp.indicator (measurableSet_winP hX hY))
    ((((hYp.pow_const 2).sub (hXp.pow_const 2)).const_mul (4 / 3)).ennreal_ofReal.mul hHp)
    fun O => ?_
  have hXO : Measurable fun b => X b O := hX.comp measurable_prodMk_right
  have hYO : Measurable fun b => Y b O := hY.comp measurable_prodMk_right
  have hHO : Measurable fun b => H b O := hH.comp measurable_prodMk_right
  have h2 := prob_gap_window (n := m + 1 + 1) (le_refl _) (by omega) hXO hYO (fun b => h0 b O)
    (fun b => hXY b O) (fun b => h1 b O) hHO
  have e1 := lint_eigD ((hHO.comp measurable_tl).indicator (measurableSet_winSet hXO hYO))
  have e2 := lint_eigD ((((((hYO.comp measurable_tl).pow_const 2).sub
    ((hXO.comp measurable_tl).pow_const 2)).const_mul (4 / 3)).ennreal_ofReal).mul
      (hHO.comp measurable_tl))
  exact (le_of_eq e1).trans (h2.trans (le_of_eq e2.symm))

lemma prob_window (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (q : ℝ) :
    eigO (m + 1 + 1 + 1) ({p | (tl p.1, p.2) ∈ Hw (m + 1) ε q} ∩ winP (Xc ε) (Yc ε)) ≤
      ENNReal.ofReal (6 * ε * (10 ^ 8 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) +
        6 * ε⁻¹ * eM ((m + 1 + 1 + 1 : ℕ) : ℝ) ε q) := by
  have hD0 : (0 : ℝ) < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  let H : (Fin (m + 1 + 1) → ℝ) → OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun b O =>
    (Hw (m + 1) ε q).indicator 1 (b, O)
  have hH : Measurable fun r : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => H r.1 r.2 :=
    measurable_one.indicator (measurableSet_Hw ε q)
  have hS : MeasurableSet ({p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      (tl p.1, p.2) ∈ Hw (m + 1) ε q} ∩ winP (Xc ε) (Yc ε)) :=
    (measurable_pairTl (measurableSet_Hw ε q)).inter
      (measurableSet_winP (measurable_Xc ε) (measurable_Yc ε))
  have h1 : eigO (m + 1 + 1 + 1)
      ({p | (tl p.1, p.2) ∈ Hw (m + 1) ε q} ∩ winP (Xc ε) (Yc ε)) ≤
      ∫⁻ p, (winP (Xc ε) (Yc ε)).indicator (fun p => H (tl p.1) p.2) p ∂eigO (m + 1 + 1 + 1) :=
    measure_le_ind hS fun p hp =>
      Set.indicator_of_mem (show (tl p.1, p.2) ∈ Hw (m + 1) ε q from hp) _
  have h2 := winP_le (X := Xc ε) (Y := Yc ε) (measurable_Xc (m := m + 1) ε) (measurable_Yc ε)
    (fun b O => le_min (le_max_right _ _) (by norm_num))
    (fun b O => min_le_min (max_le
      (by have h := abs_nonneg (Eb ε b O); linarith)
      (by have h := abs_nonneg (Eb ε b O); have h' := Ab_nonneg b O; linarith)) le_rfl)
    (fun b O => min_le_right _ _) hH
  have m1 : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2) :=
    measurable_wB.mul (measurable_Xp.pow_const 2).ennreal_ofReal
  have hE : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      Eb ε (tl p.1) p.2 := meas_tl (F := Eb ε) (measurable_Eb ε)
  have m2 : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2) :=
    (measurable_wV q).mul (hE.pow_const 2).ennreal_ofReal
  have hpt : ∀ᵐ p ∂eigO (m + 1 + 1 + 1),
      ENNReal.ofReal (4 / 3 * (Yc ε (tl p.1) p.2 ^ 2 - Xc ε (tl p.1) p.2 ^ 2)) *
        H (tl p.1) p.2 ≤
      ENNReal.ofReal (6 * ε) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2)) +
        ENNReal.ofReal (6 * ε⁻¹) * (wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2)) := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hw : (tl p.1, p.2) ∈ Hw (m + 1) ε q
    · have e1 : H (tl p.1) p.2 = 1 := Set.indicator_of_mem hw _
      have hV : tl p.1 ∈ BV (m + 1) q := hw.1
      rw [e1, mul_one, wB_mem hV.1, wV_mem hV, one_mul, one_mul,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := clip_sq (Ab_nonneg (tl p.1) p.2) (abs_nonneg (Eb ε (tl p.1) p.2)) hε hε4
      rw [sq_abs] at h3
      have h4 := pow_le_pow_left₀ (Ab_nonneg (tl p.1) p.2) (Ab_le_Xb (tl_ordPos hp) p.2) 2
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 6 * ε)
      refine h3.trans ?_
      linarith
    · have e1 : H (tl p.1) p.2 = 0 := Set.indicator_of_notMem hw _
      rw [e1, mul_zero]
      exact zero_le
  refine h1.trans (h2.trans ((lintegral_mono_ae hpt).trans ?_))
  have e1 : ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal (6 * ε) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2)) +
        ENNReal.ofReal (6 * ε⁻¹) * (wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2))
        ∂eigO (m + 1 + 1 + 1) =
      ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
        ENNReal.ofReal (6 * ε) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2))
          ∂eigO (m + 1 + 1 + 1) +
      ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
        ENNReal.ofReal (6 * ε⁻¹) * (wV q p * ENNReal.ofReal (Eb ε (tl p.1) p.2 ^ 2))
          ∂eigO (m + 1 + 1 + 1) := lintegral_add_right _ (m2.const_mul _)
  rw [e1, lintegral_const_mul _ m1, lintegral_const_mul _ m2,
    ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (eM_nonneg _ _ _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * ε),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * ε⁻¹)]
  exact add_le_add (mul_le_mul' le_rfl (X_moment_two hm)) (mul_le_mul' le_rfl (E_moment hm hε q))

/-! ### Small gap together with a small second gap -/

lemma exc_prob_SG {ε : ℝ} (hε : 0 ≤ ε) :
    eigO (m + 1 + 1 + 1) {p | tl p.1 ∈ SG ε} ≤ ENNReal.ofReal (16 * ε ^ 2) := by
  have hT : MeasurableSet {μ : Fin (m + 1 + 1 + 1) → ℝ | tl μ ∈ SG ε} :=
    measurable_tl (measurableSet_SG ε)
  have h1 : MeasurePreserving Prod.fst (eigO (m + 1 + 1 + 1)) (eigD (m + 1 + 1 + 1)) :=
    measurePreserving_fst
  have h2 : eigO (m + 1 + 1 + 1) {p | tl p.1 ∈ SG ε} =
      eigD (m + 1 + 1 + 1) {μ | tl μ ∈ SG ε} := h1.measure_preimage hT.nullMeasurableSet
  have h3 : eigD (m + 1 + 1 + 1) {μ | tl μ ∈ SG ε} =
      (Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN (m + 1 + 1 + 1))
        {G | (1 - ε) * eigG (le_refl (m + 1 + 1 + 1)) G (Fin.succ (Fin.succ 0)) ≤
          eigG (le_refl (m + 1 + 1 + 1)) G (Fin.succ 0)} :=
    Measure.map_apply (measurable_eigG (le_refl (m + 1 + 1 + 1))) hT
  rw [h2, h3]
  exact prob_second_gap (n := m + 1 + 1 + 1) (le_refl _) (by omega) hε

lemma prob_two_gaps (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    eigO (m + 1 + 1 + 1)
      ({p | tl p.1 ∈ BS (m + 1) ∩ SG ε} ∩ gapP fun b O => 8 * |Xb b O|) ≤
      ENNReal.ofReal (256 * 10 ^ 8 * ε / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hD0 : (0 : ℝ) < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have h4 := X_moment_four hm
  have h5 : eigO (m + 1 + 1 + 1) {p | tl p.1 ∈ SG ε} ≤ ENNReal.ofReal (16 * ε ^ 2) :=
    exc_prob_SG hε.le
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  let T : Set (Fin (m + 1 + 1) → ℝ) := BS (m + 1) ∩ SG ε
  have hTm : MeasurableSet T := (measurableSet_BS (m + 1)).inter (measurableSet_SG ε)
  have hSm : MeasurableSet {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      tl p.1 ∈ SG ε} := (measurable_tl.comp measurable_fst) (measurableSet_SG ε)
  let H : (Fin (m + 1 + 1) → ℝ) → OGrp (m + 1 + 1 + 1) → ℝ≥0∞ := fun b _ => T.indicator 1 b
  have hH : Measurable fun r : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => H r.1 r.2 :=
    (measurable_one.indicator hTm).comp measurable_fst
  have hX : Measurable fun r : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      8 * |Xb r.1 r.2| := (meas_abs measurable_Xb).const_mul 8
  have h1 : eigO (m + 1 + 1 + 1) ({p | tl p.1 ∈ T} ∩ gapP fun b O => 8 * |Xb b O|) ≤
      ∫⁻ p, (gapP fun b O => 8 * |Xb b O|).indicator (fun p => H (tl p.1) p.2) p
        ∂eigO (m + 1 + 1 + 1) :=
    measure_le_ind (((measurable_tl.comp measurable_fst) hTm).inter (measurableSet_gapP
      (X := fun b O => 8 * |Xb b O|) hX)) fun p hp =>
        Set.indicator_of_mem (show tl p.1 ∈ T from hp) _
  have h2 := gapP_le (X := fun b O => 8 * |Xb b O|) hX
    (fun b O => mul_nonneg (by norm_num) (abs_nonneg _)) hH
  set c : ℝ := 128 * D * ε / 10 ^ 8 with hc
  set e : ℝ := 8 * 10 ^ 8 / (D * ε) with he
  have hc0 : 0 ≤ c := by positivity
  have he0 : 0 ≤ e := by positivity
  let S : Set ((Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)) := {p | tl p.1 ∈ SG ε}
  have m1 : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have m2 : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => S.indicator (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p := measurable_one.indicator hSm
  have hpt : ∀ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal ((8 * |Xb (tl p.1) p.2|) ^ 2) * H (tl p.1) p.2 ≤
        ENNReal.ofReal c * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) +
          ENNReal.ofReal e * S.indicator (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p := by
    intro p
    by_cases hp : tl p.1 ∈ T
    · have e1 : H (tl p.1) p.2 = 1 := Set.indicator_of_mem hp _
      have e2 : S.indicator (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p = 1 :=
        Set.indicator_of_mem (show p ∈ S from hp.2) _
      rw [e1, e2, wB_mem hp.1, one_mul, mul_one, mul_one, ← ENNReal.ofReal_mul hc0,
        ← ENNReal.ofReal_add (mul_nonneg hc0 (by positivity)) he0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, sq_abs]
      set x := Xb (tl p.1) p.2
      have h6 : c * x ^ 4 + e - 8 ^ 2 * x ^ 2 =
          (4 * D * ε * x ^ 2 - 10 ^ 8) ^ 2 * 8 / (10 ^ 8 * (D * ε)) := by
        rw [hc, he]
        field_simp <;> ring
      have h7 : 0 ≤ (4 * D * ε * x ^ 2 - 10 ^ 8) ^ 2 * 8 / (10 ^ 8 * (D * ε)) := by positivity
      linarith
    · have e1 : H (tl p.1) p.2 = 0 := Set.indicator_of_notMem hp _
      rw [e1, mul_zero]
      exact zero_le
  refine h1.trans (h2.trans ((lintegral_mono hpt).trans ?_))
  have e1 : ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal c * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) +
        ENNReal.ofReal e * S.indicator (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p ∂eigO (m + 1 + 1 + 1) =
      ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
        ENNReal.ofReal c * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) ∂eigO (m + 1 + 1 + 1) +
      ∫⁻ p, ENNReal.ofReal e * S.indicator (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p ∂eigO (m + 1 + 1 + 1) :=
    lintegral_add_right _ (m2.const_mul _)
  have e2 : ∫⁻ p, S.indicator (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p ∂eigO (m + 1 + 1 + 1) =
      eigO (m + 1 + 1 + 1) S := lintegral_indicator_one hSm
  rw [e1, lintegral_const_mul _ m1, lintegral_const_mul _ m2, e2]
  refine (add_le_add (mul_le_mul' le_rfl h4) (mul_le_mul' le_rfl h5)).trans ?_
  rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul he0,
    ← ENNReal.ofReal_add (mul_nonneg hc0 (by positivity)) (mul_nonneg he0 (by positivity))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hc, he]
  field_simp <;> ring

/-! ### The sum -/

/-- The bound for `P(excF)`. -/
noncomputable def excR (D ε u : ℝ) : ℝ :=
  ((Real.exp (-D / 4) + 2 * D * Real.exp (-(D * u ^ 2) / 8)) +
    (10 ^ 16 / D ^ 2 / (1 / 10000 / (1 + Real.log D)) ^ 4 + 10 ^ 16 / D ^ 2 / (ε / 100) ^ 4)) +
  ((256 * 10 ^ 8 * ε / D + 2 * D * Real.exp (-(D * u ^ 2) / 8)) +
    (16 * eM D ε (u + 36 / D) + (6 * ε * (10 ^ 8 / D) + 6 * ε⁻¹ * eM D ε (u + 36 / D))))

theorem prob_excF (hm : 1 ≤ m) {ε u : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hu : 0 < u)
    (hu1 : u ≤ 1 / 100) :
    (eigO (m + 1 + 1 + 1) (excF m ε u)).toReal ≤ excR ((m + 1 + 1 + 1 : ℕ) : ℝ) ε u := by
  have hD0 : (0 : ℝ) < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have hD1 : (1 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
    have h : 1 ≤ m + 1 + 1 + 1 := by omega
    exact_mod_cast h
  have hL : 0 < 1 + Real.log ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
    have h := Real.log_nonneg hD1
    linarith
  have a1 := eigO_norm (m + 1)
  have a2 := eigO_diag (d := m + 1 + 1 + 1) (Nat.succ_pos _) hu (by linarith)
  have a3 := prob_X_large hm (a := 1 / 10000 / (1 + Real.log ((m + 1 + 1 + 1 : ℕ) : ℝ)))
    (by positivity)
  have a4 := prob_X_large hm (a := ε / 100) (by positivity)
  have a5 := prob_two_gaps hm hε
  have a7 := prob_E_large hm hε (u + 36 / ((m + 1 + 1 + 1 : ℕ) : ℝ))
  have a8 := prob_window hm hε hε4 (u + 36 / ((m + 1 + 1 + 1 : ℕ) : ℝ))
  have a2' : eigO (m + 1 + 1 + 1) {p | ∃ i, 1 / 100 ≤ |Wp p i i - 1|} ≤
      ENNReal.ofReal (2 * ((m + 1 + 1 + 1 : ℕ) : ℝ) *
        Real.exp (-(((m + 1 + 1 + 1 : ℕ) : ℝ) * u ^ 2) / 8)) :=
    (measure_mono fun p hp => hp.imp fun i hi => hu1.trans hi).trans a2
  have hM := eM_nonneg ((m + 1 + 1 + 1 : ℕ) : ℝ) ε (u + 36 / ((m + 1 + 1 + 1 : ℕ) : ℝ))
  have h : eigO (m + 1 + 1 + 1) (excF m ε u) ≤ _ :=
    (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add a1 a2'))
        ((measure_union_le _ _).trans (add_le_add a3 a4))))
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add a5 a2))
        ((measure_union_le _ _).trans (add_le_add a7 a8)))))
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  set M : ℝ := eM D ε (u + 36 / D) with hMd
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  refine (ENNReal.toReal_le_of_le_ofReal ?_ h).trans (le_of_eq rfl)
  positivity

/-! ### Its size -/

/-- The constant of the lower-order term. -/
noncomputable def excK (ε : ℝ) : ℝ :=
  32 + 4 * (5040 * 8 ^ 7) + 1296 * 10 ^ 32 + 10 ^ 24 / ε ^ 4 +
    (16 + 6 * ε⁻¹) * (2400 * (2 * 10 ^ 8 + 37 ^ 4 + 10 ^ 16 / ε ^ 2))

lemma exp_neg_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-x) ≤ (n.factorial : ℝ) / x ^ n := by
  have h1 := Real.pow_div_factorial_le_exp x hx.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h1
  rw [le_div_iff₀ (by positivity)]
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-x) * x ^ n ≤ Real.exp (-x) * (Real.exp x * n.factorial) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = n.factorial := by rw [← mul_assoc, h2, one_mul]

lemma log_four {y : ℝ} (hy : 1 ≤ y) : (1 + Real.log (y ^ 3)) ^ 4 ≤ 1296 * y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hL : 0 ≤ Real.log y := Real.log_nonneg hy
  have h1 : Real.log (y ^ 3) = 3 * Real.log y := by
    rw [Real.log_pow]
    norm_num
  have h2 : 1 + 3 * Real.log y ≤ 6 * Real.exp (Real.log y / 2) := by
    have h := Real.add_one_le_exp (Real.log y / 2)
    linarith
  have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 3 * Real.log y) h2 4
  have h4 : (6 * Real.exp (Real.log y / 2)) ^ 4 = 1296 * y ^ 2 := by
    have h5 : Real.exp (Real.log y / 2) ^ 2 = y := by
      rw [← Real.exp_nat_mul]
      have h6 : ((2 : ℕ) : ℝ) * (Real.log y / 2) = Real.log y := by
        push_cast
        ring
      rw [h6, Real.exp_log hy0]
    have h7 : (6 * Real.exp (Real.log y / 2)) ^ 4 =
        1296 * (Real.exp (Real.log y / 2) ^ 2) ^ 2 := by ring
    rw [h7, h5]
  rw [h1, ← h4]
  exact h3

/-- `D · eM ≤ const / y`. -/
lemma eM_size {ε y : ℝ} (hε : 0 < ε) (hy : 1 ≤ y) :
    y ^ 3 * eM (y ^ 3) ε (y⁻¹ + 36 / y ^ 3) ≤
      2400 * (2 * 10 ^ 8 + 37 ^ 4 + 10 ^ 16 / ε ^ 2) / y := by
  have hy0 : 0 < y := by linarith
  have h13 : y ≤ y ^ 3 := le_self_pow₀ hy (by norm_num)
  have hinv : 1 / y ^ 3 ≤ 1 / y := one_div_le_one_div_of_le hy0 h13
  have hq : y⁻¹ + 36 / y ^ 3 ≤ 37 / y := by
    have e1 : 36 / y ^ 3 = 36 * (1 / y ^ 3) := by ring
    have e2 : 37 / y = y⁻¹ + 36 * (1 / y) := by
      rw [inv_eq_one_div]
      ring
    rw [e1, e2]
    linarith
  have hq4 := pow_le_pow_left₀ (by positivity : 0 ≤ y⁻¹ + 36 / y ^ 3) hq 4
  have k1 : y ^ 3 * (2 * 10 ^ 8 / (y ^ 3) ^ 2) ≤ 2 * 10 ^ 8 * (1 / y) := by
    have e : y ^ 3 * (2 * 10 ^ 8 / (y ^ 3) ^ 2) = 2 * 10 ^ 8 * (1 / y ^ 3) := by
      field_simp <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have k2 : y ^ 3 * (y⁻¹ + 36 / y ^ 3) ^ 4 ≤ 37 ^ 4 * (1 / y) := by
    have e : y ^ 3 * (37 / y) ^ 4 = 37 ^ 4 * (1 / y) := by
      field_simp <;> ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hq4 (by positivity)
  have k3 : y ^ 3 * (10 ^ 16 / (ε ^ 2 * (y ^ 3) ^ 2)) ≤ 10 ^ 16 / ε ^ 2 * (1 / y) := by
    have e : y ^ 3 * (10 ^ 16 / (ε ^ 2 * (y ^ 3) ^ 2)) = 10 ^ 16 / ε ^ 2 * (1 / y ^ 3) := by
      field_simp <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have e1 : y ^ 3 * eM (y ^ 3) ε (y⁻¹ + 36 / y ^ 3) =
      2400 * (y ^ 3 * (2 * 10 ^ 8 / (y ^ 3) ^ 2) + y ^ 3 * (y⁻¹ + 36 / y ^ 3) ^ 4 +
        y ^ 3 * (10 ^ 16 / (ε ^ 2 * (y ^ 3) ^ 2))) := by
    unfold eM
    ring
  have e2 : 2400 * (2 * 10 ^ 8 + 37 ^ 4 + 10 ^ 16 / ε ^ 2) / y =
      2400 * (2 * 10 ^ 8 * (1 / y) + 37 ^ 4 * (1 / y) + 10 ^ 16 / ε ^ 2 * (1 / y)) := by ring
  rw [e1, e2]
  linarith

/-- `d · P(excF) ≤ 3 · 10¹⁰ ε + K(ε) / d^(1/3)`. -/
theorem excR_size {ε y : ℝ} (hε : 0 < ε) (hy : 1 ≤ y) :
    y ^ 3 * excR (y ^ 3) ε y⁻¹ ≤ 3 * 10 ^ 10 * ε + excK ε / y := by
  have hy0 : 0 < y := by linarith
  have h13 : y ≤ y ^ 3 := le_self_pow₀ hy (by norm_num)
  have hinv : 1 / y ^ 3 ≤ 1 / y := one_div_le_one_div_of_le hy0 h13
  have hL : 0 ≤ Real.log (y ^ 3) := Real.log_nonneg (one_le_pow₀ hy)
  have t1 : y ^ 3 * Real.exp (-y ^ 3 / 4) ≤ 32 * (1 / y) := by
    have h := exp_neg_le (x := y ^ 3 / 4) (by positivity) 2
    have e0 : -y ^ 3 / 4 = -(y ^ 3 / 4) := by ring
    have e : y ^ 3 * (((2 : ℕ).factorial : ℝ) / (y ^ 3 / 4) ^ 2) = 32 * (1 / y ^ 3) := by
      rw [Nat.factorial_two]
      push_cast
      field_simp <;> ring
    rw [e0]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have t2 : y ^ 3 * (2 * y ^ 3 * Real.exp (-(y ^ 3 * y⁻¹ ^ 2) / 8)) ≤
      2 * (5040 * 8 ^ 7) * (1 / y) := by
    have h := exp_neg_le (x := y / 8) (by positivity) 7
    have e0 : -(y ^ 3 * y⁻¹ ^ 2) / 8 = -(y / 8) := by
      field_simp <;> ring
    have hf : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf] at h
    have e : y ^ 3 * (2 * y ^ 3 * (5040 / (y / 8) ^ 7)) = 2 * (5040 * 8 ^ 7) * (1 / y) := by
      field_simp <;> ring
    rw [e0, ← e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
  have t3 : y ^ 3 * (10 ^ 16 / (y ^ 3) ^ 2 / (1 / 10000 / (1 + Real.log (y ^ 3))) ^ 4) ≤
      1296 * 10 ^ 32 * (1 / y) := by
    have hL1 : 0 < 1 + Real.log (y ^ 3) := by linarith
    have h := log_four hy
    set l := 1 + Real.log (y ^ 3) with hl
    have e : y ^ 3 * (10 ^ 16 / (y ^ 3) ^ 2 / (1 / 10000 / l) ^ 4) =
        10 ^ 32 / y ^ 3 * l ^ 4 := by
      field_simp <;> ring
    have e2 : 10 ^ 32 / y ^ 3 * (1296 * y ^ 2) = 1296 * 10 ^ 32 * (1 / y) := by
      field_simp <;> ring
    rw [e, ← e2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have t4 : y ^ 3 * (10 ^ 16 / (y ^ 3) ^ 2 / (ε / 100) ^ 4) ≤ 10 ^ 24 / ε ^ 4 * (1 / y) := by
    have e : y ^ 3 * (10 ^ 16 / (y ^ 3) ^ 2 / (ε / 100) ^ 4) = 10 ^ 24 / ε ^ 4 * (1 / y ^ 3) := by
      field_simp <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have t5 : y ^ 3 * (256 * 10 ^ 8 * ε / y ^ 3) = 256 * 10 ^ 8 * ε := by
    field_simp <;> ring
  have t6 : y ^ 3 * (6 * ε * (10 ^ 8 / y ^ 3)) = 6 * 10 ^ 8 * ε := by
    field_simp <;> ring
  have hM := eM_size hε hy
  set M := eM (y ^ 3) ε (y⁻¹ + 36 / y ^ 3) with hMd
  have t7 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 16 + 6 * ε⁻¹)
  have e1 : y ^ 3 * excR (y ^ 3) ε y⁻¹ =
      y ^ 3 * Real.exp (-y ^ 3 / 4) +
      2 * (y ^ 3 * (2 * y ^ 3 * Real.exp (-(y ^ 3 * y⁻¹ ^ 2) / 8))) +
      y ^ 3 * (10 ^ 16 / (y ^ 3) ^ 2 / (1 / 10000 / (1 + Real.log (y ^ 3))) ^ 4) +
      y ^ 3 * (10 ^ 16 / (y ^ 3) ^ 2 / (ε / 100) ^ 4) +
      y ^ 3 * (256 * 10 ^ 8 * ε / y ^ 3) + y ^ 3 * (6 * ε * (10 ^ 8 / y ^ 3)) +
      (16 + 6 * ε⁻¹) * (y ^ 3 * M) := by
    unfold excR
    rw [← hMd]
    ring
  have e2 : excK ε / y = 32 * (1 / y) + 2 * (2 * (5040 * 8 ^ 7) * (1 / y)) +
      1296 * 10 ^ 32 * (1 / y) + 10 ^ 24 / ε ^ 4 * (1 / y) +
      (16 + 6 * ε⁻¹) * (2400 * (2 * 10 ^ 8 + 37 ^ 4 + 10 ^ 16 / ε ^ 2) / y) := by
    unfold excK
    ring
  rw [e1, e2, t5, t6]
  linarith

end B301Sharp

#print axioms B301Sharp.E_moment
#print axioms B301Sharp.prob_window
#print axioms B301Sharp.prob_excF
#print axioms B301Sharp.excR_size
