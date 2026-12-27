/- PORT to Lean 4.34.1 of `B301Sharp/GapLaw.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridges B1 and B2 for the Gaussian matrix itself: `gap_le_sq`, `gap_window` and `second_gap_le`
transferred from the eigenvalue weight to the ordered eigenvalues of `XᵀX`, through
`eigenvalue_density`. The exponent `(n - k - 1)/2` is `≤ 0` exactly when `n ≤ k + 1`; the case
`n = k` is the one of the paper. -/
import B301Sharp.Gap2
import B301Sharp.EigLaw

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n k m : ℕ}

/-- The ordered eigenvalues of the Gram sum. -/
noncomputable def eigG (h : k ≤ n) (G : Fin k → Fin n → ℝ) : Fin k → ℝ := eigTop h (gramS G)

lemma measurable_eigG (h : k ≤ n) : Measurable (eigG h : (Fin k → Fin n → ℝ) → Fin k → ℝ) := by
  have hE : Measurable fun M : Fin n → Fin n → ℝ => eigTop h (Matrix.of M) :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (Fin.castLE h (Fin.rev i))).comp measurable_specL
  have hG : Measurable fun G : Fin k → Fin n → ℝ => fun i j : Fin n => ∑ l, G l i * G l j := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    fun_prop
  have h1 : (eigG h : (Fin k → Fin n → ℝ) → Fin k → ℝ) =
      fun G => eigTop h (Matrix.of fun i j : Fin n => ∑ l, G l i * G l j) := by
    funext G
    refine congrArg (eigTop h) ?_
    ext i j
    exact gramS_apply G i j
  rw [h1]
  exact hE.comp hG

lemma expo_nonpos (h : n ≤ k + 1) : ((n : ℝ) - k - 1) / 2 ≤ 0 := by
  have h1 : (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h
  linarith

/-- The eigenvalue density on an event. -/
lemma eig_event (h : k ≤ n) {T : Set (Fin k → ℝ)} (hT : MeasurableSet T)
    {K : (Fin k → ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ G, T.indicator K (eigG h G) ∂(Measure.pi fun _ : Fin k => gaussN n) =
      wishC n k * ∫⁻ a in ordPos k ∩ T,
        ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * K a := by
  refine (eigenvalue_density h (hK.indicator hT)).trans ?_
  refine congrArg (fun q : ℝ≥0∞ => wishC n k * q) ?_
  have h2 : ∀ a : Fin k → ℝ, ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) *
      T.indicator K a =
      T.indicator (fun a => ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * K a) a := by
    intro a
    by_cases ha : a ∈ T
    · rw [Set.indicator_of_mem ha K, Set.indicator_of_mem ha
        (fun a => ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * K a)]
    · rw [Set.indicator_of_notMem ha K, Set.indicator_of_notMem ha
        (fun a => ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * K a), mul_zero]
  refine (lintegral_congr h2).trans ?_
  rw [setLIntegral_indicator hT
    (fun a => ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * K a), Set.inter_comm]

/-- Any inequality between weights transfers to the Gaussian matrix. -/
lemma eig_transfer (h : k ≤ n) {T : Set (Fin k → ℝ)} (hT : MeasurableSet T)
    {K L : (Fin k → ℝ) → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L)
    (hKL : ∫⁻ a in ordPos k ∩ T, ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * K a ≤
      ∫⁻ a in ordPos k, ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) a) * L a) :
    ∫⁻ G, T.indicator K (eigG h G) ∂(Measure.pi fun _ : Fin k => gaussN n) ≤
      ∫⁻ G, L (eigG h G) ∂(Measure.pi fun _ : Fin k => gaussN n) := by
  refine (eig_event h hT hK).le.trans (le_trans ?_ (eigenvalue_density h hL).symm.le)
  exact mul_le_mul' le_rfl hKL

/-- **Lemma 3(a) for the matrix.** `E[1{gap ≤ X} H] ≤ E[X² H]`, with `X`, `H` functions of all
eigenvalues but the smallest. -/
theorem prob_gap_le (h : m + 1 + 1 ≤ n) (hn : n ≤ m + 1 + 1 + 1) {X : (Fin (m + 1) → ℝ) → ℝ}
    (hX : Measurable X) (h0 : ∀ b, 0 ≤ X b) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ G, (gapSet X).indicator (fun a => H (tl a)) (eigG h G)
        ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN n) ≤
      ∫⁻ G, ENNReal.ofReal (X (tl (eigG h G)) ^ 2) * H (tl (eigG h G))
        ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN n) := by
  have hL : Measurable fun b : Fin (m + 1) → ℝ => ENNReal.ofReal (X b ^ 2) * H b :=
    (hX.pow_const 2).ennreal_ofReal.mul hH
  exact eig_transfer h (measurableSet_gapSet hX) (K := fun a => H (tl a))
    (L := fun a => ENNReal.ofReal (X (tl a) ^ 2) * H (tl a)) (hH.comp measurable_tl)
    (hL.comp measurable_tl) (gap_le_sq (expo_nonpos hn) hX h0 hH)

/-- **Lemma 3(a), density form, for the matrix.** -/
theorem prob_gap_window (h : m + 1 + 1 ≤ n) (hn : n ≤ m + 1 + 1 + 1)
    {X Y : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X) (hY : Measurable Y) (h0 : ∀ b, 0 ≤ X b)
    (hXY : ∀ b, X b ≤ Y b) (h1 : ∀ b, Y b ≤ 1 / 2) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ G, (winSet X Y).indicator (fun a => H (tl a)) (eigG h G)
        ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN n) ≤
      ∫⁻ G, ENNReal.ofReal (4 / 3 * (Y (tl (eigG h G)) ^ 2 - X (tl (eigG h G)) ^ 2)) *
        H (tl (eigG h G)) ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN n) := by
  have hL : Measurable fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 / 3 * (Y b ^ 2 - X b ^ 2)) * H b :=
    (((hY.pow_const 2).sub (hX.pow_const 2)).const_mul (4 / 3)).ennreal_ofReal.mul hH
  exact eig_transfer h (measurableSet_winSet hX hY) (K := fun a => H (tl a))
    (L := fun a => ENNReal.ofReal (4 / 3 * (Y (tl a) ^ 2 - X (tl a) ^ 2)) * H (tl a))
    (hH.comp measurable_tl) (hL.comp measurable_tl)
    (gap_window (expo_nonpos hn) hX hY h0 hXY h1 hH)

/-- **Lemma 3(b) for the matrix.** `P(μ₂ ≥ (1 - ε) μ₃) ≤ 16 ε²`. -/
theorem prob_second_gap (h : m + 1 + 1 + 1 ≤ n) (hn : n ≤ m + 1 + 1 + 1 + 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN n)
        {G | (1 - ε) * eigG h G (Fin.succ (Fin.succ 0)) ≤ eigG h G (Fin.succ 0)} ≤
      ENNReal.ofReal (16 * ε ^ 2) := by
  let P : Measure (Fin (m + 1 + 1 + 1) → Fin n → ℝ) := Measure.pi fun _ => gaussN n
  let R : Set (Fin (m + 1 + 1) → ℝ) := gapSet fun _ : Fin (m + 1) → ℝ => ε
  let T : Set (Fin (m + 1 + 1 + 1) → ℝ) := tl ⁻¹' R
  have hT : MeasurableSet T := measurable_tl (measurableSet_gapSet measurable_const)
  have hK : Measurable fun _ : Fin (m + 1 + 1 + 1) → ℝ => (1 : ℝ≥0∞) := measurable_const
  have hTK : Measurable (T.indicator fun _ : Fin (m + 1 + 1 + 1) → ℝ => (1 : ℝ≥0∞)) :=
    hK.indicator hT
  have h1 := second_gap_le (expo_nonpos hn) hε
    (H := fun _ : Fin (m + 1) → ℝ => (1 : ℝ≥0∞)) measurable_const
  have h2 : ∫⁻ G, T.indicator (fun _ => (1 : ℝ≥0∞)) (eigG h G) ∂P ≤ ENNReal.ofReal (16 * ε ^ 2) *
      ∫⁻ _G : Fin (m + 1 + 1 + 1) → Fin n → ℝ, (1 : ℝ≥0∞) ∂P := by
    refine (eigenvalue_density h hTK).le.trans ?_
    have h5 : ∀ a : Fin (m + 1 + 1 + 1) → ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) a =
        R.indicator (fun _ => (1 : ℝ≥0∞)) (tl a) := by
      intro a
      by_cases ha : tl a ∈ R
      · have ha' : a ∈ T := ha
        rw [Set.indicator_of_mem ha' (fun _ => (1 : ℝ≥0∞)),
          Set.indicator_of_mem ha (fun _ => (1 : ℝ≥0∞))]
      · have ha' : a ∉ T := ha
        rw [Set.indicator_of_notMem ha' (fun _ => (1 : ℝ≥0∞)),
          Set.indicator_of_notMem ha (fun _ => (1 : ℝ≥0∞))]
    simp only [h5]
    refine le_trans (mul_le_mul' le_rfl h1) (le_of_eq ?_)
    rw [mul_left_comm]
    exact congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal (16 * ε ^ 2) * q)
      (eigenvalue_density h hK).symm
  have h3 : ∫⁻ _G : Fin (m + 1 + 1 + 1) → Fin n → ℝ, (1 : ℝ≥0∞) ∂P = 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [h3, mul_one] at h2
  let S : Set (Fin (m + 1 + 1 + 1) → Fin n → ℝ) := (eigG h) ⁻¹' T
  have hS : MeasurableSet S := measurable_eigG h hT
  have h4 : ∀ G : Fin (m + 1 + 1 + 1) → Fin n → ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) G =
      T.indicator (fun _ => (1 : ℝ≥0∞)) (eigG h G) := by
    intro G
    by_cases hG : eigG h G ∈ T
    · have hG' : G ∈ S := hG
      rw [Set.indicator_of_mem hG' (fun _ => (1 : ℝ≥0∞)),
        Set.indicator_of_mem hG (fun _ => (1 : ℝ≥0∞))]
    · have hG' : G ∉ S := hG
      rw [Set.indicator_of_notMem hG' (fun _ => (1 : ℝ≥0∞)),
        Set.indicator_of_notMem hG (fun _ => (1 : ℝ≥0∞))]
  have h6 : ∫⁻ G, S.indicator (fun _ => (1 : ℝ≥0∞)) G ∂P = P S := by
    rw [lintegral_indicator_const hS (1 : ℝ≥0∞), one_mul]
  change P S ≤ ENNReal.ofReal (16 * ε ^ 2)
  rw [← h6, lintegral_congr h4]
  exact h2

end B301Sharp

#print axioms B301Sharp.prob_gap_le
#print axioms B301Sharp.prob_gap_window
#print axioms B301Sharp.prob_second_gap
