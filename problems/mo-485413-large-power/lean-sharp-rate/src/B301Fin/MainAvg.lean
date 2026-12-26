/- F4, "inserting C5", part 1: averages over `b = (μ₂, μ₃, …)` with and without the factor `κ`
(`κ ≤ 1`, bridge B3), and the probability of the complement of `B = {‖W‖ ≤ 36}` (bridge C1).
No open hypotheses. -/
import B301Lim.Limit
import B301Sharp.Tilde
import B301Sharp.NormTail

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace B301Fin

open B301Sharp

variable {m : ℕ}

/-! ### Averages over `b = (μ₂, μ₃, …)` -/

/-- `κ(b)` times the marginal weight. -/
noncomputable def kw (b : Fin (m + 1) → ℝ) : ℝ≥0∞ := ENNReal.ofReal (kapW (-1 / 2) b)

lemma measurable_kw : Measurable (kw : (Fin (m + 1) → ℝ) → ℝ≥0∞) := by
  have h1 : Measurable fun b : Fin (m + 1) → ℝ => wishG (-1 / 2) b (b 0) := by
    unfold wishG
    fun_prop
  have h2 : Measurable fun b : Fin (m + 1) → ℝ => b 0 ^ 2 / 2 :=
    ((measurable_hd (m := m)).pow_const 2).div_const 2
  exact ENNReal.measurable_ofReal.comp (h2.mul (h1.mul (measurable_wishW _)))

/-- `E[κ F]` for a function `F` of `b`. -/
noncomputable def kE (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  wishC (m + 1 + 1) (m + 1 + 1) * ∫⁻ b in ordPos (m + 1), kw b * F b

/-- `E[F]` for a function `F` of `b`. -/
noncomputable def pE (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  wishC (m + 1 + 1) (m + 1 + 1) * ∫⁻ μ in ordPos (m + 1 + 1),
    ENNReal.ofReal (wishW ((((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ) - 1) / 2) μ) *
      F (tl μ)

lemma kE_mono {F G : (Fin (m + 1) → ℝ) → ℝ≥0∞} (h : ∀ b ∈ ordPos (m + 1), F b ≤ G b) :
    kE F ≤ kE G :=
  mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun b hb =>
    mul_le_mul' le_rfl (h b hb))

lemma kE_mul {a : ℝ≥0∞} (ha : a ≠ ∞) (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) :
    kE (fun b => a * F b) = a * kE F := by
  have h : ∫⁻ b in ordPos (m + 1), kw b * (a * F b) =
      a * ∫⁻ b in ordPos (m + 1), kw b * F b :=
    (lintegral_congr fun b => mul_left_comm (kw b) a (F b)).trans
      (lintegral_const_mul' a (fun b => kw b * F b) ha)
  unfold kE
  rw [h, mul_left_comm]

lemma kE_add (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) {G : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    kE (fun b => F b + G b) = kE F + kE G := by
  have hm : Measurable fun b : Fin (m + 1) → ℝ => kw b * G b := measurable_kw.mul hG
  have h : ∫⁻ b in ordPos (m + 1), kw b * (F b + G b) =
      (∫⁻ b in ordPos (m + 1), kw b * F b) + ∫⁻ b in ordPos (m + 1), kw b * G b := by
    simp only [mul_add]
    exact lintegral_add_right (μ := (volume : Measure (Fin (m + 1) → ℝ)).restrict (ordPos (m + 1)))
      (fun b => kw b * F b) hm
  unfold kE
  rw [h, mul_add]

/-- `κ ≤ 1`. -/
lemma kE_le {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) : kE F ≤ pE F := by
  have hp : (((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ) - 1) / 2 = -1 / 2 := by
    rw [sub_self, zero_sub]
  unfold pE
  rw [hp]
  exact mul_le_mul' le_rfl (kap_le_one (by norm_num : (-1 / 2 : ℝ) ≤ 0) hF)

lemma pE_eq {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    pE F = ∫⁻ G, F (tl (eigG (le_refl (m + 1 + 1)) G))
      ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN (m + 1 + 1)) :=
  (eigenvalue_density (le_refl (m + 1 + 1)) (F := fun μ => F (tl μ))
    (hF.comp measurable_tl)).symm

lemma kapM_eq_kE (m : ℕ) : B301Lim.kapM m = kE fun _ : Fin (m + 1) → ℝ => 1 := by
  have h : ∫⁻ b in ordPos (m + 1), kw b = ∫⁻ b in ordPos (m + 1), kw b * 1 :=
    lintegral_congr fun b => (mul_one (kw b)).symm
  exact congrArg (fun q : ℝ≥0∞ => wishC (m + 1 + 1) (m + 1 + 1) * q) h

lemma kapM_le_one (m : ℕ) : B301Lim.kapM m ≤ 1 := by
  have h1 : ∫⁻ _G : Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ, (1 : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN (m + 1 + 1)) = 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  have hc : Measurable fun _ : Fin (m + 1) → ℝ => (1 : ℝ≥0∞) := measurable_const
  rw [kapM_eq_kE]
  exact (kE_le hc).trans ((pE_eq hc).trans h1).le

/-! ### The event `B` -/

/-- The indicators of `B` and of its complement. -/
noncomputable def iB (b : Fin (m + 1) → ℝ) : ℝ≥0∞ := (BS m).indicator 1 b

noncomputable def iC (b : Fin (m + 1) → ℝ) : ℝ≥0∞ := (BS m)ᶜ.indicator 1 b

lemma measurable_iB : Measurable (iB : (Fin (m + 1) → ℝ) → ℝ≥0∞) :=
  measurable_one.indicator (measurableSet_BS m)

lemma measurable_iC : Measurable (iC : (Fin (m + 1) → ℝ) → ℝ≥0∞) :=
  measurable_one.indicator (measurableSet_BS m).compl

/-- `P(Bᶜ) ≤ e^{-d/4}`. -/
lemma pE_iC (m : ℕ) : pE (iC : (Fin (m + 1) → ℝ) → ℝ≥0∞) ≤
    ENNReal.ofReal (Real.exp (-((m + 1 + 1 : ℕ) : ℝ) / 4)) := by
  let T : Set (Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ) :=
    {G | ∃ j, 36 * ((m + 1 + 1 : ℕ) : ℝ) < specL (gramS G) j}
  have hpt : ∀ G : Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ,
      iC (tl (eigG (le_refl (m + 1 + 1)) G)) ≤ T.indicator (fun _ => (1 : ℝ≥0∞)) G := by
    intro G
    by_cases h : tl (eigG (le_refl (m + 1 + 1)) G) ∈ (BS m)ᶜ
    · have hG : G ∈ T := by
        by_contra hc
        have h2 : ∀ j, tl (eigG (le_refl (m + 1 + 1)) G) j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ) := by
          intro j
          by_contra hj
          have h3 : ∃ j, 36 * ((m + 1 + 1 : ℕ) : ℝ) < specL (gramS G) j :=
            ⟨Fin.castLE (le_refl (m + 1 + 1)) (Fin.rev j.succ), not_le.1 hj⟩
          exact hc h3
        exact h h2
      rw [Set.indicator_of_mem hG]
      exact (Set.indicator_of_mem h (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞)).le
    · have h2 : iC (tl (eigG (le_refl (m + 1 + 1)) G)) = 0 := Set.indicator_of_notMem h _
      rw [h2]
      exact bot_le
  rw [pE_eq measurable_iC]
  refine (lintegral_mono hpt).trans ((lintegral_indicator_const_le T 1).trans ?_)
  rw [one_mul]
  exact norm_tail (Nat.succ_pos (m + 1))

end B301Fin

#print axioms B301Fin.kapM_le_one
#print axioms B301Fin.pE_iC
