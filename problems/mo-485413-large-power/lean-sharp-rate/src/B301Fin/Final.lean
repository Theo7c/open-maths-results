/- Closing half of F4, part 4. CONDITIONAL ASSEMBLY. Every theorem with the hypotheses `MainLower` and
`MainUpper` is conditional: it is NOT the 1/d theorem while either input is unproved. -/
import B301Fin.Events
import B301Fin.Limits
import B301Fin.Inputs
import B301Sharp.ConstantIntegral

open MeasureTheory Filter Topology
open OMA.S_mo_485413_large_power B301Angle B301Sharp

namespace B301Fin

/-- `c* = (1/3) E[(χ²₅/(1+χ²₅))²]`. -/
noncomputable def cStar : ℝ := 1 / 3 * ∫ y, (y / (1 + y)) ^ 2 ∂chiSq5

/-! ### Without hypotheses -/

lemma half_cStar : cStar / 2 =
    1 / 4 - 2 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2) := by
  have h : cStar = 1 / 2 - 4 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2) := sharp_constant
  rw [h]
  ring

lemma half_cStar_pos : 0 < cStar / 2 := by
  rw [half_cStar]
  exact sharp_constant_pos

/-- `(4/3) E κ_d → c*`. -/
lemma tendsto_main : Tendsto (fun d : ℕ => 4 / 3 * (B301Lim.kapM (d - 2)).toReal) atTop
    (𝓝 cStar) := by
  have h := B301Lim.tendsto_kapM_toReal.const_mul (4 / 3 : ℝ)
  have h1 : (4 / 3 : ℝ) * (1 / 4 * ∫ Y, (Y / (1 + Y)) ^ 2 ∂chiSq5) = cStar := by
    unfold cStar
    ring
  rw [h1] at h
  exact h

lemma scaled_le : ∀ᶠ d : ℕ in atTop, (d : ℝ) * (law d (NonrealSet d)).toReal ≤
    (d : ℝ) * (1 - (law d (GoodSet d)).toReal) := by
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact mul_le_mul_of_nonneg_left (nonreal_le hd) (Nat.cast_nonneg d)

/-- The limits for the two events give the limit for `F`. -/
theorem fail_of_events {c : ℝ}
    (hN : Tendsto (fun d : ℕ => (d : ℝ) * (law d (NonrealSet d)).toReal) atTop (𝓝 c))
    (hG : Tendsto (fun d : ℕ => (d : ℝ) * (1 - (law d (GoodSet d)).toReal)) atTop (𝓝 c)) :
    Tendsto (fun d : ℕ => (d : ℝ) * (failLimsup d).toReal) atTop (𝓝 (c / 2)) := by
  have h := hG.sub (hN.div_const 2)
  have h1 : c - c / 2 = c / 2 := by ring
  rw [h1] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [failLimsup_good hd]
  ring

/-- Converse check: the two limits of Theorem 1 give back both inputs, so the inputs ask for nothing
more than Theorem 1 itself. -/
theorem inputs_of_limits
    (hN : Tendsto (fun d : ℕ => (d : ℝ) * (law d (NonrealSet d)).toReal) atTop (𝓝 cStar))
    (hG : Tendsto (fun d : ℕ => (d : ℝ) * (1 - (law d (GoodSet d)).toReal)) atTop (𝓝 cStar)) :
    MainLower ∧ MainUpper := by
  constructor
  · refine ⟨1, zero_le_one, fun ε hε _ => ?_⟩
    filter_upwards [eps_of_tendsto hN tendsto_main hε] with d hd
    linarith [(abs_le.1 hd).1]
  · refine ⟨1, zero_le_one, fun ε hε _ => ?_⟩
    filter_upwards [eps_of_tendsto hG tendsto_main hε] with d hd
    linarith [(abs_le.1 hd).2]

/-! ### Conditional on the two open inputs -/

/-- CONDITIONAL. The three limits of Theorem 1, from the two open inputs. -/
theorem conditional_limits (hL : MainLower) (hU : MainUpper) :
    Tendsto (fun d : ℕ => (d : ℝ) * (law d (NonrealSet d)).toReal) atTop (𝓝 cStar) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * (1 - (law d (GoodSet d)).toReal)) atTop (𝓝 cStar) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * (failLimsup d).toReal) atTop (𝓝 (cStar / 2)) := by
  obtain ⟨hN, hG⟩ := tendsto_pair tendsto_main scaled_le hL hU
  exact ⟨hN, hG, fail_of_events hN hG⟩

/-- CONDITIONAL. The limit of `d F(d)` in closed form, from the two open inputs. -/
theorem conditional_sharp_limit (hL : MainLower) (hU : MainUpper) :
    Tendsto (fun d : ℕ => (d : ℝ) * (limsup (fun s : ℕ => failProb d s) atTop).toReal) atTop
      (𝓝 (1 / 4 - 2 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2))) := by
  have h := (conditional_limits hL hU).2.2
  rw [half_cStar] at h
  exact h

/-- CONDITIONAL. The Corollary, from the two open inputs. -/
theorem conditional_two_sided (hL : MainLower) (hU : MainUpper) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ d : ℕ, 3 ≤ d →
      c / d ≤ (failLimsup d).toReal ∧ (failLimsup d).toReal ≤ C / d :=
  two_sided_of_limit half_cStar_pos (fun _ hd => failLimsup_pos hd) (conditional_limits hL hU).2.2

end B301Fin

#print axioms B301Fin.tendsto_main
#print axioms B301Fin.fail_of_events
#print axioms B301Fin.inputs_of_limits
#print axioms B301Fin.conditional_limits
#print axioms B301Fin.conditional_sharp_limit
#print axioms B301Fin.conditional_two_sided
