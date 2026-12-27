/-
All entries of `W = XᵀX/d` at once: `|W_ab - δ_ab| ≤ 6 √(log d/d)` outside probability `4/d²`.
-/
import Mathlib
import GaussianKey

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma exp_quad {w : ℝ} (h1 : -(1 / 2) ≤ w) (h2 : w ≤ 1 / 2) : Real.exp (-w - w ^ 2) ≤ 1 - w := by
  have h0 : 1 ≤ (1 - w) * Real.exp (w + w ^ 2) := by
    rcases le_total 0 w with h | h
    · have h3 := Real.quadratic_le_exp_of_nonneg (x := w + w ^ 2) (by positivity)
      have h4 : 1 ≤ (1 - w) * (1 + (w + w ^ 2) + (w + w ^ 2) ^ 2 / 2) := by
        have e : (1 - w) * (1 + (w + w ^ 2) + (w + w ^ 2) ^ 2 / 2)
            = 1 + w ^ 2 * ((1 - w) * (1 + w) ^ 2 - 2 * w) / 2 := by ring
        have h5 : 0 ≤ (1 - w) * (1 + w) ^ 2 - 2 * w := by nlinarith [mul_nonneg h h]
        rw [e]; nlinarith [mul_nonneg (sq_nonneg w) h5]
      exact h4.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    · have h3 := Real.add_one_le_exp (w + w ^ 2)
      have h4 : 1 ≤ (1 - w) * (w + w ^ 2 + 1) := by
        have e : (1 - w) * (w + w ^ 2 + 1) = 1 + w ^ 2 * (-w) := by ring
        rw [e]; nlinarith [mul_nonneg (sq_nonneg w) (neg_nonneg.2 h)]
      exact h4.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  rw [show -w - w ^ 2 = -(w + w ^ 2) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h0

lemma chi_mgf {θ : ℝ} (h1 : -(1 / 4) ≤ θ) (h2 : θ ≤ 1 / 4) :
    ∫⁻ x, ex (θ * (x ⬝ᵥ x)) ∂gv d ≤ ex (d * (θ + 2 * θ ^ 2)) := by
  rw [lint_sq_vec (by linarith)]
  have h := exp_quad (w := 2 * θ) (by linarith) (by linarith)
  have h3 : (√(1 - 2 * θ))⁻¹ ≤ Real.exp (θ + 2 * θ ^ 2) := by
    rw [← inv_inv (Real.exp _), ← Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (Real.le_sqrt_of_sq_le ?_)
    refine le_trans (le_of_eq ?_) h
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ ≤ ENNReal.ofReal (Real.exp (θ + 2 * θ ^ 2)) ^ d := by gcongr
    _ = _ := by rw [ex, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

/-- Exponential Markov inequality. -/
lemma markov_ex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f)
    {a b : ℝ} (h : ∫⁻ x, ex (f x) ∂μ ≤ ex b) {A : Set Ω} (hA : ∀ x ∈ A, a ≤ f x) :
    μ A ≤ ex (b - a) := by
  have h1 : ex a * μ A ≤ ex a * ex (b - a) := by
    calc _ ≤ ex a * μ {x | ex a ≤ ex (f x)} :=
          mul_le_mul_right (measure_mono fun x hx => ex_mono (hA x hx)) _
      _ ≤ _ := mul_meas_ge_le_lintegral (measurable_ex.comp hf) _
      _ ≤ ex b := h
      _ = _ := by rw [← ex_add]; congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa [ex] using Real.exp_pos a) (ex_ne_top _)).1 h1

lemma diag_tail {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) (a : Fin d) :
    colLaw d {x | t * d < |x a ⬝ᵥ x a - d|} ≤ 2 * ex (-(t ^ 2 * d / 8)) := by
  have hm : ∀ θ : ℝ, Measurable fun x : Fin d → Fin d → ℝ => θ * (x a ⬝ᵥ x a) := fun θ => by
    unfold dotProduct; fun_prop
  have hi : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 →
      ∫⁻ x, ex (θ * (x a ⬝ᵥ x a)) ∂colLaw d ≤ ex (d * (θ + 2 * θ ^ 2)) := by
    intro θ h1 h2
    refine le_trans (le_of_eq ?_) (chi_mgf h1 h2)
    exact (measurePreserving_eval (fun _ : Fin d => gv d) a).lintegral_comp
      (f := fun y : Fin d → ℝ => ex (θ * (y ⬝ᵥ y)))
      (measurable_ex.comp (by unfold dotProduct; fun_prop))
  have h1 := markov_ex (colLaw d) (hm (t / 4)) (hi (t / 4) (by linarith) (by linarith))
    (a := t / 4 * (d + t * d)) (A := {x | d + t * d ≤ x a ⬝ᵥ x a})
    fun x hx => mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 := markov_ex (colLaw d) (hm (-(t / 4))) (hi (-(t / 4)) (by linarith) (by linarith))
    (a := -(t / 4) * (d - t * d)) (A := {x | x a ⬝ᵥ x a ≤ d - t * d})
    fun x hx => mul_le_mul_of_nonpos_left hx (by linarith)
  rw [two_mul]
  refine (measure_mono (t := {x | d + t * d ≤ x a ⬝ᵥ x a} ∪ {x | x a ⬝ᵥ x a ≤ d - t * d})
    fun x hx => ?_).trans ((measure_union_le _ _).trans (add_le_add (h1.trans (ex_mono ?_))
      (h2.trans (ex_mono ?_))))
  · rcases lt_abs.1 (show t * d < |x a ⬝ᵥ x a - d| from hx) with h | h
    · exact .inl (show (d : ℝ) + t * d ≤ x a ⬝ᵥ x a by linarith)
    · exact .inr (show x a ⬝ᵥ x a ≤ d - t * d by linarith)
  · nlinarith
  · nlinarith

lemma expo_single (l : ℝ) {a b : Fin d} (hab : b < a) (x : Fin d → Fin d → ℝ) :
    expo l (Pi.single a 1) (Pi.single b 1) x = l * (x a ⬝ᵥ x b) - l ^ 2 * (x b ⬝ᵥ x b) / 2 := by
  have h : partialSum (Pi.single b 1) x a = x b := by
    funext i
    rw [partialSum, Finset.sum_eq_single b (fun c _ hc => by simp [Pi.single_eq_of_ne hc])
      (by simp)]
    simp [hab]
  rw [expo, Finset.sum_eq_single a]
  · rw [h, Pi.single_eq_same]; ring
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · simp

lemma off_num {t D y z : ℝ} (ht0 : 0 ≤ t) (hy : t * D ≤ y) (hz : z ≤ 2 * D) :
    t ^ 2 * D / 8 ≤ t / 2 * y - (t / 2) ^ 2 * z / 2 ∨ D < 0 := by
  by_cases hD : D < 0
  · exact .inr hD
  · left
    have h1 := mul_le_mul_of_nonneg_left hy ht0
    have h2 := mul_le_mul_of_nonneg_left hz (sq_nonneg t)
    have h3 := mul_nonneg (sq_nonneg t) (not_lt.1 hD)
    have e1 : t * (t * D) = t ^ 2 * D := by ring
    have e2 : t ^ 2 * (2 * D) = 2 * (t ^ 2 * D) := by ring
    have e3 : t / 2 * y - (t / 2) ^ 2 * z / 2 = t * y / 2 - t ^ 2 * z / 8 := by ring
    rw [e1] at h1; rw [e2] at h2; rw [e3]
    linarith

/-- One signed tail. -/
lemma off_one (l : ℝ) {a b : Fin d} (hab : b < a) (A : Set (Fin d → Fin d → ℝ)) (c : ℝ)
    (hA : ∀ x ∈ A, c ≤ l * (x a ⬝ᵥ x b) - l ^ 2 * (x b ⬝ᵥ x b) / 2) : colLaw d A ≤ ex (-c) := by
  have hm : Measurable fun x : Fin d → Fin d → ℝ =>
      l * (x a ⬝ᵥ x b) - l ^ 2 * (x b ⬝ᵥ x b) / 2 := by unfold dotProduct; fun_prop
  have hi : ∫⁻ x, ex (l * (x a ⬝ᵥ x b) - l ^ 2 * (x b ⬝ᵥ x b) / 2) ∂colLaw d ≤ ex 0 := by
    simp_rw [← expo_single l hab]
    rw [lint_expo, ex_zero]
  have h := markov_ex (colLaw d) hm hi hA
  rwa [zero_sub] at h

lemma off_tail {t : ℝ} (ht0 : 0 ≤ t) {a b : Fin d} (hab : b < a) :
    colLaw d {x | t * d < |x a ⬝ᵥ x b| ∧ x b ⬝ᵥ x b ≤ 2 * d} ≤ 2 * ex (-(t ^ 2 * d / 8)) := by
  have hd0 : ¬ (d : ℝ) < 0 := not_lt.2 (Nat.cast_nonneg d)
  have h1 := off_one (t / 2) hab {x | t * d ≤ x a ⬝ᵥ x b ∧ x b ⬝ᵥ x b ≤ 2 * d} (t ^ 2 * d / 8)
    fun x hx => (off_num ht0 hx.1 hx.2).resolve_right hd0
  have h2 := off_one (-(t / 2)) hab {x | t * d ≤ -(x a ⬝ᵥ x b) ∧ x b ⬝ᵥ x b ≤ 2 * d}
    (t ^ 2 * d / 8) fun x hx => by
      have h := (off_num ht0 hx.1 hx.2).resolve_right hd0
      rw [neg_sq, neg_mul, ← mul_neg]; exact h
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans (le_of_eq (two_mul _).symm)))
  rcases lt_abs.1 hx.1 with h | h
  · exact .inl ⟨h.le, hx.2⟩
  · exact .inr ⟨h.le, hx.2⟩

/-- `|W_ab - δ_ab| ≤ 6 √(log d/d)` for all `a, b`. -/
def EntryEvent (X : Mat) : Prop :=
  ∀ a b, |gram ((1 / √d : ℝ) • X) a b - (1 : Mat) a b| ≤ 6 * √(Real.log d / d)

theorem entries_colLaw (hd : 1 ≤ d) (hlog : 36 * Real.log d ≤ d) :
    colLaw d {x | ¬ EntryEvent (mat x)} ≤ ENNReal.ofReal (4 / (d : ℝ) ^ 2) := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  set t := 6 * √(Real.log d / d) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = 36 * (Real.log d / d) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have ht1 : t ≤ 1 := by
    refine (sq_le_one_iff₀ ht0).1 ?_
    rw [ht2, ← mul_div_assoc, div_le_one (by linarith)]; exact hlog
  have htd : ex (-(t ^ 2 * d / 8)) ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 4) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (1 : ℝ) / (d : ℝ) ^ 4 = Real.exp (-(4 * Real.log d)) := by
      rw [Real.exp_neg, one_div, show (4 : ℝ) * Real.log d = ((4 : ℕ) : ℝ) * Real.log d by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [e, ht2]
    refine Real.exp_le_exp.2 ?_
    have : 36 * (Real.log d / d) * d = 36 * Real.log d := by field_simp
    rw [this]; linarith
  set A : Fin d → Set (Fin d → Fin d → ℝ) := fun a => {x | t * d < |x a ⬝ᵥ x a - d|}
  set B : Fin d × Fin d → Set (Fin d → Fin d → ℝ) := fun p =>
    if p.2 < p.1 then {x | t * d < |x p.1 ⬝ᵥ x p.2| ∧ x p.2 ⬝ᵥ x p.2 ≤ 2 * d} else ∅ with hB
  have hsub : {x : Fin d → Fin d → ℝ | ¬ EntryEvent (mat x)} ⊆ (⋃ a, A a) ∪ ⋃ p, B p := by
    intro x hx
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    obtain ⟨h1, h2⟩ := hn
    have h1' : ∀ a, |x a ⬝ᵥ x a - d| ≤ t * d := fun a => not_lt.1 (h1 a)
    have h3 : ∀ a b, b < a → |x a ⬝ᵥ x b| ≤ t * d := by
      intro a b hab
      have := h2 (a, b)
      simp only [hB, hab, ite_true] at this
      refine not_lt.1 fun h => this ⟨h, ?_⟩
      have h4 := (abs_le.1 (h1' b)).2
      nlinarith
    refine hx fun a b => ?_
    rw [gram_scaled]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [one_apply_ne h.ne, sub_zero, abs_div, abs_of_pos (by linarith : (0 : ℝ) < d),
        div_le_iff₀ (by linarith), dotProduct_comm]
      exact h3 b a h
    · rw [one_apply_eq, div_sub_one (by positivity), abs_div,
        abs_of_pos (by linarith : (0 : ℝ) < d), div_le_iff₀ (by linarith)]
      exact h1' a
    · rw [one_apply_ne h.ne', sub_zero, abs_div, abs_of_pos (by linarith : (0 : ℝ) < d),
        div_le_iff₀ (by linarith)]
      exact h3 a b h
  have hBp : ∀ p, colLaw d (B p) ≤ 2 * ENNReal.ofReal (1 / (d : ℝ) ^ 4) := by
    intro p
    simp only [hB]
    split_ifs with h
    · exact (off_tail ht0 h).trans (by gcongr)
    · simp
  calc _ ≤ colLaw d ((⋃ a, A a) ∪ ⋃ p, B p) := measure_mono hsub
    _ ≤ ∑ a, colLaw d (A a) + ∑ p, colLaw d (B p) := (measure_union_le _ _).trans
        (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _))
    _ ≤ ∑ _a : Fin d, 2 * ENNReal.ofReal (1 / (d : ℝ) ^ 4)
        + ∑ _p : Fin d × Fin d, 2 * ENNReal.ofReal (1 / (d : ℝ) ^ 4) :=
        add_le_add (Finset.sum_le_sum fun a _ => (diag_tail ht0 ht1 a).trans (by gcongr))
          (Finset.sum_le_sum fun p _ => hBp p)
    _ = ENNReal.ofReal (d * (2 * (1 / (d : ℝ) ^ 4)) + (d * d) * (2 * (1 / (d : ℝ) ^ 4))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := (d : ℝ) * d) (by positivity),
          ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := (d : ℝ)) (by positivity),
          ENNReal.ofReal_natCast, Nat.cast_mul, ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (d : ℝ) * (2 * (1 / (d : ℝ) ^ 4)) ≤ (d * d) * (2 * (1 / (d : ℝ) ^ 4)) := by
          gcongr; nlinarith
        have h2 : ((d : ℝ) * d) * (2 * (1 / (d : ℝ) ^ 4)) = 2 / (d : ℝ) ^ 2 := by field_simp
        rw [h2] at h1 ⊢
        have h3 : (4 : ℝ) / (d : ℝ) ^ 2 = 2 / (d : ℝ) ^ 2 + 2 / (d : ℝ) ^ 2 := by ring
        linarith

end B301

#print axioms B301.entries_colLaw
