import Mathlib

/-! Parseval for absolutely convergent sums of distinct characters `e^{i n θ}`.
Used by `BridgeMain`; not Problem 5.5. -/

open Set MeasureTheory

namespace RUBIN55

lemma integral_char (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (n * θ * Complex.I)
      = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp (n * θ * Complex.I) = Complex.exp (n * Complex.I * θ) :=
      fun θ => by congr 1; ring
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have : (n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma norm_char (n : ℤ) (θ : ℝ) : ‖Complex.exp (n * θ * Complex.I)‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I (n * θ)
  push_cast at this
  exact this

lemma hasSum_conj_mul {a b : ℕ → ℂ} {x y : ℂ} (ha : HasSum a x) (hb : HasSum b y)
    (hs : Summable fun p : ℕ × ℕ => ‖a p.1‖ * ‖b p.2‖) :
    HasSum (fun p : ℕ × ℕ => (starRingEnd ℂ) (a p.1) * b p.2) ((starRingEnd ℂ) x * y) := by
  have h1 : HasSum (fun k => (starRingEnd ℂ) (a k)) ((starRingEnd ℂ) x) :=
    Complex.hasSum_conj'.2 ha
  have h2 : Summable fun p : ℕ × ℕ => (starRingEnd ℂ) (a p.1) * b p.2 := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, RCLike.norm_conj] using hs
  exact HasSum.mul (f := fun k => (starRingEnd ℂ) (a k)) h1 hb h2

theorem parseval {A B : ℕ → ℂ} {n : ℕ → ℤ} (hn : Function.Injective n)
    (hA : Summable fun k => ‖A k‖) (hB : Summable fun k => ‖B k‖) {g h : ℝ → ℂ}
    (hg : ∀ θ : ℝ, HasSum (fun k => A k * Complex.exp (n k * θ * Complex.I)) (g θ))
    (hh : ∀ θ : ℝ, HasSum (fun k => B k * Complex.exp (n k * θ * Complex.I)) (h θ)) :
    HasSum (fun k => (starRingEnd ℂ) (A k) * B k * (2 * Real.pi))
      (∫ θ in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (g θ) * h θ) := by
  have hAB : Summable fun p : ℕ × ℕ => ‖A p.1‖ * ‖B p.2‖ :=
    hA.mul_of_nonneg hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let T : ℕ × ℕ → ℝ → ℂ := fun p θ =>
    (starRingEnd ℂ) (A p.1 * Complex.exp (n p.1 * θ * Complex.I)) *
      (B p.2 * Complex.exp (n p.2 * θ * Complex.I))
  have hT : ∀ p θ, ‖T p θ‖ = ‖A p.1‖ * ‖B p.2‖ := fun p θ => by
    simp only [T, norm_mul, RCLike.norm_conj, norm_char, mul_one]
  have hpt : ∀ θ, HasSum (fun p => T p θ) ((starRingEnd ℂ) (g θ) * h θ) := fun θ => by
    have hs : Summable fun p : ℕ × ℕ => ‖A p.1 * Complex.exp (n p.1 * θ * Complex.I)‖ *
        ‖B p.2 * Complex.exp (n p.2 * θ * Complex.I)‖ := by
      simpa only [norm_mul, norm_char, mul_one] using hAB
    exact hasSum_conj_mul (a := fun k => A k * Complex.exp (n k * θ * Complex.I))
      (b := fun k => B k * Complex.exp (n k * θ * Complex.I)) (hg θ) (hh θ) hs
  have key : HasSum (fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, T p θ)
      (∫ θ in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (g θ) * h θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := T) (f := fun θ => (starRingEnd ℂ) (g θ) * h θ) (fun p _ => ‖A p.1‖ * ‖B p.2‖) (fun p => ?_) (fun p => ?_) ?_ ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [T]
      fun_prop
    · exact Filter.Eventually.of_forall fun θ _ => (hT p θ).le
    · exact Filter.Eventually.of_forall fun θ _ => hAB
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      exact hpt θ
  have hval : ∀ p : ℕ × ℕ, (∫ θ in (0 : ℝ)..2 * Real.pi, T p θ)
      = (starRingEnd ℂ) (A p.1) * B p.2 * (if n p.2 - n p.1 = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro p
    rw [← integral_char, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [T, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    rw [show ((n p.2 - n p.1 : ℤ) : ℂ) * θ * Complex.I
      = n p.1 * θ * -Complex.I + n p.2 * θ * Complex.I by push_cast; ring, Complex.exp_add]
    ring
  simp only [hval] at key
  have hd : Function.Injective fun k : ℕ => (k, k) := fun a b h => congrArg Prod.fst h
  rw [← hd.hasSum_iff] at key
  · simpa [Function.comp_def] using key
  · rintro ⟨i, j⟩ hij
    have : n j - n i ≠ 0 := fun h => hij ⟨i, by rw [hn (sub_eq_zero.1 h)]⟩
    simp [this]

end RUBIN55

#print axioms RUBIN55.parseval
