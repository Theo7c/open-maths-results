import Mathlib

/-! The right side of (T*): the finite sum of the program is a lower bound. -/

open MeasureTheory Set

noncomputable section
namespace TwoCap

/-- `g(q) = q (1 - (qR)²)` -/
def gR (R q : ℝ) : ℝ := q * (1 - (q * R) ^ 2)

/-- one term of `rhs` -/
def rterm (l0 l1 R : ℝ) : ℝ := max 0 (min (gR R l0) (gR R l1))

lemma rterm_le {l0 l1 R lam : ℝ} (h0 : 0 < l0) (h1 : l0 ≤ lam) (h2 : lam ≤ l1) :
    rterm l0 l1 R ≤ lam * max (1 - (lam * R) ^ 2) 0 := by
  have hl : 0 < lam := by linarith
  refine max_le (mul_nonneg hl.le (le_max_right _ _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hl.le)
  change _ ≤ gR R lam
  rcases (h1.trans h2).eq_or_lt with e | hlt
  · have : lam = l0 := le_antisymm (h2.trans e.ge) h1
    rw [this]; exact min_le_left _ _
  have key : (l1 - lam) * gR R l0 + (lam - l0) * gR R l1 +
      R ^ 2 * ((l1 - lam) * (lam - l0) * (l1 - l0) * (l0 + lam + l1)) = (l1 - l0) * gR R lam := by
    unfold gR; ring
  have hp : 0 ≤ R ^ 2 * ((l1 - lam) * (lam - l0) * (l1 - l0) * (l0 + lam + l1)) := by
    have a1 := sub_nonneg.2 h1
    have a2 := sub_nonneg.2 h2
    have a3 : 0 ≤ l1 - l0 := by linarith
    have a4 : 0 ≤ l0 + lam + l1 := by linarith
    positivity
  have m0 := mul_le_mul_of_nonneg_left (min_le_left (gR R l0) (gR R l1)) (sub_nonneg.2 h2)
  have m1 := mul_le_mul_of_nonneg_left (min_le_right (gR R l0) (gR R l1)) (sub_nonneg.2 h1)
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
  linarith

/-- The finite right side is a lower bound, after division by `(D-1)/m`. -/
theorem rhs_sound {l0 l1 lam D D1 : ℝ} {m : ℕ} (hm : 0 < m) (h0 : 0 < l0) (h1 : l0 ≤ lam)
    (h2 : lam ≤ l1) (hD : 1 ≤ D) (hD1 : D ≤ D1) :
    (D - 1) / m * ∑ l ∈ Finset.range m, rterm l0 l1 (1 + (l + 1) / m * (D1 - 1)) ≤
      ∫ b in lam..(lam * D), max (1 - b ^ 2) 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < lam := by linarith
  set w : ℝ := (D - 1) / m with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hm'.le
  have hi : ∀ a b, IntervalIntegrable (fun b : ℝ => max (1 - b ^ 2) 0) volume a b := fun a b =>
    (by fun_prop : Continuous fun b : ℝ => max (1 - b ^ 2) 0).intervalIntegrable a b
  have key : ∀ k : ℕ, w * ∑ l ∈ Finset.range k, rterm l0 l1 (1 + (l + 1) / m * (D1 - 1)) ≤
      ∫ b in lam..(lam * (1 + k * w)), max (1 - b ^ 2) 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add,
        ← intervalIntegral.integral_add_adjacent_intervals (hi lam (lam * (1 + k * w))) (hi _ _)]
      refine add_le_add ih ?_
      set R : ℝ := 1 + (k + 1) / m * (D1 - 1)
      have hR : 1 + ((k + 1 : ℕ) : ℝ) * w ≤ R := by
        have : ((k + 1 : ℕ) : ℝ) * w = (k + 1) / m * (D - 1) := by rw [hw]; push_cast; ring
        rw [this]
        have : (0 : ℝ) ≤ (k + 1) / m := by positivity
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hD1 1) this
        simp only [R]; linarith
      have hab : lam * (1 + k * w) ≤ lam * (1 + ((k + 1 : ℕ) : ℝ) * w) := by
        push_cast; nlinarith [mul_nonneg hl.le hw0]
      have h3 := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const (c := max (1 - (lam * R) ^ 2) 0)) (hi _ _) fun b hb => by
          have b0 : 0 ≤ b := le_trans (by positivity) hb.1
          have b1 : b ≤ lam * R := hb.2.trans (mul_le_mul_of_nonneg_left hR hl.le)
          have := pow_le_pow_left₀ b0 b1 2
          exact max_le_max (by linarith) le_rfl
      refine le_trans ?_ h3
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (rterm_le (R := R) h0 h1 h2) hw0
      refine this.trans_eq ?_
      push_cast; ring
  have := key m
  rwa [show 1 + (m : ℝ) * w = D by rw [hw]; field_simp; ring] at this

end TwoCap
