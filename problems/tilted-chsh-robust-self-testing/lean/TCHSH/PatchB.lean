import TCHSH.PatchA
import TCHSH.Jet
/-! Reading a box check of the second mode. -/
open Real
noncomputable section
namespace TCHSH
open Eval
theorem boxJ {p : List (Op × ℝ)} {b sq hs} (h : checkJ (p.map Prod.fst) b sq hs = true) {d u g V : ℝ}
    (r0 : 0 < (nth (0, 0) b 0).2) (r1 : 0 < (nth (0, 0) b 1).2) (r2 : 0 < (nth (0, 0) b 2).2)
    (hd : |d * 2 ^ 60 - (nth (0, 0) b 0).1| ≤ ((nth (0, 0) b 0).2 : ℝ)) (hu : |u * 2 ^ 60 - (nth (0, 0) b 1).1| ≤ ((nth (0, 0) b 1).2 : ℝ))
    (hg : |g * 2 ^ 60 - (nth (0, 0) b 2).1| ≤ ((nth (0, 0) b 2).2 : ℝ)) (hV : RunC [g, u, d] p V) : QF (L0 p g) d u V := by
  have sc : ∀ {u : ℝ} {c r : ℕ}, 0 < r → |u * 2 ^ 60 - c| ≤ (r : ℝ) →
      |(u * 2 ^ 60 - c) / r| ≤ 1 ∧ u = (c : ℝ) / 2 ^ 60 + (r : ℝ) / 2 ^ 60 * ((u * 2 ^ 60 - c) / r) := by
    intro u c r hr h
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_of_pos hr', div_le_one hr']; exact h
    · field_simp; ring
  obtain ⟨a1, a2⟩ := sc r0 hd; obtain ⟨y1, y2⟩ := sc r1 hu; obtain ⟨t1, t2⟩ := sc r2 hg
  exact checkJ_ok h a1 y1 t1 a2 y2 t2 hV
theorem qf_pos {l : L3} {d u V : ℝ} (h : QF l d u V) (h0 : l.v = 0) (h1 : l.p = 0) (h2 : l.q = 0) (hne : d ≠ 0 ∨ u ≠ 0) : 0 < V := by
  obtain ⟨a, b, e, k, ha, hb, -, -⟩ := h
  rw [h0, h1, h2] at k
  have e1 : 4 * a * V = (2 * a * d + b * u) ^ 2 + (4 * a * e - b ^ 2) * u ^ 2 := by rw [k]; ring
  have : 0 < 4 * a * V := by
    rw [e1]
    rcases eq_or_ne u 0 with rfl | hu
    · have hd := hne.resolve_right (by simp); have := mul_ne_zero ha.ne' hd; have h3 : (0:ℝ) < (a * d) ^ 2 := by positivity
      nlinarith
    · have h3 : (0:ℝ) < u ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a * d + b * u), mul_pos (sub_pos.mpr hb) h3]
  exact pos_of_mul_pos_right this (by positivity)
macro "box" : tactic => `(tactic| (simp only [Eval.nth]; rw [abs_le]; push_cast; constructor <;> linarith))
end TCHSH
