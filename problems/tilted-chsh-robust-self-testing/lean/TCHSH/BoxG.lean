import TCHSH.PatchB
import TCHSH.Pos
/-! Reading a positivity check of a box. -/
noncomputable section
namespace TCHSH
theorem boxG {prog b sq hs} (h : Eval.checkBox prog b sq hs Eval.positive = true) {a y t V : ℝ}
    (r0 : 0 < (Eval.nth (0, 0) b 0).2) (r1 : 0 < (Eval.nth (0, 0) b 1).2) (r2 : 0 < (Eval.nth (0, 0) b 2).2)
    (ha : |a * 2 ^ 60 - (Eval.nth (0, 0) b 0).1| ≤ ((Eval.nth (0, 0) b 0).2 : ℝ))
    (hy : |y * 2 ^ 60 - (Eval.nth (0, 0) b 1).1| ≤ ((Eval.nth (0, 0) b 1).2 : ℝ))
    (ht : |t * 2 ^ 60 - (Eval.nth (0, 0) b 2).1| ≤ ((Eval.nth (0, 0) b 2).2 : ℝ)) (hV : Run [t, y, a] prog V) : 0 < V := by
  have sc : ∀ {u : ℝ} {c r : ℕ}, 0 < r → |u * 2 ^ 60 - c| ≤ (r : ℝ) →
      |(u * 2 ^ 60 - c) / r| ≤ 1 ∧ (c : ℝ) / 2 ^ 60 + (r : ℝ) / 2 ^ 60 * ((u * 2 ^ 60 - c) / r) = u := by
    intro u c r hr h
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_of_pos hr', div_le_one hr']; exact h
    · field_simp; ring
  obtain ⟨a1, a2⟩ := sc r0 ha; obtain ⟨y1, y2⟩ := sc r1 hy; obtain ⟨t1, t2⟩ := sc r2 ht
  obtain ⟨r, hr, hp⟩ := checkBox_ok h a1 y1 t1 (V := V) (by rw [a2, y2, t2]; exact hV)
  exact positive_ok a1 y1 t1 hr hp
end TCHSH
