import TwoCapBlock390
import TwoCapBlock392
import TwoCapBlock396
import TwoCapBlock400
import TwoCapBlock404
import TwoCapBlock408
import TwoCapBlock412
import TwoCapBlock416
import TwoCapBlock420
import TwoCapBlock424
import TwoCapBlock428
import TwoCapBlock432
import TwoCapBlock436
import TwoCapBlock722
import TwoCapBlock726
import TwoCapBlock730
import TwoCapBlock734
import TwoCapBlock738
import TwoCapBlock742
import TwoCapBlock746
import TwoCapBlock748
import TwoCapBlock750
import TwoCapBlock752
import TwoCapBlock754
import TwoCapBlock756
import TwoCapBlock758

/-! The 26 block theorems joined. **A restricted exclusion only, not a 3D theorem**: nothing is said for `lam` in
`(.440, .722)`, for `lam` outside `[.390, .760]`, for `D` below the floors in the statement, or for `D > 1.826`.
`TStar.Setting` keeps inertia position and the cited Meyer–Reisner step (`caps`) as hypotheses.

**Trust.** This file adds no native evaluation. It inherits one native assumption from each of the 26 block files, so it
rests on Lean's compiler, interpreter and runtime (GMP included), for .390–.400 also on its thread runtime. `#guard_msgs` below pins the exact list of axioms. -/

namespace TwoCap.Join

/-- the boxes of the 26 theorems `Block<n>.excluded`: `lam` from, `lam` to, `D` from (all with `D ≤ 913/500`) -/
noncomputable def blocks : List (ℝ × ℝ × ℝ) :=
  [(39/100, 49/125, 23/20),
   (49/125, 99/250, 23/20),
   (99/250, 2/5, 23/20),
   (2/5, 101/250, 23/20),
   (101/250, 51/125, 23/20),
   (51/125, 103/250, 23/20),
   (103/250, 52/125, 6/5),
   (52/125, 21/50, 6/5),
   (21/50, 53/125, 6/5),
   (53/125, 107/250, 6/5),
   (107/250, 54/125, 6/5),
   (54/125, 109/250, 6/5),
   (109/250, 11/25, 6/5),
   (361/500, 363/500, 6/5),
   (363/500, 73/100, 6/5),
   (73/100, 367/500, 6/5),
   (367/500, 369/500, 6/5),
   (369/500, 371/500, 6/5),
   (371/500, 373/500, 23/20),
   (373/500, 187/250, 23/20),
   (187/250, 3/4, 23/20),
   (3/4, 94/125, 23/20),
   (94/125, 377/500, 9/8),
   (377/500, 189/250, 9/8),
   (189/250, 379/500, 9/8),
   (379/500, 19/25, 9/8)]

/-- The region of `excluded` below is exactly the union of the 26 closed boxes: no gap, nothing added, nothing lost. -/
theorem region_iff (lam D : ℝ) :
    ((39/100 ≤ lam ∧ lam ≤ 103/250 ∧ 23/20 ≤ D) ∨
      (103/250 ≤ lam ∧ lam ≤ 11/25 ∧ 6/5 ≤ D) ∨
      (361/500 ≤ lam ∧ lam ≤ 371/500 ∧ 6/5 ≤ D) ∨
      (371/500 ≤ lam ∧ lam ≤ 94/125 ∧ 23/20 ≤ D) ∨
      (94/125 ≤ lam ∧ lam ≤ 19/25 ∧ 9/8 ≤ D)) ↔
      ∃ b ∈ blocks, b.1 ≤ lam ∧ lam ≤ b.2.1 ∧ b.2.2 ≤ D := by
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
    · rcases le_total lam (49/125) with b' | a'
      · exact ⟨(39/100, 49/125, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (99/250) with b' | a'
      · exact ⟨(49/125, 99/250, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (2/5) with b' | a'
      · exact ⟨(99/250, 2/5, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (101/250) with b' | a'
      · exact ⟨(2/5, 101/250, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (51/125) with b' | a'
      · exact ⟨(101/250, 51/125, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      exact ⟨(51/125, 103/250, 23/20), by simp [blocks], a, b, c⟩
    · rcases le_total lam (52/125) with b' | a'
      · exact ⟨(103/250, 52/125, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (21/50) with b' | a'
      · exact ⟨(52/125, 21/50, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (53/125) with b' | a'
      · exact ⟨(21/50, 53/125, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (107/250) with b' | a'
      · exact ⟨(53/125, 107/250, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (54/125) with b' | a'
      · exact ⟨(107/250, 54/125, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (109/250) with b' | a'
      · exact ⟨(54/125, 109/250, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      exact ⟨(109/250, 11/25, 6/5), by simp [blocks], a, b, c⟩
    · rcases le_total lam (363/500) with b' | a'
      · exact ⟨(361/500, 363/500, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (73/100) with b' | a'
      · exact ⟨(363/500, 73/100, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (367/500) with b' | a'
      · exact ⟨(73/100, 367/500, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (369/500) with b' | a'
      · exact ⟨(367/500, 369/500, 6/5), by simp [blocks], a, b', c⟩
      replace a := a'
      exact ⟨(369/500, 371/500, 6/5), by simp [blocks], a, b, c⟩
    · rcases le_total lam (373/500) with b' | a'
      · exact ⟨(371/500, 373/500, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (187/250) with b' | a'
      · exact ⟨(373/500, 187/250, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (3/4) with b' | a'
      · exact ⟨(187/250, 3/4, 23/20), by simp [blocks], a, b', c⟩
      replace a := a'
      exact ⟨(3/4, 94/125, 23/20), by simp [blocks], a, b, c⟩
    · rcases le_total lam (377/500) with b' | a'
      · exact ⟨(94/125, 377/500, 9/8), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (189/250) with b' | a'
      · exact ⟨(377/500, 189/250, 9/8), by simp [blocks], a, b', c⟩
      replace a := a'
      rcases le_total lam (379/500) with b' | a'
      · exact ⟨(189/250, 379/500, 9/8), by simp [blocks], a, b', c⟩
      replace a := a'
      exact ⟨(379/500, 19/25, 9/8), by simp [blocks], a, b, c⟩
  · rintro ⟨x, hx, a, b, c⟩
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at a b c
    · exact .inl ⟨by linarith, by linarith, c⟩
    · exact .inl ⟨by linarith, by linarith, c⟩
    · exact .inl ⟨by linarith, by linarith, c⟩
    · exact .inl ⟨by linarith, by linarith, c⟩
    · exact .inl ⟨by linarith, by linarith, c⟩
    · exact .inl ⟨by linarith, by linarith, c⟩
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inl ⟨by linarith, by linarith, c⟩)
    · exact .inr (.inr (.inl ⟨by linarith, by linarith, c⟩))
    · exact .inr (.inr (.inl ⟨by linarith, by linarith, c⟩))
    · exact .inr (.inr (.inl ⟨by linarith, by linarith, c⟩))
    · exact .inr (.inr (.inl ⟨by linarith, by linarith, c⟩))
    · exact .inr (.inr (.inl ⟨by linarith, by linarith, c⟩))
    · exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith, c⟩)))
    · exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith, c⟩)))
    · exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith, c⟩)))
    · exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith, c⟩)))
    · exact .inr (.inr (.inr (.inr (⟨by linarith, by linarith, c⟩))))
    · exact .inr (.inr (.inr (.inr (⟨by linarith, by linarith, c⟩))))
    · exact .inr (.inr (.inr (.inr (⟨by linarith, by linarith, c⟩))))
    · exact .inr (.inr (.inr (.inr (⟨by linarith, by linarith, c⟩))))

/-- **The joined exclusion.** No body `K` as in `TStar.Setting`, for any cap value `v` and any directions `u0`, `u1`, has
`D ≤ 1.826` and one of: `lam ∈ [.390, .412]`, `D ≥ 1.15`; `lam ∈ [.412, .440]`, `D ≥ 1.2`; `lam ∈ [.722, .742]`, `D ≥ 1.2`;
`lam ∈ [.742, .752]`, `D ≥ 1.15`; `lam ∈ [.752, .760]`, `D ≥ 1.125`. All ends are included, and at `.412`, `.742` and
`.752` the smaller floor holds. Smaller `D` is NOT covered. -/
theorem excluded {lam D v : ℝ} {K : Set TStar.E3} {u0 u1 : TStar.E3}
    (h : (39/100 ≤ lam ∧ lam ≤ 103/250 ∧ 23/20 ≤ D) ∨
      (103/250 ≤ lam ∧ lam ≤ 11/25 ∧ 6/5 ≤ D) ∨
      (361/500 ≤ lam ∧ lam ≤ 371/500 ∧ 6/5 ≤ D) ∨
      (371/500 ≤ lam ∧ lam ≤ 94/125 ∧ 23/20 ≤ D) ∨
      (94/125 ≤ lam ∧ lam ≤ 19/25 ∧ 9/8 ≤ D))
    (hD : D ≤ 913/500) : ¬ TStar.Setting K lam D v u0 u1 := by
  obtain ⟨x, hx, h1, h2, h3⟩ := (region_iff lam D).1 h
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Block390.excluded h1 h2 h3 hD
  · exact Block392.excluded h1 h2 h3 hD
  · exact Block396.excluded h1 h2 h3 hD
  · exact Block400.excluded h1 h2 h3 hD
  · exact Block404.excluded h1 h2 h3 hD
  · exact Block408.excluded h1 h2 h3 hD
  · exact Block412.excluded h1 h2 h3 hD
  · exact Block416.excluded h1 h2 h3 hD
  · exact Block420.excluded h1 h2 h3 hD
  · exact Block424.excluded h1 h2 h3 hD
  · exact Block428.excluded h1 h2 h3 hD
  · exact Block432.excluded h1 h2 h3 hD
  · exact Block436.excluded h1 h2 h3 hD
  · exact Block722.excluded h1 h2 h3 hD
  · exact Block726.excluded h1 h2 h3 hD
  · exact Block730.excluded h1 h2 h3 hD
  · exact Block734.excluded h1 h2 h3 hD
  · exact Block738.excluded h1 h2 h3 hD
  · exact Block742.excluded h1 h2 h3 hD
  · exact Block746.excluded h1 h2 h3 hD
  · exact Block748.excluded h1 h2 h3 hD
  · exact Block750.excluded h1 h2 h3 hD
  · exact Block752.excluded h1 h2 h3 hD
  · exact Block754.excluded h1 h2 h3 hD
  · exact Block756.excluded h1 h2 h3 hD
  · exact Block758.excluded h1 h2 h3 hD

end TwoCap.Join

#print axioms TwoCap.Join.region_iff
/--
info: 'TwoCap.Join.excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 TwoCap.Block390.cells._native.native_decide.ax_1_1,
 TwoCap.Block392.cells._native.native_decide.ax_1_1,
 TwoCap.Block396.cells._native.native_decide.ax_1_1,
 TwoCap.Block400.cells._native.native_decide.ax_1_1,
 TwoCap.Block404.cells._native.native_decide.ax_1_1,
 TwoCap.Block408.cells._native.native_decide.ax_1_1,
 TwoCap.Block412.cells._native.native_decide.ax_1_1,
 TwoCap.Block416.cells._native.native_decide.ax_1_1,
 TwoCap.Block420.cells._native.native_decide.ax_1_1,
 TwoCap.Block424.cells._native.native_decide.ax_1_1,
 TwoCap.Block428.cells._native.native_decide.ax_1_1,
 TwoCap.Block432.cells._native.native_decide.ax_1_1,
 TwoCap.Block436.cells._native.native_decide.ax_1_1,
 TwoCap.Block722.cells._native.native_decide.ax_1_1,
 TwoCap.Block726.cells._native.native_decide.ax_1_1,
 TwoCap.Block730.cells._native.native_decide.ax_1_1,
 TwoCap.Block734.cells._native.native_decide.ax_1_1,
 TwoCap.Block738.cells._native.native_decide.ax_1_1,
 TwoCap.Block742.cells._native.native_decide.ax_1_1,
 TwoCap.Block746.cells._native.native_decide.ax_1_1,
 TwoCap.Block748.cells._native.native_decide.ax_1_1,
 TwoCap.Block750.cells._native.native_decide.ax_1_1,
 TwoCap.Block752.cells._native.native_decide.ax_1_1,
 TwoCap.Block754.cells._native.native_decide.ax_1_1,
 TwoCap.Block756.cells._native.native_decide.ax_1_1,
 TwoCap.Block758.cells._native.native_decide.ax_1_1]
-/
#guard_msgs (whitespace := lax) in
#print axioms TwoCap.Join.excluded
