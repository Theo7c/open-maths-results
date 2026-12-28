import MSM.Defs

/-! Small checks of the definitions. -/

namespace MSM

private theorem u3 (x : ℚ) (n : ℕ) (hx : |x| = n) (hn : Nat.log 2 n = 3) : ulp 3 x = 2 := by
  have : Int.log 2 (n : ℚ) = 3 := by rw [Int.log_natCast, hn]; rfl
  rw [ulp, hx, this]; norm_num

/-- A tie that rounds up: 11 lies midway between the 3-bit floats 10 and 12. -/
example : fl 3 (11 : ℚ) = 12 := by
  have f : ⌊(11 / 2 : ℚ)⌋ = 5 := by rw [Int.floor_eq_iff]; norm_num
  have g : Int.fract (11 / 2 : ℚ) = 1 / 2 := by rw [Int.fract, f]; norm_num
  rw [fl, ite_eq_right (by norm_num), u3 11 11 (by norm_num) (by decide +kernel), roundEven, g, f]
  norm_num [show ¬ Even (5 : ℤ) by decide]

/-- A negative tie: -9 rounds to -8. -/
example : fl 3 (-9 : ℚ) = -8 := by
  have f : ⌊(-9 / 2 : ℚ)⌋ = -5 := by rw [Int.floor_eq_iff]; norm_num
  have g : Int.fract (-9 / 2 : ℚ) = 1 / 2 := by rw [Int.fract, f]; norm_num
  rw [fl, ite_eq_right (by norm_num), u3 (-9) 9 (by norm_num) (by decide +kernel), roundEven, g, f]
  norm_num [show ¬ Even (-5 : ℤ) by decide]

/-- Partial pivoting must swap the rows of `[[1, 0], [2, 1]]`. -/
example (p : ℕ) (σ : Equiv.Perm (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℚ)
    (H : GEPPStep p 0 1 !![1, 0; 2, 1] σ M) : σ = Equiv.swap 0 1 ∧ M 0 0 = 2 := by
  obtain ⟨r, -, hmax, -, rfl, hM⟩ := H
  have := hmax 1 (by simp)
  fin_cases r
  · norm_num at this
  · refine ⟨rfl, ?_⟩
    rw [hM]; simp

end MSM
