import MSM.Runs

/-! The answer to the published question for GEPP, and the full statement. -/

namespace MSM

/-- Precisions and parameters that defeat any proposed constant. -/
theorem family_large (C η : ℝ) (hη : 0 < η) (p₀ : ℕ) : ∃ p k : ℕ, p₀ ≤ p ∧ 20 ≤ p ∧ p < 3 * k ∧ 5 * k ≤ 2 * p ∧
    30 * (2 : ℝ) ^ (2 * (k : ℤ) - p) ≤ η ∧ 67 * C ≤ (2 : ℝ) ^ (3 * (k : ℤ) - p) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (67 * C) (30 / η))
  let j := n + p₀ + 4
  have hj : (n : ℝ) ≤ 2 ^ j := by
    have h1 : n < 2 ^ j := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h1.le
  refine ⟨5 * j, 2 * j, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [show 2 * ((2 * j : ℕ) : ℤ) - ((5 * j : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hη).1 ((le_max_right _ _).trans (hn.trans hj))
    linarith
  · rw [show 3 * ((2 * j : ℕ) : ℤ) - ((5 * j : ℕ) : ℤ) = (j : ℤ) by push_cast; ring, zpow_natCast]
    exact (le_max_left _ _).trans (hn.trans hj)

theorem unstable : Unstable := by
  intro fused η hη
  constructor
  · rintro ⟨C, p₀, H⟩
    obtain ⟨p, k, h0, h1, h2, h3, h4, h5⟩ := family_large C η hη p₀
    obtain ⟨hA, -, hc, -, hr⟩ := theoremD p k h1 h2 h3
    have hcA := epsA_lt (Good.rel ⟨h1, h2, h3⟩)
    obtain ⟨⟨R⟩, hR⟩ := hr fused
    obtain ⟨r1, rβ, -, -, r4, r5⟩ := hR R
    have h6 := H p h0 _ _ _ _ hA (hcA.le.trans h4) (hc.le.trans h4) R r1 rβ
    have ep : 0 < eps p := two_zpow_pos _
    have h7 : C * eps p < C * eps p := by
      refine lt_of_le_of_lt ?_ (r4.trans_le (r5.trans h6))
      refine mul_le_mul_of_nonneg_right ?_ ep.le
      have := two_zpow_pos (3 * (k : ℤ) - p)
      split_ifs <;> linarith
    exact lt_irrefl _ h7
  · rintro ⟨C, p₀, H⟩
    obtain ⟨p, k, h0, h1, h2, h3, h4, h5⟩ := family_large C η hη p₀
    obtain ⟨hA, -, hc, -, hr⟩ := theoremD p k h1 h2 h3
    have hcA := epsA_lt (Good.rel ⟨h1, h2, h3⟩)
    obtain ⟨⟨R⟩, hR⟩ := hr fused
    obtain ⟨r1, rβ, -, r3, -, -⟩ := hR R
    have hb : b₀ p k ≠ 0 := fun h => by have := congrFun h 2; simp [b₀] at this
    have h6 := H p h0 _ _ _ _ hA hb (hcA.le.trans h4) (hc.le.trans h4) R r1 rβ
    have hpos : 0 < eps p * cond (B₀ p k) :=
      mul_pos (two_zpow_pos _) (cond_pos (Good.rel ⟨h1, h2, h3⟩))
    have h7 : relErr (B₀ p k) (b₀ p k) R.x / (eps p * cond (B₀ p k)) ≤ C := (div_le_iff₀ hpos).2 h6
    have := two_zpow_pos (3 * (k : ℤ) - p)
    linarith

/-- Theorem D, its corollary, and the failure of both kinds of stability. -/
theorem msm_full : FullStatement := ⟨theoremD, unstable⟩

end MSM

#print axioms MSM.msm_full
