import WIT32.Defs

/-! # "n large" estimates -/
namespace WIT32

lemma absorb (K c : ℝ) (hc : 0 < c) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, K * (n : ℝ) ^ t ≤ c * (n : ℝ) ^ (t + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K / c)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : K / c ≤ n := hN.trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hc] at h1
  calc K * (n : ℝ) ^ t ≤ (n * c) * (n : ℝ) ^ t := by gcongr
    _ = _ := by ring

lemma choose_lower (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, c * n ≤ m → c' * (n : ℝ) ^ k ≤ m.choose k := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * k / c)
  refine ⟨(c / 2) ^ k / k.factorial, by positivity, N, fun n hn m hm => ?_⟩
  have h1 : 2 * k / c ≤ n := hN.trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hc] at h1
  have h2 : c / 2 * n ≤ ((m + 1 - k : ℕ) : ℝ) := by
    have : (m : ℝ) + 1 ≤ ((m + 1 - k : ℕ) : ℝ) + k := by exact_mod_cast (by omega)
    linarith
  calc (c / 2) ^ k / k.factorial * (n : ℝ) ^ k = (c / 2 * n) ^ k / k.factorial := by
        rw [mul_pow]; ring
    _ ≤ ((m + 1 - k : ℕ) : ℝ) ^ k / k.factorial := by gcongr
    _ ≤ _ := Nat.pow_le_choose k m

end WIT32
