import PINKUSSTP.Two
import PINKUSSTP.Tail

namespace PINKUSSTP

open Matrix

/-- Two vectors: the condition is not sufficient for any `m ≥ 2` and `n ≥ 4`. -/
theorem stp_fails_two_vectors (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) : SufficiencyFails m n 2 :=
  fails_two m n hm hn

/-- Two rows: the condition is not sufficient for any `n ≥ 4` and `2 ≤ k ≤ n - 1`. -/
theorem stp_fails_two_rows (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    SufficiencyFails 2 n k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact fails_two 2 n le_rfl hn
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
    exact (fails_tail r).of_le (by omega) (by omega)

/-- Pinkus's conjecture of Section 4 is false. -/
theorem pinkus_stp_conjecture_false : ¬ PinkusSTPConjecture := by
  intro h
  obtain ⟨x, y, hx, hc, hno⟩ := stp_fails_two_vectors 2 4 le_rfl le_rfl
  exact hno (h 2 4 2 x y hx hc)

/-! Non-vacuity: STP matrices and interpolants exist, and the condition can fail. -/

/-- The `2 × n` matrix with rows `1, 1, …` and `1, 2, …, n` is strictly totally positive. -/
theorem exists_stp_two_rows (n : ℕ) : ∃ A : Matrix (Fin 2) (Fin n) ℝ, IsSTP A := by
  refine ⟨Matrix.of fun i j => if i = 0 then 1 else (j : ℝ) + 1, fun r f g hf hg => ?_⟩
  have hr : r ≤ 2 := by simpa using Fintype.card_le_of_injective f hf.injective
  match r, hr with
  | 0, _ => simp
  | 1, _ =>
    rw [det_fin_one]
    simp only [submatrix_apply, of_apply]
    split <;> positivity
  | 2, _ =>
    have hf01 : f 0 < f 1 := hf (by decide)
    have e0 : f 0 = 0 := by omega
    have e1 : f 1 = 1 := by omega
    have hg01 : ((g 0 : ℕ) : ℝ) < ((g 1 : ℕ) : ℝ) := by
      exact_mod_cast hg (show (0 : Fin 2) < 1 by decide)
    rw [det_fin_two]
    simp [e0, e1, hg01]

/-- For the very `x` of each family there are data with an STP interpolant. -/
theorem exists_interpolable {n k : ℕ} (x : Fin k → Fin n → ℝ) :
    ∃ y : Fin k → Fin 2 → ℝ, HasSTPInterpolant x y := by
  obtain ⟨A, hA⟩ := exists_stp_two_rows n
  exact ⟨fun j => A *ᵥ x j, A, hA, fun _ => rfl⟩

/-- The zero matrix is not strictly totally positive. -/
example : ¬ IsSTP (0 : Matrix (Fin 1) (Fin 1) ℝ) := fun h => by
  have := h 1 id id strictMono_id strictMono_id
  simp at this

/-- The condition fails for `y = 0`, `x = (1, 1)`. -/
example : ¬ Condition (m := 2) ![(![1, 1] : Fin 2 → ℝ)] ![0] := by
  intro h
  have h1 := (h ![1] (fun e => by simpa using congrFun e 0)).1
  have h2 : Sminus (![1, 1] : Fin 2 → ℝ) = 0 := by
    have := Splus_eq_zero (w := (![1, 1] : Fin 2 → ℝ)) (σ := 1)
      (fun i => by fin_cases i <;> simp)
    refine Nat.le_zero.mp (Sminus_le fun p hp => ?_)
    rcases p with _ | p
    · exact le_rfl
    · obtain ⟨f, _, ha⟩ := hp
      have := ha 0
      have pos : ∀ i : Fin 2, (0:ℝ) < ![1, 1] i := fun i => by fin_cases i <;> simp
      exact absurd this (not_lt.mpr (mul_pos (pos _) (pos _)).le)
  simp [Splus, h2] at h1

end PINKUSSTP

#print axioms PINKUSSTP.stp_fails_two_vectors
#print axioms PINKUSSTP.stp_fails_two_rows
#print axioms PINKUSSTP.pinkus_stp_conjecture_false
#print axioms PINKUSSTP.exists_stp_two_rows
#print axioms PINKUSSTP.exists_interpolable
