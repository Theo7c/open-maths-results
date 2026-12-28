import Mathlib

/-! Counting exponent vectors: `ν > D` variables beat `D` variables, even after stretching the degree by a constant. -/

namespace SYMB47A

/-- Number of exponent vectors in `ν` variables of degree `n`. -/
def cnt (ν n : ℕ) : ℕ := (Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n).card

theorem sum_cnt (ν E : ℕ) : ∑ n ∈ Finset.range E, cnt ν n =
    ((Finset.range E).biUnion fun n => Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n).card := by
  rw [Finset.card_biUnion]
  · rfl
  · intro a _ b _ hab
    change Disjoint (Finset.piAntidiag _ a) (Finset.piAntidiag _ b)
    rw [Finset.disjoint_left]
    intro f hf hf'
    exact hab ((Finset.mem_piAntidiag.1 hf).1.symm.trans (Finset.mem_piAntidiag.1 hf').1)

theorem sum_cnt_le (D M : ℕ) : ∑ n ∈ Finset.range M, cnt D n ≤ M ^ D := by
  rw [sum_cnt]
  calc _ ≤ (Fintype.piFinset fun _ : Fin D => Finset.range M).card := by
        refine Finset.card_le_card fun f hf => ?_
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag] at hf
        obtain ⟨n, hn, hs, _⟩ := hf
        rw [Fintype.mem_piFinset]
        intro i
        have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [Finset.mem_range]
        exact lt_of_le_of_lt (this.trans hs.le) hn
    _ = _ := by simp

theorem le_sum_cnt (ν t : ℕ) (hν : 0 < ν) (ht : 0 < t) : t ^ ν ≤ ∑ n ∈ Finset.range (ν * t), cnt ν n := by
  rw [sum_cnt]
  calc t ^ ν = (Fintype.piFinset fun _ : Fin ν => Finset.range t).card := by simp
    _ ≤ _ := by
        refine Finset.card_le_card fun f hf => ?_
        rw [Fintype.mem_piFinset] at hf
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag]
        refine ⟨_, ?_, rfl, fun _ _ => Finset.mem_univ _⟩
        have : ∑ i, f i ≤ ∑ _i : Fin ν, (t - 1) := Finset.sum_le_sum fun i _ => by
          have := Finset.mem_range.1 (hf i); omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
        have h2 : ν * (t - 1) < ν * t := Nat.mul_lt_mul_of_pos_left (by omega) hν
        exact lt_of_le_of_lt this h2

theorem exists_cnt_lt {D ν : ℕ} (c : ℕ) (h : D < ν) :
    ∃ E, ∑ n ∈ Finset.range (c * E), cnt D n < ∑ n ∈ Finset.range E, cnt ν n := by
  set t := (c * ν) ^ D + 1
  refine ⟨ν * t, (sum_cnt_le _ _).trans_lt (lt_of_lt_of_le ?_ (le_sum_cnt ν t (by omega) (by omega)))⟩
  calc (c * (ν * t)) ^ D = (c * ν) ^ D * t ^ D := by rw [← mul_assoc, mul_pow]
    _ < t * t ^ D := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = t ^ (D + 1) := by ring
    _ ≤ t ^ ν := Nat.pow_le_pow_right (by omega) h

end SYMB47A
