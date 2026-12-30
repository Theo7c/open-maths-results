import PINKUSSTP.Signs

/-! Passing from `n` to `n + 1`: repeat the last coordinate of every `x_j`. -/

namespace PINKUSSTP

open Matrix

variable {m n k : ℕ}

/-- Repeats the last position. -/
def dbl (n : ℕ) (i : Fin (n + 2)) : Fin (n + 1) := ⟨min i.val n, by omega⟩

theorem dbl_mono : Monotone (dbl n) := fun a b h => by
  simp only [dbl, Fin.le_def] at h ⊢
  omega

theorem dbl_castSucc (i : Fin (n + 1)) : dbl n i.castSucc = i := by
  ext; simp [dbl]; omega

theorem dbl_last : dbl n (Fin.last (n + 1)) = Fin.last n := by
  ext; simp [dbl]

theorem Sminus_dbl (u : Fin (n + 1) → ℝ) : Sminus (u ∘ dbl n) = Sminus u := by
  unfold Sminus
  congr 1
  ext p
  constructor
  · rintro ⟨f, hf, ha⟩
    refine ⟨dbl n ∘ f, ?_, ha⟩
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    refine lt_of_le_of_ne (dbl_mono (hf Fin.castSucc_lt_succ).le) fun h => ?_
    have := ha i
    simp only [Function.comp] at this h
    rw [h] at this
    exact absurd this (not_lt.mpr (mul_self_nonneg _))
  · rintro ⟨f, hf, ha⟩
    refine ⟨Fin.castSucc ∘ f, Fin.strictMono_castSucc.comp hf, fun i => ?_⟩
    simpa [dbl_castSucc] using ha i

theorem IsFirst.dbl {u : Fin (n + 1) → ℝ} {i : Fin (n + 2)} (h : IsFirst (u ∘ dbl n) i) :
    IsFirst u (dbl n i) := by
  refine ⟨h.1, fun j hj => ?_⟩
  have : j.castSucc < i := by
    simp only [PINKUSSTP.dbl, Fin.lt_def] at hj ⊢
    simp; omega
  simpa [dbl_castSucc] using h.2 _ this

theorem IsLast.dbl {u : Fin (n + 1) → ℝ} {i : Fin (n + 2)} (h : IsLast (u ∘ dbl n) i) :
    IsLast u (dbl n i) := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hjn : n + 1 > j.val := j.isLt
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
  · have : i < j.castSucc := by
      simp only [PINKUSSTP.dbl, Fin.lt_def] at hj ⊢
      simp; omega
    simpa [dbl_castSucc] using h.2 _ this
  · have hi : i.val < n := by
      simp only [PINKUSSTP.dbl, Fin.lt_def] at hj; omega
    have : i < Fin.last (n + 1) := by
      simp [Fin.lt_def]; omega
    have hj' : j = Fin.last n := Fin.ext heq
    simpa [dbl_last, hj'] using h.2 _ this

/-- Adds the last two columns of `A`. -/
def merge (A : Matrix (Fin m) (Fin (n + 2)) ℝ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun r j => A r j.castSucc + if j = Fin.last n then A r (Fin.last (n + 1)) else 0

theorem merge_mulVec (A : Matrix (Fin m) (Fin (n + 2)) ℝ) (u : Fin (n + 1) → ℝ) :
    merge A *ᵥ u = A *ᵥ (u ∘ dbl n) := by
  ext r
  simp only [mulVec, dotProduct, merge, of_apply, Function.comp]
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  simp only [dbl_castSucc, dbl_last, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (Fin.last n)]
  simp

theorem merge_isSTP {A : Matrix (Fin m) (Fin (n + 2)) ℝ} (hA : IsSTP A) : IsSTP (merge A) := by
  intro r f g hf hg
  have hg' : StrictMono (Fin.castSucc ∘ g) := Fin.strictMono_castSucc.comp hg
  by_cases h : ∃ a, g a = Fin.last n
  · obtain ⟨a, ha⟩ := h
    let g2 : Fin r → Fin (n + 2) := Function.update (Fin.castSucc ∘ g) a (Fin.last (n + 1))
    have hg2 : StrictMono g2 := by
      intro b c hbc
      have hb : b ≠ a := by
        rintro rfl
        have := hg hbc
        rw [ha] at this
        exact absurd this (not_lt.mpr (Fin.le_last _))
      by_cases hc : c = a
      · subst hc
        simp [g2, Function.update_of_ne hb, Fin.castSucc_lt_last]
      · simpa [g2, Function.update_of_ne hb, Function.update_of_ne hc] using hg' hbc
    have split : (merge A).submatrix f g =
        ((merge A).submatrix f g).updateCol a
          ((fun i => A (f i) (g a).castSucc) + fun i => A (f i) (Fin.last (n + 1))) := by
      ext i j
      by_cases hj : j = a
      · subst hj
        simp [merge, ha]
      · simp [updateCol_ne hj]
    have e1 : ((merge A).submatrix f g).updateCol a (fun i => A (f i) (g a).castSucc)
        = A.submatrix f (Fin.castSucc ∘ g) := by
      ext i j
      by_cases hj : j = a
      · subst hj; simp
      · have : g j ≠ Fin.last n := fun h => hj (hg.injective (h.trans ha.symm))
        simp [updateCol_ne hj, merge, this]
    have e2 : ((merge A).submatrix f g).updateCol a (fun i => A (f i) (Fin.last (n + 1)))
        = A.submatrix f g2 := by
      ext i j
      by_cases hj : j = a
      · subst hj; simp [g2]
      · have : g j ≠ Fin.last n := fun h => hj (hg.injective (h.trans ha.symm))
        simp [updateCol_ne hj, merge, this, g2, Function.update_of_ne hj]
    rw [split, det_updateCol_add, e1, e2]
    exact add_pos (hA r f _ hf hg') (hA r f _ hf hg2)
  · push Not at h
    have : (merge A).submatrix f g = A.submatrix f (Fin.castSucc ∘ g) := by
      ext i j
      simp [merge, h j]
    rw [this]
    exact hA r f _ hf hg'

theorem SufficiencyFails.succ (h : SufficiencyFails m (n + 1) k) :
    SufficiencyFails m (n + 2) k := by
  obtain ⟨x, y, hx, hc, hno⟩ := h
  have hsum : ∀ c : Fin k → ℝ, ∑ j, c j • (x j ∘ dbl n) = (∑ j, c j • x j) ∘ dbl n := by
    intro c; ext i; simp [Finset.sum_apply]
  refine ⟨fun j => x j ∘ dbl n, y, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hx ⊢
    intro c h0 j
    refine hx c ?_ j
    ext i
    have := congrFun h0 i.castSucc
    rw [hsum] at this
    simpa [dbl_castSucc] using this
  · intro c hc0
    obtain ⟨h1, h2⟩ := hc c hc0
    rw [hsum, Sminus_dbl]
    refine ⟨h1, fun he hne s hs hsm => ?_⟩
    obtain ⟨hf, hl⟩ := h2 he hne s hs hsm
    refine ⟨fun a i ha hi => ?_, fun a i ha hi => ?_⟩
    · exact hf a _ ha hi.dbl
    · exact hl a _ ha hi.dbl
  · rintro ⟨A, hA, hAx⟩
    exact hno ⟨merge A, merge_isSTP hA, fun j => by rw [merge_mulVec]; exact hAx j⟩

theorem SufficiencyFails.of_le {n n' : ℕ} (h : SufficiencyFails m n k) (hn : 1 ≤ n)
    (hle : n ≤ n') : SufficiencyFails m n' k := by
  induction hle with
  | refl => exact h
  | @step b hb ih =>
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by have : n ≤ b := hb; omega⟩
    exact ih.succ

end PINKUSSTP
