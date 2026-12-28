import PINKUS.Defs

namespace PINKUS

open Matrix

/-- Every principal minor taken along an injective index map is positive. -/
theorem IsPMatrix.det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPMatrix A)
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] (f : m → Fin n)
    (hf : Function.Injective f) : 0 < (A.submatrix f f).det := by
  classical
  let s : Finset (Fin n) := Finset.univ.image f
  have hs : s.Nonempty := Finset.univ_nonempty.image f
  let g : m → s := fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · rintro ⟨b, hb⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
      exact ⟨a, Subtype.ext ha⟩
  have h := hA s hs
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)] at h
  exact h

/-- The condition alone forces the `x_j` to be independent. -/
theorem PinkusCondition.indep_left {n k : ℕ} {x y : Fin k → Fin n → ℝ}
    (h : PinkusCondition x y) : LinearIndependent ℝ x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨i, hi⟩ := h c (fun h0 => hne (fun j => congrFun h0 j))
  rw [hc] at hi
  simp at hi

/-- The condition alone forces the `y_j` to be independent. -/
theorem PinkusCondition.indep_right {n k : ℕ} {x y : Fin k → Fin n → ℝ}
    (h : PinkusCondition x y) : LinearIndependent ℝ y := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨i, hi⟩ := h c (fun h0 => hne (fun j => congrFun h0 j))
  rw [hc] at hi
  simp at hi

end PINKUS
