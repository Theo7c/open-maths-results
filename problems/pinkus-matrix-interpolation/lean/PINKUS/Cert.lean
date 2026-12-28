import PINKUS.Basic

/-! The explicit `4 × 3` example: premise and exact infeasibility certificate. -/

namespace PINKUS

open Matrix

theorem sign_split {u v : ℝ} (h : v * u ≤ 0) : (0 < u ∧ v ≤ 0) ∨ u = 0 ∨ (u < 0 ∧ 0 ≤ v) := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · exact Or.inr (Or.inr ⟨hu, by by_contra hv; push Not at hv; nlinarith [mul_pos_of_neg_of_neg hv hu]⟩)
  · exact Or.inr (Or.inl hu)
  · exact Or.inl ⟨hu, by by_contra hv; push Not at hv; nlinarith [mul_pos hv hu]⟩

theorem premise_real (a b c : ℝ) (h0 : (-2 * a + 18 * b - 3 * c) * a ≤ 0)
    (h1 : (-11 * a - 2 * b - 3 * c) * b ≤ 0) (h2 : (17 * a + 5 * b + c) * c ≤ 0)
    (h3 : (-a - 12 * b + c) * (-a - b - c) ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases sign_split h0 with ⟨p0, q0⟩ | p0 | ⟨p0, q0⟩ <;>
  rcases sign_split h1 with ⟨p1, q1⟩ | p1 | ⟨p1, q1⟩ <;>
  rcases sign_split h2 with ⟨p2, q2⟩ | p2 | ⟨p2, q2⟩ <;>
  first
  | exact ⟨p0, p1, p2⟩
  | (exfalso; linarith)
  | (exfalso; rcases sign_split h3 with ⟨p3, q3⟩ | p3 | ⟨p3, q3⟩ <;> linarith)

theorem condition₀ : PinkusCondition X₀ Y₀ := by
  intro c hc
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [X₀, Y₀, Fin.sum_univ_three] at h0 h1 h2 h3
  obtain ⟨e0, e1, e2⟩ := premise_real (c 0) (c 1) (c 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  apply hc
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- The matrices with `A X₀ = Y₀`, parametrised by the last column. -/
theorem interpolant_form {A : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ j, A *ᵥ X₀ j = Y₀ j) :
    ∃ t0 t1 t2 t3 : ℝ, A = !![t0 - 2, t0 + 18, t0 - 3, t0; t1 - 11, t1 - 2, t1 - 3, t1;
      t2 + 17, t2 + 5, t2 + 1, t2; t3 - 1, t3 - 12, t3 + 1, t3] := by
  refine ⟨A 0 3, A 1 3, A 2 3, A 3 3, ?_⟩
  have e : ∀ i j, (A *ᵥ X₀ j) i = Y₀ j i := fun i j => congrFun (h j) i
  ext i j
  have e0 := e i 0
  have e1 := e i 1
  have e2 := e i 2
  fin_cases i <;> fin_cases j <;>
    simp [X₀, Y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 ⊢ <;> linarith

theorem no_interpolant₀ : ¬ HasPInterpolant X₀ Y₀ := by
  rintro ⟨A, hA, h⟩
  obtain ⟨t0, t1, t2, t3, rfl⟩ := interpolant_form h
  have d1 := hA.det_pos (![0] : Fin 1 → Fin 4) (by decide)
  have d4 := hA.det_pos (![3] : Fin 1 → Fin 4) (by decide)
  have d23 := hA.det_pos (![1, 2] : Fin 2 → Fin 4) (by decide)
  have d34 := hA.det_pos (![2, 3] : Fin 2 → Fin 4) (by decide)
  have d := hA.det_pos (id : Fin 4 → Fin 4) Function.injective_id
  rw [Matrix.det_fin_one] at d1 d4
  rw [Matrix.det_fin_two] at d23 d34
  simp at d1 d4 d23 d34
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at d
  -- 1784 d₁ + 2245 d₄ + 239 d₂₃ + 487 d₃₄ + 4 d₁₂₃₄ = -461
  linarith

end PINKUS
