import PINKUS.Basic

/-! Padding: a failure for `(n, k)` gives failures for `(n+1, k)` and `(n+1, k+1)`. -/

namespace PINKUS

open Matrix

theorem comb_apply {n k : ℕ} (x : Fin k → Fin n → ℝ) (c : Fin k → ℝ) (i : Fin n) :
    (∑ j, c j • x j) i = ∑ j, c j * x j i := by
  simp [Finset.sum_apply]

/-- Append a zero coordinate. -/
def ext0 {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) v 0

@[simp] theorem ext0_castSucc {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ext0 v i.castSucc = v i := by
  simp [ext0]

@[simp] theorem ext0_last {n : ℕ} (v : Fin n → ℝ) : ext0 v (Fin.last n) = 0 := by
  simp [ext0]

/-- `diag(X, 1)`, by columns. -/
def extDiag {n k : ℕ} (x : Fin k → Fin n → ℝ) : Fin (k + 1) → Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => Fin (n + 1) → ℝ) (fun j => ext0 (x j)) (Pi.single (Fin.last n) 1)

@[simp] theorem extDiag_castSucc {n k : ℕ} (x : Fin k → Fin n → ℝ) (j : Fin k) :
    extDiag x j.castSucc = ext0 (x j) := by
  simp [extDiag]

@[simp] theorem extDiag_last {n k : ℕ} (x : Fin k → Fin n → ℝ) :
    extDiag x (Fin.last k) = Pi.single (Fin.last n) 1 := by
  simp [extDiag]

/-- The leading principal block of an interpolant of padded data interpolates the data. -/
theorem hasPInterpolant_of_ext0 {n k : ℕ} {x y : Fin k → Fin n → ℝ}
    (h : HasPInterpolant (fun j => ext0 (x j)) (fun j => ext0 (y j))) : HasPInterpolant x y := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A.submatrix Fin.castSucc Fin.castSucc, ?_, fun j => ?_⟩
  · intro s hs
    have : Nonempty s := hs.to_subtype
    exact hA.det_pos (fun i : s => (i : Fin n).castSucc)
      ((Fin.castSucc_injective n).comp Subtype.val_injective)
  · funext i
    have e := congrFun (h j) i.castSucc
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] using e

theorem fails_row {n k : ℕ} (h : SufficiencyFails n k) : SufficiencyFails (n + 1) k := by
  obtain ⟨x, y, _, _, hc, hn⟩ := h
  have hc' : PinkusCondition (fun j => ext0 (x j)) (fun j => ext0 (y j)) := by
    intro c hc0
    obtain ⟨i, hi⟩ := hc c hc0
    refine ⟨i.castSucc, ?_⟩
    rw [comb_apply, comb_apply] at hi ⊢
    simpa using hi
  exact ⟨_, _, hc'.indep_left, hc'.indep_right, hc', fun h => hn (hasPInterpolant_of_ext0 h)⟩

theorem fails_diag {n k : ℕ} (h : SufficiencyFails n k) : SufficiencyFails (n + 1) (k + 1) := by
  obtain ⟨x, y, _, _, hc, hn⟩ := h
  have hc' : PinkusCondition (extDiag x) (extDiag y) := by
    intro c hc0
    by_cases ht : c (Fin.last k) = 0
    · have hne : (fun j : Fin k => c j.castSucc) ≠ 0 := by
        intro h0
        apply hc0
        funext j
        refine Fin.lastCases ht (fun j => ?_) j
        exact congrFun h0 j
      obtain ⟨i, hi⟩ := hc _ hne
      refine ⟨i.castSucc, ?_⟩
      rw [comb_apply, comb_apply] at hi ⊢
      simpa [Fin.sum_univ_castSucc, ht] using hi
    · refine ⟨Fin.last n, ?_⟩
      rw [comb_apply, comb_apply]
      simpa [Fin.sum_univ_castSucc] using mul_self_pos.mpr ht
  refine ⟨_, _, hc'.indep_left, hc'.indep_right, hc', ?_⟩
  rintro ⟨A, hA, h⟩
  refine hn (hasPInterpolant_of_ext0 ⟨A, hA, fun j => ?_⟩)
  have := h j.castSucc
  simpa using this

end PINKUS
