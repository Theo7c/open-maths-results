import SSEBand.Statement

/-! Elementary moves written with integer matrices, and quadruples for 2×2 matrices. -/

namespace SSEBand
open Matrix

theorem SSE.refl (A : SqMat) : SSE A A := Relation.EqvGen.refl A
theorem SSE.symm {A B : SqMat} (h : SSE A B) : SSE B A := Relation.EqvGen.symm _ _ h
theorem SSE.trans {A B C : SqMat} (h : SSE A B) (h' : SSE B C) : SSE A C := Relation.EqvGen.trans _ _ _ h h'

/-- Transposing a chain. -/
theorem SSE.transpose {A B : SqMat} (h : SSE A B) : SSE ⟨A.1, A.2ᵀ⟩ ⟨B.1, B.2ᵀ⟩ := by
  induction h with
  | rel A B h =>
    obtain ⟨R, S, h1, h2⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨Sᵀ, Rᵀ, by simp [h1, transpose_mul], by simp [h2, transpose_mul]⟩
  | refl A => exact SSE.refl _
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih1 ih2 => exact ih1.trans ih2

/-- Strong shift equivalence of integer matrices (meaningful when the entries are nonnegative). -/
def SZ {m n : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Prop := SSE ⟨m, X.map Int.toNat⟩ ⟨n, Y.map Int.toNat⟩

theorem toNat_mul {a b c : ℕ} (R : Matrix (Fin a) (Fin b) ℤ) (S : Matrix (Fin b) (Fin c) ℤ)
    (hR : ∀ i j, 0 ≤ R i j) (hS : ∀ i j, 0 ≤ S i j) :
    (R * S).map Int.toNat = R.map Int.toNat * S.map Int.toNat := by
  ext i j
  have h : 0 ≤ (R * S) i j := by
    rw [mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hR i k) (hS k j)
  apply Nat.cast_injective (R := ℤ)
  simp only [map_apply, mul_apply] at h ⊢
  rw [Int.toNat_of_nonneg h]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.toNat_of_nonneg (hR i k), Int.toNat_of_nonneg (hS k j)]

theorem SZ.step {m n : ℕ} {X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (R : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (S : Matrix (Fin (n + 1)) (Fin (m + 1)) ℤ) (hR : ∀ i j, 0 ≤ R i j) (hS : ∀ i j, 0 ≤ S i j)
    (h1 : X = R * S) (h2 : Y = S * R) : SZ X Y :=
  Relation.EqvGen.rel _ _ ⟨R.map Int.toNat, S.map Int.toNat, by simp only [h1, toNat_mul R S hR hS],
    by simp only [h2, toNat_mul S R hS hR]⟩

/-- One link of a chain: `X = R S`, then continue from `S R`. -/
theorem SZ.cons {l m n : ℕ} {X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    {Y : Matrix (Fin (l + 1)) (Fin (l + 1)) ℤ} (R : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (S : Matrix (Fin (n + 1)) (Fin (m + 1)) ℤ) (hR : ∀ i j, 0 ≤ R i j) (hS : ∀ i j, 0 ≤ S i j)
    (h1 : X = R * S) (h : SZ (S * R) Y) : SZ X Y :=
  (SZ.step R S hR hS h1 rfl).trans h

/-- The integer 2×2 matrix `[[a, b], [c, d]]`. -/
structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace M2
def mat (M : M2) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℤ := !![M.a, M.b; M.c, M.d]
/-- Conjugation by the swap. -/
def P (M : M2) : M2 := ⟨M.d, M.c, M.b, M.a⟩
/-- Transpose. -/
def T (M : M2) : M2 := ⟨M.a, M.c, M.b, M.d⟩
/-- All entries are nonnegative. -/
def NN (M : M2) : Prop := 0 ≤ M.a ∧ 0 ≤ M.b ∧ 0 ≤ M.c ∧ 0 ≤ M.d
instance (M : M2) : Decidable M.NN := by unfold NN; infer_instance
@[simp] theorem P_P (M : M2) : M.P.P = M := rfl
end M2

/-- Strong shift equivalence of 2×2 matrices given by quadruples. -/
def SS (M N : M2) : Prop := SZ M.mat N.mat

theorem SS.refl (M : M2) : SS M M := SSE.refl _
theorem SS.symm {M N : M2} (h : SS M N) : SS N M := SSE.symm h
theorem SS.trans {M N K : M2} (h : SS M N) (h' : SS N K) : SS M K := SSE.trans h h'

theorem mat_T (M : M2) : M.T.mat = M.matᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem SS.T {M N : M2} (h : SS M N) : SS M.T N.T := by
  have := SSE.transpose h
  unfold SS SZ; rw [mat_T, mat_T]; exact this

/-- Entrywise nonnegativity of a numerical matrix, by evaluation. -/
theorem nnd {a b : ℕ} {X : Fin a → Fin b → ℤ}
    (h : decide (∀ i : Fin a, ∀ j : Fin b, (0 : ℤ) ≤ X i j) = true) : ∀ i j, 0 ≤ X i j :=
  of_decide_eq_true h

/-- Entrywise nonnegativity of an explicit matrix. -/
macro "nneg" : tactic => `(tactic|
  (intro i j; fin_cases i <;> fin_cases j <;> simp <;> first | done | linarith | positivity))
/-- Equality of explicit matrix products. -/
macro "meq" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;> simp [M2.mat, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | done | ring1 | linarith))

/-- One 2×2 move. -/
theorem SS.fac (p q r s x y z w : ℤ) (h : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w) :
    SS ⟨p*x+q*z, p*y+q*w, r*x+s*z, r*y+s*w⟩ ⟨x*p+y*r, x*q+y*s, z*p+w*r, z*q+w*s⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  exact SZ.step !![p, q; r, s] !![x, y; z, w] (by nneg) (by nneg) (by meq) (by meq)

theorem SS.swap (M : M2) (h : M.NN) : SS M M.P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := SS.fac M.b M.a M.d M.c 0 1 1 0 ⟨h2, h1, h4, h3, le_rfl, zero_le_one, zero_le_one, le_rfl⟩
  simpa [M2.P] using this

theorem M2.NN.P {M : M2} (h : M.NN) : M.P.NN := ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
theorem M2.NN.T {M : M2} (h : M.NN) : M.T.NN := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

theorem SS.PP {M N : M2} (hM : M.NN) (hN : N.NN) (h : SS M N) : SS M.P N.P :=
  (SS.swap M hM).symm.trans (h.trans (SS.swap N hN))

end SSEBand
