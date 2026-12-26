/- The reduced pencil. For a Gram matrix `G` the nonzero eigenvalues of the product of
projections are the nonzero roots of `redDet G`: the lower triangle (with diagonal) of `G` is
multiplied by `z`, except in the last row, whose factor `z` has been divided out. -/
import Mathlib

open Polynomial Matrix

namespace B301Angle

section Ring
variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def redMat (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => if j ≤ i ∧ i ≠ Fin.last m then z * G i j else G i j

def redDet (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R) : R := (redMat G z).det

/-- The unreduced pencil. -/
def pen (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => if j ≤ i then z * G i j else G i j

lemma map_redDet (φ : R →+* S) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R) :
    φ (redDet G z) = redDet (G.map φ) (φ z) := by
  rw [redDet, RingHom.map_det, redDet]
  congr 1
  ext i j
  simp only [redMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma det_pen (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R) :
    (pen G z).det = z * redDet G z := by
  have h : pen G z = (redMat G z).updateRow (Fin.last m) (z • redMat G z (Fin.last m)) := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi
      simp [pen, redMat, Fin.le_last]
    · simp [pen, redMat, hi]
  rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, redDet]

/-- `redDet` with a polynomial argument. -/
noncomputable def redComp (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (w : R) : R[X] :=
  redDet (G.map C) (C w * X)

lemma eval_redComp (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (w z : R) :
    (redComp G w).eval z = redDet G (w * z) := by
  have h := map_redDet (evalRingHom z) (G.map C) (C w * X)
  have hG : (G.map C).map (evalRingHom z) = G := by ext i j; simp
  rw [hG] at h
  simpa [redComp] using h

lemma map_redComp (φ : R →+* S) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (w : R) :
    (redComp G w).map φ = redComp (G.map φ) (φ w) := by
  have h := map_redDet (mapRingHom φ) (G.map C) (C w * X)
  have hG : (G.map C).map (mapRingHom φ) = (G.map φ).map C := by ext i j : 2; simp
  rw [hG] at h
  simpa [redComp] using h

lemma natDegree_redComp_le (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (w : R) :
    (redComp G w).natDegree ≤ m := by
  have hentry : ∀ i j, (redMat (G.map C) (C w * X) i j).natDegree ≤
      if i = Fin.last m then 0 else 1 := by
    intro i j
    simp only [redMat, Matrix.of_apply, Matrix.map_apply]
    by_cases hi : i = Fin.last m
    · simp [hi]
    · rw [if_neg hi]
      split_ifs
      · have : C w * X * C (G i j) = C (w * G i j) * X := by rw [C_mul]; ring
        rw [this]
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      · simp
  have hsum : (∑ i : Fin (m + 1), if i = Fin.last m then 0 else 1) = m := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_ne_last]
  rw [redComp, redDet, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hentry (σ i) i).trans ?_
  rw [Equiv.sum_comp σ fun i => if i = Fin.last m then 0 else 1, hsum]

/-- Gram matrix over any commutative ring; `x i` is column `i`. -/
def gr {n : ℕ} (x : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ∑ k, x i k * x j k

lemma gr_map {n : ℕ} (φ : R →+* S) (x : Fin n → Fin n → R) :
    (gr x).map φ = gr fun i k => φ (x i k) := by
  ext i j
  simp [gr]

end Ring

lemma redDet_zero_ne {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h1 : ∀ i : Fin m, G i.castSucc i.succ ≠ 0) (h2 : G (Fin.last m) 0 ≠ 0) :
    redDet G 0 ≠ 0 := by
  rw [redDet, Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last m)]
  · have htri : ((redMat G 0).submatrix (Fin.last m).succAbove Fin.succ).IsUpperTriangular := by
      intro i j hij
      have hij' : j < i := hij
      have hle : j.succ ≤ i.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact hij'
      simp [redMat, Fin.succAbove_last, hle, Fin.castSucc_ne_last]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
    · simpa [redMat] using h2
    · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      have hnle : ¬ i.succ ≤ i.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      simpa [redMat, Fin.succAbove_last, hnle] using h1 i
  · intro i _ hi
    have : redMat G 0 i 0 = 0 := by simp [redMat, hi]
    rw [this]
    ring
  · simp

/-- A polynomial of degree at most `m` with `m` distinct roots, nonzero at 0. -/
lemma natDegree_eq_of_roots {K : Type*} [Field K] {m : ℕ} {q : K[X]} (h0 : q.eval 0 ≠ 0)
    (hd : q.natDegree ≤ m) {ρ : Fin m → K} (hρ : Function.Injective ρ)
    (hr : ∀ i, q.eval (ρ i) = 0) : q.natDegree = m := by
  refine le_antisymm hd (not_lt.1 fun hlt => h0 ?_)
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hρ hr (by simpa using hlt), eval_zero]

lemma mem_roots_of_eval {K : Type*} [Field K] {m : ℕ} {q : K[X]} (h0 : q.eval 0 ≠ 0)
    (hd : q.natDegree ≤ m) {ρ : Fin m → K} (hρ : Function.Injective ρ)
    (hr : ∀ i, q.eval (ρ i) = 0) {z : K} (hz : q.eval z = 0) : ∃ i, z = ρ i := by
  by_contra hcon
  push Not at hcon
  refine h0 ?_
  have hinj : Function.Injective (Fin.cons z ρ : Fin (m + 1) → K) :=
    Fin.cons_injective_iff.2 ⟨by rintro ⟨i, hi⟩; exact hcon i hi.symm, hρ⟩
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [hz, hr])
    (by simpa using Nat.lt_succ_of_le hd), eval_zero]

end B301Angle
