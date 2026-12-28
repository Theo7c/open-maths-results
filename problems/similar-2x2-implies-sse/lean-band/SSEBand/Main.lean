import SSEBand.Census
import SSEBand.Large

/-! The band theorem. No hypothesis beyond those of the statement, and no assumed input. -/

namespace SSEBand
open Matrix

/-- All nonnegative matrices of one similarity class in the band are strong shift equivalent. -/
theorem band_M2 {t : ℕ} {p : ℤ} (ht : 1 ≤ t) (hp1 : 3*(t:ℤ) < p) (hp2 : p ≤ 4*(t:ℤ)) {M N : M2}
    (hM : Riv t p M) (h0 : M.NN) (hN : Riv t p N) (h1 : N.NN) {x y z w : ℤ}
    (h : x*w - y*z = 1 ∨ x*w - y*z = -1)
    (e1 : x*N.a+y*N.c = M.a*x+M.b*z) (e2 : x*N.b+y*N.d = M.a*y+M.b*w)
    (e3 : z*N.a+w*N.c = M.c*x+M.d*z) (e4 : z*N.b+w*N.d = M.c*y+M.d*w) : SS M N := by
  have br : ∀ M, Riv (t:ℤ) p M → M.NN → Br M (nxt M) := by
    rcases le_or_gt t 21 with h | h
    · exact small ht h hp1 hp2
    · exact large (by exact_mod_cast h) hp1 hp2
  exact connect (fun n M hR hM hn => walk (fun _ => False) (fun M h1 h2 _ => br M h1 h2) n M hR hM hn
    (fun _ _ h => h)) h hM h0 hN h1 e1 e2 e3 e4

/-- **Theorem.** For every `t ≥ 1`, two nonnegative integer 2×2 matrices that are similar over `ℤ`, with
trace `t` and `3t < -det ≤ 4t`, are strong shift equivalent over `ℤ₊`. -/
theorem band_statement : BandStatement := by
  intro t A B ht htr hd1 hd2 ⟨C, hC⟩
  -- quadruples
  let q (A : Matrix (Fin 2) (Fin 2) ℕ) : M2 := ⟨A 0 0, A 0 1, A 1 0, A 1 1⟩
  have hq : ∀ A, (q A).NN := fun A => ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _,
    Int.natCast_nonneg _⟩
  have hmat : ∀ A, (q A).mat.map Int.toNat = A := by
    intro A; ext i j; fin_cases i <;> fin_cases j <;> simp [q, M2.mat]
  have key : SS (q A) (q B) := by
    set A' := A.map (fun n : ℕ => (n : ℤ)) with hA'
    set B' := B.map (fun n : ℕ => (n : ℤ)) with hB'
    have tr' : B'.trace = A'.trace := by
      rw [← hC, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul]
    have det' : B'.det = A'.det := by
      rw [← hC, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    have trA : (A 0 0 : ℤ) + A 1 1 = t := by
      rw [Matrix.trace_fin_two] at htr; exact_mod_cast htr
    have trB : (B 0 0 : ℤ) + B 1 1 = t := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at tr'
      simp only [hA', hB', Matrix.map_apply] at tr'
      linarith
    have dA : A'.det = (A 0 0 : ℤ) * A 1 1 - A 0 1 * A 1 0 := by rw [Matrix.det_fin_two]; rfl
    have dB : B'.det = (B 0 0 : ℤ) * B 1 1 - B 0 1 * B 1 0 := by rw [Matrix.det_fin_two]; rfl
    -- off-diagonal entries are positive
    have pos : ∀ X : Matrix (Fin 2) (Fin 2) ℕ, (X 0 0 : ℤ) * X 1 1 - X 0 1 * X 1 0 < 0 →
        (0 : ℤ) < X 0 1 ∧ (0 : ℤ) < X 1 0 := by
      intro X hX
      have h0 := mul_nonneg (Int.natCast_nonneg (X 0 0)) (Int.natCast_nonneg (X 1 1))
      have h1 : (0 : ℤ) < X 0 1 * X 1 0 := by linarith
      constructor
      · exact pos_of_mul_pos_left h1 (Int.natCast_nonneg _)
      · exact pos_of_mul_pos_right h1 (Int.natCast_nonneg _)
    have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg _
    have pA := pos A (by linarith)
    have pB := pos B (by linarith)
    have hRA : Riv t (-A'.det) (q A) := ⟨pA.1, pA.2, trA, by simp only [q]; linarith⟩
    have hRB : Riv t (-A'.det) (q B) := ⟨pB.1, pB.2, trB, by simp only [q]; linarith⟩
    -- `A' D = D B'` with `D = C⁻¹`
    set D : Matrix (Fin 2) (Fin 2) ℤ := ((C⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) with hD
    have hDB : D * B' = A' * D := by
      rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul]
    have hdet : D 0 0 * D 1 1 - D 0 1 * D 1 0 = 1 ∨ D 0 0 * D 1 1 - D 0 1 * D 1 0 = -1 := by
      rw [← Matrix.det_fin_two]
      exact Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 (C⁻¹).isUnit)
    have ent : ∀ i j, D i 0 * B' 0 j + D i 1 * B' 1 j = A' i 0 * D 0 j + A' i 1 * D 1 j := by
      intro i j
      have := congrFun (congrFun hDB i) j
      rwa [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at this
    exact band_M2 ht hd1 hd2 hRA (hq A) hRB (hq B) hdet (ent 0 0) (ent 0 1) (ent 1 0) (ent 1 1)
  have := key
  unfold SS SZ at this
  rwa [hmat, hmat] at this

end SSEBand
