/- Bridge D4, part 1: the characteristic polynomial of `A` is that of `1 - (low W)⁻¹ W`, with
multiplicities, for the normalised Gram matrix `W` of any vectors with the given directions.
Uses only B301. -/
import B301.Final

open Matrix Finset B301
open OMA.S_mo_485413_large_power

namespace B301Sharp

variable {d : ℕ}

lemma wish_diag_pos (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (i : Fin d) : 0 < wish x i i := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have h1 : gram (coord v) i i = 1 := det_coord_unit v i
  rw [det_wish_apply x c v hx, h1, mul_one]
  exact mul_pos (inv_pos.2 hd) (mul_pos (hx.1 i) (hx.1 i))

/-- The characteristic polynomial of `A` in terms of `W = wish x`. -/
theorem charpoly_matA_wish (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) :
    (matA v).charpoly = (1 - (low (wish x))⁻¹ * wish x).charpoly := by
  set G : Matrix (Fin d) (Fin d) ℝ := gram (coord v) with hG
  set Lo : Matrix (Fin d) (Fin d) ℝ := low G with hLo
  have hLoU : IsUnit Lo.det := det_isUnit_low v
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal c
  let C' : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i => (c i)⁻¹
  have hCC' : C * C' = 1 := by
    change Matrix.diagonal c * Matrix.diagonal (fun i => (c i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hx.1 i).ne'
  have hC'C : C' * C = 1 := by
    change Matrix.diagonal (fun i => (c i)⁻¹) * Matrix.diagonal c = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hx.1 i).ne'
  have hentry : ∀ (N : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
      ((d : ℝ)⁻¹ • (C * N * C)) i j = (d : ℝ)⁻¹ * (c i * c j * N i j) := by
    intro N i j
    have h1 : (C * N * C) i j = c i * N i j * c j := by
      change (Matrix.diagonal c * N * Matrix.diagonal c) i j = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Matrix.smul_apply, smul_eq_mul, h1]
    ring
  have hW : wish x = (d : ℝ)⁻¹ • (C * G * C) := by
    ext i j
    rw [hentry]
    exact det_wish_apply x c v hx i j
  have hLW : low (wish x) = (d : ℝ)⁻¹ • (C * Lo * C) := by
    ext i j
    rw [hentry]
    exact det_low_wish_apply x c v hx i j
  have hU : IsUnit (low (wish x)).det := by
    rw [det_low]
    exact (Finset.prod_pos fun i _ => wish_diag_pos x c v hx i).ne'.isUnit
  have hK : (low (wish x))⁻¹ * wish x = C' * (Lo⁻¹ * G) * C := by
    have h1 : low (wish x) * (C' * (Lo⁻¹ * G) * C) = wish x := by
      calc low (wish x) * (C' * (Lo⁻¹ * G) * C)
          = (d : ℝ)⁻¹ • (C * Lo * (C * C') * (Lo⁻¹ * G) * C) := by
            rw [hLW, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = (d : ℝ)⁻¹ • (C * (Lo * (Lo⁻¹ * G)) * C) := by
            rw [hCC', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = wish x := by rw [Matrix.mul_nonsing_inv_cancel_left _ _ hLoU, hW]
    calc (low (wish x))⁻¹ * wish x
        = (low (wish x))⁻¹ * (low (wish x) * (C' * (Lo⁻¹ * G) * C)) := by rw [h1]
      _ = C' * (Lo⁻¹ * G) * C := Matrix.nonsing_inv_mul_cancel_left _ _ hU
  have hsim : 1 - (low (wish x))⁻¹ * wish x = C' * ((1 - Lo⁻¹ * G) * C) := by
    rw [hK, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hC'C]
    simp only [Matrix.mul_assoc]
  calc (matA v).charpoly = (1 - Lo⁻¹ * G).charpoly := charpoly_matA v
    _ = ((1 - Lo⁻¹ * G) * C * C').charpoly := by
        rw [Matrix.mul_assoc, hCC', Matrix.mul_one]
    _ = (C' * ((1 - Lo⁻¹ * G) * C)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = _ := by rw [hsim]

end B301Sharp

#check @B301Sharp.charpoly_matA_wish
#print axioms B301Sharp.charpoly_matA_wish
