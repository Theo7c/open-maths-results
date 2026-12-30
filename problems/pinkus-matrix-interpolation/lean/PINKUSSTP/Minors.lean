import PINKUSSTP.Defs

/-! The two kinds of minor used to rule out an interpolant. -/

namespace PINKUSSTP

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

theorem IsSTP.entry (hA : IsSTP A) (i : Fin m) (j : Fin n) : 0 < A i j := by
  have h := hA 1 (fun _ => i) (fun _ => j)
    (fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl _))
    (fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl _))
  simpa using h

theorem strictMono_pair {N : ℕ} {a b : Fin N} (h : a < b) : StrictMono ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem IsSTP.two (hA : IsSTP A) {i i' : Fin m} {j j' : Fin n} (hi : i < i') (hj : j < j') :
    0 < A i j * A i' j' - A i j' * A i' j := by
  have h := hA 2 ![i, i'] ![j, j'] (strictMono_pair hi) (strictMono_pair hj)
  rwa [Matrix.det_fin_two] at h

end PINKUSSTP
