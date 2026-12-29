import Mathlib
noncomputable section
/-! The determinant of `s M - G` for two-qubit operators written in Pauli coefficients. Pure real algebra. -/
namespace TCHSH

/-- the matrix of `d + xi X⊗1 + zi Z⊗1 + ix 1⊗X + xx X⊗X + zx Z⊗X + xz X⊗Z + zz Z⊗Z + yy Y⊗Y` -/
def mat4 (d xi zi ix xx zx xz zz yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![d + zi + zz, ix + zx, xi + xz, xx - yy; ix + zx, d + zi - zz, xx + yy, xi - xz;
     xi + xz, xx + yy, d - zi - zz, ix - zx; xx - yy, xi - xz, ix - zx, d - zi + zz]

section
variable (M G : Matrix (Fin 4) (Fin 4) ℝ)
/-- coefficients of `s^2, s, 1` in the 2x2 minors of `s M - G` -/
def m2 (i j k l : Fin 4) : ℝ := M i k * M j l - M i l * M j k
def m1 (i j k l : Fin 4) : ℝ := M i l * G j k + G i l * M j k - M i k * G j l - G i k * M j l
end
/-- expansion of a 4x4 determinant by the first two rows -/
def lap (A B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  A 0 1 0 1 * B 2 3 2 3 - A 0 1 0 2 * B 2 3 1 3 + A 0 1 0 3 * B 2 3 1 2 + A 0 1 1 2 * B 2 3 0 3 - A 0 1 1 3 * B 2 3 0 2 + A 0 1 2 3 * B 2 3 0 1

theorem det_lap0 (N : Matrix (Fin 4) (Fin 4) ℝ) : N.det = lap (m2 N) (m2 N) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, lap, m2]
  ring

theorem det_lap (M G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : (s • M - G).det =
    s ^ 4 * lap (m2 M) (m2 M) + s ^ 3 * (lap (m2 M) (m1 M G) + lap (m1 M G) (m2 M))
      + s ^ 2 * (lap (m2 M) (m2 G) + lap (m1 M G) (m1 M G) + lap (m2 G) (m2 M))
      + s * (lap (m1 M G) (m2 G) + lap (m2 G) (m1 M G)) + lap (m2 G) (m2 G) := by
  have e : ∀ i j k l, m2 (s • M - G) i j k l = s ^ 2 * m2 M i j k l + s * m1 M G i j k l + m2 G i j k l := by
    intro i j k l; simp only [m2, m1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [det_lap0]; simp only [lap, e]; ring

/-- the bounded form of `det (s M - G) / s^3` -/
def coreF (M G : Matrix (Fin 4) (Fin 4) ℝ) (S0 first lin sig : ℝ) : ℝ :=
  S0 * first * 64 - lin + sig * (lap (m2 M) (m2 G) + lap (m1 M G) (m1 M G) + lap (m2 G) (m2 M)
    + sig * (lap (m1 M G) (m2 G) + lap (m2 G) (m1 M G) + sig * lap (m2 G) (m2 G)))

/-- the matrix of `q - W` -/
def matM (al q ca sa cb sb : ℝ) := mat4 q (-(al * ca)) (-(al * sa)) 0 (-(ca * cb * 2)) (-(sa * cb * 2)) (-(ca * sb * 2)) (sa * sb * 2) 0
/-- the matrix of `1 - K` -/
def matG (kXI kZI kIX kXX kZX kXZ kZZ kYY : ℝ) := mat4 (3 / 4) (-kXI) (-kZI) (-kIX) (-kXX) (-kZX) (-kXZ) (-kZZ) (-kYY)
/-- `tr (W^2 (q + W) (1 - K))` -/
def linF (al q ca sa s2a c2a cb sb kXI kZI kIX kXX kZX kXZ kZZ kYY : ℝ) : ℝ :=
  (q * ((al ^ 2 + 4) * (3 / 4) - al * cb * 4 * kIX - s2a * sb * cb * 8 * kYY)
    - (kXI * ((al ^ 2 + 4) * (al * ca) + al * cb * 4 * (ca * cb * 2) + al * c2a * sb * 4 * (ca * sb * 2))
      + kZI * ((al ^ 2 + 4) * (al * sa) + al * cb * 4 * (sa * cb * 2) + al * c2a * sb * 4 * -(sa * sb * 2))
      + kXX * ((al ^ 2 + 4) * (ca * cb * 2) + al * cb * 4 * (al * ca) - s2a * sb * cb * 8 * -(sa * sb * 2))
      + kZX * ((al ^ 2 + 4) * (sa * cb * 2) + al * cb * 4 * (al * sa) + s2a * sb * cb * 8 * (ca * sb * 2))
      + kXZ * ((al ^ 2 + 4) * (ca * sb * 2) + al * c2a * sb * 4 * (al * ca) + s2a * sb * cb * 8 * (sa * cb * 2))
      + kZZ * ((al ^ 2 + 4) * -(sa * sb * 2) + al * c2a * sb * 4 * (al * sa) - s2a * sb * cb * 8 * (ca * cb * 2)))) * 4

section
variable {al q ca sa cb sb : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1) (hq : q ^ 2 = 8 + 2 * al ^ 2)
include ha hb hq
theorem detM : lap (m2 (matM al q ca sa cb sb)) (m2 (matM al q ca sa cb sb))
    = 64 * ((2 * ca * sa) ^ 2 * (sb ^ 2 - (4 - al ^ 2) / 8) ^ 2 + (1 - (2 * ca * sa) ^ 2) * ((4 - al ^ 2) / 8) ^ 2) := by
  simp only [lap, m2, matM, mat4, Matrix.of_apply, Matrix.cons_val]
  linear_combination (al^4*ca^2 + al^4*sa^2 + al^4 - 8*al^2*ca^2*cb^2 - 8*al^2*ca^2*sb^2 - 8*al^2*cb^2*sa^2 - 8*al^2*cb^2 - 2*al^2*q^2 - 8*al^2*sa^2*sb^2 - 8*al^2*sb^2 + 16*ca^2*cb^4 - 224*ca^2*cb^2*sb^2 - 240*ca^2*sb^4 + 256*ca^2*sb^2 + 16*cb^4*sa^2 + 16*cb^4 - 8*cb^2*q^2 + 32*cb^2*sa^2*sb^2 + 32*cb^2*sb^2 - 8*q^2*sb^2 + 16*sa^2*sb^4 + 16*sb^4) * ha + (-8*(al^2 - 32*ca^4*sb^2 + 32*ca^2*sb^2 - 2*cb^2 + q^2 - 2*sb^2 - 2)) * hb + (q^2) * hq
theorem linM (kXI kZI kIX kXX kZX kXZ kZZ kYY : ℝ) :
    lap (m2 (matM al q ca sa cb sb)) (m1 (matM al q ca sa cb sb) (matG kXI kZI kIX kXX kZX kXZ kZZ kYY))
      + lap (m1 (matM al q ca sa cb sb) (matG kXI kZI kIX kXX kZX kXZ kZZ kYY)) (m2 (matM al q ca sa cb sb))
    = -linF al q ca sa (2 * ca * sa) (ca ^ 2 - sa ^ 2) cb sb kXI kZI kIX kXX kZX kXZ kZZ kYY := by
  simp only [lap, m2, m1, matM, matG, mat4, linF, Matrix.of_apply, Matrix.cons_val]
  linear_combination -((4*al^3*ca*kXI + 4*al^3*kZI*sa - 8*al^2*ca*cb*kXX + 8*al^2*ca*kXZ*sb - 8*al^2*cb*kZX*sa - 8*al^2*kZZ*sa*sb - 3*al^2*q - 16*al*ca*cb^2*kXI + 16*al*ca*kXI*sb^2 - 16*al*cb^2*kZI*sa - 16*al*cb*kIX*q + 16*al*kZI*sa*sb^2 + 32*ca*cb^3*kXX + 32*ca*cb^2*kXZ*sb + 32*ca*cb*kXX*sb^2 + 32*ca*kXZ*sb^3 + 32*cb^3*kZX*sa - 32*cb^2*kZZ*sa*sb - 12*cb^2*q + 32*cb*kZX*sa*sb^2 - 32*kZZ*sa*sb^3 - 12*q*sb^2) * ha + (-4*(-4*al*ca*kXI - 4*al*kZI*sa - 8*ca*cb*kXX - 8*ca*kXZ*sb - 8*cb*kZX*sa + 8*kZZ*sa*sb + 3*q)) * hb + (-4*al*ca*kXI - 4*al*kZI*sa - 8*ca*cb*kXX - 8*ca*kXZ*sb - 8*cb*kZX*sa + 8*kZZ*sa*sb + 3*q) * hq)

/-- the determinant is `s^3` times the bounded formula -/
theorem det_core {s S0 first sig : ℝ} (hS : S0 = s * ((4 - al ^ 2) / 8) ^ 2) (hsig : s * sig = 1)
    (hf : first * ((4 - al ^ 2) / 8) ^ 2 = (2 * ca * sa) ^ 2 * (sb ^ 2 - (4 - al ^ 2) / 8) ^ 2 + (1 - (2 * ca * sa) ^ 2) * ((4 - al ^ 2) / 8) ^ 2)
    (kXI kZI kIX kXX kZX kXZ kZZ kYY : ℝ) :
    (s • matM al q ca sa cb sb - matG kXI kZI kIX kXX kZX kXZ kZZ kYY).det
      = s ^ 3 * coreF (matM al q ca sa cb sb) (matG kXI kZI kIX kXX kZX kXZ kZZ kYY) S0 first
        (linF al q ca sa (2 * ca * sa) (ca ^ 2 - sa ^ 2) cb sb kXI kZI kIX kXX kZX kXZ kZZ kYY) sig := by
  rw [det_lap, detM ha hb hq, linM ha hb hq, ← hf, coreF, hS]
  generalize lap _ _ + lap _ _ + lap _ _ = C2
  generalize lap _ _ + lap _ _ = C1
  generalize lap _ _ = C0
  generalize linF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = l
  linear_combination (-s ^ 2 * C2 - s * C1 - s ^ 2 * sig * C1 - C0 * (1 + s * sig + (s * sig) ^ 2)) * hsig
end
end TCHSH
#print axioms TCHSH.det_core
