import TCHSH.Link
/-! The symmetry `a ↦ π/2 - a`: conjugation by the Hadamard gate on Alice and `X` on Bob. -/
open Matrix Real
open scoped Kronecker ComplexOrder
noncomputable section
namespace TCHSH
def Had : M2 := (1 / √2 : ℂ) • (X + Z)
theorem c2sq : (√2 : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem c2ne : (√2 : ℂ) ≠ 0 := by intro h; have := c2sq; rw [h] at this; norm_num at this
theorem hh : (1 / √2 : ℂ) * (1 / √2 : ℂ) = 1 / 2 := by have := c2ne; field_simp; exact c2sq.symm
macro "two" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]))
theorem HmH (A : M2) : Had * A * Had = (1 / 2 : ℂ) • ((X + Z) * A * (X + Z)) := by
  unfold Had; rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hh]
theorem H1 : Had * 1 * Had = 1 := by rw [HmH]; two <;> norm_num
theorem HX : Had * X * Had = Z := by rw [HmH]; two <;> norm_num
theorem HZ : Had * Z * Had = X := by rw [HmH]; two <;> norm_num
theorem HY : Had * Y * Had = -Y := by rw [HmH]; two <;> ring
theorem X1 : X * 1 * X = 1 := by two
theorem XX : X * X * X = X := by two
theorem XZ : X * Z * X = -Z := by two
theorem XY : X * Y * X = -Y := by two
theorem neg_kron (A B : M2) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext i j; simp [Matrix.kroneckerMap_apply]
theorem kron_neg (A B : M2) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext i j; simp [Matrix.kroneckerMap_apply]
theorem sub_kron (A B C : M2) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by ext i j; simp [Matrix.kroneckerMap_apply, sub_mul]
def UU : M4 := Had ⊗ₖ X
theorem UU_sq : UU * UU = 1 := by
  unfold UU; rw [← Matrix.mul_kronecker_mul, show Had * Had = 1 by simpa using H1, show X * X = 1 by simpa using X1, Matrix.one_kronecker_one]
theorem UU_h : UUᴴ = UU := by
  unfold UU; rw [Matrix.conjTranspose_kronecker]
  congr 1
  · unfold Had; ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
/-- conjugation -/
def Cj (M : M4) : M4 := UU * M * UU
theorem Cj_kron (A B : M2) : Cj (A ⊗ₖ B) = (Had * A * Had) ⊗ₖ (X * B * X) := by unfold Cj UU; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
theorem Cj_add (M N : M4) : Cj (M + N) = Cj M + Cj N := by unfold Cj; rw [Matrix.mul_add, Matrix.add_mul]
theorem Cj_sub (M N : M4) : Cj (M - N) = Cj M - Cj N := by unfold Cj; rw [Matrix.mul_sub, Matrix.sub_mul]
theorem Cj_smul (c : ℂ) (M : M4) : Cj (c • M) = c • Cj M := by unfold Cj; rw [Matrix.mul_smul, Matrix.smul_mul]
theorem Cj_one : Cj 1 = 1 := by unfold Cj; rw [Matrix.mul_one, UU_sq]
theorem Cj_mul (M N : M4) : Cj (M * N) = Cj M * Cj N := by
  unfold Cj
  calc UU * (M * N) * UU = UU * M * 1 * N * UU := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← UU_sq]; simp only [Matrix.mul_assoc]
theorem Cj_Φ (α : ℝ) : Cj (Φ α) = Φ α := by
  unfold Φ
  simp only [Cj_smul, Cj_add, Cj_one, Matrix.add_kronecker, sub_kron, Cj_sub, Cj_kron, H1, HX, HZ, HY, X1, XX, XZ, XY,
    neg_kron, kron_neg, neg_neg]
  module
theorem Cj_W (α a b : ℝ) : Cj (W α (π / 2 - a) b) = W α a b := by
  unfold W obs0 obs1
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have e1 : ((cos b : ℂ) • X + (sin b : ℂ) • Z + ((cos b : ℂ) • X - (sin b : ℂ) • Z)) = (2 * cos b : ℂ) • X := by module
  have e2 : ((cos b : ℂ) • X + (sin b : ℂ) • Z - ((cos b : ℂ) • X - (sin b : ℂ) • Z)) = (2 * sin b : ℂ) • Z := by module
  rw [e1, e2]
  simp only [Cj_smul, Cj_add, Cj_sub, Matrix.add_kronecker, sub_kron, Matrix.smul_kronecker, Matrix.kronecker_smul, Cj_kron, H1, HX, HZ, X1, XX, XZ, kron_neg]
  module
theorem Cj_T {α a b : ℝ} (ha : π / 4 < a) : Cj (T α (π / 2 - a) b) = T α a b := by
  have g1 : g (π / 2 - a) = g a := by unfold g; rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring
  have G1 : Γ (π / 2 - a) = X := if_pos (by linarith)
  have G2 : Γ a = Z := if_neg (by linarith)
  have GB : ∀ x (M : M4), Cj (((1 : M2) ⊗ₖ Γ x) * M * ((1 : M2) ⊗ₖ Γ x)) = ((1 : M2) ⊗ₖ Γ x) * Cj M * ((1 : M2) ⊗ₖ Γ x) := by
    intro x M; rw [Cj_mul, Cj_mul, Cj_kron, H1]; unfold Γ; split_ifs
    · rw [XX]
    · rw [XZ, kron_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  unfold T; rw [Cj_sub, Cj_sub, Cj_smul, Cj_smul, Cj_one, Cj_W]; congr 2
  unfold K ΛA; rw [g1, G1, G2, Cj_add, Cj_smul, Cj_smul, Cj_mul, Cj_mul, Cj_kron, HX, X1]
  have : ∀ x, Cj (ΛB x (Φ α)) = ΛB x (Φ α) := by intro x; unfold ΛB; rw [Cj_add, Cj_smul, Cj_smul, GB, Cj_Φ]
  rw [this]
theorem Cj_psd {M : M4} (h : M.PosSemidef) : (Cj M).PosSemidef := by
  have := h.mul_mul_conjTranspose_same UU; rw [UU_h] at this; exact this
end TCHSH
#print axioms TCHSH.Cj_T
#print axioms TCHSH.Cj_psd
