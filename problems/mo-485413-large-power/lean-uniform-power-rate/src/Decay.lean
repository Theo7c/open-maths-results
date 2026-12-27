/-
U = `../uniform-in-s-theorem-v2-20261226.md`: (3b) for `Aᵀ`, (3d) and (3e).
Deterministic.  Everything is proved for the common form `cay B L = I - 2 B L⁻¹ Bᵀ` of the
paper's `A` (`L = W + Δ + S`) and `A₀` (`L = I + W`).  No invertibility of `B` is used.
-/
import Mathlib
import NashLemma

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### Euclidean length of a coordinate vector -/

/-- Euclidean length. -/
noncomputable def len (x : Fin d → ℝ) : ℝ := √(x ⬝ᵥ x)

lemma dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma len_nonneg (x : Fin d → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

lemma len_sq (x : Fin d → ℝ) : len x ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (dot_self_nonneg x)

lemma len_eq_norm (x : Fin d → ℝ) : len x = ‖WithLp.toLp 2 x‖ := by
  rw [len, dot_eq_norm, Real.sqrt_sq (norm_nonneg _)]

lemma abs_dot_le (x y : Fin d → ℝ) : |x ⬝ᵥ y| ≤ len x * len y := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (len_nonneg _) (len_nonneg _))
  rw [mul_pow, len_sq, len_sq]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [dotProduct, sq] using this

lemma len_mulVec_le (M : Mat) (x : Fin d → ℝ) : len (M *ᵥ x) ≤ ‖M‖ * len x := by
  rw [len_eq_norm, len_eq_norm]
  exact l2_opNorm_mulVec M (WithLp.toLp 2 x)

lemma norm_le_of_len {M : Mat} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, len (M *ᵥ x) ≤ c * len x) :
    ‖M‖ ≤ c := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have := h x.ofLp
  rwa [len_eq_norm, len_eq_norm] at this

lemma norm_le_of_form {M : Mat} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y x, |y ⬝ᵥ M *ᵥ x| ≤ c * len y * len x) : ‖M‖ ≤ c := by
  refine norm_le_of_len hc fun x => ?_
  rcases (len_nonneg (M *ᵥ x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hc (len_nonneg _)
  · have := h (M *ᵥ x) x
    rw [← len_sq, abs_of_nonneg (sq_nonneg _)] at this
    refine le_of_mul_le_mul_right ?_ h0
    linarith

lemma norm_transpose' (M : Mat) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

lemma norm_sq_eq (M : Mat) : ‖M‖ ^ 2 = ‖Mᵀ * M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self, sq]

lemma dot_mulVec_transpose (M : Mat) (x y : Fin d → ℝ) : y ⬝ᵥ M *ᵥ x = (Mᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-! ### (3a), (3b) for `A` and for `Aᵀ` -/

/-- `Aᵀ` has the same form as `A`, with `Lᵀ` in place of `L`. -/
lemma cay_transpose (B L : Mat) : (cay B L)ᵀ = cay B Lᵀ := by
  simp only [cay, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

lemma form_transpose (B L : Mat)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (p : Fin d → ℝ) :
    (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (Lᵀ - gram B) *ᵥ p := by
  have e : Lᵀ - gram B = (L - gram B)ᵀ := by
    rw [transpose_sub, gram, transpose_mul, transpose_transpose]
  rw [e, dot_mulVec_transpose, transpose_transpose, dotProduct_comm (_ *ᵥ _) p]
  exact hform p

/-- (3a), the energy identity: `|x|² - |Ax|² = 4 ⟨p, (L - W) p⟩`, `p = L⁻¹ Bᵀ x`. -/
lemma energy_identity (B L : Mat) (hL : IsUnit L.det) (x : Fin d → ℝ) :
    x ⬝ᵥ x - (cay B L *ᵥ x) ⬝ᵥ (cay B L *ᵥ x)
      = 4 * ((L⁻¹ * Bᵀ) *ᵥ x ⬝ᵥ (L - gram B) *ᵥ ((L⁻¹ * Bᵀ) *ᵥ x)) := by
  set p := (L⁻¹ * Bᵀ) *ᵥ x with hp
  have hLp : L *ᵥ p = Bᵀ *ᵥ x := by rw [hp, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hL]
  have hA : cay B L *ᵥ x = x - (2 : ℝ) • (B *ᵥ p) := by
    rw [cay, sub_mulVec, one_mulVec, smul_mulVec, hp, mulVec_mulVec, Matrix.mul_assoc]
  have h1 : x ⬝ᵥ (B *ᵥ p) = p ⬝ᵥ L *ᵥ p := by
    rw [hLp, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h2 : (B *ᵥ p) ⬝ᵥ (B *ᵥ p) = p ⬝ᵥ gram B *ᵥ p := by
    rw [gram, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose]
  rw [hA, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_comm (B *ᵥ p) x, h1, h2, sub_mulVec,
    dotProduct_sub]
  simp only [smul_eq_mul]
  ring

/-- `2 |L⁻¹ Bᵀ x|² ≤ |x|² - |Ax|²`. -/
lemma resolvent_energy (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (x : Fin d → ℝ) :
    2 * len ((L⁻¹ * Bᵀ) *ᵥ x) ^ 2 ≤ len x ^ 2 - len (cay B L *ᵥ x) ^ 2 := by
  rw [len_sq, len_sq, len_sq, energy_identity B L hL]
  linarith [hform ((L⁻¹ * Bᵀ) *ᵥ x)]

/-- **(3b) for `Aᵀ`**: `|Bᵀx|² ≤ (‖L‖²/2) (|x|² - |Aᵀx|²)`. -/
theorem coercive_transpose (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (x : Fin d → ℝ) :
    (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x)
      ≤ ‖L‖ ^ 2 / 2 * (x ⬝ᵥ x - ((cay B L)ᵀ *ᵥ x) ⬝ᵥ ((cay B L)ᵀ *ᵥ x)) := by
  rw [cay_transpose, ← norm_transpose' L]
  exact coercive B Lᵀ (by rwa [det_transpose]) (form_transpose B L hform) x

/-! ### (3d) -/

/-- (3d), first estimate, for the common form: `(m+1) ‖A^m (I - A)‖ ≤ ‖L‖`. -/
theorem cay_first_estimate (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (m : ℕ) :
    ((m : ℝ) + 1) * ‖cay B L ^ m * (1 - cay B L)‖ ≤ ‖L‖ := by
  set φ := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) with hφ
  have hLt : IsUnit (Lᵀ).det := by rwa [det_transpose]
  have hft := form_transpose B L hform
  have hadj : ContinuousLinearMap.adjoint (φ (cay B L)) = φ (cay B Lᵀ) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, cay_transpose]
  have hdrop : ∀ (M : Mat) (x : EuclideanSpace ℝ (Fin d)),
      drop (φ M) x = len x.ofLp ^ 2 - len (M *ᵥ x.ofLp) ^ 2 := by
    intro M x
    rw [drop, len_eq_norm, len_eq_norm]
    rfl
  have hA : ‖φ (cay B L)‖ ≤ 1 := by
    have := cay_contraction B L hL hform
    rwa [cstar_norm_def] at this
  have h := energy_lemma (φ (cay B L)) hA (norm_nonneg L) (fun x y => ?_) m
  · simpa only [cstar_norm_def, ← hφ, map_mul, map_pow, map_sub, map_one] using h
  rw [hadj, hdrop, hdrop]
  set p := (L⁻¹ * Bᵀ) *ᵥ x.ofLp with hp
  set q := (Lᵀ⁻¹ * Bᵀ) *ᵥ y.ofLp with hq
  have hx := resolvent_energy B L hL hform x.ofLp
  have hy := resolvent_energy B Lᵀ hLt hft y.ofLp
  rw [← hp] at hx
  rw [← hq] at hy
  have hin : inner ℝ y ((1 - φ (cay B L)) x) = 2 * (q ⬝ᵥ L *ᵥ p) := by
    have e1 : ((1 - φ (cay B L)) x).ofLp = (1 - cay B L) *ᵥ x.ofLp := by
      rw [← map_one φ, ← map_sub, hφ, ofLp_toEuclideanCLM]
    have e2 : 1 - cay B L = (2 : ℝ) • (B * (L⁻¹ * Bᵀ)) := by
      rw [cay, sub_sub_cancel, Matrix.mul_assoc]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, e1, e2, smul_mulVec,
      ← mulVec_mulVec, ← hp, smul_dotProduct, dotProduct_comm, dot_mulVec_transpose B,
      dot_mulVec_transpose L, hq, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hLt, smul_eq_mul]
  rw [hin, Real.norm_eq_abs, sq_abs]
  have h1 : (q ⬝ᵥ L *ᵥ p) ^ 2 ≤ (len q * (‖L‖ * len p)) ^ 2 := by
    rw [← sq_abs (q ⬝ᵥ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_dot_le _ _).trans
      (mul_le_mul_of_nonneg_left (len_mulVec_le _ _) (len_nonneg _))) 2
  have h2 := mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖L‖)
  nlinarith

/-- **(3d), last estimate**: `‖A^m W^{1/2}‖² ≤ C'/m`.  In these coordinates `W^{1/2}` is `B`,
up to an orthogonal factor on the right-hand side: `(m+1) ‖A^m B‖² ≤ ‖L‖³`. -/
theorem cay_sqrt_estimate (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (m : ℕ) :
    ((m : ℝ) + 1) * ‖cay B L ^ m * B‖ ^ 2 ≤ ‖L‖ ^ 3 := by
  set A := cay B L with hA
  have hA1 : ‖A‖ ≤ 1 := cay_contraction B L hL hform
  set δ := ‖A ^ m * (1 - A)‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hfirst : ((m : ℝ) + 1) * δ ≤ ‖L‖ := cay_first_estimate B L hL hform m
  have key : ‖(A ^ m * B)ᵀ‖ ≤ √(‖L‖ ^ 2 * δ) := by
    refine norm_le_of_len (Real.sqrt_nonneg _) fun y => ?_
    set v := (A ^ m)ᵀ *ᵥ y with hv
    have h1 := coercive_transpose B L hL hform v
    rw [← hA, ← len_sq, ← len_sq, ← len_sq] at h1
    have e1 : (A ^ m * B)ᵀ *ᵥ y = Bᵀ *ᵥ v := by rw [transpose_mul, hv, mulVec_mulVec]
    have hv1 : len v ≤ len y := by
      have := len_mulVec_le (A ^ m)ᵀ y
      rw [norm_transpose'] at this
      exact this.trans (mul_le_of_le_one_left (len_nonneg _) (norm_pow_le_one' hA1 m))
    have hw1 : len (Aᵀ *ᵥ v) ≤ len y := by
      have := len_mulVec_le Aᵀ v
      rw [norm_transpose'] at this
      exact (this.trans (mul_le_of_le_one_left (len_nonneg _) hA1)).trans hv1
    have hsub : len v ^ 2 - len (Aᵀ *ᵥ v) ^ 2 ≤ 2 * δ * len y ^ 2 := by
      have e2 : len v ^ 2 - len (Aᵀ *ᵥ v) ^ 2
          = (v - Aᵀ *ᵥ v) ⬝ᵥ v + (v - Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) := by
        rw [len_sq, len_sq, sub_dotProduct, sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ v) v]
        ring
      have e3 : v - Aᵀ *ᵥ v = (A ^ m * (1 - A))ᵀ *ᵥ y := by
        rw [transpose_mul, ← mulVec_mulVec, ← hv, transpose_sub, transpose_one, sub_mulVec,
          one_mulVec]
      have h2 : len (v - Aᵀ *ᵥ v) ≤ δ * len y := by
        rw [e3]
        have := len_mulVec_le (A ^ m * (1 - A))ᵀ y
        rwa [norm_transpose'] at this
      have h3 := (le_abs_self _).trans (abs_dot_le (v - Aᵀ *ᵥ v) v)
      have h4 := (le_abs_self _).trans (abs_dot_le (v - Aᵀ *ᵥ v) (Aᵀ *ᵥ v))
      have h5 := mul_le_mul h2 hv1 (len_nonneg _) (mul_nonneg hδ0 (len_nonneg y))
      have h6 := mul_le_mul h2 hw1 (len_nonneg _) (mul_nonneg hδ0 (len_nonneg y))
      rw [e2]
      linarith
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _))
    rw [e1, mul_pow, Real.sq_sqrt (by positivity)]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hsub (show 0 ≤ ‖L‖ ^ 2 / 2 by positivity)
    linarith
  rw [norm_transpose'] at key
  have h2 : ‖A ^ m * B‖ ^ 2 ≤ ‖L‖ ^ 2 * δ := by
    have := pow_le_pow_left₀ (norm_nonneg _) key 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hfirst (sq_nonneg ‖L‖)
  linarith [show ‖L‖ ^ 2 * ‖L‖ = ‖L‖ ^ 3 by ring]

/-! ### Functions of `W = BᵀB` -/

/-- `f(W)`: same eigenvectors as `W = BᵀB`, eigenvalues `f(g)`. -/
noncomputable def specFn (B : Mat) (f : ℝ → ℝ) : Mat :=
  ((isHermitian_gram B).eigenvectorUnitary : Mat)
    * diagonal (fun i => f ((isHermitian_gram B).eigenvalues i))
    * ((isHermitian_gram B).eigenvectorUnitary : Mat)ᵀ

/-- `Π`: the spectral projection of `W` on `{g ≤ r}`; the paper's `Π_h` is `r = 1/h`. -/
noncomputable def lowProj (B : Mat) (r : ℝ) : Mat := specFn B fun g => if g ≤ r then 1 else 0

lemma eigU_mul (B : Mat) : ((isHermitian_gram B).eigenvectorUnitary : Mat)
    * ((isHermitian_gram B).eigenvectorUnitary : Mat)ᵀ = 1 := by
  have := Unitary.mul_star_self_of_mem (isHermitian_gram B).eigenvectorUnitary.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma eigU_mul' (B : Mat) : ((isHermitian_gram B).eigenvectorUnitary : Mat)ᵀ
    * ((isHermitian_gram B).eigenvectorUnitary : Mat) = 1 := mul_eq_one_comm.1 (eigU_mul B)

lemma eig_nonneg (B : Mat) (i : Fin d) : 0 ≤ (isHermitian_gram B).eigenvalues i := by
  have : (gram B).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  exact this.eigenvalues_nonneg i

lemma specFn_id (B : Mat) : specFn B (fun g => g) = gram B := by
  have := (isHermitian_gram B).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  conv_rhs => rw [this]
  simp [specFn, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

lemma specFn_congr (B : Mat) {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → f x = g x) :
    specFn B f = specFn B g := by
  simp only [specFn, h _ (eig_nonneg B _)]

lemma specFn_one (B : Mat) : specFn B (fun _ => 1) = 1 := by
  rw [specFn, diagonal_one, Matrix.mul_one, eigU_mul]

lemma specFn_mul (B : Mat) (f g : ℝ → ℝ) :
    specFn B f * specFn B g = specFn B fun x => f x * g x := by
  simp only [specFn]
  rw [← diagonal_mul_diagonal]
  calc _ = _ * diagonal _ * ((_ : Mat)ᵀ * _) * diagonal _ * (_ : Mat)ᵀ := by
        simp only [Matrix.mul_assoc]; rfl
    _ = _ := by rw [eigU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma specFn_sub (B : Mat) (f g : ℝ → ℝ) :
    specFn B f - specFn B g = specFn B fun x => f x - g x := by
  simp only [specFn]
  rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma specFn_add (B : Mat) (f g : ℝ → ℝ) :
    specFn B f + specFn B g = specFn B fun x => f x + g x := by
  simp only [specFn]
  rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul]

lemma specFn_pow (B : Mat) (f : ℝ → ℝ) (n : ℕ) : specFn B f ^ n = specFn B fun x => f x ^ n := by
  induction n with
  | zero => simp [specFn_one]
  | succ n ih => rw [pow_succ, ih, specFn_mul]; simp only [pow_succ]

lemma specFn_transpose (B : Mat) (f : ℝ → ℝ) : (specFn B f)ᵀ = specFn B f := by
  simp only [specFn, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

lemma norm_specFn_le (B : Mat) {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, 0 ≤ x → |f x| ≤ c) : ‖specFn B f‖ ≤ c := by
  have hu : ∀ U : Mat, Uᵀ * U = 1 → ‖U‖ ≤ 1 := fun U hU => by
    refine norm_le_one_of_dot fun x => le_of_eq ?_
    rw [dot_mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
  have h1 := hu _ (eigU_mul' B)
  have h2 : ‖((isHermitian_gram B).eigenvectorUnitary : Mat)ᵀ‖ ≤ 1 := by rwa [norm_transpose']
  have h3 : ‖(diagonal fun i => f ((isHermitian_gram B).eigenvalues i) : Mat)‖ ≤ c := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc).2 fun i => h _ (eig_nonneg B i)
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) h2).trans ?_
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h3

/-- `Bᵀ f(BBᵀ) = f(BᵀB) Bᵀ`. -/
lemma intertwine (B : Mat) (f : ℝ → ℝ) : Bᵀ * specFn Bᵀ f = specFn B f * Bᵀ := by
  set U : Mat := ((isHermitian_gram B).eigenvectorUnitary : Mat) with hU
  set V : Mat := ((isHermitian_gram Bᵀ).eigenvectorUnitary : Mat) with hV
  have hUU : Uᵀ * U = 1 := eigU_mul' B
  have hUU' : U * Uᵀ = 1 := eigU_mul B
  have hVV : Vᵀ * V = 1 := eigU_mul' Bᵀ
  have hVV' : V * Vᵀ = 1 := eigU_mul Bᵀ
  set M : Mat := Uᵀ * Bᵀ * V with hM
  have gen : ∀ g : ℝ → ℝ, Bᵀ * specFn Bᵀ g
        = U * (M * diagonal fun i => g ((isHermitian_gram Bᵀ).eigenvalues i)) * Vᵀ ∧
      specFn B g * Bᵀ
        = U * ((diagonal fun i => g ((isHermitian_gram B).eigenvalues i)) * M) * Vᵀ := by
    intro g
    constructor
    · rw [specFn, ← hV, hM]
      calc _ = (U * Uᵀ) * Bᵀ * (V * diagonal _ * Vᵀ) := by rw [hUU', Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    · rw [specFn, ← hU, hM]
      calc _ = U * diagonal _ * Uᵀ * Bᵀ * (V * Vᵀ) := by rw [hVV', Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
  have hid : Bᵀ * specFn Bᵀ (fun g => g) = specFn B (fun g => g) * Bᵀ := by
    rw [specFn_id, specFn_id, gram, gram, transpose_transpose, Matrix.mul_assoc]
  have hcancel : ∀ P Q : Mat, U * P * Vᵀ = U * Q * Vᵀ → P = Q := by
    intro P Q h
    have := congrArg (fun X => Uᵀ * X * V) h
    simp only [Matrix.mul_assoc, hVV, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, hUU, Matrix.one_mul] using this
  have hent := hcancel _ _ ((gen _).1.symm.trans (hid.trans (gen _).2))
  rw [(gen f).1, (gen f).2]
  congr 2
  ext i j
  have h := congrFun (congrFun hent i) j
  rw [mul_diagonal, diagonal_mul] at h ⊢
  by_cases hm : M i j = 0
  · simp [hm]
  · have : (isHermitian_gram Bᵀ).eigenvalues j = (isHermitian_gram B).eigenvalues i :=
      mul_left_cancel₀ hm (h.trans (mul_comm _ _))
    rw [this, mul_comm]

/-- `‖f(W) Bᵀ‖² ≤ sup f(g)² g`. -/
lemma norm_specFn_mul_le (B : Mat) {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, 0 ≤ x → f x ^ 2 * x ≤ c ^ 2) : ‖specFn B f * Bᵀ‖ ≤ c := by
  refine le_of_sq_le_sq ?_ hc
  have e : ((specFn B f * Bᵀ)ᵀ)ᵀ * (specFn B f * Bᵀ)ᵀ = specFn B fun x => f x ^ 2 * x := by
    rw [transpose_transpose, transpose_mul, transpose_transpose, specFn_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, ← gram, ← specFn_id B, specFn_mul, specFn_mul]
    exact specFn_congr B fun x _ => by ring
  rw [← norm_transpose', norm_sq_eq, e]
  refine norm_specFn_le B (sq_nonneg c) fun x hx => ?_
  rw [abs_of_nonneg (by positivity)]
  exact h x hx

/-- Off the bottom of the spectrum of `BBᵀ`, one can divide by `B`: `I - Π = B G` with
`‖G‖² ≤ 1/r = h`.  This replaces `I - Π_h = W^{1/2} H₀^{1/2} (I - Π_h)`. -/
lemma cutoff (B : Mat) {r : ℝ} (hr : 0 < r) :
    ∃ G : Mat, B * G = 1 - lowProj Bᵀ r ∧ ‖G‖ ≤ √(1 / r) := by
  set f : ℝ → ℝ := fun g => if g ≤ r then 0 else 1 / g with hf
  refine ⟨Bᵀ * specFn Bᵀ f, ?_, ?_⟩
  · have : B * (Bᵀ * specFn Bᵀ f) = gram Bᵀ * specFn Bᵀ f := by
      rw [gram, transpose_transpose, Matrix.mul_assoc]
    rw [this, ← specFn_id Bᵀ, specFn_mul, lowProj, ← specFn_one Bᵀ, specFn_sub]
    refine specFn_congr _ fun x _ => ?_
    simp only [hf]
    split_ifs with h
    · simp
    · have : x ≠ 0 := by linarith [not_le.1 h]
      field_simp
      simp
  · rw [intertwine]
    refine norm_specFn_mul_le B (Real.sqrt_nonneg _) fun x hx => ?_
    rw [Real.sq_sqrt (by positivity)]
    simp only [hf]
    split_ifs with h
    · simp; positivity
    · have h := not_le.1 h
      have : (1 / x) ^ 2 * x = 1 / x := by
        have : x ≠ 0 := by linarith
        field_simp
      rw [this]
      exact one_div_le_one_div_of_le hr h.le

/-! ### (3e) -/

/-- **(3e), common form**: `‖A^m (I - Π_h)‖² ≤ ‖L‖³ h/(m+1)` for every `h > 0`, `m ≥ 0`. -/
theorem cay_decay (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (m : ℕ) {h : ℝ}
    (hh : 0 < h) :
    ‖cay B L ^ m * (1 - lowProj Bᵀ (1 / h))‖ ≤ √(‖L‖ ^ 3 * h / ((m : ℝ) + 1)) := by
  obtain ⟨G, hG, hGn⟩ := cutoff B (one_div_pos.2 hh)
  rw [one_div_one_div] at hGn
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ‖cay B L ^ m * B‖ ≤ √(‖L‖ ^ 3 / ((m : ℝ) + 1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm, mul_comm]
    exact cay_sqrt_estimate B L hL hform m
  rw [← hG, ← Matrix.mul_assoc, show ‖L‖ ^ 3 * h / ((m : ℝ) + 1) = ‖L‖ ^ 3 / ((m : ℝ) + 1) * h by
    ring, Real.sqrt_mul (by positivity)]
  exact (norm_mul_le _ _).trans (mul_le_mul h1 hGn (norm_nonneg _) (Real.sqrt_nonneg _))

/-- `A₀` in the coordinates of the product of projections: `(I - BBᵀ)(I + BBᵀ)⁻¹`. -/
lemma symA_transpose_eq_cay (B : Mat) : symA Bᵀ = cay B (1 + gram B) := by
  simpa only [transpose_transpose] using symA_eq_cay Bᵀ

lemma sym_form (B : Mat) (p : Fin d → ℝ) :
    (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (1 + gram B - gram B) *ᵥ p := by
  rw [add_sub_cancel_right, one_mulVec]
  linarith [dot_self_nonneg p]

lemma norm_one_add_gram_le (B : Mat) : ‖1 + gram B‖ ≤ 1 + ‖gram B‖ :=
  (norm_add_le _ _).trans (add_le_add_left
    (norm_le_one_of_dot fun x => by simp) _)

/-- **(3d) and (3e) for the paper's matrices**, under (E1): `Δ ≥ 1/2`, `‖W‖ ≤ 5`,
`‖Δ - 1 + S‖ ≤ C₀`.  `lowProj (cX)ᵀ (1/h)` is the projection on the eigenvalues `≤ 1/h` of
`(cX)(cX)ᵀ`, which is the paper's `Π_h` moved by the orthogonal polar factor of `X`. -/
theorem paper_decay (X : Mat) {c : ℝ} (hc : c ≠ 0) {C₀ : ℝ}
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) (hW : ‖gram (c • X)‖ ≤ 5)
    (hT : ‖delta (c • X) - 1 + skew (c • X)‖ ≤ C₀) (m : ℕ) :
    ((m : ℝ) + 1) * ‖projProduct X ^ m * (1 - projProduct X)‖ ≤ 6 + C₀ ∧
    ((m : ℝ) + 1) * ‖projProduct X ^ m * (c • X)‖ ^ 2 ≤ (6 + C₀) ^ 3 ∧
    ∀ h : ℝ, 0 < h →
      ‖projProduct X ^ m * (1 - lowProj (c • X)ᵀ (1 / h))‖
          ≤ √((6 + C₀) ^ 3 * h / ((m : ℝ) + 1)) ∧
      ‖symA (c • X)ᵀ ^ m * (1 - lowProj (c • X)ᵀ (1 / h))‖
          ≤ √((6 + C₀) ^ 3 * h / ((m : ℝ) + 1)) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans hT
  have hM : ‖middle (c • X)‖ ≤ 6 + C₀ := (norm_middle_le _).trans (by linarith)
  have hM0 : ‖1 + gram (c • X)‖ ≤ 6 + C₀ := (norm_one_add_gram_le _).trans (by linarith)
  have hu := isUnit_det_middle _ hΔ
  have hf := middle_form _ hΔ
  rw [projProduct_eq_cay X hc hΔ, symA_transpose_eq_cay]
  refine ⟨(cay_first_estimate _ _ hu hf m).trans hM, (cay_sqrt_estimate _ _ hu hf m).trans
    (pow_le_pow_left₀ (norm_nonneg _) hM 3), fun h hh => ⟨?_, ?_⟩⟩
  · refine (cay_decay _ _ hu hf m hh).trans (Real.sqrt_le_sqrt ?_)
    gcongr
  · refine (cay_decay _ _ (isUnit_det_one_add_gram _) (sym_form _) m hh).trans
      (Real.sqrt_le_sqrt ?_)
    gcongr

end
end B301

#print axioms B301.coercive_transpose
#print axioms B301.cay_first_estimate
#print axioms B301.cay_sqrt_estimate
#print axioms B301.intertwine
#print axioms B301.cay_decay
#print axioms B301.paper_decay
