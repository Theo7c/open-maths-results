/-
Step M7, deterministic part (`uniform-power-rate.md`, section 5, estimate (6)), by a route that is
NOT the paper's. The paper integrates resolvents over a contour and splits the radii. Here, for
`A = 1 - 2 B L⁻¹ Bᵀ`, `A' = 1 - 2 B L'⁻¹ Bᵀ` and every `n ≥ 1`,
`‖A^n - A'^n‖_F ≤ 232 M⁴ ‖R (L - L') R‖_F`, `R = (1 + n W)^{-1/2}`,
by summation by parts. No lower bound for `g₁` (G4) is used, and `n` is unrestricted.
-/
import PowerDiff

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- What is used of the matrix `L`: invertible, `L - W ≥ 1/2` as a form, `‖L‖ ≤ M`. -/
structure Adm (B L : Mat) (M : ℝ) : Prop where
  unit : IsUnit L.det
  form : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p
  norm : ‖L‖ ≤ M

lemma Adm.transpose {B L : Mat} {M : ℝ} (h : Adm B L M) : Adm B Lᵀ M :=
  ⟨by rw [det_transpose]; exact h.unit, form_transpose B L h.form, by rw [norm_transpose']; exact h.norm⟩

lemma Adm.inv_le {B L : Mat} {M : ℝ} (h : Adm B L M) : ‖L⁻¹‖ ≤ 2 := by
  refine norm_le_of_len (by norm_num) fun x => ?_
  set p := L⁻¹ *ᵥ x with hp
  have hLp : L *ᵥ p = x := by rw [hp, mulVec_mulVec, mul_nonsing_inv _ h.unit, one_mulVec]
  have h1 := h.form p
  have h2 : p ⬝ᵥ (L - gram B) *ᵥ p = p ⬝ᵥ x - (B *ᵥ p) ⬝ᵥ (B *ᵥ p) := by
    rw [sub_mulVec, dotProduct_sub, hLp, gram, ← mulVec_mulVec, dotProduct_mulVec p Bᵀ,
      vecMul_transpose]
  have h3 := dot_self_nonneg (B *ᵥ p)
  have h4 := (le_abs_self _).trans (abs_dot_le p x)
  rw [h2, ← len_sq] at h1
  rcases (len_nonneg p).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (by norm_num) (len_nonneg _)
  · have h5 : len p * len p ≤ len p * (2 * len x) := by nlinarith
    exact le_of_mul_le_mul_left h5 h0

lemma cay_sub' (B L L' : Mat) (hL : IsUnit L.det) (hL' : IsUnit L'.det) :
    cay B L - cay B L' = (2 : ℝ) • (B * L⁻¹ * (L - L') * (L'⁻¹ * Bᵀ)) := by
  have e : L⁻¹ * (L - L') * L'⁻¹ = L'⁻¹ - L⁻¹ := by
    rw [Matrix.mul_sub, nonsing_inv_mul _ hL, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hL', Matrix.mul_one]
  have e2 : B * L⁻¹ * (L - L') * (L'⁻¹ * Bᵀ) = B * (L⁻¹ * (L - L') * L'⁻¹) * Bᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e2, e, Matrix.mul_sub, Matrix.sub_mul, smul_sub, cay, cay]
  abel

lemma specFn_smul' (B : Mat) (c : ℝ) (f : ℝ → ℝ) :
    specFn B (fun g => c * f g) = c • specFn B f := by
  have e : (diagonal fun i => c * f ((isHermitian_gram B).eigenvalues i) : Mat)
      = c • diagonal fun i => f ((isHermitian_gram B).eigenvalues i) := by
    rw [← diagonal_smul]; rfl
  simp only [specFn, e, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The weight `R = (1 + ν W)^{-1/2}` -/

noncomputable def wR (B : Mat) (ν : ℝ) : Mat := specFn B fun g => 1 / √(1 + ν * g)
noncomputable def wQ (B : Mat) (ν : ℝ) : Mat := specFn B fun g => √(1 + ν * g)
/-- `√ν B R`, a contraction. -/
noncomputable def wH (B : Mat) (ν : ℝ) : Mat := √ν • (B * wR B ν)

lemma wR_transpose (B : Mat) (ν : ℝ) : (wR B ν)ᵀ = wR B ν := specFn_transpose _ _

lemma wQR {ν : ℝ} (hν : 0 ≤ ν) (B : Mat) : wQ B ν * wR B ν = 1 := by
  rw [wQ, wR, specFn_mul, ← specFn_one B]
  refine specFn_congr B fun x hx => mul_one_div_cancel (Real.sqrt_pos.2 ?_).ne'
  positivity

lemma wRQ {ν : ℝ} (hν : 0 ≤ ν) (B : Mat) : wR B ν * wQ B ν = 1 := mul_eq_one_comm.1 (wQR hν B)

lemma norm_wR {ν : ℝ} (hν : 0 ≤ ν) (B : Mat) : ‖wR B ν‖ ≤ 1 := by
  refine norm_specFn_le B zero_le_one fun x hx => ?_
  have h : 1 ≤ √(1 + ν * x) := Real.one_le_sqrt.2 (by linarith [mul_nonneg hν hx])
  rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
  exact h

lemma norm_wH {ν : ℝ} (hν : 0 < ν) (B : Mat) : ‖wH B ν‖ ≤ 1 := by
  have h1 : ‖B * wR B ν‖ ≤ 1 / √ν := by
    rw [← norm_transpose', transpose_mul, wR_transpose]
    refine norm_specFn_mul_le B (by positivity) fun x hx => ?_
    have h2 : 0 < 1 + ν * x := by positivity
    rw [div_pow, div_pow, Real.sq_sqrt h2.le, Real.sq_sqrt hν.le, one_pow, div_mul_eq_mul_div,
      div_le_div_iff₀ h2 hν]
    linarith
  rw [wH, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ √ν * (1 / √ν) := by gcongr
    _ = 1 := mul_one_div_cancel (Real.sqrt_pos.2 hν).ne'

/-- `Q = R + √ν Bᵀ H`. -/
lemma wQ_eq {ν : ℝ} (hν : 0 ≤ ν) (B : Mat) : wQ B ν = wR B ν + √ν • (Bᵀ * wH B ν) := by
  have h1 : √ν • (Bᵀ * wH B ν) = ν • (gram B * wR B ν) := by
    rw [wH, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hν, ← Matrix.mul_assoc]; rfl
  rw [h1, wR]
  nth_rewrite 1 [← specFn_id B]
  rw [specFn_mul, ← specFn_smul', specFn_add, wQ]
  refine specFn_congr B fun x hx => ?_
  have h2 : 0 < 1 + ν * x := by positivity
  have h3 := Real.sqrt_pos.2 h2
  field_simp
  rw [Real.sq_sqrt h2.le]

/-! ### The two families of operators -/

/-- `P_j = A^j B L⁻¹ Q`. -/
noncomputable def famP (B L : Mat) (ν : ℝ) (j : ℕ) : Mat := cay B L ^ j * (B * L⁻¹ * wQ B ν)

lemma famP_base {B L : Mat} {ν : ℝ} (hν : 0 ≤ ν) :
    B * L⁻¹ * wQ B ν = B * (L⁻¹ * wR B ν) + (√ν / 2) • ((1 - cay B L) * wH B ν) := by
  have h : (1 : Mat) - cay B L = (2 : ℝ) • (B * L⁻¹ * Bᵀ) := by rw [cay, sub_sub_cancel]
  rw [wQ_eq hν, Matrix.mul_add, h, Matrix.smul_mul, smul_smul, Matrix.mul_smul]
  congr 1
  · simp only [Matrix.mul_assoc]
  · rw [show √ν / 2 * 2 = √ν by ring]; simp only [Matrix.mul_assoc]

lemma norm_pow_mul_B {B L : Mat} {M : ℝ} (h : Adm B L M) (j : ℕ) {t : ℝ} (ht : 0 < t)
    (hj : t ≤ (j : ℝ) + 1) (hM : 1 ≤ M) : ‖cay B L ^ j * B‖ ≤ M ^ 2 / √t := by
  have h1 := cay_sqrt_estimate B L h.unit h.form j
  have h2 : ‖L‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h.norm 3
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, Real.sq_sqrt ht.le, le_div_iff₀ ht]
  calc _ ≤ ‖cay B L ^ j * B‖ ^ 2 * ((j : ℝ) + 1) := by gcongr
    _ ≤ M ^ 4 := by linarith
    _ = _ := by ring

lemma norm_pow_mul_sub {B L : Mat} {M : ℝ} (h : Adm B L M) (j : ℕ) {t : ℝ} (ht : 0 < t)
    (hj : t ≤ (j : ℝ) + 1) : ‖cay B L ^ j * (1 - cay B L)‖ ≤ M / t := by
  have h1 := (cay_first_estimate B L h.unit h.form j).trans h.norm
  rw [le_div_iff₀ ht]
  calc _ ≤ ‖cay B L ^ j * (1 - cay B L)‖ * ((j : ℝ) + 1) := by gcongr
    _ ≤ M := by linarith

set_option maxHeartbeats 1000000 in
/-- `‖P_j‖ ≤ 6M²/√ν` once `2(j+1) ≥ ν`. -/
lemma norm_famP {B L : Mat} {M : ℝ} (h : Adm B L M) (hM : 1 ≤ M) {ν : ℝ} (hν : 0 < ν) (j : ℕ)
    (hj : ν ≤ 2 * ((j : ℝ) + 1)) : ‖famP B L ν j‖ ≤ 6 * M ^ 2 / √ν := by
  have hs : 0 < √ν := Real.sqrt_pos.2 hν
  have hss : √ν * √ν = ν := Real.mul_self_sqrt hν.le
  have h1 := norm_pow_mul_B h j (t := ν / 4) (by positivity) (by linarith) hM
  have h2 := norm_pow_mul_sub h j (t := ν / 2) (by positivity) (by linarith)
  have e4 : √(ν / 4) = √ν / 2 := by
    rw [Real.sqrt_div hν.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e4] at h1
  have e0 : famP B L ν j = cay B L ^ j * B * (L⁻¹ * wR B ν)
      + (√ν / 2) • (cay B L ^ j * (1 - cay B L) * wH B ν) := by
    rw [famP, famP_base hν.le, Matrix.mul_add, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [e0]
  have h3 : ‖cay B L ^ j * B * (L⁻¹ * wR B ν)‖ ≤ M ^ 2 / (√ν / 2) * (2 * 1) :=
    (norm_mul_le _ _).trans (mul_le_mul h1 ((norm_mul_le _ _).trans
      (mul_le_mul h.inv_le (norm_wR hν.le B) (norm_nonneg _) (by norm_num))) (norm_nonneg _)
      (by positivity))
  have h4 : ‖(√ν / 2) • (cay B L ^ j * (1 - cay B L) * wH B ν)‖ ≤ √ν / 2 * (M / (ν / 2) * 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    exact mul_le_mul h2 (norm_wH hν B) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
  have e5 : √ν / 2 * (M / (ν / 2) * 1) = M / √ν := by
    rw [eq_div_iff hs.ne']
    calc _ = √ν * √ν * (M / ν) := by ring
      _ = M := by rw [hss]; exact mul_div_cancel₀ M hν.ne'
  have e6 : M ^ 2 / (√ν / 2) * (2 * 1) = 4 * M ^ 2 / √ν := by rw [div_div_eq_mul_div]; ring
  rw [e5, e6, ← add_div]
  gcongr
  nlinarith

set_option maxHeartbeats 1000000 in
/-- `‖P_j - P_{j+1}‖ ≤ 48M³/(√ν ν)` once `2(j+1) ≥ ν`. -/
lemma norm_famP_sub {B L : Mat} {M : ℝ} (h : Adm B L M) (hM : 1 ≤ M) {ν : ℝ} (hν : 0 < ν) (j : ℕ)
    (hj : ν ≤ 2 * ((j : ℝ) + 1)) :
    ‖famP B L ν j - famP B L ν (j + 1)‖ ≤ 48 * M ^ 3 / (√ν * ν) := by
  have hs : 0 < √ν := Real.sqrt_pos.2 hν
  have hss : √ν * √ν = ν := Real.mul_self_sqrt hν.le
  set A := cay B L with hA
  have hcomm : ∀ m : ℕ, (1 - A) * A ^ m = A ^ m * (1 - A) := fun m =>
    ((Commute.one_left _).sub_left (Commute.refl A)).pow_right m |>.eq
  have e0 : famP B L ν j - famP B L ν (j + 1) = A ^ j * (1 - A) * B * (L⁻¹ * wR B ν)
      + (√ν / 2) • (A ^ j * ((1 - A) * (1 - A)) * wH B ν) := by
    have : famP B L ν j - famP B L ν (j + 1) = A ^ j * (1 - A) * (B * L⁻¹ * wQ B ν) := by
      rw [famP, famP, pow_succ]; noncomm_ring
    rw [this, famP_base hν.le, Matrix.mul_add, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]; rfl
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℕ, a + b = j ∧ j ≤ 2 * a + 1 ∧ j ≤ 2 * b :=
    ⟨j / 2, j - j / 2, by omega, by omega, by omega⟩
  have ha' : (j : ℝ) ≤ 2 * a + 1 := by exact_mod_cast ha
  have hb' : (j : ℝ) ≤ 2 * b := by exact_mod_cast hb
  have h1 := norm_pow_mul_sub h a (t := ν / 4) (by positivity) (by linarith)
  have h2 := norm_pow_mul_B h b (t := ν / 4) (by positivity) (by linarith) hM
  have e4 : √(ν / 4) = √ν / 2 := by
    rw [Real.sqrt_div hν.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e4] at h2
  have e1 : A ^ j * (1 - A) * B = (A ^ a * (1 - A)) * (A ^ b * B) := by
    rw [← hab, pow_add]
    calc _ = A ^ a * (A ^ b * (1 - A)) * B := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
  have h3 : ‖A ^ j * (1 - A) * B * (L⁻¹ * wR B ν)‖
      ≤ (M / (ν / 4) * (M ^ 2 / (√ν / 2))) * (2 * 1) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((norm_mul_le _ _).trans
      (mul_le_mul h.inv_le (norm_wR hν.le B) (norm_nonneg _) (by norm_num))) (norm_nonneg _)
      (by positivity))
    rw [e1]
    exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have h4 : ‖A ^ j * ((1 - A) * (1 - A))‖ ≤ 16 * M ^ 2 / ν ^ 2 := by
    have h5 := second_diff (A := A)
      (fun m => (cay_first_estimate B L h.unit h.form m).trans h.norm) j
    rw [le_div_iff₀ (by positivity)]
    have h6 : ν ^ 2 ≤ 4 * ((j : ℝ) + 1) ^ 2 := by
      have := pow_le_pow_left₀ hν.le hj 2; linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (norm_nonneg (A ^ j * ((1 - A) * (1 - A))))
    linarith
  have h5 : ‖(√ν / 2) • (A ^ j * ((1 - A) * (1 - A)) * wH B ν)‖
      ≤ √ν / 2 * (16 * M ^ 2 / ν ^ 2 * 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    exact mul_le_mul h4 (norm_wH hν B) (norm_nonneg _) (by positivity)
  rw [e0]
  refine (norm_add_le _ _).trans ((add_le_add h3 h5).trans ?_)
  have e5 : √ν / 2 * (16 * M ^ 2 / ν ^ 2 * 1) = 8 * M ^ 2 / (√ν * ν) := by
    rw [mul_one, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    calc _ = 16 * M ^ 2 * (√ν * √ν) * ν := by ring
      _ = _ := by rw [hss]; ring
  have e6 : (M / (ν / 4) * (M ^ 2 / (√ν / 2))) * (2 * 1) = 16 * M ^ 3 / (√ν * ν) := by
    field_simp; norm_num
  rw [e5, e6, ← add_div]
  gcongr
  have : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  nlinarith [pow_nonneg (zero_le_one.trans hM) 3]

/-! ### Summation -/

lemma fro_zero : fro (0 : Mat) = 0 := by simp [fro, frobSq]

lemma fro_sum_le (f : ℕ → Mat) (s : ℕ) :
    fro (∑ i ∈ Finset.range s, f i) ≤ ∑ i ∈ Finset.range s, fro (f i) := by
  induction s with
  | zero => simp [fro_zero]
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (fro_add_le _ _).trans (by linarith)

lemma fro_mul3_le (P N S : Mat) {p s : ℝ} (hP : ‖P‖ ≤ p) (hS : ‖S‖ ≤ s) (hs : 0 ≤ s) :
    fro (P * N * S) ≤ p * s * fro N := by
  have hN := fro_nonneg N
  have hp := (norm_nonneg P).trans hP
  calc _ ≤ fro (P * N) * ‖S‖ := fro_mul_le' _ _
    _ ≤ (p * fro N) * s := by
        refine mul_le_mul ((fro_mul_le _ _).trans ?_) hS (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

lemma pow_sub_pow_sum (A A' : Mat) (s : ℕ) : A ^ (s + 1) - A' ^ (s + 1)
    = ∑ i ∈ Finset.range (s + 1), A ^ (s - i) * (A - A') * A' ^ i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.one_mul]
    have h : ∑ i ∈ Finset.range (s + 1), A ^ (s + 1 - i) * (A - A') * A' ^ i
        = A * ∑ i ∈ Finset.range (s + 1), A ^ (s - i) * (A - A') * A' ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show s + 1 - i = (s - i) + 1 by have := Finset.mem_range.1 hi; omega, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [h, ← ih, pow_succ' A (s + 1), pow_succ' A' (s + 1)]
    noncomm_ring

lemma abel_two (U V : ℕ → Mat) (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), U i * (V i - V (i + 1))
      = U 0 * V 0 - U s * V (s + 1) + ∑ i ∈ Finset.range s, (U (i + 1) - U i) * V (i + 1) := by
  induction s with
  | zero => simp [Matrix.mul_sub]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ s]
    noncomm_ring

lemma sum_inv_sqrt_le (s : ℕ) : ∑ i ∈ Finset.range s, 1 / √((i : ℝ) + 1) ≤ 2 * √s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h1 : 0 < √((s : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have h2 : √((s : ℝ) + 1) * √((s : ℝ) + 1) = s + 1 := Real.mul_self_sqrt (by linarith)
    have h3 : √(s : ℝ) * √(s : ℝ) = s := Real.mul_self_sqrt h0
    have h4 : 1 / √((s : ℝ) + 1) ≤ 2 * √((s : ℝ) + 1) - 2 * √s := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((s : ℝ) + 1) - √s)]
    linarith

/-- **One half**: the power `p` on the left is the smoothing one. -/
theorem weighted_half {B L L' : Mat} {M : ℝ} (h : Adm B L M) (h' : Adm B L' M) (hM : 1 ≤ M)
    {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p + 1) :
    fro (cay B L ^ p * (cay B L ^ q - cay B L' ^ q))
      ≤ 116 * M ^ 4 * fro (wR B (p + q : ℕ) * (L - L') * wR B (p + q : ℕ)) := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  set n := p + (s + 1) with hn
  set ν : ℝ := (n : ℝ) with hνd
  have hν : 0 < ν := by rw [hνd]; exact_mod_cast (by omega : 0 < n)
  have hs : 0 < √ν := Real.sqrt_pos.2 hν
  have hss : √ν * √ν = ν := Real.mul_self_sqrt hν.le
  have hsν : ((s : ℝ) + 1) ≤ ν := by rw [hνd, hn]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hpν : ∀ j, p ≤ j → ν ≤ 2 * ((j : ℝ) + 1) := fun j hj => by
    rw [hνd]; exact_mod_cast (by omega : n ≤ 2 * (j + 1))
  set A := cay B L with hA
  set A' := cay B L' with hA'
  set N := wR B ν * (L - L') * wR B ν with hN
  have hN0 := fro_nonneg N
  have hA'1 : ‖A'‖ ≤ 1 := cay_contraction B L' h'.unit h'.form
  have hT : L - L' = wQ B ν * N * wQ B ν := by
    calc L - L' = (wQ B ν * wR B ν) * (L - L') * (wR B ν * wQ B ν) := by
          rw [wQR hν.le, wRQ hν.le, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hN]; simp only [Matrix.mul_assoc]
  -- the right factor
  have hS : wQ B ν * (L'⁻¹ * Bᵀ) = wR B ν * L'⁻¹ * Bᵀ + (√ν / 2) • ((wH B ν)ᵀ * (1 - A')) := by
    have h1 := congrArg Matrix.transpose (famP_base (B := B) (L := L'ᵀ) hν.le)
    rw [transpose_mul, transpose_mul, transpose_add, transpose_mul, transpose_mul, transpose_smul,
      transpose_mul, transpose_sub, transpose_one, cay_transpose, transpose_nonsing_inv,
      transpose_transpose, wR_transpose] at h1
    rw [show (wQ B ν)ᵀ = wQ B ν from specFn_transpose _ _] at h1
    exact h1
  set S1 : ℕ → Mat := fun i => wR B ν * L'⁻¹ * (Bᵀ * A' ^ i) with hS1
  set Y : Mat := N * (wH B ν)ᵀ with hY
  have hterm : ∀ i ∈ Finset.range (s + 1), A ^ p * (A ^ (s - i) * (A - A') * A' ^ i)
      = (2 : ℝ) • (famP B L ν (p + (s - i)) * N * S1 i)
        + √ν • (famP B L ν (p + (s - i)) * (Y * A' ^ i - Y * A' ^ (i + 1))) := by
    intro i _
    have hc : (1 - A') * A' ^ i = A' ^ i - A' ^ (i + 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul, pow_succ']
    calc _ = (2 : ℝ) • (famP B L ν (p + (s - i)) * N * (wQ B ν * (L'⁻¹ * Bᵀ)) * A' ^ i) := by
          rw [cay_sub' B L L' h.unit h'.unit, famP, pow_add]
          nth_rewrite 1 [hT]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          rfl
      _ = (2 : ℝ) • (famP B L ν (p + (s - i)) * N * S1 i)
          + √ν • (famP B L ν (p + (s - i)) * (Y * ((1 - A') * A' ^ i))) := by
          rw [hS, Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, show 2 * (√ν / 2) = √ν by ring]
          simp only [hS1, hY, Matrix.mul_assoc]
      _ = _ := by rw [hc, Matrix.mul_sub Y]
  have hdec : A ^ p * (A ^ (s + 1) - A' ^ (s + 1))
      = (2 : ℝ) • ∑ i ∈ Finset.range (s + 1), famP B L ν (p + (s - i)) * N * S1 i
        + √ν • (famP B L ν (p + s) * (Y * A' ^ 0) - famP B L ν (p + (s - s)) * (Y * A' ^ (s + 1))
          + ∑ i ∈ Finset.range s, (famP B L ν (p + (s - (i + 1))) - famP B L ν (p + (s - i)))
            * (Y * A' ^ (i + 1))) := by
    rw [pow_sub_pow_sum, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum,
      abel_two (fun i => famP B L ν (p + (s - i))) (fun i => Y * A' ^ i) s, Nat.sub_zero]
  -- bounds
  have hP : ∀ j, p ≤ j → ‖famP B L ν j‖ ≤ 6 * M ^ 2 / √ν := fun j hj =>
    norm_famP h hM hν j (hpν j hj)
  have hS1n : ∀ i, ‖S1 i‖ ≤ 2 * M ^ 2 * (1 / √((i : ℝ) + 1)) := fun i => by
    have h1 : ‖Bᵀ * A' ^ i‖ ≤ M ^ 2 / √((i : ℝ) + 1) := by
      have h2 := norm_pow_mul_B h'.transpose i (t := (i : ℝ) + 1) (by positivity) le_rfl hM
      have e : Bᵀ * A' ^ i = (cay B L'ᵀ ^ i * B)ᵀ := by
        rw [transpose_mul, transpose_pow, cay_transpose, transpose_transpose]
      rw [e, norm_transpose']; exact h2
    calc _ ≤ (1 * 2) * (M ^ 2 / √((i : ℝ) + 1)) := by
          refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul (norm_wR hν.le B) h'.inv_le (norm_nonneg _) zero_le_one)) h1
            (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have b1 : fro (∑ i ∈ Finset.range (s + 1), famP B L ν (p + (s - i)) * N * S1 i)
      ≤ 24 * M ^ 4 * fro N := by
    refine (fro_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (s + 1),
          (12 * M ^ 4 / √ν * fro N) * (1 / √((i : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (fro_mul3_le _ N _ (hP _ (by omega)) (hS1n i) (by positivity)).trans_eq ?_
          ring
      _ ≤ (12 * M ^ 4 / √ν * fro N) * (2 * √ν) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_inv_sqrt_le (s + 1)).trans ?_) (by positivity)
          have : √((s + 1 : ℕ) : ℝ) ≤ √ν := Real.sqrt_le_sqrt (by push_cast; exact hsν)
          linarith
      _ = _ := by field_simp; ring
  have hYf : fro Y ≤ fro N := by
    refine (fro_mul_le' _ _).trans (mul_le_of_le_one_right hN0 ?_)
    rw [norm_transpose']; exact norm_wH hν B
  have hYA : ∀ i, fro (Y * A' ^ i) ≤ fro N := fun i =>
    (fro_mul_le' _ _).trans ((mul_le_of_le_one_right (fro_nonneg _) (norm_pow_le_one' hA'1 i)).trans
      hYf)
  have b2 : ∀ j i, p ≤ j → fro (famP B L ν j * (Y * A' ^ i)) ≤ 6 * M ^ 2 / √ν * fro N :=
    fun j i hj => (fro_mul_le _ _).trans
      (mul_le_mul (hP j hj) (hYA i) (fro_nonneg _) (by positivity))
  have b3 : fro (∑ i ∈ Finset.range s, (famP B L ν (p + (s - (i + 1))) - famP B L ν (p + (s - i)))
      * (Y * A' ^ (i + 1))) ≤ 48 * M ^ 3 / √ν * fro N := by
    refine (fro_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range s, 48 * M ^ 3 / (√ν * ν) * fro N := by
          refine Finset.sum_le_sum fun i hi => (fro_mul_le _ _).trans
            (mul_le_mul ?_ (hYA _) (fro_nonneg _) (by positivity))
          have e : p + (s - i) = p + (s - (i + 1)) + 1 := by
            have := Finset.mem_range.1 hi; omega
          rw [e]
          exact norm_famP_sub h hM hν _ (hpν _ (by omega))
      _ ≤ ν * (48 * M ^ 3 / (√ν * ν) * fro N) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  rw [hdec]
  refine (fro_add_le _ _).trans ?_
  rw [fro_smul, fro_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs]
  have b4 := (fro_add_le (famP B L ν (p + s) * (Y * A' ^ 0)
      - famP B L ν (p + (s - s)) * (Y * A' ^ (s + 1))) (∑ i ∈ Finset.range s,
        (famP B L ν (p + (s - (i + 1))) - famP B L ν (p + (s - i))) * (Y * A' ^ (i + 1)))).trans
    (add_le_add ((fro_sub_le _ _).trans (add_le_add (b2 (p + s) 0 (by omega))
      (b2 (p + (s - s)) (s + 1) (by omega)))) b3)
  have b5 := mul_le_mul_of_nonneg_left b4 hs.le
  have e7 : √ν * (6 * M ^ 2 / √ν * fro N + 6 * M ^ 2 / √ν * fro N + 48 * M ^ 3 / √ν * fro N)
      = (12 * M ^ 2 + 48 * M ^ 3) * fro N := by field_simp; ring
  rw [e7] at b5
  have m1 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have m2 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have m3 := mul_le_mul_of_nonneg_right m1 hN0
  have m4 := mul_le_mul_of_nonneg_right m2 hN0
  have m5 : 0 ≤ M ^ 4 * fro N := by positivity
  linarith

/-- **Weighted comparison of powers**, every `n ≥ 1`. -/
theorem weighted_power_diff {B L L' : Mat} {M : ℝ} (h : Adm B L M) (h' : Adm B L' M) (hM : 1 ≤ M)
    {n : ℕ} (hn : 1 ≤ n) :
    fro (cay B L ^ n - cay B L' ^ n) ≤ 232 * M ^ 4 * fro (wR B n * (L - L') * wR B n) := by
  obtain ⟨p, q, hpq, h1, h2, h3⟩ : ∃ p q : ℕ, p + q = n ∧ p ≤ q ∧ q ≤ p + 1 ∧ 1 ≤ q :=
    ⟨n / 2, n - n / 2, by omega, by omega, by omega, by omega⟩
  have hN0 := fro_nonneg (wR B n * (L - L') * wR B n)
  have hM0 : 0 ≤ 116 * M ^ 4 := by positivity
  have hf := weighted_half h h' hM h3 h2
  rw [hpq] at hf
  have e2 : cay B L ^ n - cay B L' ^ n = cay B L ^ p * (cay B L ^ q - cay B L' ^ q)
      + (cay B L ^ p - cay B L' ^ p) * cay B L' ^ q := by
    rw [← hpq, pow_add, pow_add]; noncomm_ring
  have hg : fro ((cay B L ^ p - cay B L' ^ p) * cay B L' ^ q)
      ≤ 116 * M ^ 4 * fro (wR B n * (L - L') * wR B n) := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      rw [pow_zero, pow_zero, sub_self, Matrix.zero_mul, fro_zero]
      positivity
    have hg := weighted_half h'.transpose h.transpose hM (p := q) (q := p) h0 (by omega)
    rw [show q + p = n by omega] at hg
    have e3 : cay B L'ᵀ ^ q * (cay B L'ᵀ ^ p - cay B Lᵀ ^ p)
        = -((cay B L ^ p - cay B L' ^ p) * cay B L' ^ q)ᵀ := by
      rw [transpose_mul, transpose_sub, transpose_pow, transpose_pow, transpose_pow, cay_transpose,
        cay_transpose, ← Matrix.mul_neg, neg_sub]
    have e4 : wR B n * (L'ᵀ - Lᵀ) * wR B n = -(wR B n * (L - L') * wR B n)ᵀ := by
      rw [transpose_mul, transpose_mul, wR_transpose, transpose_sub, Matrix.mul_assoc,
        ← Matrix.mul_neg, ← Matrix.neg_mul, neg_sub]
    rw [e3, e4, fro_neg, fro_neg, fro_transpose, fro_transpose] at hg
    exact hg
  rw [e2]
  refine (fro_add_le _ _).trans ?_
  linarith

end

end B301

#print axioms B301.weighted_power_diff
