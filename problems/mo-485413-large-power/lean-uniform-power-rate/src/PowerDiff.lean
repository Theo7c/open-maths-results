/-
R = `../uniform-power-rate-20261227.md` (public: `uniform-power-rate.md`), estimate (5):
`‖A^n - A₀^n‖_F ≤ C ‖Z - D‖_F / n`.
The paper integrates resolvents over a contour.  Here: summation by parts, using only
`(m+1) ‖A^m (1-A)‖ ≤ M` for both matrices.  Deterministic.
-/
import Mathlib
import KeyEstimate

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### Frobenius norm and a dual trace-norm bound -/

/-- Frobenius norm. -/
noncomputable def fro (M : Mat) : ℝ := √(frobSq M)

lemma fro_nonneg (M : Mat) : 0 ≤ fro M := Real.sqrt_nonneg _

lemma fro_sq (M : Mat) : fro M ^ 2 = frobSq M := Real.sq_sqrt (frobSq_nonneg M)

lemma fro_eq_norm (M : Mat) :
    fro M = ‖(WithLp.toLp 2 fun x : Fin d × Fin d => M x.1 x.2 : EuclideanSpace ℝ _)‖ := by
  rw [fro, EuclideanSpace.norm_eq, frobSq, Fintype.sum_prod_type]
  simp

lemma fro_add_le (M N : Mat) : fro (M + N) ≤ fro M + fro N := by
  simp only [fro_eq_norm]
  exact norm_add_le (WithLp.toLp 2 fun x : Fin d × Fin d => M x.1 x.2 : EuclideanSpace ℝ _)
    (WithLp.toLp 2 fun x : Fin d × Fin d => N x.1 x.2)

lemma fro_smul (r : ℝ) (M : Mat) : fro (r • M) = |r| * fro M := by
  have : frobSq (r • M) = r ^ 2 * frobSq M := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [fro, this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, fro]

lemma fro_neg (M : Mat) : fro (-M) = fro M := by
  have := fro_smul (-1) M
  simpa using this

lemma fro_sub_le (M N : Mat) : fro (M - N) ≤ fro M + fro N := by
  rw [sub_eq_add_neg, ← fro_neg N]; exact fro_add_le _ _

lemma fro_transpose (M : Mat) : fro Mᵀ = fro M := by rw [fro, frobSq_transpose, fro]

lemma fro_mul_le (Y M : Mat) : fro (Y * M) ≤ ‖Y‖ * fro M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (fro_nonneg _))
  rw [mul_pow, fro_sq, fro_sq]; exact frobSq_mul_le _ _

lemma fro_mul_le' (M Y : Mat) : fro (M * Y) ≤ fro M * ‖Y‖ := by
  rw [← fro_transpose, transpose_mul, ← fro_transpose M, ← norm_transpose' Y, mul_comm]
  exact fro_mul_le _ _

lemma abs_trace_mul_le (P Q : Mat) : |(P * Q).trace| ≤ fro P * fro Q := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (fro_nonneg _) (fro_nonneg _))
  rw [mul_pow, fro_sq, fro_sq]; exact trace_mul_sq_le _ _

lemma norm_le_fro (M : Mat) : ‖M‖ ≤ fro M := by
  refine norm_le_of_len (fro_nonneg _) fun x => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (fro_nonneg _) (len_nonneg _))
  rw [mul_pow, len_sq, len_sq, fro_sq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) x
  simpa [mulVec, dotProduct, sq] using this

/-- `‖M‖₁ ≤ τ`, stated by duality: `|tr (M Y)| ≤ τ ‖Y‖` for every `Y`. -/
def TrBd (M : Mat) (τ : ℝ) : Prop := ∀ Y : Mat, |(M * Y).trace| ≤ τ * ‖Y‖

lemma TrBd.mono {M : Mat} {τ τ' : ℝ} (h : TrBd M τ) (hτ : τ ≤ τ') : TrBd M τ' := fun Y =>
  (h Y).trans (mul_le_mul_of_nonneg_right hτ (norm_nonneg _))

lemma TrBd.add {M N : Mat} {τ σ : ℝ} (h : TrBd M τ) (h' : TrBd N σ) : TrBd (M + N) (τ + σ) :=
  fun Y => by
    rw [Matrix.add_mul, trace_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h Y) (h' Y))

lemma TrBd.smul {M : Mat} {τ : ℝ} (r : ℝ) (h : TrBd M τ) : TrBd (r • M) (|r| * τ) := fun Y => by
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h Y) (abs_nonneg _)

lemma TrBd.mul_left {M : Mat} {τ : ℝ} (hτ : 0 ≤ τ) (h : TrBd M τ) (K : Mat) :
    TrBd (K * M) (‖K‖ * τ) := fun Y => by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine (h _).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_mul_le Y K) hτ
  linarith

lemma TrBd.mul_right {M : Mat} {τ : ℝ} (hτ : 0 ≤ τ) (h : TrBd M τ) (K : Mat) :
    TrBd (M * K) (‖K‖ * τ) := fun Y => by
  rw [Matrix.mul_assoc]
  refine (h _).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_mul_le K Y) hτ
  linarith

lemma trBd_mul (P Q : Mat) : TrBd (P * Q) (fro P * fro Q) := fun Y => by
  rw [Matrix.mul_assoc]
  refine (abs_trace_mul_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fro_mul_le' _ _) (fro_nonneg _)

lemma norm_one_le' : ‖(1 : Mat)‖ ≤ 1 := norm_le_one_of_dot fun x => by rw [one_mulVec]

lemma TrBd.abs_trace_le {M : Mat} {τ : ℝ} (hτ : 0 ≤ τ) (h : TrBd M τ) : |M.trace| ≤ τ := by
  have := h 1
  rw [Matrix.mul_one] at this
  exact this.trans (mul_le_of_le_one_right hτ norm_one_le')

lemma TrBd.fro_le {M : Mat} {τ : ℝ} (hτ : 0 ≤ τ) (h : TrBd M τ) : fro M ≤ τ := by
  have h1 := h Mᵀ
  rw [norm_transpose'] at h1
  have h2 : (M * Mᵀ).trace = fro M ^ 2 := by
    rw [fro_sq, ← frobSq_transpose, frobSq_eq_trace, transpose_transpose]
  rw [h2, abs_of_nonneg (sq_nonneg _)] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (norm_le_fro M) hτ)
  rcases (fro_nonneg M).eq_or_lt with h0 | h0
  · rw [← h0]; exact hτ
  · exact le_of_mul_le_mul_right (by linarith [sq (fro M)]) h0

/-! ### Powers of two nearby contractions -/

/-- `‖A^p (1-A)²‖ ≤ 4M²/(p+1)²`. -/
lemma second_diff {A : Mat} {M : ℝ}
    (hA : ∀ m : ℕ, ((m : ℝ) + 1) * ‖A ^ m * (1 - A)‖ ≤ M) (p : ℕ) :
    ((p : ℝ) + 1) ^ 2 * ‖A ^ p * ((1 - A) * (1 - A))‖ ≤ 4 * M ^ 2 := by
  obtain ⟨a, b, hab, h1, h2⟩ : ∃ a b : ℕ, a + b = p ∧ p ≤ 2 * a + 1 ∧ p ≤ 2 * b := by
    exact ⟨p / 2, p - p / 2, by omega, by omega, by omega⟩
  have e : A ^ p * ((1 - A) * (1 - A)) = (A ^ a * (1 - A)) * (A ^ b * (1 - A)) := by
    have hc : (1 - A) * A ^ b = A ^ b * (1 - A) :=
      ((Commute.one_left _).sub_left (Commute.refl A)).pow_right b |>.eq
    rw [← hab, pow_add]
    calc _ = A ^ a * (A ^ b * (1 - A)) * (1 - A) := by simp only [Matrix.mul_assoc]
      _ = A ^ a * ((1 - A) * A ^ b) * (1 - A) := by rw [hc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h3 := norm_mul_le (A ^ a * (1 - A)) (A ^ b * (1 - A))
  rw [← e] at h3
  have h4 := mul_le_mul (hA a) (hA b) (by positivity)
    (le_trans (by positivity) (hA a))
  have h5 : ((p : ℝ) + 1) ^ 2 ≤ 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
    have h1' : (p : ℝ) ≤ 2 * a + 1 := by exact_mod_cast h1
    have h2' : (p : ℝ) ≤ 2 * b := by exact_mod_cast h2
    have hab' : (a : ℝ) + b = p := by exact_mod_cast hab
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * a + 1 - p by linarith)
      (show (0 : ℝ) ≤ 2 * b - p by linarith), Nat.cast_nonneg (α := ℝ) p]
  calc _ ≤ 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1))
        * (‖A ^ a * (1 - A)‖ * ‖A ^ b * (1 - A)‖) :=
        mul_le_mul h5 h3 (norm_nonneg _) (by positivity)
    _ ≤ _ := by linarith

/-- One half of the comparison: the power `p` on the left is the smoothing one. -/
lemma half_diff {A A₀ E : Mat} {M : ℝ} (hA₀1 : ‖A₀‖ ≤ 1)
    (hA : ∀ m : ℕ, ((m : ℝ) + 1) * ‖A ^ m * (1 - A)‖ ≤ M)
    (hE : (2 : ℝ) • (A - A₀) = (1 - A) * E * (1 - A₀)) {p q : ℕ} (hqp : q ≤ p + 1) :
    ((p : ℝ) + 1) * fro (A ^ p * (A ^ q - A₀ ^ q)) ≤ (2 * M ^ 2 + M) * fro E := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  set β : ℝ := 4 * M ^ 2 / ((p : ℝ) + 1) ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hd : ∀ r, p ≤ r → ‖A ^ r * ((1 - A) * (1 - A))‖ ≤ β := fun r hr => by
    rw [hβ, le_div_iff₀ (by positivity), mul_comm]
    have : (p : ℝ) ≤ r := by exact_mod_cast hr
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (by linarith) 2)
      (norm_nonneg _)).trans (second_diff hA r)
  have h1 : ∀ r, p ≤ r → ‖A ^ r * (1 - A)‖ ≤ M / ((p : ℝ) + 1) := fun r hr => by
    rw [le_div_iff₀ hp, mul_comm]
    have : (p : ℝ) ≤ r := by exact_mod_cast hr
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hA r)
  have hA₀p : ∀ n, ‖A₀ ^ n‖ ≤ 1 := norm_pow_le_one' hA₀1
  -- the part left after summation by parts
  let V : ℕ → Mat := fun n =>
    (2 : ℝ) • (A ^ n - A₀ ^ n) - A ^ n * (1 - A) * E + (1 - A) * E * A₀ ^ n
  have hV : ∀ n, V (n + 1) = A * V n + (1 - A) * (1 - A) * E * A₀ ^ n := fun n => by
    have e1 : (2 : ℝ) • (A ^ (n + 1) - A₀ ^ (n + 1))
        = A * ((2 : ℝ) • (A ^ n - A₀ ^ n)) + (1 - A) * E * (1 - A₀) * A₀ ^ n := by
      rw [← hE, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, pow_succ' A, pow_succ' A₀]
      congr 1; noncomm_ring
    simp only [V]
    rw [e1, pow_succ' A, pow_succ' A₀]
    noncomm_ring
  have hVb : ∀ n r, p ≤ r → fro (A ^ r * V n) ≤ n * (β * fro E) := by
    intro n
    induction n with
    | zero =>
      intro r _
      have : V 0 = 0 := by simp [V]
      rw [this, Matrix.mul_zero]
      simp [fro, frobSq]
    | succ n ih =>
      intro r hr
      have e : A ^ r * V (n + 1) = A ^ (r + 1) * V n
          + A ^ r * ((1 - A) * (1 - A)) * E * A₀ ^ n := by
        rw [hV, pow_succ]; noncomm_ring
      rw [e]
      refine (fro_add_le _ _).trans ?_
      have h2 := ih (r + 1) (by omega)
      have h3 : fro (A ^ r * ((1 - A) * (1 - A)) * E * A₀ ^ n) ≤ β * fro E := by
        refine (fro_mul_le' _ _).trans ((mul_le_of_le_one_right (fro_nonneg _) (hA₀p n)).trans ?_)
        exact (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hd r hr) (fro_nonneg _))
      push_cast
      linarith
  have e : (2 : ℝ) • (A ^ p * (A ^ q - A₀ ^ q))
      = A ^ p * V q + A ^ (p + q) * (1 - A) * E - A ^ p * (1 - A) * E * A₀ ^ q := by
    simp only [V]
    rw [← Matrix.mul_smul, pow_add]
    noncomm_ring
  have hb1 := hVb q p le_rfl
  have hb2 : fro (A ^ (p + q) * (1 - A) * E) ≤ M / ((p : ℝ) + 1) * fro E :=
    (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h1 _ (by omega)) (fro_nonneg _))
  have hb3 : fro (A ^ p * (1 - A) * E * A₀ ^ q) ≤ M / ((p : ℝ) + 1) * fro E := by
    refine (fro_mul_le' _ _).trans ((mul_le_of_le_one_right (fro_nonneg _) (hA₀p q)).trans ?_)
    exact (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h1 _ le_rfl) (fro_nonneg _))
  have h2 : 2 * fro (A ^ p * (A ^ q - A₀ ^ q))
      ≤ q * (β * fro E) + M / ((p : ℝ) + 1) * fro E + M / ((p : ℝ) + 1) * fro E := by
    have := fro_smul 2 (A ^ p * (A ^ q - A₀ ^ q))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    rw [← this, e]
    exact (fro_sub_le _ _).trans (add_le_add ((fro_add_le _ _).trans (add_le_add hb1 hb2)) hb3)
  have hq : (q : ℝ) * β ≤ 4 * M ^ 2 / ((p : ℝ) + 1) := by
    have : (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hqp
    calc _ ≤ ((p : ℝ) + 1) * β := mul_le_mul_of_nonneg_right this hβ0
      _ = _ := by rw [hβ]; field_simp
  have h3 := mul_le_mul_of_nonneg_right hq (fro_nonneg E)
  have h4 : 2 * fro (A ^ p * (A ^ q - A₀ ^ q))
      ≤ (4 * M ^ 2 + 2 * M) * fro E / ((p : ℝ) + 1) := by
    have : (4 * M ^ 2 + 2 * M) * fro E / ((p : ℝ) + 1) = 4 * M ^ 2 / ((p : ℝ) + 1) * fro E
      + M / ((p : ℝ) + 1) * fro E + M / ((p : ℝ) + 1) * fro E := by ring
    rw [this]; linarith
  rw [le_div_iff₀ hp] at h4
  linarith

/-- **R (5), abstract form.** Two contractions with `(m+1)‖A^m(1-A)‖ ≤ M` and
`2 (A - A₀) = (1-A) E (1-A₀)` satisfy `(n+1) ‖A^n - A₀^n‖_F ≤ (8M² + 4M) ‖E‖_F`. -/
theorem power_diff {A A₀ E : Mat} {M : ℝ} (hA1 : ‖A‖ ≤ 1) (hA₀1 : ‖A₀‖ ≤ 1)
    (hA : ∀ m : ℕ, ((m : ℝ) + 1) * ‖A ^ m * (1 - A)‖ ≤ M)
    (hA₀ : ∀ m : ℕ, ((m : ℝ) + 1) * ‖A₀ ^ m * (1 - A₀)‖ ≤ M)
    (hE : (2 : ℝ) • (A - A₀) = (1 - A) * E * (1 - A₀)) (n : ℕ) :
    ((n : ℝ) + 1) * fro (A ^ n - A₀ ^ n) ≤ (8 * M ^ 2 + 4 * M) * fro E := by
  obtain ⟨p, q, hpq, h1, h2⟩ : ∃ p q : ℕ, p + q = n ∧ p ≤ q ∧ q ≤ p + 1 :=
    ⟨n / 2, n - n / 2, by omega, by omega, by omega⟩
  have hf := half_diff hA₀1 hA hE h2
  have hcomm : ∀ (B : Mat) (m : ℕ), Bᵀ ^ m * (1 - Bᵀ) = (B ^ m * (1 - B))ᵀ := fun B m => by
    have hc : (1 - B) * B ^ m = B ^ m * (1 - B) :=
      ((Commute.one_left _).sub_left (Commute.refl B)).pow_right m |>.eq
    rw [← hc, transpose_mul, transpose_pow, transpose_sub, transpose_one]
  have hg := half_diff (A := A₀ᵀ) (A₀ := Aᵀ) (E := -Eᵀ) (p := q) (q := p)
    (by rwa [norm_transpose']) (fun m => by rw [hcomm, norm_transpose']; exact hA₀ m)
    (by
      have := congrArg (fun X => -Xᵀ) hE
      simp only [transpose_smul, transpose_sub, transpose_mul, transpose_one] at this
      calc _ = -((2 : ℝ) • (Aᵀ - A₀ᵀ)) := by rw [← smul_neg, neg_sub]
        _ = _ := by rw [this]; noncomm_ring) (by omega)
  rw [fro_neg, fro_transpose] at hg
  have e1 : A₀ᵀ ^ q * (A₀ᵀ ^ p - Aᵀ ^ p) = -((A ^ p - A₀ ^ p) * A₀ ^ q)ᵀ := by
    rw [transpose_mul, transpose_sub, transpose_pow, transpose_pow, transpose_pow, ← Matrix.mul_neg,
      neg_sub]
  rw [e1, fro_neg, fro_transpose] at hg
  have e2 : A ^ n - A₀ ^ n = A ^ p * (A ^ q - A₀ ^ q) + (A ^ p - A₀ ^ p) * A₀ ^ q := by
    rw [← hpq, pow_add, pow_add]; noncomm_ring
  have h3 := fro_add_le (A ^ p * (A ^ q - A₀ ^ q)) ((A ^ p - A₀ ^ p) * A₀ ^ q)
  rw [← e2] at h3
  have hn : (n : ℝ) + 1 ≤ 2 * ((p : ℝ) + 1) := by
    have : n + 1 ≤ 2 * (p + 1) := by omega
    exact_mod_cast this
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast h1
  have h4 := fro_nonneg (A ^ p * (A ^ q - A₀ ^ q))
  have h5 := fro_nonneg ((A ^ p - A₀ ^ p) * A₀ ^ q)
  calc _ ≤ 2 * ((p : ℝ) + 1) * (fro (A ^ p * (A ^ q - A₀ ^ q))
        + fro ((A ^ p - A₀ ^ p) * A₀ ^ q)) := mul_le_mul hn h3 (fro_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith

/-! ### The two matrices of the paper -/

/-- `Z - D` in the coordinates of the projection product: `B⁻ᵀ (L - 1 - BᵀB) B⁻¹`. -/
noncomputable def pert (B L : Mat) : Mat := (B⁻¹)ᵀ * (L - (1 + gram B)) * B⁻¹

lemma cay_diff (B L : Mat) (hB : IsUnit B.det) (hL : IsUnit L.det) :
    (2 : ℝ) • (cay B L - symA Bᵀ) = (1 - cay B L) * pert B L * (1 - symA Bᵀ) := by
  have hB1 : Bᵀ * (B⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hB, transpose_one]
  have hB2 : B⁻¹ * B = 1 := nonsing_inv_mul _ hB
  rw [cay_sub B L hL, symA_transpose_eq_cay, pert]
  simp only [cay, sub_sub_cancel]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  calc _ = B * L⁻¹ * ((L - (1 + gram B)) * ((1 + gram B)⁻¹ * Bᵀ)) := rfl
    _ = B * L⁻¹ * (Bᵀ * (B⁻¹)ᵀ) * (L - (1 + gram B)) * (B⁻¹ * B) * (1 + gram B)⁻¹ * Bᵀ := by
        rw [hB1, hB2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **R (5) for `A = 1 - 2 B L⁻¹ Bᵀ` and `A₀`.** -/
theorem cay_power_diff (B L : Mat) (hB : IsUnit B.det) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) {M : ℝ}
    (hLM : ‖L‖ ≤ M) (hWM : 1 + ‖gram B‖ ≤ M) (n : ℕ) :
    ((n : ℝ) + 1) * fro (cay B L ^ n - symA Bᵀ ^ n) ≤ (8 * M ^ 2 + 4 * M) * fro (pert B L) := by
  have h0 := isUnit_det_one_add_gram B
  refine power_diff (cay_contraction B L hL hform) ?_
    (fun m => (cay_first_estimate B L hL hform m).trans hLM) (fun m => ?_)
    (cay_diff B L hB hL) n
  · rw [symA_transpose_eq_cay]; exact cay_contraction B _ h0 (sym_form B)
  · rw [symA_transpose_eq_cay]
    exact (cay_first_estimate B _ h0 (sym_form B) m).trans ((norm_one_add_gram_le B).trans hWM)

end

end B301

#print axioms B301.power_diff
#print axioms B301.cay_power_diff
