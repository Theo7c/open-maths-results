/-
Step M10 (`uniform-power-rate.md`, section 7.1), the estimates behind the slow part, by a route that
is NOT the paper's: no resolvents and no spectral projection, only the energy identity (3a).
Coordinates: `B Bᵀ = diag g` (an eigenbasis of `XXᵀ/d`), `A = 1 - 2 B L⁻¹ Bᵀ`. For ALL `n`:
* `|(1 - A^n)_ij|² ≤ 16 n² g_i g_j`;
* each row and column of `1 - A^n` has squared length at most `8 n g_i`;
* `(1 - A^n)_ii ≥ n g_i/(4M²)` as long as `8 n g_i ≤ 1`.
-/
import PowerWeighted

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `⟨x, (1 - A^n) x⟩`. -/
noncomputable def lossAt (A : Mat) (n : ℕ) (x : Fin d → ℝ) : ℝ := x ⬝ᵥ (x - A ^ n *ᵥ x)

lemma len_sub_sq (x y : Fin d → ℝ) :
    len (x - y) ^ 2 = 2 * (x ⬝ᵥ (x - y)) - (len x ^ 2 - len y ^ 2) := by
  rw [len_sq, len_sq, len_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
  ring

lemma drop_le_loss (A : Mat) (n : ℕ) (x : Fin d → ℝ) :
    len x ^ 2 - len (A ^ n *ᵥ x) ^ 2 ≤ 2 * lossAt A n x := by
  have := len_sub_sq x (A ^ n *ᵥ x)
  have h := sq_nonneg (len (x - A ^ n *ᵥ x))
  rw [lossAt]; linarith

lemma len_sub_sq_le {A : Mat} (hA : ‖A‖ ≤ 1) (n : ℕ) (x : Fin d → ℝ) :
    len (x - A ^ n *ᵥ x) ^ 2 ≤ 2 * lossAt A n x := by
  have h1 := len_sub_sq x (A ^ n *ᵥ x)
  have h2 : len (A ^ n *ᵥ x) ≤ len x :=
    (len_mulVec_le _ _).trans (mul_le_of_le_one_left (len_nonneg _) (norm_pow_le_one' hA n))
  have h3 := pow_le_pow_left₀ (len_nonneg _) h2 2
  rw [lossAt]; linarith

lemma lossAt_nonneg {A : Mat} (hA : ‖A‖ ≤ 1) (n : ℕ) (x : Fin d → ℝ) : 0 ≤ lossAt A n x := by
  have := len_sub_sq_le hA n x
  nlinarith [sq_nonneg (len (x - A ^ n *ᵥ x))]

/-- The energy along the orbit. -/
lemma sum_energy_le {B L : Mat} {M : ℝ} (h : Adm B L M) (n : ℕ) (x : Fin d → ℝ) :
    ∑ k ∈ Finset.range n, len ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ k *ᵥ x)) ^ 2 ≤ lossAt (cay B L) n x := by
  have h1 : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, len ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ k *ᵥ x)) ^ 2
      ≤ len x ^ 2 - len (cay B L ^ m *ᵥ x) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h2 := resolvent_energy B L h.unit h.form (cay B L ^ m *ᵥ x)
      rw [mulVec_mulVec x (cay B L), ← pow_succ'] at h2
      linarith
  have := (h1 n).trans (drop_le_loss _ n x)
  linarith

/-- `⟨y, (1 - A^n) x⟩² ≤ 4 n |Bᵀy|² ⟨x, (1 - A^n) x⟩`. -/
lemma cross_sq_le {B L : Mat} {M : ℝ} (h : Adm B L M) (n : ℕ) (x y : Fin d → ℝ) :
    (y ⬝ᵥ (x - cay B L ^ n *ᵥ x)) ^ 2
      ≤ 4 * n * len (Bᵀ *ᵥ y) ^ 2 * lossAt (cay B L) n x := by
  set f : ℕ → ℝ := fun k => len ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ k *ᵥ x)) with hf
  have hstep : ∀ m : ℕ, |y ⬝ᵥ (x - cay B L ^ m *ᵥ x)|
      ≤ 2 * len (Bᵀ *ᵥ y) * ∑ k ∈ Finset.range m, f k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : x - cay B L ^ (m + 1) *ᵥ x = (x - cay B L ^ m *ᵥ x)
          + (2 : ℝ) • (B *ᵥ ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ m *ᵥ x))) := by
        have e1 : cay B L ^ (m + 1) *ᵥ x = cay B L *ᵥ (cay B L ^ m *ᵥ x) := by
          rw [mulVec_mulVec, ← pow_succ']
        have e3 : ∀ z : Fin d → ℝ, cay B L *ᵥ z = z - (2 : ℝ) • (B *ᵥ ((L⁻¹ * Bᵀ) *ᵥ z)) := by
          intro z
          rw [cay, sub_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        rw [e1, e3]
        abel
      have e2 : y ⬝ᵥ (B *ᵥ ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ m *ᵥ x)))
          = (Bᵀ *ᵥ y) ⬝ᵥ ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ m *ᵥ x)) := dot_mulVec_transpose _ _ _
      rw [e, dotProduct_add, dotProduct_smul, e2, smul_eq_mul, Finset.sum_range_succ, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ih ?_)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_dot_le _ _) (by norm_num)
  have h1 := hstep n
  have h2 : (∑ k ∈ Finset.range n, f k) ^ 2 ≤ n * ∑ k ∈ Finset.range n, f k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := f)
    rwa [Finset.card_range] at this
  have h3 := sum_energy_le h n x
  have h4 : 0 ≤ len (Bᵀ *ᵥ y) := len_nonneg _
  calc _ = |y ⬝ᵥ (x - cay B L ^ n *ᵥ x)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * len (Bᵀ *ᵥ y) * ∑ k ∈ Finset.range n, f k) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4 * len (Bᵀ *ᵥ y) ^ 2 * (∑ k ∈ Finset.range n, f k) ^ 2 := by ring
    _ ≤ 4 * len (Bᵀ *ᵥ y) ^ 2 * (n * lossAt (cay B L) n x) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
    _ = _ := by ring

/-- `⟨x, (1 - A^n) x⟩ ≤ 4 n |Bᵀx|²`. -/
lemma lossAt_le {B L : Mat} {M : ℝ} (h : Adm B L M) (n : ℕ) (x : Fin d → ℝ) :
    lossAt (cay B L) n x ≤ 4 * n * len (Bᵀ *ᵥ x) ^ 2 := by
  have h1 := cross_sq_le h n x x
  have h0 := lossAt_nonneg (cay_contraction B L h.unit h.form) n x
  change lossAt (cay B L) n x ^ 2 ≤ _ at h1
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]; positivity
  · rw [sq] at h1; exact le_of_mul_le_mul_right h1 h2

/-! ### In the coordinates where `B Bᵀ` is diagonal -/

section
variable {B L : Matrix (Fin d) (Fin d) ℝ} {M : ℝ} {g : Fin d → ℝ}

lemma len_transpose_single (hB : B * Bᵀ = diagonal g) (i : Fin d) :
    len (Bᵀ *ᵥ Pi.single i 1) ^ 2 = g i := by
  rw [len_sq, ← dot_mulVec_transpose, mulVec_mulVec, hB]
  simp

lemma g_nonneg (hB : B * Bᵀ = diagonal g) (i : Fin d) : 0 ≤ g i := by
  rw [← len_transpose_single hB]; positivity

lemma single_dot (N : Mat) (i j : Fin d) :
    (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (Pi.single j 1 - N *ᵥ Pi.single j 1) = (1 - N) i j := by
  simp [Matrix.sub_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

lemma lossAt_single (A : Mat) (n : ℕ) (i : Fin d) :
    lossAt A n (Pi.single i 1) = (1 - A ^ n) i i := single_dot _ _ _

lemma loss_diag_le (h : Adm B L M) (hB : B * Bᵀ = diagonal g) (n : ℕ) (i : Fin d) :
    (1 - cay B L ^ n) i i ≤ 4 * n * g i := by
  have := lossAt_le h n (Pi.single i 1)
  rwa [lossAt_single, len_transpose_single hB] at this

/-- `|(1 - A^n)_ij|² ≤ 16 n² g_i g_j`. -/
theorem loss_entry_sq (h : Adm B L M) (hB : B * Bᵀ = diagonal g) (n : ℕ) (i j : Fin d) :
    (1 - cay B L ^ n) i j ^ 2 ≤ 16 * n ^ 2 * (g i * g j) := by
  have h1 := cross_sq_le h n (Pi.single j 1) (Pi.single i 1)
  rw [single_dot, len_transpose_single hB, lossAt_single] at h1
  have h2 := loss_diag_le h hB n j
  have h3 := g_nonneg hB i
  calc _ ≤ 4 * n * g i * (1 - cay B L ^ n) j j := h1
    _ ≤ 4 * n * g i * (4 * n * g j) := by gcongr
    _ = _ := by ring

/-- Columns: `∑_i (1 - A^n)_ij² ≤ 8 n g_j`. -/
theorem loss_col (h : Adm B L M) (hB : B * Bᵀ = diagonal g) (n : ℕ) (j : Fin d) :
    ∑ i, (1 - cay B L ^ n) i j ^ 2 ≤ 8 * n * g j := by
  have h1 := len_sub_sq_le (cay_contraction B L h.unit h.form) n (Pi.single j 1)
  rw [lossAt_single, len_sq] at h1
  have e : (Pi.single j 1 - cay B L ^ n *ᵥ Pi.single j 1 : Fin d → ℝ)
      = fun i => (1 - cay B L ^ n) i j := by
    funext i
    rw [← single_dot]
    simp [Pi.single_apply, eq_comm]
  rw [e] at h1
  have h2 := loss_diag_le h hB n j
  calc _ = (fun i => (1 - cay B L ^ n) i j) ⬝ᵥ fun i => (1 - cay B L ^ n) i j :=
        Finset.sum_congr rfl fun i _ => sq _
    _ ≤ _ := by linarith

/-- Rows: `∑_j (1 - A^n)_ij² ≤ 8 n g_i`. -/
theorem loss_row (h : Adm B L M) (hB : B * Bᵀ = diagonal g) (n : ℕ) (i : Fin d) :
    ∑ j, (1 - cay B L ^ n) i j ^ 2 ≤ 8 * n * g i := by
  have h1 := loss_col h.transpose hB n i
  rw [← cay_transpose, ← transpose_pow] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h1
  rw [Matrix.sub_apply, Matrix.sub_apply, transpose_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [eq_comm]

/-- **The slow directions lose a definite amount.** -/
theorem loss_diag_ge (h : Adm B L M) (hM : 0 < M) (hB : B * Bᵀ = diagonal g) {n : ℕ} {i : Fin d}
    (hn : 8 * n * g i ≤ 1) : n * g i / (4 * M ^ 2) ≤ (1 - cay B L ^ n) i i := by
  have hg := g_nonneg hB i
  have h1 := sum_energy_le h n (Pi.single i 1)
  rw [lossAt_single] at h1
  have hterm : ∀ k ∈ Finset.range n, g i / (4 * M ^ 2)
      ≤ len ((L⁻¹ * Bᵀ) *ᵥ (cay B L ^ k *ᵥ Pi.single i 1)) ^ 2 := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk).le
    set z := cay B L ^ k *ᵥ (Pi.single i 1 : Fin d → ℝ) with hz
    have hloss : (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ z = 1 - (1 - cay B L ^ k) i i := by
      rw [← single_dot, ← hz, dotProduct_sub]; simp
    have hl := loss_diag_le h hB k i
    have h2 : 1 / 2 ≤ (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ z := by
      rw [hloss]
      have : 8 * (k : ℝ) * g i ≤ 1 := le_trans (by gcongr) hn
      linarith
    have h3 : (Bᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Bᵀ *ᵥ z) = g i * ((Pi.single i 1 : Fin d → ℝ) ⬝ᵥ z) := by
      rw [← dot_mulVec_transpose, mulVec_mulVec, hB]
      simp [mulVec_diagonal]
    have h4 := abs_dot_le (Bᵀ *ᵥ Pi.single i 1) (Bᵀ *ᵥ z)
    rw [h3] at h4
    have h5 : (g i / 2) ^ 2 ≤ g i * len (Bᵀ *ᵥ z) ^ 2 := by
      calc _ ≤ |g i * ((Pi.single i 1 : Fin d → ℝ) ⬝ᵥ z)| ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (le_abs_self _)) 2
            have := mul_le_mul_of_nonneg_left h2 hg
            linarith
        _ ≤ (len (Bᵀ *ᵥ Pi.single i 1) * len (Bᵀ *ᵥ z)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ = _ := by rw [mul_pow, len_transpose_single hB]
    have h6 : len (Bᵀ *ᵥ z) ≤ M * len ((L⁻¹ * Bᵀ) *ᵥ z) := by
      have e : Bᵀ *ᵥ z = L *ᵥ ((L⁻¹ * Bᵀ) *ᵥ z) := by
        rw [mulVec_mulVec z, mul_nonsing_inv_cancel_left _ _ h.unit]
      rw [e]
      exact (len_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right h.norm (len_nonneg _))
    have h7 := pow_le_pow_left₀ (len_nonneg _) h6 2
    rw [mul_pow] at h7
    rcases hg.eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h8 : g i / 4 ≤ len (Bᵀ *ᵥ z) ^ 2 := by
        refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h5) h0
        ring
      rw [div_le_iff₀ (by positivity)]
      linarith
  have h2 := Finset.card_nsmul_le_sum _ _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul, ← mul_div_assoc] at h2
  exact h2.trans h1

end

end B301

#print axioms B301.loss_entry_sq
#print axioms B301.loss_col
#print axioms B301.loss_row
#print axioms B301.loss_diag_ge
