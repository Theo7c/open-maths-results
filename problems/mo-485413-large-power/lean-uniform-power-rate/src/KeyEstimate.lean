/-
U = `../uniform-in-s-theorem-v2-20261226.md`, section 4: Lemma 3, `‖A^s - A₀^s‖ ≤ ϑ(s)`.
Deterministic: (E1), (E2) and (E3) are HYPOTHESES here.  (E3) is not proved anywhere in Lean.
-/
import Mathlib
import Decay

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The scalar Cayley transform in terms of `g = 1/h`: `a = (h-1)/(h+1) = (1-g)/(1+g)`. -/
noncomputable def cayS (g : ℝ) : ℝ := (1 - g) / (1 + g)

lemma abs_cayS_le {g : ℝ} (hg : 0 ≤ g) : |cayS g| ≤ 1 := by
  rw [cayS, abs_div, abs_of_pos (by linarith : 0 < 1 + g), div_le_one (by linarith), abs_le]
  constructor <;> linarith

lemma specFn_resolvent (B : Mat) : (1 + gram B)⁻¹ = specFn B fun g => 1 / (1 + g) := by
  refine inv_eq_right_inv ?_
  rw [← specFn_id B, ← specFn_one B, specFn_add, specFn_mul]
  refine specFn_congr B fun x hx => ?_
  have : 1 + x ≠ 0 := by linarith
  field_simp

lemma symA_eq_specFn (B : Mat) : symA B = specFn B cayS := by
  rw [symA, specFn_resolvent]
  nth_rewrite 1 [← specFn_id B]
  rw [← specFn_one B, specFn_sub, specFn_mul]
  exact specFn_congr B fun x _ => by rw [cayS]; ring

lemma norm_lowProj_le (B : Mat) (r : ℝ) : ‖lowProj B r‖ ≤ 1 :=
  norm_specFn_le B zero_le_one fun x _ => by split_ifs <;> simp

/-! ### The low part of `D_s`: scalar estimates -/

/-- `g (h+n) ` to the power 3 times `a^{2n}` is at most 1, for `0 ≤ g ≤ 1/h`, `h ≥ 1`. -/
lemma scalar_decay {g h : ℝ} (hg : 0 ≤ g) (hh : 1 ≤ h) (hgh : g * h ≤ 1) (n : ℕ) :
    (g * (h + n)) ^ 3 * (cayS g ^ n) ^ 2 ≤ 1 := by
  have hg1 : g ≤ 1 := by nlinarith
  have ha0 : 0 ≤ cayS g := div_nonneg (by linarith) (by linarith)
  set P := (1 + g) ^ n with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have hB : 1 + n * g ≤ P := one_add_mul_le_pow (by linarith) n
  have h1 : g * (h + n) ≤ P := by linarith [show g * (h + n) = g * h + n * g by ring]
  have h2 : cayS g * (1 + g) ^ 2 ≤ 1 := by
    have : cayS g * (1 + g) ^ 2 = (1 - g) * (1 + g) := by
      rw [cayS]; field_simp
    rw [this]; nlinarith
  have h3 : cayS g ^ n * P ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := n) (by positivity) h2
    rwa [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul] at this
  have h0 : 0 ≤ g * (h + n) := by positivity
  have hq : 0 ≤ cayS g ^ n := pow_nonneg ha0 n
  calc _ ≤ P ^ 3 * (cayS g ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 3) (sq_nonneg _)
    _ ≤ P ^ 4 * (cayS g ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by norm_num)) (sq_nonneg _)
    _ = (cayS g ^ n * P ^ 2) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) h3

/-- `x^{-3/2} ≤ 4 (x^{-1/2} - (x+1)^{-1/2})` for `x ≥ 1`. -/
lemma three_halves_le {x : ℝ} (hx : 1 ≤ x) :
    1 / √x ^ 3 ≤ 4 * (1 / √x - 1 / √(x + 1)) := by
  set a := √x with ha
  set b := √(x + 1) with hb
  have ha2 : a ^ 2 = x := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hb3 : b ≤ 3 / 2 * a := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ha2, hb2]; linarith
  have e : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    have : b ^ 2 - a ^ 2 = 1 := by linarith
    field_simp
    linarith
  rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : b * (a + b) ≤ (3 / 2 * a) * (5 / 2 * a) :=
    mul_le_mul hb3 (by linarith) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
  have h3 : 0 < a ^ 3 := by positivity
  linarith [show a * (3 / 2 * a * (5 / 2 * a)) = 15 / 4 * a ^ 3 by ring]

lemma sum_three_halves_le {h : ℝ} (hh : 1 ≤ h) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / √(h + i) ^ 3 ≤ 4 / √h := by
  have h1 : ∀ i ∈ Finset.range n,
      1 / √(h + i) ^ 3 ≤ 4 * (1 / √(h + i)) - 4 * (1 / √(h + (i + 1 : ℕ))) := by
    intro i _
    have := three_halves_le (x := h + i) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    push_cast
    rw [← add_assoc]
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_range_sub' fun i : ℕ => 4 * (1 / √(h + i))]
  have : 0 ≤ 4 * (1 / √(h + n)) := by positivity
  simp only [Nat.cast_zero, add_zero]
  linarith [show 4 * (1 / √h) = 4 / √h by ring]

/-! ### The matrices `R_i` -/

/-- `R_i = Π_{h} H₀^{1/2} (H₀+1)⁻¹ A₀^i`, written with `W`; `r = 1/h`. -/
noncomputable def Rmat (B : Mat) (r : ℝ) (i : ℕ) : Mat :=
  specFn B (fun g => if g ≤ r then cayS g ^ i / (1 + g) else 0) * Bᵀ

lemma lowProj_mul_Rmat (B : Mat) (r : ℝ) (i : ℕ) : lowProj B r * Rmat B r i = Rmat B r i := by
  rw [Rmat, ← Matrix.mul_assoc, lowProj, specFn_mul]
  congr 1
  refine specFn_congr B fun x _ => ?_
  split_ifs <;> simp

lemma Rmat_eq (B : Mat) (r : ℝ) (i : ℕ) :
    Rmat B r i = (1 + gram B)⁻¹ * Bᵀ * (symA Bᵀ ^ i * lowProj Bᵀ r) := by
  rw [symA_eq_specFn, specFn_pow, lowProj, specFn_mul, Matrix.mul_assoc, intertwine,
    ← Matrix.mul_assoc, specFn_resolvent, specFn_mul, Rmat]
  congr 1
  refine specFn_congr B fun x _ => ?_
  split_ifs <;> ring

lemma Rmat_eq' (B : Mat) (r : ℝ) (i : ℕ) :
    Rmat B r i = lowProj B r * ((1 + gram B)⁻¹ * Bᵀ * symA Bᵀ ^ i) := by
  rw [symA_eq_specFn, specFn_pow, Matrix.mul_assoc, intertwine, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, specFn_resolvent, lowProj, specFn_mul, specFn_mul, Rmat]
  congr 1
  refine specFn_congr B fun x _ => ?_
  split_ifs <;> ring

lemma norm_Rmat_le (B : Mat) {h : ℝ} (hh : 0 < h) (i : ℕ) : ‖Rmat B (1 / h) i‖ ≤ 1 / √h := by
  refine norm_specFn_mul_le B (by positivity) fun x hx => ?_
  rw [div_pow, Real.sq_sqrt hh.le, one_pow]
  split_ifs with hc
  · have h1 : |cayS x ^ i / (1 + x)| ≤ 1 := by
      rw [abs_div, abs_pow, abs_of_pos (by linarith : 0 < 1 + x), div_le_one (by linarith)]
      linarith [pow_le_one₀ (n := i) (abs_nonneg _) (abs_cayS_le hx)]
    have h2 : (cayS x ^ i / (1 + x)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    exact (mul_le_of_le_one_left hx h2).trans hc
  · simp; positivity

lemma norm_Rmat_sub_le (B : Mat) {h : ℝ} (hh : 1 ≤ h) (i : ℕ) :
    ‖Rmat B (1 / h) i - Rmat B (1 / h) (i + 1)‖ ≤ 2 * (1 / √(h + i) ^ 3) := by
  have hi : (0 : ℝ) < h + i := by positivity
  rw [Rmat, Rmat, ← Matrix.sub_mul, specFn_sub]
  refine norm_specFn_mul_le B (by positivity) fun x hx => ?_
  have e : (2 * (1 / √(h + i) ^ 3)) ^ 2 = 4 / (h + i) ^ 3 := by
    rw [mul_pow, div_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hi.le]; ring
  rw [e]
  split_ifs with hc
  · have hxh : x * h ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hc
    have h1 := scalar_decay hx hh hxh i
    have hx1 : (0 : ℝ) < 1 + x := by linarith
    have e2 : (cayS x ^ i / (1 + x) - cayS x ^ (i + 1) / (1 + x)) ^ 2 * x
        = 4 * (x ^ 3 * (cayS x ^ i) ^ 2) / (1 + x) ^ 4 := by
      have : cayS x ^ (i + 1) = cayS x ^ i * ((1 - x) / (1 + x)) := by rw [pow_succ, cayS]
      rw [this]
      field_simp
      ring
    rw [e2, le_div_iff₀ (by positivity)]
    have h2 : 4 * (x ^ 3 * (cayS x ^ i) ^ 2) / (1 + x) ^ 4 ≤ 4 * (x ^ 3 * (cayS x ^ i) ^ 2) :=
      div_le_self (by positivity) (one_le_pow₀ (by linarith))
    calc _ ≤ 4 * (x ^ 3 * (cayS x ^ i) ^ 2) * (h + i) ^ 3 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 4 * ((x * (h + i)) ^ 3 * (cayS x ^ i) ^ 2) := by ring
      _ ≤ 4 := by linarith
  · simp; positivity

/-! ### Telescoping -/

/-- `A - A₀ = 2 B L⁻¹ T (1+W)⁻¹ Bᵀ`, `T = L - 1 - W`. -/
lemma cay_sub (B L : Mat) (hL : IsUnit L.det) :
    cay B L - symA Bᵀ
      = (2 : ℝ) • (B * L⁻¹) * ((L - (1 + gram B)) * ((1 + gram B)⁻¹ * Bᵀ)) := by
  have hu := isUnit_det_one_add_gram B
  have e : L⁻¹ * ((L - (1 + gram B)) * (1 + gram B)⁻¹) = (1 + gram B)⁻¹ - L⁻¹ := by
    rw [Matrix.sub_mul, mul_nonsing_inv _ hu, Matrix.mul_sub, nonsing_inv_mul_cancel_left _ _ hL,
      Matrix.mul_one]
  have e2 : B * L⁻¹ * ((L - (1 + gram B)) * ((1 + gram B)⁻¹ * Bᵀ))
      = B * (L⁻¹ * ((L - (1 + gram B)) * (1 + gram B)⁻¹)) * Bᵀ := by
    simp only [Matrix.mul_assoc]
  rw [symA_transpose_eq_cay, Matrix.smul_mul, e2, e, cay, cay, Matrix.mul_sub, Matrix.sub_mul,
    smul_sub]
  abel

lemma telescope (B L : Mat) (hL : IsUnit L.det) (r : ℝ) (s : ℕ) :
    (cay B L ^ s - symA Bᵀ ^ s) * lowProj Bᵀ r
      = ∑ i ∈ Finset.range s, cay B L ^ (s - 1 - i)
          * ((2 : ℝ) • (B * L⁻¹) * ((L - (1 + gram B)) * Rmat B r i)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : (cay B L ^ (s + 1) - symA Bᵀ ^ (s + 1)) * lowProj Bᵀ r
        = cay B L * ((cay B L ^ s - symA Bᵀ ^ s) * lowProj Bᵀ r)
          + (cay B L - symA Bᵀ) * (symA Bᵀ ^ s * lowProj Bᵀ r) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [← Matrix.mul_assoc, ← pow_succ']
      congr 2
      omega
    · rw [cay_sub B L hL, Rmat_eq, show s + 1 - 1 - s = 0 by omega, pow_zero, Matrix.one_mul]
      simp only [Matrix.mul_assoc]

/-- Summation by parts. -/
lemma abel_sum (A : Mat) (Y : ℕ → Mat) (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), A ^ (s - i) * ((1 - A) * Y i)
      = Y s - A ^ (s + 1) * Y 0 + ∑ i ∈ Finset.range s, A ^ (s - i) * (Y i - Y (i + 1)) := by
  induction s with
  | zero => simp [Matrix.sub_mul]
  | succ s ih =>
    have e1 : ∀ f : ℕ → Mat, ∑ i ∈ Finset.range (s + 1), A ^ (s + 1 - i) * f i
        = A * ∑ i ∈ Finset.range (s + 1), A ^ (s - i) * f i := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [← Matrix.mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [Finset.sum_range_succ, e1 fun i => (1 - A) * Y i, ih, e1 fun i => Y i - Y (i + 1),
      Finset.sum_range_succ _ s, Nat.sub_self, Nat.sub_self, pow_zero, pow_succ' A (s + 1)]
    noncomm_ring

/-! ### The two halves of the sum -/

lemma sum_len_le {A : Mat} (x : Fin d → ℝ) (s : ℕ) :
    ∑ i ∈ Finset.range s, (len (A ^ i *ᵥ x) ^ 2 - len (A *ᵥ (A ^ i *ᵥ x)) ^ 2) ≤ len x ^ 2 := by
  have e : ∀ i, len (A ^ i *ᵥ x) ^ 2 - len (A *ᵥ (A ^ i *ᵥ x)) ^ 2
      = len (A ^ i *ᵥ x) ^ 2 - len (A ^ (i + 1) *ᵥ x) ^ 2 := fun i => by
    rw [mulVec_mulVec, ← pow_succ']
  simp only [e]
  rw [Finset.sum_range_sub' fun i => len (A ^ i *ᵥ x) ^ 2]
  simp only [pow_zero, one_mulVec]
  linarith [sq_nonneg (len (A ^ s *ᵥ x))]

/-- High part of Lemma 3: Cauchy–Schwarz over `i` with the energy identities of `Aᵀ` and `A₀`. -/
lemma high_part (B L E : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (r : ℝ) (s : ℕ) :
    ‖∑ i ∈ Finset.range s, cay B L ^ (s - 1 - i)
        * ((2 : ℝ) • (B * L⁻¹) * (E * Rmat B r i))‖ ≤ ‖E‖ := by
  refine norm_le_of_form (norm_nonneg _) fun y x => ?_
  have hLt : IsUnit (Lᵀ).det := by rwa [det_transpose]
  set u : ℕ → Fin d → ℝ := fun j => (Lᵀ⁻¹ * Bᵀ) *ᵥ (cay B Lᵀ ^ j *ᵥ y) with hu
  set v : ℕ → Fin d → ℝ := fun i => Rmat B r i *ᵥ x with hv
  have hu2 : ∑ i ∈ Finset.range s, len (u (s - 1 - i)) ^ 2 ≤ len y ^ 2 / 2 := by
    rw [Finset.sum_range_reflect (fun i => len (u i) ^ 2) s]
    have h1 := sum_len_le (A := cay B Lᵀ) y s
    have h2 : ∑ i ∈ Finset.range s, 2 * len (u i) ^ 2 ≤ _ := Finset.sum_le_sum fun i _ =>
      resolvent_energy B Lᵀ hLt (form_transpose B L hform) (cay B Lᵀ ^ i *ᵥ y)
    rw [← Finset.mul_sum] at h2
    linarith
  have hv2 : ∑ i ∈ Finset.range s, len (v i) ^ 2 ≤ len x ^ 2 / 4 := by
    have h1 := sum_len_le (A := symA Bᵀ) x s
    have h2 : ∑ i ∈ Finset.range s, 4 * len (v i) ^ 2
        ≤ ∑ i ∈ Finset.range s,
          (len (symA Bᵀ ^ i *ᵥ x) ^ 2 - len (symA Bᵀ *ᵥ (symA Bᵀ ^ i *ᵥ x)) ^ 2) :=
      Finset.sum_le_sum fun i _ => by
      have h3 : len (v i) ≤ len (((1 + gram B)⁻¹ * Bᵀ) *ᵥ (symA Bᵀ ^ i *ᵥ x)) := by
        simp only [hv]
        rw [Rmat_eq', ← mulVec_mulVec, ← mulVec_mulVec]
        exact (len_mulVec_le _ _).trans (mul_le_of_le_one_left (len_nonneg _) (norm_lowProj_le B r))
      have h4 := energy_identity B (1 + gram B) (isUnit_det_one_add_gram B) (symA Bᵀ ^ i *ᵥ x)
      rw [add_sub_cancel_right, one_mulVec, ← symA_transpose_eq_cay, ← len_sq, ← len_sq,
        ← len_sq] at h4
      rw [h4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_nonneg _) h3 2) (by norm_num)
    rw [← Finset.mul_sum] at h2
    linarith
  have hterm : ∀ i ∈ Finset.range s,
      |y ⬝ᵥ (cay B L ^ (s - 1 - i) * ((2 : ℝ) • (B * L⁻¹) * (E * Rmat B r i))) *ᵥ x|
        ≤ 2 * ‖E‖ * (len (u (s - 1 - i)) * len (v i)) := by
    intro i _
    have e : y ⬝ᵥ (cay B L ^ (s - 1 - i) * ((2 : ℝ) • (B * L⁻¹) * (E * Rmat B r i))) *ᵥ x
        = 2 * (u (s - 1 - i) ⬝ᵥ E *ᵥ v i) := by
      rw [← mulVec_mulVec, dot_mulVec_transpose, transpose_pow, cay_transpose, Matrix.smul_mul,
        smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dot_mulVec_transpose, ← mulVec_mulVec,
        transpose_mul, transpose_nonsing_inv, smul_eq_mul]
    rw [e, abs_mul, abs_two]
    have h1 := (abs_dot_le (u (s - 1 - i)) (E *ᵥ v i)).trans
      (mul_le_mul_of_nonneg_left (len_mulVec_le E (v i)) (len_nonneg _))
    linarith
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range s) (fun i => len (u (s - 1 - i)))
    fun i => len (v i)
  have h5 : (∑ i ∈ Finset.range s, len (u (s - 1 - i)) * len (v i)) ^ 2
      ≤ (len y * len x / 2) ^ 2 := by
    refine hcs.trans ((mul_le_mul hu2 hv2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans ?_)
    have : 0 ≤ len y ^ 2 * len x ^ 2 := by positivity
    linarith [show (len y * len x / 2) ^ 2 = len y ^ 2 * len x ^ 2 / 4 by ring,
      show len y ^ 2 / 2 * (len x ^ 2 / 4) = len y ^ 2 * len x ^ 2 / 8 by ring]
  have h6 := le_of_sq_le_sq h5
    (div_nonneg (mul_nonneg (len_nonneg _) (len_nonneg _)) zero_le_two)
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * ‖E‖ by positivity)
  linarith

/-- Low part of Lemma 3: summation by parts. -/
lemma low_part (B A G T : Mat) (hA : ‖A‖ ≤ 1) {h γ : ℝ} (hh : 1 ≤ h) (hG : ‖G‖ ≤ γ) (s : ℕ) :
    ‖∑ i ∈ Finset.range (s + 1), A ^ (s - i) * ((1 - A) * (G * T * Rmat B (1 / h) i))‖
      ≤ 10 * ‖T‖ * γ / √h := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hG
  have hGT : ‖G * T‖ ≤ γ * ‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have hc : ∀ (M : Mat) (c : ℝ), ‖M‖ ≤ c → ‖G * T * M‖ ≤ γ * ‖T‖ * c := fun M c hM =>
    (norm_mul_le _ _).trans (mul_le_mul hGT hM (norm_nonneg _) (by positivity))
  have hp : ∀ (n : ℕ) (M : Mat), ‖A ^ n * M‖ ≤ ‖M‖ := fun n M =>
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_pow_le_one' hA n))
  rw [abel_sum A fun i => G * T * Rmat B (1 / h) i]
  have hY : ∀ i, ‖G * T * Rmat B (1 / h) i‖ ≤ γ * ‖T‖ * (1 / √h) := fun i =>
    hc _ _ (norm_Rmat_le B (by linarith) i)
  have hS : ‖∑ i ∈ Finset.range s,
      A ^ (s - i) * (G * T * Rmat B (1 / h) i - G * T * Rmat B (1 / h) (i + 1))‖
        ≤ γ * ‖T‖ * (8 / √h) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.range s,
        ‖A ^ (s - i) * (G * T * Rmat B (1 / h) i - G * T * Rmat B (1 / h) (i + 1))‖
          ≤ γ * ‖T‖ * 2 * (1 / √(h + i) ^ 3) := by
      intro i _
      rw [← Matrix.mul_sub]
      refine (hp _ _).trans ((hc _ _ (norm_Rmat_sub_le B hh i)).trans_eq (by ring))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_three_halves_le hh s) (by positivity)).trans_eq ?_
    ring
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hY s) ((hp _ _).trans (hY 0)))) hS).trans_eq ?_)
  ring

/-- **Lemma 3 with free cut-offs** `h ≥ 1` (the paper's `h*`) and `h' > 0`; `T = L - 1 - W`. -/
theorem key_estimate (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p)
    {h h' : ℝ} (hh : 1 ≤ h) (hh' : 0 < h') (s : ℕ) :
    ‖cay B L ^ s - symA Bᵀ ^ s‖
      ≤ √(‖L‖ ^ 3 * h / ((s : ℝ) + 1)) + √(‖1 + gram B‖ ^ 3 * h / ((s : ℝ) + 1))
        + ‖lowProj B (1 / h') * (L - (1 + gram B)) * lowProj B (1 / h)‖
        + 10 * ‖L - (1 + gram B)‖ * √h' / √h := by
  have h0 : 0 < h := by linarith
  set A := cay B L with hA
  set A₀ := symA Bᵀ with hA₀
  set T := L - (1 + gram B) with hT
  set Q := lowProj Bᵀ (1 / h) with hQ
  have hA1 : ‖A‖ ≤ 1 := cay_contraction B L hL hform
  have h1 : ‖A ^ s * (1 - Q)‖ ≤ √(‖L‖ ^ 3 * h / ((s : ℝ) + 1)) := cay_decay B L hL hform s h0
  have h2 : ‖A₀ ^ s * (1 - Q)‖ ≤ √(‖1 + gram B‖ ^ 3 * h / ((s : ℝ) + 1)) := by
    rw [hA₀, symA_transpose_eq_cay]
    exact cay_decay B _ (isUnit_det_one_add_gram B) (sym_form B) s h0
  have h3 : ‖(A ^ s - A₀ ^ s) * Q‖
      ≤ ‖lowProj B (1 / h') * T * lowProj B (1 / h)‖ + 10 * ‖T‖ * √h' / √h := by
    rcases s with _ | s
    · simp only [pow_zero, sub_self, Matrix.zero_mul, norm_zero]; positivity
    obtain ⟨G, hG, hGn⟩ := cutoff Bᵀ (one_div_pos.2 hh')
    rw [one_div_one_div] at hGn
    rw [transpose_transpose] at hG
    have hKG : (2 : ℝ) • (B * L⁻¹) * (1 - lowProj B (1 / h')) = (1 - A) * G := by
      rw [← hG, hA, cay, sub_sub_cancel]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have hsplit : ∀ i, (2 : ℝ) • (B * L⁻¹) * (T * Rmat B (1 / h) i)
        = (2 : ℝ) • (B * L⁻¹)
            * (lowProj B (1 / h') * T * lowProj B (1 / h) * Rmat B (1 / h) i)
          + (1 - A) * (G * T * Rmat B (1 / h) i) := by
      intro i
      have e1 : lowProj B (1 / h') * T * lowProj B (1 / h) * Rmat B (1 / h) i
          = lowProj B (1 / h') * (T * Rmat B (1 / h) i) := by
        rw [Matrix.mul_assoc _ (lowProj B (1 / h)), lowProj_mul_Rmat, Matrix.mul_assoc]
      have e2 : (1 - A) * (G * T * Rmat B (1 / h) i)
          = (2 : ℝ) • (B * L⁻¹) * ((1 - lowProj B (1 / h')) * (T * Rmat B (1 / h) i)) := by
        rw [← Matrix.mul_assoc _ (1 - _), hKG]
        simp only [Matrix.mul_assoc]
      rw [e1, e2, ← Matrix.mul_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
    rw [hA, hA₀, hQ, telescope B L hL]
    simp only [← hT, hsplit, Matrix.mul_add, Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add (high_part B L _ hL hform _ _) ?_)
    simp only [Nat.add_sub_cancel]
    exact low_part B A G T hA1 hh hGn s
  have e : A ^ s - A₀ ^ s
      = (A ^ s - A₀ ^ s) * Q + (A ^ s * (1 - Q) - A₀ ^ s * (1 - Q)) := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (A ^ s * (1 - Q)) (A₀ ^ s * (1 - Q))
  linarith

end
end B301

#print axioms B301.telescope
#print axioms B301.high_part
#print axioms B301.low_part
#print axioms B301.key_estimate
