/-
The complex structure `J(O)` on the odd part of the first and last `2⌊d/4⌋` coordinates, the sign
pattern `σ` of `S` without its middle block, and the sub-Gaussian bound for `⟨g,J(O)⟩`, `O` Haar.
-/
import Mathlib
import Path

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

abbrev Pairs (d : ℕ) := Fin (d / 4) ⊕ Fin (d / 4)

/-- The first `2⌊d/4⌋` coordinates. -/
def emb (d : ℕ) : Pairs d → Fin d
  | .inl i => ⟨i, by omega⟩
  | .inr i => ⟨d / 4 + i, by omega⟩

lemma emb_inj : Function.Injective (emb d) := by
  rintro (i | i) (j | j) h <;> simp only [emb, Fin.mk.injEq] at h
  · congr 1; ext; exact h
  · omega
  · omega
  · congr 1; ext; omega

lemma emb_lt (i : Pairs d) : (emb d i : ℕ) < 2 * (d / 4) := by
  rcases i with i | i <;> simp only [emb] <;> omega

lemma emb_ne_rev (i j : Pairs d) : emb d i ≠ (emb d j).rev := by
  intro h
  have h1 := emb_lt i
  have h2 := emb_lt j
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  omega

lemma exists_emb {a : Fin d} (h : (a : ℕ) < 2 * (d / 4)) : ∃ i, emb d i = a := by
  by_cases h1 : (a : ℕ) < d / 4
  · exact ⟨.inl ⟨a, h1⟩, rfl⟩
  · exact ⟨.inr ⟨a - d / 4, by omega⟩, by ext; simp only [emb]; omega⟩

/-- `a` is moved by the reversal. -/
def Moved (a : Fin d) : Prop := (a : ℕ) < 2 * (d / 4) ∨ (a.rev : ℕ) < 2 * (d / 4)

instance : DecidablePred (Moved (d := d)) := fun a => by unfold Moved; infer_instance

lemma moved_rev {a : Fin d} : Moved a.rev ↔ Moved a := by
  simp only [Moved, Fin.rev_rev]; exact or_comm

/-- Reversal of all but the middle `d - 4⌊d/4⌋ ≤ 3` coordinates. -/
def rho (d : ℕ) : Equiv.Perm (Fin d) :=
  Function.Involutive.toPerm (fun a => if Moved a then a.rev else a) (by
    intro a
    by_cases h : Moved a
    · simp [h, moved_rev]
    · simp [h])

lemma rho_apply (a : Fin d) : rho d a = if Moved a then a.rev else a := rfl

/-- Sign pattern of `S`, without the middle block. -/
def sig (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := of fun a b =>
  if ¬ Moved a ∧ ¬ Moved b then 0 else if b < a then 1 else if a < b then -1 else 0

lemma abs_sig_le (a b : Fin d) : |sig d a b| ≤ 1 := by
  simp only [sig, of_apply]; split_ifs <;> simp

lemma sig_odd (a b : Fin d) : sig d (rho d a) (rho d b) = -sig d a b := by
  simp only [sig, of_apply, rho_apply]
  by_cases ha : Moved a <;> by_cases hb : Moved b <;>
    simp only [ha, hb, moved_rev, if_true, if_false, not_true, not_false_eq_true, and_true,
      and_false, and_self, false_and, Fin.rev_lt_rev, neg_zero]
  · rcases lt_trichotomy a b with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  · unfold Moved at ha hb
    have hr := Fin.val_rev a
    have hr' := Fin.val_rev b
    simp only [Fin.lt_def]
    split_ifs <;> first | omega | norm_num
  · unfold Moved at ha hb
    have hr := Fin.val_rev a
    have hr' := Fin.val_rev b
    simp only [Fin.lt_def]
    split_ifs <;> first | omega | norm_num

/-- Orthonormal vectors `(e_a - e_{rev a})/√2`. -/
noncomputable def cmat (d : ℕ) : Matrix (Fin d) (Pairs d) ℝ := of fun a i =>
  √(1 / 2) * ((if a = emb d i then 1 else 0) - (if a = (emb d i).rev then 1 else 0))

lemma r_sq : √(1 / 2 : ℝ) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)

lemma cmat_orth : (cmat d)ᵀ * cmat d = 1 := by
  ext i j
  have e : ∀ a, (cmat d)ᵀ i a * cmat d a j = 1 / 2 *
      (((if a = emb d i then 1 else 0) - (if a = (emb d i).rev then 1 else 0))
        * ((if a = emb d j then 1 else 0) - (if a = (emb d j).rev then 1 else 0))) := by
    intro a
    simp only [cmat, transpose_apply, of_apply]
    rw [mul_mul_mul_comm, r_sq]
  rw [mul_apply, Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, emb_ne_rev, if_false, (emb_ne_rev _ _).symm, Fin.rev_inj,
    emb_inj.eq_iff, one_apply]
  split_ifs <;> norm_num

lemma cmat_mul_transpose (a b : Fin d) :
    (1 - (2 : ℝ) • (cmat d * (cmat d)ᵀ) : Mat) a b = if b = rho d a then 1 else 0 := by
  have e : ∀ i, cmat d a i * (cmat d)ᵀ i b = 1 / 2 *
      (((if a = emb d i then 1 else 0) - (if a = (emb d i).rev then 1 else 0))
        * ((if b = emb d i then 1 else 0) - (if b = (emb d i).rev then 1 else 0))) := by
    intro i
    simp only [cmat, transpose_apply, of_apply]
    rw [mul_mul_mul_comm, r_sq]
  rw [Matrix.sub_apply, Matrix.smul_apply, mul_apply, Finset.sum_congr rfl fun a _ => e a,
    ← Finset.mul_sum, rho_apply, one_apply, smul_eq_mul]
  by_cases h : Moved a
  · obtain ⟨i, hi⟩ : ∃ i, a = emb d i ∨ a = (emb d i).rev := by
      rcases h with h | h
      · obtain ⟨i, hi⟩ := exists_emb h; exact ⟨i, .inl hi.symm⟩
      · obtain ⟨i, hi⟩ := exists_emb h; exact ⟨i, .inr (by rw [hi, Fin.rev_rev])⟩
    rw [Finset.sum_eq_single i]
    · have hne : ¬ emb d i = (emb d i).rev := emb_ne_rev i i
      rcases hi with hi | hi <;> subst hi <;>
        simp only [h, if_true, hne, Ne.symm hne, if_false, Fin.rev_rev] <;>
        by_cases h1 : b = emb d i <;> by_cases h2 : b = (emb d i).rev <;>
        simp_all [eq_comm]
    · intro j _ hj
      have h1 : a ≠ emb d j := by
        rcases hi with hi | hi <;> rw [hi]
        · exact fun h => hj (emb_inj h).symm
        · exact (emb_ne_rev j i).symm
      have h2 : a ≠ (emb d j).rev := by
        rcases hi with hi | hi <;> rw [hi]
        · exact emb_ne_rev i j
        · exact fun h => hj (emb_inj (Fin.rev_injective h)).symm
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h, eq_comm]
    · intro j _
      have h1 : a ≠ emb d j := fun h' => h (.inl (h' ▸ emb_lt j))
      have h2 : a ≠ (emb d j).rev := fun h' => h (.inr (by rw [h', Fin.rev_rev]; exact emb_lt j))
      simp [h1, h2]

/-- Block form of the complex structure. -/
def kmat (O : Orth (d / 4)) : Matrix (Pairs d) (Pairs d) ℝ :=
  fromBlocks 0 (-(O : Matrix (Fin (d / 4)) (Fin (d / 4)) ℝ)ᵀ) (O : Matrix _ _ ℝ) 0

noncomputable def jmat (O : Orth (d / 4)) : Mat := cmat d * kmat O * (cmat d)ᵀ
noncomputable def qmat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := cmat d * (cmat d)ᵀ

lemma kmat_sq (O : Orth (d / 4)) : kmat O * kmat O = -1 := by
  rw [kmat, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg,
    orth_mul_transpose, orth_transpose_mul]
  rw [← fromBlocks_one, fromBlocks_neg, neg_zero]

lemma cstr (O : Orth (d / 4)) : CStr (jmat O) (qmat d) where
  skewJ := by
    have : (kmat O)ᵀ = -kmat O := by simp [kmat, fromBlocks_transpose, fromBlocks_neg]
    simp only [jmat, transpose_mul, transpose_transpose, this, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  symQ := by simp only [qmat, transpose_mul, transpose_transpose]
  JJ := by
    calc jmat O * jmat O = cmat d * kmat O * ((cmat d)ᵀ * cmat d) * kmat O * (cmat d)ᵀ := by
          simp only [jmat, Matrix.mul_assoc]
      _ = cmat d * (kmat O * kmat O) * (cmat d)ᵀ := by
          rw [cmat_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [kmat_sq]; simp [qmat]
  JQ := by
    calc jmat O * qmat d = cmat d * kmat O * ((cmat d)ᵀ * cmat d) * (cmat d)ᵀ := by
          simp only [jmat, qmat, Matrix.mul_assoc]
      _ = _ := by rw [cmat_orth, Matrix.mul_one, jmat]
  QJ := by
    calc qmat d * jmat O = cmat d * ((cmat d)ᵀ * cmat d) * kmat O * (cmat d)ᵀ := by
          simp only [jmat, qmat, Matrix.mul_assoc]
      _ = _ := by rw [cmat_orth, Matrix.mul_one, jmat]

/-! ### `⟨g,J(O)⟩` is a linear functional of `O` -/

lemma bessel {m : Type*} [Fintype m] (M : Matrix (Fin d) m ℝ) :
    ∑ i, ∑ k, ((cmat d)ᵀ * M) i k ^ 2 ≤ ∑ a, ∑ k, M a k ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
  refine Finset.sum_le_sum fun k _ => ?_
  set w : Fin d → ℝ := fun a => M a k
  set y : Pairs d → ℝ := (cmat d)ᵀ *ᵥ w with hy
  have h1 : ∑ i, ((cmat d)ᵀ * M) i k ^ 2 = y ⬝ᵥ y := by
    simp only [dotProduct, ← sq]; rfl
  have h2 : ∑ a, M a k ^ 2 = w ⬝ᵥ w := by simp only [dotProduct, ← sq]; rfl
  have h3 : (cmat d *ᵥ y) ⬝ᵥ (cmat d *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, vecMul_mulVec, cmat_orth, vecMul_one]
  have h4 : w ⬝ᵥ (cmat d *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h5 : 0 ≤ (w - cmat d *ᵥ y) ⬝ᵥ (w - cmat d *ᵥ y) := dot_self_nonneg _
  have h6 : (cmat d *ᵥ y) ⬝ᵥ w = y ⬝ᵥ y := by rw [dotProduct_comm]; exact h4
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h3, h4, h6] at h5
  rw [h1, h2]; linarith

/-- The matrix `h` with `⟨g,J(O)⟩ = ⟨h,O⟩`. -/
noncomputable def redG (g : Mat) : Matrix (Fin (d / 4)) (Fin (d / 4)) ℝ := of fun i j =>
  ((cmat d)ᵀ * g * cmat d) (.inr i) (.inl j) - ((cmat d)ᵀ * g * cmat d) (.inl j) (.inr i)

lemma ip_jmat (g : Mat) (O : Orth (d / 4)) :
    ip g (jmat O) = ip (redG g) (O : Matrix (Fin (d / 4)) (Fin (d / 4)) ℝ) := by
  set h := (cmat d)ᵀ * g * cmat d with hh
  have h1 : ip g (jmat O) = (hᵀ * kmat O).trace := by
    rw [ip_eq_trace, jmat, hh, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, trace]
  simp only [diag, mul_apply, transpose_apply, Fintype.sum_sum_type, kmat, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  simp only [ip, redG, of_apply, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]
  congr 1
  exact Finset.sum_comm

lemma frobSq_redG_le (g : Mat) : frobSq (redG g) ≤ 2 * frobSq g := by
  set h := (cmat d)ᵀ * g * cmat d with hh
  have h1 : ∑ i, ∑ j, h i j ^ 2 ≤ frobSq g := by
    calc _ ≤ ∑ a, ∑ k, (g * cmat d) a k ^ 2 := by
          rw [hh]; simp only [Matrix.mul_assoc]; exact bessel _
      _ = ∑ k, ∑ a, ((cmat d)ᵀ * gᵀ) k a ^ 2 := by
          rw [Finset.sum_comm]; simp only [← transpose_mul, transpose_apply]
      _ ≤ ∑ a, ∑ k, gᵀ a k ^ 2 := bessel _
      _ = _ := frobSq_transpose g
  have h2 : frobSq (redG g) ≤ ∑ i, ∑ j, 2 * h (.inr i) (.inl j) ^ 2
      + ∑ i, ∑ j, 2 * h (.inl j) (.inr i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [redG, of_apply]
    nlinarith [sq_nonneg (h (.inr i) (.inl j) + h (.inl j) (.inr i))]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib] at h1
  rw [Finset.sum_comm (f := fun i j => 2 * h (.inl j) (.inr i) ^ 2)] at h2
  simp only [← Finset.mul_sum] at h2
  have p1 : 0 ≤ ∑ i, ∑ j, h (.inl i) (.inl j) ^ 2 := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, h (.inr i) (.inr j) ^ 2 := by positivity
  linarith

/-- **Laplace transform of `⟨g,J(O)⟩` for Haar `O`.** -/
theorem lint_jmat (hd : 88000 ≤ d) (g : Mat) (c : ℝ) :
    ∫⁻ O : Orth (d / 4), ex (c * ip g (jmat O)) ∂haarO (d / 4)
      ≤ 2 * ex (130 * c ^ 2 * frobSq g / d) := by
  have hn : 22000 ≤ d / 4 := by omega
  have e : ∀ O : Orth (d / 4), c * ip g (jmat O) = ip (c • redG g) (O : Matrix _ _ ℝ) := by
    intro O
    rw [ip_jmat]
    simp only [ip, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp_rw [e]
  refine (orth_subgaussian hn _).trans (mul_le_mul_right (ex_mono ?_) _)
  have e2 : frobSq (c • redG g) = c ^ 2 * frobSq (redG g) := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]
  have h1 : (d : ℝ) ≤ 5 * ((d / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 5 * (d / 4))
  have h2 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h3 : (0 : ℝ) < ((d / 4 : ℕ) : ℝ) := by linarith
  have h4 := frobSq_redG_le g
  have h5 := frobSq_nonneg g
  rw [e2, div_le_div_iff₀ h3 h2]
  have h6 : c ^ 2 * frobSq (redG g) ≤ c ^ 2 * (2 * frobSq g) := by gcongr
  have h7 : 0 ≤ c ^ 2 * (2 * frobSq g) := by positivity
  calc _ ≤ 13 * (c ^ 2 * (2 * frobSq g)) * (5 * ((d / 4 : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

end B301

#print axioms B301.lint_jmat
