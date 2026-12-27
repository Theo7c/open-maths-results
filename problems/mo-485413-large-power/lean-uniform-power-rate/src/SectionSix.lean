/-
R = `../uniform-power-rate-20261227.md` (public: `uniform-power-rate.md`), section 6:
`tr A^s > ‖A^s‖_F²` for all `s ≥ 10/g₁`, for the product of projections itself.
Deterministic: the gap condition (G6) and `‖W‖ ≤ 5`, `‖T‖ ≤ C₀`, `Δ ≥ 1/2` are HYPOTHESES.
Neither (E2) nor (E3) is assumed.  This is not the uniform power rate theorem.
-/
import Mathlib
import SpectralRatio

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The eigenvalues in Mathlib's order are a relabelling of `gEig`. -/
lemma exists_relabel (B : Mat) : ∃ e : Fin d ≃ Fin d,
    ∀ i, (isHermitian_gram Bᵀ).eigenvalues i = gEig B (e i) := by
  let e₁ : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e₂ : Fin d ≃ Fin (Fintype.card (Fin d)) := Fin.revPerm.trans (finCongr (Fintype.card_fin d).symm)
  refine ⟨e₁.symm.trans e₂.symm, fun i => ?_⟩
  rw [← gEig_transpose, gEig]
  have : Fin.cast (Fintype.card_fin d).symm ((e₁.symm.trans e₂.symm) i).rev = e₁.symm i := by
    have h : e₂ (e₂.symm (e₁.symm i)) = e₁.symm i := e₂.apply_symm_apply _
    exact h
  rw [this]
  rfl

/-- **R section 6** for `A = 1 - 2 B L⁻¹ Bᵀ`. -/
theorem cay_range (B L : Mat) (hB : IsUnit B.det) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) {M : ℝ}
    (hLM : ‖L‖ ≤ M) (hWM : 1 + ‖gram B‖ ≤ M) (hW : ‖gram B‖ ≤ 5) {k₁ k₂ : Fin d}
    (hk₁ : (k₁ : ℕ) = 0) (hk₂ : (k₂ : ℕ) = 1)
    (hg0 : 0 < gEig B k₁) (hg1 : gEig B k₁ ≤ 1 / 20) (hgap : gEig B k₁ < gEig B k₂)
    (hsmall : 2 * 10 ^ 7 * (gEig B k₁ * ((8 * M ^ 2 + 4 * M) * fro (pert B L)))
      * ∑ k, gEig B k₁ / gEig B k ≤ 1 - gEig B k₁ / gEig B k₂)
    {s : ℕ} (hs : 10 ≤ s * gEig B k₁) (hds : d * (3 / 4 : ℝ) ^ s ≤ 1 / 8) :
    frobSq (cay B L ^ s) < (cay B L ^ s).trace := by
  obtain ⟨e, he⟩ := exists_relabel B
  set U : Mat := ((isHermitian_gram Bᵀ).eigenvectorUnitary : Mat) with hU
  have hUU : Uᵀ * U = 1 := eigU_mul' Bᵀ
  have hUU' : U * Uᵀ = 1 := eigU_mul Bᵀ
  have hUn : ‖U‖ ≤ 1 := norm_le_one_of_dot fun x => le_of_eq (by
    rw [dot_mulVec_transpose, mulVec_mulVec, hUU, one_mulVec])
  have hUn' : ‖Uᵀ‖ ≤ 1 := by rwa [norm_transpose']
  have fs : ∀ K R M : Mat, ‖K‖ ≤ 1 → ‖R‖ ≤ 1 → fro (K * M * R) ≤ fro M := fun K R M hK hR =>
    (fro_mul_le' _ _).trans ((mul_le_of_le_one_right (fro_nonneg _) hR).trans
      ((fro_mul_le _ _).trans (mul_le_of_le_one_left (fro_nonneg _) hK)))
  set A := cay B L with hA
  have hpow : ∀ m : ℕ, (Uᵀ * A * U) ^ m = Uᵀ * A ^ m * U := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hUU]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = Uᵀ * A ^ m * (U * Uᵀ) * A * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hsym : ∀ m : ℕ, Uᵀ * symA Bᵀ ^ m * U = diagonal fun i => cayS (gEig B (e i)) ^ m :=
    fun m => by
    rw [symA_eq_specFn, specFn_pow, specFn]
    simp only [he]
    calc _ = (Uᵀ * U) * diagonal (fun i => cayS (gEig B (e i)) ^ m) * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hLM
  have hle : ∀ k, gEig B k ≤ 5 := fun k => by
    refine le_trans ?_ hW
    have h1 : gEig B k = (isHermitian_gram Bᵀ).eigenvalues (e.symm k) := by rw [he]; simp
    have h2 : ‖gram Bᵀ‖ = ‖gram B‖ := by
      have := norm_sq_eq Bᵀ
      rw [norm_transpose', norm_sq_eq B] at this
      exact this.symm
    rw [h1, ← h2]
    have h3 : diagonal (isHermitian_gram Bᵀ).eigenvalues = Uᵀ * gram Bᵀ * U := by
      have h5 : gram Bᵀ = U * diagonal (isHermitian_gram Bᵀ).eigenvalues * Uᵀ :=
        (specFn_id Bᵀ).symm
      calc _ = (Uᵀ * U) * diagonal (isHermitian_gram Bᵀ).eigenvalues * (Uᵀ * U) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * diagonal (isHermitian_gram Bᵀ).eigenvalues * Uᵀ) * U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [← h5]
    have h4 := abs_diag_le_norm (diagonal (isHermitian_gram Bᵀ).eigenvalues) (e.symm k)
    rw [diagonal_apply_eq, h3] at h4
    refine (le_abs_self _).trans (h4.trans ((norm_mul_le _ _).trans ?_))
    exact (mul_le_of_le_one_right (norm_nonneg _) hUn).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUn'))
  have hmain := diag_range (A := Uᵀ * A * U) (g := fun i => gEig B (e i)) (i₀ := e.symm k₁)
    (l := gEig B k₁) (l' := gEig B k₂) (Φ := (8 * M ^ 2 + 4 * M) * fro (pert B L))
    (by simp) hg0 hg1 hgap (fun i => hle _)
    (fun i hi => gEig_mono B (by
      have h1 : e i ≠ k₁ := fun h => hi (by rw [← h]; simp)
      have h2 : (e i : ℕ) ≠ 0 := fun h => h1 (Fin.ext (by omega))
      exact Fin.le_def.2 (by omega)))
    (mul_nonneg (by positivity) (fro_nonneg _))
    (fun m => by
      have h1 := cay_power_diff B L hB hL hform hLM hWM m
      have h2 : (Uᵀ * A * U) ^ m - diagonal (fun i => cayS (gEig B (e i)) ^ m)
          = Uᵀ * (A ^ m - symA Bᵀ ^ m) * U := by
        rw [hpow, ← hsym, Matrix.mul_sub, Matrix.sub_mul]
      rw [h2]
      exact (mul_le_mul_of_nonneg_left (fs _ _ _ hUn' hUn) (by positivity)).trans h1)
    (by rw [Equiv.sum_comp e fun k => gEig B k₁ / gEig B k]; exact hsmall) hs hds
  rw [hpow] at hmain
  have h1 : (Uᵀ * A ^ s * U).trace = (A ^ s).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have h2 : frobSq (A ^ s) ≤ frobSq (Uᵀ * A ^ s * U) := by
    have e1 : A ^ s = U * (Uᵀ * A ^ s * U) * Uᵀ := by
      calc A ^ s = (U * Uᵀ) * A ^ s * (U * Uᵀ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h3 := fs U Uᵀ (Uᵀ * A ^ s * U) hUn hUn'
    rw [← e1] at h3
    rw [← fro_sq, ← fro_sq]
    exact pow_le_pow_left₀ (fro_nonneg _) h3 2
  rw [← h1]
  exact h2.trans_lt hmain

/-- `Z - D` for the product of projections, `B = cX`: the paper's `D^{1/2} T D^{1/2}`. -/
noncomputable def zPert (B : Mat) : Mat := (B⁻¹)ᵀ * tmat' B * B⁻¹
where
  /-- `T = Δ - 1 + S`. -/
  tmat' (B : Mat) : Mat := delta B - 1 + skew B

/-- In an orthonormal eigenbasis `P` of `W`, with eigenvalues `e`:
`‖Z - D‖_F² = ∑ (P^T T P)_ij² / (e_i e_j)`. -/
theorem frobSq_zPert (B P : Mat) (e : Fin d → ℝ) (hP : Pᵀ * P = 1)
    (hW : gram B = P * diagonal e * Pᵀ) (he : ∀ i, 0 < e i) :
    frobSq (zPert B) = ∑ i, ∑ j, (Pᵀ * (delta B - 1 + skew B) * P) i j ^ 2 / (e i * e j) := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.1 hP
  set T := delta B - 1 + skew B with hT
  have hinv : B⁻¹ * (B⁻¹)ᵀ = P * diagonal (fun i => (e i)⁻¹) * Pᵀ := by
    rw [transpose_nonsing_inv, ← Matrix.mul_inv_rev]
    refine inv_eq_left_inv ?_
    change _ * gram B = 1
    rw [hW]
    calc _ = P * diagonal (fun i => (e i)⁻¹) * (Pᵀ * P) * diagonal e * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P * (diagonal (fun i => (e i)⁻¹) * diagonal e) * Pᵀ := by
          rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [diagonal_mul_diagonal]
          have : (fun i => (e i)⁻¹ * e i) = fun _ => (1 : ℝ) := by
            ext i; exact inv_mul_cancel₀ (he i).ne'
          rw [this, diagonal_one, Matrix.mul_one, hP']
  set R := Pᵀ * T * P with hR
  have h1 : frobSq (zPert B)
      = (Rᵀ * diagonal (fun i => (e i)⁻¹) * R * diagonal (fun i => (e i)⁻¹)).trace := by
    rw [frobSq_eq_trace]
    have : (zPert B)ᵀ * zPert B
        = (B⁻¹)ᵀ * (Tᵀ * (B⁻¹ * (B⁻¹)ᵀ) * T * B⁻¹) := by
      change ((B⁻¹)ᵀ * T * B⁻¹)ᵀ * ((B⁻¹)ᵀ * T * B⁻¹) = _
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    have h2 : Tᵀ * (B⁻¹ * (B⁻¹)ᵀ) * T * B⁻¹ * (B⁻¹)ᵀ
        = Tᵀ * (B⁻¹ * (B⁻¹)ᵀ) * T * (B⁻¹ * (B⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    rw [h2, hinv]
    have h3 : Tᵀ * (P * diagonal (fun i => (e i)⁻¹) * Pᵀ) * T
          * (P * diagonal (fun i => (e i)⁻¹) * Pᵀ)
        = (Tᵀ * (P * diagonal (fun i => (e i)⁻¹) * Pᵀ) * T * P
            * diagonal (fun i => (e i)⁻¹)) * Pᵀ := by simp only [Matrix.mul_assoc]
    rw [h3, trace_mul_comm, hR]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h1, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_diagonal, mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply]
  have := (he i).ne'; have := (he j).ne'
  field_simp

/-- **R section 6 for the product of projections.** `X` real `d × d` invertible, `c ≠ 0`
(paper: `1/√d`), `W = (cX)ᵀ(cX)` with eigenvalues `g₁ < g₂ ≤ …` (`k₁, k₂` are the first two
indices). Assume `Δ ≥ 1/2`, `‖W‖ ≤ 5`, `‖T‖ ≤ C₀`, `g₁ ≤ 1/20` and the gap condition
`2·10⁷ (8M²+4M) · g₁‖Z-D‖_F · ∑ g₁/g_k ≤ 1 - g₁/g₂`, `M = 6 + C₀`.
Then the same `X` satisfies `‖A^s‖_F² < tr A^s` for EVERY `s ≥ 10/g₁` with `d (3/4)^s ≤ 1/8`. -/
theorem paper_section_six (X : Mat) {c : ℝ} (hc : c ≠ 0) {C₀ : ℝ} (hX : IsUnit X.det)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) (hW : ‖gram (c • X)‖ ≤ 5)
    (hT : ‖delta (c • X) - 1 + skew (c • X)‖ ≤ C₀) {k₁ k₂ : Fin d}
    (hk₁ : (k₁ : ℕ) = 0) (hk₂ : (k₂ : ℕ) = 1)
    (hg0 : 0 < gEig (c • X) k₁) (hg1 : gEig (c • X) k₁ ≤ 1 / 20)
    (hgap : gEig (c • X) k₁ < gEig (c • X) k₂)
    (hG6 : 2 * 10 ^ 7 * (gEig (c • X) k₁
        * ((8 * (6 + C₀) ^ 2 + 4 * (6 + C₀)) * fro (zPert (c • X))))
      * ∑ k, gEig (c • X) k₁ / gEig (c • X) k ≤ 1 - gEig (c • X) k₁ / gEig (c • X) k₂) :
    ∀ s : ℕ, 10 ≤ s * gEig (c • X) k₁ → d * (3 / 4 : ℝ) ^ s ≤ 1 / 8 →
      frobSq (projProduct X ^ s) < (projProduct X ^ s).trace := by
  intro s hs hds
  have hC : 0 ≤ C₀ := (norm_nonneg _).trans hT
  have hB : IsUnit (c • X).det := by
    rw [det_smul]; exact (IsUnit.mk0 _ (pow_ne_zero _ hc)).mul hX
  have hp : pert (c • X) (middle (c • X)) = zPert (c • X) := by
    rw [pert, zPert, zPert.tmat']
    congr 2
    rw [middle]; abel
  rw [projProduct_eq_cay X hc hΔ]
  refine cay_range (c • X) _ hB (isUnit_det_middle _ hΔ) (middle_form _ hΔ) (M := 6 + C₀)
    ?_ (by linarith) hW hk₁ hk₂ hg0 hg1 hgap (by rw [hp]; exact hG6) hs hds
  exact (norm_middle_le _).trans (by linarith)

end

end B301

#print axioms B301.cay_range
#print axioms B301.frobSq_zPert
#print axioms B301.paper_section_six
