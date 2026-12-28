import GOLDBERG.Core

/-! # Real matrices acting on complex vectors -/

open Polynomial
open scoped Matrix.Norms.L2Operator

namespace GOLDBERG

variable {n : ℕ}

abbrev RV (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev CV (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- A real matrix as an operator. -/
noncomputable abbrev op (A : Mat n) : RV n →L[ℝ] RV n := Matrix.toEuclideanCLM (𝕜 := ℝ) A

/-- A complex matrix as an operator. -/
noncomputable abbrev opC (B : Matrix (Fin n) (Fin n) ℂ) : CV n →L[ℂ] CV n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) B

noncomputable def reV (w : CV n) : RV n := WithLp.toLp 2 fun i => (w i).re
noncomputable def imV (w : CV n) : RV n := WithLp.toLp 2 fun i => (w i).im
noncomputable def ofV (v : RV n) : CV n := WithLp.toLp 2 fun i => (v i : ℂ)

theorem norm_reV_le (w : CV n) : ‖reV w‖ ≤ ‖w‖ := by
  apply le_of_sq_le _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ‖reV w i‖ ≤ ‖w i‖ := Complex.abs_re_le_norm _
  gcongr

theorem norm_imV_le (w : CV n) : ‖imV w‖ ≤ ‖w‖ := by
  apply le_of_sq_le _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ‖imV w i‖ ≤ ‖w i‖ := Complex.abs_im_le_norm _
  gcongr

theorem norm_ofV (v : RV n) : ‖ofV v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [ofV]

theorem eq_re_im (w : CV n) : w = ofV (reV w) + Complex.I • ofV (imV w) := by
  ext i
  simp only [ofV, reV, imV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_comm]; exact (Complex.re_add_im _).symm

theorem norm_le_re_im (w : CV n) : ‖w‖ ≤ ‖reV w‖ + ‖imV w‖ := by
  conv_lhs => rw [eq_re_im w]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, norm_ofV, norm_ofV]

theorem opC_apply (A : Mat n) (w : CV n) (i : Fin n) :
    opC (toC A) w i = ∑ j, (A i j : ℂ) * w j := by
  simp [opC, Matrix.mulVec, dotProduct]

theorem op_apply (A : Mat n) (v : RV n) (i : Fin n) : op A v i = ∑ j, A i j * v j := by
  simp [op, Matrix.mulVec, dotProduct]

theorem reV_op (A : Mat n) (w : CV n) : reV (opC (toC A) w) = op A (reV w) := by
  ext i
  rw [op_apply]
  change (opC (toC A) w i).re = _
  rw [opC_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

theorem imV_op (A : Mat n) (w : CV n) : imV (opC (toC A) w) = op A (imV w) := by
  ext i
  rw [op_apply]
  change (opC (toC A) w i).im = _
  rw [opC_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

theorem ofV_op (A : Mat n) (v : RV n) : opC (toC A) (ofV v) = ofV (op A v) := by
  ext i
  rw [opC_apply]
  change _ = ((op A v i : ℝ) : ℂ)
  rw [op_apply]; push_cast; rfl

theorem norm_le_toC (A : Mat n) : ‖A‖ ≤ ‖toC A‖ := by
  rw [Matrix.cstar_norm_def A, Matrix.cstar_norm_def (toC A)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [← norm_ofV, ← ofV_op, ← norm_ofV v]
  exact (opC (toC A)).le_opNorm _

theorem toC_norm_le (A : Mat n) : ‖toC A‖ ≤ 2 * ‖A‖ := by
  rw [Matrix.cstar_norm_def A, Matrix.cstar_norm_def (toC A)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine (norm_le_re_im _).trans ?_
  rw [reV_op, imV_op]
  have h1 := (op A).le_opNorm_of_le (norm_reV_le w)
  have h2 := (op A).le_opNorm_of_le (norm_imV_le w)
  linarith

theorem toC_pow (A : Mat n) (k : ℕ) : toC (A ^ k) = toC A ^ k :=
  map_pow (Complex.ofRealHom.mapMatrix) A k

/-- `(l - B) w = 0` with `w ≠ 0` makes `l` an eigenvalue. -/
theorem mem_spec {B : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} {w : CV n} (h : opC B w = l • w)
    (hw : w ≠ 0) : l ∈ spectrum ℂ B := by
  by_contra hl
  rw [spectrum.notMem_iff] at hl
  obtain ⟨R, hR⟩ := hl.exists_left_inv
  apply hw
  have h1 : opC (R * (algebraMap ℂ _ l - B)) w = 0 := by
    rw [opC, map_mul, map_sub, AlgHomClass.commutes]
    change opC R (l • w - opC B w) = 0
    rw [h, sub_self, map_zero]
  rw [hR, opC, map_one] at h1
  exact h1

/-- The characteristic polynomial written with `n` eigenvalues. -/
theorem charpoly_eq_prod (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ l : Fin n → ℂ, (∀ i, l i ∈ spectrum ℂ B) ∧ B.charpoly = ∏ i, (X - C (l i)) := by
  have hsp : B.charpoly.Splits := IsAlgClosed.splits _
  have hcard : B.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  refine ⟨fun i => B.charpoly.roots.toList.get (i.cast hcard.symm), fun i => ?_, ?_⟩
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact isRoot_of_mem_roots (Multiset.mem_toList.1 (List.get_mem _ _))
  · have h1 : B.charpoly = (B.charpoly.roots.map fun a => X - C a).prod := by
      have := hsp.eq_prod_roots
      rwa [B.charpoly_monic.leadingCoeff, C_1, one_mul] at this
    have h2 : (B.charpoly.roots.map fun a => X - C a).prod
        = (B.charpoly.roots.toList.map fun a => X - C a).prod := by
      conv_lhs => rw [← Multiset.coe_toList B.charpoly.roots]
      rw [Multiset.map_coe, Multiset.prod_coe]
    refine (h1.trans h2).trans ?_
    generalize B.charpoly.roots.toList = L at hcard
    subst hcard
    have h3 : (List.ofFn fun i : Fin L.length => X - C (L.get i)) = L.map fun a => X - C a := by
      apply List.ext_getElem <;> simp
    rw [← h3, List.prod_ofFn]
    rfl

end GOLDBERG
