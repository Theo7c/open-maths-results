import LPMEAN.Defs

/-! Powers of positive definite matrices, conjugation, polar decomposition.
`smul_rpow` follows `rpow_smul` in github.com/marcotom/Negative-Power-Means
(MIT licence, commit 8d9452844a62864ff6fc54ee6f11473fde6d98cd). -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LPMEAN
variable {m : ℕ} {A B X Y G V : Mat m}

lemma sp (h : A.PosDef) : IsStrictlyPositive A := h.isStrictlyPositive

lemma pd_rpow (h : A.PosDef) (t : ℝ) : (A ^ t).PosDef :=
  isStrictlyPositive_iff_posDef.1 ((sp h).rpow A t)

lemma rpow_mul' (h : A.PosDef) (x y : ℝ) : (A ^ x) ^ y = A ^ (x * y) := by
  by_cases hx : x = 0
  · subst hx; simp [CFC.rpow_zero A (sp h).nonneg]
  · exact CFC.rpow_rpow A x y hx (sp h)

lemma rpow_add' (h : A.PosDef) (x y : ℝ) : A ^ x * A ^ y = A ^ (x + y) :=
  (CFC.rpow_add h.isUnit).symm

lemma rpow_one' (h : A.PosDef) : A ^ (1 : ℝ) = A := CFC.rpow_one A (sp h).nonneg
lemma rpow_zero' (h : A.PosDef) : A ^ (0 : ℝ) = 1 := CFC.rpow_zero A (sp h).nonneg

lemma inv_eq_rpow (h : A.PosDef) : A⁻¹ = A ^ (-1 : ℝ) := by
  apply Matrix.inv_eq_left_inv
  nth_rw 2 [← rpow_one' h]
  rw [rpow_add' h]; norm_num [rpow_zero' h]

lemma rpow_inv' (h : A.PosDef) (t : ℝ) : (A ^ t)⁻¹ = A ^ (-t) := by
  rw [inv_eq_rpow (pd_rpow h t), rpow_mul' h]; congr 1; ring

lemma inv_rpow' (h : A.PosDef) (t : ℝ) : A⁻¹ ^ t = A ^ (-t) := by
  rw [inv_eq_rpow h, rpow_mul' h]; congr 1; ring

lemma herm_rpow (h : A.PosDef) (t : ℝ) : (A ^ t)ᴴ = A ^ t := (pd_rpow h t).isHermitian.eq

lemma inv_anti (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.ringInverse_le_ringInverse hAB (sp hA)

lemma pd_of_le (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef :=
  isStrictlyPositive_iff_posDef.1 ((sp hA).of_le hAB)

lemma conj_le (G : Mat m) (h : A ≤ B) : G * A * Gᴴ ≤ G * B * Gᴴ :=
  star_right_conjugate_le_conjugate h G

lemma pd_conj (hA : A.PosDef) (hG : IsUnit G) : (G * A * Gᴴ).PosDef := by
  have h0 : 0 ≤ G * A * Gᴴ := star_right_conjugate_nonneg (sp hA).nonneg G
  have hu : IsUnit (G * A * Gᴴ) := (hG.mul hA.isUnit).mul hG.star
  exact (h0.posSemidef.posDef_iff_isUnit).2 hu

lemma pd_smul (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : (c • A).PosDef := hA.smul hc

lemma pd_sq (hG : IsUnit G) : (G * Gᴴ).PosDef := by
  simpa using pd_conj (A := 1) Matrix.PosDef.one hG

/-- Unitary conjugation commutes with powers. -/
lemma conj_rpow (hA : A.PosDef) (hU : V * Vᴴ = 1) (t : ℝ) :
    (V * A * Vᴴ) ^ t = V * A ^ t * Vᴴ := by
  have hU' : Vᴴ * V = 1 := mul_eq_one_comm.mp hU
  let u : unitary (Mat m) := ⟨V, Unitary.mem_iff.2 ⟨hU', hU⟩⟩
  have hVu : IsUnit V := ⟨⟨V, Vᴴ, hU, hU'⟩, rfl⟩
  have h1 := pd_conj hA hVu
  rw [CFC.rpow_eq_cfc_real (sp h1).nonneg, CFC.rpow_eq_cfc_real (sp hA).nonneg]
  have hcont : ContinuousOn (fun x : ℝ => x ^ t) (spectrum ℝ A) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ((sp hA).spectrum_pos hx).ne'
  have hφ : Continuous (Unitary.conjStarAlgAut ℂ (Mat m) u) := by
    have : (Unitary.conjStarAlgAut ℂ (Mat m) u : Mat m → Mat m) = fun x => V * x * Vᴴ := by
      ext1 x; simp [u, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rw [this]; fun_prop
  have := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) (Unitary.conjStarAlgAut ℂ (Mat m) u)
    (fun x : ℝ => x ^ t) A hcont hφ hA.isHermitian.isSelfAdjoint
    (by simpa [u, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      h1.isHermitian.isSelfAdjoint)
  simpa [u, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using this.symm

lemma mul_rpow_half (h : A.PosDef) : A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) = A := by
  rw [rpow_add' h]; norm_num [rpow_one' h]

lemma half_neg (h : A.PosDef) : A ^ (1 / 2 : ℝ) * A ^ (-(1 / 2) : ℝ) = 1 := by
  rw [rpow_add' h]; norm_num [rpow_zero' h]

lemma neg_half (h : A.PosDef) : A ^ (-(1 / 2) : ℝ) * A ^ (1 / 2 : ℝ) = 1 := by
  rw [rpow_add' h]; norm_num [rpow_zero' h]

/-- Polar decomposition: `G = (G Gᴴ)^{1/2} U` with `U` unitary. -/
lemma polar (hG : IsUnit G) : ∃ U : Mat m, U * Uᴴ = 1 ∧ (G * Gᴴ) ^ (1 / 2 : ℝ) * U = G ∧
    U = (G * Gᴴ) ^ (-(1 / 2) : ℝ) * G := by
  have h := pd_sq hG
  refine ⟨(G * Gᴴ) ^ (-(1 / 2) : ℝ) * G, ?_, ?_, rfl⟩
  · rw [conjTranspose_mul, herm_rpow h]
    calc _ = (G * Gᴴ) ^ (-(1 / 2) : ℝ) * (G * Gᴴ) * (G * Gᴴ) ^ (-(1 / 2) : ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          nth_rw 2 [← mul_rpow_half h]
          rw [← Matrix.mul_assoc, neg_half h, Matrix.one_mul, half_neg h]
  · rw [← Matrix.mul_assoc, half_neg h, Matrix.one_mul]

/-- `(G Gᴴ)^r = G (Gᴴ G)^{r-1} Gᴴ`. -/
lemma push (hG : IsUnit G) (r : ℝ) : (G * Gᴴ) ^ r = G * (Gᴴ * G) ^ (r - 1) * Gᴴ := by
  obtain ⟨U, hU, h1, -⟩ := polar hG
  have h := pd_sq hG
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hG' : Gᴴ = Uᴴ * (G * Gᴴ) ^ (1 / 2 : ℝ) := by
    nth_rw 1 [← h1]; rw [conjTranspose_mul, herm_rpow h]
  have e : Gᴴ * G = Uᴴ * (G * Gᴴ) * Uᴴᴴ := by
    nth_rw 2 [← h1]; nth_rw 1 [hG']
    rw [conjTranspose_conjTranspose]
    calc _ = Uᴴ * ((G * Gᴴ) ^ (1 / 2 : ℝ) * (G * Gᴴ) ^ (1 / 2 : ℝ)) * U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_rpow_half h]
  rw [e, conj_rpow h (by simpa using hU'), conjTranspose_conjTranspose]
  set K := G * Gᴴ with hK
  calc K ^ r = K ^ (1 / 2 : ℝ) * K ^ (r - 1) * K ^ (1 / 2 : ℝ) := by
        rw [rpow_add' h, rpow_add' h]; congr 1; ring
    _ = K ^ (1 / 2 : ℝ) * (U * Uᴴ) * K ^ (r - 1) * (U * Uᴴ) * K ^ (1 / 2 : ℝ) := by
        rw [hU]; simp
    _ = (K ^ (1 / 2 : ℝ) * U) * (Uᴴ * K ^ (r - 1) * U) * (Uᴴ * K ^ (1 / 2 : ℝ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, ← hG']

/-- The geometric mean may be computed with any `G` with `G Gᴴ = X`. -/
lemma geo_eq (hG : IsUnit G) (hB : B.PosDef) (s : ℝ) :
    geo s (G * Gᴴ) B = G * (G⁻¹ * B * (G⁻¹)ᴴ) ^ s * Gᴴ := by
  obtain ⟨U, hU, h1, h2⟩ := polar hG
  have h := pd_sq hG
  have hd := (Matrix.isUnit_iff_isUnit_det G).1 hG
  have hGi : IsUnit G⁻¹ := by
    rw [Matrix.isUnit_nonsing_inv_iff]; exact hG
  have hN := pd_conj hB hGi
  have hUs : Uᴴ = Gᴴ * (G * Gᴴ) ^ (-(1 / 2) : ℝ) := by
    rw [h2, conjTranspose_mul, herm_rpow h]
  have hgg : Gᴴ⁻¹ * Gᴴ = 1 := by
    rw [← conjTranspose_nonsing_inv, ← conjTranspose_mul, Matrix.mul_nonsing_inv _ hd,
      conjTranspose_one]
  have e : (G * Gᴴ) ^ (-(1 / 2) : ℝ) * B * (G * Gᴴ) ^ (-(1 / 2) : ℝ)
      = U * (G⁻¹ * B * (G⁻¹)ᴴ) * Uᴴ := by
    rw [hUs, h2]
    calc _ = (G * Gᴴ) ^ (-(1 / 2) : ℝ) * (G * G⁻¹) * B * (Gᴴ⁻¹ * Gᴴ) *
          (G * Gᴴ) ^ (-(1 / 2) : ℝ) := by
            rw [Matrix.mul_nonsing_inv _ hd, hgg]; simp
      _ = _ := by rw [conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
  have h1' : Uᴴ * (G * Gᴴ) ^ (1 / 2 : ℝ) = Gᴴ := by
    nth_rw 3 [← h1]; rw [conjTranspose_mul, herm_rpow h]
  rw [geo, e, conj_rpow hN hU]
  calc _ = ((G * Gᴴ) ^ (1 / 2 : ℝ) * U) * (G⁻¹ * B * (G⁻¹)ᴴ) ^ s *
        (Uᴴ * (G * Gᴴ) ^ (1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h1']

/-- Scalars come out of powers. -/
lemma smul_rpow (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (c • A) ^ t = c ^ t • A ^ t := by
  have hpos : ∀ x ∈ spectrum ℝ A, 0 < x := fun x hx => (sp hA).spectrum_pos hx
  have hcont : ContinuousOn (fun x : ℝ => x ^ t) (spectrum ℝ A) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
  calc (c • A) ^ t = (cfc (fun x : ℝ => c * x) A) ^ t := by
        rw [cfc_const_mul_id c A hA.isHermitian.isSelfAdjoint]
    _ = cfc (fun x : ℝ => (c * x) ^ t) A := CFC.cfc_rpow fun x hx => mul_pos hc (hpos x hx)
    _ = cfc (fun x : ℝ => c ^ t * x ^ t) A :=
        cfc_congr fun x hx => Real.mul_rpow hc.le (hpos x hx).le
    _ = c ^ t • cfc (fun x : ℝ => x ^ t) A := cfc_const_mul (c ^ t) (fun x : ℝ => x ^ t) A hcont
    _ = _ := by rw [CFC.rpow_eq_cfc_real (sp hA).nonneg]

lemma one_rpow' (t : ℝ) : (1 : Mat m) ^ t = 1 := CFC.one_rpow

lemma rpow_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : A ≤ B) : A ^ t ≤ B ^ t :=
  CFC.rpow_le_rpow ⟨h0, h1⟩ h

end LPMEAN
