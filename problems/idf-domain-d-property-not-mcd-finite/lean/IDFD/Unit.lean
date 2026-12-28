import IDFD.Prime

/-! Lemma 1(i),(ii) for any subalgebra `R` of `W` containing all variables and all `ℓ uᵢ`, whose
elements are rational at `u = 0`. -/

namespace IDFD
open MvPolynomial

variable {L : Type} [Field L] [Algebra ℚ L]

omit [Algebra ℚ L] in
lemma rh_id (w : W L) : rh ((AlgHom.id L (P L) : P L →ₐ[L] P L) : P L →+* P L) w = w := by
  have : rh ((AlgHom.id L (P L) : P L →ₐ[L] P L) : P L →+* P L) = RingHom.id (W L) := by
    refine hom_ext (A := W L) fun f => ?_
    rw [rh_io]
    exact congrArg _ (MvPolynomial.map_id f)
  rw [this]; rfl

/-- First-order part in the direction `uⱼ`. -/
noncomputable def dl (j : Fin 3) : W L →+* DualNumber (P L) :=
  ext (eval₂Hom (algebraMap (P L) (DualNumber (P L)))
    (fun i => if i = j then DualNumber.eps else 0)) (by
    intro f hf
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : ((TrivSqZeroExt.fstHom (P L) (P L) (P L) : DualNumber (P L) →+* P L)).comp
        (eval₂Hom (algebraMap (P L) (DualNumber (P L)))
          (fun i : Fin 3 => if i = j then DualNumber.eps else 0)) = constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; by_cases h : i = j <;> simp [h]
    have h2 := RingHom.congr_fun this f
    rw [hf] at h2
    change IsUnit (((TrivSqZeroExt.fstHom (P L) (P L) (P L) : DualNumber (P L) →+* P L)).comp _ f)
    rw [h2]; exact isUnit_one)

omit [Algebra ℚ L] in
lemma dl_fst (j : Fin 3) (w : W L) : (dl j w).fst = ph w := by
  have : ((TrivSqZeroExt.fstHom (P L) (P L) (P L) : DualNumber (P L) →+* P L)).comp (dl j)
      = ph := by
    refine hom_ext fun f => ?_
    rw [RingHom.comp_apply, dl, ext_io, ph_io, ← RingHom.comp_apply]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; by_cases h : i = j <;> simp [h]
  exact RingHom.congr_fun this w

omit [Algebra ℚ L] in
lemma dl_lu (j i : Fin 3) (t : L) : (dl j (lu t i)).snd = if i = j then C t else 0 := by
  rw [lu, dl, ext_io]
  by_cases h : i = j
  · simp [h]; rfl
  · simp [h]

omit [Algebra ℚ L] in
lemma ph_lu (i : Fin 3) (t : L) : ph (lu t i) = 0 := by rw [lu, ph_io]; simp

omit [Algebra ℚ L] in
lemma isUnit_ph {y : W L} {z : Fin 3 → W L} {t : L} (ht : t ≠ 0) (h : ∀ i, y * z i = lu t i) :
    IsUnit (ph y) := by
  have h1 : ∀ i, ph y * ph (z i) = 0 := fun i => by rw [← map_mul, h, ph_lu]
  have h2 : ∀ i j, ph y * (dl j (z i)).snd + ph (z i) * (dl j y).snd = if i = j then C t else 0 := by
    intro i j
    rw [← dl_lu, ← h, map_mul, TrivSqZeroExt.snd_mul, dl_fst, dl_fst]
    simp [mul_comm]
  have hC : (C t : P L) ≠ 0 := by rwa [Ne, C_eq_zero]
  by_cases h0 : ph y = 0
  · exfalso
    have a00 := h2 0 0
    have a01 := h2 0 1
    have a11 := h2 1 1
    simp only [h0, zero_mul, zero_add, ite_true] at a00 a11
    simp only [h0, zero_mul, zero_add] at a01
    rw [if_neg (by decide)] at a01
    rcases mul_eq_zero.1 a01 with h3 | h3
    · rw [h3, zero_mul] at a00; exact hC a00.symm
    · rw [h3, mul_zero] at a11; exact hC a11.symm
  · have h3 : ph (z 0) = 0 := (mul_eq_zero.1 (h1 0)).resolve_left h0
    have a00 := h2 0 0
    rw [h3, zero_mul, add_zero, if_pos rfl] at a00
    exact isUnit_of_mul_isUnit_left (a00 ▸ (isUnit_iff_ne_zero.2 ht).map C)

lemma ph_rat (r : ℚ) : ph (algebraMap ℚ (W L) r) = qq (C r) := by
  have : (ph (L := L)).comp (algebraMap ℚ (W L)) = qq.comp C := RingHom.ext_rat _ _
  exact RingHom.congr_fun this r

variable {R : Subalgebra ℚ (W L)} (hu : ∀ l i, lu l i ∈ R) (hs : ∀ k, sv k ∈ R)
  (hrat : ∀ w ∈ R, ∃ p, ph w = qq p)
include hrat

include hu hs in
/-- Lemma 1(i): common divisors of the `t uᵢ` are units. -/
theorem unit_of_dvd {y : W L} (hy : y ∈ R) {z : Fin 3 → W L} (hz : ∀ i, z i ∈ R) {t : L}
    (ht : t ≠ 0) (h : ∀ i, y * z i = lu t i) : ∃ v ∈ R, y * v = 1 := by
  have hU := isUnit_ph ht h
  obtain ⟨p, hp⟩ := hrat y hy
  obtain ⟨c, hc, hcy⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hU
  have hpr : p = C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · have h1 : (qq (L := L) p).coeff m = 0 := by
        rw [← hp, hcy, coeff_C, if_neg (Ne.symm hm)]
      rw [qq, coeff_map] at h1
      rw [coeff_C, if_neg (Ne.symm hm)]
      exact (map_eq_zero _).1 h1
  set r := p.coeff 0 with hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [hp, hpr, h0, C_0, map_zero] at hU
    exact not_isUnit_zero hU
  set ρ := algebraMap ℚ (W L) r with hρ
  have hρR : ρ ∈ R := R.algebraMap_mem r
  have hm0 : ph (y - ρ) = 0 := by rw [map_sub, ph_rat, hp, ← hpr, sub_self]
  obtain ⟨c, hc1, hc2⟩ := sq_mem (r := AlgHom.id L (P L)) hu hs ht (R.sub_mem hy hρR) hm0
    (rh_id _)
  set κ := algebraMap ℚ (W L) r⁻¹ with hκ
  have hκρ : κ * ρ = 1 := by rw [hκ, hρ, ← map_mul, inv_mul_cancel₀ hr0, map_one]
  have hκR : κ ∈ R := R.algebraMap_mem _
  have hsum : ∑ i, lu t i * c i = y * ∑ i, z i * c i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← h i, mul_assoc]
  rw [hsum] at hc2
  refine ⟨(ρ + ρ - y + ∑ i, z i * c i) * (κ * κ), mul_mem (add_mem (R.sub_mem (add_mem hρR hρR) hy)
    (sum_mem fun i _ => mul_mem (hz i) (hc1 i))) (mul_mem hκR hκR), ?_⟩
  linear_combination (-(κ * κ)) * hc2 + (κ * ρ + 1) * hκρ

/-- Lemma 1(ii): `t⁻¹ u₁` and `t'⁻¹ u₁` are associates only if `t / t'` is rational. -/
theorem ratio_rat {t t' : L} (ht : t ≠ 0) (ht' : t' ≠ 0) {v : W L} (hv : v ∈ R)
    (h : lu t⁻¹ 0 = lu t'⁻¹ 0 * v) : ∃ r : ℚ, t' = algebraMap ℚ L r * t := by
  obtain ⟨p, hp⟩ := hrat v hv
  have hX : (io (X 0) : W L) ≠ 0 := by
    rw [← map_zero (io (L := L))]
    exact fun h0 => X_ne_zero (0 : Fin 3) (io_injective h0)
  have h1 : (io (C (C t⁻¹)) : W L) = io (C (C t'⁻¹)) * v := by
    apply mul_right_cancel₀ hX
    simp only [lu, map_mul] at h
    linear_combination h
  have h2 := congrArg (fun w => constantCoeff (ph w)) h1
  simp only [map_mul, ph_io, constantCoeff_C, hp, qq] at h2
  refine ⟨constantCoeff p, ?_⟩
  field_simp at h2
  rw [h2, constantCoeff_map]; ring

end IDFD
