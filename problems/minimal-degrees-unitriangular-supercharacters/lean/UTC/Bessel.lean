import UTC.Defs
/-! Irreducible characters are orthonormal for `charInner`; Bessel's inequality. -/
open Matrix Module
open scoped Classical ComplexOrder
namespace UTC
variable {G : Type*} [Group G] [Fintype G]

lemma char_star {r : ℕ} (ρ : Representation ℂ G (Fin r → ℂ)) (h : G) :
    star (ρ.character h) = ρ.character h⁻¹ := by
  let M : G → Matrix (Fin r) (Fin r) ℂ := fun g => LinearMap.toMatrix' (ρ g)
  have hM : ∀ g h, M (g * h) = M g * M h := fun g h => by
    simp only [M, map_mul]; exact LinearMap.toMatrix'_mul _ _
  have hM1 : M 1 = 1 := by simp only [M, map_one]; exact LinearMap.toMatrix'_one
  have ht : ∀ g, (M g).trace = ρ.character g := fun g => by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin r)),
      LinearMap.toMatrix_eq_toMatrix']
  let H : Matrix (Fin r) (Fin r) ℂ := ∑ g, (M g)ᴴ * M g
  have hH : IsUnit H := by
    have : H = 1 + ∑ g ∈ Finset.univ.erase (1 : G), (M g)ᴴ * M g := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun g => (M g)ᴴ * M g)
        (Finset.mem_univ (1 : G))).symm
      simp only [hM1, Matrix.conjTranspose_one, one_mul] at h1
      exact h1
    rw [this]
    exact (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum _ fun g _ =>
      Matrix.posSemidef_conjTranspose_mul_self _)).isUnit
  have hc : (M h⁻¹)ᴴ * H = H * M h := by
    simp only [H, Finset.mul_sum, Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_).symm
    simp only [Equiv.coe_mulRight]
    rw [mul_assoc, ← hM, ← mul_assoc, ← Matrix.conjTranspose_mul, ← hM, mul_inv_cancel_right]
  obtain ⟨U, hU⟩ := hH
  have h2 : M h = (↑U⁻¹ : Matrix (Fin r) (Fin r) ℂ) * ((M h⁻¹)ᴴ * U) := by
    rw [hU, hc, ← hU, Units.inv_mul_cancel_left]
  rw [← ht, ← ht, h2, Matrix.trace_mul_comm, mul_assoc, Units.mul_inv, mul_one,
    Matrix.trace_conjTranspose, star_star]

lemma charInner_irr {χ χ' : G → ℂ} (h : IsIrrChar χ) (h' : IsIrrChar χ') :
    charInner χ χ' = if χ = χ' then 1 else 0 := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  obtain ⟨r, ρ, hρ, rfl⟩ := h
  obtain ⟨r', σ, hσ, rfl⟩ := h'
  have h1 : charInner ρ.character σ.character =
      (Nat.card G : ℂ)⁻¹ * ∑ g, ρ.character g * σ.character g⁻¹ := by
    unfold charInner; simp_rw [char_star]
  split_ifs with he
  · rw [he] at h1 ⊢
    rw [show charInner σ.character σ.character = (Nat.card G : ℂ)⁻¹ *
      ∑ g, σ.character g * σ.character g⁻¹ by unfold charInner; simp_rw [char_star],
      Representation.char_orthonormal, if_pos ⟨Representation.Equiv.refl _⟩]
  · rw [h1, Representation.char_orthonormal, if_neg]
    rintro ⟨e⟩
    exact he (Representation.char_iso e).symm

/-- `χ / √|G|` as a vector -/
noncomputable def vec (χ : G → ℂ) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun g => ((Real.sqrt (Nat.card G) : ℝ) : ℂ)⁻¹ * χ g

lemma inner_vec (χ ξ : G → ℂ) : inner ℂ (vec ξ) (vec χ) = charInner χ ξ := by
  have hs : (((Real.sqrt (Nat.card G) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (Nat.card G) : ℝ) : ℂ)⁻¹ =
      (Nat.card G : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  rw [PiLp.inner_apply, charInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [vec, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
  rw [starRingEnd_apply, ← hs]; ring

lemma bessel (ξ : G → ℂ) (s : Finset (G → ℂ)) (hs : ∀ χ ∈ s, IsIrrChar χ) :
    ∑ χ ∈ s, ‖charInner χ ξ‖ ^ 2 ≤ (charInner ξ ξ).re := by
  have ho : Orthonormal ℂ (fun χ : s => vec (χ : G → ℂ)) := by
    rw [orthonormal_iff_ite]
    intro χ χ'
    rw [inner_vec, charInner_irr (hs _ χ'.2) (hs _ χ.2)]
    simp only [Subtype.ext_iff, eq_comm]
  have := ho.sum_inner_products_le (vec ξ) (s := Finset.univ)
  rw [← inner_vec ξ ξ, ← Finset.sum_coe_sort]
  have h2 : (inner ℂ (vec ξ) (vec ξ)).re = ‖vec ξ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun χ _ => ?_)) this
  rw [← inner_vec, norm_inner_symm]

end UTC
