import IDFD.Loc

/-! The height argument: if `a(0), b(0)` generate a proper ideal of `ℚ[s]`, then some `uᵢ` has no
power in `(a, b)W`. -/

namespace IDFD
open MvPolynomial

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]

theorem not_all_pow_mem {a b : W L} {α β : MvPolynomial ℕ ℚ} (ha : ph a = qq α)
    (hb : ph b = qq β) (hne : Ideal.span {α, β} ≠ ⊤)
    (h : ∀ i, ∃ (k : ℕ) (f g : W L), io (X i) ^ k = f * a + g * b) : False := by
  obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field (MvPolynomial ℕ ℚ ⧸ n) := Ideal.Quotient.field n
  let κ := AlgebraicClosure (MvPolynomial ℕ ℚ ⧸ n)
  let q : MvPolynomial ℕ ℚ →+* κ := (algebraMap (MvPolynomial ℕ ℚ ⧸ n) κ).comp
    (Ideal.Quotient.mk n)
  let _ : Algebra ℚ κ := (q.comp C).toAlgebra
  let j : L →ₐ[ℚ] κ := IsAlgClosed.lift
  let θ : P L →+* κ := eval₂Hom (j : L →+* κ) fun k => q (X k)
  have hθ : ∀ p, θ (qq p) = q p := by
    intro p
    have : θ.comp qq = q := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, qq, map_C, θ, coe_eval₂Hom, eval₂_C]
        exact j.commutes x
      · intro k; simp [qq, θ]
    exact RingHom.congr_fun this p
  have hα : θ (ph a) = 0 := by
    rw [ha, hθ]
    have : Ideal.Quotient.mk n α = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span (by simp)))
    simp [q, this]
  have hβ : θ (ph b) = 0 := by
    rw [hb, hθ]
    have : Ideal.Quotient.mk n β = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span (by simp)))
    simp [q, this]
  have num : ∀ w : W L, ∃ (g τ : E L), constantCoeff τ = 1 ∧ w * io τ = io g := fun w => by
    obtain ⟨⟨g, τ⟩, h⟩ := IsLocalization.surj (T L) w
    exact ⟨g, τ, mem_T.1 τ.2, h⟩
  obtain ⟨a', σ, hσ, hae⟩ := num a
  obtain ⟨b', τ, hτ, hbe⟩ := num b
  have ha' : constantCoeff a' = ph a := by
    have := congrArg ph hae; rw [map_mul, ph_io, ph_io, hσ, mul_one] at this; exact this.symm
  have hb' : constantCoeff b' = ph b := by
    have := congrArg ph hbe; rw [map_mul, ph_io, ph_io, hτ, mul_one] at this; exact this.symm
  refine krull_three (map θ a') (map θ b') (by rw [constantCoeff_map', ha', hα])
    (by rw [constantCoeff_map', hb', hβ]) fun i => ?_
  obtain ⟨k, f, g, hk⟩ := h i
  obtain ⟨f', σ', hσ', hf⟩ := num f
  obtain ⟨g', τ', hτ', hg⟩ := num g
  refine ⟨k, map θ (σ * τ * σ' * τ'), map θ (f' * τ * τ'), map θ (g' * σ * σ'), ?_, ?_⟩
  · rw [constantCoeff_map']; simp [hσ, hτ, hσ', hτ']
  · have : X i ^ k * (σ * τ * σ' * τ') = f' * τ * τ' * a' + g' * σ * σ' * b' := by
      apply io_injective
      simp only [map_mul, map_add, map_pow]
      rw [hk, ← hae, ← hbe, ← hf, ← hg]; ring
    have := congrArg (map θ) this
    simpa only [map_mul, map_add, map_pow, map_X] using this

end IDFD
