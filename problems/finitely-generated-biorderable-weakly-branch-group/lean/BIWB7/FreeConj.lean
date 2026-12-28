import BIWB7.Interfaces

/-! In `P * ⟨x⟩` the conjugates `p x p⁻¹` are free and meet `P` trivially. -/
namespace BIWB7

theorem freeConj : FreeConj := by
  intro P _ w p h
  let φ : P →* MulAut (FreeGroup P) :=
    { toFun := fun q => FreeGroup.freeGroupCongr (Equiv.mulLeft q)
      map_one' := by
        apply MulEquiv.toMonoidHom_injective
        apply FreeGroup.ext_hom
        intro a
        simp
      map_mul' := fun q r => by
        apply MulEquiv.toMonoidHom_injective
        apply FreeGroup.ext_hom
        intro a
        simp [mul_assoc] }
  have hφ : ∀ q : P, φ q (FreeGroup.of 1) = FreeGroup.of q := fun q => by
    simp [φ]
  let Φ : Monoid.Coprod P (Multiplicative ℤ) →* FreeGroup P ⋊[φ] P :=
    Monoid.Coprod.lift SemidirectProduct.inr
      (zpowersHom _ (SemidirectProduct.inl (FreeGroup.of 1)))
  have hΦ : Φ.comp (FreeGroup.lift (fun q : P => (Monoid.Coprod.inl q *
        Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
        (Monoid.Coprod.inl q)⁻¹ : Monoid.Coprod P (Multiplicative ℤ))))
      = SemidirectProduct.inl := by
    apply FreeGroup.ext_hom
    intro q
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ← hφ q, SemidirectProduct.inl_aut]
    simp [Φ]
  have h1 := congrArg Φ h
  rw [map_mul, map_one Φ, ← MonoidHom.comp_apply, hΦ] at h1
  have h2 : Φ (Monoid.Coprod.inl p) = SemidirectProduct.inr p := by simp [Φ]
  rw [h2] at h1
  constructor
  · have := congrArg SemidirectProduct.left h1
    simpa using this
  · have := congrArg SemidirectProduct.right h1
    simpa using this

end BIWB7

#print axioms BIWB7.freeConj
