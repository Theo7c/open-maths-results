import CSUBDIR.Basic

/-! A finitely generated abelian group of rank `r` maps onto `ℤ^r` with finite fibres. -/
namespace CSUBDIR
universe u

theorem exists_theta (G : Type u) [CommGroup G] [Group.FG G] :
    ∃ θ : G →* Multiplicative (Fin (Module.finrank ℤ (Additive G)) → ℤ),
      Function.Surjective θ ∧ ∀ d, {g | θ g = d}.Finite := by
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.2 inferInstance
  let T := Submodule.torsion ℤ (Additive G)
  have hr : Module.finrank ℤ (Additive G ⧸ T) = Module.finrank ℤ (Additive G) :=
    finrank_quotient_eq_of_le_torsion le_rfl
  let E : (Additive G ⧸ T) ≃ₗ[ℤ] (Fin (Module.finrank ℤ (Additive G)) → ℤ) :=
    (Module.finBasisOfFinrankEq ℤ (Additive G ⧸ T) hr).equivFun
  let q : Additive G →+ (Fin (Module.finrank ℤ (Additive G)) → ℤ) :=
    (E.toLinearMap.comp T.mkQ).toAddMonoidHom
  have hq : Function.Surjective q := E.surjective.comp T.mkQ_surjective
  have hT : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion)
  have hker : ∀ g : Additive G, q g = 0 → g ∈ T := by
    intro g hg
    have : T.mkQ g = 0 := E.injective (by rw [map_zero]; exact hg)
    simpa using this
  let θ : G →* Multiplicative (Fin (Module.finrank ℤ (Additive G)) → ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd (q (Additive.ofMul g))
      map_one' := congrArg Multiplicative.ofAdd q.map_zero
      map_mul' := fun a b => congrArg Multiplicative.ofAdd
        (q.map_add (Additive.ofMul a) (Additive.ofMul b)) }
  refine ⟨θ, fun d => ?_, fun d => ?_⟩
  · obtain ⟨g, hg⟩ := hq d.toAdd
    exact ⟨g.toMul, congrArg Multiplicative.ofAdd hg⟩
  · by_cases hne : ∃ g₀, θ g₀ = d
    · obtain ⟨g₀, hg₀⟩ := hne
      have hTf : (T : Set (Additive G)).Finite := Set.toFinite _
      refine (hTf.image fun t => t.toMul * g₀).subset ?_
      intro g hg
      refine ⟨Additive.ofMul (g * g₀⁻¹), hker _ ?_, by simp⟩
      have : θ (g * g₀⁻¹) = 1 := by
        rw [map_mul, map_inv, hg₀, show θ g = d from hg, mul_inv_cancel]
      exact this
    · refine Set.finite_empty.subset fun g hg => hne ⟨g, hg⟩

end CSUBDIR
