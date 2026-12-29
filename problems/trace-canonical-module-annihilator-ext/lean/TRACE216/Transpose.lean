import TRACE216.ExtLem

/-! If `x` kills every element of `W` that all maps `W → R` kill, then `x` kills `Ext^1(Tr W, R)`. -/

namespace TRACE216

theorem trans_kill {R W T : Type} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup T]
    [Module R T] (hT : IsTranspose R W T) (x : R)
    (h : ∀ u : W, (∀ f : W →ₗ[R] R, f u = 0) → x • u = 0) : x ∈ annExt R T R 1 := by
  obtain ⟨P₁, P₀, _, _, _, _, φ, π, _, _, _, _, hex, -, ⟨e⟩⟩ := hT
  let S := LinearMap.range (Module.Dual.transpose (R := R) φ)
  have hq : Function.Surjective (e.symm.toLinearMap ∘ₗ S.mkQ) :=
    e.symm.surjective.comp S.mkQ_surjective
  have hx : Function.Exact S.subtype (e.symm.toLinearMap ∘ₗ S.mkQ) := by
    intro l
    simp
  refine kill_one (K := S) (F := Module.Dual R P₁) (i := S.subtype) S.injective_subtype hx hq x
    fun g => ?_
  let L : Module.Dual R (Module.Dual R P₀) :=
    g ∘ₗ (Module.Dual.transpose (R := R) φ).rangeRestrict
  obtain ⟨p, hp⟩ := (Module.evalEquiv R P₀).surjective L
  have hL : ∀ l : Module.Dual R P₀, L l = l p := fun l => by rw [← hp]; rfl
  have h1 : x • π p = 0 := h _ fun f => by
    have h2 := hL (f ∘ₗ π)
    have h3 : (Module.Dual.transpose (R := R) φ).rangeRestrict (f ∘ₗ π) = 0 := by
      refine Subtype.ext (LinearMap.ext fun z => ?_)
      change f (π (φ z)) = 0
      rw [hex.apply_apply_eq_zero, map_zero]
    change g _ = f (π p) at h2
    rw [← h2, h3, map_zero]
  rw [← map_smul] at h1
  obtain ⟨p1, hp1⟩ := (hex _).1 h1
  refine ⟨Module.Dual.eval R P₁ p1, LinearMap.ext ?_⟩
  rintro ⟨_, l, rfl⟩
  have h4 : g ⟨Module.Dual.transpose (R := R) φ l, l, rfl⟩ = l p := hL l
  change l (φ p1) = x * g ⟨Module.Dual.transpose (R := R) φ l, l, rfl⟩
  rw [h4, hp1, map_smul, smul_eq_mul]

end TRACE216
