import CRIT.ThmC

/-! Low dimension: when both parts of the question have the answer yes. -/

open IsLocalRing CategoryTheory Abelian

universe u

namespace TRACE216
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
  {W : Type u} [AddCommGroup W] [Module R W]

/-- dimension zero -/
theorem lowDim_zero (hd : ringKrullDim R = (0 : ℕ)) (hCM : IsCM R) (hW : IsCanonical R 0 W) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (0 + 1)) ∧
    ∀ h : ℕ, codimNG R = h → ∀ (T : Type u) [AddCommGroup T] [Module R T], IsTranspose R W T →
      traceIdeal R W = annExt R T R (h + 1) :=
  lowDim hd hCM hW fun p hp => absurd hp (by simp)

/-- generically Gorenstein, dimension at most one -/
theorem lowDim_one (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) (h1 : d ≤ 1)
    (H : ∀ p : PrimeSpectrum R, p.asIdeal.height = 0 → IsGor (Localization.AtPrime p.asIdeal)) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)) ∧
    ∀ h : ℕ, codimNG R = h → ∀ (T : Type u) [AddCommGroup T] [Module R T], IsTranspose R W T →
      traceIdeal R W = annExt R T R (h + 1) :=
  lowDim hd hCM hW fun p hp => H p (Order.lt_one_iff.1 (hp.trans_le (by exact_mod_cast h1)))

/-- Gorenstein in codimension one, dimension at most two -/
theorem lowDim_two (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) (h2 : d ≤ 2)
    (H : ∀ p : PrimeSpectrum R, p.asIdeal.height ≤ 1 → IsGor (Localization.AtPrime p.asIdeal)) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)) ∧
    ∀ h : ℕ, codimNG R = h → ∀ (T : Type u) [AddCommGroup T] [Module R T], IsTranspose R W T →
      traceIdeal R W = annExt R T R (h + 1) :=
  lowDim hd hCM hW fun p hp => H p (by
    obtain ⟨c, hc, -, -⟩ := height_nat hd p.asIdeal
    rw [hc] at hp ⊢
    have : c < d := by exact_mod_cast hp
    exact_mod_cast (by omega : c ≤ 1))

/-- a domain is generically Gorenstein -/
theorem genGor_of_domain [IsDomain R] (p : PrimeSpectrum R) (hp : p.asIdeal.height = 0) :
    IsGor (Localization.AtPrime p.asIdeal) := by
  have hb : p.asIdeal = ⊥ := Ideal.height_eq_zero_iff_eq_bot.1 hp
  have hF : IsField (Localization.AtPrime p.asIdeal) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, eq_bot_iff,
      Ideal.map_le_iff_le_comap]
    intro x hx
    have h0 : x ∈ (⊥ : Ideal R) := hb.le hx
    rw [(Submodule.mem_bot R).1 h0]
    exact Ideal.zero_mem _
  let _ := hF.toField
  refine isGor_of_van (c := 0) fun N _ _ _ => van0_iff.2 ⟨fun a b => ?_⟩
  have : Projective (ModuleCat.of (Localization.AtPrime p.asIdeal) N) :=
    (IsProjective.iff_projective N).1 (Module.Projective.of_free (P := N))
  rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]

/-- a finitely generated module has a transpose, so statements about every transpose are not empty -/
theorem exists_transpose {R : Type u} [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] : ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T),
      IsTranspose R M T := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  refine ⟨_, _, _, Fin m → R, Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance,
    (LinearMap.ker p).subtype ∘ₗ q, p, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x => ⟨fun hx => ?_, ?_⟩, hp, ⟨LinearEquiv.refl _ _⟩⟩
  · obtain ⟨y, hy⟩ := hq ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, rfl⟩
    exact (q y).2
end TRACE216
