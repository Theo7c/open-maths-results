import Mathlib

/-! An idempotent that acts as the identity on one simple module and as zero on all others. -/

namespace GQ65

universe w

section
variable {R : Type*} [Ring R]

theorem hom_zero_or_iso {S T : Type*} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [IsSimpleModule R S] [IsSimpleModule R T] (f : S →ₗ[R] T) : f = 0 ∨ Nonempty (S ≃ₗ[R] T) :=
  f.bijective_or_eq_zero.symm.imp_right fun h => ⟨.ofBijective f h⟩

theorem jac_smul {U : Type*} [AddCommGroup U] [Module R U] [IsSimpleModule R U]
    {r : R} (hr : r ∈ Ring.jacobson R) (u : U) : r • u = 0 :=
  Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R U hr) u

/-- The action map `R / J → U`, `r ↦ r u`. -/
noncomputable def act {U : Type*} [AddCommGroup U] [Module R U] [IsSimpleModule R U] (u : U) :
    (R ⧸ Ring.jacobson R) →ₗ[R] U :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton R U u) fun r hr => by
    simpa using jac_smul hr u

theorem act_mk {U : Type*} [AddCommGroup U] [Module R U] [IsSimpleModule R U] (u : U) (r : R) :
    act u (Submodule.Quotient.mk r) = r • u := by
  unfold act
  erw [Submodule.liftQ_apply]
  rfl

theorem act_eq_one [IsSemisimpleModule R (R ⧸ Ring.jacobson R)]
    {V : Type*} [AddCommGroup V] [Module R V] [IsSimpleModule R V]
    {K' : Submodule R (R ⧸ Ring.jacobson R)}
    (hK : IsCompl (isotypicComponent R (R ⧸ Ring.jacobson R) V) K') {r : R}
    {c' : R ⧸ Ring.jacobson R} (hc' : c' ∈ K')
    (hcc : (Submodule.Quotient.mk r : R ⧸ Ring.jacobson R) + c' = Submodule.Quotient.mk 1)
    (v : V) : r • v = v := by
  have h0 : K' ≤ LinearMap.ker (act (R := R) v) := by
    rw [← IsSemisimpleModule.sSup_simples_le K']
    refine sSup_le fun m ⟨hm, hle⟩ => ?_
    rcases hom_zero_or_iso ((act (R := R) v).comp m.subtype) with h | h
    · intro x hx
      exact LinearMap.congr_fun h ⟨x, hx⟩
    · exfalso
      have : m ≤ isotypicComponent R (R ⧸ Ring.jacobson R) V := le_sSup h
      have h2 : m ≤ ⊥ := hK.inf_eq_bot ▸ le_inf this hle
      exact (isSimpleModule_iff_isAtom.mp hm).1 (le_bot_iff.mp h2)
  have := congrArg (act (R := R) v) hcc
  rw [map_add, LinearMap.mem_ker.mp (h0 hc'), act_mk, act_mk] at this
  simpa using this

theorem act_eq_zero {V : Type*} [AddCommGroup V] [Module R V] [IsSimpleModule R V] {r : R}
    (hr : (Submodule.Quotient.mk r : R ⧸ Ring.jacobson R) ∈
      isotypicComponent R (R ⧸ Ring.jacobson R) V)
    {U : Type*} [AddCommGroup U] [Module R U] [IsSimpleModule R U]
    (hne : ¬ Nonempty (U ≃ₗ[R] V)) (u : U) : r • u = 0 := by
  have h0 : isotypicComponent R (R ⧸ Ring.jacobson R) V ≤ LinearMap.ker (act (R := R) u) := by
    refine sSup_le fun m ⟨e⟩ => ?_
    have : IsSimpleModule R m := IsSimpleModule.congr e
    rcases hom_zero_or_iso ((act (R := R) u).comp m.subtype) with h | h
    · intro x hx
      exact LinearMap.congr_fun h ⟨x, hx⟩
    · obtain ⟨h⟩ := h
      exact (hne ⟨h.symm.trans e⟩).elim
  rw [← act_mk (R := R) u r]
  exact h0 hr

theorem exists_idem [IsArtinianRing R] (V : Type*) [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] :
    ∃ f : R, IsIdempotentElem f ∧ (∀ v : V, f • v = v) ∧
      ∀ (U : Type w) [AddCommGroup U] [Module R U] [IsSimpleModule R U],
        ¬ Nonempty (U ≃ₗ[R] V) → ∀ u : U, f • u = 0 := by
  have hss : IsSemisimpleModule R (R ⧸ Ring.jacobson R) := by
    rw [IsArtinian.isSemisimpleModule_iff_jacobson]
    exact Module.jacobson_quotient_jacobson R R
  obtain ⟨K', hK⟩ := exists_isCompl (isotypicComponent R (R ⧸ Ring.jacobson R) V)
  have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ Ring.jacobson R) ∈
      isotypicComponent R (R ⧸ Ring.jacobson R) V ⊔ K' := by
    rw [hK.sup_eq_top]; trivial
  obtain ⟨c, hc, c', hc', hcc⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hrJ : r * r - r ∈ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m hm
    have hm' : Ideal.IsMaximal m := hm
    have : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm')
    have key : ∀ x : R ⧸ m, (r * r - r) • x = 0 := by
      intro x
      rw [sub_smul, mul_smul]
      by_cases hi : Nonempty ((R ⧸ m) ≃ₗ[R] V)
      · obtain ⟨e⟩ := hi
        have h2 : ∀ x : R ⧸ m, r • x = x := fun x => e.injective (by
          rw [map_smul, act_eq_one hK hc' hcc])
        rw [h2, h2, sub_self]
      · rw [act_eq_zero hc hi x, smul_zero, sub_zero]
    have := key (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    simpa using this
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  obtain ⟨f, hf, hfr⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (Ring.jacobson R))
    (fun x hx => ⟨n, by
      have := Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) n
      rw [hn] at this
      exact this⟩)
    (Ideal.Quotient.mk _ r) ⟨r, rfl⟩ (by
      rw [IsIdempotentElem, ← map_mul]
      exact Ideal.Quotient.eq.mpr hrJ)
  have hd : f - r ∈ Ring.jacobson R := Ideal.Quotient.eq.mp hfr
  refine ⟨f, hf, fun v => ?_, fun U _ _ _ hne u => ?_⟩
  · have := jac_smul hd v
    rw [sub_smul, sub_eq_zero] at this
    rw [this, act_eq_one hK hc' hcc]
  · have := jac_smul hd u
    rw [sub_smul, sub_eq_zero] at this
    rw [this, act_eq_zero hc hne]

/-- A module of the same dimension as the simple `V`, on which the idempotent of `V` acts as the
identity, is isomorphic to `V`. -/
theorem iso_of_idem {k : Type*} [Field k] [Algebra k R]
    {V : Type*} [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
    [IsSimpleModule R V]
    {M : Type w} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [FiniteDimensional k M]
    (hdim : Module.finrank k M = Module.finrank k V) [Nontrivial M] {f : R}
    (hf : ∀ (U : Type w) [AddCommGroup U] [Module R U] [IsSimpleModule R U],
        ¬ Nonempty (U ≃ₗ[R] V) → ∀ u : U, f • u = 0)
    (h1 : ∀ m : M, f • m = m) : Nonempty (M ≃ₗ[R] V) := by
  have : IsArtinian R M := isArtinian_of_tower k inferInstance
  obtain ⟨U, hU⟩ := IsAtomic.exists_atom (Submodule R M)
  have hs : IsSimpleModule R U := isSimpleModule_iff_isAtom.mpr hU
  have hi : Nonempty (U ≃ₗ[R] V) := by
    by_contra h
    have := IsSimpleModule.nontrivial R U
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    exact hu ((Subtype.ext (h1 u.1)).symm.trans (hf U h u))
  obtain ⟨e⟩ := hi
  have hd : Module.finrank k (U.restrictScalars k) = Module.finrank k M := by
    rw [hdim]
    exact (e.restrictScalars k).finrank_eq
  have htop := Submodule.eq_top_of_finrank_eq hd
  have : U = ⊤ := by
    ext x
    have : x ∈ U.restrictScalars k := by rw [htop]; trivial
    exact ⟨fun _ => trivial, fun _ => this⟩
  subst this
  exact ⟨Submodule.topEquiv.symm.trans e⟩

end
end GQ65
