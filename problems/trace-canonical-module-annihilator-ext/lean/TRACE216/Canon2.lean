import TRACE216.Canon

/-! `Om D R` is a canonical module of `R`, with `d = 1`. -/

open CategoryTheory Abelian IsLocalRing

set_option linter.unusedSectionVars false

namespace TRACE216

section
variable {D R : Type} [CommRing D] [CommRing R] [Algebra D R]

noncomputable instance : Module D (Om D R) := inferInstanceAs (Module D (R →ₗ[D] D))
@[simp] lemma Om.dsmul_apply (d : D) (a : Om D R) (r : R) : (d • a) r = d * a r := rfl
instance : IsScalarTower D R (Om D R) := ⟨fun d r a => by
  ext s; simp [Algebra.smul_mul_assoc]⟩

variable [IsDomain D] [IsDiscreteValuationRing D]
  [Module.Finite D R] [Module.IsTorsionFree D R] (ε : R →ₐ[D] D) {t : D}
  (ht : Irreducible t) [IsLocalRing R]
include ε ht

lemma om_finite : Module.Finite R (Om D R) := by
  have : Module.Finite D (Om D R) := inferInstanceAs (Module.Finite D (R →ₗ[D] D))
  exact Module.Finite.of_restrictScalars_finite D R _

lemma canonical : IsCanonical R 1 (Om D R) := by
  have hN : IsNoetherianRing R := IsNoetherianRing.of_finite D R
  have hi := (maximalIdeal R).injective_subtype
  have hq : Function.Surjective (Algebra.linearMap R (ResidueField R)) := residue_surjective
  have hex : Function.Exact (maximalIdeal R).subtype (Algebra.linearMap R (ResidueField R)) := by
    intro r
    rw [Algebra.linearMap_apply, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    simp
  refine ⟨om_finite ε ht, ⟨?_⟩, ?_⟩
  · have hk : LinearMap.ker (cl (Y := Om D R) hi hex hq) = LinearMap.ker (phi ε ht) := by
      ext f
      rw [LinearMap.mem_ker, LinearMap.mem_ker, cl_eq_zero, phi_ker]
    exact ((cl (Y := Om D R) hi hex hq).quotKerEquivOfSurjective (cl_surj hi hex hq)).symm ≪≫ₗ
      (Submodule.quotEquivOfEq _ _ hk) ≪≫ₗ
      ((phi ε ht).quotKerEquivOfSurjective (phi_surj ε ht))
  · intro i h
    match i, h with
    | 0, _ =>
      refine ⟨fun a b => ?_⟩
      have key : ∀ e : ExtM R (ResidueField R) (Om D R) 0, e = 0 := by
        intro e
        obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
        rw [Ext.mk₀_eq_zero_iff]
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : ResidueField R) => ?_)
        change (f.hom x : Om D R) = 0
        refine Om.ext fun r => mul_left_cancel₀ ht.ne_zero ?_
        have h1 : algebraMap D R t • x = 0 := by
          have h0 : residue R (algebraMap D R t) = 0 :=
            (residue_eq_zero_iff _).2 (tm (R := R) ε ht).2
          rw [Algebra.smul_def, ResidueField.algebraMap_eq, h0, zero_mul]
        have h2 : algebraMap D R t • f.hom x = 0 := by rw [← map_smul, h1, map_zero]
        have h3 := DFunLike.congr_fun h2 r
        rw [Om.smul_apply, ← Algebra.smul_def, map_smul] at h3
        simpa using h3
      rw [key a, key b]
    | 1, h => exact absurd rfl h
    | j + 2, _ =>
      rw [sub_of_one]
      exact kill_succ hi hex hq 1 _ (sub_of_one.1 (ext_om_zero j (maximalIdeal R)))

end
end TRACE216
