import GQ65.Main

/-! Checks that the definitions behave as expected on small cases. -/

universe u

namespace GQ65
open CategoryTheory Abelian
open scoped ModuleCat DualNumber

/-- The hypotheses hold for polynomial rings, so the theorem is not vacuous. -/
example (k : Type u) [Field k] (n : ℕ) :
    LocallyFinite (fun i => MvPolynomial.homogeneousSubmodule (Fin n) k i) ∧
    Standard (fun i => MvPolynomial.homogeneousSubmodule (Fin n) k i) ∧
    Nonempty (GradedAlgebra (fun i => MvPolynomial.homogeneousSubmodule (Fin n) k i)) := by
  refine ⟨fun i => ?_, ?_, ⟨MvPolynomial.gradedAlgebra⟩⟩
  · change FiniteDimensional k (MvPolynomial.homogeneousSubmodule (Fin n) k i)
    have hle : MvPolynomial.homogeneousSubmodule (Fin n) k i ≤
        MvPolynomial.restrictTotalDegree (Fin n) k i := fun p hp =>
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (MvPolynomial.IsHomogeneous.totalDegree_le hp)
    exact Submodule.finiteDimensional_of_le hle
  · refine top_le_iff.mp (MvPolynomial.adjoin_range_X.symm.trans_le (Algebra.adjoin_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact Or.inr (MvPolynomial.isHomogeneous_X k i)

/-- Over `R = k` there are no arrows. -/
example (k : Type u) [Field k] (S T : GabrielQuiver k k) : IsEmpty (S ⟶ T) := by
  have : Projective S.rep := (IsProjective.iff_projective (R := k) S.rep).mp
    (Module.Projective.of_free (R := k) (P := S.rep))
  have h : Module.finrank k (Ext S.rep T.rep 1) = 0 := by
    have : Subsingleton (Ext S.rep T.rep 1) := subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective
    exact Module.finrank_zero_of_subsingleton
  change IsEmpty (Fin (Module.finrank k (Ext S.rep T.rep 1)))
  rw [h]; infer_instance

section Dual
variable (k : Type u) [Field k]

/-- The simple module of `k[ε]`. -/
abbrev SD : Type u := Res (TrivSqZeroExt.fstHom k k k : k[ε] →ₐ[k] k) k

theorem rpSD (a : k[ε]) (v : k) : rp (R := k[ε]) k (SD k) a v = a.fst * v := rfl

theorem finrank_der_dual :
    Module.finrank k (Der (rp (R := k[ε]) k (SD k)) (rp k (SD k))) = 1 := by
  let F : Der (rp (R := k[ε]) k (SD k)) (rp k (SD k)) →ₗ[k] k :=
    { toFun := fun δ => δ.1 DualNumber.eps (1 : k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← Module.finrank_self k]
  refine (LinearEquiv.ofBijective F ⟨?_, ?_⟩).finrank_eq
  · rw [injective_iff_map_eq_zero]
    intro δ h
    have h1 := Der.map_one δ.2
    refine Subtype.ext (LinearMap.ext fun a => LinearMap.ext_ring ?_)
    have ha : a = a.fst • (1 : k[ε]) + a.snd • (DualNumber.eps : k[ε]) := by
      ext <;> simp
    have h2 : δ.1 a = a.snd • δ.1 DualNumber.eps := by
      conv_lhs => rw [ha, map_add, map_smul, map_smul, h1, smul_zero, zero_add]
    rw [h2]
    exact smul_eq_zero_of_right a.snd h
  · intro c
    refine ⟨⟨(LinearMap.lsmul k k).comp ((LinearMap.lsmul k k c).comp (TrivSqZeroExt.sndHom k k)),
      fun a b (v : k) => ?_⟩, ?_⟩
    · change c * (a * b).snd * v = a.fst * (c * b.snd * v) + c * a.snd * (b.fst * v)
      simp; ring
    · change c * (DualNumber.eps : k[ε]).snd * 1 = c
      simp

theorem finrank_intw_dual :
    Module.finrank k (Intw (rp (R := k[ε]) k (SD k)) (rp k (SD k))) = 1 := by
  have : Intw (rp (R := k[ε]) k (SD k)) (rp k (SD k)) = ⊤ := by
    rw [eq_top_iff]
    intro h _ a v
    exact (h.map_smul a.fst v).symm
  rw [this, finrank_top]
  exact (Module.finrank_linearMap k k k k).trans (by simp)

/-- Over `k[ε]` (that is `k[x]/(x²)`) the simple module has exactly one loop. -/
example : Module.finrank k (Ext (ModuleCat.of k[ε] (SD k)) (ModuleCat.of k[ε] (SD k)) 1) = 1 := by
  have : FiniteDimensional k k[ε] := inferInstanceAs (FiniteDimensional k (k × k))
  have : FiniteDimensional k (SD k) := inferInstanceAs (FiniteDimensional k k)
  have h := finrank_ext k k[ε] (SD k) (SD k)
  have h2 : Module.finrank k (SD k →ₗ[k] SD k) = 1 :=
    (Module.finrank_linearMap k k k k).trans (by simp)
  rw [finrank_der_dual, finrank_intw_dual, h2] at h
  omega

end Dual
end GQ65
