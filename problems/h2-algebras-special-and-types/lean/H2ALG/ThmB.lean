import H2ALG.ThmA
import H2ALG.BilSpecial
import H2ALG.Lemma3
import H2ALG.ExampleProps

/-! # Theorem B -/

namespace H2ALG
universe u v w
open Herm
variable {F : Type u} [Field F] [NeZero (2 : F)]

namespace JP
/-- `π : JP → D ≅ E`. -/
noncomputable def gam : JP F →ₗ[F] E F :=
  (LinearEquiv.ofInjective (del F) del_injective).symm.toLinearMap ∘ₗ
    (mapPi ∘ₗ inc).codRestrict (LinearMap.range (del F)) fun x => x.2

theorem del_gam (x : JP F) : del F (gam x) = mapPi (inc x) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (del F) del_injective).apply_symm_apply
    ((mapPi ∘ₗ inc).codRestrict (LinearMap.range (del F)) (fun x => x.2) x))

theorem gam_mul (x y : JP F) : gam (x * y) = gam x * gam y := by
  apply del_injective
  rw [del_mul, del_gam, del_gam, del_gam, inc_mul, mapPi_mul]

theorem gam_surjective : Function.Surjective (gam (F := F)) := by
  intro y
  let b' : R F := ∑ i, tl y.2 i • FreeAlgebra.ι F i
  have hb1 : (σR F).toFun b' = -b' := by
    simp only [b', map_sum, map_smul, σR_ι, smul_neg, Finset.sum_neg_distrib]
  have hb2 : piR F b' = CliffordAlgebra.ι (Q4 F) (tl y.2) := by
    have : tl y.2 = ∑ i, tl y.2 i • (Pi.single i 1 : Fin 4 → F) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this]
    simp only [b', map_sum, map_smul, piR_ι, vv]
  have e1 : piR F (algebraMap F (R F) (y.2 1) + b')
      = algebraMap F (Cl F) (y.2 1) + CliffordAlgebra.ι (Q4 F) (tl y.2) := by
    rw [map_add, hb2, AlgHom.commutes]
  have e2 : piR F ((σR F).toFun (algebraMap F (R F) (y.2 1) + b'))
      = algebraMap F (Cl F) (y.2 1) - CliffordAlgebra.ι (Q4 F) (tl y.2) := by
    rw [map_add, hb1, σR_algebraMap, map_add, map_neg, hb2, AlgHom.commutes, ← sub_eq_add_neg]
  let X : Herm (σR F) := mk (σR F) (algebraMap F _ (y.1 - y.2 0)) (algebraMap F _ (y.1 + y.2 0))
    (algebraMap F _ (y.2 1) + b') (σR_algebraMap F _) (σR_algebraMap F _)
  have hX : del F y = mapPi X := by
    refine (del_apply _).trans ?_
    ext i j
    rw [mapPi_apply]
    fin_cases i <;> fin_cases j
    · exact ((piR F).commutes _).symm
    · exact e1.symm
    · exact e2.symm
    · exact ((piR F).commutes _).symm
  let x : JP F := ⟨X, y, hX⟩
  exact ⟨x, del_injective ((del_gam x).trans hX.symm)⟩

/-- The example is not isomorphic to any `H_2(A,*)`. -/
theorem not_hermitian : ¬ IsHermitianType.{u, u, w} F (JP F) := by
  rintro ⟨A, _, _, σ, φ, hφ⟩
  refine lemma3 (σ := σ) (dotForm_symm F 6) (dotForm_nondeg F 6)
    (by rw [rank_fin_fun]; norm_num) (gam ∘ₗ φ.symm.toLinearMap) ?_
    (gam_surjective.comp φ.symm.surjective)
  intro x y
  have : φ.symm (x * y) = φ.symm x * φ.symm y := by
    apply φ.injective; rw [hφ]; simp
  change gam (φ.symm (x * y)) = gam (φ.symm x) * gam (φ.symm y)
  rw [this, gam_mul]
end JP

theorem theoremB (F : Type u) [Field F] [NeZero (2 : F)] : TheoremB.{u, w} F :=
  ⟨⟨JA F, inferInstance, inferInstance, JA.isH2, JA.finrank, JA.not_special,
      fun h => JA.not_special.{u, w} (special_of_hermitianType h),
      fun h => JA.not_special.{u, w} (special_of_bilinearFormType h)⟩,
    ⟨JP F, inferInstance, inferInstance, JP.isH2, JP.isSpecial, JP.isPrime,
      JP.not_hermitian, JP.not_bilinear⟩⟩

end H2ALG
