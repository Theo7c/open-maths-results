import GQ65.ExtDer

/-! `Ext¹` of Mathlib computed by derivations. -/

universe v u

namespace GQ65
open CategoryTheory Abelian TensorProduct
open scoped ModuleCat

variable {k : Type v} [Field k] {R : Type u} [Ring R] [Algebra k R]
theorem mk₀_smul_of {X Y : ModuleCat.{u} R} (r : k) (g h : X ⟶ Y)
    (H : ∀ z, h.hom z = algebraMap k R r • g.hom z) : Ext.mk₀ h = r • Ext.mk₀ g := by
  rw [← Ext.mk₀_smul]
  congr 1
  ext z
  exact H z

variable {M N : Type u} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

variable (k R M) in
theorem seq_exact : (mu k R M).shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer mu_surj

instance : Projective (mu k R M).shortComplexKer.X₂ :=
  (IsProjective.iff_projective (R := R) (R ⊗[k] M)).mp inferInstance

/-- `kap δ` as a morphism. -/
noncomputable def kh (δ : Der (rp (R := R) k M) (rp k N)) :
    (mu k R M).shortComplexKer.X₁ ⟶ ModuleCat.of R N :=
  ModuleCat.ofHom (X := LinearMap.ker (mu k R M)) (Y := N) (kap δ)

theorem kh_hom (δ : Der (rp (R := R) k M) (rp k N)) : (kh δ).hom = kap δ := rfl

variable (k R M N) in
/-- The extension class of a derivation. -/
noncomputable def toExt : Der (rp (R := R) k M) (rp k N) →ₗ[k]
    Ext (ModuleCat.of R M) (ModuleCat.of R N) 1 where
  toFun δ := (seq_exact k R M).extClass.comp (Ext.mk₀ (kh δ)) (add_zero 1)
  map_add' x y := by
    have : kh (x + y) = kh x + kh y := by
      ext z
      change TensorProduct.lift (x.1 + y.1) z.1 =
        TensorProduct.lift x.1 z.1 + TensorProduct.lift y.1 z.1
      generalize z.1 = w
      induction w using TensorProduct.inductionOn with
      | tmul r m => simp
      | add a b ha hb => simp only [map_add, ha, hb]; abel
    rw [this, Ext.mk₀_add, Ext.comp_add]
  map_smul' r x := by
    have : Ext.mk₀ (kh (r • x)) = r • Ext.mk₀ (kh x) := by
      refine mk₀_smul_of r (kh x) (kh (r • x)) fun z => ?_
      change TensorProduct.lift (r • x.1) z.1 = algebraMap k R r • TensorProduct.lift x.1 z.1
      rw [algebraMap_smul]
      generalize z.1 = w
      induction w using TensorProduct.inductionOn with
      | tmul r m => simp
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    rw [this, Ext.comp_smul]; rfl

theorem toExt_surj : Function.Surjective (toExt k R M N) := by
  intro x
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (seq_exact k R M) (ModuleCat.of R N) x
    (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨g, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  obtain ⟨δ, hδ⟩ := kap_surj (k := k) (R := R) (M := M) (N := N) g.hom
  refine ⟨δ, ?_⟩
  change (seq_exact k R M).extClass.comp (Ext.mk₀ (kh δ)) (add_zero 1) = x
  rw [show kh δ = g from ModuleCat.hom_ext hδ]
  exact hy

theorem ker_toExt : LinearMap.ker (toExt k R M N) = LinearMap.range (inner k R M N) := by
  ext δ
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ (seq_exact k R M) (ModuleCat.of R N)
      (Ext.mk₀ (kh δ)) (add_zero 1) (LinearMap.mem_ker.mp h)
    obtain ⟨g, rfl⟩ := Ext.homEquiv₀.symm.surjective y
    change (Ext.mk₀ _).comp (Ext.mk₀ g) _ = _ at hy
    rw [Ext.mk₀_comp_mk₀] at hy
    have h2 := Ext.homEquiv₀.symm.injective hy
    obtain ⟨h, hh⟩ := inner_of_extends δ g.hom (congrArg ModuleCat.Hom.hom h2).symm
    exact ⟨h, hh⟩
  · rintro ⟨h, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    change (seq_exact k R M).extClass.comp (Ext.mk₀ (kh _)) (add_zero 1) = 0
    have : kh (inner k R M N h) =
        (mu k R M).shortComplexKer.f ≫ ModuleCat.ofHom (ext0 R h) := by
      exact ModuleCat.hom_ext (kap_inner h)
    rw [this, ← Ext.mk₀_comp_mk₀, ShortComplex.ShortExact.extClass_comp_assoc]

theorem count {D E X : Type*} [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]
    [AddCommGroup X] [Module k X] [FiniteDimensional k D] [FiniteDimensional k E]
    (t : D →ₗ[k] X) (i : E →ₗ[k] D) (ht : Function.Surjective t)
    (h : LinearMap.ker t = LinearMap.range i) :
    Module.finrank k X + Module.finrank k E =
      Module.finrank k D + Module.finrank k (LinearMap.ker i) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t
  have h2 := LinearMap.finrank_range_add_finrank_ker i
  rw [LinearMap.range_eq_top.mpr ht, finrank_top, h] at h1
  omega

theorem count' {F E X : Type*} [AddCommGroup F] [Module k F] (D : Submodule k F)
    [AddCommGroup E] [Module k E]
    [AddCommGroup X] [Module k X] [FiniteDimensional k D] [FiniteDimensional k E]
    (t : D →ₗ[k] X) (i : E →ₗ[k] D) (ht : Function.Surjective t)
    (h : LinearMap.ker t = LinearMap.range i) :
    Module.finrank k X + Module.finrank k E =
      Module.finrank k D + Module.finrank k (LinearMap.ker i) := count t i ht h

variable [FiniteDimensional k R] [FiniteDimensional k M] [FiniteDimensional k N]

theorem ext_finite : FiniteDimensional k (Ext (ModuleCat.of R M) (ModuleCat.of R N) 1) :=
  Module.Finite.of_surjective (toExt k R M N) toExt_surj

variable (k R M N) in
/-- `dim Ext¹(M,N) + dim Hom_k(M,N) = dim Der + dim Hom_R(M,N)`. -/
theorem finrank_ext :
    Module.finrank k (Ext (ModuleCat.of R M) (ModuleCat.of R N) 1) +
      Module.finrank k (M →ₗ[k] N) =
    Module.finrank k (Der (rp (R := R) k M) (rp k N)) +
      Module.finrank k (Intw (rp (R := R) k M) (rp k N)) := by
  rw [← ker_inner]
  exact count' (F := R →ₗ[k] M →ₗ[k] N) (Der (rp (R := R) k M) (rp k N))
    (toExt k R M N) (inner k R M N) toExt_surj ker_toExt

end GQ65
