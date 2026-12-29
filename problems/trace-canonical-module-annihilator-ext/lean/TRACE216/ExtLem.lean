import TRACE216.Defs

/-! Dimension shifting for `Ext` of modules, in the elementwise form used below. -/

open CategoryTheory Abelian

universe u

namespace TRACE216

section
variable {R : Type u} [CommRing R]
variable {K F N Y : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]
variable (i : K →ₗ[R] F) (q : F →ₗ[R] N)

/-- the short complex -/
abbrev sc (hex : Function.Exact i q) : ShortComplex (ModuleCat.{u} R) :=
  ModuleCat.shortComplexOfCompEqZero i q hex.linearMap_comp_eq_zero

variable {i q}

lemma sc_exact (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) : (sc i q hex).ShortExact :=
  ModuleCat.shortComplex_shortExact _ hex hi hq

/-- dimension shift: every class comes from the kernel -/
lemma shift [Module.Projective R F] (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (n : ℕ) (e : ExtM R N Y (n + 1)) :
    ∃ e' : ExtM R K Y n, (sc_exact hi hex hq).extClass.comp e' (add_comm 1 n) = e := by
  have : Projective (ModuleCat.of R F) := (IsProjective.iff_projective F).mp inferInstance
  exact Ext.contravariant_sequence_exact₃ (sc_exact hi hex hq) (ModuleCat.of R Y) e
    (Ext.eq_zero_of_projective _) (add_comm 1 n)

/-- classes of maps that extend vanish -/
lemma class_ext (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (g : K →ₗ[R] Y) (H : F →ₗ[R] Y) (h : H ∘ₗ i = g) :
    (sc_exact hi hex hq).extClass.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) = 0 := by
  have : ModuleCat.ofHom g = (sc i q hex).f ≫ ModuleCat.ofHom H := by
    rw [← h]; rfl
  rw [this, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
  rw [ShortComplex.ShortExact.extClass_comp, Ext.zero_comp]

/-- and conversely -/
lemma ext_of_class (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (g : K →ₗ[R] Y)
    (h : (sc_exact hi hex hq).extClass.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) = 0) :
    ∃ H : F →ₗ[R] Y, H ∘ₗ i = g := by
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (sc_exact hi hex hq) (ModuleCat.of R Y) _ _ h
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀] at hx
  have := (Ext.mk₀_bijective _ _).1 hx
  exact ⟨f.hom, congrArg ModuleCat.Hom.hom this⟩

/-- `g ↦` its class in `Ext^1`, as a linear map -/
noncomputable def cl (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) : (K →ₗ[R] Y) →ₗ[R] ExtM R N Y 1 where
  toFun g := (sc_exact hi hex hq).extClass.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1)
  map_add' a b := by rw [ModuleCat.ofHom_add, Ext.mk₀_add, Ext.comp_add]
  map_smul' r a := by
    rw [show ModuleCat.ofHom (r • a) = r • ModuleCat.ofHom a from rfl, Ext.mk₀_smul, Ext.comp_smul]
    rfl

lemma cl_surj [Module.Projective R F] (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) : Function.Surjective (cl (Y := Y) hi hex hq) := by
  intro e
  obtain ⟨e', he⟩ := shift hi hex hq 0 e
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e'
  exact ⟨f.hom, he⟩

lemma cl_eq_zero (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (g : K →ₗ[R] Y) :
    cl hi hex hq g = 0 ↔ ∃ H : F →ₗ[R] Y, H ∘ₗ i = g :=
  ⟨ext_of_class hi hex hq g, fun ⟨H, h⟩ => class_ext hi hex hq g H h⟩

lemma kill_one [Module.Projective R F] (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (r : R)
    (h : ∀ g : K →ₗ[R] Y, ∃ H : F →ₗ[R] Y, H ∘ₗ i = r • g) : r ∈ annExt R N Y 1 := by
  rw [annExt, Module.mem_annihilator]
  intro e
  obtain ⟨g, rfl⟩ := cl_surj hi hex hq e
  rw [← map_smul]
  exact (cl_eq_zero hi hex hq _).2 (h g)

lemma kill_succ [Module.Projective R F] (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (r : R) (n : ℕ) (h : r ∈ annExt R K Y n) :
    r ∈ annExt R N Y (n + 1) := by
  rw [annExt, Module.mem_annihilator] at h ⊢
  intro e
  obtain ⟨e', rfl⟩ := shift hi hex hq n e
  rw [← Ext.comp_smul, h, Ext.comp_zero]

lemma sub_of_one {N Y : Type u} [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y] {n : ℕ} :
    Subsingleton (ExtM R N Y n) ↔ (1 : R) ∈ annExt R N Y n := by
  rw [annExt, Module.mem_annihilator]
  exact ⟨fun _ e => Subsingleton.elim _ _,
    fun h => ⟨fun a b => by rw [← one_smul R a, ← one_smul R b, h, h]⟩⟩

end
end TRACE216
