import CRIT.Stable

/-! "`a` kills `Ext`" is compatible with localisation, for finitely generated modules. -/

open CategoryTheory Abelian

universe u

set_option linter.unusedSectionVars false

namespace TRACE216

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] (S : Submonoid R)
  {R' : Type u} [CommRing R'] [Algebra R R'] [IsLocalization S R']

variable {M M' Y Y' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Module R' M'] [IsScalarTower R R' M'] [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']
  [Module R' Y'] [IsScalarTower R R' Y'] (f : M →ₗ[R] M') (g : Y →ₗ[R] Y')
  [IsLocalizedModule S f] [IsLocalizedModule S g]

/-- the localised map, linear over `R'` -/
noncomputable def lmap (h : M →ₗ[R] Y) : M' →ₗ[R'] Y' := IsLocalizedModule.mapExtendScalars S f g R' h

lemma lmap_apply (h : M →ₗ[R] Y) (m : M) : lmap S (R' := R') f g h (f m) = g (h m) := by
  simp [lmap]

include S g in
lemma hom_ext_loc {h k : M' →ₗ[R'] Y'} (H : ∀ m, h (f m) = k (f m)) : h = k := by
  have : h.restrictScalars R = k.restrictScalars R :=
    IsLocalizedModule.ext S f (IsLocalizedModule.map_units g) (LinearMap.ext H)
  exact LinearMap.ext fun x => LinearMap.congr_fun this x

/-- every map between the localisations is a fraction -/
lemma exists_num [Module.Finite R M] (h : M' →ₗ[R'] Y') : ∃ (s : S) (k : M →ₗ[R] Y),
    ∀ m, (s : R) • h (f m) = g (k m) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨k, s, hk⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S g
    ((h.restrictScalars R) ∘ₗ f)
  exact ⟨s, k, fun m => (LinearMap.congr_fun hk m).symm⟩

/-- equality after localisation holds after multiplying by some `s` -/
lemma exists_smul_eq [Module.Finite R M] (h k : M →ₗ[R] Y) (H : ∀ m, g (h m) = g (k m)) :
    ∃ s : S, ∀ m, (s : R) • h m = (s : R) • k m := by
  obtain ⟨s, hs⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S g h k
    (LinearMap.ext H)
  exact ⟨s, fun m => LinearMap.congr_fun hs m⟩

include R' in
lemma unit_smul (s : S) {x y : Y'} (h : (s : R) • x = (s : R) • y) : x = y := by
  rw [← algebraMap_smul R' (s : R) x, ← algebraMap_smul R' (s : R) y] at h
  exact (IsLocalization.map_units R' s).smul_left_cancel.1 h

include g in
lemma mem_ann_of_unit {N : Type u} [AddCommGroup N] [Module R' N] (s : S) {a : R'} {n : ℕ}
    (h : algebraMap R R' s * a ∈ annExt R' N Y' n) : a ∈ annExt R' N Y' n := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units R' s
  have := Ideal.mul_mem_left _ (↑u⁻¹ : R') h
  rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this

open Classical in
include f g in
lemma loc_zero [Module.Finite R M] [Module.Finite R Y] (a : R) :
    algebraMap R R' a ∈ annExt R' M' Y' 0 ↔ ∃ s : S, s * a ∈ annExt R M Y 0 := by
  constructor
  · intro h
    rw [mem_annExt_zero] at h
    have : Module.Finite R (M →ₗ[R] Y) := inferInstance
    have key : ∀ k : M →ₗ[R] Y, ∃ s : S, ((s : R) * a) • k = 0 := fun k => by
      obtain ⟨s, hs⟩ := exists_smul_eq S g (a • k) 0 fun m => by
        have := LinearMap.congr_fun (h (lmap S f g k)) (f m)
        rw [LinearMap.smul_apply, lmap_apply, algebraMap_smul] at this
        simpa using this
      exact ⟨s, LinearMap.ext fun m => by simpa [mul_smul] using hs m⟩
    obtain ⟨T, hT⟩ := (inferInstance : Module.Finite R (M →ₗ[R] Y)).fg_top
    choose s hs using key
    refine ⟨∏ k ∈ T, s k, mem_annExt_zero.2 fun k => ?_⟩
    have hk : k ∈ Submodule.span R (T : Set (M →ₗ[R] Y)) := by rw [hT]; trivial
    induction hk using Submodule.span_induction with
    | mem k hk =>
      rw [← Finset.mul_prod_erase T s hk, Submonoid.coe_mul, mul_comm (s k : R), mul_assoc, mul_smul,
        hs, smul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_comm, hx, smul_zero]
  · rintro ⟨s, hs⟩
    refine mem_ann_of_unit S g s ?_
    rw [← map_mul]
    rw [mem_annExt_zero] at hs ⊢
    intro h
    obtain ⟨t, k, hk⟩ := exists_num S f g h
    refine hom_ext_loc S f g fun m => unit_smul S (R' := R') t ?_
    have := congrArg g (LinearMap.congr_fun (hs k) m)
    rw [LinearMap.smul_apply, map_smul, ← hk] at this
    rw [LinearMap.smul_apply, algebraMap_smul, smul_comm, this]
    simp

section seq
variable {K F N : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup N] [Module R N]
  {K' F' N' : Type u} [AddCommGroup K'] [Module R K'] [Module R' K'] [IsScalarTower R R' K']
  [AddCommGroup F'] [Module R F'] [Module R' F'] [IsScalarTower R R' F']
  [AddCommGroup N'] [Module R N'] [Module R' N'] [IsScalarTower R R' N']
  (k : K →ₗ[R] K') (l : F →ₗ[R] F') (n : N →ₗ[R] N')
  [IsLocalizedModule S k] [IsLocalizedModule S l] [IsLocalizedModule S n]
  {i : K →ₗ[R] F} {q : F →ₗ[R] N}

lemma lmap_coe (h : M →ₗ[R] Y) : ⇑(lmap S (R' := R') f g h) = ⇑(IsLocalizedModule.map S f g h) := rfl

lemma lmap_inj (hi : Function.Injective i) : Function.Injective (lmap S (R' := R') k l i) := by
  rw [lmap_coe]; exact IsLocalizedModule.map_injective S k l i hi

lemma lmap_surj (hq : Function.Surjective q) : Function.Surjective (lmap S (R' := R') l n q) := by
  rw [lmap_coe]; exact IsLocalizedModule.map_surjective S l n q hq

lemma lmap_exact (hex : Function.Exact i q) :
    Function.Exact (lmap S (R' := R') k l i) (lmap S (R' := R') l n q) := by
  rw [lmap_coe, lmap_coe]; exact IsLocalizedModule.map_exact S k l n i q hex

include S l in
lemma loc_free [Module.Free R F] [Module.Finite R F] :
    Module.Free R' F' ∧ Module.Finite R' F' :=
  ⟨Module.Free.of_basis ((Module.Free.chooseBasis R F).ofIsLocalizedModule R' S l),
    Module.Finite.of_isLocalizedModule S (Rₚ := R') l⟩

open Classical in
include k l n g in
/-- first syzygy step: `a • h` extends for every `h : K → Y` -/
lemma loc_one [Module.Free R F] [Module.Finite R F] [Module.Finite R Y] (hi : Function.Injective i)
    (hex : Function.Exact i q) (hq : Function.Surjective q) (a : R) :
    algebraMap R R' a ∈ annExt R' N' Y' 1 ↔ ∃ s : S, s * a ∈ annExt R N Y 1 := by
  have hK : Module.Finite R K := Module.Finite.of_injective i hi
  obtain ⟨_, _⟩ := loc_free S (R' := R') l
  have hi' := lmap_inj S (R' := R') k l hi
  have hex' := lmap_exact S (R' := R') k l n hex
  have hq' := lmap_surj S (R' := R') l n hq
  have mem {b : R} : b ∈ annExt R N Y 1 ↔ ∀ h : K →ₗ[R] Y, ∃ H : F →ₗ[R] Y, H ∘ₗ i = b • h :=
    ⟨fun hb h => (cl_eq_zero hi hex hq _).1 (by rw [map_smul]; exact mem_annExt.1 hb _),
      kill_one hi hex hq b⟩
  have mem' {b : R'} : b ∈ annExt R' N' Y' 1 ↔ ∀ h : K' →ₗ[R'] Y', ∃ H : F' →ₗ[R'] Y',
      H ∘ₗ lmap S k l i = b • h :=
    ⟨fun hb h => (cl_eq_zero hi' hex' hq' _).1 (by rw [map_smul]; exact mem_annExt.1 hb _),
      kill_one hi' hex' hq' b⟩
  constructor
  · intro ha
    have key : ∀ h : K →ₗ[R] Y, ∃ s : S, ∃ H : F →ₗ[R] Y, H ∘ₗ i = ((s : R) * a) • h := fun h => by
      obtain ⟨H', hH'⟩ := mem'.1 ha (lmap S k g h)
      obtain ⟨s, H, hH⟩ := exists_num S l g H'
      obtain ⟨t, ht⟩ := exists_smul_eq S g (H ∘ₗ i) (((s : R) * a) • h) fun x => by
        have h1 := LinearMap.congr_fun hH' (k x)
        rw [LinearMap.comp_apply, lmap_apply, LinearMap.smul_apply, lmap_apply, algebraMap_smul] at h1
        rw [LinearMap.comp_apply, ← hH, h1, LinearMap.smul_apply, map_smul, mul_smul]
      refine ⟨t * s, (t : R) • H, LinearMap.ext fun x => ?_⟩
      simpa [mul_smul, mul_assoc] using ht x
    obtain ⟨T, hT⟩ := (inferInstance : Module.Finite R (K →ₗ[R] Y)).fg_top
    choose s E hE using key
    refine ⟨∏ k ∈ T, s k, mem.2 fun h => ?_⟩
    have hh : h ∈ Submodule.span R (T : Set (K →ₗ[R] Y)) := by rw [hT]; trivial
    induction hh using Submodule.span_induction with
    | mem h hh =>
      refine ⟨((∏ k ∈ T.erase h, s k : S) : R) • E h, ?_⟩
      rw [LinearMap.smul_comp, hE, smul_smul, ← Finset.mul_prod_erase T s hh, Submonoid.coe_mul]
      congr 1; ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨H1, h1⟩ := hx; obtain ⟨H2, h2⟩ := hy
      exact ⟨H1 + H2, by rw [LinearMap.add_comp, h1, h2, smul_add]⟩
    | smul r x _ hx =>
      obtain ⟨H1, h1⟩ := hx
      exact ⟨r • H1, by rw [LinearMap.smul_comp, h1, smul_comm]⟩
  · rintro ⟨s, hs⟩
    refine mem_ann_of_unit S g s ?_
    rw [← map_mul]
    refine mem'.2 fun h => ?_
    obtain ⟨t, h0, hh0⟩ := exists_num S k g h
    obtain ⟨H, hH⟩ := mem.1 hs h0
    obtain ⟨u, hu⟩ := IsLocalization.map_units R' t
    refine ⟨(↑u⁻¹ : R') • lmap S l g H, hom_ext_loc S k g fun x => ?_⟩
    have h1 := congrArg g (LinearMap.congr_fun hH x)
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, ← hh0] at h1
    rw [LinearMap.comp_apply, lmap_apply, LinearMap.smul_apply, lmap_apply, h1, LinearMap.smul_apply,
      smul_comm _ (t : R), ← algebraMap_smul R' (t : R), ← hu, smul_smul, Units.inv_mul, one_smul,
      algebraMap_smul]
end seq

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- localisations exist, with an `R'`-module structure -/
lemma exists_loc (K : Type u) [AddCommGroup K] [Module R K] :
    ∃ (K' : Type u) (_ : AddCommGroup K') (_ : Module R K') (_ : Module R' K')
      (_ : IsScalarTower R R' K') (k : K →ₗ[R] K'), IsLocalizedModule S k :=
  ⟨LocalizedModule S K, inferInstance, inferInstance, inferInstance, inferInstance,
    LocalizedModule.mkLinearMap S K, inferInstance⟩

include S g in
/-- `a` kills `Ext^n` after localisation iff some `s a` does before -/
theorem loc_ann (n : ℕ) : ∀ {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [Module R' M'] [IsScalarTower R R' M'] (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.Finite R M] [Module.Finite R Y] (a : R),
    algebraMap R R' a ∈ annExt R' M' Y' n ↔ ∃ s : S, s * a ∈ annExt R M Y n := by
  induction n with
  | zero => intro M M' _ _ _ _ _ _ f _ _ _ a; exact loc_zero S f g a
  | succ n ih =>
    intro M M' _ _ _ _ _ _ f _ _ _ a
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R M
    have hi := (LinearMap.ker q).injective_subtype
    have hex := LinearMap.exact_subtype_ker_map q
    obtain ⟨K', _, _, _, _, k, _⟩ := exists_loc S (R' := R') (LinearMap.ker q)
    obtain ⟨F', _, _, _, _, l, _⟩ := exists_loc S (R' := R') (Fin m → R)
    match n with
    | 0 => exact loc_one S g k l f hi hex hq a
    | n + 1 =>
      obtain ⟨_, _⟩ := loc_free S (R' := R') l
      rw [shift_ann_proj hi hex hq n, shift_ann_proj (lmap_inj S (R' := R') k l hi)
        (lmap_exact S (R' := R') k l f hex) (lmap_surj S (R' := R') l f hq) n]
      exact ih k a

include S f g in
/-- the forward direction for ideals -/
lemma loc_ann_map [Module.Finite R M] [Module.Finite R Y] (n : ℕ) {a : R} (h : a ∈ annExt R M Y n) :
    algebraMap R R' a ∈ annExt R' M' Y' n :=
  (loc_ann S g n f a).2 ⟨1, by simpa using h⟩

include S f g in
lemma loc_van0 [Module.Finite R M] [Module.Finite R Y] (n : ℕ) (h : Van0 R M Y n) :
    Van0 R' M' Y' n := by
  rw [Van0, Ideal.eq_top_iff_one] at h ⊢
  simpa using loc_ann_map S (R' := R') f g n h
end
end TRACE216
