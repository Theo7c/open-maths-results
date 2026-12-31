import TRACE216.ExtLem

/-! Annihilators of `Ext` along short exact sequences. -/

open CategoryTheory Abelian

universe u

namespace TRACE216

section
variable {R : Type u} [CommRing R]
variable {K F N Y : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]
variable {i : K →ₗ[R] F} {q : F →ₗ[R] N}

lemma mem_annExt {n : ℕ} {a : R} : a ∈ annExt R N Y n ↔ ∀ e : ExtM R N Y n, a • e = 0 :=
  Module.mem_annihilator

/-- `Ext^n(N, Y) = 0` -/
def Van0 (R : Type u) [CommRing R] (N Y : Type u) [AddCommGroup N] [Module R N] [AddCommGroup Y]
    [Module R Y] (n : ℕ) : Prop := annExt R N Y n = ⊤

lemma van0_iff {n : ℕ} : Van0 R N Y n ↔ Subsingleton (ExtM R N Y n) := by
  rw [sub_of_one, Van0, Ideal.eq_top_iff_one]

lemma ex_mid (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (n : ℕ) : annExt R K Y n * annExt R N Y n ≤ annExt R F Y n := by
  refine Ideal.mul_le.2 fun a ha b hb => mem_annExt.2 fun e => ?_
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ (sc_exact hi hex hq) (ModuleCat.of R Y) (a • e)
    (by rw [Ext.comp_smul]; exact mem_annExt.1 ha _)
  rw [mul_comm, mul_smul, ← hx, ← Ext.comp_smul]
  erw [mem_annExt.1 hb x]
  rw [Ext.comp_zero]

lemma ex_left (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (n : ℕ) : annExt R F Y n * annExt R N Y (n + 1) ≤ annExt R K Y n := by
  refine Ideal.mul_le.2 fun a ha b hb => mem_annExt.2 fun e => ?_
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (sc_exact hi hex hq) (ModuleCat.of R Y) (b • e)
    (add_comm 1 n) (by rw [Ext.comp_smul]; exact mem_annExt.1 hb _)
  rw [mul_smul, ← hx, ← Ext.comp_smul]
  erw [mem_annExt.1 ha x]
  rw [Ext.comp_zero]

lemma ex_right (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (n : ℕ) : annExt R K Y n * annExt R F Y (n + 1) ≤ annExt R N Y (n + 1) := by
  refine Ideal.mul_le.2 fun a ha b hb => mem_annExt.2 fun e => ?_
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ (sc_exact hi hex hq) (ModuleCat.of R Y) (b • e)
    (by rw [Ext.comp_smul]; exact mem_annExt.1 hb _) (add_comm 1 n)
  rw [mul_smul, ← hx, ← Ext.comp_smul]
  erw [mem_annExt.1 ha x]
  rw [Ext.comp_zero]

lemma mem_annExt_zero {a : R} : a ∈ annExt R N Y 0 ↔ ∀ f : N →ₗ[R] Y, a • f = 0 := by
  rw [mem_annExt]
  constructor
  · intro h f
    have := h (Ext.mk₀ (ModuleCat.ofHom f))
    rw [← Ext.mk₀_smul, Ext.mk₀_eq_zero_iff] at this
    exact congrArg ModuleCat.Hom.hom this
  · intro h e
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
    rw [← Ext.mk₀_smul, Ext.mk₀_eq_zero_iff]
    exact ModuleCat.hom_ext (h f.hom)

lemma ex_right0 (hq : Function.Surjective q) : annExt R F Y 0 ≤ annExt R N Y 0 := by
  intro a ha
  rw [mem_annExt_zero] at ha ⊢
  intro f
  ext x
  obtain ⟨y, rfl⟩ := hq x
  exact LinearMap.congr_fun (ha (f ∘ₗ q)) y

lemma co_mid (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (n : ℕ) : annExt R Y K n * annExt R Y N n ≤ annExt R Y F n := by
  refine Ideal.mul_le.2 fun a ha b hb => mem_annExt.2 fun e => ?_
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₂ (ModuleCat.of R Y) (sc_exact hi hex hq) (b • e)
    (by rw [Ext.smul_comp]; exact mem_annExt.1 hb _)
  rw [mul_smul, ← hx, ← Ext.smul_comp]
  erw [mem_annExt.1 ha x]
  rw [Ext.zero_comp]

lemma co_left (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (n : ℕ) : annExt R Y N n * annExt R Y F (n + 1) ≤ annExt R Y K (n + 1) := by
  refine Ideal.mul_le.2 fun a ha b hb => mem_annExt.2 fun e => ?_
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ (ModuleCat.of R Y) (sc_exact hi hex hq) (b • e)
    (by rw [Ext.smul_comp]; exact mem_annExt.1 hb _) rfl
  rw [mul_smul, ← hx, ← Ext.smul_comp]
  erw [mem_annExt.1 ha x]
  rw [Ext.zero_comp]

lemma co_right (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (n : ℕ) : annExt R Y F n * annExt R Y K (n + 1) ≤ annExt R Y N n := by
  refine Ideal.mul_le.2 fun a ha b hb => mem_annExt.2 fun e => ?_
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R Y) (sc_exact hi hex hq) (b • e)
    rfl (by rw [Ext.smul_comp]; exact mem_annExt.1 hb _)
  rw [mul_smul, ← hx, ← Ext.smul_comp]
  erw [mem_annExt.1 ha x]
  rw [Ext.zero_comp]

lemma co_left0 (hi : Function.Injective i) : annExt R Y F 0 ≤ annExt R Y K 0 := by
  intro a ha
  rw [mem_annExt_zero] at ha ⊢
  intro f
  ext x
  apply hi
  simpa using LinearMap.congr_fun (ha (i ∘ₗ f)) x

/-- if `a • id` on `N` factors through `F` then `a * ann Ext(F, Y) ⊆ ann Ext(N, Y)` -/
lemma factor_left (f : N →ₗ[R] F) (g : F →ₗ[R] N) (a : R) (h : g ∘ₗ f = a • LinearMap.id)
    {n : ℕ} {b : R} (hb : b ∈ annExt R F Y n) : b * a ∈ annExt R N Y n := by
  refine mem_annExt.2 fun e => ?_
  have h1 : a • e = (Ext.mk₀ (ModuleCat.ofHom f)).comp
      ((Ext.mk₀ (ModuleCat.ofHom g)).comp e (zero_add n)) (zero_add n) := by
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Ext.mk₀_comp_mk₀, ← ModuleCat.ofHom_comp, h,
      show ModuleCat.ofHom (a • (LinearMap.id : N →ₗ[R] N)) = a • 𝟙 (ModuleCat.of R N) from rfl,
      Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  rw [mul_smul, h1, ← Ext.comp_smul]
  erw [mem_annExt.1 hb]
  rw [Ext.comp_zero]

lemma factor_right (f : N →ₗ[R] F) (g : F →ₗ[R] N) (a : R) (h : g ∘ₗ f = a • LinearMap.id)
    {n : ℕ} {b : R} (hb : b ∈ annExt R Y F n) : b * a ∈ annExt R Y N n := by
  refine mem_annExt.2 fun e => ?_
  have h1 : a • e = (e.comp (Ext.mk₀ (ModuleCat.ofHom f)) (add_zero n)).comp
      (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← ModuleCat.ofHom_comp, h]
    exact Ext.smul_eq_comp_mk₀ e a
  rw [mul_smul, h1, ← Ext.smul_comp]
  erw [mem_annExt.1 hb]
  rw [Ext.zero_comp]

lemma annExt_retract_left (f : N →ₗ[R] F) (g : F →ₗ[R] N) (h : g ∘ₗ f = LinearMap.id) (n : ℕ) :
    annExt R F Y n ≤ annExt R N Y n := fun b hb => by
  simpa using factor_left f g 1 (by simpa using h) hb

lemma annExt_retract_right (f : N →ₗ[R] F) (g : F →ₗ[R] N) (h : g ∘ₗ f = LinearMap.id) (n : ℕ) :
    annExt R Y F n ≤ annExt R Y N n := fun b hb => by
  simpa using factor_right f g 1 (by simpa using h) hb

lemma annExt_congr_left (e : N ≃ₗ[R] F) (n : ℕ) : annExt R N Y n = annExt R F Y n :=
  le_antisymm (annExt_retract_left e.symm.toLinearMap e.toLinearMap (by ext; simp) n)
    (annExt_retract_left e.toLinearMap e.symm.toLinearMap (by ext; simp) n)

lemma annExt_congr_right (e : N ≃ₗ[R] F) (n : ℕ) : annExt R Y N n = annExt R Y F n :=
  le_antisymm (annExt_retract_right e.symm.toLinearMap e.toLinearMap (by ext; simp) n)
    (annExt_retract_right e.toLinearMap e.symm.toLinearMap (by ext; simp) n)

lemma ann_le_annExt_left (n : ℕ) : Module.annihilator R N ≤ annExt R N Y n := by
  intro a ha
  refine mem_annExt.2 fun e => ?_
  rw [← Ext.mk₀_id_comp e, ← Ext.smul_comp, ← Ext.mk₀_smul,
    show a • 𝟙 (ModuleCat.of R N) = 0 from
      ModuleCat.hom_ext (by ext x; exact Module.mem_annihilator.1 ha x), Ext.mk₀_zero, Ext.zero_comp]

lemma ann_le_annExt_right (n : ℕ) : Module.annihilator R Y ≤ annExt R N Y n := by
  intro a ha
  refine mem_annExt.2 fun e => ?_
  rw [Ext.smul_eq_comp_mk₀, show a • 𝟙 (ModuleCat.of R Y) = 0 from
      ModuleCat.hom_ext (by ext x; exact Module.mem_annihilator.1 ha x), Ext.mk₀_zero, Ext.comp_zero]

lemma van0_subsingleton_left [Subsingleton N] (n : ℕ) : Van0 R N Y n :=
  top_le_iff.1 fun _ _ => ann_le_annExt_left n
    (Module.mem_annihilator.2 fun _ => Subsingleton.elim _ _)

lemma van0_projective [Module.Projective R F] (n : ℕ) : Van0 R F Y (n + 1) := by
  have : Projective (ModuleCat.of R F) := (IsProjective.iff_projective F).mp inferInstance
  exact van0_iff.2 ⟨fun a b => by rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]⟩

/-! vanishing forms -/
lemma van_ex_mid (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    {n : ℕ} (h1 : Van0 R K Y n) (h2 : Van0 R N Y n) : Van0 R F Y n :=
  by
  have := ex_mid (Y := Y) hi hex hq n
  rw [Van0] at h1 h2
  rwa [h1, h2, Ideal.top_mul, top_le_iff] at this

/-- `Ext^n(K, Y)` and `Ext^{n+1}(N, Y)` have the same annihilator when `F` is acyclic -/
lemma shift_ann (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    {n : ℕ} (h1 : Van0 R F Y n) (h2 : Van0 R F Y (n + 1)) :
    annExt R N Y (n + 1) = annExt R K Y n := by
  have a1 := ex_left (Y := Y) hi hex hq n
  have a2 := ex_right (Y := Y) hi hex hq n
  rw [Van0] at h1 h2
  rw [h1, Ideal.top_mul] at a1
  rw [h2, Ideal.mul_top] at a2
  exact le_antisymm a1 a2

lemma shift_ann_proj [Module.Projective R F] (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (n : ℕ) :
    annExt R N Y (n + 2) = annExt R K Y (n + 1) :=
  shift_ann hi hex hq (van0_projective n) (van0_projective (n + 1))

lemma co_shift_ann (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    {n : ℕ} (h1 : Van0 R Y F n) (h2 : Van0 R Y F (n + 1)) :
    annExt R Y K (n + 1) = annExt R Y N n := by
  have a1 := co_left (Y := Y) hi hex hq n
  have a2 := co_right (Y := Y) hi hex hq n
  rw [Van0] at h1 h2
  rw [h2, Ideal.mul_top] at a1
  rw [h1, Ideal.top_mul] at a2
  exact le_antisymm a2 a1

/-- Nakayama for multiplication by `x`, first variable -/
lemma van_nak [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R N] [Module.Finite R Y]
    {Q : Type u} [AddCommGroup Q] [Module R Q] {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    {p : N →ₗ[R] Q} (hi : Function.Injective (x • (LinearMap.id : N →ₗ[R] N)))
    (hex : Function.Exact (x • (LinearMap.id : N →ₗ[R] N)) p) (hp : Function.Surjective p)
    {n : ℕ} (h : Van0 R Q Y (n + 1)) : Van0 R N Y n := by
  rw [van0_iff] at h ⊢
  have : Module.Finite R (ExtM R N Y n) := inferInstance
  have key : ∀ e : ExtM R N Y n, ∃ e', e = x • e' := fun e => by
    obtain ⟨e', he⟩ := Ext.contravariant_sequence_exact₁ (sc_exact hi hex hp) (ModuleCat.of R Y) e
      (add_comm 1 n) (Subsingleton.elim _ _)
    refine ⟨e', ?_⟩
    rw [← he, show (sc _ _ hex).f = x • 𝟙 (ModuleCat.of R N) from rfl, Ext.mk₀_smul, Ext.smul_comp,
      Ext.mk₀_id_comp]
  have h2 : (⊤ : Submodule R (ExtM R N Y n)) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) _ Module.Finite.fg_top ?_ ?_
    · intro e _
      obtain ⟨e', rfl⟩ := key e
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact (Ideal.span_singleton_le_iff_mem _).2 hx
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top h2.symm)

end
end TRACE216
