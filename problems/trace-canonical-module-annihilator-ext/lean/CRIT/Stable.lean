import CRIT.ExtTools

/-! The annihilator of the stable endomorphism module, syzygies, and the trace ideal. -/

open CategoryTheory Abelian

universe u

namespace TRACE216

section
variable (R : Type u) [CommRing R]

/-- the endomorphisms of `Y` that factor through a finite free module -/
def freeEnd (Y : Type u) [AddCommGroup Y] [Module R Y] : Submodule R (Module.End R Y) where
  carrier := {e | ∃ (n : ℕ) (f : Y →ₗ[R] (Fin n → R)) (g : (Fin n → R) →ₗ[R] Y), g ∘ₗ f = e}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, f, g, rfl⟩ ⟨m, f', g', rfl⟩
    let E : ((Fin n → R) × (Fin m → R)) ≃ₗ[R] (Fin (n + m) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R).symm ≪≫ₗ
        LinearEquiv.funCongrLeft R R finSumFinEquiv.symm
    refine ⟨n + m, E.toLinearMap ∘ₗ f.prod f', g.coprod g' ∘ₗ E.symm.toLinearMap, ?_⟩
    ext y; simp
  smul_mem' := by
    rintro c _ ⟨n, f, g, rfl⟩
    exact ⟨n, f, c • g, by ext; simp⟩

/-- `ann_R` of the stable endomorphism module `End_R(Y) / (maps through free modules)` -/
def stAnn (Y : Type u) [AddCommGroup Y] [Module R Y] : Ideal R :=
  Module.annihilator R (Module.End R Y ⧸ freeEnd R Y)

/-- `IsSyzygy R n X Y`: `Y` is an `n`-th syzygy of `X` (for some resolution by finite free modules) -/
def IsSyzygy : ℕ → (X Y : Type u) → [AddCommGroup X] → [Module R X] → [AddCommGroup Y] →
    [Module R Y] → Prop
  | 0, X, Y, _, _, _, _ => Nonempty (Y ≃ₗ[R] X)
  | n + 1, X, Y, _, _, _, _ => ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module R Z),
      IsSyzygy n X Z ∧ ∃ (m : ℕ) (i : Y →ₗ[R] (Fin m → R)) (q : (Fin m → R) →ₗ[R] Z),
        Function.Injective i ∧ Function.Exact i q ∧ Function.Surjective q
end

section
variable {R : Type u} [CommRing R]
variable {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

lemma mem_stAnn {a : R} : a ∈ stAnn R Y ↔ ∃ (n : ℕ) (f : Y →ₗ[R] (Fin n → R))
    (g : (Fin n → R) →ₗ[R] Y), g ∘ₗ f = a • LinearMap.id := by
  rw [stAnn, Module.mem_annihilator]
  constructor
  · intro h
    have := h ((freeEnd R Y).mkQ LinearMap.id)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro h x
    obtain ⟨e, rfl⟩ := (freeEnd R Y).mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨n, f, g, h⟩ := h
    refine ⟨n, f, e ∘ₗ g, ?_⟩
    rw [LinearMap.comp_assoc, h]
    ext; simp

/-- factoring through a finitely generated projective module is enough -/
lemma mem_stAnn_of_proj {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P]
    [Module.Finite R P] (f : Y →ₗ[R] P) (g : P →ₗ[R] Y) (a : R) (h : g ∘ₗ f = a • LinearMap.id) :
    a ∈ stAnn R Y := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  refine mem_stAnn.2 ⟨n, s ∘ₗ f, g ∘ₗ p, ?_⟩
  rw [← h]
  ext y
  simpa using congrArg g (LinearMap.congr_fun hs (f y))

lemma stAnn_congr (e : Y ≃ₗ[R] Z) : stAnn R Y = stAnn R Z := by
  have : ∀ {Y Z : Type u} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
      (_ : Y ≃ₗ[R] Z), stAnn R Y ≤ stAnn R Z := by
    intro Y Z _ _ _ _ e a ha
    obtain ⟨n, f, g, h⟩ := mem_stAnn.1 ha
    refine mem_stAnn.2 ⟨n, f ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ g, ?_⟩
    ext z
    simpa using congrArg e (LinearMap.congr_fun h (e.symm z))
  exact le_antisymm (this e) (this e.symm)

/-- a map into the middle that dies on the right comes from the left -/
lemma lift_ker {A F : Type u} [AddCommGroup A] [Module R A] [AddCommGroup F] [Module R F]
    {i : X →ₗ[R] F} {q : F →ₗ[R] Y} (hi : Function.Injective i) (hex : Function.Exact i q)
    (t : A →ₗ[R] F) (ht : ∀ x, q (t x) = 0) : ∃ k : A →ₗ[R] X, ∀ x, i (k x) = t x := by
  let e := LinearEquiv.ofInjective i hi
  refine ⟨e.symm.toLinearMap ∘ₗ t.codRestrict (LinearMap.range i) fun x => (hex _).1 (ht x),
    fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨t x, (hex _).1 (ht x)⟩)

/-- `a ∈ stAnn Y` passes to the kernel of a free cover -/
lemma stAnn_ker {F : Type u} [AddCommGroup F] [Module R F] [Module.Projective R F]
    [Module.Finite R F] {i : X →ₗ[R] F} {q : F →ₗ[R] Y} (hi : Function.Injective i)
    (hex : Function.Exact i q) (hq : Function.Surjective q) : stAnn R Y ≤ stAnn R X := by
  intro a ha
  obtain ⟨n, f, g, h⟩ := mem_stAnn.1 ha
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q g hq
  obtain ⟨k, hk⟩ := lift_ker hi hex (a • (LinearMap.id : F →ₗ[R] F) - s ∘ₗ f ∘ₗ q) fun x => by
    have h2 := LinearMap.congr_fun hs (f (q x))
    have h3 := LinearMap.congr_fun h (q x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2 h3
    simp [h2, h3]
  refine mem_stAnn_of_proj i k a (LinearMap.ext fun x => hi ?_)
  rw [LinearMap.comp_apply, hk]
  simp [hex.apply_apply_eq_zero]

lemma stAnn_syzygy (n : ℕ) : ∀ (X Y : Type u) [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y], IsSyzygy R n X Y → stAnn R X ≤ stAnn R Y := by
  induction n with
  | zero => rintro X Y _ _ _ _ ⟨e⟩; exact (stAnn_congr e).ge
  | succ n ih =>
    rintro X Y _ _ _ _ ⟨Z, _, _, hZ, m, i, q, hi, hex, hq⟩
    exact (ih X Z hZ).trans (stAnn_ker hi hex hq)

/-- `stAnn Y` kills every higher `Ext(Y, -)` -/
lemma stAnn_le_annExt (n : ℕ) : stAnn R Y ≤ annExt R Y Z (n + 1) := by
  intro a ha
  obtain ⟨m, f, g, h⟩ := mem_stAnn.1 ha
  have := factor_left (Y := Z) (n := n + 1) (b := 1) f g a h
    (by rw [show annExt R (Fin m → R) Z (n + 1) = ⊤ from van0_projective n]; trivial)
  simpa using this

lemma IsSyzygy.finite [IsNoetherianRing R] : ∀ (n : ℕ) {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [Module.Finite R X], IsSyzygy R n X Y → Module.Finite R Y
  | 0, _, _, _, _, _, _, _, ⟨e⟩ => Module.Finite.equiv e.symm
  | _ + 1, _, _, _, _, _, _, _, ⟨_, _, _, _, _, i, _, hi, _, _⟩ => Module.Finite.of_injective i hi

lemma exists_syzygy [IsNoetherianRing R] (n : ℕ) (X : Type u) [AddCommGroup X] [Module R X]
    [Module.Finite R X] : ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module R Y), IsSyzygy R n X Y := by
  induction n with
  | zero => exact ⟨X, _, _, ⟨LinearEquiv.refl R X⟩⟩
  | succ n ih =>
    obtain ⟨Z, _, _, hZ⟩ := ih
    have := hZ.finite
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R Z
    exact ⟨LinearMap.ker q, _, _, Z, _, _, hZ, m, (LinearMap.ker q).subtype, q,
      (LinearMap.ker q).injective_subtype, LinearMap.exact_subtype_ker_map q, hq⟩

/-- the homotheties `R → End W` are bijective -/
def EndIso (R : Type u) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] : Prop :=
  Function.Bijective (Module.toModuleEnd R W : R → Module.End R W)

lemma EndIso.inj {W : Type u} [AddCommGroup W] [Module R W] (h : EndIso R W) {a b : R}
    (hab : ∀ w : W, a • w = b • w) : a = b := h.1 (LinearMap.ext hab)

lemma EndIso.surj {W : Type u} [AddCommGroup W] [Module R W] (h : EndIso R W) (e : W →ₗ[R] W) :
    ∃ a : R, ∀ w, e w = a • w := by
  obtain ⟨a, ha⟩ := h.2 e
  exact ⟨a, fun w => by rw [← ha]; rfl⟩

/-- the transpose of a map `f : W → R`: `f(v) w = g(w) v` -/
lemma EndIso.transpose {W : Type u} [AddCommGroup W] [Module R W] (h : EndIso R W)
    (f : W →ₗ[R] R) : ∃ g : W →ₗ[R] R, ∀ v w, f v • w = g w • v := by
  choose g hg using fun w => h.surj (LinearMap.toSpanSingleton R W w ∘ₗ f)
  have hg' : ∀ v w, f v • w = g w • v := fun v w => by simpa using hg w v
  refine ⟨{ toFun := g, map_add' := fun a b => h.inj fun v => ?_, map_smul' := fun r a => h.inj fun v => ?_ },
    hg'⟩
  · rw [← hg', add_smul, ← hg', ← hg', smul_add]
  · rw [← hg', RingHom.id_apply, smul_eq_mul, mul_smul, ← hg', smul_comm]

/-- the trace ideal of `W` is the annihilator of its stable endomorphisms -/
theorem trace_eq_stAnn {W : Type u} [AddCommGroup W] [Module R W] (h : EndIso R W) :
    traceIdeal R W = stAnn R W := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨g, hg⟩ := h.transpose f
    refine mem_stAnn_of_proj (P := R) g (LinearMap.toSpanSingleton R W v) _ (LinearMap.ext fun w => ?_)
    simp [hg]
  · intro a ha
    obtain ⟨n, f, g, hfg⟩ := mem_stAnn.1 ha
    choose t ht using fun i : Fin n => h.transpose (LinearMap.proj i ∘ₗ f)
    have : a = ∑ i, t i (g (Pi.single i 1)) := h.inj fun w => by
      have h1 := LinearMap.congr_fun hfg w
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
      rw [← h1, Finset.sum_smul]
      conv_lhs => rw [← Finset.univ_sum_single (f w), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ht i w]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      rw [← map_smul]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this]
    exact Ideal.sum_mem _ fun i _ =>
      (le_iSup (fun f : W →ₗ[R] R => LinearMap.range f) (t i)) ⟨_, rfl⟩

end
end TRACE216
