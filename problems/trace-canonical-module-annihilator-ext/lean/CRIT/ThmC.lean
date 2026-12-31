import CRIT.ThmB

/-! Theorem C: the criterion for Question 2.16 (2), and the low-dimensional cases. -/

open CategoryTheory Abelian IsLocalRing Pointwise

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section transpose
variable {R : Type u} [CommRing R]

/-- dualising maps -/
abbrev tr {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (φ : P →ₗ[R] Q) :
    Module.Dual R Q →ₗ[R] Module.Dual R P := Module.Dual.transpose (R := R) φ

/-- what kills `End(M)` modulo free maps also kills it for a transpose -/
lemma stAnn_transpose {M T : Type u} [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T]
    (h : IsTranspose R M T) : stAnn R M ≤ stAnn R T := by
  obtain ⟨P₁, P₀, _, _, _, _, φ, π, _, _, _, _, hex, hπ, ⟨e⟩⟩ := h
  intro a ha
  rw [stAnn_congr e]
  obtain ⟨m, f, g, hfg⟩ := mem_stAnn.1 ha
  obtain ⟨g', hg'⟩ := Module.projective_lifting_property π g hπ
  let u : P₀ →ₗ[R] P₀ := a • LinearMap.id - g' ∘ₗ f ∘ₗ π
  have hu : ∀ x, u x ∈ LinearMap.range φ := fun x => by
    refine (hex _).1 ?_
    have h1 := LinearMap.congr_fun hfg (π x)
    have h2 := LinearMap.congr_fun hg' (f (π x))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
    simp [u, h2, h1]
  obtain ⟨t, ht⟩ := Module.projective_lifting_property φ.rangeRestrict (u.codRestrict _ hu)
    φ.surjective_rangeRestrict
  have ht' : ∀ x, φ (t x) = u x := fun x => congrArg Subtype.val (LinearMap.congr_fun ht x)
  have hz : ∀ x, φ (t (φ x)) = a • φ x := fun x => by
    rw [ht']; simp [u, hex.apply_apply_eq_zero]
  let s : Module.Dual R P₁ →ₗ[R] Module.Dual R P₁ := a • LinearMap.id - tr φ ∘ₗ tr t
  have hs : LinearMap.range (tr φ) ≤ LinearMap.ker s := by
    rintro _ ⟨v, rfl⟩
    refine LinearMap.ext fun x => ?_
    change a • v (φ x) - v (φ (t (φ x))) = 0
    rw [hz, map_smul, sub_self]
  refine mem_stAnn_of_proj ((LinearMap.range (tr φ)).liftQ s hs) (LinearMap.range (tr φ)).mkQ a ?_
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change (LinearMap.range (tr φ)).mkQ (a • v - tr φ (tr t v)) = a • (LinearMap.range (tr φ)).mkQ v
  rw [map_sub, map_smul, show (LinearMap.range (tr φ)).mkQ (tr φ (tr t v)) = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩, sub_zero]

/-- being a transpose is symmetric -/
lemma IsTranspose.symm {M T : Type u} [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T]
    (h : IsTranspose R M T) : IsTranspose R T M := by
  obtain ⟨P₁, P₀, _, _, _, _, φ, π, _, _, _, _, hex, hπ, ⟨e⟩⟩ := h
  refine ⟨Module.Dual R P₀, Module.Dual R P₁, _, _, _, _, tr φ,
    e.symm.toLinearMap ∘ₗ (LinearMap.range (tr φ)).mkQ, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, e.symm.surjective.comp (Submodule.mkQ_surjective _), ⟨?_⟩⟩
  · intro v
    change e.symm _ = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _
  · have hmap : (LinearMap.range φ).map (Module.evalEquiv R P₀).toLinearMap =
        LinearMap.range (tr (tr φ)) := by
      ext v
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨Module.evalEquiv R P₁ x, LinearMap.ext fun w => rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨x, rfl⟩ := (Module.evalEquiv R P₁).surjective w
        exact ⟨φ x, ⟨x, rfl⟩, LinearMap.ext fun w => rfl⟩
    have hk : LinearMap.ker π = LinearMap.range φ := LinearMap.exact_iff.1 hex
    exact ((π.quotKerEquivOfSurjective hπ).symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
      (Submodule.Quotient.equiv _ _ (Module.evalEquiv R P₀) hmap)

lemma IsTranspose.finite [IsNoetherianRing R] {M T : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] (h : IsTranspose R M T) : Module.Finite R T := by
  obtain ⟨P₁, P₀, _, _, _, _, φ, π, _, _, _, _, hex, hπ, ⟨e⟩⟩ := h
  exact Module.Finite.equiv e.symm

/-- shifting `Ext` as a module -/
lemma ext_shift_equiv {K F N Y : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y] [Module.Projective R F]
    {i : K →ₗ[R] F} {q : F →ₗ[R] N} (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (n : ℕ) :
    Nonempty (ExtM R K Y (n + 1) ≃ₗ[R] ExtM R N Y (n + 1 + 1)) := by
  let φ : ExtM R K Y (n + 1) →ₗ[R] ExtM R N Y (n + 1 + 1) :=
    { toFun := fun e => (sc_exact hi hex hq).extClass.comp e (add_comm 1 (n + 1))
      map_add' := fun a b => Ext.comp_add _ _ _ _
      map_smul' := fun r a => Ext.comp_smul _ _ _ _ }
  have hF : ∀ m, Subsingleton (ExtM R F Y (m + 1)) := fun m => van0_iff.1 (van0_projective m)
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, fun e => ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₁ (sc_exact hi hex hq) (ModuleCat.of R Y) e
      (add_comm 1 (n + 1)) he
    rw [@Subsingleton.elim _ (hF n) x 0, Ext.comp_zero]
  · obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ (sc_exact hi hex hq) (ModuleCat.of R Y) e
      (@Subsingleton.elim _ (hF (n + 1)) _ _) (add_comm 1 (n + 1))
    exact ⟨x, hx⟩

/-- one step of the dual resolution -/
lemma transpose_step [IsNoetherianRing R] {Z X : Type u} [AddCommGroup Z] [Module R Z]
    [AddCommGroup X] [Module R X] (h : IsTranspose R Z X) :
    ∃ (Z' X' L : Type u) (_ : AddCommGroup Z') (_ : Module R Z') (_ : AddCommGroup X')
      (_ : Module R X') (_ : AddCommGroup L) (_ : Module R L) (u : X →ₗ[R] L) (v : L →ₗ[R] X'),
      IsTranspose R Z' X' ∧ Module.Finite R L ∧ Module.Projective R L ∧ Function.Exact u v ∧
      Function.Surjective v ∧ Nonempty (ExtM R Z R 1 ≃ₗ[R] LinearMap.ker u) ∧
      ∀ n, Nonempty (ExtM R Z' R (n + 1) ≃ₗ[R] ExtM R Z R (n + 1 + 1)) := by
  obtain ⟨P₁, P₀, _, _, _, _, φ, π, _, _, _, _, hex, hπ, ⟨e⟩⟩ := h
  let Z' := LinearMap.range φ
  let q : P₁ →ₗ[R] Z' := φ.rangeRestrict
  have hq : Function.Surjective q := φ.surjective_rangeRestrict
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R (LinearMap.ker q)
  let ψ : (Fin m → R) →ₗ[R] P₁ := (LinearMap.ker q).subtype ∘ₗ p
  have hψ : Function.Exact ψ q := fun x => ⟨fun hx => by
    obtain ⟨y, hy⟩ := hp ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩, by rintro ⟨y, rfl⟩; exact (p y).2⟩
  have hq0 : ∀ x, q x = 0 ↔ φ x = 0 := fun x => Subtype.ext_iff
  let u₀ : (Module.Dual R P₁ ⧸ LinearMap.range (tr φ)) →ₗ[R] Module.Dual R (Fin m → R) :=
    (LinearMap.range (tr φ)).liftQ (tr ψ) (by
      rintro _ ⟨v, rfl⟩
      refine LinearMap.ext fun x => ?_
      change v (φ (ψ x)) = 0
      rw [(hq0 _).1 (hψ.apply_apply_eq_zero x), map_zero])
  have hru : LinearMap.range u₀ = LinearMap.range (tr ψ) := Submodule.range_liftQ _ _ _
  have hi : Function.Injective Z'.subtype := Z'.injective_subtype
  have hex' : Function.Exact Z'.subtype π := fun x => by
    rw [hex x]; exact ⟨fun ⟨y, hy⟩ => ⟨⟨x, y, hy⟩, rfl⟩, by rintro ⟨⟨_, y, hy⟩, rfl⟩; exact ⟨y, hy⟩⟩
  refine ⟨Z', Module.Dual R (Fin m → R) ⧸ LinearMap.range (tr ψ), Module.Dual R (Fin m → R),
    _, _, _, _, _, _, u₀ ∘ₗ e.toLinearMap, (LinearMap.range (tr ψ)).mkQ,
    ⟨_, P₁, _, _, _, _, ψ, q, inferInstance, inferInstance, inferInstance, inferInstance, hψ, hq,
      ⟨LinearEquiv.refl R _⟩⟩, inferInstance, inferInstance, ?_, Submodule.mkQ_surjective _, ?_,
    fun n => ext_shift_equiv hi hex' hπ n⟩
  · intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hru]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨e.symm y, by simpa using hy⟩
    · rintro ⟨y, hy⟩; exact ⟨e y, hy⟩
  · -- both sides are quotients of `Hom(Z', R)`
    let c : (Z' →ₗ[R] R) →ₗ[R] ExtM R Z R 1 := cl hi hex' hπ
    have hc : Function.Surjective c := cl_surj hi hex' hπ
    let k₀ : (Z' →ₗ[R] R) →ₗ[R] X := e.symm.toLinearMap ∘ₗ (LinearMap.range (tr φ)).mkQ ∘ₗ tr q
    have hk₀ : ∀ f, k₀ f ∈ LinearMap.ker (u₀ ∘ₗ e.toLinearMap) := fun f => by
      change u₀ (e (e.symm _)) = 0
      rw [LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun x => ?_
      change f (q (ψ x)) = 0
      rw [hψ.apply_apply_eq_zero, map_zero]
    let k := k₀.codRestrict _ hk₀
    have hk : Function.Surjective k := by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (e x)
      have hx' : tr ψ w = 0 := by
        have : u₀ (e x) = 0 := hx
        rw [← hw] at this; exact this
      have hker : LinearMap.ker q ≤ LinearMap.ker w := fun y hy => by
        obtain ⟨z, rfl⟩ := (hψ y).1 hy
        exact LinearMap.congr_fun hx' z
      refine ⟨(LinearMap.ker q).liftQ w hker ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap,
        Subtype.ext ?_⟩
      change e.symm ((LinearMap.range (tr φ)).mkQ (tr q _)) = x
      rw [LinearEquiv.symm_apply_eq, ← hw]
      congr 1
      refine LinearMap.ext fun y => ?_
      have h1 : (q.quotKerEquivOfSurjective hq).symm (q y) = Submodule.Quotient.mk y := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change (LinearMap.ker q).liftQ w hker ((q.quotKerEquivOfSurjective hq).symm (q y)) = w y
      rw [h1, Submodule.liftQ_apply]
    have hkk : LinearMap.ker c = LinearMap.ker k := by
      ext f
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
      change cl hi hex' hπ f = 0 ↔ e.symm _ = 0
      rw [cl_eq_zero, LinearEquiv.map_eq_zero_iff]
      change _ ↔ Submodule.Quotient.mk (tr q f) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨H, rfl⟩; exact ⟨H, LinearMap.ext fun y => rfl⟩
      · rintro ⟨H, hH⟩
        refine ⟨H, LinearMap.ext fun ⟨_, y, rfl⟩ => LinearMap.congr_fun hH y⟩
    exact ⟨(c.quotKerEquivOfSurjective hc).symm.trans
      ((Submodule.quotEquivOfEq _ _ hkk).trans (k.quotKerEquivOfSurjective hk))⟩
end transpose

section main
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {W : Type u} [AddCommGroup W] [Module R W] {d : ℕ}

/-- the canonical module has `Ext^c(k, W) ≠ 0` -/
lemma SD.top_ne {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {W : Type u} [AddCommGroup W] [Module R W] {c : ℕ} (h : SD R c W) : ¬ Van0 R (kk R) W c := by
  intro hk
  have := h.fin
  have hd : Deep (R := R) (c + 1) W := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [h.deep i hi, hk]
  have h1 := van_depth h.inj (c + 1) W hd 0 (by omega)
  rw [Van0, Ideal.eq_top_iff_one, mem_annExt_zero] at h1
  have h2 := h1 LinearMap.id
  rw [one_smul] at h2
  exact one_ne_zero (h.endo.inj (a := (1 : R)) (b := 0) fun w => by
    rw [zero_smul, one_smul]; exact LinearMap.congr_fun h2 w)

/-- beyond the height of `p`, `Ext(-, W)` dies at `p` -/
lemma SD.kill (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R) (p : Ideal R) [p.IsPrime]
    {c : ℕ} (hc : p.height = c) (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] {n : ℕ}
    (hn : c < n) : ∃ s ∉ p, s ∈ annExt R N W n := by
  have := h.fin
  have hW' : SD (Localization.AtPrime p) c (LocalizedModule p.primeCompl W) :=
    h.loc p (LocalizedModule.mkLinearMap p.primeCompl W) hd hR hc
  have h1 : algebraMap R (Localization.AtPrime p) 1 ∈
      annExt _ (LocalizedModule p.primeCompl N) (LocalizedModule p.primeCompl W) n := by
    rw [show annExt _ (LocalizedModule p.primeCompl N) (LocalizedModule p.primeCompl W) n = ⊤ from
      hW'.inj _ n hn]
    trivial
  obtain ⟨s, hs⟩ := (loc_ann p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl W) n
    (LocalizedModule.mkLinearMap p.primeCompl N) 1).1 h1
  exact ⟨s, s.2, by simpa using hs⟩

/-- associated primes of a module with `Ext^m(X, W) = 0` for `m ≥ i + 1` have height at most `i` -/
lemma SD.ass_height (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R)
    {X : Type u} [AddCommGroup X] [Module R X] [Module.Finite R X] {i : ℕ}
    (hX : ∀ m, i < m → Van0 R X W m) {p : Ideal R} (hp : p ∈ associatedPrimes R X) :
    p.height ≤ (i : ℕ∞) := by
  have := h.fin
  obtain ⟨hpp, j, hj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p X).1 hp
  obtain ⟨c, hc, -, hcd⟩ := height_nat hd p
  rw [hc]
  by_contra hlt
  have hlt : i < c := by exact_mod_cast not_le.1 hlt
  obtain ⟨s, hs, hsE⟩ := h.kill hd hR p hc (X ⧸ LinearMap.range j) (Nat.lt_succ_self c)
  have h1 := ex_left (Y := W) hj (LinearMap.exact_map_mkQ_range j) (Submodule.mkQ_surjective _) c
  rw [show annExt R X W c = ⊤ from hX c hlt, Ideal.top_mul] at h1
  have h2 := h1 hsE
  have hW' : SD (Localization.AtPrime p) c (LocalizedModule p.primeCompl W) :=
    h.loc p (LocalizedModule.mkLinearMap p.primeCompl W) hd hR hc
  obtain ⟨f, hf⟩ := exists_quot_loc (R := R) p.primeCompl (maximalIdeal (Localization.AtPrime p))
  have hcm : (maximalIdeal (Localization.AtPrime p)).comap (algebraMap R _) = p :=
    IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p
  refine hW'.top_ne ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← map_one (algebraMap R (Localization.AtPrime p))]
  refine (loc_ann p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl W) c f 1).2 ⟨⟨s, hs⟩, ?_⟩
  rw [mul_one, hcm]; exact h2

/-- primes containing the trace ideal have height at least `codim NG(R)` -/
lemma SD.height_ge (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R) {p : Ideal R}
    [hp : p.IsPrime] (hI : traceIdeal R W ≤ p) : codimNG R ≤ p.height := by
  have := h.fin
  obtain ⟨c, hc, -, hcd⟩ := height_nat hd p
  have hW' : SD (Localization.AtPrime p) c (LocalizedModule p.primeCompl W) :=
    h.loc p (LocalizedModule.mkLinearMap p.primeCompl W) hd hR hc
  refine iInf₂_le (⟨p, hp⟩ : PrimeSpectrum R) fun hG => ?_
  have h1 := (hW'.trace_top_iff (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hc]; rfl)
    (loc_deep p (Algebra.linearMap R (Localization.AtPrime p)) hd hc hR)).2 hG
  rw [trace_loc p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl W),
    Ideal.eq_top_iff_one, ← map_one (algebraMap R _), mem_map_loc p.primeCompl] at h1
  obtain ⟨s, hs⟩ := h1
  rw [mul_one] at hs
  exact s.2 (hI hs)

lemma SD.trace_le_ext (h : SD R d W) {T : Type u} [AddCommGroup T] [Module R T]
    (hT : IsTranspose R W T) (n : ℕ) : traceIdeal R W ≤ annExt R T R (n + 1) := by
  rw [trace_eq_stAnn h.endo]
  exact (stAnn_transpose hT).trans (stAnn_le_annExt n)

lemma ann_le_of_ass {E : Type u} [AddCommGroup E] [Module R E] {p : Ideal R}
    (hp : p ∈ associatedPrimes R E) : Module.annihilator R E ≤ p := by
  have := hp.annihilator_le
  rwa [Submodule.annihilator_top] at this

/-- the tower of transposes up to `codim NG(R)` -/
lemma SD.tower (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R) {T : Type u}
    [AddCommGroup T] [Module R T] (hT : IsTranspose R W T) {h' : ℕ} (hh : codimNG R = h') :
    ∀ i ≤ h', ∃ (Z X : Type u) (_ : AddCommGroup Z) (_ : Module R Z) (_ : AddCommGroup X)
      (_ : Module R X), IsTranspose R Z X ∧
      (∀ n, Nonempty (ExtM R Z R (n + 1) ≃ₗ[R] ExtM R T R (n + 1 + i))) ∧
      (∀ m, i < m → Van0 R X W m) ∧ (i = 0 → Nonempty (X ≃ₗ[R] W)) ∧
      (i ≠ 0 → annExt R X W i ≤ stAnn R W) := by
  have := h.fin
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨T, W, _, _, _, _, hT.symm, fun n => ⟨LinearEquiv.refl R _⟩, fun m hm => ?_,
      fun _ => ⟨LinearEquiv.refl R W⟩, fun h => absurd rfl h⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact h.self m
  | succ i ih =>
    intro hi
    obtain ⟨Z, X, _, _, _, _, hZ, hE, hv, h0, h1⟩ := ih (by omega)
    have hXf : Module.Finite R X := hZ.finite
    obtain ⟨Z', X', L, _, _, _, _, _, _, u, v, hZ', hLf, hLp, huv, hvs, ⟨eE⟩, hs⟩ := transpose_step hZ
    -- the kernel vanishes
    have hker : Subsingleton (LinearMap.ker u) := by
      by_contra hne
      rw [not_subsingleton_iff_nontrivial] at hne
      obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (LinearMap.ker u)
      have hpp : p.IsPrime := hp.1
      have a1 := h.ass_height hd hR hv (associatedPrimes.subset_of_injective
        (LinearMap.ker u).injective_subtype hp)
      have a2 : traceIdeal R W ≤ p := by
        refine (h.trace_le_ext hT (0 + i)).trans (le_trans ?_ (ann_le_of_ass hp))
        obtain ⟨e1⟩ := hE 0
        rw [annExt, show 0 + i + 1 = 0 + 1 + i by omega, ← e1.annihilator_eq, eE.annihilator_eq]
      have a3 := (h.height_ge hd hR a2).trans a1
      rw [hh] at a3
      have : h' ≤ i := by exact_mod_cast a3
      omega
    have hui : Function.Injective u := LinearMap.ker_eq_bot.1 (Submodule.subsingleton_iff_eq_bot.1 hker)
    refine ⟨Z', X', _, _, _, _, hZ', fun n => ?_, fun m hm => ?_, fun h => absurd h (by omega),
      fun _ => ?_⟩
    · obtain ⟨e1⟩ := hs n
      obtain ⟨e2⟩ := hE (n + 1)
      rw [show n + 1 + (i + 1) = n + 1 + 1 + i by omega]
      exact ⟨e1.trans e2⟩
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [Van0, shift_ann_proj hui huv hvs m]
      exact hv (m + 1) (by omega)
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · obtain ⟨e⟩ := h0 rfl
        rw [← stAnn_congr e]
        intro a ha
        obtain ⟨H, hH⟩ := (cl_eq_zero hui huv hvs (a • e.toLinearMap)).1
          (by rw [map_smul]; exact mem_annExt.1 ha _)
        refine mem_stAnn_of_proj (P := L) u (e.symm.toLinearMap ∘ₗ H) a (LinearMap.ext fun x => ?_)
        have := LinearMap.congr_fun hH x
        change e.symm (H (u x)) = a • x
        rw [show H (u x) = a • e x from this, map_smul, LinearEquiv.symm_apply_apply]
      · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [shift_ann_proj hui huv hvs i]
        exact h1 (by omega)

/-- the intersection of the primary components of height `h` -/
def heightPart (I : Ideal R) (h : ℕ) : Ideal R :=
  ⨅ (p : PrimeSpectrum R) (_ : p.asIdeal.height = h),
    (I.map (algebraMap R (Localization.AtPrime p.asIdeal))).comap
      (algebraMap R (Localization.AtPrime p.asIdeal))

lemma mem_heightPart {I : Ideal R} {h : ℕ} {a : R} : a ∈ heightPart I h ↔
    ∀ p : PrimeSpectrum R, p.asIdeal.height = h → ∃ s ∉ p.asIdeal, s * a ∈ I := by
  simp only [heightPart, Submodule.mem_iInf, Ideal.mem_comap]
  refine forall₂_congr fun p _ => ?_
  rw [mem_map_loc p.asIdeal.primeCompl]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, s.2, hs⟩, fun ⟨s, h, hs⟩ => ⟨⟨s, h⟩, hs⟩⟩

lemma ass_quot {I : Ideal R} {J : Ideal R} (h : ¬ J ≤ I) :
    ∃ p ∈ associatedPrimes R (R ⧸ I), ∃ b ∈ J, ∀ r, r ∈ p ↔ r * b ∈ I := by
  obtain ⟨a, ha, haI⟩ := Set.not_subset.1 h
  let T : Submodule R (R ⧸ I) := Submodule.map I.mkQ J
  have hT : Nontrivial T := ⟨⟨I.mkQ a, a, ha, rfl⟩, 0, fun h0 =>
    haI ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h0))⟩
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R T
  obtain ⟨hqp, ⟨_, b, hb, rfl⟩, hqb⟩ := isAssociatedPrime_iff.1 hq
  refine ⟨q, associatedPrimes.subset_of_injective T.injective_subtype hq, b, hb, fun r => ?_⟩
  rw [hqb, Submodule.mem_colon_singleton, Submodule.mem_bot, Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero I

lemma ass_ann {E : Type u} [AddCommGroup E] [Module R E] [Module.Finite R E] {p : Ideal R}
    (hp : p ∈ associatedPrimes R (R ⧸ Module.annihilator R E)) : p ∈ associatedPrimes R E := by
  obtain ⟨hpp, x, hx⟩ := isAssociatedPrime_iff.1 hp
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  let T : Submodule R E := LinearMap.range (b • (LinearMap.id : E →ₗ[R] E))
  have hT : Module.annihilator R T = p := by
    ext r
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Module.mem_annihilator, Module.mem_annihilator]
    constructor
    · intro h e
      have := congrArg Subtype.val (h ⟨b • e, e, rfl⟩)
      rw [smul_eq_mul, mul_smul]; exact this
    · rintro h ⟨_, e, rfl⟩
      refine Subtype.ext ?_
      have := h e
      rw [smul_eq_mul, mul_smul] at this; exact this
  refine associatedPrimes.subset_of_injective T.injective_subtype
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R T ?_)
  rw [hT, Ideal.minimalPrimes_eq_subsingleton_self]; rfl

/-- Theorem C, all parts -/
lemma SD.thmC (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R) {T : Type u}
    [AddCommGroup T] [Module R T] (hT : IsTranspose R W T) {h' : ℕ} (hh : codimNG R = h') :
    (∀ p ∈ associatedPrimes R (ExtM R T R (h' + 1)), p.height = h') ∧
    annExt R T R (h' + 1) = heightPart (traceIdeal R W) h' := by
  have := h.fin
  have hTf : Module.Finite R T := hT.finite
  obtain ⟨Z, X, _, _, _, _, hZ, hE, hv, h0, h1⟩ := h.tower hd hR hT hh h' le_rfl
  have hXf : Module.Finite R X := hZ.finite
  obtain ⟨Z', X', L, _, _, _, _, _, _, u, v, hZ', hLf, hLp, huv, hvs, ⟨eE⟩, hs⟩ := transpose_step hZ
  have hX'f : Module.Finite R X' := hZ'.finite
  obtain ⟨e1⟩ := hE 0
  rw [show 0 + 1 + h' = h' + 1 by omega] at e1
  have hass : ∀ p ∈ associatedPrimes R (ExtM R T R (h' + 1)), p.height = h' := fun p hp => by
    have hpp : p.IsPrime := hp.1
    refine le_antisymm ?_ ?_
    · rw [LinearEquiv.AssociatedPrimes.eq (e1.symm.trans eE)] at hp
      exact h.ass_height hd hR hv (associatedPrimes.subset_of_injective
        (LinearMap.ker u).injective_subtype hp)
    · rw [← hh]
      exact h.height_ge hd hR ((h.trace_le_ext hT h').trans (ann_le_of_ass hp))
  refine ⟨hass, le_antisymm (fun a ha => mem_heightPart.2 fun p hp => ?_) fun a ha => ?_⟩
  · obtain ⟨s, hs, hsE⟩ := h.kill hd hR p.asIdeal hp X' (Nat.lt_succ_self h')
    refine ⟨s, hs, ?_⟩
    rw [trace_eq_stAnn h.endo]
    -- multiplication by `a` factors through the image of `u`
    have hak : LinearMap.ker u.rangeRestrict ≤ LinearMap.ker (a • (LinearMap.id : X →ₗ[R] X)) := by
      intro x hx
      have hx' : x ∈ LinearMap.ker u := by rwa [LinearMap.ker_rangeRestrict] at hx
      obtain ⟨y, hy⟩ := (e1.symm.trans eE).surjective ⟨x, hx'⟩
      have h2 : a • y = 0 := Module.mem_annihilator.1 ha y
      have h3 := congrArg (fun y => ((e1.symm.trans eE) y : X)) h2
      simp only [map_smul, hy, map_zero] at h3
      exact h3
    let B := LinearMap.range u
    let g : B →ₗ[R] X := (LinearMap.ker u.rangeRestrict).liftQ _ hak ∘ₗ
      (u.rangeRestrict.quotKerEquivOfSurjective u.surjective_rangeRestrict).symm.toLinearMap
    have hg : g ∘ₗ u.rangeRestrict = a • LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have h1 : (u.rangeRestrict.quotKerEquivOfSurjective u.surjective_rangeRestrict).symm
          (u.rangeRestrict x) = Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change (LinearMap.ker u.rangeRestrict).liftQ _ hak
        ((u.rangeRestrict.quotKerEquivOfSurjective u.surjective_rangeRestrict).symm
          (u.rangeRestrict x)) = _
      rw [h1, Submodule.liftQ_apply]
    have hBi : Function.Injective B.subtype := B.injective_subtype
    have hBe : Function.Exact B.subtype v := fun x => by
      rw [huv x]; exact ⟨fun ⟨y, hy⟩ => ⟨⟨x, y, hy⟩, rfl⟩, by rintro ⟨⟨_, y, hy⟩, rfl⟩; exact ⟨y, hy⟩⟩
    rcases Nat.eq_zero_or_pos h' with rfl | hpos
    · obtain ⟨e⟩ := h0 rfl
      rw [← stAnn_congr e]
      obtain ⟨H, hH⟩ := (cl_eq_zero hBi hBe hvs (s • (e.toLinearMap ∘ₗ g))).1
        (by rw [map_smul]; exact mem_annExt.1 hsE _)
      refine mem_stAnn_of_proj (P := L) u (e.symm.toLinearMap ∘ₗ H) _ (LinearMap.ext fun x => ?_)
      have h2 := LinearMap.congr_fun hH (u.rangeRestrict x)
      have h3 := LinearMap.congr_fun hg x
      change H (u x) = s • e (g (u.rangeRestrict x)) at h2
      change g (u.rangeRestrict x) = a • x at h3
      change e.symm (H (u x)) = (s * a) • x
      rw [h2, h3, map_smul, LinearEquiv.symm_apply_apply, mul_smul]
    · obtain ⟨n, rfl⟩ : ∃ k, h' = k + 1 := ⟨h' - 1, by omega⟩
      refine h1 (by omega) (factor_left (Y := W) u.rangeRestrict g a hg ?_)
      rw [← shift_ann_proj hBi hBe hvs n]
      exact hsE
  · by_contra hne
    let E := ExtM R T R (h' + 1)
    let U : Submodule R E := LinearMap.range (a • (LinearMap.id : E →ₗ[R] E))
    have hU : Nontrivial U := by
      by_contra hU
      rw [not_nontrivial_iff_subsingleton] at hU
      exact hne (mem_annExt.2 fun e => congrArg Subtype.val
        (Subsingleton.elim (⟨a • e, e, rfl⟩ : U) 0))
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R U
    have hp' := associatedPrimes.subset_of_injective U.injective_subtype hp
    obtain ⟨s, hs, hsa⟩ := mem_heightPart.1 ha ⟨p, hp.1⟩ (hass p hp')
    refine hs (ann_le_of_ass hp (Module.mem_annihilator.2 ?_))
    rintro ⟨_, e, rfl⟩
    refine Subtype.ext ?_
    have := mem_annExt.1 (h.trace_le_ext hT h' hsa) e
    rw [mul_smul] at this; exact this

lemma SD.thmC_iff (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R) {T : Type u}
    [AddCommGroup T] [Module R T] (hT : IsTranspose R W T) {h' : ℕ} (hh : codimNG R = h') :
    traceIdeal R W = annExt R T R (h' + 1) ↔
      ∀ p ∈ associatedPrimes R (R ⧸ traceIdeal R W), p.height = h' := by
  have hTf : Module.Finite R T := hT.finite
  obtain ⟨h1, h2⟩ := h.thmC hd hR hT hh
  constructor
  · intro hE p hp
    rw [hE] at hp
    exact h1 p (ass_ann hp)
  · intro H
    refine le_antisymm (h.trace_le_ext hT h') ?_
    by_contra hne
    obtain ⟨p, hp, b, hb, hpb⟩ := ass_quot hne
    rw [h2] at hb
    obtain ⟨s, hs, hsb⟩ := mem_heightPart.1 hb ⟨p, hp.1⟩ (H p hp)
    exact hs ((hpb s).2 hsb)

/-- **Theorem C.** Let `h = codim NG(R)` be finite and `T` any Auslander transpose of `ω`. All
associated primes of `Ext^{h+1}(T, R)` have height `h`; its annihilator is the intersection of the
height-`h` primary components of `tr ω`; and Question 2.16 (2) has the answer yes for `R` exactly when
every associated prime of `R / tr ω` has height `h`. -/
theorem theoremC (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) {T : Type u}
    [AddCommGroup T] [Module R T] (hT : IsTranspose R W T) {h : ℕ} (hh : codimNG R = h) :
    (∀ p ∈ associatedPrimes R (ExtM R T R (h + 1)), p.height = h) ∧
    annExt R T R (h + 1) = heightPart (traceIdeal R W) h ∧
    (traceIdeal R W = annExt R T R (h + 1) ↔
      ∀ p ∈ associatedPrimes R (R ⧸ traceIdeal R W), p.height = h) := by
  have hs := sd_of_canonical hd hCM hW
  have hR := deep_of_isCM hd hCM
  obtain ⟨h1, h2⟩ := hs.thmC hd hR hT hh
  exact ⟨h1, h2, hs.thmC_iff hd hR hT hh⟩

/-- if `R` is Gorenstein at all primes of height less than `d`, both parts have the answer yes -/
theorem lowDim (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (H : ∀ p : PrimeSpectrum R, p.asIdeal.height < d → IsGor (Localization.AtPrime p.asIdeal)) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)) ∧
    ∀ h : ℕ, codimNG R = h → ∀ (T : Type u) [AddCommGroup T] [Module R T], IsTranspose R W T →
      traceIdeal R W = annExt R T R (h + 1) := by
  have hs := sd_of_canonical hd hCM hW
  have hR := deep_of_isCM hd hCM
  have hge : (d : ℕ∞) ≤ codimNG R := le_iInf₂ fun p hp => not_lt.1 fun hlt => hp (H p hlt)
  have hass : ∀ p ∈ associatedPrimes R (R ⧸ traceIdeal R W), p.height = d ∧ codimNG R = d :=
    fun p hp => by
      have hpp : p.IsPrime := hp.1
      have h1 : traceIdeal R W ≤ p := by
        have := ann_le_of_ass hp
        rwa [Ideal.annihilator_quotient] at this
      obtain ⟨c, hc, -, hcd⟩ := height_nat hd p
      have h2 := hs.height_ge hd hR h1
      have h3 : p.height ≤ d := by rw [hc]; exact_mod_cast hcd
      exact ⟨le_antisymm h3 (hge.trans h2), le_antisymm (h2.trans h3) hge⟩
  refine ⟨corollaryB1 hd hCM hW fun p hp hpm => absurd ?_ hpm, fun h hh T _ _ hT =>
    (hs.thmC_iff hd hR hT hh).2 fun p hp => ?_⟩
  · by_contra hne
    have hpp := p.2
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne (le_maximalIdeal p.2.ne_top) hne)
    have h2 : (maximalIdeal R).height = d := by
      have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [hd] at this; exact_mod_cast this
    rw [(hass p.asIdeal hp).1, h2] at h1
    have h3 : d + 1 ≤ d := by exact_mod_cast h1
    omega
  · rw [(hass p hp).1, ← (hass p hp).2, hh]
end main
end TRACE216
