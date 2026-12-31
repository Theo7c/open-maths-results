import CRIT.Prime
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.Regular

/-! What the definition of a canonical module gives: the homotheties `R → End W` are bijective,
`W` has no higher self-extensions, and `Ext^i(N, W) = 0` for all finitely generated `N`, `i > d`. -/

open CategoryTheory Abelian IsLocalRing Pointwise

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section
variable {R : Type u} [CommRing R]

/-- the connecting map, second variable -/
noncomputable def coδ {K F N : Type u} (Y : Type u) [AddCommGroup K] [Module R K] [AddCommGroup F]
    [Module R F] [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]
    {i : K →ₗ[R] F} {q : F →ₗ[R] N} (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (n : ℕ) : ExtM R Y N n →ₗ[R] ExtM R Y K (n + 1) where
  toFun e := e.comp (sc_exact hi hex hq).extClass rfl
  map_add' a b := Ext.add_comp _ _ _ _
  map_smul' r a := Ext.smul_comp _ _ _ _

/-- the connecting map, first variable -/
noncomputable def conδ {K F N : Type u} (Y : Type u) [AddCommGroup K] [Module R K] [AddCommGroup F]
    [Module R F] [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module R Y]
    {i : K →ₗ[R] F} {q : F →ₗ[R] N} (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (n : ℕ) : ExtM R K Y n →ₗ[R] ExtM R N Y (n + 1) where
  toFun e := (sc_exact hi hex hq).extClass.comp e (add_comm 1 n)
  map_add' a b := Ext.comp_add _ _ _ _
  map_smul' r a := Ext.comp_smul _ _ _ _

/-- subadditivity of length -/
lemma length_le_add {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) :
    Module.length R B ≤ Module.length R A + Module.length R C := by
  rw [Module.length_eq_add_of_exact (LinearMap.range f).subtype g.rangeRestrict
    (LinearMap.range f).injective_subtype g.surjective_rangeRestrict (by
      intro x
      rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict, LinearMap.mem_ker, h x]
      simp)]
  exact add_le_add (Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict)
    (Module.length_le_of_injective (LinearMap.range g).subtype (LinearMap.range g).injective_subtype)

variable [IsNoetherianRing R] [IsLocalRing R]

lemma homlen {W : Type u} [AddCommGroup W] [Module R W]
    (h : Module.length R (kk R →ₗ[R] W) ≤ 1) {N : Type u} [AddCommGroup N] [Module R N]
    (hN : IsFiniteLength R N) : Module.length R (N →ₗ[R] W) ≤ Module.length R N := by
  induction hN with
  | of_subsingleton => rw [Module.length_eq_zero]; exact bot_le
  | @of_simple_quotient M _ _ N _ _ ih =>
    have h1 : Module.length R ((M ⧸ N) →ₗ[R] W) ≤ 1 := by
      obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (inferInstance : IsSimpleModule R (M ⧸ N))
      rw [eq_maximalIdeal hm] at e
      rwa [(LinearEquiv.congrLeft W R e).length_eq]
    have h2 : Module.length R (M ⧸ N) = 1 := Module.length_eq_one R (M ⧸ N)
    have h3 : Function.Exact (LinearMap.lcomp R W N.mkQ) (LinearMap.lcomp R W N.subtype) := by
      intro f
      constructor
      · intro hf
        refine ⟨N.liftQ f fun x hx => ?_, by ext; simp⟩
        exact LinearMap.congr_fun hf ⟨x, hx⟩
      · rintro ⟨g, rfl⟩
        ext x
        change g (N.mkQ x) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 x.2, map_zero]
    refine (length_le_add _ _ h3).trans ?_
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N), h2, add_comm]
    exact add_le_add ih h1

/-- `N` finitely generated with support in the closed point -/
def SuppM (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∀ p ∈ Module.support R N, p.asIdeal = maximalIdeal R

lemma van_suppM {N Y : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N] [AddCommGroup Y]
    [Module R Y] (hN : SuppM (R := R) N) {n : ℕ} (h : Van0 R (kk R) Y n) : Van0 R N Y n :=
  van_filt n N fun p hp => by rw [hN p hp]; exact h

lemma exists_kk_emb {N : Type u} [AddCommGroup N] [Module R N] [Nontrivial N]
    (hN : SuppM (R := R) N) : ∃ j : kk R →ₗ[R] N, Function.Injective j := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R N
  obtain ⟨hpp, j, hj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p N).1 hp
  have h1 := hN ⟨p, hpp⟩ (Module.support_subset_of_injective j hj (by
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]))
  have h1 : p = maximalIdeal R := h1
  subst h1
  exact ⟨j, hj⟩

/-- `Ext^d(-, W)` is faithful on modules of finite length -/
lemma ann_ext_faithful {W : Type u} [AddCommGroup W] [Module R W] {d : ℕ}
    (hinj : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Van0 R N W (d + 1))
    (hdeep : Deep (R := R) d W) (hk : ¬ Van0 R (kk R) W d)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N] (hN : SuppM (R := R) N) :
    annExt R N W d ≤ Module.annihilator R N := by
  intro a ha
  let m : N →ₗ[R] N := a • LinearMap.id
  let A := LinearMap.range m
  have hA : SuppM (R := R) A := fun p hp =>
    hN p (Module.support_subset_of_injective A.subtype A.injective_subtype hp)
  have hK : SuppM (R := R) (LinearMap.ker m) := fun p hp =>
    hN p (Module.support_subset_of_injective _ (LinearMap.ker m).injective_subtype hp)
  -- `Ext^d(A, W) = 0`
  have h1 : Van0 R A W d := by
    rw [van0_iff]
    have hz : ∀ e : ExtM R A W d, e = 0 := fun e => by
      have hs := sc_exact A.injective_subtype (LinearMap.exact_subtype_mkQ A) A.mkQ_surjective
      have hv := van0_iff.1 (hinj (N ⧸ A))
      obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₁ hs (ModuleCat.of R W) e (add_comm 1 d)
        (Subsingleton.elim (α := ExtM R (N ⧸ A) W (d + 1)) _ _)
      have h2 : (Ext.mk₀ (ModuleCat.ofHom m.rangeRestrict)).comp e (zero_add d) = 0 := by
        have h3 : a • e' = 0 := mem_annExt.1 ha e'
        rw [← he', ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add d) (by omega), Ext.mk₀_comp_mk₀,
          show ModuleCat.ofHom m.rangeRestrict ≫ (sc A.subtype A.mkQ (LinearMap.exact_subtype_mkQ A)).f
            = a • 𝟙 (ModuleCat.of R N) from rfl, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp, h3]
      have hs' := sc_exact (LinearMap.ker m).injective_subtype
        (i := (LinearMap.ker m).subtype) (q := m.rangeRestrict) (by
          intro x
          rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict]; simp) m.surjective_rangeRestrict
      cases d with
      | zero =>
        obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
        rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at h2
        rw [Ext.mk₀_eq_zero_iff]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        obtain ⟨y, rfl⟩ := m.surjective_rangeRestrict x
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) y
      | succ d =>
        obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hs' (ModuleCat.of R W) e h2 (add_comm 1 d)
        have := van0_iff.1 (van_suppM hK (hdeep d (Nat.lt_succ_self d)))
        rw [← hx, Subsingleton.elim (α := ExtM R (LinearMap.ker m) W d) x 0, Ext.comp_zero]
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  -- so `A = 0`
  have h2 : Subsingleton A := by
    by_contra hne
    rw [not_subsingleton_iff_nontrivial] at hne
    obtain ⟨j, hj⟩ := exists_kk_emb hA
    have h3 := ex_left (Y := W) hj (LinearMap.exact_map_mkQ_range j) (Submodule.mkQ_surjective _) d
    rw [show annExt R A W d = ⊤ from h1, show annExt R (A ⧸ LinearMap.range j) W (d + 1) = ⊤ from
      hinj _, Ideal.top_mul, top_le_iff] at h3
    exact hk h3
  rw [Module.mem_annihilator]
  intro x
  exact congrArg Subtype.val (Subsingleton.elim (⟨m x, x, rfl⟩ : A) 0)

lemma finite_length_of_suppM {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : SuppM (R := R) N) : IsFiniteLength R N := by
  have hsimple : IsSimpleModule R (kk R) := isSimpleModule_iff_isCoatom.2
    (Ideal.isMaximal_def.1 inferInstance)
  have h1 : Module.length R (kk R) ≠ ⊤ := by rw [Module.length_eq_one]; exact ENat.one_ne_top
  rw [← Module.length_ne_top_iff]
  revert hN
  induction (inferInstance : Module.Finite R N) using
      IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => intro _; rw [Module.length_eq_zero]; exact ENat.zero_ne_top
  | quotient N p e =>
    intro h
    have : p.asIdeal = maximalIdeal R := h p (by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient])
    rw [e.length_eq]
    change Module.length R (R ⧸ p.asIdeal) ≠ ⊤
    rw [this]; exact h1
  | exact N₁ N₂ N₃ f g hf hg hfg h1 h3 =>
    intro h
    rw [Module.length_eq_add_of_exact f g hf hg hfg]
    rw [Ne, ENat.add_eq_top, not_or]
    exact ⟨h1 fun p hp => h p (Module.support_subset_of_injective f hf hp),
      h3 fun p hp => h p (Module.support_subset_of_surjective g hg hp)⟩

lemma suppM_of_dim {A : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A]
    (hdim : Module.supportDim R A ≤ ((0 : ℕ) : WithBot ℕ∞)) : SuppM (R := R) A := by
  intro p hp
  by_contra hne
  have hlt : p < closedPoint R := lt_of_le_of_ne (le_maximalIdeal p.2.ne_top) fun h =>
    hne (congrArg PrimeSpectrum.asIdeal h)
  have hm : closedPoint R ∈ Module.support R A := Module.mem_support_mono hlt.le hp
  have h0 : Order.krullDim (Module.support R A) ≤ 0 := by exact_mod_cast hdim
  have h1 := Order.krullDim_nonpos_iff_forall_isMax.1 h0 ⟨p, hp⟩
  exact absurd (h1 (b := ⟨closedPoint R, hm⟩) hlt.le) (not_le_of_gt hlt)

lemma supportDim_step {A : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A] {x : R}
    (hrA : IsSMulRegular A x) (hx : x ∈ maximalIdeal R) {t : ℕ}
    (hdim : Module.supportDim R A ≤ ((t + 1 : ℕ) : WithBot ℕ∞)) :
    Module.supportDim R (A ⧸ x • (⊤ : Submodule R A)) ≤ (t : WithBot ℕ∞) := by
  rcases subsingleton_or_nontrivial A with hA0 | hA0
  · have : Subsingleton (A ⧸ x • (⊤ : Submodule R A)) := inferInstance
    rw [Module.supportDim_eq_bot_of_subsingleton]; exact bot_le
  have h2 := Module.supportDim_quotSMulTop_succ_eq_supportDim hrA hx
  rw [← h2] at hdim
  have h3 : Module.supportDim R (QuotSMulTop x A) + 1 ≤ (t : WithBot ℕ∞) + 1 := by exact_mod_cast hdim
  generalize Module.supportDim R (QuotSMulTop x A) = D at h3
  change D ≤ _
  induction D using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe D =>
    have h4 : D + 1 ≤ (t : ℕ∞) + 1 := by exact_mod_cast h3
    exact_mod_cast (ENat.add_le_add_iff_right ENat.one_ne_top).1 h4

/-- the inductive argument for `R → End W` -/
lemma end_surj {W0 : Type u} [AddCommGroup W0] [Module R W0] {d : ℕ}
    (hinj : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Van0 R N W0 (d + 1))
    (hdeep : Deep (R := R) d W0) (hk : ¬ Van0 R (kk R) W0 d) (t : ℕ) :
    ∀ (i : ℕ) (_ : i + t = d) (A W : Type u) [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
      [Module.Finite R W] (π : R →ₗ[R] A) (_ : Function.Surjective π)
      (_ : ∀ a, π a = 0 → ∀ w : W, a • w = 0) (_ : Deep (R := R) t A) (_ : Deep (R := R) t W)
      (_ : Module.length R (ExtM R (kk R) W t) ≤ 1) (_ : Module.supportDim R A ≤ t)
      (s : W →ₗ[R] ExtM R A W0 i) (_ : Function.Surjective s) (_ : ∀ n, i < n → Van0 R A W0 n),
      ∀ e : W →ₗ[R] W, ∃ a : R, ∀ w, e w = a • w := by
  induction t with
  | zero =>
    intro i hi A W _ _ _ _ _ π hπ hAW hA hW hlen hdim s hs hv e
    obtain rfl : i = d := by omega
    have hAf : Module.Finite R A := Module.Finite.of_surjective π hπ
    have hAs : SuppM (R := R) A := suppM_of_dim hdim
    have hWs : SuppM (R := R) W := fun p hp => hAs p (by
      rw [Module.mem_support_iff_of_finite] at hp ⊢
      refine le_trans (fun a ha => ?_) hp
      exact Module.mem_annihilator.2 (hAW a (by
        have := Module.mem_annihilator.1 ha (π 1)
        rwa [← map_smul, smul_eq_mul, mul_one] at this)))
    have hk1 : Module.length R (kk R →ₗ[R] W) ≤ 1 := by
      let E : ExtM R (kk R) W 0 ≃ₗ[R] (kk R →ₗ[R] W) :=
        (Ext.linearEquiv₀ (R := R)).trans ModuleCat.homLinearEquiv
      rwa [← E.length_eq]
    have hAl := finite_length_of_suppM hAs
    have hWl := finite_length_of_suppM hWs
    -- `R/ker π = A → End W` is injective
    have hann : ∀ a, (∀ w : W, a • w = 0) → π a = 0 := fun a ha => by
      have h1 : a ∈ annExt R A W0 i := mem_annExt.2 fun e => by
        obtain ⟨w, rfl⟩ := hs e
        rw [← map_smul, ha, map_zero]
      have h2 := Module.mem_annihilator.1 (ann_ext_faithful hinj hdeep hk hAs h1) (π 1)
      rwa [← map_smul, smul_eq_mul, mul_one] at h2
    let Φ : R →ₗ[R] (W →ₗ[R] W) := LinearMap.toSpanSingleton R _ LinearMap.id
    have hΦ : ∀ a w, Φ a w = a • w := fun a w => by simp [Φ]
    have hker : LinearMap.ker π = LinearMap.ker Φ := by
      ext a
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      constructor
      · intro h; ext w; rw [hΦ, hAW a h]; rfl
      · intro h; exact hann a fun w => by rw [← hΦ, h]; rfl
    have e1 : (LinearMap.range Φ) ≃ₗ[R] A :=
      Φ.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ
        π.quotKerEquivOfSurjective hπ
    -- length count
    have l1 : Module.length R (W →ₗ[R] W) ≤ Module.length R W := homlen hk1 hWl
    have l2 : Module.length R W ≤ Module.length R A := by
      refine le_trans ?_ (homlen hk1 hAl)
      refine Module.length_le_of_surjective (LinearMap.applyₗ (R := R) (M₂ := W) (π 1)) fun w => ?_
      let g : R →ₗ[R] W := LinearMap.toSpanSingleton R W w
      have hg : LinearMap.ker π ≤ LinearMap.ker g := fun a ha => by simpa [g] using hAW a ha w
      refine ⟨(LinearMap.ker π).liftQ g hg ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
      have h1 : (π.quotKerEquivOfSurjective hπ).symm (π 1) = Submodule.Quotient.mk 1 := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change (LinearMap.ker π).liftQ g hg ((π.quotKerEquivOfSurjective hπ).symm (π 1)) = w
      rw [h1, Submodule.liftQ_apply]
      simp [g]
    have hE : IsFiniteLength R (W →ₗ[R] W) := by
      rw [← Module.length_ne_top_iff] at hAl ⊢
      exact ne_top_of_le_ne_top hAl (l1.trans l2)
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hE
    have htop : LinearMap.range Φ = ⊤ := by
      by_contra hne
      have := Submodule.length_lt hne
      rw [e1.length_eq] at this
      exact absurd (l1.trans l2) (not_le.2 this)
    obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 htop e
    exact ⟨a, fun w => by rw [← ha, hΦ]⟩
  | succ t ih =>
    intro i hi A W _ _ _ _ _ π hπ hAW hA hW hlen hdim s hs hv
    have hAf : Module.Finite R A := Module.Finite.of_surjective π hπ
    -- a common regular element
    have hAW2 : Deep (R := R) (t + 1) (A × W) := fun n hn => by
      have := co_mid (Y := kk R) (i := LinearMap.inl R A W) (q := LinearMap.snd R A W)
        LinearMap.inl_injective (by intro x; simp [Prod.ext_iff, eq_comm]) LinearMap.snd_surjective n
      rwa [show annExt R (kk R) A n = ⊤ from hA n hn, show annExt R (kk R) W n = ⊤ from hW n hn,
        Ideal.top_mul, top_le_iff] at this
    obtain ⟨x, hx, hr⟩ := hAW2.step
    have hrA : IsSMulRegular A x := fun a b h => by
      have := @hr (a, 0) (b, 0) (Prod.ext h (by simp))
      exact congrArg Prod.fst this
    have hrW : IsSMulRegular W x := fun a b h => by
      have := @hr (0, a) (0, b) (Prod.ext (by simp) h)
      exact congrArg Prod.snd this
    obtain ⟨a1, a2, a3⟩ := smul_seq hrA
    obtain ⟨w1, w2, w3⟩ := smul_seq hrW
    have hv0 : Van0 R A W0 (i + 1) := hv _ (Nat.lt_succ_self i)
    -- the new surjection
    have hsδ : Function.Surjective (conδ W0 a1 a2 a3 i) := fun e => by
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ (sc_exact a1 a2 a3) (ModuleCat.of R W0) e
        (by have := van0_iff.1 hv0; exact Subsingleton.elim (α := ExtM R A W0 (i + 1)) _ _) (add_comm 1 i)
      exact ⟨x, hx⟩
    have hkill : ∀ e : ExtM R (A ⧸ x • (⊤ : Submodule R A)) W0 (i + 1), x • e = 0 := fun e => by
      refine mem_annExt.1 (ann_le_annExt_left (i + 1) (Module.mem_annihilator.2 fun m => ?_)) e
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
    let s' : (W ⧸ x • (⊤ : Submodule R W)) →ₗ[R] ExtM R (A ⧸ x • (⊤ : Submodule R A)) W0 (i + 1) :=
      (x • (⊤ : Submodule R W)).liftQ (conδ W0 a1 a2 a3 i ∘ₗ s) (by
        intro w hw
        obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
        rw [LinearMap.mem_ker, map_smul, hkill])
    have hs' : Function.Surjective s' := fun e => by
      obtain ⟨e1, rfl⟩ := hsδ e
      obtain ⟨w, rfl⟩ := hs e1
      exact ⟨Submodule.Quotient.mk w, rfl⟩
    have hlen' : Module.length R (ExtM R (kk R) (W ⧸ x • (⊤ : Submodule R W)) t) ≤ 1 := by
      refine le_trans (Module.length_le_of_injective (coδ (kk R) w1 w2 w3 t) ?_) hlen
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro e he
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (kk R)) (sc_exact w1 w2 w3) e rfl he
      have := van0_iff.1 (hW t (Nat.lt_succ_self t))
      rw [← hy, Subsingleton.elim (α := ExtM R (kk R) W t) y 0, Ext.zero_comp]
    have key := ih (i + 1) (by omega) (A ⧸ x • (⊤ : Submodule R A)) (W ⧸ x • (⊤ : Submodule R W))
      (Submodule.mkQ _ ∘ₗ π) (a3.comp hπ) (fun a ha w => by
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_smul_pointwise_iff_exists] at ha
        obtain ⟨b, -, hb⟩ := ha
        obtain ⟨b, rfl⟩ := hπ b
        have h0 := hAW (a - x * b) (by rw [map_sub, ← hb, ← smul_eq_mul, map_smul, sub_self]) w
        rw [sub_smul, sub_eq_zero] at h0
        rw [← map_smul, h0, mul_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul _ _ _ trivial)
      (hA.quot hrA) (hW.quot hrW) hlen' (by
        exact supportDim_step hrA hx hdim) s' hs' (fun n hn => by
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have := ex_right (Y := W0) a1 a2 a3 n
        rwa [show annExt R A W0 n = ⊤ from hv n (by omega),
          show annExt R A W0 (n + 1) = ⊤ from hv _ (by omega), Ideal.top_mul, top_le_iff] at this)
    -- `End W = R + x End W`
    let Φ : R →ₗ[R] (W →ₗ[R] W) := LinearMap.toSpanSingleton R _ LinearMap.id
    have hle : (⊤ : Submodule R (W →ₗ[R] W)) ≤ LinearMap.range Φ ⊔ Ideal.span {x} • ⊤ := by
      intro e _
      obtain ⟨a, ha⟩ := key ((x • (⊤ : Submodule R W)).mapQ _ e (by
        intro w hw
        obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
        rw [Submodule.mem_comap, map_smul]
        exact Submodule.smul_mem_pointwise_smul _ _ _ trivial))
      obtain ⟨k, hk⟩ := lift_ker w1 w2 (e - a • LinearMap.id) fun w => by
        have := ha (Submodule.Quotient.mk w)
        rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
          ← Submodule.Quotient.mk_sub] at this
        exact this
      have : e = Φ a + x • k := by
        ext w
        have := hk w
        simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sub_apply] at this
        simp [Φ, this]
      rw [this]
      exact Submodule.add_mem_sup ⟨a, rfl⟩
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial)
    have htop : LinearMap.range Φ = ⊤ := top_le_iff.1
      (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact (Ideal.span_singleton_le_iff_mem _).2 hx) hle)
    intro e
    obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 htop e
    exact ⟨a, fun w => by rw [← ha]; simp [Φ]⟩

/-- the properties of a canonical module that the criteria use -/
structure SD (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) (W : Type u) [AddCommGroup W]
    [Module R W] : Prop where
  fin : Module.Finite R W
  endo : EndIso R W
  self : ∀ n, Van0 R W W (n + 1)
  inj : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], ∀ i, c < i → Van0 R N W i
  deep : Deep (R := R) c W

lemma deep_of_isCM {d : ℕ} (hd : ringKrullDim R = d) (h : IsCM R) : Deep (R := R) d R := by
  obtain ⟨rs, hm, hr, hl⟩ := h
  rw [hd] at hl
  have hl : rs.length = d := by exact_mod_cast hl
  intro i hi
  rw [van0_iff]
  refine ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) (ModuleCat.of R (kk R)) ?_
    (ModuleCat.of R R) ?_ rs hm hr i (by omega)
  · rw [Module.support_eq_zeroLocus]
    change PrimeSpectrum.zeroLocus ((Module.annihilator R (R ⧸ maximalIdeal R) : Ideal R) : Set R) ⊆ _
    rw [Ideal.annihilator_quotient]
  · change maximalIdeal R • (⊤ : Submodule R R) < ⊤
    rw [smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.2 (maximalIdeal.isMaximal R).ne_top

lemma exists_surj_ext0 (W : Type u) [AddCommGroup W] [Module R W] :
    ∃ s : W →ₗ[R] ExtM R R W 0, Function.Surjective s := by
  let e : ExtM R R W 0 ≃ₗ[R] (R →ₗ[R] W) :=
    (Ext.linearEquiv₀ (R := R) (X := ModuleCat.of R R) (Y := ModuleCat.of R W)).trans
      ModuleCat.homLinearEquiv
  exact ⟨((LinearMap.ringLmapEquivSelf R R W).symm.trans e.symm).toLinearMap,
    ((LinearMap.ringLmapEquivSelf R R W).symm.trans e.symm).surjective⟩

/-- a canonical module has these properties -/
theorem sd_of_canonical {d : ℕ} (hd : ringKrullDim R = d) (hCM : IsCM R) {W : Type u} [AddCommGroup W]
    [Module R W] (hW : IsCanonical R d W) : SD R d W := by
  obtain ⟨hfin, ⟨E⟩, hv⟩ := hW
  let E : ExtM R (kk R) W d ≃ₗ[R] kk R := E
  have hv : ∀ i, i ≠ d → Van0 R (kk R) W i := fun i hi => van0_iff.2 (hv i hi)
  have hinj : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], ∀ i, d < i →
      Van0 R N W i := fun N _ _ _ i hi => van_above (fun i hi => hv i (by omega)) N hi
  have hdeep : Deep (R := R) d W := fun i hi => hv i (by omega)
  have hk : ¬ Van0 R (kk R) W d := fun h => by
    have := van0_iff.1 h
    exact not_subsingleton (kk R) E.symm.toEquiv.subsingleton
  have hself := van_depth hinj d W hdeep
  refine ⟨hfin, ⟨?_, ?_⟩, fun n => hself _ (by omega), hinj, hdeep⟩
  · intro a b hab
    rw [← sub_eq_zero]
    have h1 : ∀ w : W, (a - b) • w = 0 := fun w => by
      rw [sub_smul, sub_eq_zero]; exact LinearMap.congr_fun hab w
    have h2 : a - b ∈ (⨅ i : ℕ, maximalIdeal R ^ i : Ideal R) := by
      rw [Ideal.mem_iInf]
      intro k
      have hs : SuppM (R := R) (R ⧸ maximalIdeal R ^ k) := fun p hp => by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] at hp
        exact le_antisymm (le_maximalIdeal p.2.ne_top) (p.2.le_of_pow_le hp)
      have := ann_ext_faithful (fun N _ _ _ => hinj N _ (Nat.lt_succ_self d)) hdeep hk hs
        (ann_le_annExt_right d (Module.mem_annihilator.2 h1))
      rwa [Ideal.annihilator_quotient] at this
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at h2
  · intro e
    obtain ⟨s, hs⟩ := exists_surj_ext0 (R := R) W
    obtain ⟨a, ha⟩ := end_surj (fun N _ _ _ => hinj N _ (Nat.lt_succ_self d)) hdeep hk d 0 (by omega)
      R W LinearMap.id Function.surjective_id (fun a ha w => by
        have : a = 0 := ha
        rw [this, zero_smul]) (deep_of_isCM hd hCM) hdeep (by
        rw [E.length_eq]
        have hsimple : IsSimpleModule R (kk R) := isSimpleModule_iff_isCoatom.2
          (Ideal.isMaximal_def.1 inferInstance)
        exact (Module.length_eq_one R (kk R)).le) (by
        rw [Module.supportDim_self_eq_ringKrullDim, hd]) s hs (fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact van0_projective m) e
    exact ⟨a, LinearMap.ext fun w => (ha w).symm⟩

end
end TRACE216
