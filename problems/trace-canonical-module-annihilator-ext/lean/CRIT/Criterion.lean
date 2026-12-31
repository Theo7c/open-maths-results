import CRIT.ThmC

/-! A checkable criterion for a canonical module: a regular sequence `θ` on `R` and `W` and dual bases
of `R / θ` and `W / θ` over a coefficient field. -/

open CategoryTheory Abelian IsLocalRing Pointwise RingTheory.Sequence

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section ext
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- lifting homomorphisms lifts classes in the top degree -/
lemma ext_surj {J A : Type u} [AddCommGroup J] [Module R J] [AddCommGroup A] [Module R A] (j : J →ₗ[R] A)
    (θ : List R) : (∀ t ∈ θ, ∀ x : J, t • x = 0) → ∀ (W : Type u) [AddCommGroup W] [Module R W],
      IsWeaklyRegular W θ →
      (∀ f : J →ₗ[R] W ⧸ (Ideal.ofList θ • ⊤ : Submodule R W), ∃ F : A →ₗ[R] _, F ∘ₗ j = f) →
      ∀ e : ExtM R J W θ.length, ∃ e' : ExtM R A W θ.length,
        (Ext.mk₀ (ModuleCat.ofHom j)).comp e' (zero_add _) = e := by
  induction θ with
  | nil =>
    intro _ W _ _ _ h e
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
    have hbot : (Ideal.ofList ([] : List R) • ⊤ : Submodule R W) = ⊥ := by simp
    let E := Submodule.quotEquivOfEqBot _ hbot
    obtain ⟨F, hF⟩ := h (E.symm.toLinearMap ∘ₗ f.hom)
    refine ⟨Ext.mk₀ (ModuleCat.ofHom (E.toLinearMap ∘ₗ F)), ?_⟩
    erw [Ext.mk₀_comp_mk₀]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 := LinearMap.congr_fun hF x
    change F (j x) = E.symm (f.hom x) at h1
    change E (F (j x)) = f.hom x
    rw [h1, LinearEquiv.apply_symm_apply]
  | cons r θ ih =>
    intro hJ W _ _ hW h e
    obtain ⟨hr, hW'⟩ := (isWeaklyRegular_cons_iff W r θ).1 hW
    obtain ⟨h1, h2, h3⟩ := smul_seq hr
    have hre : e.comp (Ext.mk₀ (ModuleCat.ofHom (r • (LinearMap.id : W →ₗ[R] W)))) (add_zero _) = 0 := by
      have h4 : r • e = 0 :=
        mem_annExt.1 (ann_le_annExt_left _ (Module.mem_annihilator.2 (hJ r (by simp)))) e
      rw [← h4, Ext.smul_eq_comp_mk₀]; rfl
    obtain ⟨e₁, he₁⟩ := Ext.covariant_sequence_exact₁ (ModuleCat.of R J) (sc_exact h1 h2 h3) e hre
      (n₀ := θ.length) rfl
    let E := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner W r θ
    obtain ⟨e', he'⟩ := ih (fun t ht => hJ t (by simp [ht])) (QuotSMulTop r W) hW' (fun f => by
      obtain ⟨F, hF⟩ := h (E.symm.toLinearMap ∘ₗ f)
      refine ⟨E.toLinearMap ∘ₗ F, LinearMap.ext fun x => ?_⟩
      have h1 := LinearMap.congr_fun hF x
      change F (j x) = E.symm (f x) at h1
      change E (F (j x)) = f x
      rw [h1, LinearEquiv.apply_symm_apply]) e₁
    refine ⟨e'.comp (sc_exact h1 h2 h3).extClass rfl, ?_⟩
    rw [← he₁, ← he']
    exact (Ext.comp_assoc _ _ _ (zero_add _) rfl (by simp)).symm

/-- vanishing for a quotient by a regular sequence -/
lemma van_koszul {W : Type u} [AddCommGroup W] [Module R W] (θ : List R) : ∀ (i : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M], IsWeaklyRegular M θ → (∀ m, i < m → Van0 R M W m) →
      ∀ m, i + θ.length < m → Van0 R (M ⧸ (Ideal.ofList θ • ⊤ : Submodule R M)) W m := by
  induction θ with
  | nil =>
    intro i M _ _ _ h m hm
    have hbot : (Ideal.ofList ([] : List R) • ⊤ : Submodule R M) = ⊥ := by simp
    rw [Van0, annExt_congr_left (Submodule.quotEquivOfEqBot _ hbot)]
    exact h m (by simpa using hm)
  | cons r θ ih =>
    intro i M _ _ hM h m hm
    obtain ⟨hr, hM'⟩ := (isWeaklyRegular_cons_iff M r θ).1 hM
    obtain ⟨h1, h2, h3⟩ := smul_seq hr
    rw [Van0, annExt_congr_left (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r θ)]
    refine ih (i + 1) (QuotSMulTop r M) hM' (fun m hm => ?_) m (by simp at hm; omega)
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := ex_right (Y := W) h1 h2 h3 m
    rwa [show annExt R M W m = ⊤ from h m (by omega), show annExt R M W (m + 1) = ⊤ from h _ (by omega),
      Ideal.top_mul, top_le_iff] at this

variable [IsLocalRing R]

lemma deep_of_regular {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W] [Nontrivial W]
    {θ : List R} (hm : ∀ t ∈ θ, t ∈ maximalIdeal R) (hW : IsWeaklyRegular W θ) :
    Deep (R := R) θ.length W := by
  induction θ generalizing W with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons r θ ih =>
    obtain ⟨hr, hW'⟩ := (isWeaklyRegular_cons_iff W r θ).1 hW
    obtain ⟨h1, h2, h3⟩ := smul_seq hr
    have hrm : r ∈ maximalIdeal R := hm r (by simp)
    have hnt : Nontrivial (QuotSMulTop r W) := by
      have := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := W) (rs := [r])
        (by simpa using hrm)).2 ((isWeaklyRegular_singleton_iff W r).2 hr)
      exact ((isRegular_cons_iff W r []).1 this).2.nontrivial
    have hd : Deep (R := R) θ.length (QuotSMulTop r W) := ih (fun t ht => hm t (by simp [ht])) hW'
    have hkr : ∀ n, r ∈ annExt R (kk R) W n := fun n => ann_le_annExt_left n
      (by rw [Ideal.annihilator_quotient]; exact hrm)
    intro i hi
    cases i with
    | zero =>
      rw [Van0, Ideal.eq_top_iff_one, mem_annExt_zero]
      intro f
      refine LinearMap.ext fun x => hr ?_
      have := LinearMap.congr_fun (mem_annExt_zero.1 (hkr 0) f) x
      simpa using this
    | succ i =>
      rw [van0_iff]
      refine ⟨fun a b => ?_⟩
      have key : ∀ e : ExtM R (kk R) W (i + 1), e = 0 := fun e => by
        have hre : e.comp (Ext.mk₀ (ModuleCat.ofHom (r • (LinearMap.id : W →ₗ[R] W)))) (add_zero _) = 0 := by
          rw [← mem_annExt.1 (hkr _) e, Ext.smul_eq_comp_mk₀]; rfl
        obtain ⟨e₁, he₁⟩ := Ext.covariant_sequence_exact₁ (ModuleCat.of R (kk R)) (sc_exact h1 h2 h3) e
          hre (n₀ := i) rfl
        have := van0_iff.1 (hd i (by simp at hi; omega))
        rw [← he₁, @Subsingleton.elim _ this e₁ 0, Ext.zero_comp]
      rw [key a, key b]

/-- `Ext^{|θ|}(k, W) = Hom(k, W / θ W)` -/
lemma ext_top_equiv {θ : List R} (hm : ∀ t ∈ θ, t ∈ maximalIdeal R) :
    ∀ (W : Type u) [AddCommGroup W] [Module R W] [Module.Finite R W] [Nontrivial W],
      IsWeaklyRegular W θ →
      Nonempty ((kk R →ₗ[R] W ⧸ (Ideal.ofList θ • ⊤ : Submodule R W)) ≃ₗ[R] ExtM R (kk R) W θ.length) := by
  induction θ with
  | nil =>
    intro W _ _ _ _ _
    have hbot : (Ideal.ofList ([] : List R) • ⊤ : Submodule R W) = ⊥ := by simp
    let e : ExtM R (kk R) W 0 ≃ₗ[R] (kk R →ₗ[R] W) :=
      (Ext.linearEquiv₀ (R := R) (X := ModuleCat.of R (kk R)) (Y := ModuleCat.of R W)).trans
        ModuleCat.homLinearEquiv
    exact ⟨(LinearEquiv.congrRight (Submodule.quotEquivOfEqBot _ hbot)).trans e.symm⟩
  | cons r θ ih =>
    intro W _ _ _ _ hW
    have hdW := deep_of_regular hm hW
    obtain ⟨hr, hW'⟩ := (isWeaklyRegular_cons_iff W r θ).1 hW
    obtain ⟨h1, h2, h3⟩ := smul_seq hr
    have hrm : r ∈ maximalIdeal R := hm r (by simp)
    have hnt : Nontrivial (QuotSMulTop r W) := by
      have := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := W) (rs := [r])
        (by simpa using hrm)).2 ((isWeaklyRegular_singleton_iff W r).2 hr)
      exact ((isRegular_cons_iff W r []).1 this).2.nontrivial
    obtain ⟨e₀⟩ := ih (fun t ht => hm t (by simp [ht])) (QuotSMulTop r W) hW'
    let φ : ExtM R (kk R) (QuotSMulTop r W) θ.length →ₗ[R] ExtM R (kk R) W (θ.length + 1) :=
      { toFun := fun e => e.comp (sc_exact h1 h2 h3).extClass rfl
        map_add' := fun a b => Ext.add_comp _ _ _ _
        map_smul' := fun r a => Ext.smul_comp _ _ _ _ }
    have hφ : Function.Bijective φ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro e he
        obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (kk R)) (sc_exact h1 h2 h3) e
          rfl he
        have := van0_iff.1 (hdW θ.length (by simp))
        rw [@Subsingleton.elim _ this x 0, Ext.zero_comp]
      · intro e
        have hre : e.comp (Ext.mk₀ (ModuleCat.ofHom (r • (LinearMap.id : W →ₗ[R] W)))) (add_zero _) = 0 := by
          rw [← mem_annExt.1 (ann_le_annExt_left (N := kk R) (Y := W) (θ.length + 1)
            (by rw [Ideal.annihilator_quotient]; exact hrm)) e, Ext.smul_eq_comp_mk₀]; rfl
        exact Ext.covariant_sequence_exact₁ (ModuleCat.of R (kk R)) (sc_exact h1 h2 h3) e
          hre (n₀ := θ.length) rfl
    exact ⟨((LinearEquiv.congrRight (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner W r θ)).trans e₀).trans
      (LinearEquiv.ofBijective φ hφ)⟩
end ext

section dual
variable {k R W : Type u} [Field k] [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Algebra k R]
  [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W] [Module.Finite R W]

/-- the data of dual bases modulo `θ` -/
structure DualData (k R W : Type u) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    [AddCommGroup W] [Module R W] [Module k W] (θ : List R) (n : ℕ) where
  mem : ∀ t ∈ θ, t ∈ maximalIdeal R
  regR : IsWeaklyRegular R θ
  regW : IsWeaklyRegular W θ
  coef : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R
  b : Fin n → R
  w : Fin n → W
  spanR : ∀ r : R, ∃ c : Fin n → k, r - ∑ i, c i • b i ∈ Ideal.ofList θ
  spanW : ∀ x : W, ∃ c : Fin n → k, x - ∑ i, c i • w i ∈ (Ideal.ofList θ • ⊤ : Submodule R W)
  lam : W →ₗ[k] k
  lam_zero : ∀ x ∈ (Ideal.ofList θ • ⊤ : Submodule R W), lam x = 0
  dual : ∀ i j, lam (b i • w j) = if i = j then 1 else 0
  pos : 0 < n

namespace DualData
variable {θ : List R} {n : ℕ} (D : DualData k R W θ n)
include D

/-- `λ` detects `θ W` -/
lemma sep {x : W} (h : ∀ r : R, D.lam (r • x) = 0) : x ∈ (Ideal.ofList θ • ⊤ : Submodule R W) := by
  obtain ⟨c, hc⟩ := D.spanW x
  have : ∀ i, c i = 0 := fun i => by
    have h1 := D.lam_zero _ (Submodule.smul_mem _ (D.b i) hc)
    rw [smul_sub, map_sub, h, zero_sub, neg_eq_zero, Finset.smul_sum, map_sum] at h1
    rw [← h1, Finset.sum_eq_single i]
    · rw [smul_comm, map_smul, D.dual, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [smul_comm, map_smul, D.dual, ite_eq_right (Ne.symm hj), smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  simpa [this] using hc

/-- every functional on `R / θ` is `λ(· x)` -/
lemma repr (μ : R →ₗ[k] k) (hμ : ∀ r ∈ Ideal.ofList θ, μ r = 0) : ∃ x : W, ∀ r, D.lam (r • x) = μ r := by
  refine ⟨∑ i, μ (D.b i) • D.w i, fun r => ?_⟩
  obtain ⟨c, hc⟩ := D.spanR r
  have h1 := hμ _ hc
  have h2 := D.lam_zero _ (Submodule.smul_mem_smul hc (Submodule.mem_top (x := ∑ i, μ (D.b i) • D.w i)))
  rw [map_sub, sub_eq_zero] at h1
  rw [sub_smul, map_sub, sub_eq_zero] at h2
  rw [h1, h2, map_sum, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_assoc, LinearMap.map_smul D.lam, LinearMap.map_smul μ, Finset.smul_sum, map_sum, Finset.sum_eq_single i]
  · rw [smul_comm, map_smul, D.dual, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [smul_comm, map_smul, D.dual, ite_eq_right (Ne.symm hj), smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

lemma one_notMem : (1 : R) ∉ Ideal.ofList θ := fun h => by
  have : Ideal.ofList θ ≤ maximalIdeal R := Ideal.span_le.2 fun t ht => D.mem t ht
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (this h))

lemma nontriv : Nontrivial W := by
  refine ⟨⟨D.w ⟨0, D.pos⟩, 0, fun h => ?_⟩⟩
  have := D.dual ⟨0, D.pos⟩ ⟨0, D.pos⟩
  rw [h, smul_zero, map_zero, ite_eq_left rfl] at this
  exact zero_ne_one this

/-- homomorphisms into `W / θ W` extend -/
lemma extend (J : Submodule R (R ⧸ (Ideal.ofList θ • ⊤ : Submodule R R)))
    (f : J →ₗ[R] W ⧸ (Ideal.ofList θ • ⊤ : Submodule R W)) :
    ∃ F : (R ⧸ (Ideal.ofList θ • ⊤ : Submodule R R)) →ₗ[R] W ⧸ (Ideal.ofList θ • ⊤ : Submodule R W),
      F ∘ₗ J.subtype = f := by
  let T : Submodule R W := Ideal.ofList θ • ⊤
  let I : Submodule R R := Ideal.ofList θ • ⊤
  have hI : ∀ r, r ∈ I ↔ r ∈ Ideal.ofList θ := fun r => by
    change r ∈ (Ideal.ofList θ • ⊤ : Submodule R R) ↔ _
    rw [smul_eq_mul, Ideal.mul_top]
  let lamT : (W ⧸ T) →ₗ[k] k := (T.restrictScalars k).liftQ D.lam fun x hx => D.lam_zero x hx
  let J₀ : Submodule R R := J.comap I.mkQ
  let g : J₀ →ₗ[R] W ⧸ T := f ∘ₗ (I.mkQ.restrict fun x hx => hx)
  let ν : (J₀.restrictScalars k) →ₗ[k] k :=
    { toFun := fun x => lamT (g ⟨x.1, x.2⟩)
      map_add' := fun x y => by
        rw [← map_add, ← map_add]; rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        rw [← algebraMap_smul R c (g _), ← map_smul]
        congr 1
        refine Subtype.ext ?_
        change c • x.1 = algebraMap k R c • x.1
        rw [algebraMap_smul] }
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend ν
  have hμ' : ∀ (r : R) (hr : r ∈ J₀), μ r = lamT (g ⟨r, hr⟩) := fun r hr =>
    LinearMap.congr_fun hμ ⟨r, hr⟩
  have hIJ : ∀ r ∈ I, r ∈ J₀ := fun r hr => by
    change I.mkQ r ∈ J
    rw [show I.mkQ r = 0 from (Submodule.Quotient.mk_eq_zero _).2 hr]; exact J.zero_mem
  obtain ⟨x, hx⟩ := D.repr μ fun r hr => by
    have hr' := (hI r).2 hr
    rw [hμ' r (hIJ r hr'), show g ⟨r, hIJ r hr'⟩ = 0 from ?_, map_zero]
    change f _ = 0
    rw [← map_zero f]
    congr 1
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hr')
  refine ⟨I.liftQ (LinearMap.toSpanSingleton R _ (T.mkQ x)) fun r hr => ?_, LinearMap.ext fun ⟨y, hy⟩ => ?_⟩
  · change r • T.mkQ x = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ((hI r).1 hr) trivial)
  · obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
    have hr : r ∈ J₀ := hy
    change r • T.mkQ x = g ⟨r, hr⟩
    obtain ⟨z, hz⟩ := T.mkQ_surjective (g ⟨r, hr⟩)
    rw [← hz, ← map_smul]
    refine (Submodule.Quotient.eq T).2 (D.sep fun r' => ?_)
    rw [smul_sub, map_sub, sub_eq_zero, ← mul_smul, hx, hμ' (r' * r) (J₀.smul_mem r' hr)]
    have : g ⟨r' * r, J₀.smul_mem r' hr⟩ = T.mkQ (r' • z) := by
      rw [map_smul, hz, ← map_smul]; rfl
    rw [this]; rfl

/-- the socle of `W / θ W` is one copy of the residue field -/
lemma socle : Nonempty ((kk R →ₗ[R] W ⧸ (Ideal.ofList θ • ⊤ : Submodule R W)) ≃ₗ[R] kk R) := by
  let T : Submodule R W := Ideal.ofList θ • ⊤
  choose c hc using D.coef
  have hcu : ∀ r a, r - algebraMap k R a ∈ maximalIdeal R → c r = a := fun r a h => by
    by_contra hne
    have h1 := sub_mem h (hc r)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h1
    exact (mem_maximalIdeal _).1 h1 ((IsUnit.mk0 _ (sub_ne_zero.2 hne)).map (algebraMap k R))
  let μ : R →ₗ[k] k :=
    { toFun := c
      map_add' := fun a b => hcu _ _ (by
        have := add_mem (hc a) (hc b); rw [map_add]; convert this using 1; ring)
      map_smul' := fun a b => hcu _ _ (by
        have := Ideal.mul_mem_left _ (algebraMap k R a) (hc b)
        rw [RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def]; convert this using 1; ring) }
  have hμm : ∀ r ∈ maximalIdeal R, μ r = 0 := fun r hr => hcu r 0 (by simpa using hr)
  have hμr : ∀ r a, μ (r * a) = μ r * μ a := fun r a => hcu _ _ (by
    have h1 := add_mem (Ideal.mul_mem_left _ a (hc r)) (Ideal.mul_mem_left _ (algebraMap k R (c r)) (hc a))
    change _ - algebraMap k R (c r * c a) ∈ _
    rw [map_mul]; convert h1 using 1; ring)
  have hθ : Ideal.ofList θ ≤ maximalIdeal R := Ideal.span_le.2 fun t ht => D.mem t ht
  obtain ⟨x, hx⟩ := D.repr μ fun r hr => hμm r (hθ hr)
  have hkill : ∀ r ∈ maximalIdeal R, r • x ∈ T := fun r hr => D.sep fun r' => by
    rw [← mul_smul, hx, hμr, hμm r hr, mul_zero]
  let φ₀ : kk R →ₗ[R] W ⧸ T := (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R _ (T.mkQ x))
    fun r hr => (Submodule.Quotient.mk_eq_zero _).2 (hkill r hr)
  have hφ₀ : ∀ r : R, φ₀ (Submodule.Quotient.mk r) = T.mkQ (r • x) := fun r => rfl
  let Φ : R →ₗ[R] (kk R →ₗ[R] W ⧸ T) := LinearMap.toSpanSingleton R _ φ₀
  have hsurj : Function.Surjective Φ := by
    intro f
    obtain ⟨z, hz⟩ := T.mkQ_surjective (f (Submodule.Quotient.mk 1))
    have hzk : ∀ r ∈ maximalIdeal R, r • z ∈ T := fun r hr => by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      change T.mkQ (r • z) = 0
      rw [map_smul, hz, ← map_smul, ← map_zero f]
      congr 1
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      change r * 1 ∈ _
      rw [mul_one]; exact hr
    refine ⟨algebraMap k R (D.lam z), LinearMap.ext fun y => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : f (Submodule.Quotient.mk r) = T.mkQ (r • z) := by
      rw [map_smul, hz, ← map_smul]
      congr 1
      change _ = Submodule.Quotient.mk (r • 1)
      rw [smul_eq_mul, mul_one]
    change algebraMap k R (D.lam z) • φ₀ (Submodule.Quotient.mk r) = f (Submodule.Quotient.mk r)
    rw [h1, hφ₀, ← map_smul]
    refine (Submodule.Quotient.eq T).2 (D.sep fun r' => ?_)
    rw [smul_sub, map_sub, sub_eq_zero, algebraMap_smul, smul_comm r', map_smul, ← mul_smul, hx,
      ← mul_smul]
    have h2 : (r' * r) • z - μ (r' * r) • z ∈ T := by
      rw [← algebraMap_smul R (μ (r' * r)) z, ← sub_smul]; exact hzk _ (hc _)
    have h3 := D.lam_zero _ h2
    rw [map_sub, sub_eq_zero, LinearMap.map_smul D.lam] at h3
    rw [h3, smul_eq_mul, smul_eq_mul, mul_comm]
  have hker : LinearMap.ker Φ = maximalIdeal R := by
    refine le_antisymm (fun r hr => ?_) fun r hr => ?_
    · have h1 : T.mkQ ((r * 1) • x) = 0 := by
        have := LinearMap.congr_fun hr (Submodule.Quotient.mk 1)
        rw [mul_smul, map_smul]; exact this
      have h2 := D.lam_zero _ ((Submodule.Quotient.mk_eq_zero _).1 h1)
      rw [mul_one, hx] at h2
      have h3 := hc r
      rwa [show c r = 0 from h2, map_zero, sub_zero] at h3
    · refine LinearMap.ext fun y => ?_
      obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ y
      change r • φ₀ (Submodule.Quotient.mk s) = 0
      rw [hφ₀, ← map_smul, ← mul_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hkill _ (Ideal.mul_mem_right _ _ hr))
  exact ⟨(Φ.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

/-- `R / θ` is artinian -/
lemma artin : IsArtinianRing (R ⧸ Ideal.ofList θ) := by
  have : Module.Finite k (R ⧸ Ideal.ofList θ) := by
    refine Module.Finite.of_surjective
      (Fintype.linearCombination k fun i => Ideal.Quotient.mk (Ideal.ofList θ) (D.b i)) fun y => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := D.spanR r
    refine ⟨c, ?_⟩
    rw [Ideal.Quotient.eq.2 hc, map_sum, Fintype.linearCombination_apply]
    rfl
  exact IsArtinianRing.of_finite k _

lemma prime_eq {p : Ideal R} [hp : p.IsPrime] (h : ∀ t ∈ θ, t ∈ p) : p = maximalIdeal R := by
  have := D.artin
  have hle : Ideal.ofList θ ≤ p := Ideal.span_le.2 h
  have h1 : (p.map (Ideal.Quotient.mk (Ideal.ofList θ))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have h2 : (p.map (Ideal.Quotient.mk (Ideal.ofList θ))).IsMaximal := inferInstance
  have h3 := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.ofList θ))
    Ideal.Quotient.mk_surjective (K := p.map (Ideal.Quotient.mk (Ideal.ofList θ)))
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 hle] at h3
  exact eq_maximalIdeal h3

/-- **the criterion** -/
theorem main : ringKrullDim R = θ.length ∧ IsCM R ∧ IsCanonical R θ.length W := by
  have hW := D.nontriv
  have hregR := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := R) D.mem).2 D.regR
  have hart := D.artin
  have hdim : ringKrullDim R = θ.length := by
    have hnt : Nontrivial (R ⧸ Ideal.ofList θ) := Ideal.Quotient.nontrivial_iff.2 fun h =>
      D.one_notMem (h ▸ trivial)
    have h1 := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular θ hregR
    have h2 : ringKrullDim (R ⧸ Ideal.ofList θ) = 0 := le_antisymm (Order.krullDim_nonpos_iff_forall_isMax.2 fun p q hpq => by
      have := (inferInstance : p.asIdeal.IsMaximal).eq_of_le q.2.ne_top hpq
      exact (PrimeSpectrum.ext this).ge) ringKrullDim_nonneg_of_nontrivial
    rw [← h1, h2, zero_add]
  have hdeep := deep_of_regular D.mem D.regW
  obtain ⟨e₁⟩ := ext_top_equiv D.mem W D.regW
  obtain ⟨e₂⟩ := D.socle
  let A := R ⧸ (Ideal.ofList θ • ⊤ : Submodule R R)
  have hIle : (Ideal.ofList θ • ⊤ : Submodule R R) ≤ maximalIdeal R := by
    rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.span_le.2 fun t ht => D.mem t ht
  let q : A →ₗ[R] kk R := Submodule.factor hIle
  have hq : Function.Surjective q := Submodule.factor_surjective hIle
  let J := LinearMap.ker q
  have hA : SuppM (R := R) A := fun p hp => by
    have := p.2
    refine D.prime_eq fun t ht => ?_
    refine Module.annihilator_le_of_mem_support hp ?_
    rw [show Module.annihilator R A = Ideal.ofList θ by
      change Module.annihilator R (R ⧸ (Ideal.ofList θ • ⊤ : Ideal R)) = _
      rw [Ideal.annihilator_quotient, smul_eq_mul, Ideal.mul_top]]
    exact Ideal.subset_span ht
  have hJ : SuppM (R := R) J := fun p hp =>
    hA p (Module.support_subset_of_injective J.subtype J.injective_subtype hp)
  have hAv : ∀ m, θ.length < m → Van0 R A W m := fun m hm =>
    van_koszul θ 0 R D.regR (fun m hm => by
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact van0_projective m) m (by omega)
  have hJi : Function.Injective J.subtype := J.injective_subtype
  have hJe : Function.Exact J.subtype q := LinearMap.exact_subtype_ker_map q
  have hk1 : Van0 R (kk R) W (θ.length + 1) := by
    rw [van0_iff]
    have key : ∀ e : ExtM R (kk R) W (θ.length + 1), e = 0 := fun e => by
      have := van0_iff.1 (hAv _ (Nat.lt_succ_self _))
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ (sc_exact hJi hJe hq) (ModuleCat.of R W) e
        (@Subsingleton.elim _ this _ _) (add_comm 1 θ.length)
      obtain ⟨x', hx'⟩ := ext_surj J.subtype θ (fun t ht y => Subtype.ext (by
        obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (y : A)
        change t • (y : A) = 0
        rw [← hz, ← map_smul]
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        exact Submodule.smul_mem_smul (Ideal.subset_span ht) trivial)) W D.regW (D.extend J) x
      rw [← hx, ← hx', ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add _) (by omega)]
      have := (sc_exact hJi hJe hq).extClass_comp
      erw [this]
      rw [Ext.zero_comp]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have hkall : ∀ i, Van0 R (kk R) W (θ.length + 1 + i) := by
    intro i
    induction i with
    | zero => exact hk1
    | succ i ih =>
      have h1 : Van0 R J W (θ.length + 1 + i) := van_suppM hJ ih
      have := ex_right (Y := W) hJi hJe hq (θ.length + 1 + i)
      rwa [show annExt R J W (θ.length + 1 + i) = ⊤ from h1,
        show annExt R A W (θ.length + 1 + i + 1) = ⊤ from hAv _ (by omega),
        Ideal.top_mul, top_le_iff] at this
  refine ⟨hdim, ⟨θ, D.mem, hregR, by rw [hdim]; rfl⟩, inferInstance, ⟨e₁.symm.trans e₂⟩, fun i hi => ?_⟩
  rcases lt_or_gt_of_ne hi with h | h
  · exact van0_iff.1 (hdeep i h)
  · obtain ⟨j, rfl⟩ : ∃ j, i = θ.length + 1 + j := ⟨i - (θ.length + 1), by omega⟩
    exact van0_iff.1 (hkall j)
end DualData
end dual
end TRACE216
