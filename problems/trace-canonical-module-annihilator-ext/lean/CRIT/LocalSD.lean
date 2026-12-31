import CRIT.ThmA

/-! The canonical module at a prime, and the Gorenstein locus. -/

open CategoryTheory Abelian IsLocalRing Pointwise

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section top
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {B : Type u} [AddCommGroup B] [Module R B] [Module.Finite R B]

/-- a finite-length quotient by a regular sequence, with vanishing beyond the length -/
lemma exists_reg_quot (t : ℕ) : ∀ (i : ℕ) (A : Type u) [AddCommGroup A] [Module R A] [Module.Finite R A]
    [Nontrivial A], Deep (R := R) t A → Module.supportDim R A ≤ (t : WithBot ℕ∞) →
    (∀ m, i < m → Van0 R A B m) →
    ∃ (A' : Type u) (_ : AddCommGroup A') (_ : Module R A'), Module.Finite R A' ∧ Nontrivial A' ∧
      SuppM (R := R) A' ∧ ∀ m, i + t < m → Van0 R A' B m := by
  induction t with
  | zero => intro i A _ _ _ _ _ hdim h; exact ⟨A, _, _, inferInstance, inferInstance, suppM_of_dim hdim, h⟩
  | succ t ih =>
    intro i A _ _ _ _ hA hdim h
    obtain ⟨x, hx, hr⟩ := hA.step
    obtain ⟨h1, h2, h3⟩ := smul_seq hr
    have hnt : Nontrivial (A ⧸ x • (⊤ : Submodule R A)) := by
      refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
      have h4 : (⊤ : Submodule R A) ≤ maximalIdeal R • (⊤ : Submodule R A) := by
        conv_lhs => rw [← htop]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
        exact Submodule.smul_mem_smul hx hz
      exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top h4
        (maximalIdeal_le_jacobson _))
    obtain ⟨A', a1, a2, a3, a4, a5, a6⟩ := ih (i + 1) (A ⧸ x • (⊤ : Submodule R A)) (hA.quot hr)
      (supportDim_step hr hx hdim) (fun m hm => by
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have := ex_right (Y := B) h1 h2 h3 m
        rwa [show annExt R A B m = ⊤ from h m (by omega), show annExt R A B (m + 1) = ⊤ from h _ (by omega),
          Ideal.top_mul, top_le_iff] at this)
    exact ⟨A', a1, a2, a3, a4, a5, fun m hm => a6 m (by omega)⟩

/-- lowering a bound on injective dimension by one, down to the depth -/
lemma top_red {c : ℕ} (hR : Deep (R := R) c R) (hdim : ringKrullDim R ≤ c) {n : ℕ} (hn : c < n)
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Van0 R N B (n + 1))
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] : Van0 R N B n := by
  have hk : Van0 R (kk R) B n := by
    obtain ⟨A, _, _, _, _, hs, hv⟩ := exists_reg_quot (B := B) c 0 R hR
      (by rwa [Module.supportDim_self_eq_ringKrullDim]) (fun m hm => by
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        exact van0_projective m)
    obtain ⟨j, hj⟩ := exists_kk_emb hs
    have := ex_left (Y := B) hj (LinearMap.exact_map_mkQ_range j) (Submodule.mkQ_surjective _) n
    rwa [show annExt R A B n = ⊤ from hv n (by omega),
      show annExt R (A ⧸ LinearMap.range j) B (n + 1) = ⊤ from h _, Ideal.top_mul, top_le_iff] at this
  refine van_filt n N fun p _ => ?_
  by_cases hp : p.asIdeal = maximalIdeal R
  · rw [hp]; exact hk
  · have := p.2
    exact van_prime_step hp n fun q _ => h _

lemma top_red_all {c : ℕ} (hR : Deep (R := R) c R) (hdim : ringKrullDim R ≤ c) (d : ℕ)
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], ∀ i, d < i → Van0 R N B i)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] {i : ℕ} (hi : c < i) :
    Van0 R N B i := by
  have key : ∀ j i, c < i → d < i + j → ∀ (N : Type u) [AddCommGroup N] [Module R N]
      [Module.Finite R N], Van0 R N B i := by
    intro j
    induction j with
    | zero => intro i _ hi N _ _ _; exact h N i hi
    | succ j ih => intro i hc hi N _ _ _; exact top_red hR hdim hc (ih (i + 1) (by omega) (by omega)) N
  exact key (d + 1) i hi (by omega) N

end top

section loc
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {R' : Type u} [CommRing R'] [Algebra R R']

/-- `R'/I` is the localisation of `R/(I ∩ R)` -/
lemma exists_quot_loc (S : Submonoid R) [IsLocalization S R'] (I : Ideal R') :
    ∃ f : (R ⧸ I.comap (algebraMap R R')) →ₗ[R] (R' ⧸ I), IsLocalizedModule S f := by
  have key : ∀ (J : Ideal R) (I : Ideal R'), J.localized' R' S (Algebra.linearMap R R') = I →
      ∃ f : (R ⧸ J) →ₗ[R] (R' ⧸ I), IsLocalizedModule S f := by
    rintro J _ rfl
    exact ⟨Submodule.toLocalizedQuotient' R' S (Algebra.linearMap R R') J, inferInstance⟩
  refine key _ _ ?_
  rw [Ideal.localized'_eq_map]
  exact IsLocalization.map_under S R' I

variable (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime R' p] [IsLocalRing R'] [IsNoetherianRing R']
  {W W' : Type u} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Module R' W']
  [IsScalarTower R R' W'] (g : W →ₗ[R] W') [IsLocalizedModule p.primeCompl g]

include p g in
lemma loc_deep [IsLocalRing R] [Module.Finite R W] {d c : ℕ} (hd : ringKrullDim R = d)
    (hc : p.height = c) (h : Deep (R := R) d W) : Deep (R := R') c W' := by
  intro i hi
  have hm : (maximalIdeal R).height = d := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hd] at this; exact_mod_cast this
  have h1 : Van0 R (R ⧸ p) W i := van_below (fun i hi => h i (by rw [hm] at hi; exact_mod_cast hi)) p
    (by rw [hc]; exact_mod_cast hi)
  obtain ⟨f, hf⟩ := exists_quot_loc p.primeCompl (maximalIdeal R')
  have hp : (maximalIdeal R').comap (algebraMap R R') = p :=
    IsLocalization.AtPrime.under_maximalIdeal R' p
  rw [← hp] at h1
  exact loc_van0 p.primeCompl f g i h1

include p g in
lemma endIso_loc [Module.Finite R W] (h : EndIso R W) : EndIso R' W' := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro r hr
    have hr : ∀ w : W', r • w = 0 := fun w => LinearMap.congr_fun hr w
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    obtain ⟨t, ht⟩ := exists_smul_eq p.primeCompl g (a • LinearMap.id : W →ₗ[R] W) 0 fun w => by
      have h1 := hr (g w)
      have h2 := congrArg (fun z => algebraMap R R' s • z) h1
      simp only [smul_smul, IsLocalization.mk'_spec', smul_zero, algebraMap_smul] at h2
      simpa using h2
    have h3 : (t : R) * a = 0 := h.inj fun w => by simpa [mul_smul] using ht w
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨t, h3⟩
  · intro e
    obtain ⟨s, k, hk⟩ := exists_num p.primeCompl (R' := R') g g (show W' →ₗ[R'] W' from e)
    obtain ⟨a, ha⟩ := h.surj k
    refine ⟨IsLocalization.mk' R' a s, ?_⟩
    refine hom_ext_loc p.primeCompl g g fun w => ?_
    refine unit_smul p.primeCompl (R' := R') s ?_
    rw [hk, ha, map_smul]
    change (s : R) • (IsLocalization.mk' R' a s • g w) = _
    rw [← algebraMap_smul R' (s : R), smul_smul, IsLocalization.mk'_spec', algebraMap_smul]

include p g in
/-- **localisation** of a canonical module -/
theorem SD.loc [IsLocalRing R] {d c : ℕ} (hd : ringKrullDim R = d) (hR : Deep (R := R) d R)
    (hc : p.height = c) (h : SD R d W) : SD R' c W' := by
  have := h.fin
  have hf' : Module.Finite R' W' := Module.Finite.of_isLocalizedModule p.primeCompl (Rₚ := R') g
  have hdim : ringKrullDim R' ≤ c := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R', hc]; rfl
  have hR' : Deep (R := R') c R' := loc_deep p (Algebra.linearMap R R') hd hc hR
  refine ⟨hf', endIso_loc p g h.endo, fun n => loc_van0 p.primeCompl g g _ (h.self n),
    fun N _ _ _ i hi => top_red_all hR' hdim d (fun N _ _ _ i hi => van_filt i N fun q _ => ?_) N hi,
    loc_deep p g hd hc h.deep⟩
  obtain ⟨f, hf⟩ := exists_quot_loc p.primeCompl q.asIdeal
  exact loc_van0 p.primeCompl f g i (h.inj _ i hi)

end loc

section gor
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {W : Type u} [AddCommGroup W] [Module R W] {c : ℕ}

lemma isGor_of_van (h : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Van0 R N R (c + 1)) : IsGor R := by
  refine ⟨c, ?_⟩
  refine ModuleCat.hasInjectiveDimensionLE_of_quotients _ _ fun I => ?_
  have : Module.Finite R (Shrink.{u} (R ⧸ I)) := Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ I)).symm
  exact van0_iff.1 (h _)

lemma van_of_isGor (h : IsGor R) : ∃ d, ∀ (N : Type u) [AddCommGroup N] [Module R N]
    [Module.Finite R N], ∀ i, d < i → Van0 R N R i := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun N _ _ _ i hi => van0_iff.2 (HasInjectiveDimensionLT.subsingleton _ (d + 1) i hi _)⟩

/-- `1` in some stable annihilator forces `R` Gorenstein -/
lemma SD.gor_of_one (h : SD R c W) {n : ℕ} {Y : Type u} [AddCommGroup Y] [Module R Y]
    (hY : IsSyzygy R n W Y) (h1 : stAnn R Y = ⊤) : IsGor R :=
  isGor_of_van (c := c + n) fun N _ _ _ => top_le_iff.1 (h1.ge.trans (h.thmA_i n hY _))

/-- Gorenstein makes all stable annihilators `⊤` -/
lemma SD.one_of_gor (h : SD R c W) (hdim : ringKrullDim R ≤ c) (hR : Deep (R := R) c R)
    (hG : IsGor R) {n : ℕ} {Y : Type u} [AddCommGroup Y] [Module R Y] (hY : IsSyzygy R n W Y) :
    stAnn R Y = ⊤ := by
  obtain ⟨d, hd⟩ := van_of_isGor hG
  refine (Ideal.eq_top_iff_one _).2 (h.thmA_ii hdim n hY 1 fun N _ _ _ _ => ?_)
  rw [show annExt R N R (c + (n + 1)) = ⊤ from top_red_all hR hdim d hd N (by omega)]
  trivial

/-- `tr ω = R` exactly when `R` is Gorenstein -/
theorem SD.trace_top_iff (h : SD R c W) (hdim : ringKrullDim R ≤ c) (hR : Deep (R := R) c R) :
    traceIdeal R W = ⊤ ↔ IsGor R := by
  rw [trace_eq_stAnn h.endo]
  exact ⟨h.gor_of_one (n := 0) ⟨LinearEquiv.refl R W⟩, fun hG => h.one_of_gor hdim hR hG (n := 0)
    ⟨LinearEquiv.refl R W⟩⟩
end gor
end TRACE216
