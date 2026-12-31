import CRIT.LocalSD

/-! Theorem B: the criterion for Question 2.16 (1), and Corollary B1. -/

open CategoryTheory Abelian IsLocalRing Pointwise

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TRACE216

section loc
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {R' : Type u} [CommRing R'] [Algebra R R'] (S : Submonoid R) [IsLocalization S R']
  {W W' : Type u} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Module R' W']
  [IsScalarTower R R' W'] (g : W →ₗ[R] W') [IsLocalizedModule S g]

include S g in
/-- the trace ideal localises -/
lemma trace_loc [Module.Finite R W] : traceIdeal R' W' = (traceIdeal R W).map (algebraMap R R') := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    rintro _ ⟨w', rfl⟩
    obtain ⟨s, k, hk⟩ := exists_num S (R' := R') g (Algebra.linearMap R R') f
    obtain ⟨⟨w, t⟩, hw⟩ := IsLocalizedModule.surj S g w'
    have h1 : algebraMap R R' (s * t) * f w' = algebraMap R R' (k w) := by
      have h3 : (s : R) • f (g w) = algebraMap R R' (k w) := hk w
      have h4 : (t : R) • w' = g w := hw
      rw [← h4, LinearMap.map_smul_of_tower f (t : R) w'] at h3
      rw [← h3, map_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
    have h2 : algebraMap R R' (k w) ∈ (traceIdeal R W).map (algebraMap R R') :=
      Ideal.mem_map_of_mem _ ((le_iSup (fun f : W →ₗ[R] R => LinearMap.range f) k) ⟨w, rfl⟩)
    rw [← h1] at h2
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R' (s * t))).1 h2
  · rw [Ideal.map_le_iff_le_comap]
    refine iSup_le fun f => ?_
    rintro _ ⟨w, rfl⟩
    refine (le_iSup (fun f : W' →ₗ[R'] R' => LinearMap.range f) (lmap S g (Algebra.linearMap R R') f))
      ⟨g w, ?_⟩
    rw [lmap_apply]; rfl

include S in
lemma mem_map_loc {I : Ideal R} {a : R} :
    algebraMap R R' a ∈ I.map (algebraMap R R') ↔ ∃ s : S, s * a ∈ I := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff S]
  exact ⟨fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩, fun ⟨m, h⟩ => ⟨m, m.2, h⟩⟩

include S in
/-- compare two ideals of the localisation on elements of `R` -/
lemma le_loc {I J : Ideal R'} (h : ∀ a, algebraMap R R' a ∈ I → algebraMap R R' a ∈ J) : I ≤ J := by
  rw [← IsLocalization.map_under S R' I, Ideal.map_le_iff_le_comap]
  exact fun a ha => h a ha

/-- finitely generated modules descend along a localisation -/
lemma exists_descent (N : Type u) [AddCommGroup N] [Module R N] [Module R' N] [IsScalarTower R R' N]
    [Module.Finite R' N] : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (f : M →ₗ[R] N),
      Module.Finite R M ∧ IsLocalizedModule S f := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R' N).FG)
  let M := Submodule.span R (s : Set N)
  refine ⟨M, inferInstance, inferInstance, M.subtype, Module.Finite.span_finset R s, ?_⟩
  refine ⟨fun x => ?_, fun y => ?_, fun {a b} h => ⟨1, by simpa using h⟩⟩
  · have h1 := (IsLocalization.map_units R' x).map (Algebra.lsmul R R N : R' →ₐ[R] Module.End R N)
    rwa [show (Algebra.lsmul R R N : R' →ₐ[R] Module.End R N) (algebraMap R R' x) =
      algebraMap R (Module.End R N) x from LinearMap.ext fun y => algebraMap_smul R' (x : R) y] at h1
  · have hy : y ∈ Submodule.span R' (s : Set N) := by rw [hs]; trivial
    have : ∃ t : S, (t : R) • y ∈ M := by
      induction hy using Submodule.span_induction with
      | mem x hx => exact ⟨1, by simpa using Submodule.subset_span hx⟩
      | zero => exact ⟨1, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨t, ht⟩ := hx
        obtain ⟨t', ht'⟩ := hy
        refine ⟨t * t', ?_⟩
        rw [smul_add]
        refine M.add_mem ?_ ?_
        · rw [Submonoid.coe_mul, mul_comm, mul_smul]; exact M.smul_mem _ ht
        · rw [Submonoid.coe_mul, mul_smul]; exact M.smul_mem _ ht'
      | smul r x _ hx =>
        obtain ⟨t, ht⟩ := hx
        obtain ⟨a, t', rfl⟩ := IsLocalization.exists_mk'_eq S r
        refine ⟨t * t', ?_⟩
        have : ((t * t' : S) : R) • (IsLocalization.mk' R' a t' • x) = a • ((t : R) • x) := by
          rw [Submonoid.coe_mul, mul_smul, ← algebraMap_smul R' (t' : R), smul_smul (algebraMap R R' t'),
            IsLocalization.mk'_spec', algebraMap_smul, smul_comm]
        rw [this]; exact M.smul_mem _ ht
    obtain ⟨t, ht⟩ := this
    exact ⟨(⟨_, ht⟩, t), rfl⟩

end loc

section prod
variable {R : Type u} [CommRing R]
lemma annExt_prod_le (N₁ N₂ Y : Type u) [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup Y] [Module R Y] (n : ℕ) :
    annExt R (N₁ × N₂) Y n ≤ annExt R N₁ Y n ⊓ annExt R N₂ Y n :=
  le_inf (annExt_retract_left (LinearMap.inl R N₁ N₂) (LinearMap.fst R N₁ N₂) (by ext; simp) n)
    (annExt_retract_left (LinearMap.inr R N₁ N₂) (LinearMap.snd R N₁ N₂) (by ext; simp) n)
end prod

section art
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {W : Type u} [AddCommGroup W] [Module R W] {c : ℕ}

/-- one module `N` whose annihilator meets the socle of `R / tr ω` trivially -/
lemma SD.exists_socle (h : SD R c W) (hdim : ringKrullDim R ≤ c) {n : ℕ} {Y : Type u} [AddCommGroup Y]
    [Module R Y] (hY : IsSyzygy R n W Y) : ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N),
      Module.Finite R N ∧ ∀ x ∈ annExt R N R (c + (n + 1)),
        (∀ r ∈ maximalIdeal R, r * x ∈ stAnn R Y) → x ∈ stAnn R Y := by
  classical
  let I := stAnn R Y
  let Q := R ⧸ I
  let S : Submodule R Q := Submodule.torsionBySet R Q (maximalIdeal R : Set R)
  have hS : SuppM (R := R) S := fun p hp => by
    refine le_antisymm (le_maximalIdeal p.2.ne_top) fun r hr => ?_
    refine Module.annihilator_le_of_mem_support hp (Module.mem_annihilator.2 fun x => Subtype.ext ?_)
    exact (Submodule.mem_torsionBySet_iff _ _).1 x.2 ⟨r, hr⟩
  have hart : IsArtinian R S := (isFiniteLength_iff_isNoetherian_isArtinian.1 (finite_length_of_suppM hS)).2
  let F : Ideal R → Submodule R S := fun J => (Submodule.map I.mkQ J).comap S.subtype
  let Good : Submodule R S → Prop := fun T => ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N),
    Module.Finite R N ∧ F (annExt R N R (c + (n + 1))) = T
  obtain ⟨T, ⟨N, _, _, hN, hT⟩, hmin⟩ := IsArtinian.set_has_minimal {T | Good T}
    ⟨_, R, _, _, inferInstance, rfl⟩
  refine ⟨N, _, _, hN, fun x hx hs => ?_⟩
  by_contra hxI
  obtain ⟨N₁, _, _, hN₁, hx₁⟩ : ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N),
      Module.Finite R N ∧ x ∉ annExt R N R (c + (n + 1)) := by
    by_contra hne
    push Not at hne
    exact hxI (h.thmA_ii hdim n hY x fun N _ _ hN _ => hne N _ _ hN)
  have hle := annExt_prod_le (R := R) N N₁ R (c + (n + 1))
  have h1 : F (annExt R (N × N₁) R (c + (n + 1))) ≤ T := by
    rw [← hT]; exact Submodule.comap_mono (Submodule.map_mono (hle.trans inf_le_left))
  have h2 : F (annExt R (N × N₁) R (c + (n + 1))) = T := by
    by_contra hne
    exact hmin _ ⟨N × N₁, _, _, inferInstance, rfl⟩ (lt_of_le_of_ne h1 hne)
  have hxS : I.mkQ x ∈ S := (Submodule.mem_torsionBySet_iff _ _).2 fun r => by
    change (r : R) • I.mkQ x = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hs r r.2)
  have h3 : (⟨I.mkQ x, hxS⟩ : S) ∈ T := by rw [← hT]; exact ⟨x, hx, rfl⟩
  rw [← h2] at h3
  obtain ⟨y, hy, hxy⟩ := h3
  have h4 : x - y ∈ I := (Submodule.Quotient.eq I).1 hxy.symm
  have h5 := h.thmA_i n hY (N × N₁) h4
  exact hx₁ ((hle.trans inf_le_right) (by simpa using add_mem h5 hy))
end art

section main
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {W : Type u} [AddCommGroup W] [Module R W] {d : ℕ}

/-- the height as a natural number -/
lemma height_nat (hd : ringKrullDim R = d) (p : Ideal R) [p.IsPrime] :
    ∃ c : ℕ, p.height = c ∧ p.height.toNat = c ∧ c ≤ d := by
  have h1 : (p.height : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := hd ▸ Ideal.height_le_ringKrullDim_of_ne_top
    (Ideal.IsPrime.ne_top ‹_›)
  have h2 : p.height ≤ (d : ℕ∞) := by exact_mod_cast h1
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top d) h2)
  refine ⟨c, hc.symm, by rw [← hc]; rfl, ?_⟩
  rw [← hc] at h2; exact_mod_cast h2

lemma syz_trace_le {R : Type u} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] (h : EndIso R W)
    {n : ℕ} {Y : Type u} [AddCommGroup Y] [Module R Y] (hY : IsSyzygy R n W Y) :
    traceIdeal R W ≤ stAnn R Y := by
  rw [trace_eq_stAnn h]; exact stAnn_syzygy n _ _ hY

/-- (⇒) at every prime -/
lemma SD.thmB_mp (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : traceIdeal R W = annExt R M R (d + 1)) (p : PrimeSpectrum R) {Y : Type u} [AddCommGroup Y]
    [Module (Localization.AtPrime p.asIdeal) Y]
    (hY : IsSyzygy (Localization.AtPrime p.asIdeal) (d - p.asIdeal.height.toNat)
      (LocalizedModule p.asIdeal.primeCompl W) Y) :
    traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W) = stAnn _ Y := by
  have := h.fin
  obtain ⟨c, hc, hc', hcd⟩ := height_nat hd p.asIdeal
  rw [hc'] at hY
  have hW' : SD (Localization.AtPrime p.asIdeal) c (LocalizedModule p.asIdeal.primeCompl W) :=
    h.loc p.asIdeal (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W) hd hR hc
  refine le_antisymm (syz_trace_le hW'.endo hY) (le_loc p.asIdeal.primeCompl fun a ha => ?_)
  rw [trace_loc p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W),
    mem_map_loc p.asIdeal.primeCompl, hM]
  have h1 := hW'.thmA_i _ hY (LocalizedModule p.asIdeal.primeCompl M) ha
  rw [show c + (d - c + 1) = d + 1 by omega] at h1
  exact (loc_ann p.asIdeal.primeCompl (Algebra.linearMap R (Localization.AtPrime p.asIdeal)) (d + 1)
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) a).1 h1

/-- (⇐), one prime -/
lemma SD.thmB_prime (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R)
    (p : PrimeSpectrum R) {Y : Type u} [AddCommGroup Y] [Module (Localization.AtPrime p.asIdeal) Y]
    (hY : IsSyzygy (Localization.AtPrime p.asIdeal) (d - p.asIdeal.height.toNat)
      (LocalizedModule p.asIdeal.primeCompl W) Y)
    (hE : traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W) =
      stAnn _ Y) : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Module.Finite R M ∧
      ∀ a ∈ annExt R M R (d + 1), (∀ r ∈ p.asIdeal, r * a ∈ traceIdeal R W) →
        ∃ s ∉ p.asIdeal, s * a ∈ traceIdeal R W := by
  have := h.fin
  obtain ⟨c, hc, hc', hcd⟩ := height_nat hd p.asIdeal
  rw [hc'] at hY
  have hW' : SD (Localization.AtPrime p.asIdeal) c (LocalizedModule p.asIdeal.primeCompl W) :=
    h.loc p.asIdeal (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W) hd hR hc
  have hdim : ringKrullDim (Localization.AtPrime p.asIdeal) ≤ c := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, hc]; rfl
  obtain ⟨N, _, _, hN, hs⟩ := hW'.exists_socle hdim hY
  rw [show c + (d - c + 1) = d + 1 by omega] at hs
  let _ : Module R N := Module.compHom N (algebraMap R (Localization.AtPrime p.asIdeal))
  have : IsScalarTower R (Localization.AtPrime p.asIdeal) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨M, _, _, f, hM, hf⟩ := exists_descent (R' := Localization.AtPrime p.asIdeal)
    p.asIdeal.primeCompl N
  refine ⟨M, _, _, hM, fun a ha hr => ?_⟩
  have h1 := hs (algebraMap R _ a) (loc_ann_map p.asIdeal.primeCompl f
    (Algebra.linearMap R (Localization.AtPrime p.asIdeal)) (d + 1) ha) (by
      rw [← hE, trace_loc p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W),
        ← Localization.AtPrime.map_eq_maximalIdeal]
      intro r hrm
      have h2 : p.asIdeal.map (algebraMap R (Localization.AtPrime p.asIdeal)) ≤
          ((traceIdeal R W).map (algebraMap R (Localization.AtPrime p.asIdeal))).colon
            {algebraMap R _ a} := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hrp
        rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
        exact Ideal.mem_map_of_mem _ (hr r hrp)
      exact Submodule.mem_colon_singleton.1 (h2 hrm))
  rw [← hE, trace_loc p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W),
    mem_map_loc p.asIdeal.primeCompl] at h1
  obtain ⟨s, hs⟩ := h1
  exact ⟨s, s.2, hs⟩

/-- (⇐), only one syzygy at each associated prime needed -/
lemma SD.thmB_mpr (h : SD R d W) (hd : ringKrullDim R = d) (hR : Deep (R := R) d R)
    (H : ∀ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R (R ⧸ traceIdeal R W) →
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module (Localization.AtPrime p.asIdeal) Y),
        IsSyzygy (Localization.AtPrime p.asIdeal) (d - p.asIdeal.height.toNat)
          (LocalizedModule p.asIdeal.primeCompl W) Y ∧
        traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W) = stAnn _ Y) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1) := by
  classical
  have key : ∀ s : Finset (Ideal R), (∀ p ∈ s, p ∈ associatedPrimes R (R ⧸ traceIdeal R W)) →
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Module.Finite R M ∧ ∀ p ∈ s,
        ∀ a ∈ annExt R M R (d + 1), (∀ r ∈ p, r * a ∈ traceIdeal R W) →
          ∃ s ∉ p, s * a ∈ traceIdeal R W := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨R, _, _, inferInstance, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert p s _ ih =>
      intro hs
      obtain ⟨M, _, _, hM, h1⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hp := hs p (Finset.mem_insert_self p s)
      obtain ⟨Y, _, _, hY, hE⟩ := H ⟨p, hp.1⟩ hp
      obtain ⟨N, _, _, hN, h2⟩ := h.thmB_prime hd hR ⟨p, hp.1⟩ hY hE
      refine ⟨M × N, _, _, inferInstance, fun q hq a ha => ?_⟩
      have h3 := annExt_prod_le (R := R) M N R (d + 1) ha
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact h2 a h3.2
      · exact h1 q hq a h3.1
  obtain ⟨M, _, _, hM, h1⟩ := key (associatedPrimes.finite R (R ⧸ traceIdeal R W)).toFinset
    fun p hp => (Set.Finite.mem_toFinset _).1 hp
  refine ⟨M, _, _, hM, le_antisymm ?_ fun a ha => ?_⟩
  · rw [trace_eq_stAnn h.endo]
    exact h.thmA_i 0 ⟨LinearEquiv.refl R W⟩ M
  · by_contra haI
    -- the submodule of `R / tr ω` generated by the annihilator
    let I := traceIdeal R W
    let T : Submodule R (R ⧸ I) := Submodule.map I.mkQ (annExt R M R (d + 1))
    have hT : Nontrivial T := ⟨⟨I.mkQ a, a, ha, rfl⟩, 0, fun h0 =>
      haI ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h0))⟩
    obtain ⟨q, hq⟩ := associatedPrimes.nonempty R T
    have hq' := associatedPrimes.subset_of_injective T.injective_subtype hq
    obtain ⟨hqp, ⟨_, b, hb, rfl⟩, hqb⟩ := isAssociatedPrime_iff.1 hq
    have hmem : ∀ r, r ∈ q ↔ r * b ∈ I := fun r => by
      rw [hqb, Submodule.mem_colon_singleton, Submodule.mem_bot, Subtype.ext_iff]
      exact Submodule.Quotient.mk_eq_zero I
    obtain ⟨s, hs, hsb⟩ := h1 q ((Set.Finite.mem_toFinset _).2 hq') b hb fun r hr => (hmem r).1 hr
    exact hs ((hmem s).2 hsb)

/-- **Theorem B.** The criterion for Question 2.16 (1): some finitely generated `M` has
`tr ω = ann Ext^{d+1}(M, R)` exactly when `tr ω_p = ann End(Ω^{d - ht p} ω_p)` (modulo free maps) for all
associated primes `p` of `R / tr ω`. -/
theorem theoremB (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)) ↔
    ∀ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R (R ⧸ traceIdeal R W) →
      ∀ (Y : Type u) [AddCommGroup Y] [Module (Localization.AtPrime p.asIdeal) Y],
        IsSyzygy (Localization.AtPrime p.asIdeal) (d - p.asIdeal.height.toNat)
          (LocalizedModule p.asIdeal.primeCompl W) Y →
        traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W) =
          stAnn (Localization.AtPrime p.asIdeal) Y := by
  have h := sd_of_canonical hd hCM hW
  have hR := deep_of_isCM hd hCM
  have := h.fin
  refine ⟨fun ⟨M, _, _, hM, hE⟩ p _ Y _ _ hY => h.thmB_mp hd hR hE p hY, fun H =>
    h.thmB_mpr hd hR fun p hp => ?_⟩
  obtain ⟨Y, _, _, hY⟩ := exists_syzygy (R := Localization.AtPrime p.asIdeal)
    (d - p.asIdeal.height.toNat) (LocalizedModule p.asIdeal.primeCompl W)
  exact ⟨Y, _, _, hY, H p hp Y hY⟩

/-- **Theorem B**, last sentence: the equality then holds at every prime. -/
theorem theoremB_all (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (hM : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1))
    (p : PrimeSpectrum R) (Y : Type u) [AddCommGroup Y] [Module (Localization.AtPrime p.asIdeal) Y]
    (hY : IsSyzygy (Localization.AtPrime p.asIdeal) (d - p.asIdeal.height.toNat)
      (LocalizedModule p.asIdeal.primeCompl W) Y) :
    traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W) =
      stAnn (Localization.AtPrime p.asIdeal) Y := by
  obtain ⟨M, _, _, _, hE⟩ := hM
  exact (sd_of_canonical hd hCM hW).thmB_mp hd (deep_of_isCM hd hCM) hE p hY

/-- **Corollary B1.** Question 2.16 (1) has the answer yes if `R_p` is nearly Gorenstein for every
associated prime `p ≠ m` of `R / tr ω`. -/
theorem corollaryB1 (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (H : ∀ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R (R ⧸ traceIdeal R W) →
      p.asIdeal ≠ maximalIdeal R → maximalIdeal (Localization.AtPrime p.asIdeal) ≤
        traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1) := by
  have h := sd_of_canonical hd hCM hW
  have hR := deep_of_isCM hd hCM
  have := h.fin
  refine (theoremB hd hCM hW).2 fun p hp Y _ _ hY => ?_
  obtain ⟨c, hc, hc', hcd⟩ := height_nat hd p.asIdeal
  rw [hc'] at hY
  have hW' : SD (Localization.AtPrime p.asIdeal) c (LocalizedModule p.asIdeal.primeCompl W) :=
    h.loc p.asIdeal (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W) hd hR hc
  have hdim : ringKrullDim (Localization.AtPrime p.asIdeal) ≤ c := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, hc]; rfl
  have hR' : Deep (R := Localization.AtPrime p.asIdeal) c (Localization.AtPrime p.asIdeal) :=
    loc_deep p.asIdeal (Algebra.linearMap R (Localization.AtPrime p.asIdeal)) hd hc hR
  by_cases hpm : p.asIdeal = maximalIdeal R
  · have hcd : c = d := by
      have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [← hpm, hc, hd] at this; exact_mod_cast this
    rw [hcd, Nat.sub_self] at hY
    obtain ⟨e⟩ := hY
    rw [trace_eq_stAnn hW'.endo]
    exact (stAnn_congr e).symm
  · refine le_antisymm (syz_trace_le hW'.endo hY) ?_
    refine le_trans (le_maximalIdeal fun htop => ?_) (H p hp hpm)
    have h1 := (hW'.trace_top_iff hdim hR').2 (hW'.gor_of_one hY htop)
    -- but `p` contains the trace ideal
    rw [trace_loc p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W),
      Ideal.eq_top_iff_one, ← map_one (algebraMap R _), mem_map_loc p.asIdeal.primeCompl] at h1
    obtain ⟨s, hs⟩ := h1
    rw [mul_one] at hs
    have h2 := hp.annihilator_le
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient] at h2
    exact s.2 (h2 hs)

/-- **Corollary B1**, last clause: (1) holds if `tr ω` is a radical ideal. -/
theorem corollaryB1_radical (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (hrad : (traceIdeal R W).IsRadical) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1) := by
  have := hW.1
  refine corollaryB1 hd hCM hW fun p hp _ => ?_
  rw [trace_loc p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl W),
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, mem_map_loc p.asIdeal.primeCompl]
  obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.1 hp
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  have hmem : ∀ r, r ∈ p.asIdeal ↔ r * b ∈ traceIdeal R W := fun r => by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
    exact Submodule.Quotient.mk_eq_zero _
  refine ⟨⟨b, fun hb => ?_⟩, by rw [mul_comm]; exact (hmem r).1 hr⟩
  have h1 : b ∈ traceIdeal R W := hrad ⟨2, by rw [pow_two]; exact (hmem b).1 hb⟩
  exact p.2.ne_top ((Ideal.eq_top_iff_one _).2 ((hmem 1).2 (by rwa [one_mul])))
end main
end TRACE216
