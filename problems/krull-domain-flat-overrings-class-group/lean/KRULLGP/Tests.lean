import KRULLGP.Defs

/-! Checks that the definitions behave as expected on known rings. -/

universe u

namespace KRULLGP

/-- Source, end of Section 2: every overring of a valuation domain is a localization, so valuation
domains are globally perinormal. -/
theorem valuationRing_globallyPerinormal (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] :
    GloballyPerinormal R := by
  intro S _
  have inj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  refine ⟨(IsUnit.submonoid S).comap (algebraMap R S), fun y => y.2, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rcases ValuationRing.isInteger_or_isInteger R (z : FractionRing R) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨(r, 1), by rw [OneMemClass.coe_one, map_one, mul_one]; exact Subtype.ext hr.symm⟩
    · by_cases h0 : (z : FractionRing R) = 0
      · exact ⟨(0, 1), by rw [OneMemClass.coe_one, map_one, mul_one, map_zero]; exact Subtype.ext h0⟩
      · have h1 : z * algebraMap R S r = 1 := Subtype.ext (by
          change (z : FractionRing R) * algebraMap R (FractionRing R) r = 1
          rw [hr, mul_inv_cancel₀ h0])
        exact ⟨(1, ⟨r, IsUnit.of_mul_eq_one z (by rw [mul_comm]; exact h1)⟩), by rw [map_one]; exact h1⟩
  · rw [inj (congrArg Subtype.val h)]

section dedekind
variable (R : Type u) [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem dedekind_height (p : Ideal R) [p.IsPrime] (h : p ≠ ⊥) : p.height = 1 := by
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h _
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one (Localization.AtPrime p)
    (IsDiscreteValuationRing.not_isField (Localization.AtPrime p))] at h1
  exact_mod_cast h1.symm

/-- Dedekind domains (in particular `ℤ` and rings of integers) are Krull domains. -/
instance dedekind_isKrull : IsKrullDomain R where
  dvr p hp h := by
    have h0 : p ≠ ⊥ := by rintro rfl; simp at h
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h0 (Localization.AtPrime p)
  inter z hz := by
    let J : Ideal R :=
      { carrier := {r | ∃ a, z * algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) a}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro r s ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a + b, by rw [map_add, map_add, mul_add, ha, hb]⟩
        smul_mem' := by
          rintro c r ⟨a, ha⟩
          exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_left_comm, ha]⟩ }
    by_cases hJ : J = ⊤
    · obtain ⟨a, ha⟩ : (1 : R) ∈ J := hJ ▸ Submodule.mem_top
      exact ⟨a, by rw [← ha, map_one, mul_one]⟩
    exfalso
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J hJ
    have := hM.isPrime
    have hM0 : M ≠ ⊥ := by
      rintro rfl
      obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors R) z
      exact nonZeroDivisors.ne_zero b.2 (hle ⟨a, e⟩)
    obtain ⟨r, s, hs, h⟩ := hz M (dedekind_height R M hM0)
    exact hs (hle ⟨r, h⟩)
  finite r hr := by
    have h := Ideal.finite_factors (I := Ideal.span {r}) (by simpa using hr)
    refine (h.image fun v => v.asIdeal).subset ?_
    rintro p ⟨hp, hh, hrp⟩
    refine ⟨⟨p, hp, by rintro rfl; simp at hh⟩, ?_, rfl⟩
    exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hrp)

end dedekind

section ord
variable {R : Type u} [CommRing R] [IsDomain R] [IsKrullDomain R]

/-- Elements outside `p` have order `0` at `p`. -/
theorem ordAt_of_notMem (p : PrimeDivisor R) {r : R} (h : r ∉ p.1.asIdeal) : ordAt R p r = 0 := by
  have hu : IsUnit (algebraMap R (Localization.AtPrime p.1.asIdeal) r) :=
    IsLocalization.map_units (M := p.1.asIdeal.primeCompl) _ ⟨r, h⟩
  obtain ⟨v, hv⟩ := hu
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p.1.asIdeal)
  unfold ordAt
  rw [IsDiscreteValuationRing.addVal_def _ v hϖ 0 (by rw [pow_zero, mul_one, hv])]
  rfl

/-- A generator of `p` has order `1` at `p`. -/
theorem ordAt_generator (p : PrimeDivisor R) {r : R} (h : p.1.asIdeal = Ideal.span {r}) :
    ordAt R p r = 1 := by
  have hi : Irreducible (algebraMap R (Localization.AtPrime p.1.asIdeal) r) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    have e := congrArg (Ideal.map (algebraMap R (Localization.AtPrime p.1.asIdeal))) h
    rwa [Ideal.map_span, Set.image_singleton] at e
  unfold ordAt
  rw [IsDiscreteValuationRing.addVal_uniformizer hi]
  rfl

end ord

/-- The class group of a principal ideal domain is trivial. -/
theorem pid_classGroup_trivial (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Subsingleton (DivisorClassGroup R) := by
  classical
  refine QuotientAddGroup.subsingleton_iff.2 (eq_top_iff.2 fun D _ => ?_)
  induction D using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single P n =>
    have h1 : Finsupp.single P n = n • Finsupp.single P (1 : ℤ) := by simp
    rw [h1]
    refine zsmul_mem ?_ n
    obtain ⟨r, hr⟩ := IsPrincipalIdealRing.principal P.1.asIdeal
    have hr' : P.1.asIdeal = Ideal.span {r} := hr
    have h0 : P.1.asIdeal ≠ ⊥ := by
      intro h; have := P.2; rw [h] at this; simp at this
    have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by rw [hr']; simp)
    refine ⟨r, 1, hr0, one_ne_zero, fun Q => ?_⟩
    rw [ordAt_of_notMem Q (fun h => Q.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)), sub_zero,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; exact (ordAt_generator _ hr').symm
    · refine (ordAt_of_notMem Q fun hm => h ?_).symm
      have hle : P.1.asIdeal ≤ Q.1.asIdeal := by
        rw [hr']; exact (Ideal.span_singleton_le_iff_mem _).2 hm
      have := (P.1.isPrime.isMaximal h0).eq_of_le Q.1.isPrime.ne_top hle
      exact Subtype.ext (PrimeSpectrum.ext this)

/-- The property can fail: a one-dimensional globally perinormal domain is integrally closed
(so a non-normal one-dimensional domain such as `ℤ[2i]` fails; that example is not formalized here). -/
theorem integrallyClosed_of_globallyPerinormal (R : Type u) [CommRing R] [IsDomain R]
    [Ring.DimensionLEOne R] (h : GloballyPerinormal R) : IsIntegrallyClosed R := by
  have inj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hinj : Function.Injective (algebraMap R (integralClosure R (FractionRing R))) := fun x y e =>
    inj (congrArg Subtype.val e)
  have hGD : Algebra.HasGoingDown R (integralClosure R (FractionRing R)) := by
    refine ⟨fun {p} hp Q hQ hlt => ⟨⊥, bot_le, Ideal.isPrime_bot, ⟨?_⟩⟩⟩
    have h0 : p = ⊥ := by
      by_contra hne
      exact (hp.isMaximal hne).ne_top ((hp.isMaximal hne).1.2 _ hlt |> fun e => (hQ.under R).ne_top e |>.elim)
    rw [h0]
    ext r
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
    exact ⟨fun e => by rw [e, map_zero], fun e => hinj (by rw [e, map_zero])⟩
  obtain ⟨W, hW⟩ := h _ hGD
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨⟨r, w⟩, e⟩ :=
    IsLocalization.surj W (⟨z, hz⟩ : integralClosure R (FractionRing R))
  have hw : IsUnit (algebraMap R (integralClosure R (FractionRing R)) w) :=
    IsLocalization.map_units _ w
  have : FaithfulSMul R (integralClosure R (FractionRing R)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hw' : IsUnit (w : R) :=
    isUnit_of_map_unit (algebraMap R (integralClosure R (FractionRing R))) _ hw
  obtain ⟨v, hv⟩ := hw'
  have e' : z * algebraMap R (FractionRing R) w = algebraMap R (FractionRing R) r :=
    congrArg Subtype.val e
  refine ⟨r * ↑v⁻¹, ?_⟩
  rw [map_mul, ← e', mul_assoc, ← map_mul, ← hv, Units.mul_inv, map_one, mul_one]

example : Subsingleton (DivisorClassGroup ℤ) := pid_classGroup_trivial ℤ

end KRULLGP
