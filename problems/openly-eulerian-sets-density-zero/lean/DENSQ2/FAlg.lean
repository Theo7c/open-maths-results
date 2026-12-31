import Mathlib

/-! # Global function fields: finite quotients, and valuation rings

No separability is used anywhere: finiteness of quotients comes from a rank count. -/

namespace DENSQ2
open Set Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

/-- A domain of finite rank over a principal ideal domain with finite quotients has finite
quotients. No finiteness as a module is assumed. -/
theorem finiteQuotients_of_rank (A K F D : Type*) [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] [Ring.HasFiniteQuotients A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field F] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    [FiniteDimensional K F] [CommRing D] [IsDomain D] [Algebra A D] [Algebra D F]
    [IsScalarTower A D F] (hDF : Function.Injective (algebraMap D F)) :
    Ring.HasFiniteQuotients D := by
  classical
  constructor
  intro I hI
  have hAF : Function.Injective (algebraMap A F) := by
    rw [IsScalarTower.algebraMap_eq A K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective A K)
  have hAD : Function.Injective (algebraMap A D) := by
    rw [IsScalarTower.algebraMap_eq A D F] at hAF
    exact Function.Injective.of_comp hAF
  have : Module.IsTorsionFree A D := by
    have : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective A D).2 hAD
    infer_instance
  have halgF : Algebra.IsAlgebraic A F := by
    have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
    exact Algebra.IsAlgebraic.trans A K F
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hxa : IsAlgebraic A x :=
    (isAlgebraic_algebraMap_iff hDF).1 (Algebra.IsAlgebraic.isAlgebraic (algebraMap D F x))
  set J : Ideal A := I.comap (algebraMap A D) with hJ
  have hJ0 : J ≠ ⊥ := Ideal.under_ne_bot_of_algebraic_mem hx0 hx hxa
  have : Finite (A ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ0
  have : Fintype (A ⧸ J) := Fintype.ofFinite _
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (D ⧸ I)
    (Fintype.card (A ⧸ J) ^ Module.finrank K F + 1)
  let M : Submodule A D := Submodule.span A ((T.image Quotient.out : Finset D) : Set D)
  have hMfin : Module.Finite A M := Module.Finite.span_finset A _
  have hMfree : Module.Free A M := inferInstance
  let b := Module.finBasis A M
  set r := Module.finrank A M
  have hr : r ≤ Module.finrank K F := by
    have h1 : LinearIndependent A fun i => algebraMap D F (b i) := by
      have h2 := b.linearIndependent.map' ((IsScalarTower.toAlgHom A D F).toLinearMap ∘ₗ
        M.subtype) (LinearMap.ker_eq_bot.2 (hDF.comp Subtype.val_injective))
      exact h2
    rw [LinearIndependent.iff_fractionRing (R := A) (K := K)] at h1
    simpa using h1.fintype_card_le_finrank
  have hmem : ∀ q : T, Quotient.out (q : D ⧸ I) ∈ M := fun q =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ q.2))
  let φ : T → (Fin r → A ⧸ J) := fun q i => Ideal.Quotient.mk J (b.repr ⟨_, hmem q⟩ i)
  have hφ : Function.Injective φ := by
    intro p q h
    have h1 : ∀ i, algebraMap A D (b.repr ⟨_, hmem p⟩ i - b.repr ⟨_, hmem q⟩ i) ∈ I := fun i =>
      (Ideal.Quotient.eq (I := J)).1 (congrFun h i)
    have h2 : ∀ q : T, Quotient.out (q : D ⧸ I) = ∑ i, b.repr ⟨_, hmem q⟩ i • ((b i : M) : D) := by
      intro q
      have := congrArg (M.subtype) (b.sum_repr ⟨_, hmem q⟩)
      rw [map_sum] at this
      simpa using this.symm
    have h3 : Quotient.out (p : D ⧸ I) - Quotient.out (q : D ⧸ I) ∈ I := by
      rw [h2 p, h2 q, ← Finset.sum_sub_distrib]
      refine I.sum_mem fun i _ => ?_
      rw [← sub_smul, Algebra.smul_def]
      exact I.mul_mem_right _ (h1 i)
    have h4 := (Ideal.Quotient.eq (I := I)).2 h3
    rw [Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at h4
    exact Subtype.ext h4
  have h5 := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_coe, hT, Fintype.card_fun, Fintype.card_fin] at h5
  have h6 := Nat.pow_le_pow_right (Fintype.card_pos (α := A ⧸ J)) hr
  omega

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- If `F` is finite over `k(T)`, it is finite over `k(w)` for every transcendental `w`. -/
theorem finite_adjoin {T w : F} (hT : FiniteDimensional k⟮T⟯ F) (hw : Transcendental k w) :
    FiniteDimensional k⟮w⟯ F := by
  have h1 : Algebra.trdeg k F ≤ 1 := by
    have : Algebra.IsAlgebraic (Algebra.adjoin k {T}) F := by
      have := IsLocalization.isAlgebraic k⟮T⟯ (nonZeroDivisors (Algebra.adjoin k {T}))
      exact Algebra.IsAlgebraic.trans (Algebra.adjoin k {T}) k⟮T⟯ F
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({T} : Set F)
  have h2 : AlgebraicIndependent k ![w] :=
    (algebraicIndependent_unique_type_iff).2 (by simpa using hw)
  have h3 : IsTranscendenceBasis k ![w] :=
    h2.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using h1)
  have h4 := h3.isAlgebraic_field
  have h5 : Algebra.IsAlgebraic k⟮w⟯ F := by
    rw [Matrix.range_cons, Matrix.range_empty, union_empty] at h4
    exact h4
  have : Algebra.EssFiniteType k k⟮T⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (finite_singleton T))
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k k⟮T⟯ F
  have : Algebra.EssFiniteType k⟮w⟯ F := Algebra.EssFiniteType.of_comp k k⟮w⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable (k F) in
/-- `F` is a finite extension of `k(T)` for some transcendental `T`. -/
class IsFF : Prop where
  exists_gen : ∃ T : F, Transcendental k T ∧ FiniteDimensional k⟮T⟯ F

lemma IsFF.finite [IsFF k F] {w : F} (hw : Transcendental k w) : FiniteDimensional k⟮w⟯ F := by
  obtain ⟨T, -, h⟩ := IsFF.exists_gen (k := k) (F := F)
  exact finite_adjoin h hw

variable [Finite k]

/-- Constants are roots of unity, so they lie in every valuation ring. -/
lemma mem_of_isAlgebraic (v : ValuationSubring F) {x : F} (hx : IsAlgebraic k x) : x ∈ v := by
  by_cases h0 : x = 0
  · exact h0 ▸ v.zero_mem
  have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : Finite k⟮x⟯ := Module.finite_of_finite k
  let y : k⟮x⟯ˣ := Units.mk0 ⟨x, mem_adjoin_simple_self k x⟩ (fun h => h0 (congrArg Subtype.val h))
  obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite y).exists_pow_eq_one
  have h1 : x ^ n = 1 := by
    have := congrArg (fun z : k⟮x⟯ˣ => ((z : k⟮x⟯) : F)) h
    simpa [y] using this
  rcases v.mem_or_inv_mem x with h | h
  · exact h
  · have h2 : x = x⁻¹ ^ (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, inv_pow]
      exact eq_inv_of_mul_eq_one_right (by rw [← pow_succ]; exact h1)
    rw [h2]
    exact pow_mem h _

lemma const_mem (v : ValuationSubring F) (c : k) : algebraMap k F c ∈ v :=
  mem_of_isAlgebraic v (isAlgebraic_algebraMap c)

lemma transcendental_of_notMem {v : ValuationSubring F} {x : F} (h : x ∉ v) : Transcendental k x :=
  fun hx => h (mem_of_isAlgebraic v hx)

omit [Finite k] in
/-- An element in every valuation ring is algebraic over `k`. -/
lemma isAlgebraic_of_forall_mem {x : F} (h : ∀ v : ValuationSubring F, x ∈ v) :
    IsAlgebraic k x := by
  have h1 : x ∈ (integralClosure (Subring.closure (range (algebraMap k F))) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1
  have h2 : IsIntegral (Subring.closure (range (algebraMap k F))) x := h1
  have h3 : ∀ y : Subring.closure (range (algebraMap k F)), IsIntegral k (y : F) := by
    rintro ⟨y, hy⟩
    rw [← RingHom.coe_range, Subring.closure_eq] at hy
    obtain ⟨c, rfl⟩ := hy
    exact isIntegral_algebraMap
  let _ : Algebra k (Subring.closure (range (algebraMap k F))) :=
    ((algebraMap k F).codRestrict _ fun c => Subring.subset_closure (mem_range_self c)).toAlgebra
  have : IsScalarTower k (Subring.closure (range (algebraMap k F))) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral k (Subring.closure (range (algebraMap k F))) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := F)).1 (h3 y)⟩
  exact (isIntegral_trans x h2).isAlgebraic

/-- Polynomials in `w`. -/
abbrev Pw (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (w : F) : Subalgebra k F :=
  Algebra.adjoin k {w}

omit [Finite k] in
lemma mem_Pw {w x : F} : x ∈ Pw k w ↔ ∃ p : k[X], aeval w p = x := by
  rw [Pw, Algebra.adjoin_singleton_eq_range_aeval]; rfl

/-- `k[w]` is a principal ideal domain with finite quotients. -/
lemma Pw_facts {w : F} (hw : Transcendental k w) :
    IsPrincipalIdealRing (Pw k w) ∧ Ring.HasFiniteQuotients (Pw k w) := by
  let e : k[X] →+* Pw k w := (aeval w : k[X] →ₐ[k] F).toRingHom.codRestrict (Pw k w)
    fun p => mem_Pw.2 ⟨p, rfl⟩
  have hs : Function.Surjective e := by
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := mem_Pw.1 hx
    exact ⟨p, rfl⟩
  have hi : Function.Injective e := by
    intro p q h
    exact transcendental_iff_injective.1 hw (congrArg Subtype.val h)
  refine ⟨IsPrincipalIdealRing.of_surjective e hs, ⟨fun {I} hI => ?_⟩⟩
  have h1 : I.comap e ≠ ⊥ := by
    intro h
    apply hI
    rw [← Ideal.map_comap_of_surjective e hs I, h, Ideal.map_bot]
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have h2 : Finite (k[X] ⧸ Ideal.span {g}) := by
    have : Module.Finite k (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
    exact Module.finite_of_finite (M := AdjoinRoot g) k
  let ψ : k[X] ⧸ Ideal.span {g} →+* Pw k w ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp e) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((I.comap e).mul_mem_left c hg)
  refine Finite.of_surjective ψ fun y => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, rfl⟩ := hs x
  exact ⟨Ideal.Quotient.mk _ p, rfl⟩

variable (k) in
/-- A subring of `F` that contains `k` and an element transcendental over `k` has finite
quotients. -/
theorem finiteQuotients [IsFF k F] (D : Subring F) (hk : ∀ c : k, algebraMap k F c ∈ D) {w : F}
    (hw : Transcendental k w) (hwD : w ∈ D) : Ring.HasFiniteQuotients D := by
  have := IsFF.finite hw
  obtain ⟨_, _⟩ := Pw_facts hw
  have hle : ∀ x : Pw k w, (x : F) ∈ D := fun x => by
    obtain ⟨p, hp⟩ := mem_Pw.1 x.2
    rw [← hp, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact D.mul_mem (hk _) (D.pow_mem hwD _)
  let _ : Algebra (Pw k w) D := ((algebraMap (Pw k w) F).codRestrict D hle).toAlgebra
  have : IsScalarTower (Pw k w) D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finiteQuotients_of_rank (Pw k w) k⟮w⟯ F D Subtype.val_injective

/-- A nonzero nonunit of a proper valuation ring. -/
lemma exists_small {v : ValuationSubring F} (hv : v ≠ ⊤) : ∃ w : F, w ≠ 0 ∧ w ∈ v ∧ w⁻¹ ∉ v := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ v := by
    by_contra h
    push Not at h
    exact hv (top_le_iff.1 fun x _ => h x)
  refine ⟨x⁻¹, ?_, (v.mem_or_inv_mem x).resolve_left hx, by rwa [inv_inv]⟩
  intro h
  rw [inv_eq_zero.1 h] at hx
  exact hx v.zero_mem

variable (k) in
/-- Every proper valuation ring of a global function field is discrete with finite residue
field. -/
theorem dvr_of_ne_top [IsFF k F] {v : ValuationSubring F} (hv : v ≠ ⊤) :
    IsDiscreteValuationRing v ∧ Finite (IsLocalRing.ResidueField v) := by
  obtain ⟨w, hw0, hwv, hwi⟩ := exists_small hv
  have hw : Transcendental k w := fun h => transcendental_of_notMem (k := k) hwi h.inv
  have : Ring.HasFiniteQuotients v :=
    finiteQuotients k v.toSubring (const_mem v) hw hwv
  have hm : IsLocalRing.maximalIdeal v ≠ ⊥ := by
    intro h
    have h1 : (⟨w, hwv⟩ : v) ∈ IsLocalRing.maximalIdeal v := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have h2 : w * (y : F) = 1 := congrArg Subtype.val hy
      exact hwi (inv_eq_of_mul_eq_one_right h2 ▸ y.2)
    rw [h] at h1
    exact hw0 (congrArg Subtype.val (Ideal.mem_bot.1 h1))
  exact ⟨{ not_a_field' := hm }, Ring.HasFiniteQuotients.finiteQuotient hm⟩

end

end DENSQ2
