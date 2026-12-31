import DENSQ2.FPole
import DENSQ2.FDefs

/-! # Rings of S-integers of global function fields satisfy the paper's assumptions -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain
open scoped RatFunc

/-- A function field in Mathlib's sense is a finite extension of `k(T)`, `T` transcendental. -/
theorem isFF_of_functionField (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra k⟮X⟯ F]
    [IsScalarTower k k⟮X⟯ F] [FunctionField k F] : IsFF k F := by
  set T : F := algebraMap k⟮X⟯ F RatFunc.X with hT
  have h1 : Transcendental k T :=
    (transcendental_algebraMap_iff (algebraMap k⟮X⟯ F).injective).2 RatFunc.transcendental_X
  refine ⟨T, h1, ?_⟩
  -- the image of `k(X)` lies in `k(T)`
  have h2 : ∀ x : k⟮X⟯, algebraMap k⟮X⟯ F x ∈ IntermediateField.adjoin k {T} := by
    intro x
    have h3 : x ∈ IntermediateField.adjoin k {(RatFunc.X : k⟮X⟯)} := by
      rw [RatFunc.adjoin_X]; trivial
    have h4 := (IntermediateField.mem_map _ (f := IsScalarTower.toAlgHom k k⟮X⟯ F)).2 ⟨x, h3, rfl⟩
    rw [IntermediateField.adjoin_map, image_singleton] at h4
    exact h4
  let _ : Algebra k⟮X⟯ (IntermediateField.adjoin k {T}) :=
    ((algebraMap k⟮X⟯ F).codRestrict (IntermediateField.adjoin k {T}).toSubfield.toSubring
      h2).toAlgebra
  have : IsScalarTower k⟮X⟯ (IntermediateField.adjoin k {T}) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮X⟯ _ F

section places
variable {F : Type*} [Field F]

lemma Place.ne_top (v : Place F) : v.ring ≠ ⊤ := by
  intro h
  apply IsDiscreteValuationRing.not_isField v.ring
  rw [h]
  exact Field.toIsField _

lemma Place.ring_injective : Function.Injective (Place.ring : Place F → ValuationSubring F) :=
  fun _ _ h => Place.ext h

/-- `|x|_v > 1` iff `x` is not in the valuation ring. -/
lemma Place.one_lt_abv (v : Place F) (x : F) :
    1 < v.abv x ↔ x ∉ v.ring := by
  constructor
  · intro h hx
    exact absurd ((IsDiscreteValuationRing.maximalIdeal v.ring).adicAbv_coe_le_one v.one_lt_q
      (K := F) (⟨x, hx⟩ : v.ring)) (not_le.2 h)
  · intro hx
    have hx0 : x ≠ 0 := fun h => hx (h ▸ v.ring.zero_mem)
    have hi := (v.ring.mem_or_inv_mem x).resolve_left hx
    have h1 : v.abv x⁻¹ < 1 := by
      refine ((IsDiscreteValuationRing.maximalIdeal v.ring).adicAbv_coe_lt_one_iff v.one_lt_q
        (K := F) (⟨x⁻¹, hi⟩ : v.ring)).2 ?_
      change (⟨x⁻¹, hi⟩ : v.ring) ∈ IsLocalRing.maximalIdeal v.ring
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have h2 : x⁻¹ * (y : F) = 1 := congrArg Subtype.val hy
      have h3 : x = y := by
        have := inv_eq_of_mul_eq_one_right h2
        rwa [inv_inv] at this
      exact hx (h3 ▸ y.2)
    rw [map_inv₀] at h1
    exact (inv_lt_one₀ (v.abv.pos hx0)).1 h1

variable (k : Type*) [Field k] [Finite k] [Algebra k F] [IsFF k F]

/-- Every valuation ring of `F` other than `F` is a place. -/
def place_of_ne_top {v : ValuationSubring F} (hv : v ≠ ⊤) : Place F :=
  ⟨v, (dvr_of_ne_top k hv).1, (dvr_of_ne_top k hv).2⟩

include k

variable (S : Finset (Place F))

/-- The valuation rings outside `S`. -/
def outside {F : Type*} [Field F] (S : Finset (Place F)) : Set (ValuationSubring F) := {v | ∀ u ∈ S, v ≠ u.ring}

lemma OF_eq : OF S = cap (outside S) := by
  ext x
  constructor
  · intro h v hv
    by_cases ht : v = ⊤
    · rw [ht]; trivial
    · exact h (place_of_ne_top k ht) fun hS => hv _ hS rfl
  · intro h v hv
    exact h v.ring fun u hu huv => hv (Place.ring_injective huv ▸ hu)

/-- An element with poles exactly at the places in `S`. -/
theorem exists_large_F : ∃ t : F, t ∈ OF S ∧ ∀ v ∈ S, 1 < v.abv t := by
  classical
  obtain ⟨t, ht⟩ := exists_poles k (S.image Place.ring) (by
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact u.ne_top)
  refine ⟨t, fun v hv => (ht _).2 fun h => ?_, fun v hv => (v.one_lt_abv t).2 fun h => ?_⟩
  · obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 h
    exact hv (Place.ring_injective huv ▸ hu)
  · exact (ht _).1 h (Finset.mem_image_of_mem _ hv)

/-- The `S`-integers of a global function field, `S` nonempty: a countable Dedekind domain with
fraction field `F`, finite quotients and infinitely many primes. -/
theorem OF_facts (hS : S.Nonempty) :
    IsFractionRing (OF S) F ∧ Ring.HasFiniteQuotients (OF S) ∧ IsDedekindDomain (OF S) := by
  obtain ⟨t, htS, ht⟩ := exists_large_F k S
  obtain ⟨u, hu⟩ := hS
  have htr : Transcendental k t := transcendental_of_notMem ((u.one_lt_abv t).1 (ht u hu))
  rw [OF_eq k S] at htS ⊢
  exact cap_facts k htr htS

theorem F_countable : Countable F := by
  obtain ⟨T, hT, h⟩ := IsFF.exists_gen (k := k) (F := F)
  have h1 : Countable (IntermediateField.adjoin k {T}) := by
    have hs : Function.Surjective fun p : Polynomial k × Polynomial k =>
        (⟨Polynomial.aeval T p.1 / Polynomial.aeval T p.2,
          (IntermediateField.mem_adjoin_simple_iff k _).2 ⟨p.1, p.2, rfl⟩⟩ :
          IntermediateField.adjoin k {T}) := by
      rintro ⟨x, hx⟩
      obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k x).1 hx
      exact ⟨(p, q), rfl⟩
    have : Countable (Polynomial k) := by
      have : Countable k := Finite.to_countable
      exact (Polynomial.toFinsuppIso k).toEquiv.countable_iff.2 inferInstance
    exact hs.countable
  exact (Module.finBasis (IntermediateField.adjoin k {T}) F).equivFun.injective.countable

theorem OF_infinite (hS : S.Nonempty) [IsDedekindDomain (OF S)] :
    Infinite (HeightOneSpectrum (OF S)) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (HeightOneSpectrum (OF S))
  obtain ⟨t, htS, ht⟩ := exists_large_F k S
  have hI : ∏ v : HeightOneSpectrum (OF S), v.asIdeal ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have haF : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hav : ∀ v : HeightOneSpectrum (OF S), a ∈ v.asIdeal := fun v =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) ha
  -- a large multiple of `a`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ v : S, 1 < (v : Place F).abv ((a : F) * t ^ m) := by
    refine (eventually_all.2 fun v : S => ?_).exists (f := atTop)
    have h1 : Tendsto (fun m : ℕ => (v : Place F).abv a * (v : Place F).abv t ^ m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (ht v v.2)).const_mul_atTop ((v : Place F).abv.pos haF)
    filter_upwards [h1.eventually_gt_atTop 1] with m hm
    rwa [map_mul, map_pow]
  set s : OF S := a * ⟨t, htS⟩ ^ m with hs
  have hsF : (s : F) = (a : F) * t ^ m := by simp [hs]
  have hsv : ∀ v ∈ S, (s : F) ∉ v.ring := fun v hv => by
    rw [hsF]; exact (v.one_lt_abv _).1 (hm ⟨v, hv⟩)
  have h1v : ∀ v ∈ S, ((1 + s : OF S) : F) ∉ v.ring := fun v hv h => by
    refine hsv v hv ?_
    have := sub_mem h v.ring.one_mem
    simpa using this
  obtain ⟨u, hu⟩ := hS
  have hunit : IsUnit (1 + s) := by
    by_contra hnu
    obtain ⟨M, hM, hsM⟩ := exists_max_ideal_of_mem_nonunits hnu
    have hM0 : M ≠ ⊥ := by
      rintro rfl
      have := Ideal.mem_bot.1 hsM
      exact h1v u hu (by rw [this]; exact u.ring.zero_mem)
    have h2 : s ∈ M := M.mul_mem_right _ (hav ⟨M, hM.isPrime, hM0⟩)
    exact hM.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using M.sub_mem hsM h2))
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  have hyF : ((1 + s : OF S) : F) * (y : F) = 1 := congrArg Subtype.val hy
  have hyi : ((1 + s : OF S) : F)⁻¹ = y := inv_eq_of_mul_eq_one_right hyF
  have halg : IsAlgebraic k (y : F) := by
    refine isAlgebraic_of_forall_mem fun v => ?_
    by_cases hv : v ∈ outside S
    · have h3 : (y : F) ∈ cap (outside S) := OF_eq k S ▸ y.2
      exact h3 v hv
    · simp only [outside, mem_ofPred_eq, not_forall, not_not] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [← hyi]
      exact (w.ring.mem_or_inv_mem _).resolve_left (h1v w hw)
  refine transcendental_of_notMem (k := k) (h1v u hu) ?_
  have := halg.inv
  rwa [← hyi, inv_inv] at this

end places

end DENSQ2
