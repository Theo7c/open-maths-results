import Mathlib

/-! # S-integers as a localisation -/

namespace DENSQ2
open Set IsDedekindDomain NumberField HeightOneSpectrum WithZero

section general
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (S : Finset (HeightOneSpectrum R))

lemma pow_principal [Finite (ClassGroup R)] (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ n ≠ 0, ∃ a, I ^ n = Ideal.span {a} := by
  have hI' : I ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero hI
  obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨I, hI'⟩)).exists_pow_eq_one
  have h1 : ClassGroup.mk0 ⟨I ^ n, pow_mem hI' n⟩ = 1 := by
    rw [← h, ← map_pow]; rfl
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff _).1 h1
  exact ⟨n, hn.ne', a, ha⟩

/-- An element lying in exactly the primes of `S`. -/
lemma exists_gen [Finite (ClassGroup R)] :
    ∃ a : R, a ≠ 0 ∧ ∀ v : HeightOneSpectrum R, a ∈ v.asIdeal ↔ v ∈ S := by
  have hI0 : ∏ v ∈ S, v.asIdeal ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  obtain ⟨n, hn, a, ha⟩ := pow_principal _ hI0
  refine ⟨a, ?_, fun v => ?_⟩
  · rintro rfl
    exact pow_ne_zero n hI0 (by rw [ha]; simp)
  · have hv := v.isPrime
    rw [← Ideal.span_singleton_le_iff_mem, ← ha, hv.pow_le_iff hn, hv.prod_le]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have : w.asIdeal = v.asIdeal := w.isMaximal.eq_of_le hv.ne_top hwv
      exact HeightOneSpectrum.ext this ▸ hw
    · exact fun h => ⟨v, h, le_rfl⟩

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

lemma val_one_iff (v : HeightOneSpectrum R) (a : R) :
    v.valuation K (algebraMap R K a) = 1 ↔ a ∉ v.asIdeal := valuation_eq_one_iff_notMem v

/-- `S`-integers are `R[1/a]`. -/
lemma isLocalization_integer {a : R} (ha0 : a ≠ 0)
    (ha : ∀ v : HeightOneSpectrum R, a ∈ v.asIdeal ↔ v ∈ S) :
    IsLocalization.Away a ((S : Set (HeightOneSpectrum R)).integer K) := by
  classical
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have haK : algebraMap R K a ≠ 0 := by simpa using (map_ne_zero_iff _ hinj).2 ha0
  refine IsLocalization.Away.mk a ?_ ?_ ?_
  · refine IsUnit.of_mul_eq_one ⟨(algebraMap R K a)⁻¹, fun v hv => ?_⟩ ?_
    · rw [map_inv₀, (val_one_iff K v a).2 (fun h => hv ((ha v).1 h)), inv_one]
    · ext; exact mul_inv_cancel₀ haK
  · intro x
    have hN : ∀ v : HeightOneSpectrum R, ∃ N : ℕ, v ∈ S →
        ∀ n, N ≤ n → v.valuation K (algebraMap R K a) ^ n * v.valuation K (x : K) ≤ 1 := by
      intro v
      by_cases hx : (x : K) = 0
      · exact ⟨0, by simp [hx]⟩
      have hvx : v.valuation K (x : K) ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      refine ⟨(log (v.valuation K (x : K))).natAbs, fun hv n hn => ?_⟩
      have h1 : v.valuation K (algebraMap R K a) ≤ exp (-1 : ℤ) := by
        rw [valuation_of_algebraMap]
        have := (v.intValuation_le_pow_iff_mem a 1).2 (by simpa using (ha v).2 hv)
        simpa using this
      calc _ ≤ exp (-1 : ℤ) ^ n * exp (log (v.valuation K (x : K))) := by
            rw [exp_log hvx]; gcongr
        _ = exp (-(n:ℤ) + log (v.valuation K (x : K))) := by
            rw [exp_add, ← exp_nsmul]; simp
        _ ≤ exp 0 := by
            rw [exp_le_exp]
            have := Int.le_natAbs (a := log (v.valuation K (x : K)))
            omega
        _ = 1 := exp_zero
    choose N hN using hN
    set n := S.sup N
    have h2 : ∀ v : HeightOneSpectrum R, v.valuation K (algebraMap R K a ^ n * x) ≤ 1 := by
      intro v
      rw [map_mul, map_pow]
      by_cases hv : v ∈ S
      · exact hN v hv n (Finset.le_sup hv)
      · rw [(val_one_iff K v a).2 (fun h => hv ((ha v).1 h)), one_pow, one_mul]
        exact x.2 v hv
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ h2
    refine ⟨n, r, ?_⟩
    ext
    change (x : K) * (algebraMap R K a) ^ n = algebraMap R K r
    rw [hr]; ring
  · intro x y hxy
    refine ⟨0, ?_⟩
    have := congrArg (Subtype.val) hxy
    simpa using hinj this

omit [IsDedekindDomain R] in
lemma finiteQuotients_of_away [Ring.HasFiniteQuotients R] {D : Type*} [CommRing D] [IsDomain D]
    [Algebra R D] (a : R) [IsLocalization.Away a D] :
    Ring.HasFiniteQuotients D := by
  constructor
  intro I hI
  have hu : IsUnit (algebraMap R D a) := IsLocalization.Away.algebraMap_isUnit a
  have hs : ∀ x : D, ∃ (n : ℕ) (r : R), x * algebraMap R D a ^ n = algebraMap R D r :=
    fun x => IsLocalization.Away.surj a x
  let φ : R →+* D ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap R D)
  have hker : RingHom.ker φ ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨n, r, hr⟩ := hs x
    intro h
    have : r ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk I (algebraMap R D r) = 0
      rw [← hr, Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right _ hx
    rw [h, Ideal.mem_bot] at this
    rw [this, map_zero] at hr
    exact (mul_ne_zero hx0 (hu.pow n).ne_zero) hr
  have hfin : Finite (R ⧸ RingHom.ker φ) := Ring.HasFiniteQuotients.finiteQuotient hker
  have hT : Finite φ.range :=
    Finite.of_equiv _ (RingHom.quotientKerEquivRange φ).toEquiv
  have hua : IsUnit (φ a) := hu.map (Ideal.Quotient.mk I)
  -- the inverse of `a` is in the range
  have : ∃ t ∈ φ.range, φ a * t = 1 := by
    let f : φ.range → φ.range := fun t => ⟨φ a, a, rfl⟩ * t
    have hf : Function.Injective f := by
      intro s t h
      exact Subtype.ext (hua.mul_left_cancel (congrArg Subtype.val h))
    obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.1 hf) 1
    exact ⟨t, t.2, congrArg Subtype.val ht⟩
  obtain ⟨t, ht, hat⟩ := this
  have hsurj : ∀ y : D ⧸ I, y ∈ φ.range := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n, r, hr⟩ := hs x
    have h1 : Ideal.Quotient.mk I x * φ a ^ n = φ r := by
      change Ideal.Quotient.mk I x * (Ideal.Quotient.mk I (algebraMap R D a)) ^ n =
        Ideal.Quotient.mk I (algebraMap R D r)
      rw [← hr, map_mul, map_pow]
    have h2 : Ideal.Quotient.mk I x = φ r * t ^ n := by
      rw [← h1, mul_assoc, ← mul_pow, hat, one_pow, mul_one]
    rw [h2]
    exact φ.range.mul_mem ⟨r, rfl⟩ (φ.range.pow_mem ht n)
  exact Finite.of_surjective (fun s : φ.range => (s : D ⧸ I)) fun y => ⟨⟨y, hsurj y⟩, rfl⟩

end general

end DENSQ2
