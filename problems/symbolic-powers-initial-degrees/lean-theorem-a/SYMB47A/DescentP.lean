import SYMB47A.Params
import SYMB47A.HeightOne
import SYMB47A.Graded

/-! The descent step in characteristic `p` with the uniform constant `max 1 (N-1)`. -/

open MvPolynomial IsLocalRing

namespace SYMB47A

variable {k : Type*} [Field k] {N : ℕ}

/-- A prime strictly inside the irrelevant ideal has an infinite residue field. -/
theorem infinite_residue {P : Ideal (MvPolynomial (Fin (N + 1)) k)} [hP : P.IsPrime]
    (hlt : P < irr (Fin (N + 1)) k) : Infinite (ResidueField (Localization.AtPrime P)) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let f : MvPolynomial (Fin (N + 1)) k →+* ResidueField (Localization.AtPrime P) :=
    (residue (Localization.AtPrime P)).comp (algebraMap _ (Localization.AtPrime P))
  have hker : RingHom.ker f = P := by
    ext x
    rw [RingHom.mem_ker]
    change residue _ (algebraMap _ (Localization.AtPrime P) x) = 0 ↔ _
    rw [residue_eq_zero_iff, ← Ideal.mem_comap]
    exact (Ideal.ext_iff.1 (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P) x)
  have hfin2 : Finite (MvPolynomial (Fin (N + 1)) k ⧸ P) := by
    rw [← hker]
    exact Finite.of_injective _ (RingHom.kerLift_injective f)
  have hmax : P.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  exact hlt.ne (hmax.eq_of_le irr_isMaximal.ne_top hlt.le)

/-- Its local ring has dimension at most `N`. -/
theorem finrank_le {P : Ideal (MvPolynomial (Fin (N + 1)) k)} [hP : P.IsPrime]
    (hlt : P < irr (Fin (N + 1)) k) : (maximalIdeal (Localization.AtPrime P)).spanFinrank ≤ N := by
  have h1 : ((maximalIdeal (Localization.AtPrime P)).spanFinrank : WithBot ℕ∞) = P.height := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  have hirr : (irr (Fin (N + 1)) k).IsPrime := irr_isMaximal.isPrime
  have h2 : P.height < (irr (Fin (N + 1)) k).height := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  have h3 : ((irr (Fin (N + 1)) k).height : WithBot ℕ∞) ≤ ((N + 1 : ℕ) : WithBot ℕ∞) := by
    refine Ideal.height_le_ringKrullDim_of_isPrime.trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have h4 : P.height = ((maximalIdeal (Localization.AtPrime P)).spanFinrank : ℕ∞) := by
    exact_mod_cast h1.symm
  have h5 : (irr (Fin (N + 1)) k).height ≤ ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
  rw [h4] at h2
  have h6 := h2.trans_le h5
  have h7 := Nat.cast_lt.1 h6
  omega

variable [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
/-- The local step at one prime. -/
theorem local_step {P : Ideal (MvPolynomial (Fin (N + 1)) k)} [hP : P.IsPrime]
    (hlt : P < irr (Fin (N + 1)) k) {I : Ideal (MvPolynomial (Fin (N + 1)) k)} (hI : I ≠ ⊥) (hIP : I ≤ P)
    {q n : ℕ} (hq : 0 < q) {H : MvPolynomial (Fin (N + 1)) k}
    (hH : algebraMap _ (Localization.AtPrime P) (H ^ q) ∈ (I ^ n).map (algebraMap _ (Localization.AtPrime P)))
    (i : Fin (N + 1)) :
    algebraMap _ (Localization.AtPrime P) (H ^ (q - 1) * pderiv i H) ∈
      (I ^ (n - max 1 (N - 1))).map (algebraMap _ (Localization.AtPrime P)) := by
  have hdom : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hN : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hinf := infinite_residue hlt
  have hle := finrank_le hlt
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (N + 1)) k) (Localization.AtPrime P)) :=
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  rw [Ideal.map_pow, map_pow] at hH
  rw [Ideal.map_pow, map_mul, map_pow, ← dl_apply]
  set J := I.map (algebraMap (MvPolynomial (Fin (N + 1)) k) (Localization.AtPrime P)) with hJ
  have hJm : J ≤ maximalIdeal (Localization.AtPrime P) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hIP
  have hJ0 : J ≠ ⊥ := by
    rw [hJ, Ne, Ideal.map_eq_bot_iff_of_injective hinj]; exact hI
  have hm0 : maximalIdeal (Localization.AtPrime P) ≠ ⊥ := fun h => hJ0 (le_bot_iff.1 (h ▸ hJm))
  have hD0 : (maximalIdeal (Localization.AtPrime P)).spanFinrank ≠ 0 := by
    rw [Ne, Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)]; exact hm0
  by_cases hD1 : (maximalIdeal (Localization.AtPrime P)).spanFinrank = 1
  · have hprin := ((Submodule.spanFinrank_eq_one_iff _).1 hD1).1
    have hnf : ¬ IsField (Localization.AtPrime P) := fun h => hm0 (isField_iff_maximalIdeal_eq.1 h)
    have hdvr : IsDiscreteValuationRing (Localization.AtPrime P) :=
      ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) hnf).out 1 5).2 hprin
    exact Ideal.pow_le_pow_right (by omega) (height_one (dl P i) hJm hJ0 hq hH)
  · exact Ideal.pow_le_pow_right (by omega) (local_all P p rfl (by omega) hJm hq hH i)

include p in
theorem descent_p {I : Ideal (MvPolynomial (Fin (N + 1)) k)} (hI : IsGraded I) (h0 : I ≠ ⊥)
    (hirr : irr (Fin (N + 1)) k ∉ associatedPrimes _ (MvPolynomial (Fin (N + 1)) k ⧸ I)) {n : ℕ}
    (F : MvPolynomial (Fin (N + 1)) k) (d : ℕ)
    (hF : F ∈ symbolicPower I n) (hF0 : F ≠ 0) (hd : F.IsHomogeneous d) (hpos : 0 < d) :
    ∃ L ∈ symbolicPower I (n - max 1 (N - 1)), L ≠ 0 ∧ L.IsHomogeneous (d - 1) := by
  obtain ⟨H, q, e, i, hq, rfl, rfl, hH, hi⟩ := exists_eq_pow p d F hd hF0 hpos
  refine ⟨H ^ (q - 1) * pderiv i H, ?_, mul_ne_zero (pow_ne_zero _ ?_) hi, ?_⟩
  · simp only [symbolicPower, Ideal.mem_iInf] at hF ⊢
    intro P hP
    have hprime : P.IsPrime := hP.isPrime
    have hIP : I ≤ P := by
      have := IsAssociatedPrime.annihilator_le hP
      rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
    have hlt : P < irr (Fin (N + 1)) k := lt_of_le_of_ne (ass_le_irr hI hP) fun h => hirr (h ▸ hP)
    exact local_step p hlt h0 hIP hq (hF P hP) i
  · rintro rfl; exact hi (map_zero _)
  · have h1 := (hH.pow (q - 1)).mul (hH.pderiv (i := i))
    have he : 0 < e := Nat.pos_of_mul_pos_left hpos
    have h2 : e * (q - 1) + (e - 1) = q * e - 1 := by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have : (q' + 1) * (e' + 1) = (e' + 1) * q' + e' + 1 := by ring
      simp only [Nat.add_sub_cancel]
      omega
    rwa [h2] at h1

end SYMB47A

#print axioms SYMB47A.descent_p
