import DENSQ2.SLoc

/-! # Rings of S-integers of number fields satisfy the paper's assumptions -/

namespace DENSQ2
open Set IsDedekindDomain NumberField HeightOneSpectrum WithZero


variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The ring of `S`-integers: `|x|_v ≤ 1` at every finite place outside `S`. The full set of places
in the paper is `S` together with all archimedean places. -/
abbrev OS : Type _ := (S : Set (HeightOneSpectrum (𝓞 K))).integer K

instance : IsDedekindDomain (OS K S) := by
  obtain ⟨a, ha0, ha⟩ := exists_gen S
  have := isLocalization_integer S K ha0 ha
  exact IsLocalization.isDedekindDomain (𝓞 K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha0) (OS K S)

instance : IsFractionRing (OS K S) K := by
  obtain ⟨a, ha0, ha⟩ := exists_gen S
  have := isLocalization_integer S K ha0 ha
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) (OS K S) K

instance : Ring.HasFiniteQuotients (OS K S) := by
  obtain ⟨a, ha0, ha⟩ := exists_gen S
  have := isLocalization_integer S K ha0 ha
  exact finiteQuotients_of_away a

instance : Countable (OS K S) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  infer_instance

lemma exists_over (p : Nat.Primes) : ∃ v : HeightOneSpectrum (𝓞 K), ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  have hp : ¬ IsUnit ((p : ℕ) : 𝓞 K) := by
    intro h
    have h1 := h.map (Algebra.norm ℤ)
    have h2 : Algebra.norm ℤ ((p : ℕ) : 𝓞 K) = (p : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
      have := Algebra.norm_algebraMap (S := 𝓞 K) ((p : ℕ) : ℤ)
      simpa using this
    rw [h2, isUnit_pow_iff Module.finrank_pos.ne'] at h1
    exact (Nat.prime_iff_prime_int.1 p.2).not_isUnit h1
  obtain ⟨M, hM, hpM⟩ := exists_max_ideal_of_mem_nonunits hp
  refine ⟨⟨M, hM.isPrime, ?_⟩, hpM⟩
  rintro rfl
  exact p.2.ne_zero (by exact_mod_cast (Ideal.mem_bot.1 hpM))

lemma prime_unique {A : Type*} [CommRing A] {I : Ideal A} (hI : I ≠ ⊤) {p q : Nat.Primes}
    (hp : ((p : ℕ) : A) ∈ I) (hq : ((q : ℕ) : A) ∈ I) : p = q := by
  by_contra h
  have hc : IsCoprime ((p : ℕ) : ℤ) ((q : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes p.2 q.2).2 fun h' => h (Subtype.ext h'))
  obtain ⟨u, w, huw⟩ := hc
  apply hI
  rw [Ideal.eq_top_iff_one]
  have : (u : A) * ((p : ℕ) : A) + (w : A) * ((q : ℕ) : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) huw
  rw [← this]
  exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hq)

instance : Infinite (HeightOneSpectrum (OS K S)) := by
  choose f hf using exists_over K
  have hfi : Function.Injective f := fun p q h =>
    prime_unique (f p).isPrime.ne_top (hf p) (h ▸ hf q)
  have hfin : (f ⁻¹' (S : Set (HeightOneSpectrum (𝓞 K)))).Finite := S.finite_toSet.preimage hfi.injOn
  have hinf : Infinite ↥(f ⁻¹' (S : Set (HeightOneSpectrum (𝓞 K))))ᶜ :=
    hfin.infinite_compl.to_subtype
  have key : ∀ p : ↥(f ⁻¹' (S : Set (HeightOneSpectrum (𝓞 K))))ᶜ,
      ∃ w : HeightOneSpectrum (OS K S), (((p : Nat.Primes) : ℕ) : (OS K S)) ∈ w.asIdeal := by
    rintro ⟨p, hpS⟩
    have hnu : ¬ IsUnit (((p : Nat.Primes) : ℕ) : (OS K S)) := by
      intro h
      obtain ⟨y, hy⟩ := h.exists_right_inv
      have h1 : ((p : ℕ) : K) * (y : K) = 1 := by exact_mod_cast congrArg Subtype.val hy
      have h2 := congrArg ((f p).valuation K) h1
      rw [map_mul, map_one] at h2
      have h3 : (f p).valuation K ((p : ℕ) : K) < 1 := by
        have := ((f p).valuation_lt_one_iff_mem (K := K) ((p : ℕ) : 𝓞 K)).2 (hf p)
        simpa using this
      have h4 : (f p).valuation K (y : K) ≤ 1 := y.2 _ hpS
      exact absurd h2 (mul_lt_one_of_lt_of_le h3 h4).ne
    obtain ⟨M, hM, hpM⟩ := exists_max_ideal_of_mem_nonunits hnu
    refine ⟨⟨M, hM.isPrime, ?_⟩, hpM⟩
    rintro rfl
    have h5 : ((p : ℕ) : K) = 0 := by exact_mod_cast congrArg Subtype.val (Ideal.mem_bot.1 hpM)
    exact p.2.ne_zero (by exact_mod_cast h5)
  choose g hg using key
  refine Infinite.of_injective g fun p q h => Subtype.ext ?_
  exact prime_unique (g p).isPrime.ne_top (hg p) (h ▸ hg q)

end DENSQ2
