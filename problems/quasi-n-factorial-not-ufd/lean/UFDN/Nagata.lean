import UFDN.Defs

/-! Nagata's criterion in the form needed: `P ⊆ Q ⊆ P[1/x]`, `P` a UFD, `x` prime in `Q`. -/

namespace UFDN

theorem primes_of_pow_mul {Q : Type*} [CommRing Q] [IsDomain Q] {x : Q} (hx : Prime x) (n : ℕ) :
    ∀ (q : Q) (f : Multiset Q), (∀ p ∈ f, Prime p) → Associated f.prod (x ^ n * q) →
      ∃ g : Multiset Q, (∀ p ∈ g, Prime p) ∧ Associated g.prod q := by
  classical
  induction n with
  | zero => intro q f hf h; exact ⟨f, hf, by simpa using h⟩
  | succ n ih =>
    intro q f hf h
    have h1 : x ∣ f.prod := h.dvd_iff_dvd_right.mpr ⟨x ^ n * q, by ring⟩
    obtain ⟨p, hp, hxp⟩ := hx.exists_mem_multiset_dvd h1
    have h2 : Associated x p := hx.associated_of_dvd (hf p hp) hxp
    obtain ⟨g, rfl⟩ := Multiset.exists_cons_of_mem hp
    rw [Multiset.prod_cons, pow_succ', mul_assoc] at h
    exact ih q g (fun p hp => hf p (Multiset.mem_cons_of_mem hp))
      (Associated.of_mul_left h h2.symm (hf p hp).ne_zero)

theorem nagata {P Q : Type*} [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P]
    [CommRing Q] [IsDomain Q] (ι : P →+* Q) (hι : Function.Injective ι) (x : P)
    (hx : Prime (ι x)) (hloc : ∀ q, ∃ (n : ℕ) (p : P), ι x ^ n * q = ι p)
    (hfin : ∀ q : Q, q ≠ 0 → ∃ (m : ℕ) (q' : Q), q = ι x ^ m * q' ∧ ¬ ι x ∣ q') :
    UniqueFactorizationMonoid Q := by
  have hdiv : ∀ {a c f : Q} (r : ℕ), ¬ ι x ∣ a → a ∣ ι x ^ r * f → a ∣ f := by
    rintro a c f r ha ⟨c, hc⟩
    have h1 : ι x ^ r ∣ a * c := ⟨f, hc.symm⟩
    obtain ⟨e, rfl⟩ := hx.pow_dvd_of_dvd_mul_left r ha h1
    refine ⟨e, mul_left_cancel₀ (pow_ne_zero r hx.ne_zero) ?_⟩
    rw [hc]; ring
  -- each prime of `P` is a power of `x` times a unit or a prime of `Q`
  have claim : ∀ π : P, Prime π → ∃ g : Multiset Q, (∀ p ∈ g, Prime p) ∧
      Associated g.prod (ι π) := by
    intro π hπ
    have h0 : ι π ≠ 0 := fun h => hπ.ne_zero (hι (h.trans (map_zero ι).symm))
    obtain ⟨m, π', h1, h2⟩ := hfin _ h0
    have hrep : ∀ p ∈ Multiset.replicate m (ι x), Prime p := fun p hp => by
      rw [Multiset.eq_of_mem_replicate hp]; exact hx
    by_cases hu : IsUnit π'
    · refine ⟨Multiset.replicate m (ι x), hrep, ?_⟩
      rw [Multiset.prod_replicate, h1]
      exact (associated_mul_unit_right _ _ hu)
    · have hp : Prime π' := by
        refine ⟨by rintro rfl; simp at h2, hu, ?_⟩
        rintro f g ⟨h, hh⟩
        obtain ⟨r, f', hf⟩ := hloc f
        obtain ⟨s, g', hg⟩ := hloc g
        obtain ⟨t, h', hh'⟩ := hloc h
        have e : x ^ (m + t) * (f' * g') = π * (x ^ (r + s) * h') := by
          apply hι
          simp only [map_mul, map_pow, ← hf, ← hg, ← hh', h1]
          calc _ = ι x ^ (m + t + r + s) * (f * g) := by ring
            _ = _ := by rw [hh]; ring
        have hπ' : π' ∣ ι π := ⟨ι x ^ m, by rw [h1]; ring⟩
        rcases hπ.dvd_or_dvd (⟨_, e⟩ : π ∣ x ^ (m + t) * (f' * g')) with h3 | h3
        · exfalso
          have h4 : π' ∣ ι x := hπ'.trans (map_dvd ι (hπ.dvd_of_dvd_pow h3))
          obtain ⟨c, hc⟩ := h4
          rcases hx.dvd_or_dvd (hc ▸ dvd_refl (ι x) : ι x ∣ π' * c) with h5 | ⟨e, rfl⟩
          · exact h2 h5
          · apply hu
            refine IsUnit.of_mul_eq_one e (mul_left_cancel₀ hx.ne_zero ?_)
            calc ι x * (π' * e) = π' * (ι x * e) := by ring
              _ = ι x * 1 := by rw [← hc, mul_one]
        · rcases hπ.dvd_or_dvd h3 with h4 | h4
          · left
            exact hdiv (c := 0) r h2 (hf ▸ hπ'.trans (map_dvd ι h4))
          · right
            exact hdiv (c := 0) s h2 (hg ▸ hπ'.trans (map_dvd ι h4))
      refine ⟨π' ::ₘ Multiset.replicate m (ι x), fun p hp' => ?_, ?_⟩
      · rcases Multiset.mem_cons.mp hp' with rfl | h
        · exact hp
        · exact hrep p h
      · rw [Multiset.prod_cons, Multiset.prod_replicate, h1, mul_comm]
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun q hq => ?_
  obtain ⟨n, p, hp⟩ := hloc q
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact mul_ne_zero (pow_ne_zero n hx.ne_zero) hq hp
  obtain ⟨f, hf, hf'⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  have : ∀ f : Multiset P, (∀ p ∈ f, Prime p) →
      ∃ g : Multiset Q, (∀ p ∈ g, Prime p) ∧ Associated g.prod (ι f.prod) := by
    intro f
    induction f using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp, by simp⟩
    | cons a f ih =>
      intro h
      obtain ⟨g, hg, hg'⟩ := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
      obtain ⟨g1, hg1, hg1'⟩ := claim a (h a (Multiset.mem_cons_self a f))
      refine ⟨g1 + g, fun p hp => (Multiset.mem_add.mp hp).elim (hg1 p) (hg p), ?_⟩
      rw [Multiset.prod_add, Multiset.prod_cons, map_mul]
      exact hg1'.mul_mul hg'
  obtain ⟨g, hg, hg'⟩ := this f hf
  exact primes_of_pow_mul hx n q g hg (hp ▸ hg'.trans (hf'.map ι))
end UFDN
