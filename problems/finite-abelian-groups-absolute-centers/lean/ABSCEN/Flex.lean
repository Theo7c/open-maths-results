import ABSCEN.Setup

/-! With one field missing, a power map of `A` is compatible with Frobenius on the others. -/

namespace ABSCEN

namespace Dat

variable {D : Dat}

theorem flexD (i0 : D.I) : ∃ (w : ℕ) (t : D.I → ℕ), (Nat.card (D.A D.a)).Coprime w ∧
    (∀ i, i ≠ i0 → ∀ x, D.χ i x ^ (D.P.p i ^ t i) = D.χ i x ^ w) ∧
    ∀ x : D.A D.a, x ^ w = x → x ∈ ZA D.χ := by
  obtain ⟨w, t, h1, h2, h3, h4, h5⟩ := D.P.flex D.Q_pos i0
  have hu : ∀ {N : ℕ} {u : ZMod N}, u * -u = 1 → IsUnit u := fun h => IsUnit.of_mul_eq_one _ h
  have hMw : ∀ i, (w : ZMod (D.M D.a i)) = -1 := by
    intro i; exact cast_neg_one (D.M_dvd_Q i) h1
  refine ⟨w, t, ?_, ?_, ?_⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_pi, Nat.card_pi]
    refine Nat.Coprime.mul_left (Nat.Coprime.prod_left fun i _ => ?_)
      (Nat.Coprime.prod_left fun i _ => ?_)
    · rw [Nat.card_zmod, Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, hMw]
      exact isUnit_one.neg
    · rw [Nat.card_zmod, Nat.coprime_comm, ← ZMod.isUnit_iff_coprime]
      exact hu (by rw [mul_neg, ← sq, h3, neg_neg])
  · intro i hi x
    have hβ : D.β i ^ (D.P.p i ^ t i) = D.β i ^ w := by
      refine pow_eq_of_cast (D.βpow i) ?_
      have h' : (D.P.p i : ZMod (D.M D.a i)) = -1 := cast_neg_one (D.M_dvd_Q i) (D.P.hpQ i)
      rw [Nat.cast_pow, h', (h2 i).neg_one_pow, hMw]
    have hζ : D.ζ i ^ (D.P.p i ^ t i) = D.ζ i ^ w :=
      pow_eq_of_cast (D.ζpow i) (by rw [Nat.cast_pow]; exact h4 i hi)
    have hζ' : D.ζ' i ^ (D.P.p i ^ t i) = D.ζ' i ^ w := by
      refine pow_eq_of_cast (D.ζ'pow i) ?_
      have h := h5 (i - 1) (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      rw [Nat.cast_pow]; exact h
    rw [χ_apply, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul, ← pow_mul, mul_comm _ (D.P.p i ^ t i), mul_comm _ (D.P.p i ^ t i),
      mul_comm _ (D.P.p i ^ t i), mul_comm _ w, mul_comm _ w, mul_comm _ w,
      pow_mul, pow_mul, pow_mul, pow_mul, pow_mul, pow_mul, hβ, hζ, hζ']
  · intro x hx
    have hx' : w • x.toAdd = x.toAdd := hx
    have hself : D.χ = χc (D := D) (c := D.a) (fun _ => le_rfl) := by
      funext i; exact (χc_self i).symm
    rw [hself, mem_ZA_iff]
    refine ⟨funext fun k => ?_, fun i => ?_⟩
    · have h := congrFun (congrArg Prod.snd hx') k
      replace h : w • x.toAdd.2 k = x.toAdd.2 k := h
      rw [nsmul_eq_mul] at h
      have h6 : ((w : ZMod (D.P.s k)) - 1) * x.toAdd.2 k = 0 := by rw [sub_mul, h, one_mul, sub_self]
      refine (mul_eq_zero.mp h6).resolve_left fun h7 => ?_
      have h8 := h3 k
      rw [sub_eq_zero.mp h7, one_pow] at h8
      have : Fact (2 < D.P.s k) := ⟨lt_of_le_of_ne (D.P.hs k).two_le (D.P.hs2 k).symm⟩
      exact ZMod.neg_one_ne_one h8.symm
    · have h := congrFun (congrArg Prod.fst hx') i
      replace h : w • x.toAdd.1 i = x.toAdd.1 i := h
      rw [nsmul_eq_mul, hMw, neg_one_mul] at h
      have h2x : 2 • x.toAdd.1 i = 0 := by
        rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
      by_cases ha : D.a i = 0
      · have : D.M D.a i = 1 := by unfold M MM hh; simp [ha]
        exact eq_zero_of_one this _
      by_cases hq : D.q i = 2
      · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero ha
        rw [he, pow_succ, mul_smul, hq, h2x, smul_zero]
      · have : (2 : ℕ).Coprime (D.M D.a i) := Nat.Coprime.pow_right _
          ((Nat.coprime_primes Nat.prime_two (D.hq i)).mpr (Ne.symm hq))
        rw [eq_zero_of_nsmul (m := D.M D.a i) this h2x, smul_zero]

end Dat

end ABSCEN
