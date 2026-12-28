import KRULLGP.Graded

/-! `R = T_0` is a Krull domain; its height-one primes are the `pp π`. -/

universe u

namespace KRULLGP
namespace Cox
variable {k T : Type u} [Field k] [CommRing T] [IsDomain T] [Algebra k T] (D : Cox k T)

local notation "K" => FractionRing D.R

theorem coe_ne_zero {r : D.R} (h : r ≠ 0) : (r : T) ≠ 0 := fun h' => h (Subtype.ext h')

theorem algK_inj : Function.Injective (algebraMap D.R K) := IsFractionRing.injective _ _

/-- Avoidance: a prime `q` containing none of the `pp π`, `π ∈ s`, misses some multiple of `s.prod`. -/
theorem avoid_prod (q : Ideal D.R) [hq : q.IsPrime] (s : Multiset T) (hs : ∀ p ∈ s, ¬ D.pp p ≤ q) :
    ∃ r ∉ q, s.prod ∣ ((r : D.R) : T) := by
  induction s using Multiset.induction with
  | empty => exact ⟨1, fun h => hq.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | cons p s ih =>
    obtain ⟨r, hr, hd⟩ := ih fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    obtain ⟨r', h1, h2⟩ := SetLike.not_le_iff_exists.1 (hs p (Multiset.mem_cons_self _ _))
    refine ⟨r' * r, fun h => (hq.mem_or_mem h).elim h2 hr, ?_⟩
    rw [Multiset.prod_cons]
    exact mul_dvd_mul ((D.mem_pp).1 h1) hd

/-- Cancel common prime factors. -/
theorem cancel (s : Multiset T) (hs : ∀ p ∈ s, D.HP p) (a : T) :
    ∃ (e a' : T) (t : Multiset T), a = e * a' ∧ s.prod = e * t.prod ∧ ∀ p ∈ t, D.HP p ∧ ¬ p ∣ a' := by
  induction s using Multiset.induction with
  | empty => exact ⟨1, a, 0, by simp, by simp, by simp⟩
  | cons p s ih =>
    obtain ⟨e, a', t, h1, h2, h3⟩ := ih fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    by_cases hd : p ∣ a'
    · obtain ⟨a'', rfl⟩ := hd
      refine ⟨e * p, a'', t, by rw [h1]; ring, by rw [Multiset.prod_cons, h2]; ring, fun q hq => ?_⟩
      exact ⟨(h3 q hq).1, fun h => (h3 q hq).2 (h.mul_left _)⟩
    · refine ⟨e, a', p ::ₘ t, h1, by rw [Multiset.prod_cons, Multiset.prod_cons, h2]; ring, ?_⟩
      intro q hq
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact ⟨hs _ (Multiset.mem_cons_self _ _), hd⟩
      · exact h3 q hq

/-- Every `z` in `Frac R` is `a'/t.prod` with all primes in `t` really occurring in the denominator. -/
theorem denom (z : K) : ∃ (a b : D.R) (t : Multiset T) (g : T), b ≠ 0 ∧
    z * algebraMap D.R K b = algebraMap D.R K a ∧ (a : T) * t.prod = b * g ∧
    ∀ p ∈ t, D.HP p ∧ ¬ InLocalizationAt D.R (D.pp p) z := by
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors D.R) z
  have hb : (b : D.R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨s, hs, v, hv⟩ := D.primes' (b : D.R).2 (D.coe_ne_zero hb)
  obtain ⟨c, a', t, h1, h2, h3⟩ := D.cancel s hs a
  have hbT : ((b : D.R) : T) ≠ 0 := D.coe_ne_zero hb
  refine ⟨a, b, t, a' * ↑v⁻¹, hb, e, ?_, fun p hp => ⟨(h3 p hp).1, ?_⟩⟩
  · rw [← hv, h2, h1]
    calc c * a' * t.prod = c * t.prod * a' * (v * ↑v⁻¹) := by rw [Units.mul_inv]; ring
      _ = _ := by ring
  · rintro ⟨r, σ, hσ, h⟩
    rw [mem_pp] at hσ
    have e1 : a * σ = b * r := by
      apply D.algK_inj
      rw [map_mul, map_mul, ← h, ← e]; ring
    have e2 : (a : T) * σ = b * r := congrArg Subtype.val e1
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h2
      exact hbT (by rw [← hv, h2, zero_mul])
    have e3 : a' * (σ : T) = t.prod * (v * r) := by
      apply mul_left_cancel₀ hc
      rw [← mul_assoc, ← h1, e2, ← hv, h2]; ring
    have : p ∣ a' * (σ : T) := e3 ▸ (Multiset.dvd_prod hp).mul_right _
    exact ((h3 p hp).1.1.dvd_or_dvd this).elim (h3 p hp).2 hσ

/-- Clearing the denominator. -/
theorem denom_clear (z : K) : ∃ t : Multiset T, (∀ p ∈ t, D.HP p ∧ ¬ InLocalizationAt D.R (D.pp p) z) ∧
    ∀ s : D.R, t.prod ∣ (s : T) → ∃ r : D.R, z * algebraMap D.R K s = algebraMap D.R K r := by
  obtain ⟨a, b, t, g, hb, e, h, ht⟩ := D.denom z
  refine ⟨t, ht, ?_⟩
  rintro s ⟨w, hw⟩
  have hbT : (b : T) ≠ 0 := D.coe_ne_zero hb
  have e1 : (b : T) * (g * w) = a * s := by rw [hw, ← mul_assoc, ← h]; ring
  have hm : g * w ∈ D.H 0 := by
    refine D.div_mem b.2 hbT ?_
    rw [e1]; exact (a * s).2
  refine ⟨⟨g * w, hm⟩, ?_⟩
  have hbK : algebraMap D.R K b ≠ 0 := fun h => hb (D.algK_inj (by rw [h, map_zero]))
  apply mul_right_cancel₀ hbK
  rw [mul_right_comm, e, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change (a : T) * s = g * w * b
  rw [← e1]; ring

/-- Every nonzero prime of `R` contains some `pp π`. -/
theorem exists_pp_le (q : Ideal D.R) [hq : q.IsPrime] {r : D.R} (hr : r ∈ q) (h0 : r ≠ 0) :
    ∃ p, D.HP p ∧ p ∣ (r : T) ∧ D.pp p ≤ q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, ha⟩ := D.primes' r.2 (D.coe_ne_zero h0)
  obtain ⟨σ, hσ, hd⟩ := D.avoid_prod q s fun p hp =>
    hcon p (hs p hp) ((Multiset.dvd_prod hp).trans ha.dvd)
  obtain ⟨e, he⟩ := ha.symm.dvd.trans hd
  have hm : e ∈ D.H 0 := D.div_mem r.2 (D.coe_ne_zero h0) (by rw [← he]; exact σ.2)
  exact hσ ((show σ = r * ⟨e, hm⟩ from Subtype.ext he) ▸ q.mul_mem_right _ hr)

theorem height_one {q : Ideal D.R} [hq : q.IsPrime] (h : q.height = 1) :
    ∃ p, D.HP p ∧ D.pp p = q := by
  have h0 : q ≠ ⊥ := by rintro rfl; simp at h
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨p, hp, -, hle⟩ := D.exists_pp_le q hr hr0
  refine ⟨p, hp, ?_⟩
  by_contra hne
  have := hp.pp_prime
  have : q.FiniteHeight := ⟨Or.inr (by rw [h]; simp)⟩
  have hlt := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hle hne)
  rw [hp.height, h] at hlt
  exact lt_irrefl _ hlt

variable {D}
theorem HP.pp_eq_of_dvd {p q : T} (hp : D.HP p) (hq : D.HP q) (h : p ∣ q) : D.pp p = D.pp q := by
  have := hp.1.associated_of_dvd hq.1 h
  ext r
  rw [mem_pp, mem_pp, this.dvd_iff_dvd_left]

theorem HP.assoc_of_pp_eq {p q : T} (hp : D.HP p) (hq : D.HP q) (h : D.pp p = D.pp q) :
    Associated p q := by
  obtain ⟨hpp, n, hn⟩ := hp
  obtain ⟨hqp, m, hm⟩ := hq
  obtain ⟨w, hw, hd⟩ := D.avoid hqp hm (-n)
  have h1 : p * w ∈ D.R := by have := D.mul_mem hn hw; rwa [add_neg_cancel] at this
  have h2 : (⟨p * w, h1⟩ : D.R) ∈ D.pp q := by rw [← h, mem_pp]; exact dvd_mul_right _ _
  rw [mem_pp] at h2
  exact (hqp.associated_of_dvd hpp ((hqp.dvd_or_dvd h2).resolve_right hd)).symm

variable (D)
instance isKrullDomain : IsKrullDomain D.R where
  dvr q hq h := by
    obtain ⟨p, hp, rfl⟩ := D.height_one h
    exact hp.dvr
  inter z hz := by
    obtain ⟨t, ht, hs⟩ := D.denom_clear z
    have : t = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro p hp
      have := (ht p hp).1.pp_prime
      exact (ht p hp).2 (hz _ (ht p hp).1.height)
    obtain ⟨r, hr⟩ := hs 1 (by simp [this])
    exact ⟨r, by rw [← hr, map_one, mul_one]⟩
  finite r h0 := by
    classical
    obtain ⟨s, hs, ha⟩ := D.primes' r.2 (D.coe_ne_zero h0)
    refine ((s.toFinset.image D.pp).finite_toSet).subset ?_
    rintro q ⟨hq, h, hr⟩
    obtain ⟨p, hp, rfl⟩ := D.height_one h
    rw [mem_pp] at hr
    obtain ⟨p', hp', hd⟩ := hp.1.exists_mem_multiset_dvd (hr.trans ha.symm.dvd)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨p', Multiset.mem_toFinset.2 hp', (hp.pp_eq_of_dvd (hs p' hp') hd).symm⟩

end Cox
end KRULLGP
