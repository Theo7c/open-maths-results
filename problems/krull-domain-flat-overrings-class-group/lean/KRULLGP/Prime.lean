import KRULLGP.Adjoin

/-! Lemma 1: `Adj u` is a domain, primes of `T` not dividing any `u_i` stay prime, `x_i` and `y_i` are prime. -/

universe u v w

namespace KRULLGP
namespace Adj
open MvPolynomial

variable {T : Type u} [CommRing T] [IsDomain T] {I : Type v} (u : I → T)

theorem uu_ne_zero (hu : ∀ i, u i ≠ 0) (α : I →₀ ℤ) : uu u α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hu i)

theorem ι_injective (hu : ∀ i, u i ≠ 0) : Function.Injective (ι u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨g, hg, hc⟩ := exists_normal u f
  have : g = 0 := by
    ext α
    have := hc α
    rw [hf] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (uu_ne_zero u hu α)
  rw [hg, this, Finsupp.sum_zero_index]

theorem isDomain (hu : ∀ i, u i ≠ 0) : IsDomain (Adj u) :=
  (ι_injective u hu).isDomain (ι u)

omit [IsDomain T] in
theorem coeff_single_zero_mul (p : T) (f : Lau T I) (α : I →₀ ℤ) :
    (AddMonoidAlgebra.single 0 p * f).coeff α = p * f.coeff α := by
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff α (by simp)]

/-- `p ∣ all coefficients` is a prime condition on Laurent polynomials. -/
theorem coeff_dvd_prime {p : T} (hp : Prime p) {f g : Lau T I} (h : ∀ α, p ∣ (f * g).coeff α) :
    (∀ α, p ∣ f.coeff α) ∨ ∀ α, p ∣ g.coeff α := by
  have := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  let φ := AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (Ideal.Quotient.mk (Ideal.span {p}))
  have key : ∀ f : Lau T I, φ f = 0 ↔ ∀ α, p ∣ f.coeff α := by
    intro f
    have h1 : ∀ α, (φ f).coeff α = 0 ↔ p ∣ f.coeff α := fun α => by
      rw [AddMonoidAlgebra.coeff_mapRingHom, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro h α
      rw [← h1, h]; rfl
    · intro h
      ext α
      rw [(h1 α).2 (h α)]; rfl
  rw [← key, map_mul, mul_eq_zero] at h
  rwa [key, key] at h

theorem c_dvd_coeff {p : T} {f : Adj u} (h : c u p ∣ f) (α) : p ∣ (ι u f).coeff α := by
  obtain ⟨g, rfl⟩ := h
  rw [map_mul, ι_c, coeff_single_zero_mul]
  exact dvd_mul_right _ _

theorem dvd_of_c_dvd {p q : T} (h : c u p ∣ c u q) : p ∣ q := by
  have := c_dvd_coeff u h 0
  rwa [ι_c, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this

theorem prime_not_dvd_uu {p : T} (hp : Prime p) {α : I →₀ ℤ} (h : ∀ i, α i < 0 → ¬ p ∣ u i) :
    ¬ p ∣ uu u α := by
  intro hd
  obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).1 hd
  change p ∣ u i ^ (-(α i)).toNat at hi
  by_cases h0 : α i < 0
  · exact h i h0 (hp.dvd_of_dvd_pow hi)
  · rw [show (-(α i)).toNat = 0 by omega, pow_zero] at hi
    exact hp.not_isUnit (isUnit_of_dvd_one hi)

theorem c_dvd_iff {p : T} (hp : Prime p) (hpu : ∀ i, ¬ p ∣ u i) (f : Adj u) :
    c u p ∣ f ↔ ∀ α, p ∣ (ι u f).coeff α := by
  refine ⟨fun h α => c_dvd_coeff u h α, fun h => ?_⟩
  obtain ⟨g, hg, hc⟩ := exists_normal u f
  rw [hg]
  refine Finset.dvd_sum fun α _ => Dvd.dvd.mul_right (map_dvd _ ?_) _
  have := h α
  rw [hc] at this
  exact (hp.dvd_or_dvd this).resolve_right (prime_not_dvd_uu u hp fun i _ => hpu i)

theorem prime_c {p : T} (hu : ∀ i, u i ≠ 0) (hp : Prime p) (hpu : ∀ i, ¬ p ∣ u i) :
    Prime (c u p) := by
  refine ⟨fun h => hp.ne_zero ?_, fun h => hp.not_isUnit ?_, fun f g h => ?_⟩
  · have := dvd_of_c_dvd u (p := 0) (q := p) (by rw [h]; exact dvd_zero _)
    exact zero_dvd_iff.1 this
  · exact isUnit_of_dvd_one (dvd_of_c_dvd u (by rw [map_one]; exact h.dvd))
  · rw [c_dvd_iff u hp hpu, map_mul] at h
    rw [c_dvd_iff u hp hpu, c_dvd_iff u hp hpu]
    exact coeff_dvd_prime hp h

variable (hu : ∀ i, Prime (u i)) (hne : ∀ i j, i ≠ j → ¬ u i ∣ u j)
include hu hne

theorem y_dvd_iff (j : I) (f : Adj u) : y u j ∣ f ↔ ∀ α, u j ∣ (ι u f).coeff α := by
  constructor
  · rintro ⟨g, rfl⟩ α
    have : ι u (y u j) = .single 0 (u j) * .single (Finsupp.single j (-1)) 1 := by
      rw [ι_y, AddMonoidAlgebra.single_mul_single]; simp
    rw [map_mul, this, mul_assoc, coeff_single_zero_mul]
    exact dvd_mul_right _ _
  · intro h
    obtain ⟨g, hg, hc⟩ := exists_normal u f
    rw [hg]
    refine Finset.dvd_sum fun α _ => ?_
    by_cases h0 : α j < 0
    · refine Dvd.dvd.mul_left ?_ _
      rw [mon_split u α j]
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ ?_) _) _
      omega
    · refine Dvd.dvd.mul_right ?_ _
      have h1 := h α
      rw [hc] at h1
      have h2 := (hu j).dvd_or_dvd h1 |>.resolve_right (prime_not_dvd_uu u (hu j) fun i hi => by
        refine hne j i ?_
        rintro rfl; exact h0 hi)
      refine dvd_trans ?_ (map_dvd (c u) h2)
      rw [← xy]; exact dvd_mul_left _ _

theorem prime_y (j : I) : Prime (y u j) := by
  refine ⟨fun h => ?_, fun h => ?_, fun f g h => ?_⟩
  · have := ι_y u j
    rw [h, map_zero, eq_comm, AddMonoidAlgebra.single_eq_zero] at this
    exact (hu j).ne_zero this
  · have := (y_dvd_iff u hu hne j 1).1 h.dvd 0
    rw [map_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
    exact (hu j).not_isUnit (isUnit_of_dvd_one this)
  · rw [y_dvd_iff u hu hne, map_mul] at h
    rw [y_dvd_iff u hu hne, y_dvd_iff u hu hne]
    exact coeff_dvd_prime (hu j) h

omit [IsDomain T] hu hne in
/-- Exchange all `x_i` and `y_i`. -/
noncomputable def swap : Adj u →+* Adj u :=
  lift u (c u) (y u) (x u) fun i => by rw [mul_comm, xy]

omit [IsDomain T] hu hne in
theorem swap_swap : (swap u).comp (swap u) = RingHom.id _ :=
  hom_ext (by simp [swap]) (by simp [swap]) (by simp [swap])

theorem prime_x (j : I) : Prime (x u j) := by
  let e : Adj u ≃+* Adj u := RingEquiv.ofRingHom (swap u) (swap u) (swap_swap u) (swap_swap u)
  have h : e (x u j) = y u j := by change swap u (x u j) = _; simp [swap]
  exact (MulEquiv.prime_iff e).1 (h ▸ prime_y u hu hne j)

end Adj
end KRULLGP
