import KRULLGP.Prime

/-! Lemma 1 (3): if `T` is factorial then so is `Adj u`. -/

universe u v w

namespace KRULLGP
namespace Adj
open MvPolynomial UniqueFactorizationMonoid

variable {T : Type u} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T] {I : Type v} (u : I → T)

/-- Number of prime factors. -/
noncomputable def om (t : T) : ℕ := (factors t).card

theorem om_mul {a b : T} (ha : a ≠ 0) (hb : b ≠ 0) : om (a * b) = om a + om b := by
  unfold om
  rw [Multiset.card_eq_card_of_rel (factors_mul ha hb), Multiset.card_add]

theorem om_pow {p : T} (hp : Prime p) (n : ℕ) : om (p ^ n) = n := by
  unfold om
  rw [Multiset.card_eq_card_of_rel (factors_pow n), Multiset.card_nsmul,
    card_factors_of_irreducible hp.irreducible, mul_one]

/-- Total degree in the `x_i`. -/
noncomputable def dg (α : I →₀ ℤ) : ℤ := α.sum fun _ n => n

theorem dg_add (α β : I →₀ ℤ) : dg (α + β) = dg α + dg β :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem dg_single (i : I) (n : ℤ) : dg (Finsupp.single i n) = n := Finsupp.sum_single_index rfl

variable (hu : ∀ i, Prime (u i))
include hu

theorem uu_measure (α : I →₀ ℤ) : 0 ≤ (om (uu u α) : ℤ) + dg α := by
  classical
  induction α using Finsupp.induction with
  | zero => simp [dg]
  | single_add i n α hi hn ih =>
    have hd : Disjoint (Finsupp.single i n).support α.support :=
      Finset.disjoint_of_subset_left Finsupp.support_single_subset (by simpa using hi)
    have e : uu u (Finsupp.single i n + α) = u i ^ (-n).toNat * uu u α := by
      unfold uu
      rw [Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index (by simp)]
    rw [e, om_mul (pow_ne_zero _ (hu i).ne_zero) (uu_ne_zero u (fun i => (hu i).ne_zero) α),
      om_pow (hu i), dg_add, dg_single]
    push_cast; omega

theorem measure_nonneg (f : Adj u) (α) (h : (ι u f).coeff α ≠ 0) :
    0 ≤ (om ((ι u f).coeff α) : ℤ) + dg α := by
  obtain ⟨g, -, hc⟩ := exists_normal u f
  rw [hc] at h ⊢
  rw [om_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  have := uu_measure u hu α
  push_cast; omega

omit [IsDomain T] [UniqueFactorizationMonoid T] hu in
/-- Monomials in the `x_i`. -/
noncomputable def M : Submonoid (Adj u) := Submonoid.closure (Set.range (x u))

/-- Dividing out all factors `x_i` terminates. -/
theorem remove (n : ℕ) : ∀ (f : Adj u) (α), (ι u f).coeff α ≠ 0 →
    (om ((ι u f).coeff α) : ℤ) + dg α = n → ∃ s ∈ M u, ∃ q, f = s * q ∧ ∀ i, ¬ x u i ∣ q := by
  induction n with
  | zero =>
    intro f α h h0
    refine ⟨1, one_mem _, f, by simp, ?_⟩
    rintro i ⟨g, rfl⟩
    have e : (ι u (x u i * g)).coeff α = (ι u g).coeff (α - Finsupp.single i 1) := by
      rw [map_mul, ι_x, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (α - Finsupp.single i 1), one_mul]
      intro m _; constructor
      · intro h; rw [← h]; simp
      · rintro rfl; simp
    rw [e] at h h0
    have := measure_nonneg u hu g _ h
    rw [sub_eq_add_neg, dg_add, ← Finsupp.single_neg, dg_single] at this
    push_cast at h0; rw [sub_eq_add_neg, ← Finsupp.single_neg] at h0; omega
  | succ n ih =>
    intro f α h h0
    by_cases hx : ∃ i, x u i ∣ f
    · obtain ⟨i, g, rfl⟩ := hx
      have e : (ι u (x u i * g)).coeff α = (ι u g).coeff (α - Finsupp.single i 1) := by
        rw [map_mul, ι_x, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (α - Finsupp.single i 1), one_mul]
        intro m _; constructor
        · intro h; rw [← h]; simp
        · rintro rfl; simp
      rw [e] at h h0
      obtain ⟨s, hs, q, rfl, hq⟩ := ih g _ h (by
        have : dg (α - Finsupp.single i 1) = dg α - 1 := by
          rw [sub_eq_add_neg, dg_add, ← Finsupp.single_neg, dg_single]; ring
        rw [this]; push_cast at h0; omega)
      exact ⟨x u i * s, mul_mem (Submonoid.subset_closure ⟨i, rfl⟩) hs, q, by ring, hq⟩
    · exact ⟨1, one_mem _, f, by simp, fun i h => hx ⟨i, h⟩⟩

omit [IsDomain T] [UniqueFactorizationMonoid T] hu

/-- `T[x_i] → Adj u`. -/
noncomputable def jj : MvPolynomial I T →+* Adj u := eval₂Hom (c u) (x u)

theorem jj_X (i : I) : jj u (X i) = x u i := by simp [jj]
theorem jj_C (t : T) : jj u (C t) = c u t := by simp [jj]

/-- Exponents as integers. -/
noncomputable def up (m : I →₀ ℕ) : I →₀ ℤ := m.mapRange (fun n : ℕ => (n : ℤ)) rfl

theorem up_add (m m' : I →₀ ℕ) : up (m + m') = up m + up m' := by
  ext i; simp [up]

theorem up_inj : Function.Injective (up (I := I)) := by
  intro m m' h; ext i
  have := DFunLike.congr_fun h i
  simpa [up] using this

theorem ι_jj_monomial (m : I →₀ ℕ) (a : T) : ι u (jj u (monomial m a)) = .single (up m) a := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    have : (monomial 0 a : MvPolynomial I T) = C a := rfl
    rw [this, jj_C, ι_c]
    congr 1
  | single_add i n m _ _ ih =>
    rw [add_comm, monomial_add_single, map_mul, map_mul, ih, map_pow, map_pow, jj_X, ι_x,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, up_add]
    congr 1
    · congr 1; ext j; simp [up, Finsupp.single_apply]
    · simp

theorem coeff_ι_jj (F : MvPolynomial I T) (m : I →₀ ℕ) : (ι u (jj u F)).coeff (up m) = F.coeff m := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial m' a =>
    rw [ι_jj_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial]
    simp only [up_inj.eq_iff]
  | add p q hp hq =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, MvPolynomial.coeff_add]

theorem jj_injective : Function.Injective (jj u) := by
  intro F G h
  ext m
  rw [← coeff_ι_jj u, h, coeff_ι_jj]

/-- Clearing the `y_i` by a monomial in the `x_i`. -/
theorem clear (f : Adj u) : ∃ s ∈ M u, ∃ F, s * f = jj u F := by
  induction f using induction with
  | hc t => exact ⟨1, one_mem _, C t, by rw [jj_C, one_mul]⟩
  | ha f g hf hg =>
    obtain ⟨s, hs, F, h⟩ := hf
    obtain ⟨s', hs', G, h'⟩ := hg
    obtain ⟨S, rfl⟩ : ∃ S, s = jj u S := by
      clear h
      induction hs using Submonoid.closure_induction with
      | mem s h => obtain ⟨i, rfl⟩ := h; exact ⟨X i, (jj_X u i).symm⟩
      | one => exact ⟨1, (map_one _).symm⟩
      | mul a b _ _ ha hb =>
        obtain ⟨A, rfl⟩ := ha; obtain ⟨B, rfl⟩ := hb; exact ⟨A * B, (map_mul _ _ _).symm⟩
    obtain ⟨S', rfl⟩ : ∃ S, s' = jj u S := by
      clear h'
      induction hs' using Submonoid.closure_induction with
      | mem s h => obtain ⟨i, rfl⟩ := h; exact ⟨X i, (jj_X u i).symm⟩
      | one => exact ⟨1, (map_one _).symm⟩
      | mul a b _ _ ha hb =>
        obtain ⟨A, rfl⟩ := ha; obtain ⟨B, rfl⟩ := hb; exact ⟨A * B, (map_mul _ _ _).symm⟩
    refine ⟨_, mul_mem hs hs', S' * F + S * G, ?_⟩
    rw [map_add, map_mul, map_mul, ← h, ← h']; ring
  | hx f i hf =>
    obtain ⟨s, hs, F, h⟩ := hf
    exact ⟨s, hs, F * X i, by rw [map_mul, jj_X, ← h]; ring⟩
  | hy f i hf =>
    obtain ⟨s, hs, F, h⟩ := hf
    refine ⟨s * x u i, mul_mem hs (Submonoid.subset_closure ⟨i, rfl⟩), F * C (u i), ?_⟩
    rw [map_mul, jj_C, ← h, ← xy]; ring

theorem M_lift {s : Adj u} (hs : s ∈ M u) : ∃ S, s = jj u S ∧ ∀ q, Prime q → q ∣ S → ∃ i, q ∣ X i := by
  induction hs using Submonoid.closure_induction with
  | mem s h => obtain ⟨i, rfl⟩ := h; exact ⟨X i, (jj_X u i).symm, fun q _ h => ⟨i, h⟩⟩
  | one => exact ⟨1, (map_one _).symm, fun q hq h => (hq.not_isUnit (isUnit_of_dvd_one h)).elim⟩
  | mul a b _ _ ha hb =>
    obtain ⟨A, rfl, hA⟩ := ha; obtain ⟨B, rfl, hB⟩ := hb
    exact ⟨A * B, (map_mul _ _ _).symm, fun q hq h => (hq.dvd_or_dvd h).elim (hA q hq) (hB q hq)⟩

variable [IsDomain T] (hu : ∀ i, Prime (u i)) (hne : ∀ i j, i ≠ j → ¬ u i ∣ u j)
include hu hne

theorem dvd_of_M {s q f : Adj u} (hs : s ∈ M u) (hq : ∀ i, ¬ x u i ∣ q) (h : q ∣ s * f) : q ∣ f := by
  have := isDomain u fun i => (hu i).ne_zero
  induction hs using Submonoid.closure_induction generalizing f with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨g, hg⟩ := h
    have hx := prime_x u hu hne i
    obtain ⟨g', rfl⟩ := (hx.dvd_or_dvd (show x u i ∣ q * g from ⟨f, hg.symm⟩)).resolve_left (hq i)
    exact ⟨g', mul_left_cancel₀ hx.ne_zero (by rw [hg]; ring)⟩
  | one => simpa using h
  | mul a b _ _ ha hb => exact hb (ha (by rwa [← mul_assoc]))

theorem factorial [UniqueFactorizationMonoid T] : UniqueFactorizationMonoid (Adj u) := by
  have := isDomain u fun i => (hu i).ne_zero
  rw [iff_exists_prime_mem_of_isPrime]
  intro Q hQ0 hQ
  by_cases hx : ∃ i, x u i ∈ Q
  · obtain ⟨i, hi⟩ := hx
    exact ⟨_, hi, prime_x u hu hne i⟩
  push Not at hx
  have hMQ : ∀ s ∈ M u, s ∉ Q := by
    intro s hs
    induction hs using Submonoid.closure_induction with
    | mem s h => obtain ⟨i, rfl⟩ := h; exact hx i
    | one => exact fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | mul a b _ _ ha hb => exact fun h => (hQ.mem_or_mem h).elim ha hb
  -- a prime of `T[x]` in `Q`
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  obtain ⟨s, hs, F, hF⟩ := clear u f
  have hs0 : s ≠ 0 := fun h => hMQ s hs (h ▸ Q.zero_mem)
  have hQ' : (Q.comap (jj u)).IsPrime := Ideal.comap_isPrime _ _
  have hQ'0 : Q.comap (jj u) ≠ ⊥ := by
    intro h
    have : F ∈ Q.comap (jj u) := by rw [Ideal.mem_comap, ← hF]; exact Q.mul_mem_left _ hf
    rw [h, Ideal.mem_bot] at this
    rw [this, map_zero] at hF
    exact (mul_ne_zero hs0 hf0) hF
  obtain ⟨q, hqQ, hq⟩ := hQ'.exists_mem_prime_of_ne_bot hQ'0
  rw [Ideal.mem_comap] at hqQ
  have hqX : ∀ i, ¬ q ∣ X i := by
    rintro i h
    have := (map_dvd (jj u) h)
    rw [jj_X] at this
    exact hx i (Q.mem_of_dvd this hqQ)
  have hjq : jj u q ≠ 0 := fun h => hq.ne_zero (jj_injective u (by rw [h, map_zero]))
  -- remove the factors `x_i`
  obtain ⟨q₀, r, hr, hq₀, hnd⟩ : ∃ q₀, ∃ r ∈ M u, jj u q = r * q₀ ∧ ∀ i, ¬ x u i ∣ q₀ := by
    have h1 : ι u (jj u q) ≠ 0 := fun h =>
      hjq (ι_injective u (fun i => (hu i).ne_zero) (by rw [h, map_zero]))
    obtain ⟨α, hα⟩ : ∃ α, (ι u (jj u q)).coeff α ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h1 (by ext α; rw [hcon α]; rfl)
    obtain ⟨r, hr, q₀, h, h'⟩ := remove u hu _ _ α hα
      (Int.toNat_of_nonneg (measure_nonneg u hu _ α hα)).symm
    exact ⟨q₀, r, hr, h, h'⟩
  have hq₀0 : q₀ ≠ 0 := by rintro rfl; rw [mul_zero] at hq₀; exact hjq hq₀
  obtain ⟨R, rfl, hR⟩ := M_lift u hr
  refine ⟨q₀, (hQ.mem_or_mem (hq₀ ▸ hqQ)).resolve_left (hMQ _ hr), hq₀0, ?_, ?_⟩
  · rintro hunit
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hunit
    obtain ⟨s', hs', V, hV⟩ := clear u v
    obtain ⟨S', rfl, hS'⟩ := M_lift u hs'
    have : q * V = R * S' := by
      apply jj_injective u
      rw [map_mul, map_mul, hq₀, ← hV]
      calc _ = jj u R * jj u S' * (q₀ * v) := by ring
        _ = _ := by rw [hv, mul_one]
    rcases hq.dvd_or_dvd (⟨V, this.symm⟩ : q ∣ R * S') with h | h
    · obtain ⟨i, hi⟩ := hR q hq h; exact hqX i hi
    · obtain ⟨i, hi⟩ := hS' q hq h; exact hqX i hi
  · rintro f g ⟨h, hh⟩
    obtain ⟨s₁, hs₁, F, hF⟩ := clear u f
    obtain ⟨s₂, hs₂, G, hG⟩ := clear u g
    obtain ⟨s₃, hs₃, H, hH⟩ := clear u h
    obtain ⟨S₁, rfl, hS₁⟩ := M_lift u hs₁
    obtain ⟨S₂, rfl, hS₂⟩ := M_lift u hs₂
    obtain ⟨S₃, rfl, hS₃⟩ := M_lift u hs₃
    have e : q * (H * S₁ * S₂) = R * S₃ * (F * G) := by
      apply jj_injective u
      simp only [map_mul]
      rw [hq₀, ← hF, ← hG, ← hH]
      calc _ = jj u R * jj u S₁ * jj u S₂ * jj u S₃ * (q₀ * h) := by ring
        _ = _ := by rw [← hh]; ring
    have back : ∀ (f : Adj u) (S₁ F), jj u S₁ ∈ M u → jj u S₁ * f = jj u F → q ∣ F → q₀ ∣ f := by
      intro f S₁ F hs₁ hF hd
      refine dvd_of_M u hu hne hs₁ hnd ?_
      rw [hF]
      exact (Dvd.intro_left _ hq₀.symm).trans (map_dvd (jj u) hd)
    rcases hq.dvd_or_dvd (⟨_, e.symm⟩ : q ∣ R * S₃ * (F * G)) with h | h
    · exfalso
      rcases hq.dvd_or_dvd h with h | h
      · obtain ⟨i, hi⟩ := hR q hq h; exact hqX i hi
      · obtain ⟨i, hi⟩ := hS₃ q hq h; exact hqX i hi
    · rcases hq.dvd_or_dvd h with h | h
      · exact Or.inl (back f S₁ F hs₁ hF h)
      · exact Or.inr (back g S₂ G hs₂ hG h)

end Adj
end KRULLGP
