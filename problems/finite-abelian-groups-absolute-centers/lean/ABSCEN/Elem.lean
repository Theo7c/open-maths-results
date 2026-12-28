import Mathlib

/-! Homomorphisms out of `ZMod n`, and roots of unity in finite fields. -/

namespace ABSCEN

theorem pow_eq_of_cast {G : Type*} [Group G] {u : G} {N x y : ℕ} (hu : u ^ N = 1)
    (h : (x : ZMod N) = y) : u ^ x = u ^ y :=
  pow_eq_pow_iff_modEq.mpr
    (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd (orderOf_dvd_of_pow_eq_one hu))

/-- `x ↦ u ^ x` on `ZMod N` when `u ^ N = 1`. -/
def zh {G : Type*} [Group G] (N : ℕ) [NeZero N] (u : G) (hu : u ^ N = 1) :
    Multiplicative (ZMod N) →* G :=
  MonoidHom.mk' (fun x => u ^ (x.toAdd).val) fun x y => by
    rw [← pow_add]; exact pow_eq_of_cast hu (by simp)

theorem zh_apply {G : Type*} [Group G] (N : ℕ) [NeZero N] (u : G) (hu : u ^ N = 1)
    (x : Multiplicative (ZMod N)) : zh N u hu x = u ^ (x.toAdd).val := rfl

/-- `x ↦ e x` from `ZMod m` to `ZMod n` when `n ∣ e m`. -/
def sc (m n e : ℕ) [NeZero m] (h : n ∣ e * m) : ZMod m →+ ZMod n :=
  AddMonoidHom.mk' (fun x => ((e * x.val : ℕ) : ZMod n)) fun x y => by
    rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
    refine Nat.ModEq.of_dvd h (Nat.ModEq.mul_left' e ?_)
    rw [← ZMod.natCast_eq_natCast_iff]; simp

theorem sc_apply (m n e : ℕ) [NeZero m] (h : n ∣ e * m) (x : ZMod m) :
    sc m n e h x = ((e * x.val : ℕ) : ZMod n) := rfl

theorem sc_natCast (m n e : ℕ) [NeZero m] (h : n ∣ e * m) (x : ℕ) :
    sc m n e h (x : ZMod m) = ((e * x : ℕ) : ZMod n) := by
  rw [sc_apply, ZMod.natCast_eq_natCast_iff]
  refine Nat.ModEq.of_dvd h (Nat.ModEq.mul_left' e ?_)
  rw [← ZMod.natCast_eq_natCast_iff]; simp

theorem sc_eq_zero {m n e : ℕ} [NeZero m] {h : n ∣ e * m} {x : ZMod m} :
    sc m n e h x = 0 ↔ n ∣ e * x.val := by
  rw [sc_apply, ZMod.natCast_eq_zero_iff]

theorem nsmul_eq_zero_iff_dvd {m : ℕ} [NeZero m] (e : ℕ) (x : ZMod m) :
    e • x = 0 ↔ m ∣ e * x.val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]

theorem eq_zero_of_dvd_val {m : ℕ} [NeZero m] {x : ZMod m} (h : m ∣ x.val) : x = 0 := by
  rw [← ZMod.val_eq_zero]; exact Nat.eq_zero_of_dvd_of_lt h x.val_lt

theorem cast_neg_one {Q m w : ℕ} (h : m ∣ Q) (hw : (w : ZMod Q) = -1) : (w : ZMod m) = -1 := by
  have h1 := congrArg (ZMod.castHom h (ZMod m)) hw
  rwa [map_natCast, map_neg, map_one] at h1

theorem eq_zero_of_one {m : ℕ} (h : m = 1) (x : ZMod m) : x = 0 := by
  subst h; exact Subsingleton.elim _ _

theorem eq_zero_of_nsmul {m e : ℕ} [NeZero m] (h : e.Coprime m) {x : ZMod m} (hx : e • x = 0) :
    x = 0 := by
  rw [nsmul_eq_zero_iff_dvd] at hx
  exact eq_zero_of_dvd_val (h.symm.dvd_of_dvd_mul_left hx)

/-- Three commuting elements of pairwise coprime orders with product 1 are trivial. -/
theorem tri {G : Type*} [CommGroup G] {x y z : G} {a b c : ℕ} (hx : x ^ a = 1) (hy : y ^ b = 1)
    (hz : z ^ c = 1) (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (h : x * y * z = 1) : x = 1 ∧ y = 1 ∧ z = 1 := by
  have key : ∀ {x : G} {a m : ℕ}, x ^ a = 1 → x ^ m = 1 → a.Coprime m → x = 1 := by
    intro x a m h1 h2 h3
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes h3 (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  have hx1 : x = 1 := by
    refine key hx (m := b * c) ?_ (hab.mul_right hac)
    have h1 := congrArg (· ^ (b * c)) h
    simp only [mul_pow, one_pow] at h1
    rwa [pow_mul y, hy, one_pow, mul_one, mul_comm b c, pow_mul z, hz, one_pow, mul_one,
      mul_comm c b] at h1
  rw [hx1, one_mul] at h
  have hy1 : y = 1 := by
    refine key hy (m := c) ?_ hbc
    have h1 := congrArg (· ^ c) h
    simp only [mul_pow, one_pow] at h1
    rwa [hz, mul_one] at h1
  rw [hy1, one_mul] at h
  exact ⟨hx1, hy1, h⟩

/-- Roots of unity of order `d` exist in the field with `p ^ 4` elements if `p ^ 4 = 1` mod `d`. -/
theorem exists_root (p : ℕ) [Fact p.Prime] (d : ℕ) (h : (p : ZMod d) ^ 4 = 1) :
    ∃ u : (GaloisField p 4)ˣ, orderOf u = d := by
  have hp : p.Prime := Fact.out
  have : Finite (GaloisField p 4) := Nat.finite_of_card_ne_zero (by
    rw [GaloisField.card p 4 (by norm_num)]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p 4)ˣ)
  have hc : Nat.card (GaloisField p 4)ˣ = p ^ 4 - 1 := by
    rw [Nat.card_units, GaloisField.card p 4 (by norm_num)]
  have hd : d ∣ orderOf g := by
    rw [hg, hc, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
    simp [h]
  exact ⟨_, orderOf_pow_orderOf_div (orderOf_pos g).ne' hd⟩

end ABSCEN
