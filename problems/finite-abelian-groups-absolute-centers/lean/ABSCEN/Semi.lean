import ABSCEN.Defs

/-! The group `(∏ E i) ⋊ A`, where the abelian group `A` acts on each field by scalars. -/

namespace ABSCEN

open SemidirectProduct

variable {ι : Type} {E : ι → Type} [∀ i, Field (E i)] {A : Type} [CommGroup A]

/-- `A` acts on `∏ E i` by the scalars `χ i a`. -/
def act (χ : ∀ i, A →* (E i)ˣ) : A →* MulAut (Multiplicative (∀ i, E i)) where
  toFun a :=
    { toFun := fun v => Multiplicative.ofAdd fun i => (χ i a : E i) * v.toAdd i
      invFun := fun v => Multiplicative.ofAdd fun i => (χ i a⁻¹ : E i) * v.toAdd i
      left_inv := fun v => by
        apply Multiplicative.toAdd.injective; funext i
        simp
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective; funext i
        simp
      map_mul' := fun v w => by
        apply Multiplicative.toAdd.injective; funext i
        simp [mul_add] }
  map_one' := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext i; simp
  map_mul' a b := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext i; simp [mul_assoc]

theorem act_apply (χ : ∀ i, A →* (E i)ˣ) (a : A) (v : Multiplicative (∀ i, E i)) (i : ι) :
    (act χ a v).toAdd i = (χ i a : E i) * v.toAdd i := rfl

/-- The group `M ⋊ A`. -/
abbrev HG (χ : ∀ i, A →* (E i)ˣ) : Type := Multiplicative (∀ i, E i) ⋊[act χ] A

/-- The elements of `A` that act trivially. -/
def ZA (χ : ∀ i, A →* (E i)ˣ) : Subgroup A := ⨅ i, (χ i).ker

theorem mem_ZA {χ : ∀ i, A →* (E i)ˣ} {a : A} : a ∈ ZA χ ↔ ∀ i, χ i a = 1 := by
  simp [ZA, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem act_of_mem_ZA {χ : ∀ i, A →* (E i)ˣ} {a : A} (h : a ∈ ZA χ) : act χ a = 1 := by
  apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext i
  rw [act_apply, mem_ZA.mp h i]; simp

variable {χ : ∀ i, A →* (E i)ˣ}

theorem conj_left (g m : HG χ) (hm : m.right = 1) :
    g * m * g⁻¹ = inl (act χ g.right m.left) := by
  ext
  · simp only [mul_left, mul_right, hm, inv_left, left_inl, mul_one]
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
      mul_comm g.left, mul_inv_cancel_right]
  · simp [hm]

theorem eq_inl {m : HG χ} (hm : m.right = 1) : m = inl m.left := by
  ext <;> simp [hm]

section card
variable [Fintype ι] [∀ i, Finite (E i)] (p : ι → ℕ) [∀ i, CharP (E i) (p i)]

theorem coprime_card (n : ℕ) (hA : ∀ i, n.Coprime (p i)) :
    n.Coprime (Nat.card (Multiplicative (∀ i, E i))) := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
  refine Nat.Coprime.prod_right fun i _ => ?_
  have := Fintype.ofFinite (E i)
  obtain ⟨k, -, hk⟩ := FiniteField.card (E i) (p i)
  rw [Nat.card_eq_fintype_card, hk]
  exact Nat.Coprime.pow_right _ (hA i)

theorem eq_one_of_pow {G : Type*} [Group G] [Finite G] {n : ℕ} (h : n.Coprime (Nat.card G))
    {x : G} (hx : x ^ n = 1) : x = 1 := by
  rw [← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_natCard x)

end card

end ABSCEN
