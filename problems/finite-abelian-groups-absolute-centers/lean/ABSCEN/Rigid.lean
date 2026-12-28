import ABSCEN.Semi
import ABSCEN.FieldLem

/-! Automorphisms of the whole group `M ⋊ A`. -/

namespace ABSCEN

open SemidirectProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, Field (E i)]
  [∀ i, Finite (E i)] {A : Type} [CommGroup A] [Finite A] {χ : ∀ i, A →* (E i)ˣ}

/-- The map on `A = H / M` induced by an automorphism. -/
def ind (α : HG χ ≃* HG χ) : A →* A := (rightHom.comp α.toMonoidHom).comp inr

theorem ind_apply (α : HG χ ≃* HG χ) (a : A) : ind α a = (α (inr a)).right := rfl

theorem right_eq_one (p : ι → ℕ) [∀ i, CharP (E i) (p i)] (hA : ∀ i, (Nat.card A).Coprime (p i))
    (α : HG χ ≃* HG χ) (m : Multiplicative (∀ i, E i)) : (α (inl m)).right = 1 := by
  have h1 : (α (inl m)).right ^ Nat.card (Multiplicative (∀ i, E i)) = 1 := by
    change (rightHom (α (inl m))) ^ _ = 1
    rw [← map_pow, ← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one, map_one]
  exact eq_one_of_pow (coprime_card p _ hA).symm h1

theorem rigid (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (E i) (p i)]
    (hp : Function.Injective p) (hA : ∀ i, (Nat.card A).Coprime (p i)) (α : HG χ ≃* HG χ) :
    ∃ t : ι → ℕ, ∀ i a, χ i (ind α a) = χ i a ^ (p i ^ t i) := by
  have hr := right_eq_one p hA α
  suffices h : ∀ i, ∃ t : ℕ, ∀ a, χ i (ind α a) = χ i a ^ (p i ^ t) by
    choose t ht using h; exact ⟨t, ht⟩
  intro i
  let s : E i → HG χ := fun x => inl (Multiplicative.ofAdd (Pi.single i x))
  have hsadd : ∀ x y, s (x + y) = s x * s y := by
    intro x y; simp only [s]; rw [← map_mul, ← ofAdd_add, Pi.single_add]
  have hs1 : ∀ x, (α (s x)).right = 1 := fun x => hr _
  let φ : E i →+ E i := AddMonoidHom.mk' (fun x => Multiplicative.toAdd (α (s x)).left i) (by
    intro x y
    rw [hsadd, map_mul, mul_left, hs1]; simp)
  have hφ : ∀ x, φ x = Multiplicative.toAdd (α (s x)).left i := fun x => rfl
  refine frob_of_semilinear (p := p i) (χ i) (ind α) φ ?_ ?_
  · intro h0
    have h1 : α (s 1) = 1 := by
      rw [eq_inl (hs1 1)]
      have h2 : (α (s 1)).left = 1 := by
        apply Multiplicative.toAdd.injective
        funext j
        rcases eq_or_ne j i with rfl | hne
        · exact h0
        · have h3 : (α (s 1)) ^ p i = 1 := by
            rw [← map_pow, ← map_pow, ← ofAdd_nsmul, ← Pi.single_smul, nsmul_eq_mul,
              CharP.cast_eq_zero, zero_mul, Pi.single_zero, ofAdd_zero, map_one, map_one]
          rw [eq_inl (hs1 1), ← map_pow] at h3
          have h4 : (α (s 1)).left ^ p i = 1 := inl_injective (h3.trans (map_one _).symm)
          have h5 : (p i : E j) * Multiplicative.toAdd (α (s 1)).left j = 0 := by
            have := congrFun (congrArg Multiplicative.toAdd h4) j
            rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul] at this
            exact this
          refine (mul_eq_zero.mp h5).resolve_left fun h6 => ?_
          rw [CharP.cast_eq_zero_iff (E j) (p j)] at h6
          exact hne (hp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h6))
      rw [h2, map_one]
    have h2 : s 1 = 1 := α.injective (h1.trans (map_one α).symm)
    have h3 : Multiplicative.ofAdd (Pi.single i (1 : E i)) = 1 := inl_injective (h2.trans (map_one _).symm)
    have h4 := congrFun (congrArg Multiplicative.toAdd h3) i
    rw [toAdd_ofAdd, Pi.single_eq_same] at h4
    exact one_ne_zero h4
  · intro a x
    have h1 : s ((χ i a : E i) * x) = inr a * s x * (inr a)⁻¹ := by
      rw [conj_left _ _ (by simp [s])]
      simp only [s, right_inr, left_inl]
      congr 1
      apply Multiplicative.toAdd.injective
      funext j
      rw [act_apply, toAdd_ofAdd, toAdd_ofAdd]
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne]
    rw [hφ, hφ, h1, map_mul, map_mul, map_inv, conj_left _ _ (hs1 x), left_inl, act_apply]
    rfl

/-- An element of `A` acting trivially and fixed by the induced map is fixed. -/
theorem fixed_of_ind (p : ι → ℕ) [∀ i, CharP (E i) (p i)]
    (hA : ∀ i, (Nat.card A).Coprime (p i)) (α : HG χ ≃* HG χ) {a : A} (ha : a ∈ ZA χ)
    (h : ind α a = a) : α (inr a) = inr a := by
  have h0 : α (inr a) = inl (α (inr a)).left * inr a := by
    ext
    · simp
    · simp [← ind_apply, h]
  have hc : Commute (inl (α (inr a)).left : HG χ) (inr a) := by
    have h2 : (inr a : HG χ) * inl (α (inr a)).left * (inr a)⁻¹ = inl (α (inr a)).left := by
      rw [← map_inv, ← inl_aut, act_of_mem_ZA ha, MulAut.one_apply]
    exact (mul_inv_eq_iff_eq_mul.mp h2).symm
  have h1 : (α (inr a)) ^ Nat.card A = 1 := by
    rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]
  rw [h0, hc.mul_pow, ← map_pow, ← map_pow, pow_card_eq_one', map_one, mul_one] at h1
  have h2 : (α (inr a)).left = 1 :=
    eq_one_of_pow (coprime_card p _ hA) (inl_injective (h1.trans (map_one _).symm))
  rw [h0, h2, map_one, one_mul]

/-- What membership in `L(M ⋊ A)` gives. -/
theorem center_HG (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (E i) (p i)]
    (hodd : ∀ i, p i ≠ 2) {x : HG χ} (hx : x ∈ absoluteCenter (HG χ)) :
    x = inr x.right ∧ x.right ∈ ZA χ ∧
      ∀ f : A →* A, (∀ a, f a ∈ ZA χ) → (∀ a, a * f a = 1 → a = 1) → f x.right = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · let β : HG χ ≃* HG χ := SemidirectProduct.congr (MulEquiv.inv _) (MulEquiv.refl A) (by
      intro a
      apply MulEquiv.ext; intro v
      change (act χ a v)⁻¹ = act χ a v⁻¹
      rw [map_inv])
    have h1 : x.left⁻¹ = x.left := congrArg SemidirectProduct.left (hx β)
    have h2 : x.left = 1 := by
      apply Multiplicative.toAdd.injective
      funext i
      have h4 : -Multiplicative.toAdd x.left i = Multiplicative.toAdd x.left i :=
        congrFun (congrArg Multiplicative.toAdd h1) i
      have h5 : (2 : E i) ≠ 0 := by
        intro h6
        have h7 : ((2 : ℕ) : E i) = 0 := by exact_mod_cast h6
        rw [CharP.cast_eq_zero_iff (E i) (p i)] at h7
        exact hodd i ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h7)
      have h8 : (2 : E i) * Multiplicative.toAdd x.left i = 0 := by
        rw [two_mul]; nth_rewrite 1 [← h4]; exact neg_add_cancel _
      exact (mul_eq_zero.mp h8).resolve_left h5
    ext <;> simp [h2]
  · rw [mem_ZA]
    intro i
    let m : HG χ := inl (Multiplicative.ofAdd (Pi.single i 1))
    have h1 := hx (MulAut.conj m)
    rw [MulAut.conj_apply] at h1
    have h2 : x * m * x⁻¹ = m := by
      rw [mul_inv_eq_iff_eq_mul] at h1 ⊢; exact h1.symm
    rw [conj_left _ _ (by simp [m])] at h2
    have h3 := congrFun (congrArg Multiplicative.toAdd (inl_injective h2)) i
    simp only [m, left_inl] at h3
    rw [act_apply, toAdd_ofAdd, Pi.single_eq_same, mul_one] at h3
    exact Units.ext h3
  · intro f hf hinj
    let g : A →* A := MonoidHom.mk' (fun a => a * f a) (by
      intro a b; rw [map_mul, mul_mul_mul_comm])
    have hg : Function.Injective g := (injective_iff_map_eq_one g).mpr hinj
    let β : HG χ ≃* HG χ := SemidirectProduct.congr (MulEquiv.refl _)
      (MulEquiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) (by
        intro a
        apply MulEquiv.ext; intro v
        change act χ a v = act χ (a * f a) v
        rw [map_mul, act_of_mem_ZA (hf a), mul_one])
    have h1 : x.right * f x.right = x.right := congrArg SemidirectProduct.right (hx β)
    exact mul_eq_left.mp h1

end ABSCEN
