import UTC.Rep
import UTC.Bessel
/-! `⟨ξ_Λ, ξ_Λ⟩ = q^{|Cr(Λ)|}`, and the bound on the number of constituents. -/
open Matrix Module
open scoped Classical
namespace UTC
variable {n : ℕ} {F : Type*} [Field F] [Fintype F] {Λ : SetPartition n}
variable (ψ : AddChar F ℂ) (a : Labelling Λ F)

lemma xi_conj (g h : UT n F) : xi ψ a (h * g * h⁻¹) = xi ψ a g := by
  unfold xi
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun u => ?_
  exact congrArg (fun x => if x ∈ patternSet (F := F) (cN Λ) then lam ψ a x else 0)
    (show u⁻¹ * (h * g * h⁻¹) * u = (h⁻¹ * u)⁻¹ * g * (h⁻¹ * u) by group)

/-- the contribution of one `u` -/
noncomputable def D (u : UT n F) : ℂ := ∑ g : NN Λ F,
  (if u⁻¹ * g * u ∈ NN Λ F then lam ψ a (u⁻¹ * g * u) else 0) * lam ψ a (g : UT n F)⁻¹

lemma D_eq (hψ : ψ ≠ 1) (u : UT n F) :
    D ψ a u = if u ∈ SS Λ F then (Nat.card (NN Λ F) : ℂ) else 0 := by
  split_ifs with hu
  · unfold D
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
    · simp [Nat.card_eq_fintype_card]
    · intro g _
      obtain ⟨h1, h2⟩ := lam_conj ψ a hu g.2
      rw [if_pos h1, h2, mul_comm, lam_inv_mul ψ a g.2]
  · obtain ⟨x, hx, hx', hne⟩ := exists_conj_ne ψ a hψ hu
    have h1 : D ψ a u = lam ψ a (u⁻¹ * x * u) * lam ψ a x⁻¹ * D ψ a u := by
      conv_lhs => unfold D
      rw [D, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft (⟨x, hx⟩ : NN Λ F)) _ _ fun g => ?_).symm
      simp only [Equiv.coe_mulLeft, Subgroup.coe_mul]
      have e : u⁻¹ * (x * (g : UT n F)) * u = (u⁻¹ * x * u) * (u⁻¹ * g * u) := by group
      simp only [e, Subgroup.mul_mem_cancel_left _ hx']
      rw [lam_mul ψ a hx', _root_.mul_inv_rev,
        lam_mul ψ a (inv_mem g.2)]
      split_ifs <;> ring
    by_contra h0
    have h2 : lam ψ a (u⁻¹ * x * u) * lam ψ a x⁻¹ = 1 :=
      mul_right_cancel₀ h0 (by rw [← h1, one_mul])
    refine hne (mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (lam_inv_mul ψ a hx)) ?_)
    rw [h2, mul_comm, lam_inv_mul ψ a hx]

lemma xi_self (hψ : ψ ≠ 1) :
    charInner (xi ψ a) (xi ψ a) = (Fintype.card F : ℂ) ^ (Cr Λ).card := by
  have hN : (Nat.card (NN Λ F) : ℂ) ≠ 0 := cardN_ne
  have h1 : ∀ g : NN Λ F, xi ψ a g * lam ψ a (g : UT n F)⁻¹ = (Nat.card (NN Λ F) : ℂ)⁻¹ *
      ∑ u : UT n F, (if u⁻¹ * g * u ∈ NN Λ F then lam ψ a (u⁻¹ * g * u) else 0) *
        lam ψ a (g : UT n F)⁻¹ := by
    intro g
    rw [← Finset.sum_mul, ← mul_assoc]; rfl
  rw [frobenius ψ a _ (xi_conj ψ a), Finset.sum_congr rfl fun g _ => h1 g, ← Finset.mul_sum,
    Finset.sum_comm]
  change _ * (_ * ∑ u, D ψ a u) = _
  rw [Finset.sum_congr rfl fun u _ => D_eq ψ a hψ u, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have h2 : (Finset.univ.filter fun u => u ∈ SS Λ F).card = Nat.card (SS Λ F) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h2, card_SS, card_cS, pow_add, ← card_NN (Λ := Λ)]
  push_cast
  field_simp

theorem bound (hψ : ψ ≠ 1) (s : Finset (UT n F → ℂ)) (hs : ∀ χ ∈ s, χ ∈ constituents ψ a) :
    s.card ≤ Fintype.card F ^ m Λ := by
  set q := Fintype.card F with hq
  have hq0 : 0 < q := Fintype.card_pos
  have h1 := bessel (xi ψ a) s fun χ hχ => (hs χ hχ).1
  have h2 : ∀ χ ∈ s, ((q ^ (twoChains Λ).card : ℕ) : ℝ) ≤ ‖charInner χ (xi ψ a)‖ ^ 2 := by
    intro χ hχ
    obtain ⟨⟨r, ρ, -, rfl⟩, hne⟩ := hs χ hχ
    rw [inner_eq] at hne ⊢
    have h3 := pow_twoChains_le ψ a ρ hψ (by exact_mod_cast hne)
    rw [Complex.norm_natCast]
    exact_mod_cast h3
  have h4 := (Finset.card_nsmul_le_sum _ _ _ h2).trans h1
  rw [xi_self ψ a hψ, nsmul_eq_mul] at h4
  have h5 : s.card * q ^ (twoChains Λ).card ≤ q ^ (Cr Λ).card := by
    have : ((q : ℂ) ^ (Cr Λ).card).re = ((q ^ (Cr Λ).card : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, Complex.natCast_re]
    rw [this] at h4
    exact_mod_cast h4
  have h6 : q ^ (Cr Λ).card ≤ q ^ m Λ * q ^ (twoChains Λ).card := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hq0 card_Cr_le
  exact Nat.le_of_mul_le_mul_right (h5.trans h6) (pow_pos hq0 _)

end UTC
