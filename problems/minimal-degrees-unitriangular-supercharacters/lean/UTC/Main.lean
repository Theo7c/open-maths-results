import UTC.Bound
/-! # Conjecture 2.16 of arXiv:2612.35750v1, for every finite field -/
open Module
namespace UTC

theorem conjecture_2_16 : Conjecture216 := by
  intro n F _ _ ψ hψ Λ a e he
  rw [numConst, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro χ ⟨⟨⟨r, ρ, -, rfl⟩, hne⟩, hdeg⟩
  rw [inner_eq] at hne
  have h0 : finrank ℂ (Vl ψ a ρ) ≠ 0 := by exact_mod_cast hne
  rw [Representation.char_one] at hdeg
  have hD : finrank ℂ (Fin r → ℂ) = Fintype.card F ^ e := by exact_mod_cast hdeg
  have h := dim_bound ψ a ρ hψ h0
  rw [hD, ← pow_mul, ← pow_add] at h
  have h2 := (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := F))).1 h
  have h3 : (2 * d Λ : ℚ) ≤ m Λ + (Cr Λ).card + e * 2 := by exact_mod_cast h2
  linarith

/-- At most `q^{m(Λ)}` irreducible constituents, for every finite field. -/
theorem constituent_bound : ConstituentBound := by
  intro n F _ _ ψ hψ Λ a
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨t, ht, hc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe (k := Fintype.card F ^ m Λ + 1) (by
    rw [hc]; push_cast; rfl)
  have h := bound ψ a hψ hfin.toFinset fun χ hχ => ht (hfin.mem_toFinset.1 hχ)
  rw [hfin.encard_eq_coe_toFinset_card] at hc
  have hc' : hfin.toFinset.card = Fintype.card F ^ m Λ + 1 := by exact_mod_cast hc
  omega

end UTC

#print axioms UTC.conjecture_2_16
#print axioms UTC.constituent_bound
