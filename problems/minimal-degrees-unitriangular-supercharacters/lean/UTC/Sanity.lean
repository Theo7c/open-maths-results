import UTC.Rep
/-! Checks that the definitions behave as in the source. Not used by the main theorems. -/
open Matrix Module
open scoped Classical
namespace UTC
variable {n : ℕ} {F : Type*} [Field F] [Fintype F] {Λ : SetPartition n}

/-- `N` is a subgroup and `λ` is multiplicative on it. -/
example : ∃ H : Subgroup (UT n F), (H : Set (UT n F)) = patternSet (cN Λ) := ⟨NN Λ F, rfl⟩
example (ψ : AddChar F ℂ) (a : Labelling Λ F) (g h : UT n F)
    (hg : g ∈ patternSet (F := F) (cN Λ)) : lam ψ a (g * h) = lam ψ a g * lam ψ a h :=
  lam_mul ψ a hg h

/-- `ξ_Λ(1) = [UT_n(q) : N] = q^{d(Λ)}`. -/
theorem xi_one (ψ : AddChar F ℂ) (a : Labelling Λ F) :
    xi ψ a 1 = (Fintype.card F : ℂ) ^ d Λ := by
  have h1 : ∀ u : UT n F, (if u⁻¹ * 1 * u ∈ patternSet (F := F) (cN Λ)
      then lam ψ a (u⁻¹ * 1 * u) else 0) = 1 := fun u => by
    rw [mul_one, inv_mul_cancel, lam_one]
    exact if_pos (NN Λ F).one_mem
  have h2 : (Fintype.card (UT n F) : ℂ) = (Fintype.card F : ℂ) ^ (cN Λ).card *
      (Fintype.card F : ℂ) ^ d Λ := by
    rw [← Nat.card_eq_fintype_card, card_UT, card_Phi (Λ := Λ), pow_add]; push_cast; rfl
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold xi
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, h2, card_pattern cN_sub_Phi]
  push_cast
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ hq)]

/-- If `Λ` has no arcs, the trivial character is a constituent of degree `q^0`, so `N_{Λ,0} ≠ 0`:
the count is not always zero. -/
theorem numConst_ne_zero (ψ : AddChar F ℂ) (a : Labelling Λ F) (hΛ : ∀ i j, ¬ IsArc Λ i j) :
    numConst ψ a 0 ≠ 0 := by
  rw [numConst, Set.encard_ne_zero]
  let ρ : Representation ℂ (UT n F) (Fin 1 → ℂ) := Representation.trivial ℂ (UT n F) (Fin 1 → ℂ)
  have hl : ∀ g, lam ψ a g = 1 := fun g => by
    rw [lam, eStar_eq_zero a fun i j h => (hΛ i j h).elim, AddChar.map_zero_eq_one]
  have hV : Vl ψ a ρ = ⊤ := by
    rw [eq_top_iff]
    intro v _ x _
    rw [hl, one_smul]; rfl
  refine ⟨ρ.character, ⟨⟨1, ρ, ?_, rfl⟩, ?_⟩, ?_⟩
  · rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
    refine is_simple_module_of_finrank_eq_one (K := ℂ) ?_
    change finrank ℂ (Fin 1 → ℂ) = 1
    simp
  · rw [inner_eq, hV, finrank_top]; simp
  · rw [Representation.char_one]; simp

end UTC
