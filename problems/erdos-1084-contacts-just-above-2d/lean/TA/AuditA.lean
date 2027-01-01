import TA.TheoremA
-- Restatement of Theorem A with Mathlib notions only, to check its meaning.
open Classical in
theorem auditA (j d : ℕ) (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    let n := 2 * d + j
    let U := 2 * d * (d - 1) + j * d + j.choose 2
    let contacts : (Fin n → E) → ℕ := fun X =>
      {s : Sym2 (Fin n) | ∃ a b, s = s(a, b) ∧ a ≠ b ∧ dist (X a) (X b) = 1}.ncard
    let separated : (Fin n → E) → Prop := fun X => ∀ a b, a ≠ b → 1 ≤ dist (X a) (X b)
    let cross : Set E := {x | ∃ (k : Fin d) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      x = EuclideanSpace.single k (σ / √2)}
    let value := if ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2 then U else U - j
    IsGreatest {c | ∃ X, separated X ∧ contacts X = c} value ∧
      ∀ X, separated X → contacts X = value →
        ∃! Z : Set E, Z ⊆ Set.range X ∧ ∃ φ : E ≃ᵢ E, Z = φ '' cross := by
  intro E n U contacts separated cross value
  have hc : ∀ X : Fin n → E, TA.contacts X = contacts X := by
    intro X
    unfold TA.contacts
    congr 1
    ext s
    induction s using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj, norm_sub_rev (X b) (X a), or_self]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨a, b, rfl, h1, by rw [dist_eq_norm]; exact h2⟩
      · rintro ⟨a', b', h, h1, h2⟩
        rw [dist_eq_norm] at h2
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h1.symm, by rw [norm_sub_rev]; exact h2⟩
  have hs : ∀ X : Fin n → E, separated X ↔ ∀ a b, a ≠ b → 1 ≤ ‖X a - X b‖ := by
    intro X
    constructor
    · intro h a b hab; have := h a b hab; rwa [dist_eq_norm] at this
    · intro h a b hab; have := h a b hab; rwa [← dist_eq_norm] at this
  have hcr : cross = Set.range TA.pt := by
    ext x
    constructor
    · rintro ⟨k, σ, rfl | rfl, rfl⟩
      · exact ⟨(k, false), by simp [TA.pt, TA.sg, div_eq_mul_inv]⟩
      · exact ⟨(k, true), by simp [TA.pt, TA.sg, div_eq_mul_inv]⟩
    · rintro ⟨⟨k, b⟩, rfl⟩
      refine ⟨k, TA.sg b, by cases b <;> simp [TA.sg], by simp [TA.pt, div_eq_mul_inv]⟩
  obtain ⟨h1, h2, h3⟩ := TA.theoremA hj hd
  have hv : TA.maxContacts d n = value := by
    by_cases h : ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2
    · exact (h1 h).trans (if_pos h).symm
    · exact (h2 h).trans (if_neg h).symm
  have hset : {c | ∃ X, separated X ∧ contacts X = c} =
      {c | ∃ X : Fin n → E, (∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) ∧ TA.contacts X = c} := by
    ext c; simp only [hs, hc]
  have hbdd : BddAbove {c | ∃ X, separated X ∧ contacts X = c} := by
    refine ⟨(Set.univ : Set (Sym2 (Fin n))).ncard, ?_⟩
    rintro _ ⟨X, _, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hne : {c | ∃ X, separated X ∧ contacts X = c}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, hset] at hemp
    have : TA.maxContacts d n = 0 := by unfold TA.maxContacts; rw [hemp]; simp
    rw [hv] at this
    have hU : j < U := by
      have : 1 ≤ d := by nlinarith
      have h5 : 1 ≤ j.choose 2 := Nat.choose_pos (by omega)
      have h6 : j * 1 ≤ j * d := Nat.mul_le_mul_left _ this
      change j < 2 * d * (d - 1) + j * d + j.choose 2
      omega
    have h7 : value = U ∨ value = U - j := by
      by_cases h : ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2
      · exact Or.inl (if_pos h)
      · exact Or.inr (if_neg h)
    omega
  have hval : value = sSup {c | ∃ X, separated X ∧ contacts X = c} := by
    rw [← hv, hset]; rfl
  refine ⟨by rw [hval]; exact ⟨Nat.sSup_mem hne hbdd, fun c hc => le_csSup hbdd hc⟩, ?_⟩
  intro X hX hXv
  have := h3 X ((hs X).1 hX) (by rw [hc, hXv]; exact hv.symm)
  rw [hcr]
  exact this
#print axioms auditA
