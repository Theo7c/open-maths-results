import TA.TheoremC
-- Restatement of Theorem C with Mathlib notions only, to check its meaning: for every power of two
-- s = 2^e ≥ 16 an explicit-size point set beats U = 2d(d-1) + jd + C(j,2) by the stated amount.
theorem auditC (e : ℕ) (he : 4 ≤ e) :
    let s : ℕ := 2 ^ e
    let d : ℕ := (s ^ 4 + s) / 2 + 1
    let j : ℕ := s ^ 2 + 4
    j = ⌊√(2 * d : ℝ)⌋₊ + 4 ∧
    (0 : ℝ) < ((s : ℝ) ^ 4 - 8 * s ^ 3 - s ^ 2 - 6 * s - 20) / 2 ∧
    ∃ X : Fin (2 * d + j) → EuclideanSpace ℝ (Fin d),
      (∀ a b, a ≠ b → 1 ≤ dist (X a) (X b)) ∧
      ((2 * d * (d - 1) + j * d + j.choose 2 : ℕ) : ℝ) +
          ((s : ℝ) ^ 4 - 8 * s ^ 3 - s ^ 2 - 6 * s - 20) / 2 ≤
        {p : Sym2 (Fin (2 * d + j)) | ∃ a b, p = s(a, b) ∧ a ≠ b ∧ dist (X a) (X b) = 1}.ncard := by
  intro s d j
  obtain ⟨h1, h2, h3⟩ := TA.theoremC (e := e) (s := s) (d := d) (j := j) he rfl rfl rfl
  have hc : ∀ X : Fin (2 * d + j) → EuclideanSpace ℝ (Fin d), TA.contacts X =
      {p : Sym2 (Fin (2 * d + j)) | ∃ a b, p = s(a, b) ∧ a ≠ b ∧ dist (X a) (X b) = 1}.ncard := by
    intro X
    unfold TA.contacts
    congr 1
    ext p
    induction p using Sym2.ind with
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
  refine ⟨?_, ?_, ?_⟩
  · have h4 : (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
    rw [h4, Real.nat_floor_real_sqrt_eq_nat_sqrt]; exact h1
  · have hs : (16 : ℝ) ≤ s := by
      have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
      exact_mod_cast this
    have a1 : 16 * (s : ℝ) ^ 3 ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right hs (by positivity)
    have a2 : 16 * (s : ℝ) ^ 2 ≤ s * s ^ 2 := mul_le_mul_of_nonneg_right hs (by positivity)
    nlinarith
  · have hpos : 0 < TA.maxContacts d (2 * d + j) := lt_of_le_of_lt (Nat.zero_le _) h3
    have hne : {c | ∃ X : Fin (2 * d + j) → EuclideanSpace ℝ (Fin d),
        (∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) ∧ TA.contacts X = c}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      unfold TA.maxContacts at hpos
      rw [h] at hpos; simp at hpos
    have hb : BddAbove {c | ∃ X : Fin (2 * d + j) → EuclideanSpace ℝ (Fin d),
        (∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) ∧ TA.contacts X = c} := by
      refine ⟨(Set.univ : Set (Sym2 (Fin (2 * d + j)))).ncard, ?_⟩
      rintro _ ⟨X, _, rfl⟩
      rw [hc]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    obtain ⟨X, hX, hXc⟩ := Nat.sSup_mem hne hb
    refine ⟨X, fun a b hab => by rw [dist_eq_norm]; exact hX a b hab, ?_⟩
    rw [← hc, hXc]
    exact h2
#print axioms auditC
