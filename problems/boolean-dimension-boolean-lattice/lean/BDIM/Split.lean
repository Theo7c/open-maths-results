import Mathlib

/-! # Lemma 7.2: the split of a comparison rectangle -/

namespace BDIM

open Finset

variable {X : Type*} [LinearOrder X]

lemma exists_rank (U : Finset X) : ∀ k < #U, ∃ x ∈ U, #{a ∈ U | x < a} = k := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl _ (hm m h)
    intro k hk
    rw [card_insert_of_notMem hms] at hk
    rcases k with _ | k
    · refine ⟨m, mem_insert_self _ _, ?_⟩
      rw [card_eq_zero, filter_eq_empty_iff]
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact lt_irrefl _
      · exact (hm a ha).not_gt
    · obtain ⟨x, hx, e⟩ := ih k (by omega)
      refine ⟨x, mem_insert_of_mem hx, ?_⟩
      rw [filter_insert, ite_eq_left (hm x hx), card_insert_of_notMem (by simp [hms]), e]

/-- Lemma 7.2. Rows `U = U₁ ⊔ U₂`, both non-empty; columns `V = V₁ ⊔ V₂`. On `U₁ × V₁` the
comparison `a ≤ b` is false, on `U₂ × V₂` it is true, and these two blocks have at least half of
the area. -/
lemma split (U V : Finset X) (hU : 2 ≤ #U) :
    ∃ U₁ U₂ V₁ V₂ : Finset X, Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = U ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = V ∧
      0 < #U₁ ∧ 0 < #U₂ ∧ (∀ a ∈ U₁, ∀ b ∈ V₁, ¬ a ≤ b) ∧ (∀ a ∈ U₂, ∀ b ∈ V₂, a ≤ b) ∧
      #U₁ * #V₂ + #U₂ * #V₁ ≤ #U₁ * #V₁ + #U₂ * #V₂ := by
  obtain ⟨x, hx, e⟩ := exists_rank U (#U / 2) (by omega)
  have hV : #{b ∈ V | b < x} + #{b ∈ V | ¬ b < x} = #V := card_filter_add_card_filter_not _
  have hU' : #{a ∈ U | x < a} + #{a ∈ U | ¬ x < a} = #U := card_filter_add_card_filter_not _
  have hU'' : #{a ∈ U | x ≤ a} + #{a ∈ U | ¬ x ≤ a} = #U := card_filter_add_card_filter_not _
  have e' : #{a ∈ U | x ≤ a} = #U / 2 + 1 := by
    have : {a ∈ U | x ≤ a} = insert x {a ∈ U | x < a} := by
      ext a; simp only [mem_filter, mem_insert, le_iff_eq_or_lt]
      constructor
      · rintro ⟨h, rfl | h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h'⟩
      · rintro (rfl | ⟨h, h'⟩)
        · exact ⟨hx, Or.inl rfl⟩
        · exact ⟨h, Or.inr h'⟩
    rw [this, card_insert_of_notMem (by simp), e]
  by_cases hc : #U % 2 = 1 ∧ #{b ∈ V | ¬ b < x} ≤ #{b ∈ V | b < x}
  · refine ⟨{a ∈ U | x ≤ a}, {a ∈ U | ¬ x ≤ a}, {b ∈ V | b < x}, {b ∈ V | ¬ b < x},
      disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _,
      disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _, by omega, by omega,
      ?_, ?_, ?_⟩
    · intro a ha b hb
      exact not_le.2 ((mem_filter.1 hb).2.trans_le (mem_filter.1 ha).2)
    · intro a ha b hb
      exact (not_le.1 (mem_filter.1 ha).2).le.trans (not_lt.1 (mem_filter.1 hb).2)
    · have : #{a ∈ U | x ≤ a} = #{a ∈ U | ¬ x ≤ a} + 1 := by omega
      rw [this]; nlinarith [hc.2]
  · refine ⟨{a ∈ U | x < a}, {a ∈ U | ¬ x < a}, {b ∈ V | b < x}, {b ∈ V | ¬ b < x},
      disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _,
      disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _, by omega, by omega,
      ?_, ?_, ?_⟩
    · intro a ha b hb
      exact not_le.2 ((mem_filter.1 hb).2.trans (mem_filter.1 ha).2)
    · intro a ha b hb
      exact (not_lt.1 (mem_filter.1 ha).2).trans (not_lt.1 (mem_filter.1 hb).2)
    · rcases Nat.mod_two_eq_zero_or_one #U with h | h
      · have : #{a ∈ U | ¬ x < a} = #{a ∈ U | x < a} := by omega
        rw [this]; linarith
      · have : #{a ∈ U | ¬ x < a} = #{a ∈ U | x < a} + 1 := by omega
        have h3 : #{b ∈ V | b < x} ≤ #{b ∈ V | ¬ b < x} := by
          by_contra h4; exact hc ⟨h, by omega⟩
        rw [this]; nlinarith [h3]

end BDIM
