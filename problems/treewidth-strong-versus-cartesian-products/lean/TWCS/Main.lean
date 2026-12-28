import TWCS.Balance
import TWCS.Path

/-! # Final theorems: `Question`, `Theorem1` and `Theorem2` of `Defs.lean`. -/

open Finset

namespace TWCS

universe u v

theorem theorem1 : Theorem1.{u, v} := by
  classical
  intro V W _ _ _ _ G H
  have h8 : treewidth (G ⊠ H) ≤ 8 * treewidth (G □ H) + 8 := by
    obtain ⟨n, T, D, hT, hD⟩ := treewidth_mem (G □ H)
    have h0 := treewidth_nonneg (G □ H)
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h0
    have hb : Balanced (G □ H) (t + 1) :=
      balanced_of_decomp hT D (t + 1) ((D.width_le t).1 (by rw [hD, ht]))
    have hb' : Balanced (G ⊠ H) (2 * (t + 1)) := by
      intro X
      obtain ⟨A, S, B, h, hS, hA, hB⟩ := hb X
      obtain ⟨A', S', B', h', hA', hB', hS'⟩ := sep_transfer h
      have h1 : #(X ∩ A') ≤ #(X ∩ A) := card_le_card (inter_subset_inter_left hA')
      have h2 : #(X ∩ B') ≤ #(X ∩ B) := card_le_card (inter_subset_inter_left hB')
      exact ⟨A', S', B', h', by omega, by omega, by omega⟩
    have := treewidth_le_of_balanced hb'
    rw [ht]
    push_cast at this ⊢
    linarith
  refine ⟨h8, ?_⟩
  by_cases he : ∃ p q, (G □ H).Adj p q
  · obtain ⟨p, q, h⟩ := he
    have := one_le_treewidth h
    linarith
  · have hbot : G ⊠ H = ⊥ := by
      ext p q
      simp only [SimpleGraph.bot_adj, iff_false]
      rintro (h | h)
      · exact he ⟨p, q, h⟩
      · exact he ⟨(p.1, p.2), (q.1, p.2), by simp [SimpleGraph.boxProd_adj, h.1]⟩
    rw [hbot, treewidth_bot]
    have := treewidth_nonneg (G □ H)
    linarith

/-- The open question of arXiv:2110.00721 has a positive answer (with `c = 16`). -/
theorem question : Question.{u, v} := by
  refine ⟨16, by norm_num, ?_⟩
  intro V W _ _ _ _ G H
  exact_mod_cast (theorem1 V W G H).2

theorem theorem2 : Theorem2.{u, v} := by
  intro V W _ _ _ _ G H
  obtain ⟨n, D, hD⟩ := pathwidth_mem (G □ H)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (pathwidth_nonneg (G □ H))
  obtain ⟨m, A, S, B, h⟩ := chain_of_decomp D t ((D.width_le t).1 (by rw [hD, ht]))
  have := pathwidth_le_of_chain h
  rw [ht]
  push_cast at this ⊢
  linarith

/-- Why the graphs must be non-empty: with a graph without vertices both sides are `-1`,
so the inequality fails for every `c > 1`. -/
example (c : ℝ) (hc : 1 < c) (G H : SimpleGraph (Fin 0)) :
    ¬ (treewidth (G ⊠ H) : ℝ) ≤ c * treewidth (G □ H) := by
  rw [treewidth_empty, treewidth_empty]; push_cast; linarith

end TWCS

#print axioms TWCS.theorem1
#print axioms TWCS.question
#print axioms TWCS.theorem2
