import DPM.Graph
import DPM.Small

namespace DPM

/-- For every `a ≥ 3` some graph is `(a,1)`- but not `(2a,2)`-DP-colorable. -/
theorem counterexample : Counterexample := by
  intro a ha
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 2 := ⟨a - 2, by omega⟩
  exact ⟨Vt n, inferInstance, ⟨.inl ⟨0, by omega⟩⟩, Gr n, by simpa using cardVt n,
    pos n (by omega), neg n (by omega)⟩

/-- The answer to the question `ques: Erdos2` of arXiv:1910.03416v4 is no. -/
theorem not_erdos2 : ¬ Erdos2 := by
  intro h
  obtain ⟨V, _, _, G, -, h1, h2⟩ := counterexample 3 le_rfl
  exact h2 (h V G 3 1 2 le_rfl (by norm_num) (by norm_num) h1)

/-- The smallest graph of the family has 121 vertices. -/
theorem counterexample_121 : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = 121 ∧ DPColorable G 3 1 ∧ ¬ DPColorable G 6 2 := by
  obtain ⟨V, i, _, G, hV, h1, h2⟩ := counterexample 3 le_rfl
  exact ⟨V, i, G, by rw [hV]; decide, h1, h2⟩

end DPM

#print axioms DPM.counterexample
#print axioms DPM.not_erdos2
#print axioms DPM.counterexample_121
#print axioms DPM.smallCase
#print axioms DPM.coverColorable_iff_exact
