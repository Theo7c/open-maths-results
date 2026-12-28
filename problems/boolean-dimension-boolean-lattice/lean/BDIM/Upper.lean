import BDIM.Defs

/-! # The easy upper bound: a realizer of size `n` -/

namespace BDIM

/-- First compare membership of `i`, then the colexicographic order (which extends inclusion). -/
def key {n : ℕ} (i : Fin n) (A : Lat n) : Bool ×ₗ Colex (Finset (Fin n)) :=
  toLex (decide (i ∈ A), toColex A)

lemma key_injective {n : ℕ} (i : Fin n) : Function.Injective (key i) := by
  intro A B h
  exact toColex_inj.1 (congrArg (fun p => (ofLex p).2) h)

lemma key_le_of_subset {n : ℕ} (i : Fin n) {A B : Lat n} (h : A ⊆ B) : key i A ≤ key i B := by
  have h2 : toColex A ≤ toColex B := Finset.Colex.toColex_le_toColex_of_subset h
  have h1 : decide (i ∈ A) ≤ decide (i ∈ B) := by
    by_cases ha : i ∈ A
    · simp [ha, h ha]
    · simp [ha]
  rw [key, key, Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2⟩

lemma not_key_le {n : ℕ} (i : Fin n) {A B : Lat n} (ha : i ∈ A) (hb : i ∉ B) :
    ¬ key i A ≤ key i B := by
  rw [key, key, Prod.Lex.toLex_le_toLex]
  simp [ha, hb]

theorem upperBound : UpperBound := by
  intro n
  refine ⟨fun i => LinearOrder.lift' (key i) (key_injective i), fun v => ∀ i, v i, ?_⟩
  intro A B
  constructor
  · intro h i
    exact key_le_of_subset i h
  · intro h i ha
    by_contra hb
    exact not_key_le i ha hb (h i)

end BDIM
