import CRIT.ExLem

/-! Exponent vectors in two variables, and small finite quantifiers. -/

open IsLocalRing Pointwise MvPowerSeries

namespace TRACE216

/-- exponent vector in two variables -/
noncomputable def x2 (a b : ℕ) : Ex 2 := Finsupp.equivFunOnFinite.symm ![a, b]
@[simp] lemma x2_0 (a b : ℕ) : x2 a b 0 = a := rfl
@[simp] lemma x2_1 (a b : ℕ) : x2 a b 1 = b := rfl
lemma ext2 {e f : Ex 2} : e = f ↔ e 0 = f 0 ∧ e 1 = f 1 := by
  rw [DFunLike.ext_iff, Fin.forall_fin_two]
lemma le2 {e f : Ex 2} : e ≤ f ↔ e 0 ≤ f 0 ∧ e 1 ≤ f 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]

lemma mem2 {α : Type} {a b : α} {P : α → Prop} : (∃ m ∈ [a, b], P m) ↔ P a ∨ P b := by simp
lemma ex3 {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, h⟩; fin_cases i <;> tauto
  · rintro (h | h | h) <;> exact ⟨_, h⟩
lemma ex4 {P : Fin 4 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i, h⟩; fin_cases i <;> tauto
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩
lemma ex5 {P : Fin 5 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 := by
  constructor
  · rintro ⟨i, h⟩; fin_cases i <;> tauto
  · rintro (h | h | h | h | h) <;> exact ⟨_, h⟩
lemma all2 {P : Fin 2 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 := Fin.forall_fin_two
lemma all3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

end TRACE216
