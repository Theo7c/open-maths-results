import Mathlib

/-! # The Boolean dimension of the Boolean lattice: definitions and statements -/

namespace BDIM

/-- `P` has a Boolean realizer of size `d`: linear orders `L 0, ..., L (d-1)` on `P` and any map
`φ : {0,1}^d → {0,1}` with `x ≤ y` in `P` iff `φ ([x ≤ y in L i])_i = 1`. The orders need not be
linear extensions of `P`. -/
def HasBooleanRealizer (P : Type*) [LE P] (d : ℕ) : Prop :=
  ∃ (L : Fin d → LinearOrder P) (φ : (Fin d → Prop) → Prop),
    ∀ x y : P, x ≤ y ↔ φ fun i => (L i).le x y

/-- Boolean dimension: the least size of a Boolean realizer. (`sInf ∅ = 0`, so a value only means
something together with `HasBooleanRealizer P (bdim P)`, which is part of the statement.) -/
noncomputable def bdim (P : Type*) [LE P] : ℕ := sInf {d | HasBooleanRealizer P d}

/-- The Boolean lattice `B_n`: subsets of an `n`-element set, ordered by inclusion. -/
abbrev Lat (n : ℕ) : Type := Finset (Fin n)

/-- **Theorem 7.1**, for realizers. -/
def LowerBound : Prop :=
  ∀ (n d : ℕ) (α : ℝ), 1 / 2 < α → α < Real.logb 2 3 - 1 → HasBooleanRealizer (Lat n) d →
    (n : ℝ) * (Real.logb 2 3 - 1 - α) / Real.logb 2 (2 / ((4 : ℝ) ^ α - 2)) ≤ d

/-- The easy upper bound: `B_n` has a Boolean realizer of size `n`. -/
def UpperBound : Prop := ∀ n : ℕ, HasBooleanRealizer (Lat n) n

/-- **Answer to the published question**: `bdim (B_n)` is attained and has order of magnitude `n`. -/
def OrderOfMagnitude : Prop :=
  (∀ n, HasBooleanRealizer (Lat n) (bdim (Lat n))) ∧
    (fun n : ℕ => (bdim (Lat n) : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ)

/-! ### Sanity checks -/

/-- A linear order has a Boolean realizer of size 1. -/
example : HasBooleanRealizer ℕ 1 :=
  ⟨fun _ => inferInstance, fun v => v 0, fun _ _ => Iff.rfl⟩

/-- Size 0 is impossible for `B_1`: the property is not always true. -/
example : ¬ HasBooleanRealizer (Lat 1) 0 := by
  rintro ⟨L, φ, h⟩
  have h1 := (h ∅ {0}).1 (Finset.empty_subset _)
  have e : (fun i => (L i).le {0} ∅) = fun i => (L i).le ∅ {0} := funext fun i => i.elim0
  have h2 : ({0} : Finset (Fin 1)) ≤ ∅ := (h {0} ∅).2 (e ▸ h1)
  exact absurd h2 (by decide)

end BDIM
