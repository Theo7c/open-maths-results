import Mathlib

/-! Definitions of arXiv:1910.03416v4 (Section 1.2) and the question `ques: Erdos2`.
`ℕ` in the source starts at 1, so positivity is written out here. -/

namespace DPM

/-- `(L, H)` is a cover of `G`: conditions (1)-(4) of the source.
`matching` is asked for every ordered pair `(u, v)`, so it bounds both ends of the
edges between `L u` and `L v`; the matching may be empty or partial. -/
structure IsCover {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (L : V → Set W) : Prop where
  nonempty : ∀ u, (L u).Nonempty
  disjoint : ∀ u v, u ≠ v → Disjoint (L u) (L v)
  union : ⋃ u, L u = Set.univ
  indep : ∀ u, H.IsIndepSet (L u)
  edge : ∀ u v, u ≠ v → (∃ a ∈ L u, ∃ b ∈ L v, H.Adj a b) → G.Adj u v
  matching : ∀ u v, G.Adj u v → ∀ a ∈ L u, ∀ b ∈ L v, ∀ b' ∈ L v,
    H.Adj a b → H.Adj a b' → b = b'

/-- `G` is `(𝓗, b)`-colorable: an independent `S ⊆ V(H)` with `|S ∩ L v| ≥ b` for all `v`. -/
def CoverColorable {V W : Type} (H : SimpleGraph W) (L : V → Set W) (b : ℕ) : Prop :=
  ∃ S : Set W, H.IsIndepSet S ∧ ∀ v, b ≤ (S ∩ L v).ncard

/-- `G` is `(a, b)`-DP-colorable: colorable for every `a`-fold cover. (For `a ≥ 1` and finite `G`
the graph `H` is automatically finite.) -/
def DPColorable {V : Type} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) (L : V → Set W),
    IsCover G H L → (∀ u, (L u).ncard = a) → CoverColorable H L b

/-- The literal question `ques: Erdos2`, read as a statement. -/
def Erdos2 : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V) (a b t : ℕ),
    1 ≤ b → b ≤ a → 1 ≤ t → DPColorable G a b → DPColorable G (a * t) (b * t)

/-- Part 1 of the paper theorem: counterexample for every `a ≥ 3`, with `t = 2`. -/
def Counterexample : Prop :=
  ∀ a : ℕ, 3 ≤ a → ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
    Fintype.card V = (a - 2) + 8 * (2 * a).choose 2 ^ (a - 2) ∧
    DPColorable G a 1 ∧ ¬ DPColorable G (2 * a) 2

/-- Part 2 of the paper theorem: for `a ≤ 2` the implication holds for all `t`. -/
def SmallCase : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V) (a t : ℕ),
    1 ≤ a → a ≤ 2 → 1 ≤ t → DPColorable G a 1 → DPColorable G (a * t) t

end DPM
