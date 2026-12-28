import Mathlib

/-! # Statements: `{P_t, diamond}`-free graphs are not near optimal colourable for `t ≥ 9` -/

namespace PTDMAX
open SimpleGraph

/-- `G` is `H`-free: no induced subgraph of `G` is isomorphic to `H`. -/
def IndFree {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ¬ H.IsIndContained G

/-- `K_n - e`: the complete graph on `0, ..., n-1` without the edge between `0` and `1`. -/
def cliqueMinusEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ¬ (a.val = 0 ∧ b.val = 1) ∧ ¬ (a.val = 1 ∧ b.val = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.2 h'.symm, fun h' => h.2.1 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The diamond: `K₄` minus an edge. -/
def diamond : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- The disjoint union of the paths `P_{n 0}, ..., P_{n (k-1)}`. -/
def pathUnion {k : ℕ} (n : Fin k → ℕ) : SimpleGraph (Σ i, Fin (n i)) where
  Adj x y := x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => by rcases h.2 with h | h <;> omega⟩

/-- A class `𝒞` of finite graphs is near optimal colourable (Ju, Huang): there is a constant `c`
with `χ(G) ≤ max {c, ω(G)}` for all `G` in the class. -/
def NearOptimalColourable (𝒞 : ∀ V : Type, SimpleGraph V → Prop) : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), 𝒞 V G →
    G.chromaticNumber ≤ ((max c G.cliqueNum : ℕ) : ℕ∞)

/-! ### The construction

The nodes of the tree `T` are the lists over `Fin q` of length at most `q`; the root is `[]` and the
children of `v` are the lists `i :: v`. So "`c` is above `d`" is "`c` is a suffix of `d`", the
leaves are the lists of length `q`, and two non-root nodes have the same parent iff their tails
agree. -/

/-- The leaves of `T`. -/
abbrev Leaf (q : ℕ) : Type := {l : List (Fin q) // l.length = q}

/-- The non-root nodes of `T`. -/
abbrev Node (q : ℕ) : Type := {l : List (Fin q) // l ≠ [] ∧ l.length ≤ q}

/-- Adjacency in `G_q`: `inl x` is the leaf vertex `x`, `inr c` is the vertex `y_c`. -/
def treeAdj (q : ℕ) : Leaf q ⊕ Node q → Leaf q ⊕ Node q → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr c => c.1 <:+ x.1
  | .inr c, .inl x => c.1 <:+ x.1
  | .inr c, .inr d => c ≠ d ∧ c.1.tail = d.1.tail

/-- The graph `G_q`. -/
def treeGraph (q : ℕ) : SimpleGraph (Leaf q ⊕ Node q) where
  Adj := treeAdj q
  symm := ⟨by
    rintro (x | c) (y | d) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | c) h
    · exact h
    · exact h.1 rfl⟩

/-! ### The statements -/

/-- **Theorem 1.** For every `q ≥ 2` there is a finite `{P_9, diamond}`-free graph with
`ω = q` and `χ = q + 1`. -/
def Theorem1 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    IndFree (pathGraph 9) G ∧ IndFree diamond G ∧
      G.cliqueNum = q ∧ G.chromaticNumber = ((q + 1 : ℕ) : ℕ∞)

/-- **Theorem 1**, with the graph named: it is `G_q`. -/
def Theorem1Explicit : Prop :=
  ∀ q : ℕ, 2 ≤ q → Finite (Leaf q ⊕ Node q) ∧
    IndFree (pathGraph 9) (treeGraph q) ∧ IndFree diamond (treeGraph q) ∧
      (treeGraph q).cliqueNum = q ∧ (treeGraph q).chromaticNumber = ((q + 1 : ℕ) : ℕ∞)

/-- **Corollary 2, first part.** For `t ≥ 9` the class of `{P_t, diamond}`-free graphs is not near
optimal colourable. -/
def Corollary2 : Prop :=
  ∀ t : ℕ, 9 ≤ t →
    ¬ NearOptimalColourable fun _ G => IndFree (pathGraph t) G ∧ IndFree diamond G

/-- **Corollary 2, general part.** `n ≥ 4` and `H` any graph with an induced `P_9`. -/
def Corollary2General : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) (H : SimpleGraph W), (pathGraph 9).IsIndContained H →
    ¬ NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G

/-- **Corollary 2, linear forests.** `n ≥ 4` and `H` a disjoint union of paths, one of them on at
least 9 vertices. -/
def Corollary2Forest : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) (H : SimpleGraph W) (k : ℕ) (m : Fin k → ℕ),
    Nonempty (H ≃g pathUnion m) → (∃ i, 9 ≤ m i) →
      ¬ NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G

/-! ### Sanity checks -/

/-- The diamond is `K_4 - e`. -/
theorem diamond_eq : diamond = cliqueMinusEdge 4 := by
  ext a b
  simp only [diamond, cliqueMinusEdge, deleteEdges_adj, top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, Fin.ext_iff]
  tauto

/-- The class of complete graphs is near optimal colourable, so the notion is not always false. -/
example : NearOptimalColourable fun _ G => G = ⊤ := by
  classical
  refine ⟨0, fun V _ G hG => ?_⟩
  cases nonempty_fintype V
  subst hG
  have h : (Finset.univ : Finset V).card ≤ (⊤ : SimpleGraph V).cliqueNum :=
    IsClique.card_le_cliqueNum (by intro a _ b _ h; exact h)
  rw [chromaticNumber_top]
  exact_mod_cast le_trans h (le_max_right _ _)

instance (q : ℕ) : DecidableRel (treeGraph q).Adj := fun a b => by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [treeGraph, treeAdj] <;> infer_instance

/-- An induced `P_8` in `G_2`: the bound 9 is sharp for this family. -/
def eight : Fin 8 → Leaf 2 ⊕ Node 2 :=
  ![.inr ⟨[1, 0], by decide⟩, .inr ⟨[0, 0], by decide⟩, .inl ⟨[0, 0], by decide⟩,
    .inr ⟨[0], by decide⟩, .inr ⟨[1], by decide⟩, .inl ⟨[0, 1], by decide⟩,
    .inr ⟨[0, 1], by decide⟩, .inr ⟨[1, 1], by decide⟩]

theorem eight_adj : ∀ i j : Fin 8, (treeGraph 2).Adj (eight i) (eight j) ↔
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by decide

theorem eight_inj : ∀ i j : Fin 8, eight i = eight j → i = j := by decide

example : ¬ IndFree (pathGraph 8) (treeGraph 2) := fun h =>
  h ⟨⟨⟨eight, fun a b => eight_inj a b⟩, by
    intro a b
    rw [pathGraph_adj]
    exact eight_adj a b⟩⟩

end PTDMAX
