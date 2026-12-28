import Mathlib

/-!
# TFD4: definitions and final statements

Source: Grzesik, Győri, Salia, Tompkins, "Subgraph densities in K_r-free graphs", EJC 30(1) (2023), P1.51,
Conjecture 3: "If G is a bipartite graph with diameter at most 4, then ex(n, G, K_3) is asymptotically
achieved in a complete bipartite graph."

Copies are Mathlib's `SimpleGraph.copyCount`: subgraphs, not necessarily induced, isomorphic to `H`.
The diameter is `SimpleGraph.ediam`, which is infinite for disconnected graphs.
-/

open Finset Filter Asymptotics

namespace TFD4

universe u

/-- `ex(n, H, F)`: the maximum number of (not necessarily induced) copies of `H` in an `n`-vertex graph
which does not contain `F` as a subgraph. -/
noncomputable def ex {W T : Type*} (n : ℕ) (H : SimpleGraph W) (F : SimpleGraph T) : ℕ := by
  classical exact (univ.filter fun G : SimpleGraph (Fin n) => F.Free G).sup fun G => G.copyCount H

/-- The triangle `K_3`. -/
abbrev K3 : SimpleGraph (Fin 3) := ⊤

/-- The number of copies of `H` in the complete bipartite graph with parts of sizes `a` and `b`. -/
noncomputable def bip {W : Type*} (H : SimpleGraph W) (a b : ℕ) : ℕ :=
  (completeBipartiteGraph (Fin a) (Fin b)).copyCount H

/-- `ex(n, H, K_3)` is asymptotically achieved by complete bipartite graphs on `n` vertices. -/
def AsympBipartite {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ a : ℕ → ℕ, (∀ n, a n ≤ n) ∧
    (fun n => (bip H (a n) (n - a n) : ℝ)) ~[atTop] fun n => (ex n H K3 : ℝ)

/-- Conjecture 3 of the source. -/
def Conjecture3 : Prop :=
  ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W),
    H.IsBipartite → H.ediam ≤ 4 → AsympBipartite H

/-- `z^p (1-z)^q + z^q (1-z)^p`. -/
def split (p q : ℕ) (z : ℝ) : ℝ := z ^ p * (1 - z) ^ q + z ^ q * (1 - z) ^ p

/-- The maximum `M(p,q)` of `split p q` on `[0,1]`. -/
noncomputable def M (p q : ℕ) : ℝ := sSup (split p q '' Set.Icc 0 1)

/-- Theorem 3 of the paper: the constant, for a graph with colour classes `X` and its complement. -/
def Theorem3 : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W] (H : SimpleGraph W) (X : Finset W),
    (∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) → H.ediam ≤ 4 →
    Tendsto (fun n : ℕ => (ex n H K3 : ℝ) / (n : ℝ) ^ Fintype.card W) atTop
      (nhds (M #X #Xᶜ / Nat.card (H ≃g H)))

/-- The double star `D(p'+1, q'+1)`: the edge `inl none — inr none`, `p'` more leaves at `inr none`
and `q'` more leaves at `inl none`. -/
def doubleStar (p' q' : ℕ) : SimpleGraph (Option (Fin p') ⊕ Option (Fin q')) where
  Adj a b := match a, b with
    | .inl x, .inr y => x = none ∨ y = none
    | .inr y, .inl x => x = none ∨ y = none
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

/-- Theorem 1 of the paper, in any finite host graph: `H` has colour classes `X`, `Xᶜ` with
`#X = p'+1 ≥ #Xᶜ = q'+1`, and any two vertices of different classes are joined by a walk of length 3. -/
def Theorem1 : Prop :=
  ∀ (W V : Type u) [Fintype W] [DecidableEq W] [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V)
    (X : Finset W) (p' q' : ℕ),
    (∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) → #X = p' + 1 → #Xᶜ = q' + 1 → q' ≤ p' →
    (∀ x ∈ X, ∀ y ∉ X, H.edist x y ≤ 3) →
    Nat.card (H →g G) ≤ Nat.card (doubleStar p' q' →g G)

/-! ### Sanity checks -/

/-- The hypotheses of the conjecture can hold. -/
example : (⊤ : SimpleGraph (Fin 2)).IsBipartite ∧ (⊤ : SimpleGraph (Fin 2)).ediam ≤ 4 := by
  refine ⟨SimpleGraph.colorable_of_fintype _ |>.mono (by simp), ?_⟩
  rw [SimpleGraph.ediam_top]; norm_num

/-- A path on 5 vertices, of diameter 4, is allowed. -/
example : (SimpleGraph.pathGraph 5).ediam ≤ 4 := by
  have e : ∀ a b : Fin 5, (SimpleGraph.pathGraph 5).Adj a b → (SimpleGraph.pathGraph 5).edist a b ≤ 1 :=
    fun a b h => (SimpleGraph.edist_eq_one_iff_adj.2 h).le
  have key : ∀ k : ℕ, ∀ a b : Fin 5, a.val + k = b.val → (SimpleGraph.pathGraph 5).edist a b ≤ k := by
    intro k
    induction k with
    | zero => intro a b h; have : a = b := Fin.ext (by simpa using h); simp [this]
    | succ k ih =>
      intro a b h
      have h1 := ih a ⟨a.val + k, by omega⟩ rfl
      have h2 := e ⟨a.val + k, by omega⟩ b (by rw [SimpleGraph.pathGraph_adj]; left; simp; omega)
      exact (SimpleGraph.edist_triangle).trans (by push_cast; exact add_le_add h1 h2)
  rw [SimpleGraph.ediam_le_iff]
  intro a b
  rcases le_total a.val b.val with h | h
  · exact (key (b.val - a.val) a b (by omega)).trans (by exact_mod_cast (by omega : b.val - a.val ≤ 4))
  · rw [SimpleGraph.edist_comm]
    exact (key (a.val - b.val) b a (by omega)).trans (by exact_mod_cast (by omega : a.val - b.val ≤ 4))

/-- Disconnected graphs are excluded. -/
example : ¬ (⊥ : SimpleGraph (Fin 2)).ediam ≤ 4 := by simp

/-- An edge is found in a graph on two vertices, and not on one vertex. -/
example : 0 < ex 2 (⊤ : SimpleGraph (Fin 2)) K3 := by
  classical
  have h : K3.Free (⊤ : SimpleGraph (Fin 2)) := by
    rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have h1 : 0 < (⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 2)) :=
    SimpleGraph.copyCount_pos.2 .rfl
  unfold ex
  exact h1.trans_le (le_sup (f := fun G : SimpleGraph (Fin 2) => G.copyCount (⊤ : SimpleGraph (Fin 2)))
    (by simpa using h))

example : ex 1 (⊤ : SimpleGraph (Fin 2)) K3 = 0 := by
  classical
  unfold ex
  refine Nat.le_zero.1 (Finset.sup_le fun G _ => ?_)
  rw [Nat.le_zero, SimpleGraph.copyCount_eq_zero]
  rintro ⟨f⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-- The double star `D(2,1)` is the path with two edges. -/
example : ∀ a b, (doubleStar 1 0).Adj a b ↔ (a = .inr none ∧ b ≠ .inr none) ∨ (b = .inr none ∧ a ≠ .inr none) := by
  rintro (a | a) (b | b) <;> rcases a with _ | a <;> rcases b with _ | b <;>
    first | exact a.elim0 | exact b.elim0 | simp [doubleStar]

end TFD4
