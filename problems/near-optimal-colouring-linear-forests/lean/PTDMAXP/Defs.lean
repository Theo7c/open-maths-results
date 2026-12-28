import PTDMAXP.NineDefs

/-! # Target statements: `{H, K_n - e}`-free graphs, `H` a forest

`IndFree`, `cliqueMinusEdge`, `pathUnion` and `NearOptimalColourable` are those of the finished
package PTDMAX (`NineDefs`). -/

namespace PTDMAXP
open SimpleGraph PTDMAX

/-- `mP_8`: the disjoint union of `m` paths on 8 vertices. -/
abbrev eightPaths (m : ℕ) : SimpleGraph (Σ _ : Fin m, Fin 8) := pathUnion fun _ : Fin m => 8

/-- **Theorem 6.** -/
def Theorem6 : Prop :=
  ∀ n m : ℕ, 4 ≤ n → 1 ≤ m →
    NearOptimalColourable fun _ G => IndFree (eightPaths m) G ∧ IndFree (cliqueMinusEdge n) G

/-- `H` is a linear forest all of whose components have at most 8 vertices. -/
def ShortLinearForest {W : Type} (H : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (l : Fin k → ℕ), (∀ i, l i ≤ 8) ∧ Nonempty (H ≃g pathUnion l)

/-- **Corollary 7 for forests.** This decides the published problem (Ju, Huang, arXiv:2303.18003v2,
Section 5), which asks it for the forests `H` with an independent set of size 3. -/
def ForestStatement : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic →
    ((NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G) ↔
      ShortLinearForest H)

/-- **Corollary 7**, all finite `H`. Needs in addition Erdős's theorem on girth and chromatic
number. Not needed for the published problem. -/
def Corollary7 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Finite W] (H : SimpleGraph W),
    ((NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G) ↔
      ShortLinearForest H)

/-! ### Sanity checks -/

example : ShortLinearForest (eightPaths 3) := ⟨3, fun _ => 8, fun _ => le_rfl, ⟨Iso.refl⟩⟩

/-- A graph with an induced `P_9` is not a short linear forest. -/
theorem not_short_of_nine {W : Type} {H : SimpleGraph W} (h : (pathGraph 9).IsIndContained H) :
    ¬ ShortLinearForest H := by
  rintro ⟨k, l, hl, ⟨e⟩⟩
  obtain ⟨f⟩ := h
  let g : Fin 9 → Σ i, Fin (l i) := fun a => e (f a)
  have ginj : Function.Injective g := e.injective.comp f.injective
  have gadj : ∀ a b, (pathGraph 9).Adj a b → (pathUnion l).Adj (g a) (g b) := fun a b hab =>
    e.map_rel_iff.2 (f.map_rel_iff.2 hab)
  have hs : ∀ j : ℕ, ∀ hj : j < 9, (g ⟨j, hj⟩).1 = (g 0).1 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have := gadj ⟨j, by omega⟩ ⟨j + 1, hj⟩ (by rw [pathGraph_adj]; left; rfl)
      exact this.1.symm.trans (ih (by omega))
  have hval : Function.Injective fun a : Fin 9 => (⟨(g a).2.val, by
      have h1 := (g a).2.isLt
      have h2 := hl (g a).1
      omega⟩ : Fin 8) := by
    intro a b hab
    apply ginj
    have h1 : (g a).1 = (g b).1 := (hs a.1 a.2).trans (hs b.1 b.2).symm
    have h2 : (g a).2.val = (g b).2.val := congrArg Fin.val hab
    revert h1 h2
    generalize g a = x
    generalize g b = y
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    intro h1 h2
    cases h1
    exact congrArg _ (Fin.ext h2)
  simpa using Fintype.card_le_of_injective _ hval

end PTDMAXP
