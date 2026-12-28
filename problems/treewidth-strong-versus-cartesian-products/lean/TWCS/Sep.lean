import TWCS.Defs
import TWCS.Hall
import TWCS.Matching

/-! Separations, Lemma 2 and Lemma 3. -/

open Finset

namespace TWCS

/-- A separation `(A, S, B)`: a partition of the vertices with no edge between `A` and `B`. -/
structure IsSep {V : Type*} (Γ : SimpleGraph V) (A S B : Finset V) : Prop where
  cover : ∀ v, v ∈ A ∨ v ∈ S ∨ v ∈ B
  dAS : ∀ v ∈ A, v ∉ S
  dAB : ∀ v ∈ A, v ∉ B
  dSB : ∀ v ∈ S, v ∉ B
  no : ∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Lemma 2: few disjoint diagonals. -/
theorem diag_matching {A S B : Finset (V × W)} (h : IsSep (G □ H) A S B) (M : Finset (V × W))
    (f : V × W → V × W) (hM : M ⊆ A) (hf : Set.InjOn f M)
    (hfB : ∀ i ∈ M, f i ∈ B ∧ (G ⊠ H).Adj i (f i)) : #M ≤ #S := by
  classical
  have hd : ∀ i ∈ M, G.Adj i.1 (f i).1 ∧ H.Adj i.2 (f i).2 := fun i hi =>
    (hfB i hi).2.resolve_left (h.no i (hM hi) _ (hfB i hi).1)
  have hS : ∀ p a b, a ∈ A → b ∈ B → (G □ H).Adj a p → (G □ H).Adj p b → p ∈ S := by
    intro p a b ha hb h1 h2
    rcases h.cover p with hp | hp | hp
    · exact (h.no p hp b hb h2).elim
    · exact hp
    · exact (h.no a ha p hp h1).elim
  have := matching_le (I := M) (fun i => i.1.1) (fun i => i.1.2) (fun i => (f i.1).1) (fun i => (f i.1).2)
    (fun i j h1 h2 => Subtype.ext (Prod.ext h1 h2))
    (fun i j h1 h2 => Subtype.ext (hf i.2 j.2 (Prod.ext h1 h2)))
    S (S.image Prod.swap) #S le_rfl card_image_le (by
      rintro x y z w ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ ⟨k, hk1, hk2⟩ ⟨l, hl1, hl2⟩
      have g1 := (hd k.1 k.2).1
      have g2 := (hd l.1 l.2).2
      rw [hk1, hk2] at g1
      rw [hl1, hl2] at g2
      have hi := hM i.2
      have hj := (hfB j.1 j.2).1
      constructor
      · exact hS _ i.1 (f j.1) hi hj (by simp [SimpleGraph.boxProd_adj, g2])
          (by simp [SimpleGraph.boxProd_adj, g1])
      · refine mem_image.2 ⟨((f j.1).1, i.1.2), ?_, rfl⟩
        exact hS _ i.1 (f j.1) hi hj (by simp [SimpleGraph.boxProd_adj, g1])
          (by simp [SimpleGraph.boxProd_adj, g2]))
  simpa using this

open Classical in
/-- Neighbours in `B`. -/
noncomputable def nb {U : Type*} (Γ : SimpleGraph U) (B : Finset U) (a : U) : Finset U :=
  B.filter fun b => Γ.Adj a b

theorem mem_nb {U : Type*} {Γ : SimpleGraph U} {B : Finset U} {a b : U} :
    b ∈ nb Γ B a ↔ b ∈ B ∧ Γ.Adj a b := by simp [nb]

/-- A minimiser of `|N(X)| - |X|` gives a small vertex cover. -/
theorem cover_le [DecidableEq V] [DecidableEq W] {A S B : Finset (V × W)} (h : IsSep (G □ H) A S B)
    (X : Finset (V × W)) (hXA : X ⊆ A)
    (hX : ∀ Y ⊆ A, #(X.biUnion (nb (G ⊠ H) B)) + #Y ≤ #(Y.biUnion (nb (G ⊠ H) B)) + #X) :
    #(A \ X) + #(X.biUnion (nb (G ⊠ H) B)) ≤ #S := by
  by_cases hne : Nonempty (V × W)
  · exact konig A (nb (G ⊠ H) B) #S (fun M f hM hf hfB =>
      diag_matching h M f hM hf fun i hi => mem_nb.1 (hfB i hi)) X hXA hX
  · have : ∀ Z : Finset (V × W), Z = ∅ := fun Z =>
      eq_empty_iff_forall_notMem.2 fun x _ => hne ⟨x⟩
    simp [this (A \ X), this (X.biUnion _)]

/-- Lemma 3: separations transfer from the Cartesian to the strong product. -/
theorem sep_transfer {A S B : Finset (V × W)} (h : IsSep (G □ H) A S B) :
    ∃ A' S' B', IsSep (G ⊠ H) A' S' B' ∧ A' ⊆ A ∧ B' ⊆ B ∧ #S' ≤ 2 * #S := by
  classical
  obtain ⟨X, hXA, hX⟩ := exists_min_image A.powerset
    (fun Y => (#(Y.biUnion (nb (G ⊠ H) B)) : ℤ) - #Y) ⟨∅, by simp⟩
  rw [mem_powerset] at hXA
  have hc := cover_le h X hXA (fun Y hY => by have := hX Y (mem_powerset.2 hY); omega)
  set N := X.biUnion (nb (G ⊠ H) B) with hN
  have hNB : N ⊆ B := fun b hb => by
    obtain ⟨a, _, hb⟩ := mem_biUnion.1 hb
    exact (mem_nb.1 hb).1
  refine ⟨X, S ∪ ((A \ X) ∪ N), B \ N, ⟨?_, ?_, ?_, ?_, ?_⟩, hXA, sdiff_subset, ?_⟩
  · intro v
    simp only [mem_union, mem_sdiff]
    rcases h.cover v with hv | hv | hv <;> tauto
  · intro v hv
    have h1 := h.dAS v (hXA hv)
    have h2 := fun hn => h.dAB v (hXA hv) (hNB hn)
    simp only [mem_union, mem_sdiff]; tauto
  · intro v hv hb
    exact h.dAB v (hXA hv) (mem_sdiff.1 hb).1
  · intro v hv hb
    have hb := mem_sdiff.1 hb
    simp only [mem_union, mem_sdiff] at hv
    rcases hv with hv | hv | hv
    · exact h.dSB v hv hb.1
    · exact h.dAB v hv.1 hb.1
    · exact hb.2 hv
  · intro a ha b hb hab
    have hb := mem_sdiff.1 hb
    exact hb.2 (mem_biUnion.2 ⟨a, ha, mem_nb.2 ⟨hb.1, hab⟩⟩)
  · have h1 := card_union_le S ((A \ X) ∪ N)
    have h2 := card_union_le (A \ X) N
    omega

end TWCS
