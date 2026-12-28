import TWCS.Defs

/-! Basic facts on treewidth and pathwidth, and sanity checks of the definitions. -/

open Finset

namespace TWCS

universe u v

theorem conn_map {ι κ : Type*} {T : SimpleGraph ι} {T' : SimpleGraph κ} (f : T →g T') (s : Set ι)
    (h : (T.induce s).Connected) : (T'.induce (f '' s)).Connected := by
  refine h.map (SimpleGraph.induceHom f (Set.mapsTo_image f s)) ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

variable {V : Type u} {G : SimpleGraph V}

theorem Decomp.width_le {ι : Type v} [Fintype ι] {T : SimpleGraph ι} (D : Decomp G T) (k : ℕ) :
    D.width ≤ k ↔ ∀ x, #(D.bag x) ≤ k + 1 := by
  have : D.width ≤ k ↔ (univ.sup fun x => #(D.bag x)) ≤ k + 1 := by
    unfold Decomp.width; omega
  rw [this]; simp

theorem Decomp.neg_one_le {ι : Type v} [Fintype ι] {T : SimpleGraph ι} (D : Decomp G T) :
    -1 ≤ D.width := by unfold Decomp.width; omega

/-- Relabel the nodes. -/
def Decomp.relabel {ι κ : Type*} {T : SimpleGraph ι} (D : Decomp G T) (e : κ ≃ ι) :
    Decomp G (T.comap e) where
  bag x := D.bag (e x)
  conn v := by
    have := conn_map (SimpleGraph.Iso.comap e T).symm.toHom _ (D.conn v)
    have hs : {x | v ∈ D.bag (e x)} =
        ((SimpleGraph.Iso.comap e T).symm.toHom : ι → κ) '' {x | v ∈ D.bag x} := by
      ext x
      simp only [Set.mem_image]
      constructor
      · intro h; exact ⟨e x, h, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change v ∈ D.bag (e (e.symm y))
        rw [e.apply_symm_apply]; exact hy
    rw [hs]; exact this
  edge a b h := by
    obtain ⟨x, hx⟩ := D.edge a b h
    exact ⟨e.symm x, by simpa using hx⟩

theorem treeWidths_bdd (G : SimpleGraph V) : BddBelow (treeWidths G) :=
  ⟨-1, by rintro _ ⟨n, T, D, -, rfl⟩; exact D.neg_one_le⟩

theorem pathWidths_bdd (G : SimpleGraph V) : BddBelow (pathWidths G) :=
  ⟨-1, by rintro _ ⟨n, D, rfl⟩; exact D.neg_one_le⟩

theorem treewidth_le {ι : Type v} [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree) (D : Decomp G T) (k : ℕ)
    (h : ∀ x, #(D.bag x) ≤ k + 1) : treewidth G ≤ k := by
  let e := (Fintype.equivFin ι).symm
  have h1 : (D.relabel e).width ≤ k := (Decomp.width_le _ _).2 fun x => h (e x)
  exact (csInf_le (treeWidths_bdd G)
    ⟨_, _, D.relabel e, (SimpleGraph.Iso.comap e T).isTree_iff.2 hT, rfl⟩).trans h1

theorem pathwidth_le {n : ℕ} (D : Decomp G (SimpleGraph.pathGraph (n + 1))) (k : ℕ)
    (h : ∀ x, #(D.bag x) ≤ k + 1) : pathwidth G ≤ k :=
  (csInf_le (pathWidths_bdd G) ⟨_, D, rfl⟩).trans ((D.width_le k).2 h)

/-- The decomposition with one bag. -/
def oneBag [Fintype V] (G : SimpleGraph V) {ι : Type v} [Unique ι] (T : SimpleGraph ι) : Decomp G T where
  bag _ := univ
  conn v := by
    have : Nonempty {x : ι | v ∈ (univ : Finset V)} := ⟨⟨default, by simp⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by rw [Subsingleton.elim a b]
  edge _ _ _ := ⟨default, by simp⟩

/-- The minimum in the definition of treewidth is attained. -/
theorem treewidth_mem [Fintype V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (D : Decomp G T), T.IsTree ∧ D.width = treewidth G :=
  Int.csInf_mem (s := treeWidths G)
    ⟨_, 1, ⊥, oneBag G _, SimpleGraph.IsTree.of_subsingleton, rfl⟩ (treeWidths_bdd G)

/-- The minimum in the definition of pathwidth is attained. -/
theorem pathwidth_mem [Fintype V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (D : Decomp G (SimpleGraph.pathGraph (n + 1))), D.width = pathwidth G :=
  Int.csInf_mem (s := pathWidths G) ⟨_, 0, oneBag (ι := Fin 1) G _, rfl⟩ (pathWidths_bdd G)

theorem Decomp.width_nonneg [Nonempty V] {ι : Type v} [Fintype ι] {T : SimpleGraph ι} (D : Decomp G T) :
    0 ≤ D.width := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x, hx⟩ := (D.conn v).nonempty
  have h1 : 0 < #(D.bag x) := card_pos.2 ⟨v, hx⟩
  have h2 := le_sup (f := fun x => #(D.bag x)) (mem_univ x)
  unfold Decomp.width; omega

theorem Decomp.one_le_width {a b : V} (hab : G.Adj a b) {ι : Type v} [Fintype ι] {T : SimpleGraph ι}
    (D : Decomp G T) : 1 ≤ D.width := by
  classical
  obtain ⟨x, hx⟩ := D.edge a b hab
  have h1 : 1 < #(D.bag x) := one_lt_card.2 ⟨a, hx.1, b, hx.2, hab.ne⟩
  have h2 := le_sup (f := fun x => #(D.bag x)) (mem_univ x)
  unfold Decomp.width; omega

theorem treewidth_nonneg [Fintype V] [Nonempty V] (G : SimpleGraph V) : 0 ≤ treewidth G := by
  obtain ⟨n, T, D, -, h⟩ := treewidth_mem G
  rw [← h]; exact D.width_nonneg

theorem pathwidth_nonneg [Fintype V] [Nonempty V] (G : SimpleGraph V) : 0 ≤ pathwidth G := by
  obtain ⟨n, D, h⟩ := pathwidth_mem G
  rw [← h]; exact D.width_nonneg

theorem one_le_treewidth [Fintype V] {a b : V} (hab : G.Adj a b) : 1 ≤ treewidth G := by
  obtain ⟨n, T, D, -, h⟩ := treewidth_mem G
  rw [← h]; exact D.one_le_width hab

/-- `tw G ≤ |V(G)| - 1`. -/
theorem treewidth_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    treewidth G ≤ (Fintype.card V : ℤ) - 1 := by
  have hc : 0 < Fintype.card V := Fintype.card_pos
  have := treewidth_le (G := G) (T := (⊥ : SimpleGraph (Fin 1))) SimpleGraph.IsTree.of_subsingleton
    (oneBag G _) (Fintype.card V - 1) (fun x => by simp [oneBag]; omega)
  omega

/-- A graph without edges has treewidth `0`. -/
theorem treewidth_bot [Fintype V] [Nonempty V] : treewidth (⊥ : SimpleGraph V) = 0 := by
  classical
  obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le
  refine le_antisymm ?_ (treewidth_nonneg _)
  refine treewidth_le hT (D := ⟨fun v => {v}, fun v => ?_, fun _ _ h => (by simp at h)⟩) 0 (by simp)
  have : {x : V | v ∈ ({x} : Finset V)} = {v} := by ext x; simp [eq_comm]
  rw [this]
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact SimpleGraph.Connected.mk fun a b => by rw [Subsingleton.elim a b]

/-- `tw K₂ = 1`. -/
example : treewidth (⊤ : SimpleGraph (Fin 2)) = 1 :=
  le_antisymm (by simpa using treewidth_le_card (⊤ : SimpleGraph (Fin 2)))
    (one_le_treewidth (a := 0) (b := 1) (by simp))

/-- The convention for the graph without vertices is `tw = -1`; this is why non-empty graphs are assumed. -/
theorem treewidth_empty [Fintype V] [IsEmpty V] (G : SimpleGraph V) : treewidth G = -1 := by
  obtain ⟨n, T, D, -, h⟩ := treewidth_mem G
  rw [← h]
  have : ∀ x, D.bag x = ∅ := fun x => Finset.eq_empty_of_isEmpty _
  simp [Decomp.width, this]

theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected n, ?_⟩
  have h1 := (SimpleGraph.pathGraph_connected n).card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (SimpleGraph.pathGraph (n + 1)).edgeSet ≤ n := by
    have hs : (SimpleGraph.pathGraph (n + 1)).edgeSet ⊆
        Set.range (fun i : Fin n => s(i.castSucc, i.succ)) := by
      intro e
      induction e with | _ a b
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
      rintro (h | h)
      · refine ⟨⟨a, by omega⟩, ?_⟩
        have e1 : (⟨a, by omega⟩ : Fin n).castSucc = a := by ext; simp
        have e2 : (⟨a, by omega⟩ : Fin n).succ = b := by ext; simpa using h
        simp only [e1, e2]
      · refine ⟨⟨b, by omega⟩, ?_⟩
        have e1 : (⟨b, by omega⟩ : Fin n).castSucc = b := by ext; simp
        have e2 : (⟨b, by omega⟩ : Fin n).succ = a := by ext; simpa using h
        simp only [e1, e2]; exact Sym2.eq_swap
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    refine this.trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2 ⊢
  omega

/-- `tw G ≤ pw G`. -/
theorem treewidth_le_pathwidth [Fintype V] (G : SimpleGraph V) : treewidth G ≤ pathwidth G := by
  obtain ⟨n, D, h⟩ := pathwidth_mem G
  rw [← h]
  exact csInf_le (treeWidths_bdd G) ⟨_, _, D, pathGraph_isTree n, rfl⟩

end TWCS
