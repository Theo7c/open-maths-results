import TFD4.Defs

/-!
# Copies, labelled copies and complete bipartite graphs
-/

open Finset Filter Topology

namespace TFD4

variable {W V V' : Type*} [Fintype W] [Fintype V] [Fintype V']

theorem toSubgraph_adj {H : SimpleGraph W} {G : SimpleGraph V} (f : H.Copy G) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ H.Adj a b := by
  simp only [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_adj, Relation.Map]
  constructor
  · rintro ⟨a', b', h, h1, h2⟩
    have h1 : a' = a := f.injective h1
    have h2 : b' = b := f.injective h2
    subst h1; subst h2; simpa using h
  · intro h; exact ⟨a, b, by simpa using h, rfl, rfl⟩

theorem mem_toSubgraph {H : SimpleGraph W} {G : SimpleGraph V} (f : H.Copy G) (v : V) :
    v ∈ f.toSubgraph.verts ↔ ∃ a, f a = v := by
  simp [SimpleGraph.Copy.toSubgraph]

theorem aut_pos (H : SimpleGraph W) : 0 < Nat.card (H ≃g H) := by
  have : Finite (H ≃g H) := Finite.of_injective (fun e : H ≃g H => (e : W → W)) DFunLike.coe_injective
  have : Nonempty (H ≃g H) := ⟨.refl⟩
  exact Nat.card_pos

theorem labelled_natCard (H : SimpleGraph W) (G : SimpleGraph V) :
    G.labelledCopyCount H = Nat.card (H.Copy G) := by
  classical
  rw [SimpleGraph.labelledCopyCount, Nat.card_eq_fintype_card]

/-- Labelled copies = copies times automorphisms. -/
theorem labelled_eq (H : SimpleGraph W) (G : SimpleGraph V) :
    G.labelledCopyCount H = G.copyCount H * Nat.card (H ≃g H) := by
  classical
  have : Finite (H ≃g H) := Finite.of_injective (fun e : H ≃g H => (e : W → W)) DFunLike.coe_injective
  have := Fintype.ofFinite (H ≃g H)
  rw [SimpleGraph.copyCount_eq_card_image_copyToSubgraph, SimpleGraph.labelledCopyCount,
    Nat.card_eq_fintype_card, ← card_univ (α := H.Copy G)]
  refine (card_eq_sum_card_image SimpleGraph.Copy.toSubgraph _).trans (sum_const_nat ?_)
  intro G' hG'
  obtain ⟨f0, -, rfl⟩ := mem_image.1 hG'
  rw [← card_univ (α := H ≃g H)]
  symm
  refine card_bij (fun σ _ => f0.comp σ.toCopy) ?_ ?_ ?_
  · intro σ _
    rw [mem_filter]
    refine ⟨mem_univ _, SimpleGraph.Subgraph.ext ?_ ?_⟩
    · ext v
      rw [mem_toSubgraph, mem_toSubgraph]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨σ a, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨σ.symm a, by simp⟩
    · ext v w
      simp only [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_adj, Relation.Map]
      constructor
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact ⟨σ a, σ b, σ.map_adj_iff.2 h, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact ⟨σ.symm a, σ.symm b, σ.symm.map_adj_iff.2 h, by simp, by simp⟩
  · intro σ _ τ _ h
    ext a
    have := DFunLike.congr_fun h a
    exact f0.injective (by simpa using this)
  · intro f hf
    have hf : f.toSubgraph = f0.toSubgraph := (mem_filter.1 hf).2
    have h1 : ∀ a, ∃ b, f0 b = f a := fun a => by
      rw [← mem_toSubgraph, ← hf, mem_toSubgraph]; exact ⟨a, rfl⟩
    have h2 : ∀ a, ∃ b, f b = f0 a := fun a => by
      rw [← mem_toSubgraph, hf, mem_toSubgraph]; exact ⟨a, rfl⟩
    choose g hg using h1
    choose g' hg' using h2
    refine ⟨⟨⟨g, g', fun a => f.injective ((hg' _).trans (hg a)), fun a => f0.injective ((hg _).trans (hg' a))⟩, ?_⟩,
      mem_univ _, ?_⟩
    · intro a b
      change H.Adj (g a) (g b) ↔ H.Adj a b
      rw [← toSubgraph_adj f0, ← toSubgraph_adj f, hg, hg, hf]
    · ext a; exact hg a

theorem copyCount_iso_le (H : SimpleGraph W) {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.copyCount H ≤ G'.copyCount H := by
  classical
  refine Nat.le_of_mul_le_mul_right ?_ (aut_pos H)
  rw [← labelled_eq, ← labelled_eq]
  unfold SimpleGraph.labelledCopyCount
  refine Fintype.card_le_of_injective (fun f : H.Copy G => e.toCopy.comp f) fun f g h => ?_
  ext a
  have := DFunLike.congr_fun h a
  exact e.injective (by simpa using this)

theorem copyCount_le_ex {T : Type*} (H : SimpleGraph W) (F : SimpleGraph T) (n : ℕ)
    (G : SimpleGraph V) (hV : Fintype.card V = n) (hG : F.Free G) : G.copyCount H ≤ ex n H F := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hV
  let i : G ≃g G.map e.toEmbedding := SimpleGraph.Iso.map e G
  refine (copyCount_iso_le H i).trans ?_
  unfold ex
  refine le_sup (f := fun G : SimpleGraph (Fin n) => G.copyCount H) ?_
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rintro ⟨f⟩
  exact hG ⟨i.symm.toCopy.comp f⟩

theorem free_K3_iff (G : SimpleGraph V) : K3.Free G ↔ G.CliqueFree 3 := by
  rw [SimpleGraph.Free, not_iff_comm, SimpleGraph.not_cliqueFree_iff_top_isContained]

theorem bip_free (a b : ℕ) : K3.Free (completeBipartiteGraph (Fin a) (Fin b)) := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (show K3.Adj 0 1 by simp)
  have h02 := f.toHom.map_adj (show K3.Adj 0 2 by simp)
  have h12 := f.toHom.map_adj (show K3.Adj 1 2 by simp)
  simp only [completeBipartiteGraph_adj] at h01 h02 h12
  generalize f.toHom 0 = x at *
  generalize f.toHom 1 = y at *
  generalize f.toHom 2 = z at *
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> simp_all

theorem bip_le_ex (H : SimpleGraph W) {a n : ℕ} (h : a ≤ n) : bip H a (n - a) ≤ ex n H K3 :=
  copyCount_le_ex H K3 n _ (by simp; omega) (bip_free _ _)

/-- Glue two embeddings. -/
def glue [DecidableEq W] (X : Finset W) {α β : Type*} (g : {x // x ∈ X} ↪ α) (g' : {x // x ∉ X} ↪ β) :
    W ↪ α ⊕ β where
  toFun w := if h : w ∈ X then .inl (g ⟨w, h⟩) else .inr (g' ⟨w, h⟩)
  inj' := by
    intro v w h
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · simpa using h
    · simpa using h

theorem glue_pos [DecidableEq W] {X : Finset W} {α β : Type*} (g : {x // x ∈ X} ↪ α) (g' : {x // x ∉ X} ↪ β)
    {w : W} (h : w ∈ X) : glue X g g' w = .inl (g ⟨w, h⟩) := dite_eq_left h

theorem glue_neg [DecidableEq W] {X : Finset W} {α β : Type*} (g : {x // x ∈ X} ↪ α) (g' : {x // x ∉ X} ↪ β)
    {w : W} (h : w ∉ X) : glue X g g' w = .inr (g' ⟨w, h⟩) := dite_eq_right h

theorem glue_inj [DecidableEq W] {X : Finset W} {α β : Type*} {g g' : ({x // x ∈ X} ↪ α) × ({x // x ∉ X} ↪ β)}
    (h : ∀ w, glue X g.1 g.2 w = glue X g'.1 g'.2 w) : g = g' := by
  refine Prod.ext (DFunLike.ext _ _ ?_) (DFunLike.ext _ _ ?_)
  · rintro ⟨w, hw⟩
    have := h w
    rw [glue_pos _ _ hw, glue_pos _ _ hw] at this
    exact Sum.inl_injective this
  · rintro ⟨w, hw⟩
    have := h w
    rw [glue_neg _ _ hw, glue_neg _ _ hw] at this
    exact Sum.inr_injective this

/-- `X` goes to the left part. -/
def placeL [DecidableEq W] {H : SimpleGraph W} {X : Finset W} (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X))
    {a b : ℕ} (g : ({x // x ∈ X} ↪ Fin a) × ({x // x ∉ X} ↪ Fin b)) :
    H.Copy (completeBipartiteGraph (Fin a) (Fin b)) :=
  ⟨⟨glue X g.1 g.2, by
    intro v w h
    have := hbip v w h
    by_cases h1 : v ∈ X
    · rw [glue_pos _ _ h1, glue_neg _ _ (this.1 h1)]; simp
    · have h2 : w ∈ X := by tauto
      rw [glue_neg _ _ h1, glue_pos _ _ h2]; simp⟩, (glue X g.1 g.2).injective⟩

/-- `X` goes to the right part. -/
def placeR [DecidableEq W] {H : SimpleGraph W} {X : Finset W} (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X))
    {a b : ℕ} (g : ({x // x ∈ X} ↪ Fin b) × ({x // x ∉ X} ↪ Fin a)) :
    H.Copy (completeBipartiteGraph (Fin a) (Fin b)) :=
  ⟨⟨fun w => (glue X g.1 g.2 w).swap, by
    intro v w h
    have := hbip v w h
    by_cases h1 : v ∈ X
    · rw [glue_pos _ _ h1, glue_neg _ _ (this.1 h1)]; simp
    · have h2 : w ∈ X := by tauto
      rw [glue_neg _ _ h1, glue_pos _ _ h2]; simp⟩,
    Sum.swap_leftInverse.injective.comp (glue X g.1 g.2).injective⟩

theorem placeL_apply [DecidableEq W] {H : SimpleGraph W} {X : Finset W}
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) {a b : ℕ}
    (g : ({x // x ∈ X} ↪ Fin a) × ({x // x ∉ X} ↪ Fin b)) (w : W) :
    placeL hbip g w = glue X g.1 g.2 w := rfl

theorem placeR_apply [DecidableEq W] {H : SimpleGraph W} {X : Finset W}
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) {a b : ℕ}
    (g : ({x // x ∈ X} ↪ Fin b) × ({x // x ∉ X} ↪ Fin a)) (w : W) :
    placeR hbip g w = (glue X g.1 g.2 w).swap := rfl

theorem place_ne [DecidableEq W] [Nonempty W] {H : SimpleGraph W} {X : Finset W}
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) {a b : ℕ}
    (g : ({x // x ∈ X} ↪ Fin a) × ({x // x ∉ X} ↪ Fin b))
    (g' : ({x // x ∈ X} ↪ Fin b) × ({x // x ∉ X} ↪ Fin a)) : placeL hbip g ≠ placeR hbip g' := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  have := DFunLike.congr_fun h w
  rw [placeL_apply, placeR_apply] at this
  by_cases hw : w ∈ X
  · rw [glue_pos _ _ hw, glue_pos _ _ hw] at this; cases this
  · rw [glue_neg _ _ hw, glue_neg _ _ hw] at this; cases this

theorem place_inj [DecidableEq W] [Nonempty W] {H : SimpleGraph W} {X : Finset W}
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) {a b : ℕ} :
    Function.Injective (Sum.elim (placeL hbip (a := a) (b := b)) (placeR hbip)) := by
  refine Function.Injective.sumElim ?_ ?_ (place_ne hbip)
  · intro g g' h
    refine glue_inj fun w => ?_
    rw [← placeL_apply hbip, ← placeL_apply hbip, h]
  · intro g g' h
    refine glue_inj fun w => Sum.swap_leftInverse.injective ?_
    rw [← placeR_apply hbip, ← placeR_apply hbip, h]

theorem lower [DecidableEq W] [Nonempty W] (H : SimpleGraph W) (X : Finset W)
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) (a b : ℕ) :
    a.descFactorial #X * b.descFactorial #Xᶜ + b.descFactorial #X * a.descFactorial #Xᶜ ≤
      bip H a b * Nat.card (H ≃g H) := by
  have : Finite (H.Copy (completeBipartiteGraph (Fin a) (Fin b))) :=
    Finite.of_injective (fun f => (f : W → Fin a ⊕ Fin b)) DFunLike.coe_injective
  have hX : Nat.card {x // x ∈ X} = #X := by simp
  have hX' : Nat.card {x // x ∉ X} = #Xᶜ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext; simp
  have hE : ∀ (P : W → Prop) (k : ℕ), Nat.card ({x // P x} ↪ Fin k) = k.descFactorial (Nat.card {x // P x}) := by
    classical
    intro P k
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Nat.card_eq_fintype_card]
  have hc := Nat.card_le_card_of_injective _ (place_inj (H := H) hbip (a := a) (b := b))
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, hE, hE, hE, hE, hX, hX'] at hc
  rwa [← labelled_natCard, labelled_eq] at hc

theorem tendsto_desc {u : ℕ → ℕ} {ζ : ℝ} (h : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 ζ)) (k : ℕ) :
    Tendsto (fun n : ℕ => ((u n).descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (ζ ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Tendsto (fun n : ℕ => ((u n - k : ℕ) : ℝ) / n) atTop (𝓝 ζ) := by
      have h0 : Tendsto (fun n : ℕ => (u n : ℝ) / n - (k : ℝ) / n) atTop (𝓝 ζ) := by
        simpa using h.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h (fun n => ?_) (fun n => ?_)
      · dsimp only
        rw [← sub_div]
        have : (u n : ℝ) ≤ ((u n - k : ℕ) : ℝ) + k := by exact_mod_cast (by omega : u n ≤ u n - k + k)
        gcongr; linarith
      · dsimp only
        gcongr; exact Nat.sub_le _ _
    rw [pow_succ']
    refine (h1.mul ih).congr fun n => ?_
    rw [Nat.descFactorial_succ, pow_succ']
    push_cast
    rw [div_mul_div_comm]

end TFD4
