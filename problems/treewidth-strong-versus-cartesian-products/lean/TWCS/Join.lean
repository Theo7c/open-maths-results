import TWCS.Basic
import TWCS.Sep

/-! Lemma 4: balanced separations give a tree-decomposition. -/

open Finset

namespace TWCS

/-- Two graphs joined by one edge. -/
def joinG {ι κ : Type*} (T₁ : SimpleGraph ι) (T₂ : SimpleGraph κ) (a : ι) (b : κ) : SimpleGraph (ι ⊕ κ) where
  Adj
    | .inl x, .inl y => T₁.Adj x y
    | .inr x, .inr y => T₂.Adj x y
    | .inl x, .inr y => x = a ∧ y = b
    | .inr y, .inl x => x = a ∧ y = b
  symm := ⟨by rintro (x | x) (y | y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h.ne rfl⟩

section
variable {ι κ : Type*} (T₁ : SimpleGraph ι) (T₂ : SimpleGraph κ) (a : ι) (b : κ)

def jl : T₁ →g joinG T₁ T₂ a b := ⟨Sum.inl, fun h => h⟩
def jr : T₂ →g joinG T₁ T₂ a b := ⟨Sum.inr, fun h => h⟩

theorem join_adj : (joinG T₁ T₂ a b).Adj (.inl a) (.inr b) := ⟨rfl, rfl⟩

theorem join_isTree [Finite ι] [Finite κ] (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) :
    (joinG T₁ T₂ a b).IsTree := by
  classical
  have hc : (joinG T₁ T₂ a b).Connected := by
    have : Nonempty (ι ⊕ κ) := ⟨.inl a⟩
    have h : ∀ x, (joinG T₁ T₂ a b).Reachable x (.inl a) := by
      rintro (x | x)
      · exact (h₁.connected.preconnected x a).map (jl T₁ T₂ a b)
      · exact ((h₂.connected.preconnected x b).map (jr T₁ T₂ a b)).trans
          (join_adj T₁ T₂ a b).symm.reachable
    exact SimpleGraph.Connected.mk fun x y => (h x).trans (h y).symm
  rw [SimpleGraph.isTree_iff_connected_and_card] at h₁ h₂ ⊢
  refine ⟨hc, ?_⟩
  have h3 := hc.card_vert_le_card_edgeSet_add_one
  have h4 : Nat.card (joinG T₁ T₂ a b).edgeSet ≤ Nat.card T₁.edgeSet + Nat.card T₂.edgeSet + 1 := by
    have hs : (joinG T₁ T₂ a b).edgeSet ⊆
        (Sym2.map Sum.inl '' T₁.edgeSet ∪ Sym2.map Sum.inr '' T₂.edgeSet) ∪ {s(Sum.inl a, Sum.inr b)} := by
      intro e
      induction e with | _ x y
      rw [SimpleGraph.mem_edgeSet]
      rcases x with x | x <;> rcases y with y | y <;> intro h
      · exact Or.inl (Or.inl ⟨s(x, y), h, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := h; exact Or.inr rfl
      · obtain ⟨rfl, rfl⟩ := h; exact Or.inr Sym2.eq_swap
      · exact Or.inl (Or.inr ⟨s(x, y), h, rfl⟩)
    have h5 := Set.ncard_le_ncard hs (Set.toFinite _)
    have h6 := Set.ncard_union_le (Sym2.map Sum.inl '' T₁.edgeSet ∪ Sym2.map Sum.inr '' T₂.edgeSet)
      {s((Sum.inl a : ι ⊕ κ), Sum.inr b)}
    have h7 := Set.ncard_union_le (Sym2.map (Sum.inl : ι → ι ⊕ κ) '' T₁.edgeSet)
      (Sym2.map Sum.inr '' T₂.edgeSet)
    have h8 := Set.ncard_image_le (f := Sym2.map (Sum.inl : ι → ι ⊕ κ)) (Set.toFinite T₁.edgeSet)
    have h9 := Set.ncard_image_le (f := Sym2.map (Sum.inr : κ → ι ⊕ κ)) (Set.toFinite T₂.edgeSet)
    rw [Set.ncard_singleton] at h6
    simp only [Nat.card_coe_set_eq]
    omega
  rw [Nat.card_sum] at h3 ⊢
  omega

end

/-- A tree-decomposition of the subgraph of `Γ` induced on `U`, of width at most `k`, with `W` in a bag. -/
def TD {V : Type*} (Γ : SimpleGraph V) (U : Finset V) (k : ℕ) (W : Finset V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (bag : ι → Finset V), T.IsTree ∧ (∀ x, bag x ⊆ U) ∧
    (∀ x, #(bag x) ≤ k + 1) ∧ (∀ v ∈ U, (T.induce {x | v ∈ bag x}).Connected) ∧
    (∀ u ∈ U, ∀ v ∈ U, Γ.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x) ∧ ∃ x, W ⊆ bag x

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}

omit [DecidableEq V] in
theorem TD.single (U : Finset V) (k : ℕ) (h : #U ≤ k + 1) : TD Γ U k U := by
  refine ⟨Unit, inferInstance, ⊥, fun _ => U, SimpleGraph.IsTree.of_subsingleton, fun _ => subset_rfl,
    fun _ => h, fun v hv => ?_, fun u hu v hv _ => ⟨(), hu, hv⟩, (), subset_rfl⟩
  have : Nonempty {x : Unit | v ∈ U} := ⟨⟨(), hv⟩⟩
  exact SimpleGraph.Connected.mk fun a b => by rw [Subsingleton.elim a b]

theorem TD.join {U₁ U₂ W₁ W₂ : Finset V} {k : ℕ} (h₁ : TD Γ U₁ k W₁) (h₂ : TD Γ U₂ k W₂)
    (hW₁ : U₁ ∩ U₂ ⊆ W₁) (hW₂ : U₁ ∩ U₂ ⊆ W₂)
    (hno : ∀ u ∈ U₁, ∀ v ∈ U₂, Γ.Adj u v → u ∈ U₂ ∨ v ∈ U₁) : TD Γ (U₁ ∪ U₂) k W₂ := by
  obtain ⟨ι, _, T₁, b₁, t₁, s₁, c₁, n₁, e₁, a, ha⟩ := h₁
  obtain ⟨κ, _, T₂, b₂, t₂, s₂, c₂, n₂, e₂, b, hb⟩ := h₂
  refine ⟨ι ⊕ κ, inferInstance, joinG T₁ T₂ a b, Sum.elim b₁ b₂, join_isTree T₁ T₂ a b t₁ t₂, ?_, ?_, ?_, ?_,
    .inr b, hb⟩
  · rintro (x | x)
    · exact (s₁ x).trans subset_union_left
    · exact (s₂ x).trans subset_union_right
  · rintro (x | x)
    · exact c₁ x
    · exact c₂ x
  · intro v hv
    have hs : {x | v ∈ Sum.elim b₁ b₂ x} =
        (jl T₁ T₂ a b '' {x | v ∈ b₁ x}) ∪ (jr T₁ T₂ a b '' {x | v ∈ b₂ x}) := by
      ext x
      constructor
      · rcases x with x | x <;> intro h
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr ⟨x, h, rfl⟩
      · rintro (⟨y, h, rfl⟩ | ⟨y, h, rfl⟩) <;> exact h
    rw [hs]
    by_cases h1 : v ∈ U₁ <;> by_cases h2 : v ∈ U₂
    · have q1 := conn_map (jl T₁ T₂ a b) _ (n₁ v h1)
      have q2 := conn_map (jr T₁ T₂ a b) _ (n₂ v h2)
      have va : v ∈ b₁ a := ha (hW₁ (mem_inter.2 ⟨h1, h2⟩))
      have vb : v ∈ b₂ b := hb (hW₂ (mem_inter.2 ⟨h1, h2⟩))
      have q3 := SimpleGraph.induce_pair_connected_of_adj (join_adj T₁ T₂ a b)
      have q4 := SimpleGraph.induce_union_connected q1.preconnected q3.preconnected
        ⟨.inl a, ⟨a, va, rfl⟩, by simp⟩
      have q5 := SimpleGraph.induce_union_connected q4.preconnected q2.preconnected
        ⟨.inr b, by simp, ⟨b, vb, rfl⟩⟩
      have q6 : (jl T₁ T₂ a b '' {x | v ∈ b₁ x}) ∪ (jr T₁ T₂ a b '' {x | v ∈ b₂ x}) =
          (jl T₁ T₂ a b '' {x | v ∈ b₁ x} ∪ {Sum.inl a, Sum.inr b}) ∪ jr T₁ T₂ a b '' {x | v ∈ b₂ x} := by
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · tauto
        · rintro ((h | h | h) | h)
          · exact Or.inl h
          · exact Or.inl ⟨a, va, h.symm⟩
          · exact Or.inr ⟨b, vb, h.symm⟩
          · exact Or.inr h
      rw [q6]
      exact q5
    · have : {x | v ∈ b₂ x} = ∅ := by ext x; simpa using fun h => h2 (s₂ x h)
      rw [this, Set.image_empty, Set.union_empty]
      exact conn_map _ _ (n₁ v h1)
    · have : {x | v ∈ b₁ x} = ∅ := by ext x; simpa using fun h => h1 (s₁ x h)
      rw [this, Set.image_empty, Set.empty_union]
      exact conn_map _ _ (n₂ v h2)
    · exact ((mem_union.1 hv).elim h1 h2).elim
  · have key : ∀ u v, Γ.Adj u v → u ∈ U₁ → v ∈ U₂ →
        ∃ x, u ∈ Sum.elim b₁ b₂ x ∧ v ∈ Sum.elim b₁ b₂ x := by
      intro u v h hu hv
      rcases hno u hu v hv h with h' | h'
      · obtain ⟨x, hx⟩ := e₂ u h' v hv h; exact ⟨.inr x, hx⟩
      · obtain ⟨x, hx⟩ := e₁ u hu v h' h; exact ⟨.inl x, hx⟩
    intro u hu v hv h
    rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
    · obtain ⟨x, hx⟩ := e₁ u hu v hv h; exact ⟨.inl x, hx⟩
    · exact key u v h hu hv
    · obtain ⟨x, hx⟩ := key v u h.symm hv hu; exact ⟨x, hx.2, hx.1⟩
    · obtain ⟨x, hx⟩ := e₂ u hu v hv h; exact ⟨.inr x, hx⟩

omit [DecidableEq V] in
theorem TD.mono {U W W' : Finset V} {k : ℕ} (h : TD Γ U k W) (hW : W' ⊆ W) : TD Γ U k W' := by
  obtain ⟨ι, i, T, b, h1, h2, h3, h4, h5, x, hx⟩ := h
  exact ⟨ι, i, T, b, h1, h2, h3, h4, h5, x, hW.trans hx⟩

/-- Every `W` has a separation of order at most `k` that splits it at worst `2/3 : 1/3`. -/
def Balanced (Γ : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ W : Finset V, ∃ A S B, IsSep Γ A S B ∧ #S ≤ k ∧ 3 * #(W ∩ A) ≤ 2 * #W ∧ 3 * #(W ∩ B) ≤ 2 * #W

/-- Lemma 4. -/
theorem td_of_balanced {k : ℕ} (H : Balanced Γ k) :
    ∀ (n : ℕ) (U W : Finset V), #U ≤ n → W ⊆ U → #W ≤ 3 * k + 1 → TD Γ U (4 * k) W := by
  intro n
  induction n with
  | zero =>
    intro U W hU hW _
    exact (TD.single U _ (by omega)).mono hW
  | succ n ih =>
    intro U W₀ hU hW₀ hc₀
    by_cases hs : #U ≤ 4 * k + 1
    · exact (TD.single U _ hs).mono hW₀
    obtain ⟨W, hWW, hW, hc⟩ := exists_subsuperset_card_eq hW₀ hc₀ (by omega)
    refine TD.mono ?_ hWW
    obtain ⟨A, S, B, h, hS, hA, hB⟩ := H W
    have hsum : #W ≤ #(W ∩ A) + #(W ∩ S) + #(W ∩ B) := by
      have : W ⊆ (W ∩ A) ∪ (W ∩ S) ∪ (W ∩ B) := by
        intro v hv
        simp only [mem_union, mem_inter]
        rcases h.cover v with h | h | h <;> tauto
      have h1 := card_le_card this
      have h2 := card_union_le ((W ∩ A) ∪ (W ∩ S)) (W ∩ B)
      have h3 := card_union_le (W ∩ A) (W ∩ S)
      omega
    have hWS : #(W ∩ S) ≤ #S := card_le_card inter_subset_right
    have hUS : #(U ∩ S) ≤ #S := card_le_card inter_subset_right
    have side : ∀ A' B' : Finset V, (∀ v ∈ B', v ∉ A') → (∀ v ∈ B', v ∉ S) → 1 ≤ #(W ∩ B') →
        3 * #(W ∩ A') ≤ 2 * #W → TD Γ ((U ∩ A') ∪ (U ∩ S)) (4 * k) ((W ∩ A') ∪ (U ∩ S)) := by
      intro A' B' h1 h2 h3 h4
      obtain ⟨z, hz⟩ := card_pos.1 h3
      rw [mem_inter] at hz
      apply ih
      · have : (U ∩ A') ∪ (U ∩ S) ⊂ U := by
          refine (ssubset_iff_of_subset (union_subset inter_subset_left inter_subset_left)).2
            ⟨z, hW hz.1, ?_⟩
          simp only [mem_union, mem_inter]
          have := h1 z hz.2; have := h2 z hz.2; tauto
        have := card_lt_card this
        omega
      · exact union_subset_union (inter_subset_inter_right hW) subset_rfl
      · have := card_union_le (W ∩ A') (U ∩ S)
        omega
    have tA := side A B (fun v hv ha => h.dAB v ha hv) (fun v hv hs => h.dSB v hs hv) (by omega) hA
    have tB := side B A (fun v hv hb => h.dAB v hv hb) (fun v hv => h.dAS v hv) (by omega) hB
    have tM : TD Γ (W ∪ (U ∩ S)) (4 * k) (W ∪ (U ∩ S)) := TD.single _ _ (by
      have := card_union_le W (U ∩ S); omega)
    have hA' := h.dAB
    have hB' := h.dAS
    have hS' := h.dSB
    have t1 := tA.join tM (by
        intro v; simp only [mem_union, mem_inter]; have := hA' v; have := hB' v; tauto) (by
        intro v; simp only [mem_union, mem_inter]; tauto) (by
        intro u hu v hv huv
        simp only [mem_union, mem_inter] at hu hv ⊢
        have hv' : v ∈ U := by rcases hv with hv | hv; exacts [hW hv, hv.1]
        rcases hu with hu | hu
        · rcases h.cover v with q | q | q
          · exact Or.inr (Or.inl ⟨hv', q⟩)
          · exact Or.inr (Or.inr ⟨hv', q⟩)
          · exact (h.no u hu.2 v q huv).elim
        · exact Or.inl (Or.inr hu))
    have t2 := tB.join t1 (by
        intro v; simp only [mem_union, mem_inter]
        have := hA' v; have := hB' v; have := hS' v; tauto) (by
        intro v; simp only [mem_union, mem_inter]
        have := hA' v; have := hB' v; have := hS' v; tauto) (by
        intro u hu v hv huv
        simp only [mem_union, mem_inter] at hu hv ⊢
        have hv' : v ∈ U := by
          rcases hv with (hv | hv) | (hv | hv)
          exacts [hv.1, hv.1, hW hv, hv.1]
        rcases hu with hu | hu
        · rcases h.cover v with q | q | q
          · exact (h.no v q u hu.2 huv.symm).elim
          · exact Or.inr (Or.inr ⟨hv', q⟩)
          · exact Or.inr (Or.inl ⟨hv', q⟩)
        · exact Or.inl (Or.inl (Or.inr hu)))
    have eU : (U ∩ B ∪ U ∩ S) ∪ ((U ∩ A ∪ U ∩ S) ∪ (W ∪ U ∩ S)) = U := by
      ext v
      simp only [mem_union, mem_inter]
      have := h.cover v; have := @hW v; tauto
    rw [eU] at t2
    exact t2.mono subset_union_left

theorem treewidth_le_of_balanced [Fintype V] {k : ℕ} (H : Balanced Γ k) :
    treewidth Γ ≤ (4 * k : ℕ) := by
  obtain ⟨ι, _, T, bag, h1, -, h3, h4, h5, -⟩ := td_of_balanced H _ univ ∅ le_rfl (by simp) (by simp)
  exact treewidth_le h1 ⟨bag, fun v => h4 v (mem_univ v), fun u v h => h5 u (mem_univ u) v (mem_univ v) h⟩ _ h3

end TWCS
