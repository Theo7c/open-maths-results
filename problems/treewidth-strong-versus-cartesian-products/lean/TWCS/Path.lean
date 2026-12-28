import TWCS.Basic
import TWCS.Sep

/-!
# Theorem 2: pathwidth

Kinnersley's theorem is not cited: `chain_of_decomp` gets the separations, of order at most `pw`, directly
from a path-decomposition, by ordering the vertices by the first bag that contains them.
-/

open Finset

namespace TWCS

theorem path_conv {n : ℕ} {s : Set (Fin (n + 1))}
    (hs : ((SimpleGraph.pathGraph (n + 1)).induce s).Connected) {i j k : Fin (n + 1)} (hi : i ∈ s)
    (hk : k ∈ s) (h1 : i ≤ j) (h2 : j ≤ k) : j ∈ s := by
  by_contra hj
  have h3 : i < j := lt_of_le_of_ne h1 (fun e => hj (e ▸ hi))
  obtain ⟨p⟩ := hs.preconnected ⟨i, hi⟩ ⟨k, hk⟩
  obtain ⟨d, -, h4, h5⟩ := p.exists_boundary_dart {x | x.1 < j} h3 (not_lt.2 h2)
  have h6 : d.fst.1 < j := h4
  have h7 : ¬ d.snd.1 < j := h5
  have h8 : d.snd.1 ≠ j := fun e => hj (e ▸ d.snd.2)
  have h9 : (SimpleGraph.pathGraph (n + 1)).Adj d.fst.1 d.snd.1 := d.adj
  rw [SimpleGraph.pathGraph_adj] at h9
  have h8' : d.snd.1.val ≠ j.val := fun e => h8 (Fin.ext e)
  rw [Fin.lt_def] at h6 h7
  omega

theorem path_conn {n : ℕ} {s : Set (Fin (n + 1))} (hne : s.Nonempty)
    (hc : ∀ i j k : Fin (n + 1), i ∈ s → k ∈ s → i ≤ j → j ≤ k → j ∈ s) :
    ((SimpleGraph.pathGraph (n + 1)).induce s).Connected := by
  have key : ∀ (d : ℕ) (a b : Fin (n + 1)) (ha : a ∈ s) (hb : b ∈ s), a.val + d = b.val →
      ((SimpleGraph.pathGraph (n + 1)).induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb h
      obtain rfl : a = b := Fin.ext (by simpa using h)
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro a b ha hb h
      have hb' : (⟨a.val + d, by omega⟩ : Fin (n + 1)) ∈ s :=
        hc a _ b ha hb (Fin.le_def.2 (by simp)) (Fin.le_def.2 (by simp only; omega))
      refine (ih a _ ha hb' rfl).trans (SimpleGraph.Adj.reachable ?_)
      change (SimpleGraph.pathGraph (n + 1)).Adj (⟨a.val + d, by omega⟩ : Fin (n + 1)) b
      rw [SimpleGraph.pathGraph_adj]
      left
      change a.val + d + 1 = b.val
      omega
  have : Nonempty s := hne.to_subtype
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rcases le_total a b with h | h
  · exact key (b.val - a.val) a b ha hb (by rw [Fin.le_def] at h; omega)
  · exact (key (a.val - b.val) b a hb ha (by rw [Fin.le_def] at h; omega)).symm

/-- A monotone chain of separations of order at most `t`, moving at most one vertex per step. -/
structure Chain {U : Type*} (Γ : SimpleGraph U) (t m : ℕ) (A S B : ℕ → Finset U) : Prop where
  sep : ∀ c, IsSep Γ (A c) (S c) (B c)
  card : ∀ c, #(S c) ≤ t
  mono : ∀ c, A c ⊆ A (c + 1)
  anti : ∀ c, B (c + 1) ⊆ B c
  one : ∀ c, ∀ u ∈ A (c + 1), ∀ v ∈ A (c + 1), u ∈ B c → v ∈ B c → u = v
  start : A 0 = ∅
  stop : B (m + 1) = ∅

theorem chain_of_decomp {U : Type*} [Fintype U] {Γ : SimpleGraph U} {n : ℕ}
    (D : Decomp Γ (SimpleGraph.pathGraph (n + 1))) (t : ℕ) (ht : ∀ x, #(D.bag x) ≤ t + 1) :
    ∃ m A S B, Chain Γ t m A S B := by
  classical
  have hl : ∀ v, ∃ i, v ∈ D.bag i ∧ ∀ j, v ∈ D.bag j → i ≤ j := by
    intro v
    obtain ⟨x, hx⟩ := (D.conn v).nonempty
    obtain ⟨i, hi, h⟩ := exists_min_image (univ.filter fun i => v ∈ D.bag i) id ⟨x, by simpa using hx⟩
    exact ⟨i, by simpa using hi, fun j hj => h j (by simpa using hj)⟩
  choose l hl hlmin using hl
  let e := Fintype.equivFin U
  let r : U → ℕ := fun v => (l v).val * Fintype.card U + (e v).val
  have hr1 : ∀ u v, l u < l v → r u < r v := by
    intro u v h
    have h1 := (e u).2
    have h2 : ((l u).val + 1) * Fintype.card U ≤ (l v).val * Fintype.card U :=
      Nat.mul_le_mul_right _ (Fin.lt_def.1 h)
    simp only [r]
    rw [add_mul, one_mul] at h2
    omega
  have hr : ∀ u v, r u = r v → u = v := by
    intro u v h
    have h1 : l u = l v := by
      rcases lt_trichotomy (l u) (l v) with h' | h' | h'
      · exact absurd h (hr1 _ _ h').ne
      · exact h'
      · exact absurd h (hr1 _ _ h').ne'
    simp only [r, h1] at h
    exact e.injective (Fin.ext (by omega))
  let S : ℕ → Finset U := fun c => univ.filter fun v => r v < c ∧ ∃ w, c ≤ r w ∧ Γ.Adj v w
  let A : ℕ → Finset U := fun c => univ.filter fun v => r v < c ∧ ¬ ∃ w, c ≤ r w ∧ Γ.Adj v w
  let B : ℕ → Finset U := fun c => univ.filter fun v => c ≤ r v
  refine ⟨univ.sup r, A, S, B, ⟨fun c => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    simp only [A, S, B, mem_filter, mem_univ, true_and]
    by_cases h : r v < c
    · by_cases h2 : ∃ w, c ≤ r w ∧ Γ.Adj v w
      · exact Or.inr (Or.inl ⟨h, h2⟩)
      · exact Or.inl ⟨h, h2⟩
    · exact Or.inr (Or.inr (not_lt.1 h))
  · intro v; simp only [A, S, mem_filter, mem_univ, true_and]; exact fun h1 h2 => h1.2 h2.2
  · intro v; simp only [A, B, mem_filter, mem_univ, true_and]; exact fun h => not_le.2 h.1
  · intro v; simp only [S, B, mem_filter, mem_univ, true_and]; exact fun h => not_le.2 h.1
  · intro a ha b hb hab
    simp only [A, B, mem_filter, mem_univ, true_and] at ha hb
    exact ha.2 ⟨b, hb, hab⟩
  · intro c
    by_cases hB : (B c).Nonempty
    · obtain ⟨w0, hw0, hmin⟩ := exists_min_image (B c) r hB
      simp only [B, mem_filter, mem_univ, true_and] at hw0 hmin
      have hsub : insert w0 (S c) ⊆ D.bag (l w0) := by
        intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact hl u
        · simp only [S, mem_filter, mem_univ, true_and] at hu
          obtain ⟨huc, w, hw, huw⟩ := hu
          obtain ⟨j, hj1, hj2⟩ := D.edge u w huw
          have h1 : l w0 ≤ l w := not_lt.1 fun h => absurd (hr1 _ _ h) (not_lt.2 (hmin w hw))
          have h2 : l u ≤ l w0 := not_lt.1 fun h => by have := hr1 _ _ h; omega
          exact path_conv (D.conn u) (hl u) hj1 h2 (h1.trans (hlmin w j hj2))
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (by
        simp only [S, mem_filter, mem_univ, true_and]; exact fun h => absurd h.1 (not_lt.2 hw0))] at h1
      have := ht (l w0)
      omega
    · have : S c = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        simp only [S, mem_filter, mem_univ, true_and] at hv
        obtain ⟨-, w, hw, -⟩ := hv
        exact hB ⟨w, by simpa [B] using hw⟩
      simp [this]
  · intro c v
    simp only [A, mem_filter, mem_univ, true_and]
    rintro ⟨h1, h2⟩
    exact ⟨by omega, fun ⟨w, hw, hvw⟩ => h2 ⟨w, by omega, hvw⟩⟩
  · intro c v
    simp only [B, mem_filter, mem_univ, true_and]
    omega
  · intro c u hu v hv hu' hv'
    simp only [A, B, mem_filter, mem_univ, true_and] at hu hv hu' hv'
    exact hr u v (by omega)
  · simp [A]
  · rw [eq_empty_iff_forall_notMem]
    intro v hv
    simp only [B, mem_filter, mem_univ, true_and] at hv
    have := le_sup (f := r) (mem_univ v)
    omega

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pathwidth_le_of_chain {t m : ℕ} {A S B : ℕ → Finset (V × W)} (h : Chain (G □ H) t m A S B) :
    pathwidth (G ⊠ H) ≤ (4 * t : ℕ) := by
  classical
  let N : ℕ → Finset (V × W) → Finset (V × W) := fun c Y => Y.biUnion (nb (G ⊠ H) (B c))
  have mN : ∀ c Y b, b ∈ N c Y ↔ ∃ a ∈ Y, b ∈ B c ∧ (G ⊠ H).Adj a b := by
    intro c Y b; simp only [N, mem_biUnion, mem_nb]
  -- a minimiser of `|N(Y)| - |Y|`, of maximum size
  have hX : ∀ c, ∃ X, X ⊆ A c ∧ (∀ Y ⊆ A c, #(N c X) + #Y ≤ #(N c Y) + #X) ∧
      ∀ Z ⊆ A c, (∀ Y ⊆ A c, #(N c Z) + #Y ≤ #(N c Y) + #Z) → #Z ≤ #X := by
    intro c
    obtain ⟨X0, h0, h1⟩ := exists_min_image (A c).powerset (fun Y => (#(N c Y) : ℤ) - #Y) ⟨∅, by simp⟩
    obtain ⟨X, hX, hmax⟩ := exists_max_image
      ((A c).powerset.filter fun X => ∀ Y ⊆ A c, #(N c X) + #Y ≤ #(N c Y) + #X) card
      ⟨X0, mem_filter.2 ⟨h0, fun Y hY => by have := h1 Y (mem_powerset.2 hY); omega⟩⟩
    rw [mem_filter, mem_powerset] at hX
    exact ⟨X, hX.1, hX.2, fun Z hZ hZ' => hmax Z (mem_filter.2 ⟨mem_powerset.2 hZ, hZ'⟩)⟩
  choose X hXA hXmin hXmax using hX
  let Q : ℕ → Finset (V × W) := fun c => B c \ N c (X c)
  have hXmono1 : ∀ c, X c ⊆ X (c + 1) := by
    intro c
    have a1 := card_sdiff_add_card (N (c + 1) (X c)) (N (c + 1) (X (c + 1)))
    have a2 := card_sdiff_add_card (X c) (X (c + 1))
    have e1 : N (c + 1) (X c ∪ X (c + 1)) = N (c + 1) (X c) ∪ N (c + 1) (X (c + 1)) := by
      simp only [N]; exact union_biUnion
    have a3 : #(N (c + 1) (X c) \ N (c + 1) (X (c + 1))) ≤ #(N c (X c) \ N c (X c ∩ X (c + 1))) := by
      apply card_le_card
      intro b hb
      rw [mem_sdiff, mN, mN] at hb ⊢
      obtain ⟨⟨a, ha, hbB, hab⟩, h2⟩ := hb
      refine ⟨⟨a, ha, h.anti c hbB, hab⟩, ?_⟩
      rintro ⟨a', ha', -, hab'⟩
      exact h2 ⟨a', (mem_inter.1 ha').2, hbB, hab'⟩
    have a4 : #(N c (X c) \ N c (X c ∩ X (c + 1))) + #(N c (X c ∩ X (c + 1))) = #(N c (X c)) :=
      card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
    have a5 := hXmin c (X c ∩ X (c + 1)) (inter_subset_left.trans (hXA c))
    have a6 := card_sdiff_add_card_inter (X c) (X (c + 1))
    have a7 := hXmax (c + 1) (X c ∪ X (c + 1))
      (union_subset ((hXA c).trans (h.mono c)) (hXA (c + 1))) (fun Y hY => by
        have := hXmin (c + 1) Y hY
        rw [e1]
        omega)
    have a8 : X (c + 1) = X c ∪ X (c + 1) := eq_of_subset_of_card_le subset_union_right a7
    rw [a8]; exact subset_union_left
  have hQanti1 : ∀ c, Q (c + 1) ⊆ Q c := by
    intro c b hb
    simp only [Q, mem_sdiff, mN] at hb ⊢
    exact ⟨h.anti c hb.1, fun ⟨a, ha, _, hab⟩ => hb.2 ⟨a, hXmono1 c ha, hb.1, hab⟩⟩
  have hXmono : Monotone X := monotone_nat_of_le_succ hXmono1
  have hQanti : Antitone Q := antitone_nat_of_succ_le hQanti1
  have hXQ : ∀ c v, v ∈ X c → v ∉ Q c := fun c v h1 h2 =>
    (h.sep c).dAB v (hXA c h1) (mem_sdiff.1 h2).1
  have hno : ∀ c, ∀ u ∈ X c, ∀ v ∈ Q c, ¬ (G ⊠ H).Adj u v := by
    intro c u hu v hv huv
    simp only [Q, mem_sdiff, mN] at hv
    exact hv.2 ⟨u, hu, hv.1, huv⟩
  have hX0 : X 0 = ∅ := by
    have := hXA 0; rw [h.start] at this; exact subset_empty.1 this
  have hQm : Q (m + 1) = ∅ := by simp [Q, h.stop]
  have hrest : ∀ c, #(univ \ (X c ∪ Q c)) ≤ 2 * t := by
    intro c
    have h1 := cover_le (h.sep c) (X c) (hXA c) (hXmin c)
    have h2 : univ \ (X c ∪ Q c) ⊆ S c ∪ ((A c \ X c) ∪ N c (X c)) := by
      intro v
      simp only [Q, mem_sdiff, mem_univ, true_and, mem_union]
      have := (h.sep c).cover v
      tauto
    have h3 := card_le_card h2
    have h4 := card_union_le (S c) ((A c \ X c) ∪ N c (X c))
    have h5 := card_union_le (A c \ X c) (N c (X c))
    have h6 := h.card c
    have h7 : #(N c (X c)) = #((X c).biUnion (nb (G ⊠ H) (B c))) := rfl
    omega
  -- the new bags
  let bag : Fin (m + 1) → Finset (V × W) := fun i => univ \ (X i.val ∪ Q (i.val + 1))
  have mbag : ∀ i v, v ∈ bag i ↔ v ∉ X i.val ∧ v ∉ Q (i.val + 1) := by
    intro i v; simp [bag]
  -- the last bag of each vertex
  have hne : ∀ v, ∃ i : Fin (m + 1), v ∈ bag i ∧ (i.val = m ∨ v ∈ X (i.val + 1)) := by
    intro v
    obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter fun i : Fin (m + 1) => v ∉ X i.val) id
      ⟨0, by simp [hX0]⟩
    simp only [mem_filter, mem_univ, true_and, id] at hi hmax
    have hlast : i.val = m ∨ v ∈ X (i.val + 1) := by
      by_contra hc
      push Not at hc
      have := hmax ⟨i.val + 1, by omega⟩ hc.2
      rw [Fin.le_def] at this
      simp at this
    refine ⟨i, (mbag i v).2 ⟨hi, ?_⟩, hlast⟩
    rcases hlast with h1 | h1
    · rw [h1, hQm]; simp
    · exact hXQ _ v h1
  let D : Decomp (G ⊠ H) (SimpleGraph.pathGraph (m + 1)) := by
    refine ⟨bag, fun v => path_conn ?_ ?_, ?_⟩
    · obtain ⟨i, hi, -⟩ := hne v; exact ⟨i, hi⟩
    · intro i j k hi hk hij hjk
      have hi := (mbag i v).1 hi
      have hk := (mbag k v).1 hk
      refine (mbag j v).2 ⟨fun hj => hk.1 (hXmono (Fin.le_def.1 hjk) hj), fun hj => hi.2 (hQanti ?_ hj)⟩
      exact Nat.succ_le_succ (Fin.le_def.1 hij)
    · have key : ∀ u v, (G ⊠ H).Adj u v → ∀ i j, u ∈ bag i → (i.val = m ∨ u ∈ X (i.val + 1)) →
          v ∈ bag j → i ≤ j → v ∈ bag i := by
        intro u v huv i j hi hi' hj hij
        have hj := (mbag j v).1 hj
        refine (mbag i v).2 ⟨fun h' => hj.1 (hXmono (Fin.le_def.1 hij) h'), fun h' => ?_⟩
        rcases hi' with h1 | h1
        · rw [h1, hQm] at h'; simp at h'
        · exact hno _ u h1 v h' huv
      intro u v huv
      obtain ⟨i, hi, hi'⟩ := hne u
      obtain ⟨j, hj, hj'⟩ := hne v
      rcases le_total i j with hij | hij
      · exact ⟨i, hi, key u v huv i j hi hi' hj hij⟩
      · exact ⟨j, key v u huv.symm j i hj hj' hi hij, hj⟩
  refine pathwidth_le D _ fun i => ?_
  change #(bag i) ≤ 4 * t + 1
  have hsub : bag i ⊆ (univ \ (X i.val ∪ Q i.val)) ∪ ((univ \ (X (i.val + 1) ∪ Q (i.val + 1))) ∪
      (B i.val ∩ A (i.val + 1))) := by
    intro v hv
    have hv := (mbag i v).1 hv
    by_cases h1 : v ∈ Q i.val
    · by_cases h2 : v ∈ X (i.val + 1)
      · exact mem_union_right _ (mem_union_right _ (mem_inter.2 ⟨(mem_sdiff.1 h1).1, hXA _ h2⟩))
      · refine mem_union_right _ (mem_union_left _ ?_)
        simp only [mem_sdiff, mem_univ, true_and, mem_union]; tauto
    · refine mem_union_left _ ?_
      simp only [mem_sdiff, mem_univ, true_and, mem_union]; tauto
  have h1 : #(B i.val ∩ A (i.val + 1)) ≤ 1 := card_le_one.2 fun u hu v hv => by
    rw [mem_inter] at hu hv
    exact h.one _ u hu.2 v hv.2 hu.1 hv.1
  have h2 := card_le_card hsub
  have h3 := card_union_le (univ \ (X i.val ∪ Q i.val)) ((univ \ (X (i.val + 1) ∪ Q (i.val + 1))) ∪
      (B i.val ∩ A (i.val + 1)))
  have h4 := card_union_le (univ \ (X (i.val + 1) ∪ Q (i.val + 1))) (B i.val ∩ A (i.val + 1))
  have h5 := hrest i.val
  have h6 := hrest (i.val + 1)
  omega

end TWCS
