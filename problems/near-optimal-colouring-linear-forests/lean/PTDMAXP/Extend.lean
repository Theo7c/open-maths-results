import PTDMAXP.Lines

/-! # Extending a colouring to `F i` (Hall's theorem) -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

theorem extend (hF : KF G r) {X L F Q : Finset V} {S : Finset (Finset V)} {col : V → ℕ}
    {q k h : ℕ} (hL : IsLine G L) (hSh : #S ≤ h) (hSl : ∀ T ∈ S, IsLine G T) (hFL : F ⊆ L)
    (hFX : ∀ y ∈ F, y ∉ X) (hLX : L ⊆ X ∪ F) (hFS : ∀ y ∈ F, ∀ T ∈ S, y ∉ T)
    (h3 : ∀ y ∈ F, ∀ u ∈ X, G.Adj y u → u ∈ L ∨ (∃ T ∈ S, u ∈ T) ∨ u ∈ Q)
    (hQ : ∀ u ∈ Q, col u < k) (hc1 : ∀ v ∈ X, col v < q)
    (hc2 : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → col u ≠ col v) (hLq : #L ≤ q)
    (ht : q < #L + k + h * r → ∀ p, ∃ good ⊆ F, k + 2 * (h * r) + 1 ≤ #good ∧
      ∀ y ∈ good, ∀ z ∈ Q, col z = p → ¬ G.Adj y z) :
    ∃ col' : V → ℕ, (∀ v ∈ X ∪ F, col' v < q) ∧
      (∀ u ∈ X ∪ F, ∀ v ∈ X ∪ F, G.Adj u v → col' u ≠ col' v) ∧ ∀ v ∈ X, col' v = col v := by
  let ok : V → Finset ℕ := fun y => (range q).filter fun a =>
    (∀ u ∈ L \ F, col u ≠ a) ∧ ∀ u ∈ X, u ∉ L → G.Adj y u → col u ≠ a
  let A := range q \ (L \ F).image col
  have cA : #F + q ≤ #A + #L := by
    have h1 := le_card_sdiff ((L \ F).image col) (range q)
    have h2 : #((L \ F).image col) ≤ #(L \ F) := card_image_le
    have h4 := card_sdiff_of_subset hFL
    have h5 := card_le_card hFL
    rw [card_range] at h1
    change _ ≤ #(range q \ (L \ F).image col) + _
    omega
  have c1 : ∀ y ∈ F, #A ≤ #(ok y) + (k + h * r) := by
    intro y hy
    have h1 : A ⊆ ok y ∪ (range k ∪ S.biUnion fun T => (T.filter (G.Adj y)).image col) := by
      intro a ha
      by_contra hno
      rw [mem_union, mem_union, not_or, not_or] at hno
      obtain ⟨n1, n2, n3⟩ := hno
      obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
      refine n1 (mem_filter.2 ⟨ha1, fun u hu e => ha2 (mem_image.2 ⟨u, hu, e⟩),
        fun u hu huL hyu e => ?_⟩)
      rcases h3 y hy u hu hyu with h' | ⟨T, hT, h'⟩ | h'
      · exact huL h'
      · exact n3 (mem_biUnion.2 ⟨T, hT, mem_image.2 ⟨u, mem_filter.2 ⟨h', hyu⟩, e⟩⟩)
      · exact n2 (mem_range.2 (e ▸ hQ u h'))
    have h2 := card_biUnion_le_card_mul S (fun T => (T.filter (G.Adj y)).image col) r fun T hT =>
      card_image_le.trans (F1 hF (hSl T hT) (hFS y hy T hT))
    have h4 := Nat.mul_le_mul_right r hSh
    have h5 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_union_le _ _) _))
    rw [card_range] at h5
    omega
  have hall : ∀ T ⊆ F, #T ≤ #(T.biUnion ok) := by
    intro T hT
    obtain rfl | ⟨y0, hy0⟩ := T.eq_empty_or_nonempty
    · simp
    have h1 := c1 y0 (hT hy0)
    have h2 : #(ok y0) ≤ #(T.biUnion ok) := card_le_card (subset_biUnion_of_mem ok hy0)
    have h4 := card_le_card hT
    by_cases hc : #T + (k + h * r) ≤ #A
    · omega
    have htt := ht (by omega)
    refine le_trans (by omega) (card_le_card (s := A) fun a ha => ?_)
    by_contra hno
    have hno' : ∀ y ∈ T, a ∉ ok y := fun y hy h' => hno (mem_biUnion.2 ⟨y, hy, h'⟩)
    obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
    obtain ⟨good, hgF, h11, hg⟩ := htt a
    have h5 : T ∩ good ⊆ S.biUnion fun T' => F.filter fun y =>
        ∃ u ∈ T', u ∈ X ∧ u ∉ L ∧ col u = a ∧ G.Adj y u := by
      intro y hy
      obtain ⟨y1, y2⟩ := mem_inter.1 hy
      have y3 := hgF y2
      have y4 := hg y y2
      by_contra hn
      refine hno' y y1 (mem_filter.2 ⟨ha1, fun u hu e => ha2 (mem_image.2 ⟨u, hu, e⟩),
        fun u hu huL hyu e => ?_⟩)
      rcases h3 y y3 u hu hyu with h' | ⟨T', hT', h'⟩ | h'
      · exact huL h'
      · exact hn (mem_biUnion.2 ⟨T', hT', mem_filter.2 ⟨y3, u, h', hu, huL, e, hyu⟩⟩)
      · exact y4 u h' e hyu
    have h6 := card_biUnion_le_card_mul S (fun T' => F.filter fun y =>
        ∃ u ∈ T', u ∈ X ∧ u ∉ L ∧ col u = a ∧ G.Adj y u) r fun T' hT' => by
      by_cases hu : ∃ u ∈ T', u ∈ X ∧ u ∉ L ∧ col u = a
      · obtain ⟨u, u1, u2, u3, u4⟩ := hu
        refine (card_le_card fun y hy => ?_).trans (F1 hF hL u3)
        obtain ⟨y1, u', v1, v2, v3, v4, v5⟩ := mem_filter.1 hy
        have : u = u' := by
          by_contra hne
          exact hc2 u u2 u' v2 ((hSl T' hT').1 _ u1 _ v1 hne) (u4.trans v4.symm)
        subst this
        exact mem_filter.2 ⟨hFL y1, v5.symm⟩
      · rw [filter_false_of_mem fun y _ ⟨u, a1, a2, a3, a4, _⟩ => hu ⟨u, a1, a2, a3, a4⟩]
        simp
    have h7 := card_le_card h5
    have h8 := Nat.mul_le_mul_right r hSh
    have h9 := card_union_add_card_inter T good
    have h10 := card_le_card (union_subset hT hgF : T ∪ good ⊆ F)
    omega
  obtain ⟨f, f1, f2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun y : {y // y ∈ F} => ok y.1)).1 fun T => by
      have h1 := hall (T.image Subtype.val) fun y hy => by
        obtain ⟨x, -, rfl⟩ := mem_image.1 hy; exact x.2
      rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at h1
      exact h1
  have f2' := fun y => mem_filter.1 (f2 y)
  have cross : ∀ y (hy : y ∈ F), ∀ u ∈ X, G.Adj y u → col u ≠ f ⟨y, hy⟩ := by
    intro y hy u hu hyu
    by_cases huL : u ∈ L
    · exact (f2' ⟨y, hy⟩).2.1 u (mem_sdiff.2 ⟨huL, fun h' => hFX u h' hu⟩)
    · exact (f2' ⟨y, hy⟩).2.2 u hu huL hyu
  refine ⟨fun v => if hv : v ∈ F then f ⟨v, hv⟩ else col v, fun v hv => ?_, fun u hu v hv huv => ?_,
    fun v hv => ?_⟩
  · by_cases hvF : v ∈ F
    · simp only [hvF, dite_true]; exact mem_range.1 (f2' ⟨v, hvF⟩).1
    · simp only [hvF, dite_false]
      exact hc1 v ((mem_union.1 hv).resolve_right hvF)
  · by_cases huF : u ∈ F <;> by_cases hvF : v ∈ F <;> simp only [huF, hvF, dite_true, dite_false]
    · intro e
      exact huv.ne (congrArg Subtype.val (f1 e))
    · exact (cross u huF v ((mem_union.1 hv).resolve_right hvF) huv).symm
    · exact cross v hvF u ((mem_union.1 hu).resolve_right huF) huv.symm
    · exact hc2 u ((mem_union.1 hu).resolve_right huF) v ((mem_union.1 hv).resolve_right hvF) huv
  · have : v ∉ F := fun h' => hFX v h' hv
    simp only [this, dite_false]

end PTDMAXP
