import Mathlib

/-! Hall's theorem in deficiency form, and Koenig's theorem (derived from Mathlib's Hall theorem). -/

open Finset

namespace TWCS

/-- If every `s` satisfies `|s| ≤ |N(s)| + d`, some matching misses at most `d` vertices. -/
theorem hall_deficiency {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    [Nonempty β] (t : ι → Finset β) (d : ℕ)
    (h : ∀ s : Finset ι, #s ≤ #(s.biUnion t) + d) :
    ∃ (M : Finset ι) (f : ι → β), Set.InjOn f M ∧ (∀ i ∈ M, f i ∈ t i) ∧ Fintype.card ι ≤ #M + d := by
  classical
  let t' : ι → Finset (β ⊕ Fin d) := fun i => (t i).disjSum univ
  have h' : ∀ s : Finset ι, #s ≤ #(s.biUnion t') := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have : (s.biUnion t).disjSum (univ : Finset (Fin d)) ⊆ s.biUnion t' := by
        intro x hx
        rcases x with x | x
        · simp only [inl_mem_disjSum, mem_biUnion] at hx ⊢
          obtain ⟨i, hi, hx⟩ := hx
          exact ⟨i, hi, by simpa [t'] using hx⟩
        · simp only [mem_biUnion]
          exact ⟨a, ha, by simp [t']⟩
      have h2 := card_le_card this
      rw [card_disjSum] at h2
      have := h s
      simp only [card_univ, Fintype.card_fin] at h2
      omega
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t').1 h'
  · obtain ⟨b0⟩ := ‹Nonempty β›
    let M : Finset ι := univ.filter fun i => (g i).isLeft
    have hM : ∀ i ∈ M, g i = Sum.inl ((g i).elim id fun _ => b0) := by
      intro i hi
      simp only [M, mem_filter] at hi
      rcases hgi : g i with x | x
      · rfl
      · simp [hgi] at hi
    refine ⟨M, fun i => (g i).elim id fun _ => b0, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      apply hg
      rw [hM i hi, hM j hj]
      exact congrArg Sum.inl hij
    · intro i hi
      have := hgt i
      rw [hM i hi] at this
      simpa [t'] using this
    · have h1 : #(Mᶜ) ≤ d := by
        have : (Mᶜ).image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
          intro x hx
          simp only [mem_image, mem_compl, M, mem_filter, mem_univ, true_and] at hx ⊢
          obtain ⟨i, hi, rfl⟩ := hx
          rcases hgi : g i with x | x
          · simp [hgi] at hi
          · exact ⟨x, rfl⟩
        have h2 := card_le_card this
        rw [card_image_of_injective _ hg] at h2
        exact h2.trans (card_image_le.trans (by simp))
      have := card_add_card_compl M
      omega

/-- Koenig's theorem in the form used here: if every matching from `A` along `t` has at most `n` edges and
`X ⊆ A` minimises `|N(X)| - |X|`, then `(A \ X) ∪ N(X)`, a vertex cover, has size at most `n`. -/
theorem konig {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β] [Nonempty β] (A : Finset V)
    (t : V → Finset β) (n : ℕ)
    (hn : ∀ (M : Finset V) (f : V → β), M ⊆ A → Set.InjOn f M → (∀ i ∈ M, f i ∈ t i) → #M ≤ n)
    (X : Finset V) (hXA : X ⊆ A)
    (hX : ∀ Y ⊆ A, #(X.biUnion t) + #Y ≤ #(Y.biUnion t) + #X) :
    #(A \ X) + #(X.biUnion t) ≤ n := by
  classical
  have h0 := hX ∅ (by simp)
  simp only [card_empty, biUnion_empty] at h0
  obtain ⟨M, f, hf, hft, hc⟩ := hall_deficiency (fun i => if i ∈ A then t i else ∅)
    (#X - #(X.biUnion t) + #(Aᶜ)) (by
      intro s
      have h1 := hX (s ∩ A) inter_subset_right
      have h2 : (s ∩ A).biUnion t ⊆ s.biUnion fun i => if i ∈ A then t i else ∅ := by
        intro b hb
        simp only [mem_biUnion, mem_inter] at hb ⊢
        obtain ⟨i, ⟨hi, hA⟩, hb⟩ := hb
        exact ⟨i, hi, by simpa [hA] using hb⟩
      have h3 := card_le_card h2
      have h4 : #s ≤ #(s ∩ A) + #(Aᶜ) := by
        rw [← card_inter_add_card_sdiff s A]
        gcongr
        intro x hx; simp only [mem_sdiff, mem_compl] at hx ⊢; exact hx.2
      omega)
  have hMA : M ⊆ A := by
    intro i hi
    by_contra h
    have := hft i hi
    simp [h] at this
  have h1 := hn M f hMA hf (fun i hi => by have := hft i hi; simpa [hMA hi] using this)
  have h2 := card_add_card_compl A
  have h3 := card_sdiff_add_card_eq_card hXA
  omega

end TWCS
