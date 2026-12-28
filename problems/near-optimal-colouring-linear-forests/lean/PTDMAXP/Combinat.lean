import PTDMAXP.Lines

/-! # Counting tools: covers, colouring digraphs, subgraphs of large minimum degree -/

namespace PTDMAXP
open Finset
open scoped Classical

/-- A relation without `k` disjoint pairs is covered by `k` elements on each side
(a weak form of König's theorem). -/
theorem cover {α β : Type*} (A : Finset α) (B : Finset β) (ρ : α → β → Prop) (k : ℕ)
    (h : ¬ ∃ (a : ℕ → α) (b : ℕ → β), (∀ i < k, a i ∈ A ∧ b i ∈ B ∧ ρ (a i) (b i)) ∧
      ∀ i j, i < j → j < k → a i ≠ a j ∧ b i ≠ b j) :
    ∃ (H : Finset α) (Y : Finset β), #H ≤ k ∧ #Y ≤ k ∧
      ∀ a ∈ A, ∀ b ∈ B, ρ a b → a ∈ H ∨ b ∈ Y := by
  by_contra hno
  push Not at hno
  obtain ⟨a0, -, b0, -⟩ := hno ∅ ∅ (by simp) (by simp)
  have : Nonempty (α × β) := ⟨(a0, b0)⟩
  obtain ⟨s, s1, s2⟩ := greedy (α := α × β) k (fun _ x => x.1 ∈ A ∧ x.2 ∈ B ∧ ρ x.1 x.2)
    (fun _ _ x y => x.1 ≠ y.1 ∧ x.2 ≠ y.2) (by
      intro t ht s _ _
      obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hno ((range t).image fun i => (s i).1)
        ((range t).image fun i => (s i).2)
        (card_image_le.trans (by simp; omega)) (card_image_le.trans (by simp; omega))
      refine ⟨(a, b), ⟨ha, hb, hab⟩, fun i hi => ⟨fun e => h1 ?_, fun e => h2 ?_⟩⟩
      · exact mem_image.2 ⟨i, mem_range.2 hi, e⟩
      · exact mem_image.2 ⟨i, mem_range.2 hi, e⟩)
  exact h ⟨fun i => (s i).1, fun i => (s i).2, s1, s2⟩

/-- A digraph with outdegrees at most `D` is `2D+1`-colourable. -/
theorem dicol {α : Type*} (out : α → Finset α) (D : ℕ) : ∀ n (A : Finset α), #A = n →
    (∀ a ∈ A, #(out a) ≤ D) →
    ∃ c : α → ℕ, (∀ a, c a < 2 * D + 1) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → b ∈ out a → c a ≠ c b := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [card_eq_zero] at hA
    subst hA
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro A hA hD
    have : ∃ b ∈ A, #(A.filter fun a => b ∈ out a) ≤ D := by
      by_contra hno
      push Not at hno
      have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := A)
        fun a b => b ∈ out a
      have h2 : ∑ a ∈ A, #(bipartiteAbove (fun a b => b ∈ out a) A a) ≤ ∑ a ∈ A, D :=
        sum_le_sum fun a ha => (card_le_card fun x hx => by
          simpa [bipartiteAbove] using (mem_filter.1 hx).2).trans (hD a ha)
      have h3 : ∑ a ∈ A, (D + 1) ≤ ∑ b ∈ A, #(bipartiteBelow (fun a b => b ∈ out a) A b) :=
        sum_le_sum fun b hb => hno b hb
      rw [← h1] at h3
      have := h3.trans h2
      simp only [sum_const, smul_eq_mul, hA] at this
      have := Nat.le_of_mul_le_mul_left this (by omega)
      omega
    obtain ⟨b, hb, hin⟩ := this
    obtain ⟨c, c1, c2⟩ := ih (A.erase b) (by rw [card_erase_of_mem hb]; omega)
      fun a ha => hD a (mem_of_mem_erase ha)
    let F := (out b).image c ∪ (A.filter fun a => b ∈ out a).image c
    have hF : #F ≤ 2 * D := by
      refine (card_union_le _ _).trans ?_
      have := card_image_le (s := out b) (f := c)
      have := card_image_le (s := A.filter fun a => b ∈ out a) (f := c)
      have := hD b hb
      omega
    obtain ⟨k, hk, hkF⟩ : ∃ k ∈ range (2 * D + 1), k ∉ F := by
      by_contra hno
      push Not at hno
      have := card_le_card hno
      rw [card_range] at this
      omega
    refine ⟨fun a => if a = b then k else c a, fun a => ?_, ?_⟩
    · by_cases e : a = b
      · simpa [e] using hk
      · simpa [e] using c1 a
    · intro x hx y hy hxy hout
      by_cases e : x = b <;> by_cases e' : y = b <;> simp only [e, e', ite_true, ite_false]
      · exact absurd (e.trans e'.symm) hxy
      · intro h
        exact hkF (mem_union_left _ (mem_image.2 ⟨y, e ▸ hout, h.symm⟩))
      · intro h
        exact hkF (mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, e' ▸ hout⟩, h⟩))
      · exact c2 x (mem_erase.2 ⟨e, hx⟩) y (mem_erase.2 ⟨e', hy⟩) hxy hout

/-- A large subset without arcs. -/
theorem noArc {α : Type*} (out : α → Finset α) (D : ℕ) (A : Finset α)
    (hD : ∀ a ∈ A, #(out a) ≤ D) :
    ∃ B ⊆ A, #A ≤ (2 * D + 1) * #B ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → b ∉ out a := by
  obtain ⟨c, c1, c2⟩ := dicol out D _ A rfl hD
  by_contra hno
  push Not at hno
  have h1 := card_eq_sum_card_fiberwise (s := A) (t := range (2 * D + 1)) (f := c)
    fun a _ => mem_coe.2 (mem_range.2 (c1 a))
  have hk : ∀ k, (2 * D + 1) * #(A.filter fun a => c a = k) < #A := by
    intro k
    by_contra hk
    obtain ⟨a, ha, b, hb, hab, hout⟩ := hno (A.filter fun a => c a = k) (filter_subset _ _)
      (by omega)
    rw [mem_filter] at ha hb
    exact c2 a ha.1 b hb.1 hab hout (ha.2.trans hb.2.symm)
  have h2 := sum_lt_sum_of_nonempty (s := range (2 * D + 1)) (by simp) fun k _ => hk k
  rw [← mul_sum, ← h1] at h2
  simp at h2

/-- A bipartite graph with many edges has a nonempty subgraph of large minimum degree. -/
theorem mindeg {α β : Type*} (D : ℕ) : ∀ n (E : Finset (α × β)), #E = n →
    D * (#(E.image Prod.fst) + #(E.image Prod.snd)) < #E →
    ∃ E' ⊆ E, E'.Nonempty ∧ ∀ e ∈ E', D ≤ #(E'.filter fun x => x.1 = e.1) ∧
      D ≤ #(E'.filter fun x => x.2 = e.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn hE
  by_cases hall : ∀ e ∈ E, D ≤ #(E.filter fun x => x.1 = e.1) ∧ D ≤ #(E.filter fun x => x.2 = e.2)
  · exact ⟨E, Subset.rfl, card_pos.1 (by omega), hall⟩
  push Not at hall
  obtain ⟨e, he, h⟩ := hall
  have go : ∀ P : α × β → Prop, P e → #(E.filter P) < D →
      #((E.filter fun x => ¬ P x).image Prod.fst) + #((E.filter fun x => ¬ P x).image Prod.snd) + 1 ≤
        #(E.image Prod.fst) + #(E.image Prod.snd) →
      ∃ E' ⊆ E, E'.Nonempty ∧ ∀ e ∈ E', D ≤ #(E'.filter fun x => x.1 = e.1) ∧
        D ≤ #(E'.filter fun x => x.2 = e.2) := by
    intro P hP hPD hc
    have h1 := card_filter_add_card_filter_not (s := E) P
    have h2 : 0 < #(E.filter P) := card_pos.2 ⟨e, mem_filter.2 ⟨he, hP⟩⟩
    have h3 := Nat.mul_le_mul_left D hc
    rw [mul_add, mul_one] at h3
    obtain ⟨E', a1, a2, a3⟩ := ih _ (by omega) (E.filter fun x => ¬ P x) rfl (by omega)
    exact ⟨E', a1.trans (filter_subset _ _), a2, a3⟩
  by_cases h' : D ≤ #(E.filter fun x => x.1 = e.1)
  · refine go (fun x => x.2 = e.2) rfl (h h') ?_
    have h1 := card_le_card (image_subset_image (f := Prod.fst)
      (filter_subset (fun x : α × β => ¬ x.2 = e.2) E))
    have h2 : #((E.filter fun x => ¬ x.2 = e.2).image Prod.snd) < #(E.image Prod.snd) := by
      refine card_lt_card ⟨image_subset_image (filter_subset _ _), fun hs => ?_⟩
      obtain ⟨x, hx, hxe⟩ := mem_image.1 (hs (mem_image_of_mem Prod.snd he))
      exact (mem_filter.1 hx).2 hxe
    omega
  · refine go (fun x => x.1 = e.1) rfl (by omega) ?_
    have h1 := card_le_card (image_subset_image (f := Prod.snd)
      (filter_subset (fun x : α × β => ¬ x.1 = e.1) E))
    have h2 : #((E.filter fun x => ¬ x.1 = e.1).image Prod.fst) < #(E.image Prod.fst) := by
      refine card_lt_card ⟨image_subset_image (filter_subset _ _), fun hs => ?_⟩
      obtain ⟨x, hx, hxe⟩ := mem_image.1 (hs (mem_image_of_mem Prod.fst he))
      exact (mem_filter.1 hx).2 hxe
    omega

end PTDMAXP
