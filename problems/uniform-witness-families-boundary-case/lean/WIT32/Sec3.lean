import WIT32.Sec2
import WIT32.Num

/-! # Section 3: bad sets (Lemmas 7, 8, 9) -/
namespace WIT32
open Finset
variable {n s : ℕ} {F : Finset (Finset (Fin n))} {w : Finset (Fin n) → Finset (Fin n)}

open Classical in
/-- The sets `Z` that Lemma 7 produces for the member `A`. -/
noncomputable def goodZ (s : ℕ) (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → Finset (Fin n))
    (W A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (powersetCard (s - 1) (W \ A)).filter
    (fun Z => ∃ A' ∈ F, w A ∪ Z ⊆ A' ∧ A' \ A = Z ∧ (w A' ∩ Z).Nonempty)

/-- Lemma 7, counting form. -/
lemma Split.many_goodZ {o : Fin n} {Ex F0} (S : Split s F o Ex F0) (C : Ctx s F w)
    {A W : Finset (Fin n)} (hA0 : A ∈ F0) (hoW : o ∉ W) :
    (powersetCard (s - 1) (W \ A)).card ≤
      (Ex.filter (fun E => w A ⊆ E)).card + (goodZ s F w W A).card + 3 * s ^ 2 * n ^ (s - 2) := by
  classical
  have hs := C.hs
  have hA := S.sub hA0
  have hoA := S.o_notMem A hA0
  have hwA := C.wsub A hA
  have hwc := C.wcard A hA
  set PP := powersetCard (s - 1) (W \ A) with hPP
  have hP : ∀ Z ∈ PP, Z ⊆ W ∧ Disjoint Z A ∧ Z.card = s - 1 := by
    intro Z hZ
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hZ
    exact ⟨h1.trans sdiff_subset, disjoint_of_subset_left h1 sdiff_disjoint, h2⟩
  let P1 := PP.filter (fun Z => w A ∪ Z ∈ Ex)
  have hP1 : P1.card ≤ (Ex.filter (fun E => w A ⊆ E)).card := by
    apply card_le_card_of_injOn (fun Z => w A ∪ Z)
    · intro Z hZ
      exact mem_filter.2 ⟨(mem_filter.1 hZ).2, subset_union_left⟩
    · intro Z hZ Z' hZ' e
      have a := (hP Z (mem_filter.1 hZ).1).2.1
      have b := (hP Z' (mem_filter.1 hZ').1).2.1
      have a' := (disjoint_of_subset_right hwA a)
      have b' := (disjoint_of_subset_right hwA b)
      simp only at e
      rw [← union_sdiff_cancel_left a'.symm, ← union_sdiff_cancel_left b'.symm, e]
  let T := (powersetCard s (univ : Finset (Fin n))).filter
    (fun S => ∀ A' ∈ F, w A ⊆ A' → (S ∩ (A' \ w A)).Nonempty)
  have hT : T.card ≤ s ^ 2 * n ^ (s - 2) := by
    apply lemma1 s n hs F (w A) C.unif hwc ⟨A, hA, hwA⟩ (S.nonstar C hA0)
    intro S hS
    have := mem_filter.1 hS
    exact ⟨(mem_powersetCard.1 this.1).2, this.2⟩
  let P2 := T.image (fun S => S \ A)
  have hP2 : P2.card ≤ s ^ 2 * n ^ (s - 2) := card_image_le.trans hT
  have hG : ∀ b, ∃ G, b ∈ w A → G ∈ F ∧ A.erase b ⊆ G ∧ G ≠ A := by
    intro b
    by_cases hb : b ∈ w A
    · obtain ⟨G, h1, h2, h3⟩ := S.deg A hA0 (A.erase b) (erase_subset _ _)
        (by rw [card_erase_of_mem (hwA hb), C.unif A hA])
      exact ⟨G, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  choose G hG using hG
  let P3 := (w A).biUnion fun b => PP.filter (fun Z => ∃ y ∈ G b \ A, y ∈ Z)
  have hP3 : P3.card ≤ 2 * s ^ 2 * n ^ (s - 2) := by
    have : 2 * s ^ 2 * n ^ (s - 2) = (w A).card * (2 * s * n ^ (s - 2)) := by rw [hwc]; ring
    rw [this]
    apply card_biUnion_le_card_mul
    intro b hb
    have h1 := card_family_meet (k := s - 1) ∅ (G b \ A) (PP.filter (fun Z => ∃ y ∈ G b \ A, y ∈ Z)) (by
      intro Z hZ
      have hZ := mem_filter.1 hZ
      obtain ⟨y, hy, hyZ⟩ := hZ.2
      exact ⟨(hP Z hZ.1).2.2, by simp, y, hy, by simp, hyZ⟩)
    have h2 : (G b \ A).card ≤ 2 * s := (card_le_card sdiff_subset).trans (C.unif _ (hG b hb).1).le
    rw [card_empty, show s - 1 - (0 + 1) = s - 2 by omega] at h1
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hcover : PP ⊆ P1 ∪ goodZ s F w W A ∪ (P2 ∪ P3) := by
    intro Z hZ
    obtain ⟨hZW, hZA, hZc⟩ := hP Z hZ
    have hZA' : ∀ y ∈ Z, y ∉ A := fun y hy hyA => (disjoint_left.1 hZA) hy hyA
    by_cases hEx : w A ∪ Z ∈ Ex
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hZ, hEx⟩))
    have hdis : Disjoint (w A) Z := (disjoint_of_subset_right hwA hZA).symm
    have hEc : (w A ∪ Z).card = 2 * s - 1 := by
      rw [card_union_of_disjoint hdis, hwc, hZc]; omega
    have hoE : o ∉ w A ∪ Z := by
      rw [mem_union]; rintro (h | h)
      · exact hoA (hwA h)
      · exact hoW (hZW h)
    have hins : insert o (w A ∪ Z) ∉ F := by
      intro h
      apply C.wit A hA _ h
      ext y
      simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨h1, rfl | h2 | h2⟩
        · exact absurd h1 hoA
        · exact h2
        · exact absurd h1 (hZA' y h2)
      · exact fun h => ⟨hwA h, Or.inr (Or.inl h)⟩
    obtain ⟨A', hA', hEA'⟩ := S.exCov _ hEc hoE hins hEx
    obtain ⟨x, hx⟩ := C.transversal hA hA' (subset_union_left.trans hEA')
    simp only [mem_inter, mem_sdiff] at hx
    obtain ⟨⟨hxA, hxw⟩, hxA', -⟩ := hx
    have hxZ : x ∉ Z := fun h => hZA' x h hxA
    have hxE : x ∉ w A ∪ Z := by simp [hxw, hxZ]
    have hA'eq : insert x (w A ∪ Z) = A' := by
      apply eq_of_subset_of_card_le (insert_subset hxA' hEA')
      rw [card_insert_of_notMem hxE, hEc, C.unif A' hA']; omega
    have hmemA' : ∀ y, y ∈ A' ↔ y = x ∨ y ∈ w A ∨ y ∈ Z := by
      intro y; rw [← hA'eq]; simp
    have hdiff : A' \ A = Z := by
      ext y
      rw [mem_sdiff, hmemA']
      constructor
      · rintro ⟨rfl | h | h, h2⟩
        · exact absurd hxA h2
        · exact absurd (hwA h) h2
        · exact h
      · exact fun h => ⟨Or.inr (Or.inr h), hZA' y h⟩
    by_cases hne : (w A' ∩ Z).Nonempty
    · refine mem_union_left _ (mem_union_right _ ?_)
      rw [goodZ, mem_filter]
      exact ⟨hZ, A', hA', hEA', hdiff, hne⟩
    apply mem_union_right
    have hw' : ∀ y ∈ w A', y = x ∨ y ∈ w A := by
      intro y hy
      rcases (hmemA' y).1 (C.wsub A' hA' hy) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ⟨y, mem_inter.2 ⟨hy, h⟩⟩ hne
    have hw'c := C.wcard A' hA'
    by_cases hxw' : x ∈ w A'
    · -- case (b)
      apply mem_union_right
      have : ∃ b ∈ w A, b ∉ w A' := by
        by_contra hcon
        push Not at hcon
        have := card_le_card (insert_subset hxw' hcon)
        rw [card_insert_of_notMem hxw, hwc, hw'c] at this
        omega
      obtain ⟨b, hb, hbw'⟩ := this
      obtain ⟨g1, g2, g3⟩ := hG b hb
      refine mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hZ, ?_⟩⟩
      by_contra hcon
      push Not at hcon
      have hw'eq : w A' = insert x ((w A).erase b) := by
        apply eq_of_subset_of_card_le
        · intro y hy
          rcases hw' y hy with h | h
          · simp [h]
          · exact mem_insert_of_mem (mem_erase.2 ⟨fun e => hbw' (e ▸ hy), h⟩)
        · rw [card_insert_of_notMem (fun h => hxw (mem_of_mem_erase h)), card_erase_of_mem hb, hwc, hw'c]
          omega
      have hbG : b ∉ G b := by
        intro h
        apply g3
        refine (C.eq hA g1 ?_).symm
        rw [← insert_erase (hwA hb)]
        exact insert_subset h g2
      apply C.wit A' hA' _ g1
      ext y
      rw [mem_inter, hmemA']
      constructor
      · rintro ⟨rfl | h | h, h2⟩
        · exact hxw'
        · rw [hw'eq]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e => hbG (e ▸ h2), h⟩)
        · exact absurd h (hcon y (mem_sdiff.2 ⟨h2, hZA' y h⟩))
      · intro hy
        refine ⟨(hmemA' y).1 (C.wsub A' hA' hy), g2 (mem_erase.2 ⟨fun e => hbw' (e ▸ hy), ?_⟩)⟩
        rcases hw' y hy with h | h
        · exact h ▸ hxA
        · exact hwA h
    · -- case (a)
      apply mem_union_left
      have hweq : w A' = w A := by
        apply eq_of_subset_of_card_le _ (by rw [hwc, hw'c])
        intro y hy
        rcases hw' y hy with h | h
        · exact absurd (h ▸ hy) hxw'
        · exact h
      refine mem_image.2 ⟨insert x Z, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [card_insert_of_notMem hxZ, hZc]; omega
      · intro A'' hA'' hsub
        obtain ⟨y, hy⟩ := C.transversal hA' hA'' (hweq ▸ hsub)
        rw [hweq, mem_inter, mem_sdiff, hmemA'] at hy
        refine ⟨y, mem_inter.2 ⟨?_, hy.2⟩⟩
        rw [mem_insert]
        tauto
      · ext y
        simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨rfl | h, h2⟩
          · exact absurd hxA h2
          · exact h
        · exact fun h => ⟨Or.inr h, hZA' y h⟩
  have h1 := card_le_card hcover
  have h2 := card_union_le (P1 ∪ goodZ s F w W A) (P2 ∪ P3)
  have h3 := card_union_le P1 (goodZ s F w W A)
  have h4 := card_union_le P2 P3
  have h5 : 3 * s ^ 2 * n ^ (s - 2) = s ^ 2 * n ^ (s - 2) + 2 * s ^ 2 * n ^ (s - 2) := by ring
  omega

/-- Lemma 8, counting form. -/
lemma Split.many_sup {o : Fin n} {Ex F0} (S : Split s F o Ex F0) (C : Ctx s F w)
    {A : Finset (Fin n)} (hA : A ∈ F) (hoA : o ∉ A) {y : Fin n} (hy : y ∈ w A)
    (𝒯 : Finset (Finset (Fin n))) (h𝒯 : ∀ T ∈ 𝒯, T.card = s ∧ y ∈ T ∧ IsCentre F T o) :
    𝒯.card ≤ (Ex.filter (fun E => w A ⊆ E)).card + 2 * s * n ^ (s - 2) := by
  classical
  have hs := C.hs
  let p : Finset (Fin n) → Prop := fun T => ∃ q ∈ A, q ∉ ({y} : Finset (Fin n)) ∧ q ∈ T
  have h0 : (𝒯.filter p).card + (𝒯.filter (fun T => ¬ p T)).card = 𝒯.card :=
    card_filter_add_card_filter_not _
  have h1 : (𝒯.filter p).card ≤ 2 * s * n ^ (s - 2) := by
    have := card_family_meet (k := s) {y} A (𝒯.filter p) (by
      intro T hT
      have hT := mem_filter.1 hT
      exact ⟨(h𝒯 T hT.1).1, by simpa using (h𝒯 T hT.1).2.1, hT.2⟩)
    rwa [C.unif A hA, card_singleton] at this
  have key : ∀ T ∈ 𝒯.filter (fun T => ¬ p T), ∀ q ∈ T, q ∈ A → q = y := by
    intro T hT q hq hqA
    by_contra hne
    exact (mem_filter.1 hT).2 ⟨q, hqA, by simpa using hne, hq⟩
  have h2 : (𝒯.filter (fun T => ¬ p T)).card ≤ (Ex.filter (fun E => w A ⊆ E)).card := by
    apply card_le_card_of_injOn (fun T => w A ∪ T)
    · intro T hT
      have hk := key T hT
      obtain ⟨c1, c2, -, c3, c4⟩ := h𝒯 T (mem_filter.1 hT).1
      refine mem_filter.2 ⟨?_, subset_union_left⟩
      have hint : w A ∩ T = {y} := by
        ext q
        simp only [mem_inter, mem_singleton]
        constructor
        · exact fun h => hk q h.2 (C.wsub A hA h.1)
        · rintro rfl; exact ⟨hy, c2⟩
      have hc : (w A ∪ T).card = 2 * s - 1 := by
        have := card_union_add_card_inter (w A) T
        rw [hint, card_singleton, C.wcard A hA, c1] at this
        omega
      have ho : o ∉ w A ∪ T := by
        rw [mem_union]; rintro (h | h)
        · exact hoA (C.wsub A hA h)
        · exact c3 h
      apply S.uncovered hc ho
      intro A' hA' hsub
      have hoA' := c4 A' hA' (subset_union_right.trans hsub)
      have heq : insert o (w A ∪ T) = A' := by
        apply eq_of_subset_of_card_le (insert_subset hoA' hsub)
        rw [card_insert_of_notMem ho, hc, C.unif A' hA']; omega
      apply C.wit A hA A' hA'
      rw [← heq]
      ext q
      simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨q1, rfl | q2 | q2⟩
        · exact absurd q1 hoA
        · exact q2
        · exact hk q q2 q1 ▸ hy
      · exact fun h => ⟨C.wsub A hA h, Or.inr (Or.inl h)⟩
    · intro T hT T' hT' e
      have aux : ∀ T ∈ 𝒯.filter (fun T => ¬ p T), insert y ((w A ∪ T) \ A) = T := by
        intro T hT
        ext q
        simp only [mem_insert, mem_sdiff, mem_union]
        constructor
        · rintro (rfl | ⟨h | h, h'⟩)
          · exact (h𝒯 T (mem_filter.1 hT).1).2.1
          · exact absurd (C.wsub A hA h) h'
          · exact h
        · intro h
          by_cases hq : q ∈ A
          · exact Or.inl (key T hT q h hq)
          · exact Or.inr ⟨Or.inr h, hq⟩
      simp only at e
      rw [← aux T hT, ← aux T' hT', e]
  omega

/-- Lemma 9, counting form. -/
lemma Split.bad_le {o : Fin n} {Ex F0} (S : Split s F o Ex F0) (C : Ctx s F w) (hn : 1 ≤ n)
    (W : Finset (Fin n)) (𝓗 : Finset (Finset (Fin n))) (h𝓗 : 𝓗 ⊆ F0) (m₂ m₃ : ℝ) (hm₃ : 0 ≤ m₃)
    (h2 : ∀ A ∈ 𝓗, m₂ ≤ (goodZ s F w W A).card)
    (h3 : ∀ A ∈ 𝓗, ∀ A' ∈ F, A' \ A ⊆ W → (w A' ∩ (A' \ A)).Nonempty →
      m₃ ≤ ((Ex.filter (fun E => w A' ⊆ E)).card : ℝ)) :
    (𝓗.card : ℝ) * m₂ * m₃ ≤ (s ^ 2 * n ^ (s - 1) * ((2 * s).choose s * (s ^ 2 * n ^ (s - 2))) : ℕ) *
      ((2 * s - 1).choose s * Ex.card) := by
  classical
  let 𝒩 := (powersetCard s (univ : Finset (Fin n))).filter
    (fun B => m₃ ≤ ((Ex.filter (fun E => B ⊆ E)).card : ℝ))
  let H := F.filter (fun A' => w A' ∈ 𝒩)
  have a1 : (𝒩.card : ℝ) * m₃ ≤ (2 * s - 1).choose s * Ex.card :=
    dc 𝒩 Ex (fun B hB => (mem_powersetCard.1 (mem_filter.1 hB).1).2) S.exCard m₃
      (fun B hB => (mem_filter.1 hB).2)
  have a2 : H.card ≤ s ^ 2 * n ^ (s - 1) * 𝒩.card := by
    apply card_le_mul_card_image_of_maps_to (f := w) (fun A hA => (mem_filter.1 hA).2)
    intro B _
    apply C.fiber_any hn B
    intro A hA
    have := mem_filter.1 hA
    exact ⟨(mem_filter.1 this.1).1, this.2⟩
  have a3 : ∀ A ∈ 𝓗, (goodZ s F w W A).card ≤ (H.filter (fun A' => w A ⊆ A')).card := by
    intro A hA
    have : goodZ s F w W A ⊆ (H.filter (fun A' => w A ⊆ A')).image (fun A' => A' \ A) := by
      intro Z hZ
      rw [goodZ, mem_filter] at hZ
      obtain ⟨hZ, A', hA', hsub, rfl, hne⟩ := hZ
      refine mem_image.2 ⟨A', mem_filter.2 ⟨mem_filter.2 ⟨hA', mem_filter.2 ⟨?_, ?_⟩⟩, ?_⟩, rfl⟩
      · exact mem_powersetCard.2 ⟨subset_univ _, C.wcard A' hA'⟩
      · exact h3 A hA A' hA' ((mem_powersetCard.1 hZ).1.trans sdiff_subset) hne
      · exact subset_union_left.trans hsub
    exact (card_le_card this).trans card_image_le
  have a4 : ∑ A ∈ 𝓗, (H.filter (fun A' => w A ⊆ A')).card =
      ∑ A' ∈ H, (𝓗.filter (fun A => w A ⊆ A')).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun A A' : Finset (Fin n) => w A ⊆ A')
  have a5 : ∀ A' ∈ H, (𝓗.filter (fun A => w A ⊆ A')).card ≤ (2 * s).choose s * (s ^ 2 * n ^ (s - 2)) := by
    intro A' hA'
    have hc : (powersetCard s A').card = (2 * s).choose s := by
      rw [card_powersetCard, C.unif A' (mem_filter.1 hA').1]
    rw [← hc, mul_comm]
    apply card_le_mul_card_image_of_maps_to (f := w)
    · intro A hA
      have := mem_filter.1 hA
      exact mem_powersetCard.2 ⟨this.2, C.wcard A (S.sub (h𝓗 this.1))⟩
    · intro B _
      rcases ((𝓗.filter (fun A => w A ⊆ A')).filter (fun A => w A = B)).eq_empty_or_nonempty with h | ⟨A₀, h₀⟩
      · rw [h]; simp
      · have h0 := mem_filter.1 h₀
        have h0' := mem_filter.1 h0.1
        apply C.fiber_nonstar (B := B) (h0.2 ▸ S.nonstar C (h𝓗 h0'.1))
        intro A hA
        have b := mem_filter.1 hA
        exact ⟨S.sub (h𝓗 (mem_filter.1 b.1).1), b.2⟩
  have a6 : ∑ A' ∈ H, (𝓗.filter (fun A => w A ⊆ A')).card ≤
      H.card * ((2 * s).choose s * (s ^ 2 * n ^ (s - 2))) := sum_le_card_nsmul _ _ _ a5
  have a7 : (𝓗.card : ℝ) * m₂ ≤ ((H.card * ((2 * s).choose s * (s ^ 2 * n ^ (s - 2))) : ℕ) : ℝ) := by
    calc (𝓗.card : ℝ) * m₂ = ∑ A ∈ 𝓗, m₂ := by simp
      _ ≤ ∑ A ∈ 𝓗, ((H.filter (fun A' => w A ⊆ A')).card : ℝ) :=
          sum_le_sum fun A hA => (h2 A hA).trans (by exact_mod_cast a3 A hA)
      _ ≤ _ := by rw [← a4] at a6; exact_mod_cast a6
  calc (𝓗.card : ℝ) * m₂ * m₃
      ≤ ((s ^ 2 * n ^ (s - 1) * 𝒩.card * ((2 * s).choose s * (s ^ 2 * n ^ (s - 2))) : ℕ) : ℝ) * m₃ := by
        apply mul_le_mul_of_nonneg_right _ hm₃
        exact a7.trans (by exact_mod_cast Nat.mul_le_mul_right _ a2)
    _ = ((s ^ 2 * n ^ (s - 1) * ((2 * s).choose s * (s ^ 2 * n ^ (s - 2))) : ℕ) : ℝ) * (𝒩.card * m₃) := by
        push_cast; ring
    _ ≤ _ := by gcongr

/-- Sections 2 and 3 together: `|F₀'| ≤ |Ex|` for `n` large. -/
theorem sec3 (s : ℕ) (hs : 2 ≤ s) (c : ℝ) (hc : 0 < c) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → Finset (Fin n)) (o : Fin n)
      (W : Finset (Fin n)) (Ex F0 : Finset (Finset (Fin n))),
    Ctx s F w → Split s F o Ex F0 → o ∉ W → c * n ≤ W.card →
    (∀ z ∈ W, ∃ 𝒯 : Finset (Finset (Fin n)),
      c * (n : ℝ) ^ (s - 1) ≤ 𝒯.card ∧ ∀ T ∈ 𝒯, T.card = s ∧ z ∈ T ∧ IsCentre F T o) →
    F0.card ≤ Ex.card := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  set s := t + 2 with hsdef
  obtain ⟨cb, hcb, N1, hN1⟩ := choose_lower (t + 1) (c / 2) (by positivity)
  let L : ℕ := 2 * s ^ 2 * (2 * s - 1).choose s
  let Q : ℕ := s ^ 2 * ((2 * s).choose s * s ^ 2) * (2 * s - 1).choose s
  have hQ : 0 < Q := by
    have h1 : 0 < (2 * s).choose s := Nat.choose_pos (by omega)
    have h2 : 0 < (2 * s - 1).choose s := Nat.choose_pos (by omega)
    positivity
  obtain ⟨N2, hN2⟩ := absorb (L + 3 * s ^ 2) (cb / 2) (by positivity) t
  obtain ⟨N3, hN3⟩ := absorb (2 * s) (c / 2) (by positivity) t
  obtain ⟨N4, hN4⟩ := absorb (2 * Q) (cb / 2 * (c / 2)) (by positivity) t
  obtain ⟨N5, hN5⟩ := absorb (2 * s) (c / 2) (by positivity) 0
  refine ⟨N1 + N2 + N3 + N4 + N5 + 1, ?_⟩
  intro n hn F w o W Ex F0 C S hoW hW h𝒯
  have hN1 := hN1 n (by omega)
  have hN2 := hN2 n (by omega)
  have hN3 := hN3 n (by omega)
  have hN4 := hN4 n (by omega)
  have hN5 := hN5 n (by omega)
  have hn1 : 1 ≤ n := by omega
  have hX : (0 : ℝ) < n := by exact_mod_cast hn1
  have e1 : s - 1 = t + 1 := by omega
  have e2 : s - 2 = t := by omega
  let g : Finset (Fin n) → Prop := fun A => L * n ^ (s - 2) ≤ (Ex.filter (fun E => w A ⊆ E)).card
  have hgood := S.good_le C (F0.filter g) (filter_subset _ _) (fun A hA => (mem_filter.1 hA).2)
  have hsplit : (F0.filter g).card + (F0.filter (fun A => ¬ g A)).card = F0.card :=
    card_filter_add_card_filter_not _
  have hbad := S.bad_le C hn1 W (F0.filter (fun A => ¬ g A)) (filter_subset _ _)
    (cb / 2 * (n : ℝ) ^ (t + 1)) (c / 2 * (n : ℝ) ^ (t + 1)) (by positivity) (by
      intro A hA
      have hA := mem_filter.1 hA
      have h1 := S.many_goodZ C hA.1 hoW
      have h2 : (Ex.filter (fun E => w A ⊆ E)).card ≤ L * n ^ (s - 2) := (not_le.1 hA.2).le
      have h3 : (W.card : ℝ) ≤ ((W \ A).card : ℝ) + 2 * s := by
        have := card_le_card_sdiff_add_card (s := W) (t := A)
        rw [C.unif A (S.sub hA.1)] at this
        exact_mod_cast this
      have h4 := hN1 (W \ A).card (by simp only [pow_zero, zero_add, pow_one] at hN5; linarith)
      rw [card_powersetCard, e1] at h1
      rw [e2] at h1 h2
      have h5 : (((W \ A).card.choose (t + 1) : ℕ) : ℝ) ≤
          L * (n : ℝ) ^ t + (goodZ s F w W A).card + 3 * s ^ 2 * (n : ℝ) ^ t := by
        exact_mod_cast h1.trans (by omega)
      nlinarith [h4, h5, hN2]) (by
      intro A hA A' hA' hsub ⟨y, hy⟩
      rw [mem_inter] at hy
      have hA := (mem_filter.1 hA).1
      obtain ⟨𝒯, h1, h2⟩ := h𝒯 y (hsub hy.2)
      have hoA' : o ∉ A' := by
        intro h
        exact hoW (hsub (mem_sdiff.2 ⟨h, S.o_notMem A hA⟩))
      have h3 := S.many_sup C hA' hoA' hy.1 𝒯 h2
      rw [e2] at h3
      rw [e1] at h1
      have h3 : (𝒯.card : ℝ) ≤ ((Ex.filter (fun E => w A' ⊆ E)).card : ℝ) + 2 * s * (n : ℝ) ^ t := by
        exact_mod_cast h3
      linarith)
  set q := (F0.filter (fun A => ¬ g A)).card with hq
  clear_value q
  rw [e1, e2] at hbad
  have hfin : 2 * q ≤ Ex.card := by
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h1 : ((q : ℝ) * (cb / 2 * (c / 2) * (n : ℝ) ^ (t + 1))) * (n : ℝ) ^ (t + 1) ≤
        (Q * (n : ℝ) ^ t * Ex.card) * (n : ℝ) ^ (t + 1) := by
      calc _ = (q : ℝ) * (cb / 2 * (n : ℝ) ^ (t + 1)) * (c / 2 * (n : ℝ) ^ (t + 1)) := by ring
        _ ≤ _ := hbad
        _ = _ := by simp only [Q]; push_cast; ring
    have h2 := le_of_mul_le_mul_right h1 (by positivity)
    have h3 : (q : ℝ) * (2 * Q * (n : ℝ) ^ t) ≤ Q * (n : ℝ) ^ t * Ex.card :=
      (mul_le_mul_of_nonneg_left hN4 (by positivity)).trans h2
    have h4 : (Q * (n : ℝ) ^ t) * (2 * q) ≤ (Q * (n : ℝ) ^ t) * Ex.card := by linarith
    exact_mod_cast le_of_mul_le_mul_left h4 (by positivity)
  omega

end WIT32
