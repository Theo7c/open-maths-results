import WIT32.Defs

/-! # Elementary counting, Lemma 1 and Lemma 2 of the paper -/
namespace WIT32
open Finset

lemma card_family_sup {n k : ℕ} (Y : Finset (Fin n)) (𝒮 : Finset (Finset (Fin n)))
    (h : ∀ S ∈ 𝒮, S.card = k ∧ Y ⊆ S) : 𝒮.card ≤ n ^ (k - Y.card) := by
  calc 𝒮.card ≤ (powersetCard (k - Y.card) (univ : Finset (Fin n))).card := by
        apply card_le_card_of_injOn (fun S => S \ Y)
        · intro S hS
          have := h S hS
          simp [mem_powersetCard, card_sdiff_of_subset this.2, this.1]
        · intro S hS S' hS' e
          have a := h S hS
          have b := h S' hS'
          simp only at e
          rw [← sdiff_union_of_subset a.2, ← sdiff_union_of_subset b.2, e]
    _ ≤ _ := by rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_le_pow _ _

lemma card_family {n k : ℕ} (𝒮 : Finset (Finset (Fin n)))
    (h : ∀ S ∈ 𝒮, S.card = k) : 𝒮.card ≤ n ^ k := by
  simpa using card_family_sup (k := k) ∅ 𝒮 (fun S hS => ⟨h S hS, by simp⟩)

/-- sets that contain `Y` and also a point of `P` outside `Y` -/
lemma card_family_meet {n k : ℕ} (Y P : Finset (Fin n)) (𝒮 : Finset (Finset (Fin n)))
    (h : ∀ S ∈ 𝒮, S.card = k ∧ Y ⊆ S ∧ ∃ p ∈ P, p ∉ Y ∧ p ∈ S) :
    𝒮.card ≤ P.card * n ^ (k - (Y.card + 1)) := by
  classical
  calc 𝒮.card ≤ ((P.filter (· ∉ Y)).biUnion fun p => 𝒮.filter (p ∈ ·)).card := by
        apply card_le_card
        intro S hS
        obtain ⟨_, _, p, hp, hpY, hpS⟩ := h S hS
        simp only [mem_biUnion, mem_filter]
        exact ⟨p, ⟨hp, hpY⟩, hS, hpS⟩
    _ ≤ (P.filter (· ∉ Y)).card * n ^ (k - (Y.card + 1)) := by
        apply card_biUnion_le_card_mul
        intro p hp
        have hp' := (mem_filter.1 hp).2
        rw [← card_insert_of_notMem hp']
        apply card_family_sup
        intro S hS
        have hS := mem_filter.1 hS
        exact ⟨(h S hS.1).1, insert_subset hS.2 (h S hS.1).2.1⟩
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

theorem lemma1 : Lemma1 := by
  classical
  intro s n hs F B hF hB ⟨A₁, hA₁, hBA₁⟩ hstar 𝒮 h𝒮
  have hc : ∀ A ∈ F, B ⊆ A → (A \ B).card = s := by
    intro A hA hBA
    rw [card_sdiff_of_subset hBA, hF A hA, hB]; omega
  have hsub : 𝒮 ⊆ (A₁ \ B).biUnion fun y => 𝒮.filter (y ∈ ·) := by
    intro S hS
    obtain ⟨y, hy⟩ := (h𝒮 S hS).2 A₁ hA₁ hBA₁
    rw [mem_inter] at hy
    exact mem_biUnion.2 ⟨y, hy.2, mem_filter.2 ⟨hS, hy.1⟩⟩
  refine (card_le_card hsub).trans ?_
  have : s ^ 2 * n ^ (s - 2) = (A₁ \ B).card * (s * n ^ (s - 2)) := by
    rw [hc A₁ hA₁ hBA₁]; ring
  rw [this]
  apply card_biUnion_le_card_mul
  intro y hy
  have hyB := (mem_sdiff.1 hy).2
  have : ∃ A ∈ F, B ⊆ A ∧ y ∉ A := by
    by_contra hcon
    push Not at hcon
    exact hstar ⟨y, ⟨A₁, hA₁, hBA₁⟩, hyB, hcon⟩
  obtain ⟨A₂, hA₂, hBA₂, hyA₂⟩ := this
  have := card_family_meet (k := s) {y} (A₂ \ B) (𝒮.filter (y ∈ ·)) (by
    intro S hS
    have hS := mem_filter.1 hS
    refine ⟨(h𝒮 S hS.1).1, by simpa using hS.2, ?_⟩
    obtain ⟨p, hp⟩ := (h𝒮 S hS.1).2 A₂ hA₂ hBA₂
    rw [mem_inter] at hp
    refine ⟨p, hp.2, ?_, hp.1⟩
    rw [mem_singleton]
    rintro rfl
    exact hyA₂ (mem_sdiff.1 hp.2).1)
  rwa [hc A₂ hA₂ hBA₂, card_singleton] at this

/-- A uniform family with a fixed choice `w` of witnesses. -/
structure Ctx {n : ℕ} (s : ℕ) (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → Finset (Fin n)) :
    Prop where
  hs : 2 ≤ s
  unif : Uniform (2 * s) F
  wsub : ∀ A ∈ F, w A ⊆ A
  wcard : ∀ A ∈ F, (w A).card = s
  wit : ∀ A ∈ F, ∀ A' ∈ F, A ∩ A' ≠ w A

lemma exists_ctx {n s : ℕ} (hs : 2 ≤ s) {F : Finset (Finset (Fin n))} (h : Uniform (2 * s) F)
    (hw : Witnessed s F) : ∃ w, Ctx s F w := by
  classical
  choose! w h1 h2 h3 using hw
  exact ⟨w, hs, h, h1, h2, h3⟩

variable {n s : ℕ} {F : Finset (Finset (Fin n))} {w : Finset (Fin n) → Finset (Fin n)}

/-- equal-size members: containment is equality -/
lemma Ctx.eq (C : Ctx s F w) {A A' : Finset (Fin n)} (hA : A ∈ F) (hA' : A' ∈ F) (h : A ⊆ A') :
    A = A' := eq_of_subset_of_card_le h (by rw [C.unif A hA, C.unif A' hA'])

lemma Ctx.transversal (C : Ctx s F w) {A A' : Finset (Fin n)} (hA : A ∈ F) (hA' : A' ∈ F)
    (h : w A ⊆ A') : ((A \ w A) ∩ (A' \ w A)).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  apply C.wit A hA A' hA'
  apply Subset.antisymm _ (subset_inter (C.wsub A hA) h)
  intro x hx
  by_contra hxw
  have : x ∈ (A \ w A) ∩ (A' \ w A) := by
    simp only [mem_inter, mem_sdiff] at hx ⊢; tauto
  rw [hcon] at this
  simp at this

/-- A set which is not a star set is the chosen witness of few members. -/
lemma Ctx.fiber_nonstar (C : Ctx s F w) {B : Finset (Fin n)} (hstar : ¬ ∃ x, IsCentre F B x)
    (𝒢 : Finset (Finset (Fin n))) (h : ∀ A ∈ 𝒢, A ∈ F ∧ w A = B) :
    𝒢.card ≤ s ^ 2 * n ^ (s - 2) := by
  classical
  rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  obtain ⟨hF₀, rfl⟩ := h A₀ hA₀
  have hsub : ∀ A ∈ 𝒢, w A₀ ⊆ A := fun A hA => (h A hA).2 ▸ C.wsub A (h A hA).1
  rw [← card_image_of_injOn (f := fun A => A \ w A₀)]
  · apply lemma1 s n C.hs F (w A₀) C.unif (C.wcard A₀ hF₀) ⟨A₀, hF₀, C.wsub A₀ hF₀⟩ hstar
    intro S hS
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hS
    refine ⟨?_, ?_⟩
    · rw [card_sdiff_of_subset (hsub A hA), C.unif A (h A hA).1, C.wcard A₀ hF₀]; omega
    · intro A' hA' hB
      have := C.transversal (h A hA).1 hA' ((h A hA).2 ▸ hB)
      rwa [(h A hA).2] at this
  · intro A hA A' hA' e
    simp only at e
    rw [← sdiff_union_of_subset (hsub A hA), ← sdiff_union_of_subset (hsub A' hA'), e]

lemma Ctx.fiber_any (C : Ctx s F w) (hn : 1 ≤ n) (B : Finset (Fin n))
    (𝒢 : Finset (Finset (Fin n))) (h : ∀ A ∈ 𝒢, A ∈ F ∧ w A = B) :
    𝒢.card ≤ s ^ 2 * n ^ (s - 1) := by
  classical
  have hs := C.hs
  by_cases hstar : ∃ x, IsCentre F B x
  · obtain ⟨x, -, hx, hx'⟩ := hstar
    rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
    · simp
    have hB : B.card = s := (h A₀ hA₀).2 ▸ C.wcard A₀ (h A₀ hA₀).1
    have := card_family_sup (k := 2 * s) (insert x B) 𝒢 (by
      intro A hA
      have hBA : B ⊆ A := (h A hA).2 ▸ C.wsub A (h A hA).1
      exact ⟨C.unif A (h A hA).1, insert_subset (hx' A (h A hA).1 hBA) hBA⟩)
    rw [card_insert_of_notMem hx, hB, show 2 * s - (s + 1) = s - 1 by omega] at this
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · exact (C.fiber_nonstar hstar 𝒢 h).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))

/-- Lemma 2: if the witness is a star set with centre `x`, then `A \ {x}` is private. -/
lemma Ctx.private_of_star (C : Ctx s F w) {A : Finset (Fin n)} (hA : A ∈ F) {x : Fin n}
    (hx : IsCentre F (w A) x) : x ∈ A ∧ w A ⊆ A.erase x ∧ (A.erase x).card = 2 * s - 1 ∧
      ∀ A' ∈ F, A.erase x ⊆ A' → A' = A := by
  have hxA := hx.2.2 A hA (C.wsub A hA)
  have hsub : w A ⊆ A.erase x := subset_erase.2 ⟨C.wsub A hA, hx.2.1⟩
  refine ⟨hxA, hsub, by rw [card_erase_of_mem hxA, C.unif A hA], ?_⟩
  intro A' hA' h
  refine (C.eq hA hA' ?_).symm
  rw [← insert_erase hxA]
  exact insert_subset (hx.2.2 A' hA' (hsub.trans h)) h

end WIT32
