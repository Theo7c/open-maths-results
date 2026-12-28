import Mathlib

/-! Rank functions on finsets, closure, and Rado's theorem for submodular functions. -/

namespace RADO

open Finset

structure RankFn {α : Type*} [DecidableEq α] (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ ⦃S T⦄, S ⊆ T → r S ≤ r T
  insert_le : ∀ x S, r (insert x S) ≤ r S + 1
  submod : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

/-- Closure. -/
def cl {α : Type*} [DecidableEq α] [Fintype α] (r : Finset α → ℕ) (N : Finset α) : Finset α :=
  univ.filter (fun p => r (insert p N) = r N)

namespace RankFn

variable {α : Type*} [DecidableEq α] {r : Finset α → ℕ} (h : RankFn r)
include h

theorem union_le_card (S T : Finset α) : r (S ∪ T) ≤ r S + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem hx]
    have := h.insert_le x (S ∪ T); omega

theorem le_card (S : Finset α) : r S ≤ S.card := by
  simpa [h.empty] using h.union_le_card ∅ S

theorem indep_subset {S T : Finset α} (hT : r T = T.card) (hST : S ⊆ T) : r S = S.card := by
  have h1 := h.union_le_card S (T \ S)
  rw [Finset.union_sdiff_of_subset hST] at h1
  have := Finset.card_sdiff_add_card_eq_card hST
  have := h.le_card S
  omega

theorem exists_basis (X : Finset α) : ∃ B ⊆ X, r B = r X ∧ B.card = r X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, by simp, rfl, by simp [h.empty]⟩
  | insert x X hx ih =>
    obtain ⟨B, hB, h1, h2⟩ := ih
    have h3 := h.insert_le x X
    have h4 := h.mono (Finset.subset_insert x X)
    by_cases h5 : r (insert x X) = r X
    · exact ⟨B, hB.trans (Finset.subset_insert _ _), by omega, by omega⟩
    · have h6 := h.submod (insert x B) X
      have e1 : insert x B ∪ X = insert x X := by
        ext z; simp only [mem_union, mem_insert]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (hB h)
          · exact Or.inr h
        · tauto
      have h7 : r B ≤ r (insert x B ∩ X) :=
        h.mono (fun z hz => by simp [hz, hB hz])
      rw [e1] at h6
      have h8 := h.le_card (insert x B)
      have h9 := Finset.card_insert_le x B
      exact ⟨insert x B, Finset.insert_subset_insert _ hB, by omega, by omega⟩

theorem span_union {A B C : Finset α} (hAB : A ⊆ B) (hAC : A ⊆ C) (e : r A = r C) :
    r (B ∪ C) = r B := by
  have h1 := h.submod B C
  have h2 := h.mono (Finset.subset_inter hAB hAC)
  have h3 := h.mono (Finset.subset_union_left (s₁ := B) (s₂ := C))
  omega

variable [Fintype α]

omit h in
theorem mem_cl {N : Finset α} {p : α} : p ∈ cl r N ↔ r (insert p N) = r N := by simp [cl]

omit h in
theorem subset_cl (N : Finset α) : N ⊆ cl r N := fun p hp => by
  rw [mem_cl, Finset.insert_eq_of_mem hp]

theorem rk_union_cl {N : Finset α} (T : Finset α) (hT : T ⊆ cl r N) : r (N ∪ T) = r N := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have h1 := ih ((Finset.subset_insert _ _).trans hT)
    have h2 := mem_cl.1 (hT (Finset.mem_insert_self x T))
    have h3 := h.span_union (A := N) (B := N ∪ T) (C := insert x N)
      Finset.subset_union_left (Finset.subset_insert _ _) h2.symm
    have e : N ∪ insert x T = N ∪ T ∪ insert x N := by
      ext z; simp only [mem_union, mem_insert]; tauto
    rw [e, h3, h1]

theorem rk_cl (N : Finset α) : r (cl r N) = r N := by
  have := h.rk_union_cl (cl r N) (Finset.Subset.refl _)
  rwa [Finset.union_eq_right.2 (subset_cl N)] at this

theorem cl_mono {N N' : Finset α} (hN : N ⊆ N') : cl r N ⊆ cl r N' := fun p hp => by
  have h3 := h.span_union (A := N) (B := N') (C := insert p N) hN
    (Finset.subset_insert _ _) (mem_cl.1 hp).symm
  have e : N' ∪ insert p N = insert p N' := by
    ext z; simp only [mem_union, mem_insert]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inr (hN h)
    · tauto
  rw [e] at h3
  exact mem_cl.2 h3

theorem insert_of_notMem_cl {N S : Finset α} {p : α} (hS : S ⊆ cl r N) (hp : p ∉ cl r N) :
    r (insert p S) = r S + 1 := by
  have h1 := h.insert_le p S
  have h2 := h.mono (Finset.subset_insert p S)
  by_contra h3
  have h4 : p ∈ cl r S := mem_cl.2 (by omega)
  have h5 := mem_cl.1 (h.cl_mono hS h4)
  rw [h.rk_cl] at h5
  have h6 := h.mono (Finset.insert_subset_insert p (subset_cl (r := r) N))
  have h7 := h.mono (Finset.subset_insert p N)
  exact hp (mem_cl.2 (by omega))

end RankFn

/-! ### Rado's theorem, as a shrinking statement -/

section Shrink

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Hall-type condition for the set function `f`. -/
def Hall (f : Finset V → ℤ) (Y : Finset E) (N : E → Finset V) : Prop :=
  ∀ Z ⊆ Y, (Z.card : ℤ) ≤ f (Z.biUnion N)

variable {f : Finset V → ℤ} (hm : ∀ S T, S ⊆ T → f S ≤ f T)
  (hs : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) {Y : Finset E}
include hm

theorem hall_fail {N : E → Finset V} (hN : Hall f Y N) {y : E} {p : V}
    (h : ¬ Hall f Y (Function.update N y ((N y).erase p))) :
    ∃ W ⊆ Y, y ∉ W ∧ f (W.biUnion N ∪ (N y).erase p) ≤ W.card := by
  unfold Hall at h
  push Not at h
  obtain ⟨Z, hZ, h1⟩ := h
  have hy : y ∈ Z := by
    by_contra hy
    have e : Z.biUnion (Function.update N y ((N y).erase p)) = Z.biUnion N :=
      Finset.biUnion_congr rfl (fun z hz => by
        rw [Function.update_of_ne]; rintro rfl; exact hy hz)
    rw [e] at h1
    exact absurd (hN Z hZ) (not_le.2 h1)
  refine ⟨Z.erase y, (Finset.erase_subset _ _).trans hZ, Finset.notMem_erase _ _, ?_⟩
  have h2 : f ((Z.erase y).biUnion N ∪ (N y).erase p) ≤
      f (Z.biUnion (Function.update N y ((N y).erase p))) := by
    apply hm
    intro q hq
    rw [Finset.mem_union, Finset.mem_biUnion] at hq
    rw [Finset.mem_biUnion]
    rcases hq with ⟨z, hz, hq⟩ | hq
    · exact ⟨z, Finset.mem_of_mem_erase hz, by
        rwa [Function.update_of_ne (Finset.ne_of_mem_erase hz)]⟩
    · exact ⟨y, hy, by rwa [Function.update_self]⟩
  have h3 := Finset.card_erase_add_one hy
  have h4 : ((Z.erase y).card : ℤ) + 1 = Z.card := by exact_mod_cast h3
  linarith

include hs

theorem hall_shrink_one {N : E → Finset V} (hN : Hall f Y N) {y : E} (hy : y ∈ Y) {p q : V}
    (hpq : p ≠ q) (_hp : p ∈ N y) (_hq : q ∈ N y) :
    Hall f Y (Function.update N y ((N y).erase p)) ∨
      Hall f Y (Function.update N y ((N y).erase q)) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨W₁, hW₁, hy₁, h₁⟩ := hall_fail hm hN hcon.1
  obtain ⟨W₂, hW₂, hy₂, h₂⟩ := hall_fail hm hN hcon.2
  have h3 := hs (W₁.biUnion N ∪ (N y).erase p) (W₂.biUnion N ∪ (N y).erase q)
  have h4 := hN (insert y (W₁ ∪ W₂))
    (Finset.insert_subset hy (Finset.union_subset hW₁ hW₂))
  have h5 := hN (W₁ ∩ W₂) (Finset.inter_subset_left.trans hW₁)
  have h6 : f ((insert y (W₁ ∪ W₂)).biUnion N) ≤
      f (W₁.biUnion N ∪ (N y).erase p ∪ (W₂.biUnion N ∪ (N y).erase q)) := by
    apply hm
    intro z hz
    simp only [mem_biUnion, mem_insert, mem_union, mem_erase] at hz ⊢
    obtain ⟨a, (rfl | ha | ha), hz⟩ := hz
    · by_cases hzp : z = p
      · right; right; exact ⟨by rw [hzp]; exact hpq, hz⟩
      · left; right; exact ⟨hzp, hz⟩
    · left; left; exact ⟨a, ha, hz⟩
    · right; left; exact ⟨a, ha, hz⟩
  have h7 : f ((W₁ ∩ W₂).biUnion N) ≤
      f ((W₁.biUnion N ∪ (N y).erase p) ∩ (W₂.biUnion N ∪ (N y).erase q)) := by
    apply hm
    intro z hz
    simp only [mem_biUnion, mem_inter, mem_union] at hz ⊢
    obtain ⟨a, ⟨ha, hb⟩, hz⟩ := hz
    exact ⟨Or.inl ⟨a, ha, hz⟩, Or.inl ⟨a, hb, hz⟩⟩
  have h8 : (insert y (W₁ ∪ W₂)).card = (W₁ ∪ W₂).card + 1 :=
    Finset.card_insert_of_notMem (by simp [hy₁, hy₂])
  have h9 := Finset.card_union_add_card_inter W₁ W₂
  rw [h8] at h4
  push_cast at h4
  have h10 : ((W₁ ∪ W₂).card : ℤ) + (W₁ ∩ W₂).card = W₁.card + W₂.card := by exact_mod_cast h9
  linarith

/-- Rado's theorem: the neighbourhoods can be shrunk to at most one point each. -/
theorem hall_shrink (N : E → Finset V) (hN : Hall f Y N) :
    ∃ N' : E → Finset V, (∀ y, N' y ⊆ N y) ∧ (∀ y ∈ Y, (N' y).card ≤ 1) ∧ Hall f Y N' := by
  induction hn : ∑ y ∈ Y, (N y).card using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    by_cases h1 : ∀ y ∈ Y, (N y).card ≤ 1
    · exact ⟨N, fun y => Finset.Subset.refl _, h1, hN⟩
    · push Not at h1
      obtain ⟨y, hy, h1⟩ := h1
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
      have key : ∀ p ∈ N y, Hall f Y (Function.update N y ((N y).erase p)) →
          ∃ N' : E → Finset V, (∀ y, N' y ⊆ N y) ∧ (∀ y ∈ Y, (N' y).card ≤ 1) ∧ Hall f Y N' := by
        intro p hp hH
        have hlt : ∑ z ∈ Y, (Function.update N y ((N y).erase p) z).card < n := by
          rw [← hn]
          apply Finset.sum_lt_sum
          · intro z _
            by_cases hz : z = y
            · subst hz; rw [Function.update_self]; exact Finset.card_le_card (Finset.erase_subset _ _)
            · rw [Function.update_of_ne hz]
          · exact ⟨y, hy, by rw [Function.update_self]; exact Finset.card_erase_lt_of_mem hp⟩
        obtain ⟨N', a, b, d⟩ := ih _ hlt _ hH rfl
        refine ⟨N', fun z => (a z).trans ?_, b, d⟩
        by_cases hz : z = y
        · subst hz; rw [Function.update_self]; exact Finset.erase_subset _ _
        · rw [Function.update_of_ne hz]
      rcases hall_shrink_one hm hs hN hy hpq hp hq with hH | hH
      · exact key p hp hH
      · exact key q hq hH

end Shrink

/-! ### The layered function -/

section Layers

variable {V : Type*} [DecidableEq V] {ρ : Finset V → ℕ} (hρ : RankFn ρ) {P : ℕ → Finset V}

/-- Rank in the direct sum of the layers `P (l+1) / P l`, `l < n`, and the outer layer
truncated so that the total is `T`. -/
def fL (ρ : Finset V → ℕ) (P : ℕ → Finset V) (n : ℕ) (T : ℤ) (S : Finset V) : ℤ :=
  ∑ l ∈ range n, ((ρ (S ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) +
    min (T - ρ (P n)) ((ρ (S ∪ P n) : ℤ) - ρ (P n))

include hρ

theorem fL_mono (n : ℕ) (T : ℤ) (S S' : Finset V) (h : S ⊆ S') : fL ρ P n T S ≤ fL ρ P n T S' := by
  unfold fL
  apply add_le_add
  · apply Finset.sum_le_sum
    intro l _
    have : ρ (S ∩ P (l + 1) ∪ P l) ≤ ρ (S' ∩ P (l + 1) ∪ P l) :=
      hρ.mono (Finset.union_subset_union_left (Finset.inter_subset_inter_right h))
    have : (ρ (S ∩ P (l + 1) ∪ P l) : ℤ) ≤ ρ (S' ∩ P (l + 1) ∪ P l) := by exact_mod_cast this
    linarith
  · apply min_le_min le_rfl
    have : ρ (S ∪ P n) ≤ ρ (S' ∪ P n) := hρ.mono (Finset.union_subset_union_left h)
    have : (ρ (S ∪ P n) : ℤ) ≤ ρ (S' ∪ P n) := by exact_mod_cast this
    linarith

theorem fL_submod (n : ℕ) (T : ℤ) (S S' : Finset V) :
    fL ρ P n T (S ∪ S') + fL ρ P n T (S ∩ S') ≤ fL ρ P n T S + fL ρ P n T S' := by
  have key : ∀ A B : Finset V, (ρ ((S ∪ S') ∩ A ∪ B) : ℤ) + ρ ((S ∩ S') ∩ A ∪ B) ≤
      ρ (S ∩ A ∪ B) + ρ (S' ∩ A ∪ B) := by
    intro A B
    have h1 := hρ.submod (S ∩ A ∪ B) (S' ∩ A ∪ B)
    have e1 : S ∩ A ∪ B ∪ (S' ∩ A ∪ B) = (S ∪ S') ∩ A ∪ B := by
      ext z; simp only [mem_union, mem_inter]; tauto
    have e2 : (S ∩ A ∪ B) ∩ (S' ∩ A ∪ B) = (S ∩ S') ∩ A ∪ B := by
      ext z; simp only [mem_union, mem_inter]; tauto
    rw [e1, e2] at h1
    exact_mod_cast h1
  have h1 : ∑ l ∈ range n, ((ρ ((S ∪ S') ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) +
      ∑ l ∈ range n, ((ρ ((S ∩ S') ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) ≤
      ∑ l ∈ range n, ((ρ (S ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) +
      ∑ l ∈ range n, ((ρ (S' ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    have := key (P (l + 1)) (P l)
    linarith
  have h2 : (ρ (S ∪ S' ∪ P n) : ℤ) + ρ (S ∩ S' ∪ P n) ≤ ρ (S ∪ P n) + ρ (S' ∪ P n) := by
    have h1 := hρ.submod (S ∪ P n) (S' ∪ P n)
    have e1 : S ∪ P n ∪ (S' ∪ P n) = S ∪ S' ∪ P n := by
      ext z; simp only [mem_union]; tauto
    have e2 : (S ∪ P n) ∩ (S' ∪ P n) = S ∩ S' ∪ P n := by
      ext z; simp only [mem_union, mem_inter]; tauto
    rw [e1, e2] at h1
    exact_mod_cast h1
  have h3 : (ρ (S ∩ S' ∪ P n) : ℤ) ≤ ρ (S ∪ P n) := by
    exact_mod_cast hρ.mono (Finset.union_subset_union_left Finset.inter_subset_left)
  have h4 : (ρ (S ∩ S' ∪ P n) : ℤ) ≤ ρ (S' ∪ P n) := by
    exact_mod_cast hρ.mono (Finset.union_subset_union_left Finset.inter_subset_right)
  unfold fL
  have h5 : min (T - ρ (P n)) ((ρ (S ∪ S' ∪ P n) : ℤ) - ρ (P n)) +
      min (T - ρ (P n)) ((ρ (S ∩ S' ∪ P n) : ℤ) - ρ (P n)) ≤
      min (T - ρ (P n)) ((ρ (S ∪ P n) : ℤ) - ρ (P n)) +
      min (T - ρ (P n)) ((ρ (S' ∪ P n) : ℤ) - ρ (P n)) := by omega
  linarith

variable (h0 : P 0 = ∅) (hP : ∀ l, P l ⊆ P (l + 1))
include hP

omit [DecidableEq V] hρ in
theorem P_mono {l m : ℕ} (h : l ≤ m) : P l ⊆ P m := monotone_nat_of_le_succ hP h

omit hP in
/-- adding part of an independent set to a layer it spans -/
theorem layer_ge {S S' A : Finset V} {l : ℕ} (hS : ρ S = S.card) (hS' : S' ⊆ S)
    (hl : (S ∩ P l).card = ρ (P l)) (hA : P l ⊆ A) :
    ((S' ∩ A).card : ℤ) - (S' ∩ P l).card ≤ (ρ (S' ∩ A ∪ P l) : ℤ) - ρ (P l) := by
  have h1 : ρ (S' ∩ A ∪ S ∩ P l) ≤ ρ (S' ∩ A ∪ P l) :=
    hρ.mono (Finset.union_subset_union_right Finset.inter_subset_right)
  have h2 : ρ (S' ∩ A ∪ S ∩ P l) = (S' ∩ A ∪ S ∩ P l).card :=
    hρ.indep_subset hS (Finset.union_subset (Finset.inter_subset_left.trans hS')
      Finset.inter_subset_left)
  have h3 := Finset.card_union_add_card_inter (S' ∩ A) (S ∩ P l)
  have e : S' ∩ A ∩ (S ∩ P l) = S' ∩ P l := by
    ext z; simp only [mem_inter]
    constructor
    · tauto
    · rintro ⟨a, b⟩; exact ⟨⟨a, hA b⟩, hS' a, b⟩
  rw [e] at h3
  omega

include h0

theorem sum_ge {S S' : Finset V} {n : ℕ} (hS : ρ S = S.card) (hS' : S' ⊆ S)
    (hl : ∀ m ≤ n, (S ∩ P m).card = ρ (P m)) :
    ((S' ∩ P n).card : ℤ) ≤ ∑ l ∈ range n, ((ρ (S' ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) := by
  have h1 := Finset.sum_range_sub (fun l => ((S' ∩ P l).card : ℤ)) n
  simp only [h0, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at h1
  rw [← h1]
  apply Finset.sum_le_sum
  intro l hln
  exact layer_ge hρ hS hS' (hl l (Finset.mem_range.1 hln).le) (hP l)

theorem fL_ge_card {S S' : Finset V} {n : ℕ} {T : ℤ} (hS : ρ S = S.card) (hS' : S' ⊆ S)
    (hl : ∀ m ≤ n, (S ∩ P m).card = ρ (P m)) (hT : (S.card : ℤ) ≤ T) :
    (S'.card : ℤ) ≤ fL ρ P n T S' := by
  have h1 := sum_ge hρ h0 hP hS hS' hl
  have h2 := layer_ge hρ (A := S' ∪ P n) hS hS' (hl n le_rfl) Finset.subset_union_right
  have e1 : S' ∩ (S' ∪ P n) = S' := by ext z; simp only [mem_inter, mem_union]; tauto
  rw [e1] at h2
  have h3 := Finset.card_sdiff_add_card_inter S' (P n)
  have h4 := Finset.card_sdiff_add_card_inter S (P n)
  have h5 : (S' \ P n).card ≤ (S \ P n).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hS' (Finset.Subset.refl _))
  have h6 := hl n le_rfl
  unfold fL
  have h7 : (S'.card : ℤ) - (S' ∩ P n).card ≤
      min (T - ρ (P n)) ((ρ (S' ∪ P n) : ℤ) - ρ (P n)) := by omega
  linarith

theorem fL_ge_total {S N : Finset V} {n : ℕ} {T : ℤ} (hS : ρ S = S.card) (hSN : S ⊆ N)
    (hl : ∀ m ≤ n, (S ∩ P m).card = ρ (P m)) (hT : T ≤ ρ (N ∪ P n)) :
    T ≤ fL ρ P n T N := by
  have h1 := sum_ge hρ h0 hP hS (Finset.Subset.refl S) hl
  have h2 : ∑ l ∈ range n, ((ρ (S ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) ≤
      ∑ l ∈ range n, ((ρ (N ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) := by
    apply Finset.sum_le_sum
    intro l _
    have : ρ (S ∩ P (l + 1) ∪ P l) ≤ ρ (N ∩ P (l + 1) ∪ P l) :=
      hρ.mono (Finset.union_subset_union_left (Finset.inter_subset_inter_right hSN))
    omega
  have h3 := hl n le_rfl
  have h3' : ((S ∩ P n).card : ℤ) = ρ (P n) := by exact_mod_cast h3
  unfold fL
  rw [min_eq_left (by linarith)]
  linarith

theorem fL_extreme {U : Finset V} {n t : ℕ} (hU : U.card ≤ t) (h : (t : ℤ) ≤ fL ρ P n t U) :
    ρ U = U.card ∧ U.card = t ∧ ∀ m ≤ n, (U ∩ P m).card = ρ (P m) := by
  have hb : ∀ l ∈ range n, ((ρ (U ∩ P (l + 1) ∪ P l) : ℤ) - ρ (P l)) ≤
      (ρ (P (l + 1)) : ℤ) - ρ (P l) := by
    intro l _
    have : ρ (U ∩ P (l + 1) ∪ P l) ≤ ρ (P (l + 1)) :=
      hρ.mono (Finset.union_subset Finset.inter_subset_right (hP l))
    omega
  have h1 := Finset.sum_range_sub (fun l => (ρ (P l) : ℤ)) n
  simp only [h0, hρ.empty, Nat.cast_zero, sub_zero] at h1
  have h2 := Finset.sum_le_sum hb
  unfold fL at h
  have h3 := min_le_left ((t : ℤ) - ρ (P n)) ((ρ (U ∪ P n) : ℤ) - ρ (P n))
  have h4 := min_le_right ((t : ℤ) - ρ (P n)) ((ρ (U ∪ P n) : ℤ) - ρ (P n))
  have h5 := (Finset.sum_eq_sum_iff_of_le hb).1 (by linarith)
  have h6 : ∀ m ≤ n, ρ (U ∩ P m) = ρ (P m) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h7 := h5 m (Finset.mem_range.2 (by omega))
      have h8 := hρ.span_union (A := U ∩ P m) (B := U ∩ P (m + 1)) (C := P m)
        (Finset.inter_subset_inter_left (hP m)) Finset.inter_subset_right (ih (by omega))
      omega
  have h9 := hρ.span_union (A := U ∩ P n) (B := U) (C := P n)
        Finset.inter_subset_left Finset.inter_subset_right (h6 n le_rfl)
  have h10 := hρ.le_card U
  have h11 : ρ U = U.card := by omega
  refine ⟨h11, by omega, fun m hm => ?_⟩
  rw [← h6 m hm, hρ.indep_subset h11 Finset.inter_subset_left]

end Layers

end RADO
