import Mathlib

/-! # Counting pairs `A ⊆ B` -/

namespace BDIM

open Finset

open Classical in
/-- Number of pairs of `U × V` in the relation `R`, as a real number. -/
noncomputable def cnt {X : Type*} (R : X → X → Prop) (U V : Finset X) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ V, if R a b then 1 else 0

lemma cnt_row {X : Type*} (R : X → X → Prop) (U U₁ U₂ V : Finset X) (h : Disjoint U₁ U₂)
    (e : ∀ a, a ∈ U ↔ a ∈ U₁ ∨ a ∈ U₂) : cnt R U V = cnt R U₁ V + cnt R U₂ V := by
  classical
  have : U = U₁ ∪ U₂ := by ext a; rw [e, mem_union]
  rw [this, cnt, sum_union h]; rfl

lemma cnt_col {X : Type*} (R : X → X → Prop) (U V V₁ V₂ : Finset X) (h : Disjoint V₁ V₂)
    (e : ∀ a, a ∈ V ↔ a ∈ V₁ ∨ a ∈ V₂) : cnt R U V = cnt R U V₁ + cnt R U V₂ := by
  classical
  have : V = V₁ ∪ V₂ := by ext a; rw [e, mem_union]
  rw [this, cnt, cnt, cnt, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_union h

lemma cnt_all {X : Type*} (R : X → X → Prop) (U V : Finset X) (h : ∀ a ∈ U, ∀ b ∈ V, R a b) :
    cnt R U V = #U * #V := by
  classical
  rw [cnt, sum_congr rfl fun a ha => sum_congr rfl fun b hb => ite_eq_left (h a ha b hb)]
  simp

lemma cnt_none {X : Type*} (R : X → X → Prop) (U V : Finset X) (h : ∀ a ∈ U, ∀ b ∈ V, ¬ R a b) :
    cnt R U V = 0 := by
  classical
  rw [cnt, sum_congr rfl fun a ha => sum_congr rfl fun b hb => ite_eq_right (h a ha b hb)]
  simp

/-- There are `3 ^ n` pairs `A ⊆ B`. -/
lemma cnt_subset (n : ℕ) :
    cnt (fun A B : Finset (Fin n) => A ⊆ B) univ univ = 3 ^ n := by
  classical
  have h := Fin.sum_pow_mul_eq_add_pow (n := n) (2 : ℝ) 1
  norm_num at h
  rw [← h, cnt, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  have e : (univ.filter fun A : Finset (Fin n) => A ⊆ B) = B.powerset := by ext; simp
  have c : ((#(univ.filter fun A : Finset (Fin n) => A ⊆ B) : ℕ) : ℝ) = 2 ^ #B := by
    rw [e, card_powerset]; push_cast; rfl
  rw [← c, card_filter]
  push_cast
  exact sum_congr rfl fun A _ => by congr

/-- A rectangle inside the inclusion relation has area at most `2 ^ n`. -/
lemma rect_le (n : ℕ) (U V : Finset (Finset (Fin n))) (h : ∀ A ∈ U, ∀ B ∈ V, A ⊆ B) :
    #U * #V ≤ 2 ^ n := by
  have h1 : #U ≤ 2 ^ #(U.sup id) := by
    rw [← card_powerset]
    exact card_le_card fun A hA => mem_powerset.2 (le_sup (f := id) hA)
  have h2 : #V ≤ 2 ^ (n - #(U.sup id)) := by
    have := card_Icc_finset (subset_univ (U.sup id))
    rw [card_univ, Fintype.card_fin] at this
    rw [← this]
    exact card_le_card fun B hB =>
      mem_Icc.2 ⟨Finset.sup_le fun A hA => h A hA B hB, subset_univ _⟩
  have h3 : #(U.sup id) ≤ n := by simpa using card_le_univ (U.sup id)
  calc #U * #V ≤ 2 ^ #(U.sup id) * 2 ^ (n - #(U.sup id)) := Nat.mul_le_mul h1 h2
    _ = 2 ^ n := by rw [← pow_add]; congr 1; omega

end BDIM
