import BDIM.Real
import BDIM.Split

/-! # Lemma 7.3, without partitions

`F` is any function of rectangles that is additive when rows or columns are split. If
`F ≤ C |R|^α` on the rectangles where the comparison is constant, then `F ≤ κ C |R|^α`. -/

namespace BDIM

open Finset

lemma area {X : Type*} [LinearOrder X] {α C : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hk : 2 ≤ kap α) (hC : 0 ≤ C) (F : Finset X → Finset X → ℝ)
    (row : ∀ U U₁ U₂ V, Disjoint U₁ U₂ → (∀ a, a ∈ U ↔ a ∈ U₁ ∨ a ∈ U₂) →
      F U V = F U₁ V + F U₂ V)
    (col : ∀ U V V₁ V₂, Disjoint V₁ V₂ → (∀ a, a ∈ V ↔ a ∈ V₁ ∨ a ∈ V₂) →
      F U V = F U V₁ + F U V₂) (U₀ V₀ : Finset X)
    (mono : ∀ U ⊆ U₀, ∀ V ⊆ V₀,
      ((∀ a ∈ U, ∀ b ∈ V, a ≤ b) ∨ (∀ a ∈ U, ∀ b ∈ V, ¬ a ≤ b)) →
        F U V ≤ C * ((#U : ℝ) * #V) ^ α) :
    ∀ k, ∀ U ⊆ U₀, ∀ V ⊆ V₀, #U ≤ k → F U V ≤ kap α * (C * ((#U : ℝ) * #V) ^ α) := by
  intro k
  induction k with
  | zero =>
    intro U hU V hV h
    have hU0 : U = ∅ := card_eq_zero.1 (by omega)
    subst hU0
    have h1 := mono ∅ hU V hV (Or.inl (by simp))
    have h2 : 0 ≤ C * ((#(∅ : Finset X) : ℝ) * #V) ^ α := by positivity
    nlinarith
  | succ k ih =>
    intro U hU V hV h
    rcases Nat.lt_or_ge #U 2 with h2 | h2
    · -- at most one row: a block of zeros and a block of ones
      rcases Nat.lt_or_ge #U 1 with h1 | h1
      · exact ih U hU V hV (by omega)
      obtain ⟨x, rfl⟩ := card_eq_one.1 (show #U = 1 by omega)
      have e := col {x} V {b ∈ V | x ≤ b} {b ∈ V | ¬ x ≤ b} (disjoint_filter_filter_not _ _ _)
        (by intro a; simp only [mem_filter]; tauto)
      have m1 := mono {x} hU {b ∈ V | x ≤ b} ((filter_subset _ _).trans hV) (Or.inl (by simp))
      have m2 := mono {x} hU {b ∈ V | ¬ x ≤ b} ((filter_subset _ _).trans hV) (Or.inr (by simp))
      have big : ∀ W ⊆ V, C * ((#({x} : Finset X) : ℝ) * #W) ^ α
          ≤ C * ((#({x} : Finset X) : ℝ) * #V) ^ α := by
        intro W hW
        have : (#W : ℝ) ≤ #V := by exact_mod_cast card_le_card hW
        gcongr
      have b1 := big _ (filter_subset (fun b => x ≤ b) V)
      have b2 := big _ (filter_subset (fun b => ¬ x ≤ b) V)
      have h0 : 0 ≤ C * ((#({x} : Finset X) : ℝ) * #V) ^ α := by positivity
      rw [e]; nlinarith
    · obtain ⟨U₁, U₂, V₁, V₂, dU, rfl, dV, rfl, p1, p2, z, o, hs⟩ := split U V h2
      have cU := card_union_of_disjoint dU
      have cV := card_union_of_disjoint dV
      have sU1 := subset_union_left.trans hU
      have sU2 := subset_union_right.trans hU
      have sV1 := subset_union_left.trans hV
      have sV2 := subset_union_right.trans hV
      have e1 := row (U₁ ∪ U₂) U₁ U₂ (V₁ ∪ V₂) dU (fun a => mem_union)
      have e2 := col U₁ (V₁ ∪ V₂) V₁ V₂ dV (fun a => mem_union)
      have e3 := col U₂ (V₁ ∪ V₂) V₁ V₂ dV (fun a => mem_union)
      have m1 := mono U₁ sU1 V₁ sV1 (Or.inr z)
      have m2 := mono U₂ sU2 V₂ sV2 (Or.inl o)
      have m3 := ih U₁ sU1 V₂ sV2 (by omega)
      have m4 := ih U₂ sU2 V₁ sV1 (by omega)
      have hs' : (#U₁ : ℝ) * #V₂ + #U₂ * #V₁ ≤ #U₁ * #V₁ + #U₂ * #V₂ := by exact_mod_cast hs
      have fb := mul_le_mul_of_nonneg_left (four_blocks hα hα1
        (by positivity : (0 : ℝ) ≤ #U₁ * #V₁) (by positivity : (0 : ℝ) ≤ #U₂ * #V₂)
        (by positivity : (0 : ℝ) ≤ #U₁ * #V₂) (by positivity : (0 : ℝ) ≤ #U₂ * #V₁) hs') hC
      have e : ((#(U₁ ∪ U₂) : ℕ) : ℝ) * (#(V₁ ∪ V₂) : ℕ)
          = #U₁ * #V₁ + #U₂ * #V₂ + (#U₁ * #V₂ + #U₂ * #V₁) := by
        rw [cU, cV]; push_cast; ring
      rw [e, e1, e2, e3]
      linarith

end BDIM
