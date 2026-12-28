import BDIM.Area
import BDIM.Count

/-! # Lemma 7.4 with the counting step built in: `d` comparisons -/

namespace BDIM

open Finset

/-- If on `U × V` the relation `R` is a function of `d` comparisons, and every rectangle of
`U × V` inside `R` has area at most `K`, then `R` has few pairs in `U × V`. -/
theorem refine_bound {X : Type*} (R : X → X → Prop) {α K : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hk : 2 ≤ kap α) :
    ∀ (d : ℕ) (L : Fin d → LinearOrder X) (φ : (Fin d → Prop) → Prop) (U V : Finset X),
      (∀ a ∈ U, ∀ b ∈ V, (R a b ↔ φ fun i => (L i).le a b)) →
      (∀ U' ⊆ U, ∀ V' ⊆ V, (∀ a ∈ U', ∀ b ∈ V', R a b) → (#U' : ℝ) * #V' ≤ K) →
      cnt R U V * K ^ (α - 1) ≤ kap α ^ d * ((#U : ℝ) * #V) ^ α := by
  intro d
  induction d with
  | zero =>
    intro L φ U V h hR
    have h0 : (0 : ℝ) ≤ kap α ^ 0 * ((#U : ℝ) * #V) ^ α := by positivity
    by_cases hp : φ fun i => i.elim0
    · have all : ∀ a ∈ U, ∀ b ∈ V, R a b := fun a ha b hb =>
        (h a ha b hb).2 (by convert hp using 1)
      have hm := hR U Subset.rfl V Subset.rfl all
      rw [cnt_all R U V all]
      have hm0 : (0 : ℝ) ≤ (#U : ℝ) * #V := by positivity
      rcases hm0.eq_or_lt with e | hpos
      · rw [← e] at h0 ⊢; simpa using h0
      · calc (#U : ℝ) * #V * K ^ (α - 1) ≤ (#U : ℝ) * #V * ((#U : ℝ) * #V) ^ (α - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hpos hm (by linarith)) hm0
          _ = kap α ^ 0 * ((#U : ℝ) * #V) ^ α := by
              rw [Real.rpow_sub_one hpos.ne', pow_zero, one_mul, mul_div_cancel₀ _ hpos.ne']
    · have none : ∀ a ∈ U, ∀ b ∈ V, ¬ R a b := fun a ha b hb hr =>
        hp (by convert (h a ha b hb).1 hr using 1)
      rw [cnt_none R U V none, zero_mul]; exact h0
  | succ d ih =>
    intro L φ U V h hR
    have key := @area X (L 0) α (kap α ^ d) hα hα1 hk (by positivity)
      (fun U V => cnt R U V * K ^ (α - 1))
      (fun U U₁ U₂ V h e => by simp only [cnt_row R U U₁ U₂ V h e, add_mul])
      (fun U V V₁ V₂ h e => by simp only [cnt_col R U V V₁ V₂ h e, add_mul]) U V
      (fun U' hU V' hV hm => by
        have sub : ∀ U'' ⊆ U', ∀ V'' ⊆ V', (∀ a ∈ U'', ∀ b ∈ V'', R a b) →
            (#U'' : ℝ) * #V'' ≤ K := fun U'' h1 V'' h2 =>
          hR U'' (h1.trans hU) V'' (h2.trans hV)
        have go : ∀ c : Prop, (∀ a ∈ U', ∀ b ∈ V', ((L 0).le a b ↔ c)) →
            cnt R U' V' * K ^ (α - 1) ≤ kap α ^ d * ((#U' : ℝ) * #V') ^ α := by
          intro c hc
          refine ih (fun i => L i.succ) (fun v => φ (Fin.cons c v)) U' V' ?_ sub
          intro a ha b hb
          rw [h a (hU ha) b (hV hb)]
          have : (fun i => (L i).le a b)
              = (Fin.cons c fun i : Fin d => (L i.succ).le a b : Fin (d + 1) → Prop) := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · exact propext (hc a ha b hb)
            · rfl
          rw [this]
        rcases hm with hm | hm
        · exact go True fun a ha b hb => iff_true_intro (hm a ha b hb)
        · exact go False fun a ha b hb => iff_false_intro (hm a ha b hb))
      #U U Subset.rfl V Subset.rfl le_rfl
    rw [pow_succ', mul_assoc]
    exact key

end BDIM
