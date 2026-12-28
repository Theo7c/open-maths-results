import BERGQ16.Countable

/-! # Partial result: Question 16 when neither algebra is "good" -/
namespace BERGQ16
open Cardinal
universe u

/-- `paper-proof.md`, section 1: dimension at least 3, not degenerate, not `F₂³`. -/
def Good (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  3 ≤ Module.rank k A ∧ ¬ Degenerate k A ∧ ¬ (Nat.card k = 2 ∧ Nonempty (A ≃ₐ[k] (Fin 3 → k)))

variable {k A₁ A₂ A₀ : Type u} [Field k] [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
  [Ring A₀] [Algebra k A₀]

theorem nontrivial_of_rank {A : Type u} [Ring A] [Algebra k A] (h : 2 ≤ Module.rank k A) : Nontrivial A :=
  rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) h)

/-- Theorems B and T together: `A₁` degenerate of dimension at least 3, `A₂` involutive. -/
theorem theorem_BT [Nontrivial A₂] [Nontrivial A₀] (h₁ : Degenerate k A₁) (h3 : 3 ≤ Module.rank k A₁)
    (h₂ : Involutive k A₂) (h₀ : Module.rank k A₀ ≤ max ℵ₀ (Module.rank k A₁)) :
    EmbedsInGenerated k A₁ A₂ A₀ := by
  have : Nontrivial A₁ := nontrivial_of_rank (le_trans (by norm_num) h3)
  obtain ⟨α, β, h⟩ := h₁.isDeg h3
  rcases le_total ℵ₀ (Module.rank k A₁) with hi | hi
  · exact embeds_of_infinite h h₂ hi (by rwa [max_eq_right hi] at h₀)
  rw [max_eq_left hi] at h₀
  by_cases hab : α = β
  · subst hab
    refine countable_S h h₂ ?_ h₀
    have := h3.trans (rank_le_nil_self α)
    rw [show (3 : Cardinal) = 2 + 1 by norm_num, add_comm 1] at this
    exact (Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).1 this
  · refine countable_Tr h hab h₂ (fun h0 => ?_) h₀
    have := h3.trans (rank_le_nil α β)
    rw [h0, rank_bot, add_zero] at this
    norm_num at this

/-- Every algebra of dimension at least 2 that is not good is involutive. -/
theorem involutive_of_not_good {A : Type u} [Ring A] [Algebra k A] (h2 : 2 ≤ Module.rank k A)
    (h : ¬ Good k A) : Involutive k A := by
  by_cases h3 : 3 ≤ Module.rank k A
  · by_cases hd : Degenerate k A
    · obtain ⟨α, β, h⟩ := hd.isDeg h3
      refine h.involutive (or_iff_not_imp_right.2 fun h0 hab => ?_)
      have := h3.trans (rank_le_nil α β)
      rw [not_not.1 h0, rank_bot, add_zero] at this
      norm_num at this
    · obtain ⟨-, ⟨φ⟩⟩ : Nat.card k = 2 ∧ Nonempty (A ≃ₐ[k] (Fin 3 → k)) := by
        by_contra hc; exact h ⟨h3, hd, hc⟩
      refine involutive_of_idempotent (φ.symm ![1, 0, 0]) ?_ ?_ ?_
      · rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp
      · rw [Ne, map_eq_zero_iff _ φ.symm.injective]; intro h; simpa using congrFun h 0
      · rw [Ne, map_eq_one_iff _ φ.symm.injective]; intro h; simpa using congrFun h 1
  · refine involutive_of_rank_two (le_antisymm ?_ h2)
    have : Module.rank k A < 3 := not_le.1 h3
    rw [show (3 : Cardinal) = Order.succ 2 by
      rw [Cardinal.succ_eq_of_lt_aleph0 (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2))]; norm_num] at this
    exact Order.lt_succ_iff.1 this

theorem half [Nontrivial A₂] [Nontrivial A₀] (h3 : 3 ≤ Module.rank k A₁) (h₁ : ¬ Good k A₁)
    (h₂ : Involutive k A₂) (h₀ : Module.rank k A₀ ≤ max ℵ₀ (Module.rank k A₁)) :
    EmbedsInGenerated k A₁ A₂ A₀ := by
  by_cases hd : Degenerate k A₁
  · exact theorem_BT hd h3 h₂ h₀
  · obtain ⟨-, ⟨φ⟩⟩ : Nat.card k = 2 ∧ Nonempty (A₁ ≃ₐ[k] (Fin 3 → k)) := by
      by_contra hc; exact h₁ ⟨h3, hd, hc⟩
    refine countable_cube φ h₂ (h₀.trans (max_le le_rfl ?_))
    rw [φ.toLinearEquiv.rank_eq, rank_fin_fun]
    exact (Cardinal.natCast_lt_aleph0 (n := 3)).le

/-- **Partial result.** `Statement` with the extra hypothesis that neither `A₁` nor `A₂` is good. -/
theorem neither_good : ∀ (k A₁ A₂ A₀ : Type u) [Field k] [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring A₀] [Algebra k A₀] [Nontrivial A₀],
    ¬ Good k A₁ → ¬ Good k A₂ →
    2 ≤ Module.rank k A₁ → 2 ≤ Module.rank k A₂ → (3 ≤ Module.rank k A₁ ∨ 3 ≤ Module.rank k A₂) →
    Module.rank k A₀ ≤ max ℵ₀ (max (Module.rank k A₁) (Module.rank k A₂)) →
    EmbedsInGenerated k A₁ A₂ A₀ := by
  intro k A₁ A₂ A₀ _ _ _ _ _ _ _ _ g₁ g₂ r₁ r₂ h3 h₀
  have := nontrivial_of_rank r₁
  have := nontrivial_of_rank r₂
  rcases le_total (Module.rank k A₂) (Module.rank k A₁) with hle | hle
  · exact half (h3.elim id fun h => h.trans hle) g₁ (involutive_of_not_good r₂ g₂) (by rwa [max_eq_left hle] at h₀)
  · exact (half (h3.elim (fun h => h.trans hle) id) g₂ (involutive_of_not_good r₁ g₁)
      (by rwa [max_eq_right hle] at h₀)).symm

/-- Conditional: what is left of `Statement` is `W`, the case of a good algebra (Theorem W of the written proof), NOT proved here. -/
theorem statement_of_good
    (W : ∀ (k A₁ A₂ A₀ : Type u) [Field k] [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
      [Ring A₀] [Algebra k A₀] [Nontrivial A₀], Good k A₁ → 2 ≤ Module.rank k A₂ →
      Module.rank k A₀ ≤ max ℵ₀ (max (Module.rank k A₁) (Module.rank k A₂)) →
      EmbedsInGenerated k A₁ A₂ A₀) : Statement.{u} := by
  intro k A₁ A₂ A₀ _ _ _ _ _ _ _ _ r₁ r₂ h3 h₀
  by_cases g₁ : Good k A₁
  · exact W k A₁ A₂ A₀ g₁ r₂ h₀
  by_cases g₂ : Good k A₂
  · exact (W k A₂ A₁ A₀ g₂ r₁ (by rwa [max_comm (Module.rank k A₂)])).symm
  exact neither_good k A₁ A₂ A₀ g₁ g₂ r₁ r₂ h3 h₀

/-- The hypotheses of `neither_good` can hold: `A₁ = F₂³`, `A₂ = F₂²`, any `A₀` of countable dimension. -/
theorem example_F2 (A₀ : Type) [Ring A₀] [Algebra (ZMod 2) A₀] [Nontrivial A₀]
    (h : Module.rank (ZMod 2) A₀ ≤ ℵ₀) : EmbedsInGenerated (ZMod 2) (Fin 3 → ZMod 2) (Fin 2 → ZMod 2) A₀ := by
  refine neither_good _ _ _ _ (fun g => g.2.2 ⟨by simp, ⟨AlgEquiv.refl⟩⟩) (fun g => ?_) ?_ ?_ (.inl ?_)
    (h.trans (le_max_left _ _))
  · have := g.1
    rw [rank_fin_fun] at this
    norm_num at this
  all_goals rw [rank_fin_fun]; norm_num

end BERGQ16
#print axioms BERGQ16.neither_good
#print axioms BERGQ16.theorem_BT
#print axioms BERGQ16.statement_of_good
#print axioms BERGQ16.example_F2
