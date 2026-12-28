import BERGQ16.Involutive
import BERGQ16.Degenerate

/-! # Theorems B and T when `dim A₀ ≤ dim N`
`N` is the square-zero part of the degenerate algebra `A₁`. Covers every infinite-dimensional `A₁`. -/
namespace BERGQ16
open Cardinal
universe u
variable {k A₁ A₂ A₀ : Type u} [Field k] [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
  [Ring A₀] [Algebra k A₀]

/-- `W ⊆ N` with an embedding `μ₁` in `T`; the products `μ₁ w * μ₁ w'` generate a copy of `A₀`. -/
theorem embeds_of_pairs [Nontrivial A₁] [Nontrivial A₂] {α β : A₁ →ₗ[k] k} (h : IsDeg α β)
    (h₂ : Involutive k A₂) {W T : Type u} [AddCommGroup W] [Module k W] [Ring T] [Algebra k T] [Nontrivial T]
    (i : W →ₗ[k] nil α β) (hi : Function.Injective i) (μ₁ : W →ₗ[k] T) (hμ₁ : Function.Injective μ₁)
    (g : A₀ →ₐ[k] T) (hg : Function.Injective g)
    (hgen : ∀ a, g a ∈ Algebra.adjoin k {z | ∃ w w', z = μ₁ w * μ₁ w'}) :
    EmbedsInGenerated k A₁ A₂ A₀ := by
  obtain ⟨T', _, _, j, μ, hj, hμ, hw⟩ := exists_extend i hi μ₁ hμ₁
  have : Nontrivial T' := hj.nontrivial
  obtain ⟨ν, -, hν, hν', -⟩ := exists_nu h μ
  let d : T →ₐ[k] Matrix (Fin 2) (Fin 2) T' := (Matrix.scalarAlgHom (Fin 2) k).comp j
  have hd : ∀ x, d x = !![j x, 0; 0, j x] := fun x => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hdi : Function.Injective d := fun x y e => hj (by
    have := congrFun (congrFun e 0) 0
    simpa [hd] using this)
  refine embeds_of_evenWords (triRep h ν hν) (triRep_injective h ν hν fun m hm h0 => ?_)
    !![0, 0; 1, 0] h₂ (d.comp g) (hdi.comp hg) fun a => ?_
  · exact congrArg Subtype.val (hμ ((hν' ⟨m, hm⟩).symm.trans (h0.trans (map_zero μ).symm)))
  · have key : (Algebra.adjoin k {z | ∃ w w', z = μ₁ w * μ₁ w'}).map d ≤
        evenWords (triRep h ν hν) !![0, 0; 1, 0] := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨w, w', rfl⟩, rfl⟩
      have hb : ∀ w, br !![0, 0; 1, 0] (triRep h ν hν (i w)) = !![-j (μ₁ w), 0; 0, j (μ₁ w)] := fun w => by
        have hn := mem_nil.1 (i w).2
        rw [triRep_apply, hn.1, hn.2, hν', hw]
        ext a b; fin_cases a <;> fin_cases b <;> simp [br]
      refine Algebra.subset_adjoin ⟨i w, i w', ?_⟩
      rw [hb, hb, hd]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact key ⟨g a, hgen a, rfl⟩

/-- Theorems B and T for `dim A₀ ≤ dim N`. -/
theorem embeds_of_rank_le_nil [Nontrivial A₁] [Nontrivial A₂] [Nontrivial A₀] {α β : A₁ →ₗ[k] k}
    (h : IsDeg α β) (h₂ : Involutive k A₂) (hr : Module.rank k A₀ ≤ Module.rank k (nil α β)) :
    EmbedsInGenerated k A₁ A₂ A₀ := by
  obtain ⟨i, hi⟩ := rank_le_iff_exists_linearMap.1 hr
  exact embeds_of_pairs h h₂ i hi LinearMap.id (fun _ _ h => h) (.id k A₀) (fun _ _ h => h)
    fun a => Algebra.subset_adjoin ⟨a, 1, by simp⟩

/-- Theorems B and T for infinite-dimensional `A₁` and `dim A₀ ≤ dim A₁`. -/
theorem embeds_of_infinite [Nontrivial A₁] [Nontrivial A₂] [Nontrivial A₀] {α β : A₁ →ₗ[k] k}
    (h : IsDeg α β) (h₂ : Involutive k A₂) (hi : ℵ₀ ≤ Module.rank k A₁)
    (hr : Module.rank k A₀ ≤ Module.rank k A₁) : EmbedsInGenerated k A₁ A₂ A₀ := by
  refine embeds_of_rank_le_nil h h₂ (hr.trans ?_)
  have h1 := rank_le_nil α β
  have h2 : ℵ₀ ≤ Module.rank k (nil α β) := by
    by_contra hc
    exact absurd (hi.trans h1) (not_le.2 (Cardinal.add_lt_aleph0 (Cardinal.ofNat_lt_aleph0) (not_le.1 hc)))
  refine h1.trans (Cardinal.add_eq_right h2 ?_).le
  exact (Cardinal.ofNat_lt_aleph0).le.trans h2

end BERGQ16
