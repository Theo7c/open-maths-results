import CCExt.Descent

/-! # The theorem -/

open Finset

namespace CCExt

universe u

/-- CC-EXT, exactly as stated in `Statement.lean`. -/
theorem main : MainStatement.{u} := by
  classical
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ : 0 < gamma k := by unfold gamma; positivity
  have h9 : (9 : ℝ) ^ (k - 1) * gamma k ≤ 1 / 180 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    unfold gamma
    rw [Nat.add_sub_cancel, pow_succ]
    apply le_of_eq; field_simp; norm_num
  obtain ⟨n₀, h₀⟩ := descent.{u} hk1 hγ (k - 1) (gamma k) (1 / (2 * k)) le_rfl h9 (by positivity)
  refine ⟨max n₀ 2, ?_⟩
  intro V _ _ hn hdist
  by_contra hcon
  push Not at hcon
  have hn2 : 2 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hn2' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  have hfin : (distances V).Finite := by
    refine (Set.finite_range fun e : V × V => dist e.1 e.2).subset ?_
    rintro d ⟨a, b, _, rfl⟩; exact ⟨(a, b), rfl⟩
  set D := hfin.toFinset with hDdef
  have hDk : D.card ≤ k := by rwa [hDdef, ← Set.ncard_eq_toFinset_card _ hfin]
  have hD : ∀ a b : V, a ≠ b → dist a b ∈ D := fun a b hab =>
    hfin.mem_toFinset.2 ⟨a, b, hab, rfl⟩
  have hDpos : ∀ e ∈ D, 0 < e := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := hfin.mem_toFinset.1 he
    exact dist_pos.2 hab
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  -- the most frequent distance
  obtain ⟨d, hd, hmax⟩ := exists_max_image D
    (fun d => ((univ : Finset V).offDiag.filter fun e => dist e.1 e.2 = d).card) ⟨_, hD u v huv⟩
  have h1 := card_le_real (s := (univ : Finset V).offDiag) (t := D) (f := fun e => dist e.1 e.2)
    (c := ((univ : Finset V).offDiag.filter fun e => dist e.1 e.2 = d).card)
    (fun e he => hD _ _ (mem_offDiag.1 he).2.2) (fun y hy => by exact_mod_cast hmax y hy)
  have h2 : ((univ : Finset V).offDiag.filter fun e => dist e.1 e.2 = d).card ≤
      (pairsAt (univ : Finset V) d).card := by
    apply card_le_card
    intro e he
    exact mem_pairsAt.2 ⟨mem_univ _, mem_univ _, (mem_filter.1 he).2⟩
  have h2 : (((univ : Finset V).offDiag.filter fun e => dist e.1 e.2 = d).card : ℝ) ≤
      (pairsAt (univ : Finset V) d).card := by exact_mod_cast h2
  have h3 : ((univ : Finset V).offDiag.card : ℝ) =
      (Fintype.card V : ℝ) * Fintype.card V - Fintype.card V := by
    rw [offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [h3] at h1
  have hDk' : (D.card : ℝ) ≤ k := by exact_mod_cast hDk
  have h4 : 1 / (2 * (k : ℝ)) * ((univ : Finset V).card : ℝ) ^ 2 ≤
      (pairsAt (univ : Finset V) d).card := by
    rw [card_univ, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have h5 : (D.card : ℝ) * ((univ : Finset V).offDiag.filter fun e => dist e.1 e.2 = d).card ≤
        k * (pairsAt (univ : Finset V) d).card := by gcongr
    nlinarith
  obtain ⟨X, _, hX, hXc⟩ := sphere ⟨u, mem_univ u⟩ h4
  refine h₀ V ((le_max_left _ _).trans hn) D hDk' hDpos hD hcon.le X d (hDpos d hd) hX ?_ ?_
  · have : (D.filter (· < d)).card < D.card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset (filter_subset _ _)]
      exact ⟨d, hd, by simp⟩
    omega
  · rw [card_univ] at hXc
    simpa using hXc

/-- `STATEMENT.md`, target theorem, with existential constants. -/
theorem exists_gamma (k : ℕ) (hk : 1 ≤ k) : ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ,
    ∀ (V : Type u) [MetricSpace V] [Fintype V], n₀ ≤ Fintype.card V → (distances V).ncard ≤ k →
      (Fintype.card V : ℝ) ^ (1 + γ) ≤ ((lines V).ncard : ℝ) :=
  ⟨gamma k, by unfold gamma; positivity, main k hk⟩

/-- `STATEMENT.md`, consequence: the Chen–Chvátal conclusion for all large spaces with at most
`k` distances. -/
theorem chen_chvatal_large (k : ℕ) (hk : 1 ≤ k) : ∃ n₀ : ℕ,
    ∀ (V : Type u) [MetricSpace V] [Fintype V], n₀ ≤ Fintype.card V → (distances V).ncard ≤ k →
      (∃ a b : V, a ≠ b ∧ line a b = Set.univ) ∨ Fintype.card V ≤ (lines V).ncard := by
  obtain ⟨n₀, h⟩ := main.{u} k hk
  refine ⟨max n₀ 1, fun V _ _ hn hd => Or.inr ?_⟩
  have h1 := h V ((le_max_left _ _).trans hn) hd
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
  have h2 : (Fintype.card V : ℝ) ^ (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + gamma k) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by unfold gamma; linarith [show (0 : ℝ) < 1 / (20 * 9 ^ k) by positivity])
  rw [Real.rpow_one] at h2
  exact_mod_cast h2.trans h1

end CCExt

#print axioms CCExt.main
#print axioms CCExt.exists_gamma
#print axioms CCExt.chen_chvatal_large
