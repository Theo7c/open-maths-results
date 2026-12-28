import TORNIL.Lengths

/-! Characteristic `p`: over the finite field `ZMod p` it is enough that `T` is onto. -/

namespace TORNIL
open Module

theorem core_charP (p : ℕ) [Fact p.Prime] {K r r1 b : ℕ} (hr : r1 < r) (hb : 2 ≤ b) (hK : b ≤ K) :
    ∃ y : ℕ → W (ZMod p) r (len K r1 b), (∀ l, y l ∈ Lev (ZMod p) r (len K r1 b) 1) ∧
      ∃ s, 0 < s ∧ opT y ^ s = 1 := by
  set k := len K r1 b with hkdef
  let F := ZMod p
  let y : ℕ → W F r k := fun l =>
    if l < r1 then v F (l + 1) 1 else if l + 1 = r then v F 0 1 else 0
  have h2 : ∀ l, l ≤ r1 → 2 ≤ k l := by
    intro l hl
    rcases hl.eq_or_lt with rfl | hl
    · rw [hkdef, len_eq]; exact hb
    · rw [hkdef, len_lt hl]; omega
  have h1 : ∀ l, r1 < l → k l = 1 := fun l hl => by rw [hkdef, len_gt hl]
  have hpos : ∀ l, 1 ≤ k l := fun l => by
    rcases le_or_gt l r1 with h | h
    · have := h2 l h; omega
    · rw [h1 l h]
  refine ⟨y, fun l => ?_, ?_⟩
  · simp only [y]; split_ifs
    · exact v_mem_Lev le_rfl
    · exact v_mem_Lev le_rfl
    · exact zero_mem _
  have hx : ∀ l, l ≤ r1 → v F l 0 ∈ LinearMap.range (opT y) := fun l hl => by
    have := h2 l hl
    exact ⟨v F l (k l - 1), T_last (by omega) (by omega) (by omega)⟩
  have hsurj : LinearMap.range (opT y) = ⊤ := by
    refine top_v _ fun l j hl hj => ?_
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rcases le_or_gt l r1 with h | h
        · exact hx l h
        · refine ⟨v F (l - 1) 0, ?_⟩
          rw [T_x (by omega) (hpos _), show l - 1 + 1 = l by omega]
          simp [y, show ¬ l - 1 < r1 by omega, show l - 1 + 1 ≠ r by omega]
      · obtain rfl : j = 1 := by omega
        have hl1 : l ≤ r1 := by
          by_contra h; have := h1 l (by omega); omega
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · refine ⟨v F (r - 1) 0, ?_⟩
          rw [T_x (by omega) (hpos _), show r - 1 + 1 = r by omega, v_of_le (by omega)]
          simp [y, show ¬ r - 1 < r1 by omega, show r - 1 + 1 = r by omega]
        · have h3 : opT y (v F (l - 1) 0) = v F l 0 + v F l 1 := by
            rw [T_x (by omega) (hpos _), show l - 1 + 1 = l by omega]
            simp [y, show l - 1 < r1 by omega, show l - 1 + 1 = l by omega]
          have := sub_mem (⟨_, h3⟩ : v F l 0 + v F l 1 ∈ LinearMap.range (opT y)) (hx l hl1)
          rwa [add_sub_cancel_left] at this
    · refine ⟨v F l (j - 1), ?_⟩
      rw [T_w hl (by omega) (by omega), show j - 1 + 1 = j by omega]
  have hunit : IsUnit (opT y) :=
    (LinearMap.isUnit_iff_range_eq_top _).2 hsurj
  have : Finite (End F (W F r k)) := DFunLike.finite _
  obtain ⟨U, hU⟩ := hunit
  obtain ⟨s, hs, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite U)
  refine ⟨s, hs, ?_⟩
  rw [← hU, ← Units.val_pow_eq_pow_val, h, Units.val_one]
end TORNIL
