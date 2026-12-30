import WidomJulia.Bound

/-! The statement in terms of `c`: every `0 < |c| ≤ 0.096`. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

lemma exists_mu {c : ℂ} (h0 : 0 < ‖c‖) (h1 : ‖c‖ ≤ 0.096) :
    ∃ μ : ℂ, cmu μ = c ∧ 0 < ‖μ‖ ∧ ‖μ‖ < √3 / 8 := by
  obtain ⟨s, hs, hre⟩ : ∃ s : ℂ, s ^ 2 = 1 - 4 * c ∧ 0 ≤ s.re := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
    rcases le_total 0 s.re with h | h
    · exact ⟨s, hs, h⟩
    · exact ⟨-s, by rw [neg_sq, hs], by simpa using h⟩
  have hc : cmu (1 - s) = c := by rw [cmu]; linear_combination (-1 / 4 : ℂ) * hs
  have hprod : ‖1 - s‖ * ‖1 + s‖ = 4 * ‖c‖ := by
    rw [← norm_mul, show (1 - s) * (1 + s) = 4 * c by linear_combination -hs, norm_mul]
    norm_num
  have hle : ‖1 - s‖ ≤ ‖1 + s‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  have h2 : 2 - ‖1 - s‖ ≤ ‖1 + s‖ := by
    have := norm_add_le (1 - s) (1 + s)
    rw [show (1 - s) + (1 + s) = 2 by ring, Complex.norm_ofNat] at this
    linarith
  have h3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨1 - s, hc, ?_, ?_⟩
  · refine norm_pos_iff.2 fun h => ?_
    rw [h] at hc
    rw [← hc] at h0
    simp [cmu] at h0
  · set t := ‖1 - s‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have h4 : t * t ≤ 0.384 := by nlinarith
    have h5 : t * (2 - t) ≤ 0.384 := by nlinarith
    have h6 : t < 1 := by nlinarith
    have h7 : t < 0.2165 := by
      by_contra h
      push Not at h
      nlinarith
    linarith

/-- **The quadratic part of the public claim.** For every `c` with `0 < |c| ≤ 0.096` the Julia set
of `z² + c` is a Jordan curve, of logarithmic capacity `1`, and one margin `ε > 0` works for all its
Widom factors `W_n`, `n ≥ 1`. -/
theorem quadratic_c {c : ℂ} (h0 : 0 < ‖c‖) (h1 : ‖c‖ ≤ 0.096) :
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = julia (quad c)) ∧
    logCap (julia (quad c)) = 1 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1 + ε) ≤ widom n (julia (quad c)) := by
  obtain ⟨μ, rfl, hμ0, hμ1⟩ := exists_mu h0 h1
  obtain ⟨hJ, hcap, hW⟩ := quadratic hμ0 hμ1
  have hm : 0 < ‖μ‖ ^ 2 / 6 * (√3 / 8 - ‖μ‖) ^ 2 :=
    mul_pos (by positivity) (pow_pos (by linarith) 2)
  set x := ‖μ‖ ^ 2 / 6 * (√3 / 8 - ‖μ‖) ^ 2
  have hs : 1 < √(1 + x) := by rw [Real.lt_sqrt zero_le_one]; linarith
  refine ⟨hJ, hcap, √(1 + x) - 1, by linarith, fun n hn => ?_⟩
  have h := hW n hn
  rw [add_sub_cancel]
  by_contra hcon
  push Not at hcon
  have h2 := ENNReal.pow_lt_pow_left two_ne_zero hcon
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)] at h2
  exact absurd h (not_le.2 h2)

end WidomJulia

#print axioms WidomJulia.quadratic_c
