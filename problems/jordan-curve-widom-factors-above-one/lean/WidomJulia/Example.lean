import WidomJulia.Hyper
import WidomJulia.Quad

/-! The hypotheses of `hyperbolic` can be met: every `z² + c` of the quadratic theorem has them. -/

open Set Filter Topology MeasureTheory Polynomial Bornology

namespace WidomJulia

lemma logCap_unit : logCap (Metric.sphere (0 : ℂ) 1) = 1 := by
  have h := RUBIN55.capOne 0 0 id (by simp) (by simp) continuousOn_id differentiableOn_id
    (injOn_id _)
  have e : (id '' {w : ℂ | ‖w‖ = 1}) = Metric.sphere (0 : ℂ) 1 := by
    rw [image_id]; ext; simp
  rw [e] at h
  rw [← cap_eq_logCap Metric.isBounded_sphere, h]

/-- A circle of capacity one has first Widom factor at most one. -/
lemma widom_circle {a : ℂ} {r : ℝ} (h : logCap (Metric.sphere a r) = 1) :
    widom 1 (Metric.sphere a r) ≤ 1 := by
  have hr : r ≤ 1 := by
    rcases le_or_gt r 0 with h0 | h0
    · linarith
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have e : aff r a '' Metric.sphere (0 : ℂ) 1 = Metric.sphere a r := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        rw [mem_sphere_iff_norm, aff, add_sub_cancel_right, norm_mul, hz, mul_one,
          Complex.norm_real, Real.norm_of_nonneg h0.le]
      · intro hw
        rw [mem_sphere_iff_norm] at hw
        refine ⟨(w - a) / r, ?_, by rw [aff]; field_simp; ring⟩
        rw [mem_sphere_zero_iff_norm, norm_div, hw, Complex.norm_real, Real.norm_of_nonneg h0.le,
          div_self h0.ne']
    have h1 := cap_aff_ge (α := (r : ℂ)) (β := a) hrc
      (Metric.isBounded_sphere (x := (0 : ℂ)) (r := 1))
    rw [e, cap_eq_logCap Metric.isBounded_sphere, cap_eq_logCap Metric.isBounded_sphere, logCap_unit,
      h, mul_one, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0.le,
      ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h1
  rw [widom, h, one_pow, div_one]
  refine iInf_le_of_le (X - C a) (iInf_le_of_le (monic_X_sub_C a)
    (iInf_le_of_le (natDegree_X_sub_C a) (iSup₂_le fun z hz => ?_)))
  rw [mem_sphere_iff_norm] at hz
  rw [eval_sub, eval_X, eval_C, ← ofReal_norm, hz, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hr

/-- All the hypotheses of `hyperbolic` hold for `z² + c`, `0 < |c| ≤ 0.096`. -/
theorem hyperbolic_example {c : ℂ} (h0 : 0 < ‖c‖) (h1 : ‖c‖ ≤ 0.096) :
    2 ≤ (quad c).natDegree ∧ Disjoint (closure (postcrit (quad c))) (julia (quad c)) ∧
    IsConnected (julia (quad c)) ∧ ∀ (a : ℂ) (r : ℝ), julia (quad c) ≠ Metric.sphere a r := by
  obtain ⟨⟨γ, hγ, -, hγr⟩, hcap, ε, hε, hW⟩ := quadratic_c h0 h1
  obtain ⟨μ, rfl, hμ0, hμ1⟩ := exists_mu h0 h1
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have hμ : ‖μ‖ < 1 / 4 := by linarith
  refine ⟨by rw [quad, natDegree_X_pow_add_C], ?_, ?_, fun a r hs => ?_⟩
  · -- the critical orbit stays in a small disc inside the filled Julia set
    have key : ∀ n : ℕ, ‖(fun x => (quad (cmu μ)).eval x)^[n] 0 - μ / 2‖ ≤ ‖μ‖ / 2 := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id, zero_sub, norm_neg, norm_div, Complex.norm_ofNat]
        exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set u := (fun x => (quad (cmu μ)).eval x)^[n] 0
        have e : (quad (cmu μ)).eval u - μ / 2 = (u - μ / 2) * ((u - μ / 2) + μ) := by
          rw [quad_eval, cmu]; ring
        rw [e, norm_mul]
        have h1 : ‖(u - μ / 2) + μ‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
        exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans ih
    have hsub : closure (postcrit (quad (cmu μ))) ⊆ Metric.closedBall (μ / 2) (‖μ‖ / 2) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      rintro _ ⟨k, n, hk, rfl⟩
      have hk0 : k = 0 := by simpa [quad] using hk
      rw [hk0, mem_closedBall_iff_norm]
      exact key (n + 1)
    refine Set.disjoint_left.2 fun z hz hzJ => hzJ.2 ?_
    refine interior_maximal (disc_filled (by linarith : ‖μ‖ < 1)) Metric.isOpen_ball ?_
    exact Metric.closedBall_subset_ball (by linarith) (hsub hz)
  · rw [← hγr]; exact isConnected_range hγ
  · rw [hs] at hcap hW
    have h2 := (hW 1 le_rfl).trans (widom_circle hcap)
    rw [← ENNReal.ofReal_one] at h2
    have := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h2
    linarith

end WidomJulia

#print axioms WidomJulia.hyperbolic_example
