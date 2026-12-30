import WidomJulia.Basin

/-! The critical point of `z² + c` has bounded orbit for `c = μ/2 - μ²/4`, `|μ| < 1`. -/

open Set Filter Polynomial Topology Metric

namespace WidomJulia

/-- A nonvanishing holomorphic function on a disc has a holomorphic logarithm. -/
lemma exists_log {a : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball a r))
    (h0 : ∀ z ∈ ball a r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball a r) ∧ ∀ z ∈ ball a r, Complex.exp (L z) = f z := by
  have ha : a ∈ ball a r := mem_ball_self hr
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball a r) :=
    (hf.deriv isOpen_ball).div hf h0
  obtain ⟨L, hLa, hL⟩ := hd.isExactOn_ball.with_val_at a (Complex.log (f a))
  refine ⟨L, fun z hz => (hL z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have hder : ∀ z ∈ ball a r, HasDerivAt (fun z => f z * Complex.exp (-L z)) 0 z := fun z hz => by
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    refine (h1.mul ((hL z hz).neg.cexp)).congr_deriv ?_
    have := h0 z hz
    field_simp
    ring
  have hc := (convex_ball a r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun z => f z * Complex.exp (-L z))
    (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      simpa using (hder z hz).hasFDerivAt.fderiv) hz ha
  have e : f a * Complex.exp (-L a) = 1 := by
    rw [hLa, Complex.exp_neg, Complex.exp_log (h0 a ha), mul_inv_cancel₀ (h0 a ha)]
  have hc2 : f z * Complex.exp (-L z) = 1 := hc.trans e
  rw [Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at hc2
  exact hc2.symm

/-- A holomorphic square root with prescribed value at the centre. -/
lemma exists_sqrt {a : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball a r))
    (h0 : ∀ z ∈ ball a r, f z ≠ 0) {s0 : ℂ} (hs : s0 ^ 2 = f a) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s a = s0 ∧ ∀ z ∈ ball a r, s z ^ 2 = f z := by
  obtain ⟨L, hL, hLf⟩ := exists_log hr hf h0
  have hsq : ∀ z ∈ ball a r, Complex.exp (L z / 2) ^ 2 = f z := fun z hz => by
    rw [← hLf z hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hd : DifferentiableOn ℂ (fun z => Complex.exp (L z / 2)) (ball a r) :=
    (hL.div_const 2).cexp
  have h1 : s0 ^ 2 = Complex.exp (L a / 2) ^ 2 := by rw [hs, hsq a (mem_ball_self hr)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact ⟨_, hd, h.symm, hsq⟩
  · exact ⟨fun z => -Complex.exp (L z / 2), hd.neg, h.symm, fun z hz => by
      rw [neg_sq, hsq z hz]⟩

/-- `z² + c` as a polynomial. -/
noncomputable def quad (c : ℂ) : ℂ[X] := X ^ 2 + C c

lemma quad_eval (c z : ℂ) : (quad c).eval z = z ^ 2 + c := by simp [quad]

/-- The parameter of the main cardioid with multiplier `μ`. -/
noncomputable def cmu (μ : ℂ) : ℂ := μ / 2 - μ ^ 2 / 4

lemma cmu_norm {μ : ℂ} (hμ : ‖μ‖ < 1) : ‖cmu μ‖ < 1 := by
  have h : ‖cmu μ‖ ≤ ‖μ / 2‖ + ‖μ ^ 2 / 4‖ := norm_sub_le _ _
  rw [norm_div, norm_div, norm_pow] at h
  norm_num at h
  nlinarith [norm_nonneg μ]

section
variable {μ : ℂ}

/-- The disc about the fixed point `μ/2` that is mapped into itself. -/
lemma disc_filled (_hμ : ‖μ‖ < 1) : ball (μ / 2) (1 - ‖μ‖) ⊆ filled (quad (cmu μ)) := by
  intro z hz
  have key : ∀ n : ℕ, ‖(fun x => (quad (cmu μ)).eval x)^[n] z - μ / 2‖ ≤ 1 - ‖μ‖ := by
    intro n
    induction n with
    | zero => rw [mem_ball, dist_eq_norm] at hz; exact hz.le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set u := (fun x => (quad (cmu μ)).eval x)^[n] z
      have e : (quad (cmu μ)).eval u - μ / 2 = (u - μ / 2) * ((u - μ / 2) + μ) := by
        rw [quad_eval, cmu]; ring
      rw [e, norm_mul]
      have h1 : ‖(u - μ / 2) + μ‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans ih
  refine mem_filled_iff.2 ⟨1 - ‖μ‖ + ‖μ / 2‖, fun n => ?_⟩
  have := norm_sub_norm_le ((fun x => (quad (cmu μ)).eval x)^[n] z) (μ / 2)
  linarith [key n]

/-- Points of modulus at least `2` move outwards. -/
lemma grow_two {c : ℂ} (hc : ‖c‖ < 1) (n : ℕ) :
    ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ ‖(fun x => (quad c).eval x)^[n] z‖ := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have h1 : ‖z‖ ≤ ‖(quad c).eval z‖ := by
      rw [quad_eval]
      have h2 := norm_sub_norm_le (z ^ 2) (-c)
      rw [sub_neg_eq_add, norm_neg, norm_pow] at h2
      nlinarith
    rw [Function.iterate_succ_apply]
    exact h1.trans (ih _ (hz.trans h1))

/-- Inverse branches at the fixed point, if the critical orbit is unbounded. -/
lemma exists_branch (hμ : ‖μ‖ < 1) (h0 : (0 : ℂ) ∉ filled (quad (cmu μ))) (n : ℕ) :
    ∃ (φ : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ φ (ball (μ / 2) (1 - ‖μ‖)) ∧ φ (μ / 2) = μ / 2 ∧
      (∀ z ∈ ball (μ / 2) (1 - ‖μ‖), (fun x => (quad (cmu μ)).eval x)^[n] (φ z) = z) ∧
      HasDerivAt φ a (μ / 2) ∧ μ ^ n * a = 1 := by
  have hr : 0 < 1 - ‖μ‖ := by linarith
  have hp : μ / 2 ∈ ball (μ / 2) (1 - ‖μ‖) := mem_ball_self hr
  induction n with
  | zero => exact ⟨id, 1, differentiableOn_id, rfl, fun z _ => rfl, hasDerivAt_id _, by simp⟩
  | succ n ih =>
    obtain ⟨φ, a, hφ, hφp, hinv, hder, ha⟩ := ih
    have hne : ∀ z ∈ ball (μ / 2) (1 - ‖μ‖), φ z - cmu μ ≠ 0 := fun z hz hzero => by
      have h1 : (quad (cmu μ)).eval 0 = φ z := by rw [quad_eval, sub_eq_zero.1 hzero]; ring
      have h2 := disc_filled hμ hz
      rw [← hinv z hz, iterate_mem_filled, ← h1, eval_mem_filled] at h2
      exact h0 h2
    obtain ⟨s, hs, hsp, hsq⟩ := exists_sqrt hr (hφ.sub_const (cmu μ)) hne (s0 := μ / 2)
      (by rw [hφp, cmu]; ring)
    have hsd := (hs.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
    refine ⟨s, deriv s (μ / 2), hs, hsp, fun z hz => ?_, hsd, ?_⟩
    · rw [Function.iterate_succ_apply]
      have : (quad (cmu μ)).eval (s z) = φ z := by rw [quad_eval, hsq z hz]; ring
      simp only [this]; exact hinv z hz
    · have h1 : HasDerivAt (fun z => s z ^ 2) a (μ / 2) := by
        refine (hder.sub_const (cmu μ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hp] with z hz using hsq z hz
      have h2 := h1.unique (hsd.fun_pow 2)
      rw [hsp] at h2
      rw [pow_succ, mul_assoc, ← ha, h2]; push_cast; ring

/-- Fatou's theorem for this family: the critical orbit is bounded. -/
theorem zero_mem_filled (hμ : ‖μ‖ < 1) : (0 : ℂ) ∈ filled (quad (cmu μ)) := by
  by_contra h0
  have hr : 0 < 1 - ‖μ‖ := by linarith
  set r := 1 - ‖μ‖ with hrd
  have hμ0 : 0 < ‖μ‖ := by
    rw [norm_pos_iff]; rintro rfl
    exact h0 (disc_filled (μ := 0) (by simp) (by simp))
  have hbd : ∀ n : ℕ, (‖μ‖ ^ n)⁻¹ ≤ 2 / (r / 2) := fun n => by
    obtain ⟨φ, a, hφ, -, hinv, hder, ha⟩ := exists_branch hμ h0 n
    have hC : ∀ z ∈ ball (μ / 2) r, ‖φ z‖ ≤ 2 := fun z hz => by
      by_contra hcon
      have h1 := grow_two (cmu_norm hμ) n (φ z) (not_le.1 hcon).le
      rw [hinv z hz] at h1
      have h2 : ‖z‖ ≤ ‖z - μ / 2‖ + ‖μ / 2‖ := by simpa using norm_add_le (z - μ / 2) (μ / 2)
      rw [mem_ball, dist_eq_norm] at hz
      rw [norm_div] at h2; norm_num at h2
      linarith [not_le.1 hcon]
    have hsub : closedBall (μ / 2) (r / 2) ⊆ ball (μ / 2) r :=
      closedBall_subset_ball (by linarith)
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := μ / 2) (f := φ) (C := 2)
      (by linarith : 0 < r / 2) (hφ.diffContOnCl_ball hsub)
      fun z hz => hC z (hsub (sphere_subset_closedBall hz))
    rw [hder.deriv] at h1
    have h2 : ‖μ‖ ^ n * ‖a‖ = 1 := by rw [← norm_pow, ← norm_mul, ha, norm_one]
    rwa [inv_eq_of_mul_eq_one_right h2]
  have ht : Tendsto (fun n : ℕ => (‖μ‖ ^ n)⁻¹) atTop atTop := by
    simp only [← inv_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hμ0).2 hμ)
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (2 / (r / 2))).exists
  exact absurd (hbd n) (not_le.2 hn)

end
end WidomJulia

#print axioms WidomJulia.zero_mem_filled
