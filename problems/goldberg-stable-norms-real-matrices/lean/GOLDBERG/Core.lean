import GOLDBERG.Defs

/-! # The part of the resolvent bound that uses only the real axis -/

namespace GOLDBERG

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {δ : ℝ} {A : V →L[ℝ] V}

theorem le_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

/-- `z` far to the right of 1: use the real point `x`. -/
theorem core_far (hδ : 0 < δ)
    (H : ∀ s : ℝ, 1 < |s| → ∀ v : V, δ * (|s| - 1) * ‖v‖ ≤ ‖s • v - A v‖)
    {x η d U : ℝ} (hη : 0 ≤ η) (hd : 0 < d) (hηd : η ≤ d) (hc : d / 4 ≤ x - 1)
    {v1 v2 u1 : V} (h1 : u1 = x • v1 - η • v2 - A v1) (hu1 : ‖u1‖ ≤ U) :
    δ * d * ‖v1‖ ≤ 12 * d * ‖v2‖ + 4 * U := by
  have hx1 : 1 < x := by linarith
  have e := H x (by rwa [abs_of_pos (by linarith)]) v1
  rw [abs_of_pos (by linarith : (0 : ℝ) < x)] at e
  have e1 : x • v1 - A v1 = u1 + η • v2 := by rw [h1]; module
  have e2 : ‖u1 + η • v2‖ ≤ U + d * ‖v2‖ := by
    refine (norm_add_le _ _).trans (add_le_add hu1 ?_)
    rw [norm_smul, Real.norm_of_nonneg hη]; gcongr
  rw [e1] at e
  have e3 : δ * (d / 4) * ‖v1‖ ≤ δ * (x - 1) * ‖v1‖ := by gcongr
  have e4 : 0 ≤ d * ‖v2‖ := by positivity
  linarith

/-- `z` near the vertical line through 1: use the real point `1 + d`. -/
theorem core_near (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (H : ∀ s : ℝ, 1 < |s| → ∀ v : V, δ * (|s| - 1) * ‖v‖ ≤ ‖s • v - A v‖)
    {x η d a : ℝ} (hη : 0 ≤ η) (hd : 0 < d) (hηd : η ≤ d) (hη2 : d / 2 ≤ η)
    (ha : 1 + d = x + a) (ha0 : 0 ≤ a) (ha2 : a ≤ 2 * d) (haη : a ^ 2 + η ^ 2 = 2 * d * a)
    {v1 v2 u1 u2 : V} (h1 : u1 = x • v1 - η • v2 - A v1) (h2 : u2 = η • v1 + x • v2 - A v2) :
    δ * d * ‖v1‖ ≤ 12 * d * ‖v2‖ + 4 * (‖u1‖ + ‖u2‖) := by
  have e := H (1 + d) (by rw [abs_of_pos (by linarith)]; linarith) (η • v1 + a • v2)
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + d)] at e
  have e1 : (1 + d) • (η • v1 + a • v2) - A (η • v1 + a • v2)
      = (2 * d * a) • v2 + η • u1 + a • u2 := by
    rw [ha, ← haη, h1, h2, map_add, map_smul, map_smul]
    module
  have e2 : ‖(2 * d * a) • v2 + η • u1 + a • u2‖
      ≤ 4 * d ^ 2 * ‖v2‖ + 2 * d * (‖u1‖ + ‖u2‖) := by
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hη, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg (by positivity)]
    have t0 : 2 * d * a ≤ 2 * d * (2 * d) := by gcongr
    have t1 : 2 * d * a * ‖v2‖ ≤ 2 * d * (2 * d) * ‖v2‖ := by gcongr
    have t2 : η * ‖u1‖ ≤ 2 * d * ‖u1‖ := by gcongr; linarith
    have t3 : a * ‖u2‖ ≤ 2 * d * ‖u2‖ := by gcongr
    linarith
  rw [e1] at e
  have e3 : δ * ‖η • v1 + a • v2‖ ≤ 4 * d * ‖v2‖ + 2 * (‖u1‖ + ‖u2‖) := by
    apply le_of_mul_le_mul_left _ hd
    have := e.trans e2
    linarith
  have e4 : η * ‖v1‖ ≤ ‖η • v1 + a • v2‖ + a * ‖v2‖ := by
    have h := norm_sub_le (η • v1 + a • v2) (a • v2)
    rwa [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_of_nonneg hη,
      Real.norm_of_nonneg ha0] at h
  have t1 : d / 2 * ‖v1‖ ≤ η * ‖v1‖ := by gcongr
  have t2 : a * ‖v2‖ ≤ 2 * d * ‖v2‖ := by gcongr
  have e6 : δ * (d / 2 * ‖v1‖) ≤ δ * (‖η • v1 + a • v2‖ + 2 * d * ‖v2‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have e7 : δ * (2 * d * ‖v2‖) ≤ 1 * (2 * d * ‖v2‖) := by gcongr
  linarith

/-- The replacement for Steps 2 and 3: the larger part `v1` is controlled by `v2` and the
bound on the real axis. -/
theorem core (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (H : ∀ s : ℝ, 1 < |s| → ∀ v : V, δ * (|s| - 1) * ‖v‖ ≤ ‖s • v - A v‖)
    {x η m : ℝ} (hx : 0 ≤ x) (hη : 0 ≤ η) (hm : 1 < m) (hm2 : m ^ 2 = x ^ 2 + η ^ 2)
    {v1 v2 u1 u2 : V} (h1 : u1 = x • v1 - η • v2 - A v1) (h2 : u2 = η • v1 + x • v2 - A v2)
    (hv : δ * (m - 1) * ‖v2‖ ≤ ‖u1‖ + ‖u2‖) :
    δ ^ 2 * (m - 1) * (‖v1‖ + ‖v2‖) ≤ 17 * (‖u1‖ + ‖u2‖) := by
  obtain ⟨d, hd0, hd2⟩ : ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 = (x - 1) ^ 2 + η ^ 2 :=
    ⟨Real.sqrt ((x - 1) ^ 2 + η ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨hxd1, hxd2⟩ := abs_le.1 (abs_le_of_sq_le_sq (by linarith [sq_nonneg η]) hd0 : |x - 1| ≤ d)
  have hηd : η ≤ d := le_of_sq_le (by linarith [sq_nonneg (x - 1)]) hd0
  have hmd : m - 1 ≤ d := by
    have : m ≤ 1 + d := le_of_sq_le (by linarith) (by linarith)
    linarith
  have hdp : 0 < d := by linarith
  have hs : δ * d * ‖v1‖ ≤ 12 * d * ‖v2‖ + 4 * (‖u1‖ + ‖u2‖) := by
    by_cases hc : d / 4 ≤ x - 1
    · exact core_far hδ H hη hdp hηd hc h1 (by linarith [norm_nonneg u2])
    · push Not at hc
      refine core_near (a := 1 + d - x) hδ hδ1 H hη hdp hηd ?_ (by ring) (by linarith)
        (by linarith) (by linear_combination -hd2) h1 h2
      apply le_of_sq_le _ hη
      rcases le_total x 1 with h | h
      · have := mul_nonneg hx (sub_nonneg.2 h)
        have : 1 < m ^ 2 := by nlinarith
        nlinarith
      · have : (x - 1) ^ 2 ≤ (d / 4) ^ 2 := by gcongr
        nlinarith
  have n2 := norm_nonneg v2
  generalize ‖u1‖ + ‖u2‖ = U at *
  generalize ‖v1‖ = a at *
  generalize ‖v2‖ = b at *
  have hk : 0 ≤ δ * (m - 1) := mul_nonneg hδ.le (by linarith)
  have hU0 : 0 ≤ U := (mul_nonneg hk n2).trans hv
  have e1 : δ * (m - 1) * (δ * d * a) ≤ δ * (m - 1) * (12 * d * b + 4 * U) :=
    mul_le_mul_of_nonneg_left hs hk
  have e2 : δ * (m - 1) ≤ 1 * d := mul_le_mul hδ1 hmd (by linarith) (by norm_num)
  have e3 : δ * (m - 1) * U ≤ 1 * d * U := mul_le_mul_of_nonneg_right e2 hU0
  have e4 : d * (δ * (m - 1) * b) ≤ d * U := mul_le_mul_of_nonneg_left hv hd0
  have e5 : d * (δ ^ 2 * (m - 1) * a) ≤ d * (16 * U) := by linarith
  have e6 := le_of_mul_le_mul_left e5 hdp
  have e7 : δ * (δ * (m - 1) * b) ≤ 1 * U := mul_le_mul hδ1 hv (mul_nonneg hk n2) (by norm_num)
  linarith

/-- `core` without sign conditions on `x` and `η`. -/
theorem core' (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (H : ∀ s : ℝ, 1 < |s| → ∀ v : V, δ * (|s| - 1) * ‖v‖ ≤ ‖s • v - A v‖)
    {x η m : ℝ} (hm : 1 < m) (hm2 : m ^ 2 = x ^ 2 + η ^ 2)
    {v1 v2 u1 u2 : V} (h1 : u1 = x • v1 - η • v2 - A v1) (h2 : u2 = η • v1 + x • v2 - A v2)
    (hv : δ * (m - 1) * ‖v2‖ ≤ ‖u1‖ + ‖u2‖) :
    δ ^ 2 * (m - 1) * (‖v1‖ + ‖v2‖) ≤ 17 * (‖u1‖ + ‖u2‖) := by
  have H' : ∀ s : ℝ, 1 < |s| → ∀ v : V, δ * (|s| - 1) * ‖v‖ ≤ ‖s • v - (-A) v‖ := by
    intro s hs v
    have := H (-s) (by rwa [abs_neg]) v
    rw [abs_neg] at this
    refine this.trans_eq ?_
    rw [← norm_neg, neg_apply]; congr 1; module
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 η with hη | hη
  · exact core hδ hδ1 H hx hη hm hm2 h1 h2 hv
  · have := core (u1 := u1) (u2 := -u2) (v1 := v1) (v2 := -v2) (η := -η) hδ hδ1 H hx
      (by linarith) hm (by rw [hm2]; ring) (by rw [h1]; module)
      (by rw [h2, map_neg]; module) (by simpa using hv)
    simpa using this
  · have := core (u1 := -u1) (u2 := u2) (v1 := v1) (v2 := -v2) (η := η) (x := -x) hδ hδ1 H'
      (by linarith) hη hm (by rw [hm2]; ring)
      (by rw [h1, neg_apply]; module)
      (by rw [h2, map_neg, neg_apply]; module) (by simpa using hv)
    simpa using this
  · have := core (u1 := -u1) (u2 := -u2) (v1 := v1) (v2 := v2) (η := -η) (x := -x) hδ hδ1 H'
      (by linarith) (by linarith) hm (by rw [hm2]; ring)
      (by rw [h1, neg_apply]; module)
      (by rw [h2, neg_apply]; module) (by simpa using hv)
    simpa using this

end GOLDBERG
