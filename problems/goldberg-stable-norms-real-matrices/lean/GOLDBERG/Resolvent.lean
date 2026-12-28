import GOLDBERG.Core

/-! # The resolvent bound, in a real inner product space -/

open scoped RealInnerProductSpace

namespace GOLDBERG

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The hypotheses of Theorem 2 on `S`; the eigenvalue condition is written with real and
imaginary parts: `X (v1 + i v2) = (α + i β) (v1 + i v2)`. -/
structure Good (S : Set (V →L[ℝ] V)) (δ : ℝ) : Prop where
  conv : Convex ℝ S
  ball : ∀ E, ‖E‖ ≤ δ → E ∈ S
  spec : ∀ X ∈ S, ∀ (α β : ℝ) (v1 v2 : V), 1 < α ^ 2 + β ^ 2 →
    X v1 = α • v1 - β • v2 → X v2 = β • v1 + α • v2 → v1 = 0 ∧ v2 = 0

variable {S : Set (V →L[ℝ] V)} {δ : ℝ} {A : V →L[ℝ] V}

/-- Any real perturbation moving `A` to the eigenvalue `x + iη` has size at least `δ (m-1)`. -/
theorem pert (h : Good S δ) (hδ : 0 < δ) (hA : A ∈ S) {x η m : ℝ} (hm : 1 < m)
    (hm2 : m ^ 2 = x ^ 2 + η ^ 2) {v1 v2 : V} (hv : ¬ (v1 = 0 ∧ v2 = 0)) (E : V →L[ℝ] V)
    (h1 : E v1 = x • v1 - η • v2 - A v1) (h2 : E v2 = η • v1 + x • v2 - A v2) :
    δ * (m - 1) ≤ ‖E‖ := by
  by_contra hlt
  push Not at hlt
  have hq : ‖E‖ / δ < m - 1 := by rw [div_lt_iff₀ hδ]; linarith
  have hq0 : 0 ≤ ‖E‖ / δ := by positivity
  obtain ⟨τ, hτ1, hτ2⟩ := exists_between hq
  have hτ : 0 < τ := lt_of_le_of_lt hq0 hτ1
  have hE : ‖τ⁻¹ • E‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hτ]
    rw [div_lt_iff₀ hδ] at hτ1
    exact hτ1.le
  set t : ℝ := (1 + τ)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have htt : t * (1 + τ) = 1 := inv_mul_cancel₀ (by positivity)
  have hX : t • A + (t * τ) • (τ⁻¹ • E) ∈ S :=
    h.conv hA (h.ball _ hE) ht0.le (by positivity) (by linarith)
  have hX' : t • A + (t * τ) • (τ⁻¹ • E) = t • (A + E) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hτ.ne', mul_one, smul_add]
  rw [hX'] at hX
  refine hv (h.spec _ hX (t * x) (t * η) v1 v2 ?_ ?_ ?_)
  · have : (t * x) ^ 2 + (t * η) ^ 2 = (t * m) ^ 2 := by rw [mul_pow t m, hm2]; ring
    rw [this]
    have : 1 < t * m := by
      calc 1 = t * (1 + τ) := htt.symm
        _ < t * m := by apply mul_lt_mul_of_pos_left _ ht0; linarith
    nlinarith
  · simp only [smul_apply, add_apply, h1]
    module
  · simp only [smul_apply, add_apply, h2]
    module

/-- Rank one map `w ↦ ⟨v,w⟩/|v|² u`. -/
noncomputable def rk (v u : V) : V →L[ℝ] V := (innerSL ℝ v).smulRight ((‖v‖ ^ 2)⁻¹ • u)

theorem rk_apply (v u w : V) : rk v u w = (⟪v, w⟫ * (‖v‖ ^ 2)⁻¹) • u := by
  simp [rk, smul_smul]

theorem rk_self {v : V} (hv : v ≠ 0) (u : V) : rk v u v = u := by
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [rk_apply, real_inner_self_eq_norm_sq, mul_inv_cancel₀ (by positivity), one_smul]

theorem rk_orth {v w : V} (h : ⟪v, w⟫ = 0) (u : V) : rk v u w = 0 := by
  rw [rk_apply, h]; simp

theorem norm_rk {v : V} (hv : v ≠ 0) (u : V) : ‖rk v u‖ = ‖u‖ / ‖v‖ := by
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [rk, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Lemma 1, real case. -/
theorem real_bound (h : Good S δ) (hδ : 0 < δ) (hA : A ∈ S) {s : ℝ} (hs : 1 < |s|) (v : V) :
    δ * (|s| - 1) * ‖v‖ ≤ ‖s • v - A v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := pert (x := s) (η := 0) (v1 := v) (v2 := 0) h hδ hA hs (by simp) (by simp [hv])
    (rk v (s • v - A v)) (by simp [rk_self hv]) (by simp)
  rwa [norm_rk hv, le_div_iff₀ hp] at this

/-- Lemma 1, complex case, after rotation. -/
theorem orth_bound (h : Good S δ) (hδ : 0 < δ) (hA : A ∈ S) {x η m : ℝ} (hm : 1 < m)
    (hm2 : m ^ 2 = x ^ 2 + η ^ 2) {v1 v2 : V} (ho : ⟪v1, v2⟫ = 0) (hle : ‖v2‖ ≤ ‖v1‖) :
    δ * (m - 1) * ‖v2‖ ≤ ‖x • v1 - η • v2 - A v1‖ + ‖η • v1 + x • v2 - A v2‖ := by
  by_cases hv : v2 = 0
  · simp only [hv, norm_zero, mul_zero]; positivity
  have hp : 0 < ‖v2‖ := norm_pos_iff.2 hv
  have hp1 : 0 < ‖v1‖ := hp.trans_le hle
  have hv1 : v1 ≠ 0 := norm_pos_iff.1 hp1
  have ho' : ⟪v2, v1⟫ = 0 := by rw [real_inner_comm]; exact ho
  have := pert h hδ hA hm hm2 (v1 := v1) (v2 := v2) (by simp [hv])
    (rk v1 (x • v1 - η • v2 - A v1) + rk v2 (η • v1 + x • v2 - A v2))
    (by simp [rk_self hv1, rk_orth ho']) (by simp [rk_self hv, rk_orth ho])
  rw [← le_div_iff₀ hp]
  refine this.trans ((norm_add_le _ _).trans ?_)
  rw [norm_rk hv1, norm_rk hv, add_div]
  gcongr

/-- A phase making real and imaginary part orthogonal, the real part being the larger. -/
theorem exists_phase (v1 v2 : V) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
    ⟪c • v1 - s • v2, s • v1 + c • v2⟫ = 0 ∧ ‖s • v1 + c • v2‖ ≤ ‖c • v1 - s • v2‖ := by
  set w : ℂ := ⟨‖v1‖ ^ 2 - ‖v2‖ ^ 2, 2 * ⟪v1, v2⟫⟩ with hw
  set θ := w.arg with hθ
  have hP : ‖w‖ * Real.cos θ = ‖v1‖ ^ 2 - ‖v2‖ ^ 2 := Complex.norm_mul_cos_arg w
  have hQ : ‖w‖ * Real.sin θ = 2 * ⟪v1, v2⟫ := Complex.norm_mul_sin_arg w
  set c := Real.cos (θ / 2) with hc
  set s := -Real.sin (θ / 2) with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs, neg_sq]; exact Real.cos_sq_add_sin_sq _
  have e1 : Real.cos θ = c ^ 2 - s ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    rw [this, Real.cos_two_mul', hc, hs]; ring
  have e2 : Real.sin θ = -(2 * s * c) := by
    have : θ = 2 * (θ / 2) := by ring
    rw [this, Real.sin_two_mul, hc, hs]; ring
  have hsc := Real.cos_sq_add_sin_sq θ
  refine ⟨c, s, hcs, ?_, ?_⟩
  · have : ⟪c • v1 - s • v2, s • v1 + c • v2⟫
        = c * s * (‖v1‖ ^ 2 - ‖v2‖ ^ 2) + (c ^ 2 - s ^ 2) * ⟪v1, v2⟫ := by
      simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v1 v2]
      simp
      ring
    rw [this, ← e1]
    have h3 : c * s = -Real.sin θ / 2 := by rw [e2]; ring
    have h4 : ⟪v1, v2⟫ = ‖w‖ * Real.sin θ / 2 := by rw [hQ]; ring
    rw [h3, h4, ← hP]; ring
  · apply le_of_sq_le _ (norm_nonneg _)
    rw [norm_add_sq_real, norm_sub_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have h5 : 0 ≤ ‖w‖ * Real.cos θ * Real.cos θ + ‖w‖ * Real.sin θ * Real.sin θ := by
      have : ‖w‖ * Real.cos θ * Real.cos θ + ‖w‖ * Real.sin θ * Real.sin θ
        = ‖w‖ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [this, hsc]; positivity
    rw [hP, hQ, e1, e2] at h5
    nlinarith

theorem rot_le {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (a b : V) :
    ‖c • a - s • b‖ + ‖s • a + c • b‖ ≤ 2 * (‖a‖ + ‖b‖) := by
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg c])
  have h1 := norm_sub_le (c • a) (s • b)
  have h2 := norm_add_le (s • a) (c • b)
  simp only [norm_smul, Real.norm_eq_abs] at h1 h2
  have i1 := mul_le_mul_of_nonneg_right hc (norm_nonneg a)
  have i2 := mul_le_mul_of_nonneg_right hc (norm_nonneg b)
  have i3 := mul_le_mul_of_nonneg_right hs (norm_nonneg a)
  have i4 := mul_le_mul_of_nonneg_right hs (norm_nonneg b)
  linarith

/-- **Resolvent bound**, in real and imaginary parts: with `z = x + iη`, `m = |z| > 1` and
`u1 + i u2 = (z - A)(v1 + i v2)`. The constant does not depend on the dimension. -/
theorem resolvent_real (h : Good S δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : A ∈ S) {x η m : ℝ}
    (hm : 1 < m) (hm2 : m ^ 2 = x ^ 2 + η ^ 2) {v1 v2 u1 u2 : V}
    (h1 : u1 = x • v1 - η • v2 - A v1) (h2 : u2 = η • v1 + x • v2 - A v2) :
    δ ^ 2 * (m - 1) * (‖v1‖ + ‖v2‖) ≤ 68 * (‖u1‖ + ‖u2‖) := by
  obtain ⟨c, s, hcs, ho, hle⟩ := exists_phase v1 v2
  have g1 : c • u1 - s • u2 = x • (c • v1 - s • v2) - η • (s • v1 + c • v2)
      - A (c • v1 - s • v2) := by
    rw [h1, h2, map_sub, map_smul, map_smul]; module
  have g2 : s • u1 + c • u2 = η • (c • v1 - s • v2) + x • (s • v1 + c • v2)
      - A (s • v1 + c • v2) := by
    rw [h1, h2, map_add, map_smul, map_smul]; module
  have b1 := orth_bound h hδ hA hm hm2 ho hle
  rw [← g1, ← g2] at b1
  have b2 := core' hδ hδ1 (fun s hs v => real_bound h hδ hA hs v) hm hm2 g1 g2 b1
  have r1 := rot_le hcs u1 u2
  have r2 := rot_le (c := c) (s := -s) (by rw [neg_sq]; exact hcs)
    (c • v1 - s • v2) (s • v1 + c • v2)
  have q1 : c • (c • v1 - s • v2) - (-s) • (s • v1 + c • v2) = v1 := by
    have : c • (c • v1 - s • v2) - (-s) • (s • v1 + c • v2) = (c ^ 2 + s ^ 2) • v1 := by module
    rw [this, hcs, one_smul]
  have q2 : (-s) • (c • v1 - s • v2) + c • (s • v1 + c • v2) = v2 := by
    have : (-s) • (c • v1 - s • v2) + c • (s • v1 + c • v2) = (c ^ 2 + s ^ 2) • v2 := by module
    rw [this, hcs, one_smul]
  rw [q1, q2] at r2
  have hk : 0 ≤ δ ^ 2 * (m - 1) := mul_nonneg (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left r2 hk
  nlinarith

end GOLDBERG
