import TStarSupport

/-! Real-variable facts for the cell bound: monotonicity of `rhoC`, and the angle interpolation. -/

open Set

namespace TwoCap

/-- `ab + √(1-a²)√(1-b²)` is the cosine of an angle difference: it grows when `b` moves towards `a`. -/
lemma cosk_mono {a b b0 : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hb0 : b0 ∈ Icc (-1 : ℝ) 1) (h : (b ≤ b0 ∧ b0 ≤ a) ∨ (a ≤ b0 ∧ b0 ≤ b)) :
    a * b + √(1 - a ^ 2) * √(1 - b ^ 2) ≤ a * b0 + √(1 - a ^ 2) * √(1 - b0 ^ 2) := by
  have e : ∀ y ∈ Icc (-1 : ℝ) 1, a * y + √(1 - a ^ 2) * √(1 - y ^ 2) =
      Real.cos |Real.arccos a - Real.arccos y| := fun y hy => by
    rw [Real.cos_abs, Real.cos_sub, Real.cos_arccos ha.1 ha.2, Real.cos_arccos hy.1 hy.2,
      Real.sin_arccos, Real.sin_arccos]
  rw [e b hb, e b0 hb0]
  have p1 := Real.arccos_nonneg a
  have p2 := Real.arccos_le_pi a
  have p3 := Real.arccos_nonneg b
  have p4 := Real.arccos_le_pi b
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have q1 := Real.arccos_le_arccos h1
    have q2 := Real.arccos_le_arccos h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have q1 := Real.arccos_le_arccos h1
    have q2 := Real.arccos_le_arccos h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma sqrt_scale {D : ℝ} (hD : 1 < D) : √(D ^ 2 - 1) = D * √(1 - (1 / D) ^ 2) := by
  have h0 : 0 < D := by linarith
  rw [show D ^ 2 - 1 = D ^ 2 * (1 - (1 / D) ^ 2) by field_simp, Real.sqrt_mul (by positivity),
    Real.sqrt_sq h0.le]

/-- The "certain part" rule: the test at `(c, D0)` is enough for every `x ≥ c` and `D ≥ D0`. -/
lemma le_rhoC {R1 R D0 D c x : ℝ} (hD0 : 1 < D0) (hD : D0 ≤ D) (hc : 1 / D0 ≤ c) (hcx : c ≤ x)
    (hx : x ≤ 1) (hR : R ≤ R1) (hR1 : 0 < R1)
    (h : R1 * (c + √(1 - c ^ 2) * √(D0 ^ 2 - 1)) ≤ D0) : R ≤ TStar.rhoC D x := by
  have hD0' : 0 < D0 := by linarith
  have hD' : 0 < D := by linarith
  have hw : 1 / D ≤ 1 / D0 := one_div_le_one_div_of_le hD0' hD
  have hwp : 0 < 1 / D := by positivity
  have hx1 : 1 / D ≤ x := hw.trans (hc.trans hcx)
  obtain ⟨h1, _⟩ := TStar.rhoC_facts (hD0.trans_le hD) hx1 hx
  rw [TStar.rhoC, ite_eq_left hx1, le_div_iff₀ h1]
  rw [sqrt_scale hD0] at h
  rw [sqrt_scale (hD0.trans_le hD)] at h1 ⊢
  have k1 := cosk_mono (a := x) (b := 1 / D) (b0 := 1 / D0) ⟨by linarith, hx⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (Or.inl ⟨hw, hc.trans hcx⟩)
  have k2 := cosk_mono (a := 1 / D0) (b := x) (b0 := c) ⟨by linarith, by linarith⟩
    ⟨by linarith, hx⟩ ⟨by linarith, by linarith⟩ (Or.inr ⟨hc, hcx⟩)
  have e1 : x + √(1 - x ^ 2) * (D * √(1 - (1 / D) ^ 2)) =
      D * (x * (1 / D) + √(1 - x ^ 2) * √(1 - (1 / D) ^ 2)) := by field_simp
  have e2 : c + √(1 - c ^ 2) * (D0 * √(1 - (1 / D0) ^ 2)) =
      D0 * (1 / D0 * c + √(1 - (1 / D0) ^ 2) * √(1 - c ^ 2)) := by field_simp
  rw [e1] at h1 ⊢
  rw [e2] at h
  have k3 : x * (1 / D) + √(1 - x ^ 2) * √(1 - (1 / D) ^ 2) ≤
      1 / D0 * c + √(1 - (1 / D0) ^ 2) * √(1 - c ^ 2) := by
    refine k1.trans (le_trans (le_of_eq ?_) k2); ring
  set X := x * (1 / D) + √(1 - x ^ 2) * √(1 - (1 / D) ^ 2)
  set Y := 1 / D0 * c + √(1 - (1 / D0) ^ 2) * √(1 - c ^ 2)
  have hX : 0 < X := pos_of_mul_pos_right h1 hD'.le
  have hY : R1 * Y ≤ 1 := by
    have : D0 * (R1 * Y) ≤ D0 * 1 := by linarith
    exact le_of_mul_le_mul_left this hD0'
  have : R * X ≤ 1 := (mul_le_mul hR k3 hX.le hR1.le).trans hY
  nlinarith

/-- `θ·u1` as a function of the angle -/
noncomputable def dir (x z t : ℝ) : ℝ := x * Real.sin t + z * Real.cos t

lemma dir_le {x z t0 t1 t : ℝ} (h : x ^ 2 + z ^ 2 ≤ 1) (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    dir x z t ≤ max (dir x z t0) (dir x z t1) + (t1 - t0) ^ 2 / 8 := by
  have hc : ConvexOn ℝ univ fun s => dir x z s + s ^ 2 / 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ (f' := fun s =>
      x * Real.cos s - z * Real.sin s + s) (f'' := fun s => -(x * Real.sin s) - z * Real.cos s + 1)
      (by unfold dir; fun_prop) ?_ ?_ ?_
    · intro s _
      refine HasDerivAt.hasDerivWithinAt ?_
      have := (((Real.hasDerivAt_sin s).const_mul x).add ((Real.hasDerivAt_cos s).const_mul z)).add
        ((hasDerivAt_pow 2 s).div_const 2)
      refine this.congr_deriv ?_
      push_cast; ring
    · intro s _
      refine HasDerivAt.hasDerivWithinAt ?_
      have := (((Real.hasDerivAt_cos s).const_mul x).sub ((Real.hasDerivAt_sin s).const_mul z)).add
        (hasDerivAt_id s)
      refine this.congr_deriv ?_
      ring
    · intro s _
      nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (x * Real.cos s - z * Real.sin s),
        sq_nonneg (x * Real.sin s + z * Real.cos s - 1)]
  rcases h0.eq_or_lt with rfl | h0'
  · have := le_max_left (dir x z t0) (dir x z t1)
    nlinarith [sq_nonneg (t1 - t0)]
  have hd : 0 < t1 - t0 := by linarith
  have k := hc.2 (mem_univ t0) (mem_univ t1)
    (show 0 ≤ (t1 - t) / (t1 - t0) from div_nonneg (by linarith) hd.le)
    (show 0 ≤ (t - t0) / (t1 - t0) from div_nonneg (by linarith) hd.le) (by field_simp; ring)
  have e : ((t1 - t) / (t1 - t0)) • t0 + ((t - t0) / (t1 - t0)) • t1 = t := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at k
  simp only [smul_eq_mul] at k
  set M := max (dir x z t0) (dir x z t1)
  set p := (t1 - t) / (t1 - t0) with hp
  set r := (t - t0) / (t1 - t0) with hr
  have hpr : p + r = 1 := by rw [hp, hr]; field_simp; ring
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hd.le
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hd.le
  have m0 : p * dir x z t0 ≤ p * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hp0
  have m1 : r * dir x z t1 ≤ r * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hr0
  have ht : t = p * t0 + r * t1 := by simpa only [smul_eq_mul] using e.symm
  have hrp : r = 1 - p := by linarith
  have q1 : p * (t0 ^ 2 / 2) + r * (t1 ^ 2 / 2) - t ^ 2 / 2 = p * (1 - p) * (t1 - t0) ^ 2 / 2 := by
    rw [ht, hrp]; ring
  have q2 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have q3 : p * (1 - p) * (t1 - t0) ^ 2 ≤ 1 / 4 * (t1 - t0) ^ 2 :=
    mul_le_mul_of_nonneg_right q2 (sq_nonneg _)
  have q4 : p * M + r * M = M := by rw [← add_mul, hpr, one_mul]
  linarith

/-- where the sinusoid is at least `m ≥ 0` at both ends of a cell shorter than `π`, it is so inside -/
lemma le_dir {x z t0 t1 t m : ℝ} (h0 : t0 ≤ t) (h1 : t ≤ t1) (h01 : t0 < t1)
    (hpi : t1 - t0 < Real.pi) (hm : 0 ≤ m) (k0 : m ≤ dir x z t0) (k1 : m ≤ dir x z t1) :
    m ≤ dir x z t := by
  have hs : 0 < Real.sin (t1 - t0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hpi
  have s0 : 0 ≤ Real.sin (t1 - t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s1 : 0 ≤ Real.sin (t - t0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : Real.sin (t1 - t0) * dir x z t =
      Real.sin (t1 - t) * dir x z t0 + Real.sin (t - t0) * dir x z t1 := by
    simp only [dir, Real.sin_sub]
    ring
  have sub : Real.sin (t1 - t0) ≤ Real.sin (t1 - t) + Real.sin (t - t0) := by
    rw [show t1 - t0 = (t1 - t) + (t - t0) by ring, Real.sin_add]
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one (t - t0)) s0
    have := mul_le_mul_of_nonneg_right (Real.cos_le_one (t1 - t)) s1
    linarith
  have := mul_le_mul_of_nonneg_left k0 s0
  have := mul_le_mul_of_nonneg_left k1 s1
  have := mul_le_mul_of_nonneg_right sub hm
  refine le_of_mul_le_mul_left ?_ hs
  rw [e]; linarith

end TwoCap
