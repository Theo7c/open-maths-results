import TwoCapKnots
import TwoCapTrig

/-! Interval bounds on one sphere cell: the quadratic form, `|θ·u1|` from above and below. -/

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section
namespace TwoCap
open TStar

lemma fl_le (x : ℤ) : (fl x : ℝ) ≤ x / 1048576 := by
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast Int.ediv_mul_le x (by norm_num : (1048576 : ℤ) ≠ 0)

lemma le_ce (x : ℤ) : (x : ℝ) / 1048576 ≤ ce x := by
  have h := fl_le (-x)
  unfold fl at h; unfold ce
  push_cast at h ⊢
  linarith

lemma scale_sound {k rl rh : ℤ} {v ρ : ℝ} (hk : 1048576 * v ≤ k) (hρ : 0 ≤ ρ)
    (h1 : (rl : ℝ) / 1048576 ≤ ρ) (h2 : ρ ≤ (rh : ℝ) / 1048576) :
    1048576 * (ρ * v) ≤ scale k rl rh := by
  unfold scale
  refine le_trans ?_ (le_ce _)
  have h3 : ρ * (1048576 * v) ≤ ρ * k := mul_le_mul_of_nonneg_left hk hρ
  have h4 : ρ * k ≤ k * ((if 0 < k then rh else rl : ℤ) / 1048576 : ℝ) := by
    split_ifs with h
    · have : (0 : ℝ) < k := by exact_mod_cast h
      nlinarith
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
      nlinarith
  rw [Int.cast_mul]
  calc 1048576 * (ρ * v) = ρ * (1048576 * v) := by ring
    _ ≤ _ := h3.trans h4
    _ = _ := by ring

/-- `u0`, the direction of least width: the third axis. -/
def e3 : E3 := !₂[0, 0, 1]
/-- `u1`, at angle `t` from `u0`. -/
def uu (t : ℝ) : E3 := !₂[Real.sin t, 0, Real.cos t]

/-- The trace-free form `A x² + B z² + C x z - ((A+B)/3)|y|²`, coefficients in units `1/S`. -/
def form (T : Tables) : Fin 3 → Fin 3 → ℝ :=
  !![((T.A : ℝ) - (T.A + T.B) / 3) / 1048576, 0, (T.C : ℝ) / 1048576;
     0, (-((T.A : ℝ) + T.B) / 3) / 1048576, 0;
     0, 0, ((T.B : ℝ) - (T.A + T.B) / 3) / 1048576]

lemma form_trace (T : Tables) : ∑ i, form T i i = 0 := by
  simp [form, Fin.sum_univ_three]; ring

lemma inner_e3 (θ : E3) : ⟪θ, e3⟫ = θ 2 := by
  simp [e3, PiLp.inner_apply, Fin.sum_univ_three]
lemma inner_uu (θ : E3) (t : ℝ) : ⟪θ, uu t⟫ = dir (θ 0) (θ 2) t := by
  simp [uu, dir, PiLp.inner_apply, Fin.sum_univ_three]; ring
lemma norm_e3 : ‖e3‖ = 1 := by simp [e3, EuclideanSpace.norm_eq, Fin.sum_univ_three]
lemma norm_uu (t : ℝ) : ‖uu t‖ = 1 := by
  simp [uu, EuclideanSpace.norm_eq, Fin.sum_univ_three]
lemma sq_sum {θ : E3} (hθ : ‖θ‖ = 1) : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq θ
  rw [hθ] at this
  simpa [Fin.sum_univ_three] using this.symm

lemma quad_form (T : Tables) {θ : E3} (hθ : ‖θ‖ = 1) : 1048576 * quad (form T) θ =
    T.A * θ 0 ^ 2 + T.B * θ 2 ^ 2 + T.C * (θ 0 * θ 2) - (T.A + T.B) / 3 := by
  have h := sq_sum hθ
  simp [quad, form, Fin.sum_univ_three]
  linear_combination (-((T.A : ℝ) + T.B) / 3) * h

/-- What the per-parameter-cell integers must satisfy. Every clause is an inequality between a table
entry and the exact number that it rounds. `l0 l1 D0 D1 t0 t1` is the parameter cell. -/
structure Tables.Ok (T : Tables) (m : ℕ) (l0 l1 D0 D1 t0 t1 : ℝ) : Prop where
  m_pos : 0 < m
  l0_pos : 0 < l0
  D0_gt : 1 < D0
  t0_nonneg : 0 ≤ t0
  t_lt : t0 < t1
  t1_le : t1 ≤ Real.pi / 2
  dvd : (3 : ℤ) ∣ T.A + T.B
  a_le : ∀ l < m, (T.a[l]! : ℝ) / 1048576 ≤ l0 * D0 / (1 + (l + 1) / m * (D0 - 1))
  le_b : ∀ l < m, l1 / (1 + l / m * (D0 - 1)) ≤ (T.b[l]! : ℝ) / 1048576
  rl_le : ∀ l < m, (T.rl[l]! : ℝ) / 1048576 ≤ 1 + l / m * (D0 - 1)
  r2l_le : ∀ l < m, (T.r2l[l]! : ℝ) / 1048576 ≤ (1 + l / m * (D0 - 1)) ^ 2
  le_r2h : ∀ l < m, (1 + (l + 1) / m * (D1 - 1)) ^ 2 ≤ (T.r2h[l]! : ℝ) / 1048576
  cs_ok : ∀ l < m, ∀ c, T.cs[l]! = some c → 1 / D0 ≤ (c : ℝ) / 1048576 ∧
    (1 + (l + 1) / m * (D1 - 1)) *
      ((c : ℝ) / 1048576 + √(1 - ((c : ℝ) / 1048576) ^ 2) * √(D0 ^ 2 - 1)) ≤ D0
  le_ex : 1048576 * ((t1 - t0) ^ 2 / 8) ≤ T.ex
  c0 : (T.c00 : ℝ) ≤ 1048576 * Real.cos t0 ∧ 1048576 * Real.cos t0 ≤ T.c01
  s0 : (T.s00 : ℝ) ≤ 1048576 * Real.sin t0 ∧ 1048576 * Real.sin t0 ≤ T.s01
  c1 : (T.c10 : ℝ) ≤ 1048576 * Real.cos t1 ∧ 1048576 * Real.cos t1 ≤ T.c11
  s1 : (T.s10 : ℝ) ≤ 1048576 * Real.sin t1 ∧ 1048576 * Real.sin t1 ≤ T.s11

/-- `(x,z)` lies in the sphere cell with integer bounds `x0 x1 z0 z1` (units `1/S`). -/
structure InCell (z0 z1 x0 x1 : ℤ) (x z : ℝ) : Prop where
  z0_nonneg : 0 ≤ z0
  hz0 : (z0 : ℝ) ≤ 1048576 * z
  hz1 : 1048576 * z ≤ z1
  hx0 : (x0 : ℝ) ≤ 1048576 * x
  hx1 : 1048576 * x ≤ x1

section Cell
variable {T : Tables} {z0 z1 x0 x1 : ℤ} {x z : ℝ}

lemma InCell.z_nonneg (h : InCell z0 z1 x0 x1 x z) : 0 ≤ 1048576 * z :=
  le_trans (by exact_mod_cast h.z0_nonneg) h.hz0

lemma low_sound (h : InCell z0 z1 x0 x1 x z) {c0 s0 s1 : ℤ} {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h1 : (c0 : ℝ) ≤ 1048576 * c) (h2 : (s0 : ℝ) ≤ 1048576 * s) (h3 : 1048576 * s ≤ s1) :
    ((fl (c0 * z0) + lowMul s0 s1 x0 : ℤ) : ℝ) ≤ 1048576 * (x * s + z * c) := by
  have hz0 : (0 : ℝ) ≤ z0 := by exact_mod_cast h.z0_nonneg
  have k1 := fl_le (c0 * z0)
  have k2 : (c0 : ℝ) * z0 ≤ (1048576 * c) * (1048576 * z) :=
    (mul_le_mul_of_nonneg_right h1 hz0).trans (mul_le_mul_of_nonneg_left h.hz0 (by positivity))
  have k3 := fl_le ((if 0 ≤ x0 then s0 else s1) * x0)
  have k4 : (((if 0 ≤ x0 then s0 else s1 : ℤ) : ℝ)) * x0 ≤ (1048576 * s) * (1048576 * x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.hx0 (by positivity))
    split_ifs with hx
    · exact mul_le_mul_of_nonneg_right h2 (by exact_mod_cast hx)
    · exact mul_le_mul_of_nonpos_right h3 (by exact_mod_cast (not_le.1 hx).le)
  unfold lowMul
  push_cast at k1 k3 k4 ⊢
  linarith

lemma high_sound (h : InCell z0 z1 x0 x1 x z) {c1 s0 s1 : ℤ} {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h1 : 1048576 * c ≤ c1) (h2 : (s0 : ℝ) ≤ 1048576 * s) (h3 : 1048576 * s ≤ s1) :
    1048576 * (x * s + z * c) ≤ ((ce (c1 * z1) + highMul s0 s1 x1 : ℤ) : ℝ) := by
  have hz1 : (0 : ℝ) ≤ z1 := h.z_nonneg.trans h.hz1
  have k1 := le_ce (c1 * z1)
  have k2 : (1048576 * c) * (1048576 * z) ≤ (c1 : ℝ) * z1 :=
    (mul_le_mul_of_nonneg_left h.hz1 (by positivity)).trans (mul_le_mul_of_nonneg_right h1 hz1)
  have k3 := le_ce ((if 0 ≤ x1 then s1 else s0) * x1)
  have k4 : (1048576 * s) * (1048576 * x) ≤ (((if 0 ≤ x1 then s1 else s0 : ℤ) : ℝ)) * x1 := by
    refine (mul_le_mul_of_nonneg_left h.hx1 (by positivity)).trans ?_
    split_ifs with hx
    · exact mul_le_mul_of_nonneg_right h3 (by exact_mod_cast hx)
    · exact mul_le_mul_of_nonpos_right h2 (by exact_mod_cast (not_le.1 hx).le)
  unfold highMul
  push_cast at k1 k3 k4 ⊢
  linarith

lemma sq_sound (h : InCell z0 z1 x0 x1 x z) :
    (sqLow x0 x1 : ℝ) ≤ 1048576 * x ^ 2 ∧ 1048576 * x ^ 2 ≤ sqHigh x0 x1 := by
  have h0 := h.hx0
  have h1 := h.hx1
  have a0 := fl_le (x0 * x0)
  have a1 := fl_le (x1 * x1)
  have b0 := le_ce (x0 * x0)
  have b1 := le_ce (x1 * x1)
  push_cast at a0 a1 b0 b1
  unfold sqLow sqHigh
  split_ifs with c0 c1
  · have : (0 : ℝ) ≤ x0 := by exact_mod_cast c0
    constructor <;> nlinarith
  · have : (x1 : ℝ) ≤ 0 := by exact_mod_cast c1
    constructor <;> nlinarith
  · have d0 : (x0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 c0).le
    have d1 : (0 : ℝ) ≤ x1 := by exact_mod_cast (not_le.1 c1).le
    refine ⟨by push_cast; positivity, ?_⟩
    have b := le_ce (max (x0 * x0) (x1 * x1))
    push_cast at b
    have m0 := le_max_left ((x0 : ℝ) * x0) (x1 * x1)
    have m1 := le_max_right ((x0 : ℝ) * x0) (x1 * x1)
    rcases le_total 0 x with hx | hx <;> nlinarith

/-- multiply an interval by an integer coefficient, upper end -/
lemma coef {A lo hi : ℤ} {v : ℝ} (h0 : (lo : ℝ) ≤ 1048576 * v) (h1 : 1048576 * v ≤ hi) :
    A * v ≤ ((ce (if 0 < A then A * hi else A * lo) : ℤ) : ℝ) := by
  refine le_trans ?_ (le_ce _)
  rw [le_div_iff₀ (by norm_num)]
  split_ifs with h
  · have : (0 : ℝ) < A := by exact_mod_cast h
    push_cast; nlinarith
  · have : (A : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    push_cast; nlinarith

lemma qUp_sound (hd : (3 : ℤ) ∣ T.A + T.B) (h : InCell z0 z1 x0 x1 x z) :
    T.A * x ^ 2 + T.B * z ^ 2 + T.C * (x * z) - ((T.A : ℝ) + T.B) / 3 ≤ qUp T z0 z1 x0 x1 := by
  have hK : (T.K : ℝ) = -((T.A : ℝ) + T.B) / 3 := by
    obtain ⟨k, hk⟩ := hd
    have e : T.K = -k := by unfold Tables.K; omega
    have hk' : (T.A : ℝ) + T.B = 3 * k := by exact_mod_cast hk
    rw [e, hk']; push_cast; ring
  have hz0 : (0 : ℝ) ≤ z0 := by exact_mod_cast h.z0_nonneg
  have hz := h.z_nonneg
  have hzz1 := h.hz1
  have hzz0 := h.hz0
  have q1 := coef (A := T.A) (sq_sound h).1 (sq_sound h).2
  have a0 := fl_le (z0 * z0)
  have a1 := le_ce (z1 * z1)
  push_cast at a0 a1
  have q2 := coef (A := T.B) (v := z ^ 2) (lo := fl (z0 * z0)) (hi := ce (z1 * z1))
    (by nlinarith) (by nlinarith)
  have p0 : (((if 0 ≤ x0 then x0 * z0 else x0 * z1 : ℤ)) : ℝ) ≤ (1048576 * x) * (1048576 * z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.hx0 hz)
    split_ifs with c
    · push_cast; exact mul_le_mul_of_nonneg_left hzz0 (by exact_mod_cast c)
    · push_cast; exact mul_le_mul_of_nonpos_left hzz1 (by exact_mod_cast (not_le.1 c).le)
  have p1 : (1048576 * x) * (1048576 * z) ≤ (((if 0 ≤ x1 then x1 * z1 else x1 * z0 : ℤ)) : ℝ) := by
    refine (mul_le_mul_of_nonneg_right h.hx1 hz).trans ?_
    split_ifs with c
    · push_cast; exact mul_le_mul_of_nonneg_left hzz1 (by exact_mod_cast c)
    · push_cast; exact mul_le_mul_of_nonpos_left hzz0 (by exact_mod_cast (not_le.1 c).le)
  have q3 := coef (A := T.C) (v := x * z) (lo := fl (if 0 ≤ x0 then x0 * z0 else x0 * z1))
    (hi := ce (if 0 ≤ x1 then x1 * z1 else x1 * z0))
    ((fl_le _).trans (by rw [div_le_iff₀ (by norm_num)]; linarith))
    (le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) (le_ce _))
  unfold qUp
  push_cast at q1 q2 q3 ⊢
  rw [hK]
  linarith

variable {m : ℕ} {l0 l1 D0 D1 t0 t1 t : ℝ}

lemma trig_nonneg (h : T.Ok m l0 l1 D0 D1 t0 t1) :
    0 ≤ Real.cos t0 ∧ 0 ≤ Real.sin t0 ∧ 0 ≤ Real.cos t1 ∧ 0 ≤ Real.sin t1 := by
  have := h.t0_nonneg
  have := h.t_lt
  have := h.t1_le
  have := Real.pi_pos
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩

lemma dir_neg (x z t : ℝ) : dir (-x) (-z) t = -dir x z t := by unfold dir; ring

lemma cUp_sound (h : T.Ok m l0 l1 D0 D1 t0 t1) (hc : InCell z0 z1 x0 x1 x z)
    (hxz : x ^ 2 + z ^ 2 ≤ 1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    1048576 * |dir x z t| ≤ cUp T z0 z1 x0 x1 := by
  obtain ⟨n1, n2, n3, n4⟩ := trig_nonneg h
  have a1 := low_sound hc n1 n2 h.c0.1 h.s0.1 h.s0.2
  have a2 := high_sound hc n1 n2 h.c0.2 h.s0.1 h.s0.2
  have a3 := low_sound hc n3 n4 h.c1.1 h.s1.1 h.s1.2
  have a4 := high_sound hc n3 n4 h.c1.2 h.s1.1 h.s1.2
  have b1 := dir_le hxz ht0 ht1
  have b2 := dir_le (x := -x) (z := -z) (by simpa using hxz) ht0 ht1
  simp only [dir_neg] at b2
  have hex := h.le_ex
  change _ ≤ 1048576 * dir x z t0 at a1
  change 1048576 * dir x z t0 ≤ _ at a2
  change _ ≤ 1048576 * dir x z t1 at a3
  change 1048576 * dir x z t1 ≤ _ at a4
  unfold cUp
  simp only
  generalize fl (T.c00 * z0) + lowMul T.s00 T.s01 x0 = v0l at *
  generalize ce (T.c01 * z1) + highMul T.s00 T.s01 x1 = v0h at *
  generalize fl (T.c10 * z0) + lowMul T.s10 T.s11 x0 = v1l at *
  generalize ce (T.c11 * z1) + highMul T.s10 T.s11 x1 = v1h at *
  push_cast
  have m1 := le_max_left (max (v0h : ℝ) v1h) (max (-(v0l : ℝ)) (-v1l))
  have m2 := le_max_right (max (v0h : ℝ) v1h) (max (-(v0l : ℝ)) (-v1l))
  have m3 := le_max_left (v0h : ℝ) v1h
  have m4 := le_max_right (v0h : ℝ) v1h
  have m5 := le_max_left (-(v0l : ℝ)) (-v1l)
  have m6 := le_max_right (-(v0l : ℝ)) (-v1l)
  rcases abs_cases (dir x z t) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · rcases max_cases (dir x z t0) (dir x z t1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] at b1 <;> linarith
  · rcases max_cases (-dir x z t0) (-dir x z t1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] at b2 <;> linarith

lemma cLow_sound (h : T.Ok m l0 l1 D0 D1 t0 t1) (hc : InCell z0 z1 x0 x1 x z)
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    (cLow T z0 z1 x0 x1 : ℝ) ≤ 1048576 * |dir x z t| := by
  obtain ⟨n1, n2, n3, n4⟩ := trig_nonneg h
  have a1 := low_sound hc n1 n2 h.c0.1 h.s0.1 h.s0.2
  have a2 := high_sound hc n1 n2 h.c0.2 h.s0.1 h.s0.2
  have a3 := low_sound hc n3 n4 h.c1.1 h.s1.1 h.s1.2
  have a4 := high_sound hc n3 n4 h.c1.2 h.s1.1 h.s1.2
  have hpi : t1 - t0 < Real.pi := by linarith [h.t0_nonneg, h.t1_le, Real.pi_pos]
  change _ ≤ 1048576 * dir x z t0 at a1
  change 1048576 * dir x z t0 ≤ _ at a2
  change _ ≤ 1048576 * dir x z t1 at a3
  change 1048576 * dir x z t1 ≤ _ at a4
  unfold cLow
  simp only
  generalize fl (T.c00 * z0) + lowMul T.s00 T.s01 x0 = v0l at *
  generalize ce (T.c01 * z1) + highMul T.s00 T.s01 x1 = v0h at *
  generalize fl (T.c10 * z0) + lowMul T.s10 T.s11 x0 = v1l at *
  generalize ce (T.c11 * z1) + highMul T.s10 T.s11 x1 = v1h at *
  split_ifs with c1 c2
  · have d0 : (0 : ℝ) < v0l := by exact_mod_cast c1.1
    have d1 : (0 : ℝ) < v1l := by exact_mod_cast c1.2
    push_cast
    have m0 := min_le_left (v0l : ℝ) v1l
    have m1 := min_le_right (v0l : ℝ) v1l
    have := le_dir (x := x) (z := z) (m := min (v0l : ℝ) v1l / 1048576) ht0 ht1 h.t_lt hpi
      (by positivity) (by linarith) (by linarith)
    have := le_abs_self (dir x z t)
    linarith
  · have d0 : (v0h : ℝ) < 0 := by exact_mod_cast c2.1
    have d1 : (v1h : ℝ) < 0 := by exact_mod_cast c2.2
    push_cast
    have m0 := min_le_left (-(v0h : ℝ)) (-v1h)
    have m1 := min_le_right (-(v0h : ℝ)) (-v1h)
    have m2 : 0 < min (-(v0h : ℝ)) (-v1h) := lt_min (by linarith) (by linarith)
    have := le_dir (x := -x) (z := -z) (m := min (-(v0h : ℝ)) (-v1h) / 1048576) ht0 ht1 h.t_lt hpi
      (by positivity) (by rw [dir_neg]; linarith) (by rw [dir_neg]; linarith)
    rw [dir_neg] at this
    have := neg_le_abs (dir x z t)
    linarith
  · push_cast; positivity

end Cell

lemma half_eq (u : E3) (a r : ℝ) (hr : 0 ≤ r) (θ : E3) :
    half u a (r • θ) = if a ≤ r * |⟪θ, u⟫| then 1 / 2 else 0 := by
  unfold half
  simp only [indicator, mem_ofPred_eq, real_inner_smul_left, abs_mul, abs_of_nonneg hr]

end TwoCap
