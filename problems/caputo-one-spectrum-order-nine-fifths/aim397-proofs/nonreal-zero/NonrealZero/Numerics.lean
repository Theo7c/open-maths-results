import NonrealZero.Kernel

/-! Rational bounds for the constants (paper, 2.2 (a)-(h)).  Every inequality is proved from exact
rational arithmetic and Mathlib's bounds for `π`, `e` and `log 2`; there is no floating point. -/

open Set

namespace AIM397.NonrealZero

lemma exp_poly {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720
      + x ^ 7 / 5040)| ≤ |x| ^ 8 / 30000 := by
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  refine (le_of_eq ?_).trans (h.trans ?_)
  · congr 1
  · nlinarith [pow_nonneg (abs_nonneg x) 8]

/-! (a) `cos(π/18)` and `ℓ` -/

lemma cos10_bounds : (0.9848 : ℝ) < Real.cos (Real.pi / 18) ∧ Real.cos (Real.pi / 18) < 0.98481 := by
  have h := Real.cos_three_mul (Real.pi / 18)
  rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
  have s1 : (1.73205 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √3 < 1.732051 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hhalf : (1 / 2 : ℝ) < Real.cos (Real.pi / 18) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  set k := Real.cos (Real.pi / 18)
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ 0.9848 - k)
      (by nlinarith : 0 ≤ 4 * (0.9848 ^ 2 + 0.9848 * k + k ^ 2) - 3)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ k - 0.98481)
      (by nlinarith : 0 ≤ 4 * (0.98481 ^ 2 + 0.98481 * k + k ^ 2) - 3)]

lemma ell_bounds : (0.67782 : ℝ) < ell ∧ ell < 0.67785 := by
  obtain ⟨k1, k2⟩ := cos10_bounds
  have e : ell = Real.log 2 + Real.log (Real.cos (Real.pi / 18)) := by
    rw [ell, Real.log_mul (by norm_num) (by linarith)]
  have l1 : (-0.01532 : ℝ) < Real.log (Real.cos (Real.pi / 18)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := (abs_le.1 (exp_poly (x := -0.01532) (by norm_num [abs_le]))).2
    rw [abs_of_neg (by norm_num)] at this
    norm_num at this ⊢; linarith
  have l2 : Real.log (Real.cos (Real.pi / 18)) < -0.0153 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    have := (abs_le.1 (exp_poly (x := -0.0153) (by norm_num [abs_le]))).1
    rw [abs_of_neg (by norm_num)] at this
    norm_num at this ⊢; linarith
  rw [e]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-! (b) `1/(αc)` -/

lemma sin36_bounds : (0.58778 : ℝ) < Real.sin (Real.pi / 5) ∧ Real.sin (Real.pi / 5) < 0.58779 := by
  have hp : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.pi / 5) ^ 2 = (5 - √5) / 8 := by nlinarith
  have := sqrt5_bounds
  constructor <;> nlinarith

lemma ac_bounds : (2.9692 : ℝ) < 1 / (alpha * c) ∧ 1 / (alpha * c) < 2.9694 := by
  have h1 := sin36_bounds
  have h2 := Real.pi_gt_d6
  have h3 := Real.pi_lt_d6
  have hs : 0 < Real.sin (Real.pi / 5) := by linarith [h1.1]
  have e : 1 / (alpha * c) = 5 * Real.pi / (9 * Real.sin (Real.pi / 5)) := by
    rw [alpha, c]; have := Real.pi_pos; field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith [h1.2]
  · rw [div_lt_iff₀ (by positivity)]; linarith [h1.1]

/-! (c) `|R(P_0)|` -/

lemma y1_mul_re (P : ℂ) : (y1 * P).re = ell * P.re + Real.pi / 18 * P.im := by
  simp [y1, Complex.mul_re]

lemma y1_mul_im (P : ℂ) : (y1 * P).im = ell * P.im - Real.pi / 18 * P.re := by
  simp [y1, Complex.mul_im]; ring

lemma P0_re : P0.re = 19 / 10 := by
  have h : P0 = ((19 / 10 : ℝ) : ℂ) + ((73 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [P0]; push_cast; rfl
  rw [h]; simp

lemma P0_im : P0.im = 73 / 10 := by
  have h : P0 = ((19 / 10 : ℝ) : ℂ) + ((73 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [P0]; push_cast; rfl
  rw [h]; simp

lemma ac_pos : 0 < 1 / (alpha * c) := by linarith [ac_bounds.1]

lemma norm_R (P : ℂ) : ‖R P‖ = 1 / (alpha * c) * Real.exp (-(ell * P.re + Real.pi / 18 * P.im)) := by
  rw [R, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ac_pos.le, Complex.norm_exp, Complex.neg_re, y1_mul_re]

lemma RP0_bounds : (0.2290 : ℝ) < ‖R P0‖ ∧ ‖R P0‖ < 0.2292 := by
  have hl := ell_bounds
  have h2 := Real.pi_gt_d6
  have h3 := Real.pi_lt_d6
  have ha := ac_bounds
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  rw [norm_R, P0_re, P0_im, Real.exp_neg, ← div_eq_mul_inv]
  set E := ell * (19 / 10) + Real.pi / 18 * (73 / 10) with hE
  have b1 : (2.5619 : ℝ) < E := by rw [hE]; linarith [hl.1]
  have b2 : E < 2.5621 := by rw [hE]; linarith [hl.2]
  have split : ∀ x : ℝ, Real.exp (2 + x) = Real.exp 1 ^ 2 * Real.exp x := fun x => by
    rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have q1 : (7.38905 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
  have q2 : Real.exp 1 ^ 2 < 7.38906 := by nlinarith
  have c1 : (1.754 : ℝ) < Real.exp 0.5619 := by
    have := (abs_le.1 (exp_poly (x := 0.5619) (by norm_num [abs_le]))).1
    rw [abs_of_pos (by norm_num)] at this
    norm_num at this ⊢; linarith
  have c2 : Real.exp 0.5621 < 1.7544 := by
    have := (abs_le.1 (exp_poly (x := 0.5621) (by norm_num [abs_le]))).2
    rw [abs_of_pos (by norm_num)] at this
    norm_num at this ⊢; linarith
  have lo : (12.9603 : ℝ) < Real.exp E := by
    refine lt_trans ?_ (Real.exp_lt_exp.2 b1)
    rw [show (2.5619 : ℝ) = 2 + 0.5619 by norm_num, split]
    nlinarith
  have hi : Real.exp E < 12.9634 := by
    refine (Real.exp_lt_exp.2 b2).trans ?_
    rw [show (2.5621 : ℝ) = 2 + 0.5621 by norm_num, split]
    nlinarith [Real.exp_pos 0.5621]
  constructor
  · rw [lt_div_iff₀ (Real.exp_pos E)]; linarith [ha.1]
  · rw [div_lt_iff₀ (Real.exp_pos E)]; linarith [ha.2]

/-! (d) `Γ(4/5)` -/

lemma Gamma45_bounds : (1.1554 : ℝ) < Real.Gamma (4 / 5) ∧ Real.Gamma (4 / 5) < 1.1736 := by
  have step : ∀ x : ℝ, 0 < x → Real.Gamma (x + 1) = x * Real.Gamma x := fun x hx =>
    Real.Gamma_add_one hx.ne'
  set g := Real.Gamma (4 / 5) with hg
  have hprod : Real.Gamma (54 / 5) = (∏ k ∈ Finset.range 10, ((k : ℝ) + 4 / 5)) * g := by
    have hh : ∀ n : ℕ, Real.Gamma ((n : ℝ) + 4 / 5) =
        (∏ k ∈ Finset.range n, ((k : ℝ) + 4 / 5)) * g := by
      intro n
      induction n with
      | zero => simp [hg]
      | succ n ih =>
        rw [Finset.prod_range_succ, show (((n + 1 : ℕ) : ℝ) + 4 / 5) = ((n : ℝ) + 4 / 5) + 1 by
          push_cast; ring, step _ (by positivity), ih]
        ring
    have := hh 10
    norm_num at this ⊢
    exact this
  set Q := ∏ k ∈ Finset.range 10, ((k : ℝ) + 4 / 5) with hQ
  have hQ1 : (1951127 : ℝ) < Q := by rw [hQ]; norm_num [Finset.prod_range_succ]
  have hQ2 : Q < 1951128 := by rw [hQ]; norm_num [Finset.prod_range_succ]
  have hG10 : Real.Gamma 10 = 362880 := by
    rw [show (10 : ℝ) = ((9 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hG11 : Real.Gamma 11 = 3628800 := by
    rw [show (11 : ℝ) = ((10 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  set X := Real.Gamma (54 / 5) with hX
  have hX0 : 0 < X := Real.Gamma_pos_of_pos (by norm_num)
  have up : X ≤ 362880 ^ (1 / 5 : ℝ) * 3628800 ^ (4 / 5 : ℝ) := by
    have := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 10) (t := 11)
      (a := 1 / 5) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hG10, hG11, show (1 / 5 * 10 + 4 / 5 * 11 : ℝ) = 54 / 5 by norm_num] at this
    exact this
  have up5 : X ^ 5 ≤ 362880 * 3628800 ^ 4 := by
    have h1 := pow_le_pow_left₀ hX0.le up 5
    rw [mul_pow, ← Real.rpow_natCast (362880 ^ (1 / 5 : ℝ)), ← Real.rpow_natCast (3628800 ^ (4 / 5 : ℝ)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1 ⊢
    exact h1
  have lo : 3628800 ≤ X ^ (4 / 5 : ℝ) * (54 / 5 * X) ^ (1 / 5 : ℝ) := by
    have := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 54 / 5) (t := 59 / 5)
      (a := 4 / 5) (b := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (4 / 5 * (54 / 5) + 1 / 5 * (59 / 5) : ℝ) = 11 by norm_num, hG11,
      show (59 / 5 : ℝ) = 54 / 5 + 1 by norm_num, step _ (by norm_num)] at this
    exact this
  have lo5 : (3628800 : ℝ) ^ 5 ≤ 54 / 5 * X ^ 5 := by
    have h1 := pow_le_pow_left₀ (by norm_num) lo 5
    rw [mul_pow, ← Real.rpow_natCast (X ^ (4 / 5 : ℝ)), ← Real.rpow_natCast ((54 / 5 * X) ^ (1 / 5 : ℝ)),
      ← Real.rpow_mul hX0.le, ← Real.rpow_mul (by positivity)] at h1
    have e1 : X ^ ((4 / 5 : ℝ) * ((5 : ℕ) : ℝ)) = X ^ 4 := by
      rw [← Real.rpow_natCast X 4]; norm_num
    have e2 : (54 / 5 * X) ^ ((1 / 5 : ℝ) * ((5 : ℕ) : ℝ)) = 54 / 5 * X := by norm_num
    rw [e1, e2] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  have X1 : (2254400 : ℝ) < X := by
    refine lt_of_pow_lt_pow_left₀ 5 hX0.le ?_
    norm_num at lo5 ⊢; linarith
  have X2 : X < 2289800 := by
    refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    norm_num at up5 ⊢; linarith
  have hg0 : 0 < g := Real.Gamma_pos_of_pos (by norm_num)
  constructor
  · nlinarith
  · nlinarith

/-! (e), (f) `S = P_0 - 9/10`, `|M(P_0)|` and the angle -/

noncomputable def S0 : ℂ := P0 - 9 / 10

lemma sub910_re (P : ℂ) : (P - 9 / 10).re = P.re - 9 / 10 := by
  have h : (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.sub_re, Complex.ofReal_re]

lemma sub910_im (P : ℂ) : (P - 9 / 10).im = P.im := by
  have h : (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.sub_im, Complex.ofReal_im, sub_zero]

lemma S0_re : S0.re = 1 := by rw [S0, sub910_re, P0_re]; norm_num
lemma S0_im : S0.im = 73 / 10 := by rw [S0, sub910_im, P0_im]

lemma S0_norm_sq : ‖S0‖ ^ 2 = 54.29 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, S0_re, S0_im]; norm_num

lemma S0_ne : S0 ≠ 0 := fun h => by have := S0_re; simp [h] at this
lemma S0_norm_pos : 0 < ‖S0‖ := norm_pos_iff.2 S0_ne

lemma norm_cpow_m45 (z : ℂ) : ‖z ^ (-(4 / 5) : ℂ)‖ = ‖z‖ ^ (-(4 / 5) : ℝ) := by
  rw [← Complex.norm_cpow_real]; push_cast; rfl

lemma norm_M (P : ℂ) : ‖M P‖ = Real.Gamma (4 / 5) * ‖P - 9 / 10‖ ^ (-(4 / 5) : ℝ) := by
  rw [M, norm_mul, norm_cpow_m45, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_nonneg_of_nonneg (by norm_num))]

lemma MP0_bounds : (0.2337 : ℝ) < ‖M P0‖ ∧ ‖M P0‖ < 0.2376 := by
  have hg := Gamma45_bounds
  have hn := S0_norm_pos
  rw [norm_M, Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
  change _ < _ / ‖S0‖ ^ (4 / 5 : ℝ) ∧ _ / ‖S0‖ ^ (4 / 5 : ℝ) < _
  set t := ‖S0‖ ^ (4 / 5 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hn _
  have t5 : t ^ 5 = 54.29 ^ 2 := by
    rw [← S0_norm_sq, ← pow_mul, ht, ← Real.rpow_natCast, ← Real.rpow_mul hn.le,
      ← Real.rpow_natCast]
    norm_num
  have t1 : (4.941 : ℝ) < t := lt_of_pow_lt_pow_left₀ 5 ht0.le (by rw [t5]; norm_num)
  have t2 : t < 4.943 := lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by rw [t5]; norm_num)
  constructor
  · rw [lt_div_iff₀ ht0]; linarith [hg.1]
  · rw [div_lt_iff₀ ht0]; linarith [hg.2]

lemma argS_bounds : Real.pi / 2 - 10 / 73 < S0.arg ∧ S0.arg < Real.pi / 2 - 0.136 := by
  have hπ := Real.pi_gt_three
  have h1 : ‖S0‖ * Real.cos S0.arg = 1 := by rw [Complex.norm_mul_cos_arg, S0_re]
  have h2 : ‖S0‖ * Real.sin S0.arg = 73 / 10 := by rw [Complex.norm_mul_sin_arg, S0_im]
  have hn := S0_norm_pos
  have h3 : |S0.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [S0_re]; norm_num))
  have h4 : 0 ≤ S0.arg := Complex.arg_nonneg_iff.2 (by rw [S0_im]; norm_num)
  have h5 := (abs_lt.1 h3).2
  set δ := Real.pi / 2 - S0.arg with hδ
  have ha : S0.arg = Real.pi / 2 - δ := by rw [hδ]; ring
  rw [ha, Real.cos_pi_div_two_sub] at h1
  rw [ha, Real.sin_pi_div_two_sub] at h2
  have hδ0 : 0 < δ := by linarith
  have hrel : 73 / 10 * Real.sin δ = Real.cos δ := by
    have : ‖S0‖ * (73 / 10 * Real.sin δ) = ‖S0‖ * Real.cos δ := by linarith
    exact mul_left_cancel₀ hn.ne' this
  have hcos : 0 < Real.cos δ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hn.le (neg_nonneg.2 hc)]
  have hδ1 : δ < Real.pi / 2 := by
    rcases h4.lt_or_eq with h | h
    · linarith
    · exfalso
      have : δ = Real.pi / 2 := by rw [hδ, ← h]; ring
      rw [this, Real.cos_pi_div_two] at hcos
      exact lt_irrefl _ hcos
  constructor
  · have := Real.lt_tan hδ0 hδ1
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at this
    have : δ < 10 / 73 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  · have : 0.136 < δ := by
      by_contra hc
      push Not at hc
      have s1 : Real.sin δ ≤ Real.sin 0.136 :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hc
      have s2 : Real.cos 0.136 ≤ Real.cos δ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le (by linarith) hc
      have s3 := (abs_le.1 (Real.sin_bound (x := 0.136) (by norm_num [abs_le]))).2
      have s4 := Real.one_sub_sq_div_two_le_cos (x := 0.136)
      rw [abs_of_pos (by norm_num)] at s3
      norm_num at s3 s4
      linarith
    linarith

/-! (g) `F = M + R` at `P_0` -/

noncomputable def FF (P : ℂ) : ℂ := M P + R P

lemma FP0_bound : ‖FF P0‖ < 0.0137 := by
  obtain ⟨m1, m2⟩ := MP0_bounds
  obtain ⟨r1, r2⟩ := RP0_bounds
  obtain ⟨a1, a2⟩ := argS_bounds
  have hl := ell_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  set A := -(4 / 5) * S0.arg with hA
  set θ := Real.pi / 9 - (ell * (73 / 10) - Real.pi / 18 * (19 / 10)) + Real.pi - A with hθ
  have hM : M P0 = (‖M P0‖ : ℂ) * Complex.exp (A * Complex.I) := by
    rw [norm_M, M]
    change _ * S0 ^ _ = ((_ * ‖S0‖ ^ _ : ℝ) : ℂ) * _
    have e : (-(4 / 5) : ℂ) = ((-(4 / 5) : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero S0_ne, Complex.log, Real.rpow_def_of_pos S0_norm_pos,
      Complex.ofReal_exp, ← Complex.exp_add, e, hA]
    congr 1; push_cast; ring
  have hR : R P0 = -((‖R P0‖ : ℂ) * (Complex.exp (A * Complex.I) * Complex.exp (Complex.I * θ))) := by
    have hy : -(y1 * P0) = ((-(ell * P0.re + Real.pi / 18 * P0.im) : ℝ) : ℂ) +
        ((-(ell * P0.im - Real.pi / 18 * P0.re) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.neg_re, y1_mul_re]; simp
      · rw [Complex.neg_im, y1_mul_im]; simp
    have hexp : Complex.exp (A * Complex.I) * Complex.exp (Complex.I * θ) =
        -(Complex.exp (((Real.pi / 9 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(ell * P0.im - Real.pi / 18 * P0.re) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, P0_re, P0_im,
        show (A : ℂ) * Complex.I + Complex.I * θ =
          (((Real.pi / 9 : ℝ) : ℂ) * Complex.I +
            ((-(ell * (73 / 10) - Real.pi / 18 * (19 / 10)) : ℝ) : ℂ) * Complex.I)
            + Real.pi * Complex.I by rw [hθ]; push_cast; ring,
        Complex.exp_add _ (Real.pi * Complex.I), Complex.exp_pi_mul_I]
      ring
    rw [hexp, norm_R, R, hy, Complex.exp_add]
    push_cast; ring
  have hθb : |θ| ≤ 0.0221 := by
    rw [abs_le, hθ, hA]
    constructor <;> linarith [hl.1, hl.2]
  have hF : FF P0 = Complex.exp (A * Complex.I) *
      (((‖M P0‖ - ‖R P0‖ : ℝ) : ℂ) - ‖R P0‖ * (Complex.exp (Complex.I * θ) - 1)) := by
    rw [FF]
    conv_lhs => rw [hM, hR]
    push_cast; ring
  rw [hF, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : ‖Complex.exp (Complex.I * θ) - 1‖ ≤ |θ| := Real.norm_exp_I_mul_ofReal_sub_one_le
  have h2 : ‖((‖M P0‖ - ‖R P0‖ : ℝ) : ℂ)‖ = ‖M P0‖ - ‖R P0‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc _ ≤ ‖((‖M P0‖ - ‖R P0‖ : ℝ) : ℂ)‖ + ‖(‖R P0‖ : ℂ) * (Complex.exp (Complex.I * θ) - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖M P0‖ - ‖R P0‖) + ‖R P0‖ * 0.0221 := by
        rw [h2, norm_mul, Complex.norm_real, norm_norm]
        gcongr
        exact h1.trans hθb
    _ < _ := by linarith

/-! (h) `F'(P_0)` -/

noncomputable def FF' (P : ℂ) : ℂ := -(4 / 5) * (M P / (P - 9 / 10)) - y1 * R P

lemma y1_norm : ‖y1‖ ≤ 0.7 := by
  have hl := ell_bounds
  have p2 := Real.pi_lt_d6
  have p0 := Real.pi_pos
  have h : ‖y1‖ ^ 2 = ell ^ 2 + (Real.pi / 18) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [y1]; ring
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [h]
  have h1 : ell ^ 2 ≤ 0.67785 ^ 2 := pow_le_pow_left₀ (by linarith) hl.2.le 2
  have h2 : (Real.pi / 18) ^ 2 ≤ (3.141593 / 18) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  norm_num at h1 h2 ⊢; linarith

lemma FP0'_bound : 0.1453 < ‖FF' P0‖ := by
  have hl := ell_bounds
  have m1 := MP0_bounds.1
  have hF := FP0_bound
  have hy := y1_norm
  have e : FF' P0 = M P0 * (y1 - (4 / 5) / S0) - y1 * FF P0 := by
    rw [FF', FF, S0]; ring
  have hre : 0.663 ≤ (y1 - (4 / 5) / S0).re := by
    have h45 : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by push_cast; rfl
    have hsq : Complex.normSq S0 = 54.29 := by rw [Complex.normSq_eq_norm_sq, S0_norm_sq]
    rw [Complex.sub_re, h45, Complex.div_re, hsq, S0_re, Complex.ofReal_re, Complex.ofReal_im]
    have : y1.re = ell := by simp [y1]
    rw [this]; norm_num at hl ⊢; linarith [hl.1]
  have h1 : 0.663 ≤ ‖y1 - (4 / 5) / S0‖ := hre.trans (Complex.re_le_norm _)
  have h2 : ‖M P0 * (y1 - (4 / 5) / S0)‖ - ‖y1 * FF P0‖ ≤ ‖FF' P0‖ := by
    rw [e]; exact norm_sub_norm_le _ _
  rw [norm_mul, norm_mul] at h2
  have h3 : ‖y1‖ * ‖FF P0‖ ≤ 0.7 * 0.0137 := by gcongr
  have h4 : 0.2337 * 0.663 ≤ ‖M P0‖ * ‖y1 - (4 / 5) / S0‖ := by gcongr
  norm_num at h3 h4 ⊢; linarith

end AIM397.NonrealZero
