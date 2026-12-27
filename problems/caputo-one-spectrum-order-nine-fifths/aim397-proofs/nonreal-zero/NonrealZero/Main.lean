import NonrealZero.Contour
import NonrealZero.Numerics

/-! Proposition 2.1: `N_B` has exactly one zero in `|P - P_0| < 3/10`, and it is nonreal.

The paper finishes with Rouché's theorem, which this Mathlib does not contain.  Here the same bounds
are used in the simplified Newton map `P ↦ P - N_B(P)/F'(P_0)`, which maps the closed disc into the
open disc and is a contraction there. -/

open Set Filter Topology Metric

namespace AIM397.NonrealZero

/-! ### Derivatives of `F = M + R` -/

lemma slit910 {P : ℂ} (h : 9 / 10 < P.re) : P - 9 / 10 ∈ Complex.slitPlane :=
  Or.inl (by rw [sub910_re]; linarith)

lemma M_hasDerivAt {P : ℂ} (h : 9 / 10 < P.re) :
    HasDerivAt M (-(4 / 5) * (M P / (P - 9 / 10))) P := by
  have h1 := (((hasDerivAt_id P).sub_const (9 / 10 : ℂ)).cpow_const (c := (-(4 / 5) : ℂ))
    (slit910 h)).const_mul (Real.Gamma (4 / 5) : ℂ)
  refine h1.congr_deriv ?_
  simp only [id]
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero (slit910 h)), Complex.cpow_one, M]
  ring

lemma R_hasDerivAt (P : ℂ) : HasDerivAt R (-(y1 * R P)) P := by
  have h0 : HasDerivAt (fun P : ℂ => -(y1 * P)) (-(y1 * 1)) P :=
    ((hasDerivAt_id P).const_mul y1).neg
  have h1 := h0.cexp.const_mul
    (((1 / (alpha * c) : ℝ) : ℂ) * Complex.exp (((Real.pi / 9 : ℝ) : ℂ) * Complex.I))
  exact h1.congr_deriv (by rw [R]; ring)

lemma FF_hasDerivAt {P : ℂ} (h : 9 / 10 < P.re) : HasDerivAt FF (FF' P) P :=
  ((M_hasDerivAt h).add (R_hasDerivAt P)).congr_deriv (by rw [FF']; ring)

noncomputable def FF'' (P : ℂ) : ℂ := 36 / 25 * (M P / (P - 9 / 10) ^ 2) + y1 ^ 2 * R P

lemma FF'_hasDerivAt {P : ℂ} (h : 9 / 10 < P.re) : HasDerivAt FF' (FF'' P) P := by
  have hz := Complex.slitPlane_ne_zero (slit910 h)
  have hd : HasDerivAt (fun P : ℂ => P - 9 / 10) 1 P := (hasDerivAt_id P).sub_const _
  have h1 := (((M_hasDerivAt h).div hd hz).const_mul (-(4 / 5) : ℂ)).sub
    ((R_hasDerivAt P).const_mul y1)
  refine h1.congr_deriv ?_
  rw [FF'']
  generalize P - 9 / 10 = z at hz ⊢
  field_simp
  ring

/-! ### The disc -/

lemma disc_coords {P : ℂ} {ρ : ℝ} (h : ‖P - P0‖ ≤ ρ) :
    19 / 10 - ρ ≤ P.re ∧ 73 / 10 - ρ ≤ P.im := by
  have h1 := (Complex.abs_re_le_norm (P - P0)).trans h
  have h2 := (Complex.abs_im_le_norm (P - P0)).trans h
  rw [Complex.sub_re, P0_re] at h1
  rw [Complex.sub_im, P0_im] at h2
  constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]

/-- (i): `|F''| ≤ 0.1461` on the closed disc of radius `3/10`. -/
lemma FF''_bound {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) : ‖FF'' P‖ ≤ 0.1461 := by
  obtain ⟨hre, him⟩ := disc_coords h
  have hy := y1_norm
  have hz : 7 ≤ ‖P - 9 / 10‖ := by
    have := Complex.abs_im_le_norm (P - 9 / 10)
    rw [sub910_im] at this
    linarith [le_abs_self P.im]
  have h7 : (4.74 : ℝ) ≤ 7 ^ (4 / 5 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (7 ^ (4 / 5 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hM : ‖M P / (P - 9 / 10) ^ 2‖ ≤ 0.0051 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity), norm_M]
    have h1 : ‖P - 9 / 10‖ ^ (-(4 / 5) : ℝ) ≤ 1 / 4.74 := by
      calc _ ≤ (7 : ℝ) ^ (-(4 / 5) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hz (by norm_num)
        _ = 1 / 7 ^ (4 / 5 : ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]
        _ ≤ _ := by gcongr
    have h2 : (49 : ℝ) ≤ ‖P - 9 / 10‖ ^ 2 := by nlinarith
    calc _ ≤ (1.1736 : ℝ) * (1 / 4.74) := by gcongr; exact Gamma45_bounds.2.le
      _ ≤ 0.0051 * 49 := by norm_num
      _ ≤ _ := by gcongr
  have hR : ‖R P‖ ≤ 0.2292 * 1.234 := by
    have e : R P = R P0 * Complex.exp (-(y1 * (P - P0))) := by
      rw [R, R, mul_assoc _ (Complex.exp (-(y1 * P0))), ← Complex.exp_add]
      congr 2; ring
    have h1 : ‖Complex.exp (-(y1 * (P - P0)))‖ ≤ 1.234 := by
      have h2 : ‖-(y1 * (P - P0))‖ ≤ 0.21 := by
        rw [norm_neg, norm_mul]
        calc _ ≤ 0.7 * (3 / 10 : ℝ) := by gcongr
          _ = _ := by norm_num
      refine (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.2 h2).trans ?_)
      have := (abs_le.1 (exp_poly (x := 0.21) (by norm_num [abs_le]))).2
      rw [abs_of_pos (by norm_num)] at this
      norm_num at this ⊢; linarith
    rw [e, norm_mul]
    gcongr
    exact RP0_bounds.2.le
  have hy2 : ‖y1 ^ 2‖ ≤ 0.49 := by
    rw [norm_pow]; nlinarith [norm_nonneg y1]
  rw [FF'']
  calc _ ≤ ‖(36 / 25 : ℂ) * (M P / (P - 9 / 10) ^ 2)‖ + ‖y1 ^ 2 * R P‖ := norm_add_le _ _
    _ ≤ 36 / 25 * 0.0051 + 0.49 * (0.2292 * 1.234) := by
      rw [norm_mul, norm_mul]
      have : ‖(36 / 25 : ℂ)‖ = 36 / 25 := by norm_num
      rw [this]; gcongr
    _ ≤ _ := by norm_num

/-- (j): the remainder is at most `0.0185` on the closed disc of radius `7/10`. -/
lemma eps_bound {P : ℂ} (h : ‖P - P0‖ ≤ 7 / 10) : ‖N_B P - FF P‖ ≤ 0.0185 := by
  obtain ⟨hre, him⟩ := disc_coords h
  norm_num at hre him
  have hG := G_bounds
  have hπ := Real.pi_gt_d6
  refine (decomposition (by linarith) (by linarith)).trans ?_
  have hτ : 0 < P.im := by linarith
  have hinv : 1 / P.im ≤ 5 / 33 := by
    rw [div_le_iff₀ hτ]; linarith
  have hinv0 : 0 < 1 / P.im := by positivity
  have t1 : (1 / P.im) ^ (13 / 5 : ℝ) ≤ 0.0074 := by
    refine (Real.rpow_le_rpow hinv0.le hinv (by norm_num)).trans ?_
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast ((5 / 33 : ℝ) ^ (13 / 5 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (13 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have t2 : (1 / P.im) ^ (14 / 5 : ℝ) ≤ 0.0074 :=
    (Real.rpow_le_rpow_of_exponent_ge hinv0 (by linarith) (by norm_num)).trans t1
  have G3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have g1 : Real.Gamma (13 / 5) ≤ 1.516 := by
    have := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 2) (t := 3)
      (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.Gamma_two, G3, Real.one_rpow, one_mul,
      show (2 / 5 * 2 + 3 / 5 * 3 : ℝ) = 13 / 5 by norm_num] at this
    refine this.trans ?_
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 5 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (3 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have g2 : Real.Gamma (14 / 5) ≤ 2 := by
    have := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 2) (t := 3)
      (a := 1 / 5) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.Gamma_two, G3, Real.one_rpow, one_mul,
      show (1 / 5 * 2 + 4 / 5 * 3 : ℝ) = 14 / 5 by norm_num] at this
    refine this.trans ?_
    calc (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hexp : Real.exp (-(P.im * (Real.pi / 2))) ≤ 0.0000455 := by
    have h1 : -(P.im * (Real.pi / 2)) ≤ ((10 : ℕ) : ℝ) * (-1) := by push_cast; nlinarith
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [Real.exp_nat_mul]
    have h2 : Real.exp (-1) ≤ 0.36788 := by linarith [Real.exp_neg_one_lt_d9]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le h2 10).trans ?_
    norm_num
  have hs : 5 / 19 + 1 / (P.re - 9 / 10) ≤ 3.6 := by
    have : 1 / (P.re - 9 / 10) ≤ 10 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    norm_num at this ⊢; linarith
  have g10 : 0 < Real.Gamma (13 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have g20 : 0 < Real.Gamma (14 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  rw [epsBar, segErr]
  calc _ ≤ (1.6181 : ℝ) * (0.0074 * 1.516) + 1 / 90 * (0.0074 * 2) + 3.6 * 0.0000455 := by
        have : 0 < G := by linarith
        gcongr
        exact hG.2.le
    _ ≤ _ := by norm_num

/-! ### The simplified Newton map -/

noncomputable def A0 : ℂ := FF' P0

lemma A0_ne : A0 ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) FP0'_bound)

lemma mem_disc {P : ℂ} {ρ : ℝ} : P ∈ closedBall P0 ρ ↔ ‖P - P0‖ ≤ ρ := mem_closedBall_iff_norm

lemma FF'_close {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) : ‖FF' P - A0‖ ≤ 0.1461 * ‖P - P0‖ := by
  refine (convex_closedBall P0 (3 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := FF') (f' := FF'') (fun x hx => ?_) (fun x hx => FF''_bound (mem_disc.1 hx))
    (mem_closedBall_self (by norm_num)) (mem_disc.2 h)
  exact (FF'_hasDerivAt (by linarith [(disc_coords (mem_disc.1 hx)).1])).hasDerivWithinAt

/-- Taylor's formula at `P_0`. -/
lemma FF_taylor {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) :
    ‖FF P - FF P0 - A0 * (P - P0)‖ ≤ 0.0066 := by
  set v := P - P0 with hv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(P0 + t * v) - P0‖ ≤ 3 / 10 ∧ ‖(P0 + t * v) - P0‖ = t * ‖v‖ := by
    intro t ht
    have e : ‖(P0 + t * v) - P0‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ⟨by rw [e]; nlinarith [ht.1, ht.2, norm_nonneg v], e⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => FF (P0 + t * v) - FF P0 - A0 * (t * v)) ((FF' (P0 + t * v) - A0) * v) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * v) (1 * v) t :=
      (hasDerivAt_id t).ofReal_comp.mul_const v
    have hF := (FF_hasDerivAt (P := P0 + t * v)
      (by linarith [(disc_coords (hseg t ht).1).1])).comp t (hl.const_add P0)
    exact ((hF.sub_const (FF P0)).sub (hl.const_mul A0)).congr_deriv (by ring)
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 0.1461 * ‖v‖ ^ 2 / 2 * t ^ 2)
      (0.1461 * ‖v‖ ^ 2 * t) t := fun t =>
    ((hasDerivAt_pow 2 t).const_mul (0.1461 * ‖v‖ ^ 2 / 2)).congr_deriv (by push_cast; ring)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => FF (P0 + t * v) - FF P0 - A0 * (t * v))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp) hB
    (fun t ht => by
      obtain ⟨s1, s2⟩ := hseg t (Ico_subset_Icc_self ht)
      have := FF'_close s1
      rw [s2] at this
      rw [norm_mul]
      calc _ ≤ 0.1461 * (t * ‖v‖) * ‖v‖ := by gcongr
        _ = _ := by ring)
    (right_mem_Icc.2 zero_le_one)
  have e : P0 + ((1 : ℝ) : ℂ) * v = P := by rw [hv]; push_cast; ring
  rw [e] at key
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at key
  refine key.trans ?_
  have : ‖v‖ ^ 2 ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  norm_num at this ⊢; linarith

/-- The derivative of the remainder, by Cauchy's estimate on circles of radius `2/5`. -/
lemma eps_deriv {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) :
    HasDerivAt N_B (deriv N_B P) P ∧ ‖deriv N_B P - FF' P‖ ≤ 0.04625 := by
  have hball : ∀ w ∈ closedBall P (2 / 5), ‖w - P0‖ ≤ 7 / 10 := fun w hw => by
    have h1 := mem_closedBall_iff_norm.1 hw
    calc ‖w - P0‖ = ‖(w - P) + (P - P0)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hdN : ∀ w, ‖w - P0‖ ≤ 7 / 10 → DifferentiableAt ℂ N_B w := fun w hw =>
    N_B_differentiableAt (by linarith [(disc_coords hw).1])
  have hdF : ∀ w, ‖w - P0‖ ≤ 7 / 10 → HasDerivAt FF (FF' w) w := fun w hw =>
    FF_hasDerivAt (by linarith [(disc_coords hw).1])
  have hP : ‖P - P0‖ ≤ 7 / 10 := by linarith
  refine ⟨(hdN P hP).hasDerivAt, ?_⟩
  have hdiff : DifferentiableOn ℂ (fun w => N_B w - FF w) (closedBall P (2 / 5)) := fun w hw =>
    ((hdN w (hball w hw)).sub (hdF w (hball w hw)).differentiableAt).differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := P) (R := 2 / 5) (C := 0.0185)
    (f := fun w => N_B w - FF w) (by norm_num)
    (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
    (fun w hw => eps_bound (hball w (sphere_subset_closedBall hw)))
  have e : deriv (fun w => N_B w - FF w) P = deriv N_B P - FF' P :=
    ((hdN P hP).hasDerivAt.sub (hdF P hP)).deriv
  rw [e] at hc
  exact hc.trans (by norm_num)

lemma deriv_close {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) : ‖deriv N_B P - A0‖ ≤ 0.0901 := by
  have h1 := (eps_deriv h).2
  have h2 := FF'_close h
  calc ‖deriv N_B P - A0‖ = ‖(deriv N_B P - FF' P) + (FF' P - A0)‖ := by ring_nf
    _ ≤ 0.04625 + 0.1461 * (3 / 10) := (norm_add_le _ _).trans (by linarith)
    _ ≤ _ := by norm_num

/-- `P ↦ P - N_B(P)/F'(P_0)`. -/
noncomputable def TT (P : ℂ) : ℂ := P - N_B P / A0

lemma TT_fixed {P : ℂ} : TT P = P ↔ N_B P = 0 := by
  rw [TT, sub_eq_self, div_eq_zero_iff, or_iff_left A0_ne]

lemma TT_maps {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) : ‖TT P - P0‖ < 3 / 10 := by
  have hA := FP0'_bound
  change _ < ‖A0‖ at hA
  have e : TT P - P0 =
      -(((N_B P - FF P) + (FF P - FF P0 - A0 * (P - P0)) + FF P0) / A0) := by
    rw [TT]; have := A0_ne; field_simp; ring
  rw [e, norm_neg, norm_div, div_lt_iff₀ (by linarith)]
  have h1 := eps_bound (P := P) (by linarith)
  have h2 := FF_taylor h
  have h3 := FP0_bound
  calc _ ≤ ‖N_B P - FF P‖ + ‖FF P - FF P0 - A0 * (P - P0)‖ + ‖FF P0‖ :=
        (norm_add_le _ _).trans (by linarith [norm_add_le (N_B P - FF P) (FF P - FF P0 - A0 * (P - P0))])
    _ < 3 / 10 * 0.1453 := by norm_num at h1 h2 h3 ⊢; linarith
    _ ≤ _ := by gcongr

lemma TT_contract {P Q : ℂ} (hP : ‖P - P0‖ ≤ 3 / 10) (hQ : ‖Q - P0‖ ≤ 3 / 10) :
    ‖TT P - TT Q‖ ≤ 0.63 * ‖P - Q‖ := by
  have hA := FP0'_bound
  change _ < ‖A0‖ at hA
  refine (convex_closedBall P0 (3 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := TT) (f' := fun w => -((deriv N_B w - A0) / A0)) (fun w hw => ?_) (fun w hw => ?_)
    (mem_disc.2 hQ) (mem_disc.2 hP)
  · have h1 := (hasDerivAt_id w).sub ((eps_deriv (mem_disc.1 hw)).1.div_const A0)
    exact (h1.congr_deriv (by have := A0_ne; field_simp; ring)).hasDerivWithinAt
  · rw [norm_neg, norm_div, div_le_iff₀ (by linarith)]
    have := deriv_close (mem_disc.1 hw)
    norm_num at this hA ⊢; linarith

/-- **Proposition 2.1.**  `N_B` has exactly one zero in the disc `|P - P_0| < 3/10`,
`P_0 = 19/10 + (73/10) i`. -/
theorem existsUnique_zero : ∃! z : ℂ, ‖z - P0‖ < 3 / 10 ∧ N_B z = 0 := by
  have hmaps : MapsTo TT (closedBall P0 (3 / 10)) (closedBall P0 (3 / 10)) := fun P hP =>
    mem_disc.2 (TT_maps (mem_disc.1 hP)).le
  have hcon : ContractingWith (0.63 : NNReal) (hmaps.restrict TT _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun P Q => ?_⟩
    · rw [← NNReal.coe_lt_coe]; norm_num
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have := TT_contract (mem_disc.1 P.2) (mem_disc.1 Q.2)
      simpa using this
  obtain ⟨z, hz, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcon (mem_closedBall_self (by norm_num) : P0 ∈ closedBall P0 (3 / 10)) (edist_ne_top _ _)
  have hfix : TT z = z := hfix
  have hz := mem_disc.1 hz
  refine ⟨z, ⟨by simpa [hfix] using TT_maps hz, TT_fixed.1 hfix⟩, ?_⟩
  rintro w ⟨hw, hw0⟩
  have h := TT_contract hw.le hz
  rw [TT_fixed.2 hw0, hfix] at h
  have : ‖w - z‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The "in particular" of Proposition 2.1, the form used by later sections: a zero with
`Re z > 8/5 > 3/2` and `Im z > 7`.  The integral defining `N_B(z)` converges absolutely. -/
theorem exists_nonreal_zero :
    ∃ z : ℂ, N_B z = 0 ∧ 8 / 5 < z.re ∧ 7 < z.im ∧
      MeasureTheory.IntegrableOn
        (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-z)) (Ioi 0) := by
  obtain ⟨z, ⟨hz, h0⟩, -⟩ := existsUnique_zero
  have h1 := (Complex.abs_re_le_norm (z - P0)).trans_lt hz
  have h2 := (Complex.abs_im_le_norm (z - P0)).trans_lt hz
  rw [Complex.sub_re, P0_re] at h1
  rw [Complex.sub_im, P0_im] at h2
  have h3 : 8 / 5 < z.re := by linarith [(abs_lt.1 h1).1]
  exact ⟨z, h0, h3, by linarith [(abs_lt.1 h2).1], N_B_integrable (by linarith)⟩

/-- The zeros in the disc are simple: `N_B' ≠ 0` throughout the closed disc.  Together with
`existsUnique_zero` this is "exactly one zero" counted with multiplicity, as Rouché gives it. -/
theorem deriv_ne_zero {P : ℂ} (h : ‖P - P0‖ ≤ 3 / 10) : deriv N_B P ≠ 0 := by
  intro h0
  have h1 := deriv_close h
  have hA := FP0'_bound
  change _ < ‖A0‖ at hA
  rw [h0, zero_sub, norm_neg] at h1
  norm_num at h1 hA; linarith

end AIM397.NonrealZero
