/- F2, step 3. The normalising constants. `wishC` in closed form, and the ratio
`c_d / c'_{d-2} = d (d - 1) / 8` of paper Lemma 8 (here `d = m + 2`). -/
import B301Sharp.Wishart

open MeasureTheory
open scoped ENNReal BigOperators

namespace B301Lim

open B301Sharp

/-- `Γ(1/2) Γ(2/2) ⋯ Γ(k/2)`. -/
noncomputable def gP (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, Real.Gamma (((i : ℝ) + 1) / 2)

lemma gam_pos (i : ℕ) : 0 < Real.Gamma (((i : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)

lemma gP_pos (k : ℕ) : 0 < gP k := Finset.prod_pos fun i _ => gam_pos i

lemma gP_zero : gP 0 = 1 := Finset.prod_range_zero _

lemma gP_succ (k : ℕ) : gP (k + 1) = gP k * Real.Gamma (((k : ℝ) + 1) / 2) :=
  Finset.prod_range_succ _ _

/-- `√(1/2)`. -/
noncomputable def hh : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)

lemma hh_pos : 0 < hh := Real.rpow_pos_of_pos (by norm_num) _

lemma half_rpow (n : ℕ) : (1 / 2 : ℝ) ^ ((n : ℝ) / 2) = hh ^ n := by
  have h : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
  rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), h]

lemma hh_sq : hh ^ 2 = 1 / 2 := by
  have h : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [← half_rpow 2, h, Real.rpow_one]

lemma rowc_eq (k j : ℕ) :
    rowc k j = hh ^ (j + 1) / Real.Gamma (((j : ℝ) + 1) / 2) * (hh / √Real.pi) ^ k := by
  have h : ((j : ℝ) + 1) / 2 = ((j + 1 : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_add, Nat.cast_one]
  have h1 : (1 / 2 : ℝ) ^ (((j : ℝ) + 1) / 2) = hh ^ (j + 1) := by rw [h, half_rpow]
  unfold rowc
  rw [h1, Real.Gamma_one_half_eq]
  rfl

/-- One step of the recursion for `wishC`. -/
lemma row_const (k j : ℕ) :
    ENNReal.ofReal (rowc k j) * daConst k * ENNReal.ofReal (Real.Gamma (((k : ℝ) + 1) / 2)) *
      ENNReal.ofReal (Real.Gamma (((j : ℝ) + 1) / 2)) =
      ENNReal.ofReal (√Real.pi * hh ^ (k + 1 + j)) := by
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hG := gam_pos j
  have hr := rowc_pos k j
  rw [mul_assoc (ENNReal.ofReal (rowc k j)), daConst_mul, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (mul_pos hr (pow_pos hs _)).le]
  refine congrArg ENNReal.ofReal ?_
  rw [rowc_eq]
  set s := √Real.pi
  set G := Real.Gamma (((j : ℝ) + 1) / 2)
  have h1 : (hh / s) ^ k * s ^ (k + 1) = hh ^ k * s := by
    rw [div_pow, pow_succ, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hs k).ne']
  have h2 : hh ^ (j + 1) / G * G = hh ^ (j + 1) := div_mul_cancel₀ _ hG.ne'
  calc hh ^ (j + 1) / G * (hh / s) ^ k * s ^ (k + 1) * G
      = hh ^ (j + 1) / G * G * ((hh / s) ^ k * s ^ (k + 1)) := by ring
    _ = hh ^ (j + 1) * (hh ^ k * s) := by rw [h1, h2]
    _ = s * hh ^ (k + 1 + j) := by ring

/-- `wishC` in closed form. -/
lemma wishC_formula : ∀ (k j n : ℕ), n = k + j →
    wishC n k * ENNReal.ofReal (gP n * gP k) =
      ENNReal.ofReal ((√Real.pi * hh ^ n) ^ k * gP j)
  | 0, j, n, h => by
    have h1 : n = j := by omega
    have h2 : wishC n 0 = 1 := rfl
    rw [h1] at h2 ⊢
    rw [h2, gP_zero, pow_zero, one_mul, one_mul, mul_one]
  | k + 1, j, n, h => by
    have ih := wishC_formula k (j + 1) n (by omega)
    have hj : n - k - 1 = j := by omega
    have hw : wishC n (k + 1) = wishC n k * (ENNReal.ofReal (rowc k j) * daConst k) := by
      rw [← hj]
      rfl
    have hr := row_const k j
    have hn : k + 1 + j = n := h.symm
    rw [hn] at hr
    have hs : 0 ≤ √Real.pi * hh ^ n := mul_nonneg (Real.sqrt_nonneg _) (pow_pos hh_pos n).le
    have hG0 : ENNReal.ofReal (Real.Gamma (((j : ℝ) + 1) / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (gam_pos j)).ne'
    refine (ENNReal.mul_left_inj hG0 ENNReal.ofReal_ne_top).1 ?_
    calc wishC n (k + 1) * ENNReal.ofReal (gP n * gP (k + 1)) *
          ENNReal.ofReal (Real.Gamma (((j : ℝ) + 1) / 2))
        = wishC n k * ENNReal.ofReal (gP n * gP k) *
          (ENNReal.ofReal (rowc k j) * daConst k *
            ENNReal.ofReal (Real.Gamma (((k : ℝ) + 1) / 2)) *
            ENNReal.ofReal (Real.Gamma (((j : ℝ) + 1) / 2))) := by
          rw [hw, gP_succ, ← mul_assoc (gP n), ENNReal.ofReal_mul (mul_pos (gP_pos n) (gP_pos k)).le]
          ring
      _ = ENNReal.ofReal ((√Real.pi * hh ^ n) ^ k * gP (j + 1)) *
          ENNReal.ofReal (√Real.pi * hh ^ n) := by rw [ih, hr]
      _ = ENNReal.ofReal ((√Real.pi * hh ^ n) ^ (k + 1) * gP j) *
          ENNReal.ofReal (Real.Gamma (((j : ℝ) + 1) / 2)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs k) (gP_pos _).le),
            ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs _) (gP_pos _).le), gP_succ]
          refine congrArg ENNReal.ofReal ?_
          ring

lemma eq_div_of_mul {A : ℝ≥0∞} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : A * ENNReal.ofReal a = ENNReal.ofReal b) : A = ENNReal.ofReal (b / a) := by
  refine (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [h, ← ENNReal.ofReal_mul (div_nonneg hb ha.le), div_mul_cancel₀ _ ha.ne']

lemma gP_five : gP 5 = Real.pi / 2 * Real.Gamma (5 / 2) := by
  have h3 : Real.Gamma (3 / 2) = 1 / 2 * √Real.pi := by
    have h : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h4 : Real.Gamma 2 = 1 := by
    have h : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have a0 : (((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  have a1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have a2 : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
  have a3 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  have a4 : (((4 : ℕ) : ℝ) + 1) / 2 = 5 / 2 := by norm_num
  have hs : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [gP_succ 4, gP_succ 3, gP_succ 2, gP_succ 1, gP_succ 0, gP_zero, a0, a1, a2, a3, a4, h3, h4,
    Real.Gamma_one_half_eq, Real.Gamma_one]
  linear_combination (Real.Gamma (5 / 2) / 2) * hs

/-- The factor between the densities of `χ²_{m+5}` and `r^{m/2} χ²₅`. -/
noncomputable def tT (m : ℕ) : ℝ :=
  hh ^ m * Real.Gamma (5 / 2) / Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2)

/-- **The ratio of the constants.** -/
theorem const_ratio (m : ℕ) :
    wishC (m + 2) (m + 2) * ENNReal.ofReal (tT m) =
      ENNReal.ofReal (((m : ℝ) + 1) * ((m : ℝ) + 2) / 8) * wishC (m + 5) m := by
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hA := eq_div_of_mul (mul_pos (gP_pos (m + 2)) (gP_pos (m + 2)))
    (mul_pos (pow_pos (mul_pos hs (pow_pos hh_pos _)) _) (gP_pos 0)).le
    (wishC_formula (m + 2) 0 (m + 2) rfl)
  have hB := eq_div_of_mul (mul_pos (gP_pos (m + 5)) (gP_pos m))
    (mul_pos (pow_pos (mul_pos hs (pow_pos hh_pos _)) _) (gP_pos 5)).le
    (wishC_formula m 5 (m + 5) rfl)
  have h52 : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hT : 0 ≤ tT m := div_nonneg (mul_pos (pow_pos hh_pos m) h52).le (gam_pos (m + 4)).le
  have hK : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) / 8 := by positivity
  rw [hA, hB, ← ENNReal.ofReal_mul' hT, ← ENNReal.ofReal_mul hK]
  refine congrArg ENNReal.ofReal ?_
  -- the Gamma factors
  have g3 : Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) =
      ((m : ℝ) + 1) / 2 * Real.Gamma (((m : ℝ) + 1) / 2) := by
    have h : (((m + 2 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 1) / 2 + 1 := by push_cast; ring
    rw [h, Real.Gamma_add_one (by positivity)]
  have g4 : Real.Gamma ((((m + 3 : ℕ) : ℝ) + 1) / 2) =
      ((m : ℝ) + 2) / 2 * Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / 2) := by
    have h : (((m + 3 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 + 1 := by push_cast; ring
    have h' : (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 := by push_cast; ring
    rw [h, h', Real.Gamma_add_one (by positivity)]
  have p2 : gP (m + 2) = gP m * Real.Gamma (((m : ℝ) + 1) / 2) *
      Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / 2) := by rw [gP_succ (m + 1), gP_succ m]
  have p5 : gP (m + 5) = gP (m + 2) * Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) *
      Real.Gamma ((((m + 3 : ℕ) : ℝ) + 1) / 2) * Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2) := by
    rw [gP_succ (m + 4), gP_succ (m + 3), gP_succ (m + 2)]
  have hg1 := gam_pos m
  have hg2 := gam_pos (m + 1)
  have hg5 := gam_pos (m + 4)
  have hp := gP_pos m
  have hpw : (√Real.pi * hh ^ (m + 2)) ^ (m + 2) * hh ^ m =
      Real.pi / 4 * (√Real.pi * hh ^ (m + 5)) ^ m := by
    have h4 : √Real.pi ^ 2 * (hh ^ 2) ^ 2 = Real.pi / 4 := by
      rw [Real.sq_sqrt Real.pi_pos.le, hh_sq]
      ring
    rw [← h4]
    ring
  unfold tT
  rw [p5, g3, g4, p2, gP_five, gP_zero]
  set X := (√Real.pi * hh ^ (m + 5)) ^ m
  set W := (√Real.pi * hh ^ (m + 2)) ^ (m + 2)
  set g1 := Real.Gamma (((m : ℝ) + 1) / 2)
  set g2 := Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / 2)
  set g5 := Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2)
  set G := Real.Gamma (5 / 2)
  set p := gP m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hd1 : p * g1 * g2 * (p * g1 * g2) * g5 ≠ 0 := by positivity
  have hd2 : p * g1 * g2 * (((m : ℝ) + 1) / 2 * g1) * (((m : ℝ) + 2) / 2 * g2) * g5 * p ≠ 0 := by
    positivity
  have e1 : W * 1 / (p * g1 * g2 * (p * g1 * g2)) * (hh ^ m * G / g5) =
      (Real.pi / 4 * X * G) / (p * g1 * g2 * (p * g1 * g2) * g5) := by
    rw [div_mul_div_comm, ← hpw]
    refine congrArg (fun q : ℝ => q / (p * g1 * g2 * (p * g1 * g2) * g5)) ?_
    ring
  have e2 : ((m : ℝ) + 1) * ((m : ℝ) + 2) / 8 * (X * (Real.pi / 2 * G) /
        (p * g1 * g2 * (((m : ℝ) + 1) / 2 * g1) * (((m : ℝ) + 2) / 2 * g2) * g5 * p)) =
      (((m : ℝ) + 1) * ((m : ℝ) + 2) / 8 * (X * (Real.pi / 2 * G))) /
        (p * g1 * g2 * (((m : ℝ) + 1) / 2 * g1) * (((m : ℝ) + 2) / 2 * g2) * g5 * p) :=
    mul_div_assoc' _ _ _
  rw [e1, e2, div_eq_div_iff hd1 hd2]
  ring

end B301Lim

#print axioms B301Lim.wishC_formula
#print axioms B301Lim.const_ratio
