/-
Step M3, probability part, in the public package's coordinates (`eigO`: ordered eigenvalues `μ` of
`XᵀX` times an independent Haar orthogonal matrix `O`; `g_j = μ_j / d`).
`R` = the public note `uniform-power-rate.md`, section 6, "Probability of G6":
`P(γ ≤ H e S⁴) ≤ C H² / d`, `γ = 1 - g₁/g₂`, `S = 1 + ∑_{j≥2} g₂/g_j`, `e = X₀ + |m̃| + 2 g₂`.
-/
import B301Sharp.F3

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators

namespace B301Sharp

/-! ### The trace: `E (tr W/d - 1)⁴ = O(d⁻²)` -/

/-- `m = tr W / d - 1` as a function of the eigenvalues of `XᵀX`. -/
noncomputable def mDev {d : ℕ} (μ : Fin d → ℝ) : ℝ := (∑ i, μ i) / (d : ℝ) ^ 2 - 1

lemma measurable_mDev {d : ℕ} : Measurable (mDev : (Fin d → ℝ) → ℝ) := by
  unfold mDev
  fun_prop

lemma pow_four_le_exp (x : ℝ) : x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h : ∀ y : ℝ, 0 ≤ y → y ^ 4 ≤ 24 * Real.exp y := fun y hy => by
    have h1 := Real.pow_div_factorial_le_exp y hy 4
    have h2 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h2, div_le_iff₀ (by norm_num)] at h1
    linarith
  rcases le_total 0 x with hx | hx
  · have := h x hx
    have := Real.exp_pos (-x)
    linarith
  · have h1 := h (-x) (by linarith)
    have := Real.exp_pos x
    have e : (-x) ^ 4 = x ^ 4 := by ring
    linarith

/-- One column: `E (|x|²/d - 1)⁴ ≤ 400/d²`. -/
lemma col_fourth {d : ℕ} (hd : 16 ≤ d) :
    ∫⁻ x, ENNReal.ofReal ((‖x‖ ^ 2 / d - 1) ^ 4) ∂stdGaussian (B301.E d) ≤
      ENNReal.ofReal (400 / (d : ℝ) ^ 2) := by
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set r : ℝ := √d with hr
  have hr2 : r ^ 2 = d := Real.sq_sqrt hd0.le
  have hr4 : 4 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hr0 : 0 < r := by linarith
  have ht : |1 / r| ≤ 1 / 4 := by
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) hr4
  have ht' : |-(1 / r)| ≤ 1 / 4 := by rwa [abs_neg]
  have key : ∀ t : ℝ, |t| ≤ 1 / 4 → t ^ 2 = 1 / d →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(t * d))) * ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))
        ∂stdGaussian (B301.E d) ≤ ENNReal.ofReal (Real.exp 2) := by
    intro t h1 h2
    rw [lintegral_const_mul _ (B301.pl_measurable_exp_normSq d t)]
    refine (mul_le_mul' le_rfl (B301.pl_mgf_normSq d h1)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have : (d : ℝ) * (t + 2 * t ^ 2) = t * d + 2 := by
      rw [h2]; field_simp
    linarith
  have hs : (1 / r) ^ 2 = 1 / d := by rw [div_pow, one_pow, hr2]
  have k1 := key (1 / r) ht hs
  have k2 := key (-(1 / r)) ht' (by rw [neg_sq, hs])
  have hpt : ∀ x : B301.E d, ENNReal.ofReal ((‖x‖ ^ 2 / d - 1) ^ 4) ≤
      ENNReal.ofReal (24 / (d : ℝ) ^ 2) *
        (ENNReal.ofReal (Real.exp (-(1 / r * d))) * ENNReal.ofReal (Real.exp (1 / r * ‖x‖ ^ 2)) +
          ENNReal.ofReal (Real.exp (-(-(1 / r) * d))) *
            ENNReal.ofReal (Real.exp (-(1 / r) * ‖x‖ ^ 2))) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    set y : ℝ := r * (‖x‖ ^ 2 / d - 1) with hy
    have e1 : -(1 / r * d) + 1 / r * ‖x‖ ^ 2 = y := by
      rw [hy, ← hr2]; field_simp; ring
    have e2 : -(-(1 / r) * d) + -(1 / r) * ‖x‖ ^ 2 = -y := by rw [← e1]; ring
    rw [e1, e2]
    have h1 := pow_four_le_exp y
    have e3 : y ^ 4 = (d : ℝ) ^ 2 * (‖x‖ ^ 2 / d - 1) ^ 4 := by
      rw [hy, mul_pow, ← hr2]; ring
    rw [e3] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left ((B301.pl_measurable_exp_normSq d _).const_mul _)]
  refine (mul_le_mul' le_rfl (add_le_add k1 k2)).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp 2 ≤ 8 := by
    have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 := Real.exp_one_lt_d9
    have h5 := Real.exp_pos 1
    rw [h3]
    nlinarith
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- The same for a diagonal entry of `W`. -/
lemma diag_fourth {d : ℕ} (hd : 16 ≤ d) (i : Fin d) :
    ∫⁻ G : Fin d → Fin d → ℝ, ENNReal.ofReal ((gramS G i i / d - 1) ^ 4)
      ∂(Measure.pi fun _ => gaussN d) ≤ ENNReal.ofReal (400 / (d : ℝ) ^ 2) := by
  let f : (Fin d → Fin d → ℝ) → B301.E d := fun G => WithLp.toLp 2 fun l => G l i
  have hc : Measurable fun (G : Fin d → Fin d → ℝ) (l : Fin d) => G l i :=
    Measurable.of_eval fun l => (measurable_pi_apply i).comp (measurable_pi_apply l)
  have hf : Measurable f := (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hc
  have hmap : (Measure.pi fun _ : Fin d => gaussN d).map f = stdGaussian (B301.E d) := by
    have e : (Measure.pi fun _ : Fin d => gaussN d).map f =
        ((Measure.pi fun _ : Fin d => gaussN d).map fun G l => G l i).map (WithLp.toLp 2) :=
      (Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hc).symm
    rw [e, map_col i, map_toLp]
  have hpt : ∀ G : Fin d → Fin d → ℝ, ENNReal.ofReal ((gramS G i i / d - 1) ^ 4) =
      (fun x : B301.E d => ENNReal.ofReal ((‖x‖ ^ 2 / d - 1) ^ 4)) (f G) := by
    intro G
    have h1 : ‖f G‖ ^ 2 = gramS G i i := by
      rw [EuclideanSpace.real_norm_sq_eq, gramS_apply]
      exact Finset.sum_congr rfl fun l _ => sq (G l i)
    change _ = ENNReal.ofReal ((‖f G‖ ^ 2 / d - 1) ^ 4)
    rw [h1]
  have hF : Measurable fun x : B301.E d => ENNReal.ofReal ((‖x‖ ^ 2 / d - 1) ^ 4) :=
    Measurable.ennreal_ofReal (by fun_prop)
  rw [lintegral_congr hpt]
  refine (lintegral_map hF hf).symm.le.trans ?_
  rw [hmap]
  exact col_fourth hd

/-- `tr (Oᵀ diag(μ) O) = ∑ μ`. -/
lemma trace_conj {d : ℕ} (μ : Fin d → ℝ) (O : OGrp d) :
    ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal μ * (O : Matrix (Fin d) (Fin d) ℝ)).trace =
      ∑ i, μ i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ogrp_right, Matrix.one_mul, Matrix.trace_diagonal]

/-- **`E m⁴ ≤ 400/d²`** (the paper has `O(d⁻⁴)`; this is enough). -/
theorem mDev_fourth {d : ℕ} (hd : 16 ≤ d) :
    ∫⁻ p : (Fin d → ℝ) × OGrp d, ENNReal.ofReal (mDev p.1 ^ 4) ∂eigO d ≤
      ENNReal.ofReal (400 / (d : ℝ) ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let f : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞ := fun M =>
    ENNReal.ofReal ((M.trace / (d : ℝ) ^ 2 - 1) ^ 4)
  have hf : Measurable fun M : Fin d → Fin d → ℝ => f (Matrix.of M) := by
    have h1 : Measurable fun M : Fin d → Fin d → ℝ => ∑ i, M i i :=
      Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp (measurable_pi_apply i)
    exact (((h1.div_const _).sub_const _).pow_const 4).ennreal_ofReal
  have h1 := lint_eigO_mat hf
  have h2 : ∀ p : (Fin d → ℝ) × OGrp d, f ((p.2 : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      Matrix.diagonal p.1 * (p.2 : Matrix (Fin d) (Fin d) ℝ)) =
        ENNReal.ofReal (mDev p.1 ^ 4) := fun p => by
    simp only [f, trace_conj]
    rfl
  simp only [h2] at h1
  rw [h1]
  have hpt : ∀ G : Fin d → Fin d → ℝ, f (gramS G) ≤
      ∑ i, ENNReal.ofReal (1 / d) * ENNReal.ofReal ((gramS G i i / d - 1) ^ 4) := by
    intro G
    simp only [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / d)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ
      (fun _ : Fin d => (1 : ℝ) / d) (fun i => gramS G i i / d - 1)
      (fun _ _ => by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp) (n := 4) (by decide)
    refine le_trans (le_of_eq ?_) h3
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    change (∑ i, gramS G i i) / (d : ℝ) ^ 2 - 1 = _
    field_simp
  have hm : ∀ i : Fin d, Measurable fun G : Fin d → Fin d → ℝ =>
      ENNReal.ofReal ((gramS G i i / d - 1) ^ 4) := fun i => by
    simp only [gramS_apply]
    fun_prop
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
  simp only [lintegral_const_mul _ (hm _)]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (diag_fourth hd i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul hd0.le]
  rw [mul_one_div_cancel hd0.ne', ENNReal.ofReal_one, one_mul]

/-! ### The quantities `S` and `e` of the paper -/

variable {m : ℕ}

/-- The paper's `S = 1 + ∑_{j≥2} g₂/g_j`, from `b = (μ₂, μ₃, …)`. -/
noncomputable def Sb (b : Fin (m + 1 + 1) → ℝ) : ℝ := 2 + sumR b

/-- `m̃`: the trace deviation with `g₁` replaced by `g₂`. -/
noncomputable def mTilde (b : Fin (m + 1 + 1) → ℝ) : ℝ :=
  (b 0 + ∑ i, b i) / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 - 1

/-- The paper's `e = X₀ + |m̃| + 2 g₂`; the outer absolute values only matter off the support. -/
noncomputable def eb (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) : ℝ :=
  |Xb b O| + |mTilde b| + 2 * |b 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)|

lemma eb_nonneg (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) : 0 ≤ eb b O := by
  unfold eb; positivity

lemma measurable_Sb : Measurable (Sb : (Fin (m + 1 + 1) → ℝ) → ℝ) := measurable_sumR.const_add 2

lemma measurable_mTilde : Measurable (mTilde : (Fin (m + 1 + 1) → ℝ) → ℝ) := by
  unfold mTilde; fun_prop

lemma measurable_eb :
    Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => eb q.1 q.2 := by
  have h1 := continuous_abs.measurable.comp (measurable_Xb (m := m + 1))
  have h2 : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => |mTilde q.1| :=
    continuous_abs.measurable.comp (measurable_mTilde.comp measurable_fst)
  have h3 : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      2 * |q.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)| :=
    by
      have h4 : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => q.1 0 :=
        (measurable_pi_apply 0).comp measurable_fst
      have h5 : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
          |q.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)| := continuous_abs.measurable.comp (h4.div_const _)
      exact h5.const_mul 2
  exact (h1.add h2).add h3

/-- The threshold `H e S⁴`. -/
noncomputable def thr (H : ℝ) (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) : ℝ :=
  H * eb b O * Sb b ^ 4

lemma measurable_thr (H : ℝ) :
    Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => thr H q.1 q.2 :=
  (measurable_eb.const_mul H).mul ((measurable_Sb.comp measurable_fst).pow_const 4)

/-- `m̃` against `m`: `|m̃| ≤ |m| + g₂/d`. -/
lemma abs_mTilde_le {μ : Fin (m + 1 + 1 + 1) → ℝ} (hμ : μ ∈ ordPos (m + 1 + 1 + 1)) :
    |mTilde (tl μ)| ≤ |mDev μ| + tl μ 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
  have hD0 := dpos (m + 1)
  have hD1 : (1 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have h01 : μ 0 < tl μ 0 := hμ.1 (Fin.succ_pos 0)
  have h0 : 0 < μ 0 := hμ.2 0
  have e : mTilde (tl μ) = mDev μ + (tl μ 0 - μ 0) / D ^ 2 := by
    unfold mTilde mDev
    rw [Fin.sum_univ_succ μ]
    change (tl μ 0 + ∑ i, tl μ i) / D ^ 2 - 1 = (μ 0 + ∑ i, tl μ i) / D ^ 2 - 1 + _
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_div_iff₀ (by positivity) hD0]
  have h2 : (tl μ 0 - μ 0) * D ≤ tl μ 0 * D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
  have h3 : tl μ 0 * D ≤ tl μ 0 * D ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  exact h2.trans h3

/-- `139971 · 2¹⁶ · 16! · 3`. -/
noncomputable def cS : ℝ := 139971 * (2 ^ 16 * ((Nat.factorial 16 : ℕ) : ℝ)) * 3

lemma cS_pos : 0 < cS := by unfold cS; positivity

/-- The pointwise inequality behind the Cauchy–Schwarz step. -/
lemma e_sq_le {D x y t S E : ℝ} (hD : 1 ≤ D) (hS : 1 ≤ S) (ht : 0 ≤ t) (htS : t * D ≤ 72 * S)
    (hE0 : 0 ≤ E) (hE : E ≤ |x| + (|y| + t) + 2 * t) :
    E ^ 2 * S ^ 8 ≤ 3 / 2 * D * x ^ 4 + 3 / 2 * D * y ^ 4 + 139971 * S ^ 16 / D := by
  have hD0 : 0 < D := by linarith
  have h1 : E ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 27 * t ^ 2 := by
    have h := pow_le_pow_left₀ hE0 hE 2
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have h3 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (|x| - 3 * t), sq_nonneg (|y| - 3 * t)]
  have amgm : ∀ z : ℝ, 3 * z ^ 2 * S ^ 8 ≤ 3 / 2 * D * z ^ 4 + 3 / 2 * (S ^ 16 / D) := by
    intro z
    have h2 : 3 / 2 * D * z ^ 4 + 3 / 2 * (S ^ 16 / D) - 3 * z ^ 2 * S ^ 8 =
        3 / 2 * (D * z ^ 2 - S ^ 8) ^ 2 / D := by
      field_simp
      ring
    have h3 : 0 ≤ 3 / 2 * (D * z ^ 2 - S ^ 8) ^ 2 / D := by positivity
    linarith
  have h4 : 27 * t ^ 2 * S ^ 8 ≤ 139968 * (S ^ 16 / D) := by
    have h5 : (t * D) ^ 2 ≤ (72 * S) ^ 2 := pow_le_pow_left₀ (by positivity) htS 2
    have h6 : S ^ 10 ≤ S ^ 16 := pow_le_pow_right₀ hS (by norm_num)
    have h7 : S ^ 16 / D ^ 2 ≤ S ^ 16 / D :=
      div_le_div_of_nonneg_left (by positivity) hD0 (by nlinarith)
    have h8 : t ^ 2 * S ^ 8 ≤ 5184 * (S ^ 16 / D ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc t ^ 2 * S ^ 8 * D ^ 2 = (t * D) ^ 2 * S ^ 8 := by ring
        _ ≤ (72 * S) ^ 2 * S ^ 8 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = 5184 * S ^ 10 := by ring
        _ ≤ 5184 * S ^ 16 := by linarith
    linarith
  have h9 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ S ^ 8)
  have h10 : 139971 * S ^ 16 / D = 139971 * (S ^ 16 / D) := mul_div_assoc _ _ _
  rw [h10]
  linarith [amgm x, amgm y]

/-- `S¹⁶` against the exponential moment. -/
lemma S16_le {R : ℝ} (hR : 0 ≤ R) :
    139971 * (2 + R) ^ 16 ≤ cS * Real.exp (R / 2) := by
  have h1 := pow_le_exp_half (by linarith : 0 ≤ 2 + R) 16
  have h2 : Real.exp ((2 + R) / 2) ≤ 3 * Real.exp (R / 2) := by
    have e : (2 + R) / 2 = 1 + R / 2 := by ring
    rw [e, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2
    (by positivity : (0 : ℝ) ≤ 2 ^ 16 * ((Nat.factorial 16 : ℕ) : ℝ)))
  unfold cS
  linarith

/-- `E e^{R/2} ≤ 8` on pairs, `R = ∑_{j≥3} g₂/g_j`. -/
lemma exp_moment (m : ℕ) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal (Real.exp (sumR (tl p.1) / 2)) ∂eigO (m + 1 + 1 + 1) ≤ ENNReal.ofReal 8 := by
  have hE : Measurable fun μ : Fin (m + 1 + 1 + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (sumR (tl μ) / 2)) :=
    (Real.measurable_exp.comp
      ((measurable_sumR.comp measurable_tl).div_const 2)).ennreal_ofReal
  have h1 : MeasurePreserving Prod.fst (eigO (m + 1 + 1 + 1)) (eigD (m + 1 + 1 + 1)) :=
    measurePreserving_fst
  have h2 := h1.lintegral_comp hE
  rw [h2, lint_eigD hE]
  have h5 := law_exp_sumR (n := m + 1 + 1 + 1) (le_refl _) (by omega)
    (H := fun _ : Fin (m + 1) → ℝ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h5
  exact h5

lemma measurable_expR (m : ℕ) :
    Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (Real.exp (sumR (tl p.1) / 2)) :=
  (Real.measurable_exp.comp
    ((measurable_sumR.comp (measurable_tl.comp measurable_fst)).div_const 2)).ennreal_ofReal

/-- **`E[(H e S⁴)² ; ‖W‖ ≤ 36] ≤ 5·10²⁴ H²/d`.** -/
theorem thr_sq_moment (hm : 13 ≤ m) (H : ℝ) :
    ∫⁻ p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal (thr H (tl p.1) p.2 ^ 2) *
        (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) (tl p.1)
          ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (5 * 10 ^ 24 * H ^ 2 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hX := X_moment_four (m := m) (by omega)
  have hM := mDev_fourth (d := m + 1 + 1 + 1) (by omega)
  have hE := exp_moment m
  have hD1 : (1 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have htD : ∀ b0 : ℝ, b0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) * ((m + 1 + 1 + 1 : ℕ) : ℝ) = b0 :=
    fun b0 => div_mul_cancel₀ _ (dpos (m + 1)).ne'
  have hD0 := dpos (m + 1)
  have hpt : ∀ᵐ p ∂eigO (m + 1 + 1 + 1), ENNReal.ofReal (thr H (tl p.1) p.2 ^ 2) *
      (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) (tl p.1) ≤
      ENNReal.ofReal (H ^ 2) * (ENNReal.ofReal (3 / 2 * ((m + 1 + 1 + 1 : ℕ) : ℝ)) *
          (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) +
        (ENNReal.ofReal (3 / 2 * ((m + 1 + 1 + 1 : ℕ) : ℝ)) * ENNReal.ofReal (mDev p.1 ^ 4) +
        ENNReal.ofReal (cS / ((m + 1 + 1 + 1 : ℕ) : ℝ)) *
          ENNReal.ofReal (Real.exp (sumR (tl p.1) / 2)))) := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hB : tl p.1 ∈ BS (m + 1)
    · have h3 : wB p = 1 := Set.indicator_of_mem hB _
      have hb := tl_ordPos hp
      have hR := sumR_nonneg hb
      have ht : 0 < tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ) := div_pos (hb.2 0) hD0
      have h4 := second_BS (by omega) hb hB
      have h5 := e_sq_le (x := Xb (tl p.1) p.2) (y := mDev p.1)
        (t := tl p.1 0 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) (S := Sb (tl p.1)) (E := eb (tl p.1) p.2)
        hD1 (by unfold Sb; linarith) ht.le (by rw [htD]; unfold Sb; linarith) (eb_nonneg _ _) (by
          unfold eb
          rw [abs_of_pos ht]
          linarith [abs_mTilde_le hp])
      have h6 := S16_le hR
      rw [Set.indicator_of_mem hB, Pi.one_apply, mul_one, h3, one_mul,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (div_nonneg cS_pos.le hD0.le),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (div_nonneg cS_pos.le hD0.le)
          (Real.exp_pos _).le),
        ← ENNReal.ofReal_add (by positivity) (add_nonneg (by positivity)
          (mul_nonneg (div_nonneg cS_pos.le hD0.le) (Real.exp_pos _).le)),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : thr H (tl p.1) p.2 ^ 2 = H ^ 2 * (eb (tl p.1) p.2 ^ 2 * Sb (tl p.1) ^ 8) := by
        unfold thr; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg H)
      have h7 := div_le_div_of_nonneg_right h6 hD0.le
      rw [mul_div_right_comm] at h7
      change _ ≤ 3 / 2 * _ * _ + (3 / 2 * _ * _ + cS / _ * _)
      have h8 : 139971 * Sb (tl p.1) ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ≤
          cS / ((m + 1 + 1 + 1 : ℕ) : ℝ) * Real.exp (sumR (tl p.1) / 2) := by
        refine le_trans (div_le_div_of_nonneg_right h6 hD0.le) (le_of_eq ?_)
        ring
      linarith
    · rw [Set.indicator_of_notMem hB, mul_zero]
      exact zero_le
  have mX : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have mM : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (mDev p.1 ^ 4) :=
    ((measurable_mDev.comp measurable_fst).pow_const 4).ennreal_ofReal
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (mX.const_mul _),
    lintegral_add_left (mM.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hX)
    (add_le_add (mul_le_mul' le_rfl hM) (mul_le_mul' le_rfl hE)))).trans ?_
  have hcS : cS * 8 ≤ 4.7 * 10 ^ 24 := by
    unfold cS
    norm_num [Nat.factorial]
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have hc0 : 0 ≤ cS / D := div_nonneg cS_pos.le hD0.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : H ^ 2 * (3 / 2 * D * (10 ^ 16 / D ^ 2) + (3 / 2 * D * (400 / D ^ 2) + cS / D * 8)) =
      H ^ 2 * (3 / 2 * 10 ^ 16 + 600 + cS * 8) / D := by
    field_simp
    ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hD0.le
  have : H ^ 2 * (3 / 2 * 10 ^ 16 + 600 + cS * 8) ≤ H ^ 2 * (5 * 10 ^ 24) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg H)
  linarith

/-- **`P(‖W‖ ≤ 36, γ ≤ H e S⁴) ≤ 5·10²⁴ H²/d`.** The threshold is random; it depends only on
`g₂, g₃, …` and on the eigenvectors, as in the paper. -/
theorem prob_gap_thr (hm : 13 ≤ m) {H : ℝ} (hH : 0 ≤ H) :
    eigO (m + 1 + 1 + 1) ({p | tl p.1 ∈ BS (m + 1)} ∩ gapP (thr H)) ≤
      ENNReal.ofReal (5 * 10 ^ 24 * H ^ 2 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hBm : MeasurableSet {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      tl p.1 ∈ BS (m + 1)} := (measurable_tl.comp measurable_fst) (measurableSet_BS (m + 1))
  have hHm : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) q.1 :=
    (measurable_one.indicator (measurableSet_BS (m + 1))).comp measurable_fst
  have h1 := gapP_le (X := thr H) (measurable_thr H)
    (fun b O => mul_nonneg (mul_nonneg hH (eb_nonneg b O)) (by positivity))
    (H := fun b _ => (BS (m + 1)).indicator (1 : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞) b) hHm
  refine le_trans ?_ (h1.trans (thr_sq_moment hm H))
  rw [← lintegral_indicator_one (hBm.inter (measurableSet_gapP (measurable_thr H)))]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      tl p.1 ∈ BS (m + 1)} ∩ gapP (thr H)
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.2,
      Set.indicator_of_mem (show tl p.1 ∈ BS (m + 1) from hp.1)]
    exact le_rfl
  · rw [Set.indicator_of_notMem hp]
    exact zero_le

/-- `P(∑_{j≥3} g₂/g_j > √d) ≤ 64/d`; with `‖W‖ ≤ 36` this bounds `g₂` by `72/√d`. -/
theorem prob_sumR_large (m : ℕ) :
    eigO (m + 1 + 1 + 1) {p | p.1 ∈ ordPos (m + 1 + 1 + 1) ∧
        √((m + 1 + 1 + 1 : ℕ) : ℝ) < sumR (tl p.1)} ≤
      ENNReal.ofReal (64 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hD0 := dpos (m + 1)
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have h1 := meas_ge_le_lintegral_div (μ := eigO (m + 1 + 1 + 1)) (measurable_expR m).aemeasurable
    (ε := ENNReal.ofReal (D / 8)) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
  refine (measure_mono ?_).trans (h1.trans ((ENNReal.div_le_div_right (exp_moment m) _).trans
    (le_of_eq ?_)))
  · rintro p ⟨hp, hR⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hR0 := sumR_nonneg (tl_ordPos hp)
    have h2 := pow_le_exp_half hR0 2
    have h3 : D < sumR (tl p.1) ^ 2 := by
      have := pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hD0.le] at this
    norm_num [Nat.factorial] at h2
    linarith
  · rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
    norm_num

/-- The exceptional set of step M3. -/
def badM (H : ℝ) (m : ℕ) : Set ((Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)) :=
  {p | ∃ i, 36 * ((m + 1 + 1 + 1 : ℕ) : ℝ) < p.1 i} ∪
    (({p | tl p.1 ∈ BS (m + 1)} ∩ gapP (thr H)) ∪
      {p | p.1 ∈ ordPos (m + 1 + 1 + 1) ∧ √((m + 1 + 1 + 1 : ℕ) : ℝ) < sumR (tl p.1)})

lemma measurableSet_badM (H : ℝ) (m : ℕ) : MeasurableSet (badM H m) := by
  have hBm : MeasurableSet {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      tl p.1 ∈ BS (m + 1)} := (measurable_tl.comp measurable_fst) (measurableSet_BS (m + 1))
  exact (measurable_fst (measurableSet_norm (m + 1))).union
    ((hBm.inter (measurableSet_gapP (measurable_thr H))).union
      ((measurable_fst (measurableSet_ordPos _)).inter
        (measurableSet_lt measurable_const
          (measurable_sumR.comp (measurable_tl.comp measurable_fst)))))

/-- **Step M3, probability.** Outside a set of probability `(5·10²⁴ H² + 68)/d`: `‖W‖ ≤ 36`,
`γ > H e S⁴` and `∑_{j≥3} g₂/g_j ≤ √d`. -/
theorem prob_badM (hm : 13 ≤ m) {H : ℝ} (hH : 0 ≤ H) :
    eigO (m + 1 + 1 + 1) (badM H m) ≤
      ENNReal.ofReal ((5 * 10 ^ 24 * H ^ 2 + 68) / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hD0 := dpos (m + 1)
  have h1 := (eigO_norm (m + 1)).trans (ENNReal.ofReal_le_ofReal (exp_quarter_le hD0))
  have h2 := prob_gap_thr hm hH
  have h3 := prob_sumR_large m
  refine (measure_union_le _ _).trans ((add_le_add h1 ((measure_union_le _ _).trans
    (add_le_add h2 h3))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end B301Sharp

#print axioms B301Sharp.mDev_fourth
#print axioms B301Sharp.prob_gap_thr
#print axioms B301Sharp.prob_badM
