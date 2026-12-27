/- PORT to Lean 4.34.1 of `B301Sharp/SumMoments.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge C2 (replaces paper Lemma 4). With `S = ∑_{j ≥ 3} μ₂ / μ_j`,
`E[e^{S/2} H(μ₃, …)] ≤ 8 E[H(μ₃, …)]`, hence every moment of `S` is bounded independently of the
dimension. Proof: substitute `μ₂ = 2 r` in the marginal density with `μ₃, μ₄, …` fixed, and use
`(1 - x) e^{x/2} ≤ 1 - x/2` for each factor. The inner integral over `μ₁` is `wishJ_cons`. -/
import B301Sharp.GapLaw

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n m : ℕ}

/-- `∑_{j ≥ 3} μ₂ / μ_j` for `b = (μ₂, μ₃, …)`. -/
noncomputable def sumR (b : Fin (m + 1 + 1) → ℝ) : ℝ := ∑ j : Fin (m + 1), b 0 / b j.succ

lemma measurable_sumR : Measurable (sumR : (Fin (m + 1 + 1) → ℝ) → ℝ) := by
  unfold sumR
  fun_prop

lemma sumR_cons (t : ℝ) (c : Fin (m + 1) → ℝ) :
    sumR (Fin.cons t c : Fin (m + 1 + 1) → ℝ) = ∑ j, t / c j := by
  unfold sumR
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma sumR_nonneg {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1)) : 0 ≤ sumR b :=
  Finset.sum_nonneg fun j _ => div_nonneg (hb.2 0).le (hb.2 j.succ).le

/-- `μ₂` itself is controlled by `S` and an upper bound for the spectrum. -/
lemma second_le {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1)) {w : ℝ}
    (hw : ∀ j : Fin (m + 1), b j.succ ≤ w) : ((m : ℝ) + 1) * b 0 ≤ sumR b * w := by
  have h1 : ∑ _j : Fin (m + 1), b 0 ≤ ∑ j : Fin (m + 1), b 0 / b j.succ * w := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : 0 < b j.succ := hb.2 j.succ
    have h3 : 0 ≤ b 0 / b j.succ := div_nonneg (hb.2 0).le h2.le
    calc b 0 = b 0 / b j.succ * b j.succ := (div_mul_cancel₀ (b 0) h2.ne').symm
      _ ≤ b 0 / b j.succ * w := mul_le_mul_of_nonneg_left (hw j) h3
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at h1
  have h4 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
  rw [h4] at h1
  exact h1

lemma factor_le {x : ℝ} (h1 : x ≤ 1) : (1 - x) * Real.exp (x / 2) ≤ 1 - x / 2 := by
  have h2 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := Real.one_sub_le_exp_neg (x / 2)
  have h3 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : 0 < Real.exp (x / 2) := Real.exp_pos _
  have h5 : (1 - x / 2) * Real.exp (x / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2 h4.le).trans h3.le
  have h6 : 1 - x ≤ (1 - x / 2) * (1 - x / 2) := by nlinarith [sq_nonneg x]
  have h7 : 0 ≤ 1 - x / 2 := by linarith
  calc (1 - x) * Real.exp (x / 2) ≤ (1 - x / 2) * (1 - x / 2) * Real.exp (x / 2) :=
        mul_le_mul_of_nonneg_right h6 h4.le
    _ = (1 - x / 2) * ((1 - x / 2) * Real.exp (x / 2)) := by ring
    _ ≤ (1 - x / 2) * 1 := mul_le_mul_of_nonneg_left h5 h7
    _ = 1 - x / 2 := mul_one _

lemma prod_half_le {c : Fin (m + 1) → ℝ} (hc : c ∈ ordPos (m + 1)) {r : ℝ}
    (h2r : 2 * r < c 0) :
    (∏ j, (c j - 2 * r)) * Real.exp ((∑ j, 2 * r / c j) / 2) ≤ ∏ j, (c j - r) := by
  have h0 : ∀ j, 2 * r < c j := fun j => h2r.trans_le (hc.1.monotone (Fin.zero_le j))
  have e1 : Real.exp ((∑ j, 2 * r / c j) / 2) = ∏ j, Real.exp (2 * r / c j / 2) := by
    rw [Finset.sum_div, Real.exp_sum]
  rw [e1, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · exact mul_nonneg (by linarith [h0 j]) (Real.exp_pos _).le
  · have hj : 0 < c j := hc.2 j
    have hx : 2 * r / c j ≤ 1 := (div_le_one hj).2 (h0 j).le
    have e0 : c j * (2 * r / c j) = 2 * r := by field_simp
    have h3 := mul_le_mul_of_nonneg_left (factor_le hx) hj.le
    have e2 : c j * ((1 - 2 * r / c j) * Real.exp (2 * r / c j / 2)) =
        (c j - 2 * r) * Real.exp (2 * r / c j / 2) := by
      have e3 : c j * (1 - 2 * r / c j) = c j - 2 * r := by
        linear_combination (-1 : ℝ) * e0
      rw [← mul_assoc, e3]
    have e4 : c j * (1 - 2 * r / c j / 2) = c j - r := by
      linear_combination (-1 / 2 : ℝ) * e0
    rw [e2, e4] at h3
    exact h3

lemma weight_prod (p : ℝ) (c : Fin (m + 1) → ℝ) (t : ℝ) :
    (c 0 - t) * wishG p c t = t ^ p * Real.exp (-t / 2) * ∏ j, (c j - t) := by
  unfold wishG
  rw [Fin.prod_univ_succ (fun j : Fin (m + 1) => c j - t)]
  ring

/-- Halving `μ₂` pays for the exponential. -/
lemma weight_half {p : ℝ} (hp : p ≤ 0) {c : Fin (m + 1) → ℝ} (hc : c ∈ ordPos (m + 1)) {r : ℝ}
    (hr : 0 < r) (h2r : 2 * r < c 0) :
    (c 0 - 2 * r) * wishG p c (2 * r) * Real.exp ((∑ j, 2 * r / c j) / 2) ≤
      (c 0 - r) * wishG p c r := by
  have h1 : (2 * r) ^ p ≤ r ^ p := Real.rpow_le_rpow_of_nonpos hr (by linarith) hp
  have h2 : Real.exp (-(2 * r) / 2) ≤ Real.exp (-r / 2) := Real.exp_le_exp.2 (by linarith)
  have h3 : (2 * r) ^ p * Real.exp (-(2 * r) / 2) ≤ r ^ p * Real.exp (-r / 2) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hr.le p)
  have h0 : ∀ j, 2 * r < c j := fun j => h2r.trans_le (hc.1.monotone (Fin.zero_le j))
  have h4 : 0 ≤ (∏ j, (c j - 2 * r)) * Real.exp ((∑ j, 2 * r / c j) / 2) :=
    mul_nonneg (Finset.prod_nonneg fun j _ => by linarith [h0 j]) (Real.exp_pos _).le
  have h5 : 0 ≤ r ^ p * Real.exp (-r / 2) :=
    mul_nonneg (Real.rpow_nonneg hr.le p) (Real.exp_pos _).le
  rw [weight_prod, weight_prod, mul_assoc]
  exact mul_le_mul h3 (prod_half_le hc h2r) h4 h5

/-- The bound for fixed `μ₃, μ₄, …`. -/
lemma slice_half {p : ℝ} (hp : p ≤ 0) {c : Fin (m + 1) → ℝ} (hc : c ∈ ordPos (m + 1))
    (h : ℝ≥0∞) :
    ∫⁻ t in Ioo 0 (c 0), ENNReal.ofReal (c 0 - t) * (ENNReal.ofReal (wishG p c t) *
        (ENNReal.ofReal (wishW p c) * (wishJ p (Fin.cons t c : Fin (m + 1 + 1) → ℝ) *
          (ENNReal.ofReal (Real.exp (sumR (Fin.cons t c : Fin (m + 1 + 1) → ℝ) / 2)) * h)))) ≤
      ENNReal.ofReal 8 * ∫⁻ t in Ioo 0 (c 0), ENNReal.ofReal (c 0 - t) *
        (ENNReal.ofReal (wishG p c t) * (ENNReal.ofReal (wishW p c) *
          (wishJ p (Fin.cons t c : Fin (m + 1 + 1) → ℝ) * h))) := by
  let A : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (c 0 - t) * (ENNReal.ofReal (wishG p c t) *
    (ENNReal.ofReal (wishW p c) * (wishJ p (Fin.cons t c : Fin (m + 1 + 1) → ℝ) *
      (ENNReal.ofReal (Real.exp (sumR (Fin.cons t c : Fin (m + 1 + 1) → ℝ) / 2)) * h))))
  let B : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (c 0 - t) * (ENNReal.ofReal (wishG p c t) *
    (ENNReal.ofReal (wishW p c) * (wishJ p (Fin.cons t c : Fin (m + 1 + 1) → ℝ) * h)))
  change ∫⁻ t in Ioo 0 (c 0), A t ≤ ENNReal.ofReal 8 * ∫⁻ t in Ioo 0 (c 0), B t
  have hc0 : 0 < c 0 := hc.2 0
  have h1 := lint_aff (A := 0) (u := 0) (v := c 0 / 2) (δ := 2) (by norm_num) A
  have e1 : (0 : ℝ) + 2 * 0 = 0 := by ring
  have e2 : 0 + 2 * (c 0 / 2) = c 0 := by ring
  rw [e1, e2] at h1
  have h2 : ∫⁻ r in Ioo 0 (c 0 / 2), A (0 + 2 * r) ≤
      ENNReal.ofReal 4 * ∫⁻ r in Ioo 0 (c 0 / 2), B r := by
    rw [← lintegral_const_mul' (ENNReal.ofReal 4) B ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hr.1
    have h2r : 2 * r < c 0 := by linarith [hr.2]
    have h3 := wishJ_cons hp hc hr0 (by linarith : r ≤ 2 * r) le_rfl h2r
    have h4 : ENNReal.ofReal (c 0 - 2 * r) * ENNReal.ofReal (wishG p c (2 * r)) *
        ENNReal.ofReal (Real.exp ((∑ j, 2 * r / c j) / 2)) ≤
        ENNReal.ofReal (c 0 - r) * ENNReal.ofReal (wishG p c r) := by
      have h5 : 0 ≤ c 0 - 2 * r := by linarith
      have h6 : 0 ≤ wishG p c (2 * r) := wishG_nonneg p hc (by linarith) h2r.le
      rw [← ENNReal.ofReal_mul h5, ← ENNReal.ofReal_mul (mul_nonneg h5 h6),
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ c 0 - r)]
      exact ENNReal.ofReal_le_ofReal (weight_half hp hc hr0 h2r)
    rw [zero_add]
    change ENNReal.ofReal (c 0 - 2 * r) * (ENNReal.ofReal (wishG p c (2 * r)) *
      (ENNReal.ofReal (wishW p c) * (wishJ p (Fin.cons (2 * r) c : Fin (m + 1 + 1) → ℝ) *
        (ENNReal.ofReal (Real.exp (sumR (Fin.cons (2 * r) c : Fin (m + 1 + 1) → ℝ) / 2)) *
          h)))) ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (c 0 - r) * (ENNReal.ofReal (wishG p c r) *
        (ENNReal.ofReal (wishW p c) * (wishJ p (Fin.cons r c : Fin (m + 1 + 1) → ℝ) * h))))
    rw [sumR_cons]
    calc _ = (ENNReal.ofReal (c 0 - 2 * r) * ENNReal.ofReal (wishG p c (2 * r)) *
          ENNReal.ofReal (Real.exp ((∑ j, 2 * r / c j) / 2))) *
          wishJ p (Fin.cons (2 * r) c : Fin (m + 1 + 1) → ℝ) *
          (ENNReal.ofReal (wishW p c) * h) := by ring
      _ ≤ (ENNReal.ofReal (c 0 - r) * ENNReal.ofReal (wishG p c r)) *
          (ENNReal.ofReal 4 * wishJ p (Fin.cons r c : Fin (m + 1 + 1) → ℝ)) *
          (ENNReal.ofReal (wishW p c) * h) := mul_le_mul' (mul_le_mul' h4 h3) le_rfl
      _ = _ := by ring
  have h7 : ∫⁻ r in Ioo 0 (c 0 / 2), B r ≤ ∫⁻ r in Ioo 0 (c 0), B r :=
    lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
  have h8 : ENNReal.ofReal 2 * ENNReal.ofReal 4 = ENNReal.ofReal 8 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h1, ← h8, mul_assoc]
  exact mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h7))

/-- **Exponential moment**, for the eigenvalue weight. -/
theorem exp_sumR_le {p : ℝ} (hp : p ≤ 0) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) *
        (ENNReal.ofReal (Real.exp (sumR (tl a) / 2)) * H (tl (tl a))) ≤
      ENNReal.ofReal 8 *
        ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl (tl a)) := by
  have hHt : Measurable fun b : Fin (m + 1 + 1) → ℝ => H (tl b) := hH.comp measurable_tl
  have hE : Measurable fun b : Fin (m + 1 + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (sumR b / 2)) * H (tl b) :=
    (Real.measurable_exp.comp (measurable_sumR.div_const 2)).ennreal_ofReal.mul hHt
  have h1 := (marginal_eq p hE).trans
    (lint_ordPos_cons_univ p ((measurable_wishJ p).mul hE))
  have h2 := (marginal_eq p hHt).trans
    (lint_ordPos_cons_univ p ((measurable_wishJ p).mul hHt))
  refine h1.le.trans (le_trans ?_ (congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal 8 * q) h2).symm.le)
  try beta_reduce
  rw [← lintegral_const_mul' (ENNReal.ofReal 8) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun c hc => ?_
  have e : ∀ t : ℝ, H (tl (Fin.cons t c : Fin (m + 1 + 1) → ℝ)) = H c := fun t => by rw [tl_cons]
  simp only [Pi.mul_apply, e]
  exact slice_half hp hc (H c)

/-- Every power is dominated by the exponential. -/
lemma pow_le_exp_half {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    x ^ q ≤ 2 ^ q * (q.factorial : ℝ) * Real.exp (x / 2) := by
  have h1 := Real.pow_div_factorial_le_exp (x / 2) (by linarith) q
  have h2 : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  have h3 : (x / 2) ^ q ≤ Real.exp (x / 2) * q.factorial := (div_le_iff₀ h2).1 h1
  have h4 : x ^ q = 2 ^ q * (x / 2) ^ q := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h4]
  calc (2 : ℝ) ^ q * (x / 2) ^ q ≤ 2 ^ q * (Real.exp (x / 2) * q.factorial) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 ^ q * (q.factorial : ℝ) * Real.exp (x / 2) := by ring

/-- **Power moments**, for the eigenvalue weight. -/
theorem pow_sumR_le {p : ℝ} (hp : p ≤ 0) (q : ℕ) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) *
        (ENNReal.ofReal (sumR (tl a) ^ q) * H (tl (tl a))) ≤
      ENNReal.ofReal (2 ^ q * (q.factorial : ℝ)) * (ENNReal.ofReal 8 *
        ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl (tl a))) := by
  refine le_trans ?_ (mul_le_mul' le_rfl (exp_sumR_le hp hH))
  rw [← lintegral_const_mul' (ENNReal.ofReal (2 ^ q * (q.factorial : ℝ))) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1 + 1 + 1)) fun a ha => ?_
  have hS : 0 ≤ sumR (tl a) :=
    Finset.sum_nonneg fun j _ => div_nonneg (ha.2 (Fin.succ 0)).le (ha.2 j.succ.succ).le
  have h1 : ENNReal.ofReal (sumR (tl a) ^ q) ≤ ENNReal.ofReal (2 ^ q * (q.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (sumR (tl a) / 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_exp_half hS q)
  calc _ ≤ ENNReal.ofReal (wishW p a) * (ENNReal.ofReal (2 ^ q * (q.factorial : ℝ)) *
        ENNReal.ofReal (Real.exp (sumR (tl a) / 2)) * H (tl (tl a))) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = _ := by ring

/-- **Bridge C2 for the matrix, exponential form.** -/
theorem law_exp_sumR (h : m + 1 + 1 + 1 ≤ n) (hn : n ≤ m + 1 + 1 + 1 + 1)
    {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ G, ENNReal.ofReal (Real.exp (sumR (tl (eigG h G)) / 2)) * H (tl (tl (eigG h G)))
        ∂(Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN n) ≤
      ENNReal.ofReal 8 * ∫⁻ G, H (tl (tl (eigG h G)))
        ∂(Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN n) := by
  have hR : Measurable fun a : Fin (m + 1 + 1 + 1) → ℝ => H (tl (tl a)) :=
    hH.comp (measurable_tl.comp measurable_tl)
  have hL : Measurable fun a : Fin (m + 1 + 1 + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (sumR (tl a) / 2)) * H (tl (tl a)) :=
    (Real.measurable_exp.comp
      ((measurable_sumR.comp measurable_tl).div_const 2)).ennreal_ofReal.mul hR
  refine (eigenvalue_density h hL).le.trans ?_
  refine (mul_le_mul' le_rfl (exp_sumR_le (expo_nonpos hn) hH)).trans (le_of_eq ?_)
  rw [mul_left_comm]
  exact congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal 8 * q) (eigenvalue_density h hR).symm

/-- **Bridge C2 for the matrix, power form.** `E[S^q H(μ₃, …)] ≤ 8 · 2^q q! · E[H(μ₃, …)]`. -/
theorem law_pow_sumR (h : m + 1 + 1 + 1 ≤ n) (hn : n ≤ m + 1 + 1 + 1 + 1) (q : ℕ)
    {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ G, ENNReal.ofReal (sumR (tl (eigG h G)) ^ q) * H (tl (tl (eigG h G)))
        ∂(Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN n) ≤
      ENNReal.ofReal (2 ^ q * (q.factorial : ℝ)) * (ENNReal.ofReal 8 *
        ∫⁻ G, H (tl (tl (eigG h G)))
          ∂(Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN n)) := by
  have hR : Measurable fun a : Fin (m + 1 + 1 + 1) → ℝ => H (tl (tl a)) :=
    hH.comp (measurable_tl.comp measurable_tl)
  have hL : Measurable fun a : Fin (m + 1 + 1 + 1) → ℝ =>
      ENNReal.ofReal (sumR (tl a) ^ q) * H (tl (tl a)) :=
    ((measurable_sumR.comp measurable_tl).pow_const q).ennreal_ofReal.mul hR
  refine (eigenvalue_density h hL).le.trans ?_
  refine (mul_le_mul' le_rfl (pow_sumR_le (expo_nonpos hn) q hH)).trans (le_of_eq ?_)
  rw [mul_left_comm]
  refine congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (2 ^ q * (q.factorial : ℝ)) * z) ?_
  rw [mul_left_comm]
  exact congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal 8 * z) (eigenvalue_density h hR).symm

end B301Sharp

#print axioms B301Sharp.second_le
#print axioms B301Sharp.law_exp_sumR
#print axioms B301Sharp.law_pow_sumR
