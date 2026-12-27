/-
Last sentence of Lemma 1 in `../uniform-in-s-theorem-v2-20261226.md`: there are absolute
`C₁, c₁` with `P(g_k > C₁k²/d²) ≤ e^{-k}` for `1 ≤ k ≤ c₁d`; and, as used in section 1 of
`../uniform-power-rate-20261227.md`, the bound for all `K ≤ k ≤ c₁d` at once.
Changed proof: exponential moments of the column forms, averaged by Jensen's inequality.
-/
import Mathlib
import GaussianE2Upper
import Rotation

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `E exp(t yᵀ(t+W)⁻¹y / 4) ≤ exp(t tr (t+W)⁻¹ / 2)`. -/
lemma lint_exp_reso {t : ℝ} (ht : 0 < t) (B : Mat) :
    ∫⁻ y, ex (t * (y ⬝ᵥ reso t B *ᵥ y) / 4) ∂gv d ≤ ex (t * (reso t B).trace / 2) := by
  set hG := isHermitian_gram B
  set θ : Fin d → ℝ := fun i => t * (1 / (t + hG.eigenvalues i)) / 4 with hθ
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => by
    have := eig_nonneg B i
    simp only [hθ]; positivity
  have hθ1 : ∀ i, θ i ≤ 1 / 4 := fun i => by
    have h := eig_nonneg B i
    have : t * (1 / (t + hG.eigenvalues i)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    simp only [hθ]; linarith
  let T : (Fin d → ℝ) → Fin d → ℝ := fun y => (hG.eigenvectorBasis.repr (WithLp.toLp 2 y)).ofLp
  have hT : ∀ y, T y = (hG.eigenvectorUnitary : Mat)ᵀ *ᵥ y := by
    intro y
    ext i
    simp only [T, OrthonormalBasis.repr_apply_apply, mulVec, dotProduct, transpose_apply,
      IsHermitian.eigenvectorUnitary_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have e : ∀ y : Fin d → ℝ, ex (t * (y ⬝ᵥ reso t B *ᵥ y) / 4) = ∏ i, ex (θ i * T y i ^ 2) := by
    intro y
    rw [← ex_sum]
    congr 1
    rw [reso_eq_specFn ht, specFn, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_transpose, ← hT,
      dotProduct, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    simp only [hθ]
    ring
  have hm : Measurable fun z : Fin d → ℝ => ∏ i, ex (θ i * z i ^ 2) := by fun_prop
  have h1 : ∫⁻ y, ∏ i, ex (θ i * T y i ^ 2) ∂gv d = ∫⁻ z, ∏ i, ex (θ i * z i ^ 2) ∂gv d :=
    (gv_isometry hG.eigenvectorBasis.repr).lintegral_comp hm
  simp only [e]
  rw [h1, lint_pi_prod (gaussianReal 0 1) (fun i y => ex (θ i * y ^ 2)) fun i => by fun_prop]
  have h2 : ∀ i, ∫⁻ y, ex (θ i * y ^ 2) ∂gaussianReal 0 1 ≤ ex (2 * θ i) := by
    intro i
    have h3 := hθ0 i
    have h4 := hθ1 i
    rw [lint_sq (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : Real.exp (-(2 * θ i)) ≤ √(1 - 2 * θ i) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(2 * θ i) = -(4 * θ i) by push_cast; ring,
        Real.exp_neg]
      have h6 : 1 + 4 * θ i ≤ Real.exp (4 * θ i) := by linarith [Real.add_one_le_exp (4 * θ i)]
      refine (inv_anti₀ (by linarith) h6).trans ?_
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [show 2 * θ i = -(-(2 * θ i)) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by simpa using h5)
  refine (Finset.prod_le_prod fun i _ => h2 i).trans (le_of_eq ?_)
  rw [← ex_sum]
  congr 1
  have h7 : (reso t B).trace = ∑ i, 1 / (t + hG.eigenvalues i) := by
    rw [reso_eq_specFn ht, specFn, trace_mul_comm, ← Matrix.mul_assoc, eigU_mul', Matrix.one_mul,
      trace_diagonal]
  rw [h7, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hθ]; ring

lemma continuous_colReso {t : ℝ} (ht : 0 < t) (j : Fin d) :
    Continuous fun x : Fin d → Fin d → ℝ => colReso t x j := by
  refine (continuous_reso ht).comp (Continuous.matrix_transpose ?_)
  have hx : Continuous fun x : Fin d → Fin d → ℝ => mat (Function.update x j 0) := by
    refine continuous_matrix fun a i => ?_
    have : Continuous fun x : Fin d → Fin d → ℝ => Function.update x j 0 :=
      continuous_id.update j continuous_const
    exact (continuous_apply a).comp ((continuous_apply i).comp this)
  exact hx.const_smul (1 / √d : ℝ)

/-- The exponential moment of one column form, while the trace of its resolvent is `≤ Λ`. -/
lemma colForm_exp {t : ℝ} (ht : 0 < t) (Λ : ℝ) (j : Fin d) :
    Measurable (fun x : Fin d → Fin d → ℝ => if (colReso t x j).trace ≤ Λ then
        ex (t * (x j ⬝ᵥ colReso t x j *ᵥ x j) / 4) else 0) ∧
      ∫⁻ x, (if (colReso t x j).trace ≤ Λ then
        ex (t * (x j ⬝ᵥ colReso t x j *ᵥ x j) / 4) else 0) ∂colLaw d ≤ ex (t * Λ / 2) := by
  have hc := continuous_colReso ht j
  have hm : Measurable (fun x : Fin d → Fin d → ℝ => if (colReso t x j).trace ≤ Λ then
      ex (t * (x j ⬝ᵥ colReso t x j *ᵥ x j) / 4) else 0) := by
    refine Measurable.ite (measurableSet_le hc.matrix_trace.measurable measurable_const) ?_
      measurable_const
    refine measurable_ex.comp (Continuous.measurable ?_)
    exact (continuous_const.mul
      ((continuous_apply j).dotProduct (hc.matrix_mulVec (continuous_apply j)))).div_const _
  refine ⟨hm, ?_⟩
  rw [lint_update (gv d) hm j]
  calc _ ≤ ∫⁻ _x : Fin d → Fin d → ℝ, ex (t * Λ / 2) ∂colLaw d := by
        refine lintegral_mono fun x => ?_
        have e1 : ∀ y, colReso t (Function.update x j y) j = colReso t x j := fun y => by
          rw [colReso, colReso, Function.update_idem]
        simp only [e1, Function.update_self]
        split_ifs with h
        · refine (lint_exp_reso ht _).trans (ex_mono ?_)
          have : t * (colReso t x j).trace ≤ t * Λ := mul_le_mul_of_nonneg_left h ht.le
          exact div_le_div_of_nonneg_right this zero_le_two
        · simp
    _ = _ := by simp

/-- Jensen: `exp` of an average is at most the average of `exp`. -/
lemma ex_avg_le (hd : 0 < d) (a : Fin d → ℝ) :
    ex (1 / d * ∑ j, a j) ≤ ENNReal.ofReal (1 / d) * ∑ j, ex (a j) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin d => 1 / (d : ℝ)) (p := a)
    (fun _ _ => by positivity) (by simp [hd0.ne']) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have e : ∑ j, ex (a j) = ENNReal.ofReal (∑ j, Real.exp (a j)) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ => (Real.exp_pos _).le).symm
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- While `g_i ≥ c i²/d²` for all `i ≥ κ = k+1`, the bound `g_κ ≤ C(c) κ²/d²` fails with
probability at most `e^{-2κ}`. -/
theorem eig_upper_tail_prob {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k : Fin d)
    (hk : 40 * ((k : ℝ) + 1) ≤ √c * d) :
    colLaw d {x | (∀ i, k ≤ i →
          c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 / √d : ℝ) • mat x) i) ∧
        ¬ gEig ((1 / √d : ℝ) • mat x) k
          ≤ 40960000 / c ^ 3 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
      ≤ ex (-(2 * ((k : ℝ) + 1))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast k.pos
  have hq0 : 0 < √c := Real.sqrt_pos.2 hc
  have hq2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hq1 : √c ≤ 1 := Real.sqrt_le_one.2 hc1
  set κ : ℝ := (k : ℝ) + 1 with hκdef
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hκ : 1 ≤ κ := by rw [hκdef]; linarith
  set τ := 40 * κ / (√c * d) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).2 hk
  have ht : 0 < τ ^ 2 := by positivity
  set Λ := (k : ℕ) * (1 / τ ^ 2) + 2 * d / (√c * τ) + 1 / τ ^ 2 with hΛ
  set V := 160 * κ / c with hV
  have hκc : κ ≤ κ / c := by rw [le_div_iff₀ hc]; exact mul_le_of_le_one_right (by linarith) hc1
  have hVe : V = 160 * (κ / c) := by rw [hV]; ring
  have hτΛ : τ ^ 2 * Λ ≤ V := by
    have e : τ ^ 2 * Λ = (k : ℕ) + 2 * (τ * d / √c) + 1 := by rw [hΛ]; field_simp
    have e2 : τ * d / √c = 40 * (κ / c) := by
      rw [hτ, ← hq2, Real.sqrt_sq hq0.le]; field_simp
    rw [e, e2, hVe]
    have : ((k : ℕ) : ℝ) + 1 = κ := rfl
    linarith
  have hτd : τ ^ 2 * d ≤ V := by
    have e : τ * d = 40 * κ / √c := by rw [hτ]; field_simp
    have h1 : τ ^ 2 * d ≤ τ * d := by
      rw [sq, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hτ1
    have h2 : 40 * κ / √c ≤ 40 * κ / c := by
      have : c ≤ √c := by nlinarith
      gcongr
    have h3 : 40 * κ / c = 40 * (κ / c) := by ring
    rw [e] at h1
    rw [hVe]
    linarith
  set a : (Fin d → Fin d → ℝ) → Fin d → ℝ := fun x j =>
    τ ^ 2 * (x j ⬝ᵥ colReso (τ ^ 2) x j *ᵥ x j) / 4 with ha
  set F : (Fin d → Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / d) * ∑ j,
    if (colReso (τ ^ 2) x j).trace ≤ Λ then ex (a x j) else 0 with hF
  have hSm : Measurable fun x : Fin d → Fin d → ℝ => ∑ j,
      if (colReso (τ ^ 2) x j).trace ≤ Λ then ex (a x j) else 0 :=
    Finset.measurable_fun_sum _ fun j _ => (colForm_exp ht Λ j).1
  have hFi : ∫⁻ x, F x ∂colLaw d ≤ ENNReal.ofReal (Real.exp (V / 2)) * 1 := by
    simp only [hF]
    rw [lintegral_const_mul _ hSm, lintegral_finsetSum _ fun j _ => (colForm_exp ht Λ j).1, mul_one]
    refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => (colForm_exp ht Λ j).2) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hd0.ne',
      ENNReal.ofReal_one, one_mul]
    exact ex_mono (div_le_div_of_nonneg_right hτΛ zero_le_two)
  refine (markov_ball _ (hSm.const_mul _).aemeasurable one_ne_zero ENNReal.one_ne_top
    (Real.exp_pos V) hFi fun x hx => ?_).trans ?_
  · obtain ⟨hE2, hbad⟩ := hx
    have hS : (reso (τ ^ 2) ((1 / √d : ℝ) • mat x)).trace
        ≤ (k : ℕ) * (1 / τ ^ 2) + 2 * d / (√c * τ) := by
      rw [trace_reso ht]
      exact sum_reso_le' hc hτ0 (gEig_nonneg _) k hE2
    have hind : ∀ j, (colReso (τ ^ 2) x j).trace ≤ Λ := by
      intro j
      obtain ⟨h1, h2⟩ := col_split x j
      exact (trace_reso_delete ht h1 h2).trans (by rw [hΛ]; linarith)
    have hZ : 800 * κ / c ≤ ∑ j, colForm (τ ^ 2) x j := by
      by_contra hlt
      exact hbad (eig_upper_tail hc k hE2
        (sq_le_trace_mul (fun j => colForm_pos ht x j) fun j => colForm_diag ht x j)
        (not_le.1 hlt))
    have hZe : ∑ j, colForm (τ ^ 2) x j = τ ^ 2 * d + 4 * (1 / d * ∑ j, a x j) := by
      simp only [colForm, ha, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have hVa : V ≤ 1 / d * ∑ j, a x j := by
      have : 800 * κ / c = 5 * V := by rw [hV]; ring
      linarith
    simp only [hind, ite_true, mul_one]
    exact (ex_mono hVa).trans (ex_avg_le k.pos _)
  · rw [← Real.exp_sub]
    refine ex_mono ?_
    rw [hVe]
    linarith

/-! ### The absolute constants -/

/-- The absolute constant in the lower bound used for the tail, `1/(4·81⁴ e⁸)`. -/
noncomputable def cAbs : ℝ := (1 / 81) ^ 4 / (4 * Real.exp 8)

/-- `C₁` of Lemma 1. -/
noncomputable def CAbs : ℝ := 40960000 / cAbs ^ 3

lemma cAbs_pos : 0 < cAbs := by unfold cAbs; positivity

lemma cAbs_le_one : cAbs ≤ 1 := by
  have he : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  rw [cAbs, div_le_one (by positivity)]
  norm_num
  linarith

lemma sum_half_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ∑ k : Fin n, r ^ ((k : ℕ) + 1) ≤ 1 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Fin.sum_univ_eq_sum_range fun k => r ^ (k + 1)]
  refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr hr1 (k + 1)).trans ?_
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

lemma nine_pow_le (n : ℕ) : (1 / 9 : ℝ) ^ n ≤ Real.exp (-(2 * n)) := by
  have h : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  refine (pow_le_pow_left₀ (by norm_num) h n).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- (E2), lower half, from index `κ = k+1` on, with an absolute constant. -/
lemma lower_from (k : Fin d) :
    colLaw d {x | ¬ ∀ i, k ≤ i →
        cAbs * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 / √d : ℝ) • mat x) i}
      ≤ ex (-(2 * ((k : ℝ) + 1))) := by
  set A : Fin d → Set (Fin d → Fin d → ℝ) := fun i => if k ≤ i then
    {x | gEig ((1 / √d : ℝ) • mat x) i < cAbs * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2} else ∅ with hA
  have hsub : {x | ¬ ∀ i, k ≤ i → cAbs * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2
      ≤ gEig ((1 / √d : ℝ) • mat x) i} ⊆ ⋃ i, A i := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi, h⟩ := hx
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    simp only [hA, hi, ite_true]
    exact h
  have hA1 : ∀ i, colLaw d (A i) ≤ ENNReal.ofReal ((1 / 9) ^ ((k : ℕ) + 1) * (1 / 9) ^ ((i : ℕ) + 1)) := by
    intro i
    simp only [hA]
    split_ifs with hi
    · refine (single_eig_prob k.pos i (t := 1 / 81) (by norm_num) (by norm_num)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have e : (1 / 81 : ℝ) ^ ((i : ℕ) + 1) = (1 / 9) ^ ((i : ℕ) + 1) * (1 / 9) ^ ((i : ℕ) + 1) := by
        rw [← mul_pow]; norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have : (k : ℕ) ≤ i := hi; omega)
    · simp
  calc _ ≤ colLaw d (⋃ i, A i) := measure_mono hsub
    _ ≤ ∑ i, colLaw d (A i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin d, ENNReal.ofReal ((1 / 9) ^ ((k : ℕ) + 1) * (1 / 9) ^ ((i : ℕ) + 1)) :=
        Finset.sum_le_sum fun i _ => hA1 i
    _ = ENNReal.ofReal ((1 / 9) ^ ((k : ℕ) + 1) * ∑ i : Fin d, (1 / 9 : ℝ) ^ ((i : ℕ) + 1)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.mul_sum]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_of_le_one_right (by positivity)
          (sum_half_le d (by norm_num) (by norm_num))).trans ?_
        have := nine_pow_le ((k : ℕ) + 1)
        push_cast at this
        exact this

lemma tail_colLaw (k : Fin d) (hk : 40 * ((k : ℝ) + 1) ≤ √cAbs * d) :
    colLaw d {x | ¬ gEig ((1 / √d : ℝ) • mat x) k
        ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * ((k : ℝ) + 1)))) := by
  rw [two_mul (Real.exp _), ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans
    (add_le_add (lower_from k) (eig_upper_tail_prob cAbs_pos cAbs_le_one k hk)))
  by_cases h : ∀ i, k ≤ i →
      cAbs * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 / √d : ℝ) • mat x) i
  · exact Or.inr ⟨h, hx⟩
  · exact Or.inl h

section RandomMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lemma 1, last sentence**: with absolute `C₁ = CAbs` and `c₁ = √cAbs/40`,
`P(g_κ > C₁ κ²/d²) ≤ e^{-κ}` for every `1 ≤ κ ≤ c₁ d` (`κ = k+1`), every `d`. -/
theorem gaussian_gk_tail {X : Ω → Mat} (hX : IsGaussianMatrix X P) (k : Fin d)
    (hk : (k : ℝ) + 1 ≤ √cAbs / 40 * d) :
    P {ω | CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 < gEig ((1 / √d : ℝ) • X ω) k}
      ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) + 1))) := by
  have h1 := (gaussian_transfer hX fun M => gEig ((1 / √d : ℝ) • M) k
    ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2).trans (tail_colLaw k (by linarith))
  simp only [not_le] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have h2 : 2 ≤ Real.exp ((k : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
  have e : Real.exp (-(2 * ((k : ℝ) + 1))) * Real.exp ((k : ℝ) + 1)
      = Real.exp (-((k : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← e, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- **All large indices at once**, as used in section 1 of the power rate paper: outside
probability `2e^{-K}`, `g_κ ≤ C₁ κ²/d²` for every `K ≤ κ ≤ c₁ d`.  `K ≥ 2 log d` makes this
`2 d⁻²`. -/
theorem gaussian_gk_upper_all {X : Ω → Mat} (hX : IsGaussianMatrix X P) (K : ℝ) :
    P {ω | ¬ ∀ k : Fin d, K ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
        gEig ((1 / √d : ℝ) • X ω) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
      ≤ ENNReal.ofReal (2 * Real.exp (-K)) := by
  refine (gaussian_transfer hX fun M => ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
    (k : ℝ) + 1 ≤ √cAbs / 40 * d →
      gEig ((1 / √d : ℝ) • M) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2).trans ?_
  set A : Fin d → Set (Fin d → Fin d → ℝ) := fun k =>
    if K ≤ (k : ℝ) + 1 ∧ (k : ℝ) + 1 ≤ √cAbs / 40 * d then
      {x | ¬ gEig ((1 / √d : ℝ) • mat x) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2} else ∅ with hA
  have hr : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hA1 : ∀ k, colLaw d (A k)
      ≤ ENNReal.ofReal (2 * Real.exp (-K) * Real.exp (-1) ^ ((k : ℕ) + 1)) := by
    intro k
    simp only [hA]
    split_ifs with hi
    · refine (tail_colLaw k (by linarith [hi.2])).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      push_cast
      linarith [hi.1]
    · simp
  calc _ ≤ colLaw d (⋃ k, A k) := by
        refine measure_mono fun x hx => ?_
        simp only [Set.mem_ofPred_eq, not_forall] at hx
        obtain ⟨k, h1, h2, h3⟩ := hx
        refine Set.mem_iUnion.2 ⟨k, ?_⟩
        simp only [hA, h1, h2, and_self, ite_true]
        exact h3
    _ ≤ ∑ k, colLaw d (A k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin d, ENNReal.ofReal (2 * Real.exp (-K) * Real.exp (-1) ^ ((k : ℕ) + 1)) :=
        Finset.sum_le_sum fun k _ => hA1 k
    _ = ENNReal.ofReal (2 * Real.exp (-K) * ∑ k : Fin d, Real.exp (-1) ^ ((k : ℕ) + 1)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.mul_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (sum_half_le d (Real.exp_pos _).le hr))

end RandomMatrix

end B301

#print axioms B301.lint_exp_reso
#print axioms B301.eig_upper_tail_prob
#print axioms B301.gaussian_gk_tail
#print axioms B301.gaussian_gk_upper_all
