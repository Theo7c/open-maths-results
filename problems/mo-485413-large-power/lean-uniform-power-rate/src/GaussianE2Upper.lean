/-
Upper half of (E2) in Lemma 1 of `../uniform-in-s-theorem-v2-20261226.md` for Gaussian matrices:
`g_k ≤ K_ε k²/d²` for each fixed `k ≤ c'_ε d` outside probability `2ε`; `k = 1` is the paper's
`g₁ ≤ K_ε/d²`.  The exponential tail `P(g_k > C₁k²/d²) ≤ e^{-c₁k}` is NOT proved.
-/
import Mathlib
import GaussianE2Full
import UpperDet

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Integrate out coordinate `j` first. -/
lemma lint_update {n : ℕ} {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : (Fin n → α) → ℝ≥0∞} (hf : Measurable f) (j : Fin n) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n => ν)
      = ∫⁻ x, ∫⁻ y, f (Function.update x j y) ∂ν ∂(Measure.pi fun _ : Fin n => ν) := by
  obtain ⟨a⟩ : Nonempty α := nonempty_of_isProbabilityMeasure ν
  have hg : Measurable fun x : Fin n → α => ∫⁻ y, f (Function.update x j y) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun p : (Fin n → α) × α => f (Function.update p.1 j p.2))
      (hf.comp measurable_update')
  rw [lintegral_eq_lmarginal_univ (fun _ => a), lintegral_eq_lmarginal_univ (fun _ => a),
    lmarginal_erase' _ hf (Finset.mem_univ j), lmarginal_erase' _ hg (Finset.mem_univ j)]
  congr 1
  funext x
  simp

/-! ### `E yᵀRy = tr R` -/

lemma memLp_coord (a : Fin d) : MemLp (fun y : Fin d → ℝ => y a) 2 (gv d) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) a)

lemma integrable_coord_mul (a b : Fin d) : Integrable (fun y : Fin d → ℝ => y a * y b) (gv d) :=
  (memLp_coord a).integrable_mul (memLp_coord b)

lemma integral_coord_mul (a b : Fin d) :
    ∫ y, y a * y b ∂gv d = if a = b then 1 else 0 := by
  have hmp := fun a => measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) a
  have h0 : ∀ a : Fin d, ∫ y, y a ∂gv d = 0 := by
    intro a
    have h := integral_map (μ := gv d) (hmp a).measurable.aemeasurable
      (f := fun z : ℝ => z) (by fun_prop)
    rw [(hmp a).map_eq, integral_id_gaussianReal] at h
    exact h.symm
  split_ifs with hab
  · subst hab
    have h := integral_map (μ := gv d) (hmp a).measurable.aemeasurable
      (f := fun z : ℝ => z * z) (by fun_prop)
    rw [(hmp a).map_eq] at h
    have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) (by fun_prop)
      (by simp)
    rw [variance_id_gaussianReal] at h2
    have h3 : ∫ z : ℝ, z * z ∂gaussianReal 0 1 = 1 := by
      simpa [sq] using h2.symm
    exact h.symm.trans h3
  · have hi : iIndepFun (fun (i : Fin d) (y : Fin d → ℝ) => y i) (gv d) :=
      iIndepFun_pi (X := fun _ (z : ℝ) => z) fun _ => aemeasurable_id
    have h := (hi.indepFun hab).integral_fun_mul_eq_mul_integral
      (memLp_coord a).aestronglyMeasurable (memLp_coord b).aestronglyMeasurable
    rw [h, h0, zero_mul]

lemma lint_quad (R : Mat) (hR : ∀ y : Fin d → ℝ, 0 ≤ y ⬝ᵥ R *ᵥ y) {t c : ℝ} (ht : 0 ≤ t)
    (hc : 0 ≤ c) :
    ∫⁻ y, ENNReal.ofReal (t + c * (y ⬝ᵥ R *ᵥ y)) ∂gv d = ENNReal.ofReal (t + c * R.trace) := by
  have e : ∀ y : Fin d → ℝ, y ⬝ᵥ R *ᵥ y = ∑ a, ∑ b, R a b * (y a * y b) := by
    intro y
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ a b, Integrable (fun y : Fin d → ℝ => R a b * (y a * y b)) (gv d) :=
    fun a b => (integrable_coord_mul a b).const_mul _
  have hi2 : Integrable (fun y : Fin d → ℝ => y ⬝ᵥ R *ᵥ y) (gv d) := by
    simp only [e]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b
  have hI : ∫ y, y ⬝ᵥ R *ᵥ y ∂gv d = R.trace := by
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b]
    simp only [integral_const_mul, integral_coord_mul]
    simp
  have hi3 : Integrable (fun y : Fin d → ℝ => t + c * (y ⬝ᵥ R *ᵥ y)) (gv d) :=
    (integrable_const t).add (hi2.const_mul c)
  rw [← ofReal_integral_eq_lintegral_ofReal hi3
    (ae_of_all _ fun y => add_nonneg ht (mul_nonneg hc (hR y))),
    integral_add (integrable_const t) (hi2.const_mul c), integral_const_mul, hI]
  simp

lemma continuous_reso {t : ℝ} (ht : 0 < t) : Continuous fun B : Mat => reso t B := by
  have h1 : Continuous fun B : Mat => t • (1 : Mat) + gram B := by
    unfold gram
    exact continuous_const.add (continuous_id.matrix_transpose.matrix_mul continuous_id)
  have e : ∀ B : Mat, reso t B
      = (t • (1 : Mat) + gram B).det⁻¹ • (t • (1 : Mat) + gram B).adjugate := by
    intro B
    rw [reso, Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [e]
  exact (h1.matrix_det.inv₀ fun B => (reso_isUnit ht B).ne_zero).smul h1.matrix_adjugate

/-! ### One column given the others -/

/-- `(t + C Cᵀ)⁻¹`, `C` the scaled matrix with column `j` replaced by zero. -/
noncomputable def colReso (t : ℝ) (x : Fin d → Fin d → ℝ) (j : Fin d) : Mat :=
  reso t ((1 / √d : ℝ) • mat (Function.update x j 0))ᵀ

/-- `t (1 + b_jᵀ (t + C Cᵀ)⁻¹ b_j)`, `b_j = x_j/√d`. -/
noncomputable def colForm (t : ℝ) (x : Fin d → Fin d → ℝ) (j : Fin d) : ℝ :=
  t + t / d * (x j ⬝ᵥ colReso t x j *ᵥ x j)

lemma colForm_pos {t : ℝ} (ht : 0 < t) (x : Fin d → Fin d → ℝ) (j : Fin d) :
    0 < colForm t x j := by
  have := reso_quad_nonneg ht ((1 / √d : ℝ) • mat (Function.update x j 0))ᵀ (x j)
  have h2 : 0 ≤ t / d * (x j ⬝ᵥ colReso t x j *ᵥ x j) := mul_nonneg (by positivity) this
  unfold colForm
  linarith

lemma col_split (x : Fin d → Fin d → ℝ) (j : Fin d) :
    (∀ a, ((1 / √d : ℝ) • mat (Function.update x j 0)) a j = 0) ∧
    ∀ a i, ((1 / √d : ℝ) • mat x) a i = ((1 / √d : ℝ) • mat (Function.update x j 0)) a i
      + if i = j then ((1 / √d : ℝ) • x j) a else 0 := by
  constructor
  · intro a; simp [mat]
  · intro a i
    rcases eq_or_ne i j with rfl | h
    · simp [mat]
    · simp [mat, h]

lemma colForm_diag {t : ℝ} (ht : 0 < t) (x : Fin d → Fin d → ℝ) (j : Fin d) :
    1 ≤ reso t ((1 / √d : ℝ) • mat x) j j * colForm t x j := by
  obtain ⟨h1, h2⟩ := col_split x j
  have h := reso_diag ht h1 h2
  have hs : (1 / √d : ℝ) * (1 / √d) = 1 / d := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg d), one_mul]
  have e : t + t * (((1 / √d : ℝ) • x j) ⬝ᵥ
      reso t ((1 / √d : ℝ) • mat (Function.update x j 0))ᵀ *ᵥ ((1 / √d : ℝ) • x j))
      = colForm t x j := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc (1 / √d : ℝ), hs, colForm, colReso]
    ring
  rwa [e] at h

lemma colForm_expect {t : ℝ} (ht : 0 < t) (Λ : ℝ) (j : Fin d) :
    Measurable (fun x : Fin d → Fin d → ℝ =>
        if (colReso t x j).trace ≤ Λ then ENNReal.ofReal (colForm t x j) else 0) ∧
      ∫⁻ x, (if (colReso t x j).trace ≤ Λ then ENNReal.ofReal (colForm t x j) else 0) ∂colLaw d
        ≤ ENNReal.ofReal (t + t / d * Λ) := by
  have hc : Continuous fun x : Fin d → Fin d → ℝ => colReso t x j := by
    refine (continuous_reso ht).comp (Continuous.matrix_transpose ?_)
    have hx : Continuous fun x : Fin d → Fin d → ℝ => mat (Function.update x j 0) := ?_
    · exact hx.const_smul (1 / √d : ℝ)
    refine continuous_matrix fun a i => ?_
    have : Continuous fun x : Fin d → Fin d → ℝ => Function.update x j 0 :=
      continuous_id.update j continuous_const
    exact (continuous_apply a).comp ((continuous_apply i).comp this)
  have hm : Measurable (fun x : Fin d → Fin d → ℝ =>
      if (colReso t x j).trace ≤ Λ then ENNReal.ofReal (colForm t x j) else 0) := by
    refine Measurable.ite (measurableSet_le hc.matrix_trace.measurable measurable_const) ?_
      measurable_const
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold colForm
    exact continuous_const.add (continuous_const.mul
      ((continuous_apply j).dotProduct (hc.matrix_mulVec (continuous_apply j))))
  refine ⟨hm, ?_⟩
  rw [lint_update (gv d) hm j]
  calc _ ≤ ∫⁻ _x : Fin d → Fin d → ℝ, ENNReal.ofReal (t + t / d * Λ) ∂colLaw d := by
        refine lintegral_mono fun x => ?_
        have e1 : ∀ y, colReso t (Function.update x j y) j = colReso t x j := fun y => by
          rw [colReso, colReso, Function.update_idem]
        simp only [colForm, e1, Function.update_self]
        split_ifs with h
        · rw [lint_quad (colReso t x j) (fun y => reso_quad_nonneg ht _ y) ht.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
        · simp
    _ = _ := by simp

/-- While the lower half of (E2) holds, `g_κ` exceeds `K κ²/d²` with probability at most `ε`. -/
theorem eig_upper_prob {c ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : Fin d) (hk : 8 * ((k : ℝ) + 1) ≤ ε * √c * d) :
    colLaw d {x | EventE2 0 c (mat x) ∧ ¬ gEig ((1 / √d : ℝ) • mat x) k
        ≤ 65536 / (ε ^ 4 * c ^ 3) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2} ≤ ENNReal.ofReal ε := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast k.pos
  have hq0 : 0 < √c := Real.sqrt_pos.2 hc
  have hq1 : √c ≤ 1 := Real.sqrt_le_one.2 hc1
  have hκ : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
  set τ := 8 * ((k : ℝ) + 1) / (ε * √c * d) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).2 hk
  have hτd : 1 ≤ τ * d := by
    have e : τ * d = 8 * ((k : ℝ) + 1) / (ε * √c) := by rw [hτ]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : ε * √c ≤ 1 := (mul_le_of_le_one_left hq0.le hε1).trans hq1
    linarith
  have ht : 0 < τ ^ 2 := by positivity
  set Λ := 2 * d / (√c * τ) + 1 / τ ^ 2 with hΛ
  set F : (Fin d → Fin d → ℝ) → ℝ≥0∞ := fun x => ∑ j,
    if (colReso (τ ^ 2) x j).trace ≤ Λ then ENNReal.ofReal (colForm (τ ^ 2) x j) else 0 with hF
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun j _ => (colForm_expect ht Λ j).1
  have hΛ0 : 0 ≤ Λ := by positivity
  have hFi : ∫⁻ x, F x ∂colLaw d ≤ ENNReal.ofReal (4 * τ * d / √c) * 1 := by
    rw [lintegral_finsetSum _ fun j _ => (colForm_expect ht Λ j).1]
    refine (Finset.sum_le_sum fun j _ => (colForm_expect ht Λ j).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (d : ℝ) * (τ ^ 2 + τ ^ 2 / d * Λ) = τ * (τ * d) + 2 * τ * d / √c + 1 := by
      rw [hΛ]; field_simp; ring
    rw [e]
    have h1 : τ * d ≤ τ * d / √c := by
      rw [le_div_iff₀ hq0]; exact mul_le_of_le_one_right (by positivity) hq1
    have h2 : τ * (τ * d) ≤ τ * d := mul_le_of_le_one_left (by positivity) hτ1
    linarith [show 4 * τ * d / √c = 4 * (τ * d / √c) by ring,
      show 2 * τ * d / √c = 2 * (τ * d / √c) by ring]
  have ha : 0 < 4 * τ * d / (ε * √c) := by positivity
  refine (markov_ball _ hFm.aemeasurable one_ne_zero ENNReal.one_ne_top ha hFi
    fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨hE2, hbad⟩ := hx
    have hE2' : ∀ i : Fin d, c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2
        ≤ gEig ((1 / √d : ℝ) • mat x) i := fun i => hE2 i (by positivity)
    have hS : (reso (τ ^ 2) ((1 / √d : ℝ) • mat x)).trace ≤ 2 * d / (√c * τ) := by
      rw [trace_reso ht]; exact sum_reso_le hc hτ0 hE2'
    have hind : ∀ j, (colReso (τ ^ 2) x j).trace ≤ Λ := by
      intro j
      obtain ⟨h1, h2⟩ := col_split x j
      exact (trace_reso_delete ht h1 h2).trans (by rw [hΛ]; linarith)
    have hFx : F x = ENNReal.ofReal (∑ j, colForm (τ ^ 2) x j) := by
      simp only [hF, hind, ite_true]
      exact (ENNReal.ofReal_sum_of_nonneg fun j _ => (colForm_pos ht x j).le).symm
    rw [mul_one, hFx]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    exact hbad (eig_upper hc hε k hE2'
      (sq_le_trace_mul (fun j => colForm_pos ht x j) fun j => colForm_diag ht x j)
      (not_le.1 hlt))
  · congr 1; field_simp

section RandomMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **(E2), both halves.**  `c_ε = ε⁴/(64e⁸)`, `K_ε = 65536/(ε⁴ c_ε³)`.  For one fixed index
`κ = k+1 ≤ ε³d/(64e⁴)`, outside probability `2ε`: `g_j ≥ c_ε j²/d²` for every `1 ≤ j ≤ d`, and
`g_κ ≤ K_ε κ²/d²`. -/
theorem gaussian_E2_upper {X : Ω → Mat} (hX : IsGaussianMatrix X P) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (k : Fin d) (hk : 64 * Real.exp 4 * ((k : ℝ) + 1) ≤ ε ^ 3 * d) :
    P {ω | ¬ (EventE2 0 (ε ^ 4 / (64 * Real.exp 8)) (X ω) ∧
        gEig ((1 / √d : ℝ) • X ω) k
          ≤ 65536 / (ε ^ 4 * (ε ^ 4 / (64 * Real.exp 8)) ^ 3) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2)}
      ≤ ENNReal.ofReal (2 * ε) := by
  set c := ε ^ 4 / (64 * Real.exp 8) with hc
  have he : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith [pow_le_one₀ (n := 4) hε.le hε1]
  have hsq : √c = ε ^ 2 / (8 * Real.exp 4) := by
    have : c = (ε ^ 2 / (8 * Real.exp 4)) ^ 2 := by
      rw [hc, div_pow, mul_pow, ← Real.exp_nat_mul]; norm_num; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hk' : 8 * ((k : ℝ) + 1) ≤ ε * √c * d := by
    have e : ε * √c * d = ε ^ 3 * d / (8 * Real.exp 4) := by rw [hsq]; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  refine (gaussian_transfer hX fun M => EventE2 0 c M ∧ gEig ((1 / √d : ℝ) • M) k
    ≤ 65536 / (ε ^ 4 * c ^ 3) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2).trans ?_
  have hlow : colLaw d {x | ¬ EventE2 0 c (mat x)} ≤ ENNReal.ofReal ε := by
    have h := eventE2_full_colLaw k.pos (half_pos hε) (by linarith)
    have e : (ε / 2) ^ 4 / (4 * Real.exp 8) = c := by rw [hc]; field_simp; ring
    rwa [e, mul_div_cancel₀ _ (two_ne_zero)] at h
  rw [two_mul, ENNReal.ofReal_add hε.le hε.le]
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans
    (add_le_add hlow (eig_upper_prob hc0 hc1 hε hε1 k hk')))
  by_cases h : EventE2 0 c (mat x)
  · exact Or.inr ⟨h, fun h2 => hx ⟨h, h2⟩⟩
  · exact Or.inl h

/-- **The event (E2) exactly as in the paper**: `g_k ≥ c_ε k²/d²` for all `1 ≤ k ≤ d` and
`g₁ ≤ K_ε/d²`, outside probability `2ε`, for `d ≥ d(ε) = 64 e⁴/ε³`. -/
theorem gaussian_E2_paper {X : Ω → Mat} (hX : IsGaussianMatrix X P) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hd : 0 < d) (hdε : 64 * Real.exp 4 ≤ ε ^ 3 * d) :
    P {ω | ¬ ((∀ k : Fin d, ε ^ 4 / (64 * Real.exp 8) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2
            ≤ gEig ((1 / √d : ℝ) • X ω) k) ∧
        gEig ((1 / √d : ℝ) • X ω) ⟨0, hd⟩
          ≤ 65536 / (ε ^ 4 * (ε ^ 4 / (64 * Real.exp 8)) ^ 3) / (d : ℝ) ^ 2)}
      ≤ ENNReal.ofReal (2 * ε) := by
  refine (measure_mono fun ω hω => ?_).trans
    (gaussian_E2_upper hX hε hε1 ⟨0, hd⟩ (by simpa using hdε))
  intro h
  exact hω ⟨fun k => h.1 k (by positivity), by simpa using h.2⟩

end RandomMatrix

end B301

#print axioms B301.lint_quad
#print axioms B301.eig_upper_prob
#print axioms B301.gaussian_E2_upper
#print axioms B301.gaussian_E2_paper
