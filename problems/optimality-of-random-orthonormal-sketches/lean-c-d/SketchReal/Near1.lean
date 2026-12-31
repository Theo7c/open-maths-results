import SketchReal.Gain

/-! The near case for `q ≥ 1`. The correction uses directions in the range of the Nyström
approximation that are almost orthogonal to `Ω`. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter Topology
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {n q m p l : ℕ}

/-- Rank-one projection-like matrix `v v*`. -/
def out (v : EuclideanSpace 𝕜 (Fin n)) : Matrix (Fin n) (Fin n) 𝕜 :=
  vecMulVec (ofLp v) (star (ofLp v))

theorem out_star (v : EuclideanSpace 𝕜 (Fin n)) : (out v)ᴴ = out v := outer_star _

theorem out_trace (v : EuclideanSpace 𝕜 (Fin n)) : RCLike.re (out v).trace = ‖v‖ ^ 2 := by
  rw [out, outer_trace, RCLike.ofReal_re, EuclideanSpace.norm_sq_eq]

theorem out_quad (v x : EuclideanSpace 𝕜 (Fin n)) : ⟪x, app (out v) x⟫ ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  have h : (out v).PosSemidef := posSemidef_vecMulVec_self_star _
  have := quad_le_trace h x
  rwa [out_trace] at this

/-- `x* (P v v* P) x = (P x)* v v* (P x)`. -/
theorem out_app (P : Matrix (Fin n) (Fin n) 𝕜) (hP : Pᴴ = P) (v : EuclideanSpace 𝕜 (Fin n)) :
    out (app P v) = P * out v * P := by
  rw [out, out, app_apply, mul_vecMulVec, vecMulVec_mul]
  congr 1
  change star (P *ᵥ ofLp v) = star (ofLp v) ᵥ* P
  rw [star_mulVec, hP]

theorem sum_app {α : Type} (s : Finset α) (f : α → Matrix (Fin n) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) : app (∑ i ∈ s, f i) x = ∑ i ∈ s, app (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [app_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [app_apply, add_mulVec]

/-- Column of a matrix. -/
def colv (N : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) : EuclideanSpace 𝕜 (Fin n) :=
  toLp 2 fun a => N a i

theorem colv_app (P N : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) : app P (colv N i) = colv (P * N) i := by
  ext a; simp [colv, app_apply, mulVec, dotProduct, mul_apply]

theorem colv_sum (N : Matrix (Fin n) (Fin n) 𝕜) : ∑ i, ‖colv N i‖ ^ 2 = frobSq N := by
  simp only [EuclideanSpace.norm_sq_eq, frobSq, colv]; exact Finset.sum_comm

theorem colv_le (N : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) : ‖colv N i‖ ≤ √(frobSq N) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← colv_sum]
  exact Finset.single_le_sum (f := fun i => ‖colv N i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- Normalised column. -/
noncomputable def yv (N : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) : EuclideanSpace 𝕜 (Fin n) :=
  (√(frobSq N))⁻¹ • colv N i

theorem yv_norm (N : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) :
    ‖yv N i‖ = ‖colv N i‖ / √(frobSq N) := by
  rw [yv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_mul_eq_div]

theorem yv_le (N : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) : ‖yv N i‖ ≤ 1 := by
  rw [yv_norm]; exact div_le_one_of_le₀ (colv_le N i) (Real.sqrt_nonneg _)

theorem yv_sum {N : Matrix (Fin n) (Fin n) 𝕜} (h : 0 < frobSq N) : ∑ i, ‖yv N i‖ ^ 2 = 1 := by
  simp only [yv_norm, div_pow, Real.sq_sqrt h.le]
  rw [← Finset.sum_div, colv_sum, div_self h.ne']

theorem yv_sum_le (N : Matrix (Fin n) (Fin n) 𝕜) : ∑ i, ‖yv N i‖ ^ 2 ≤ 1 := by
  rcases (frobSq_nonneg N).eq_or_lt with h | h
  · simp [yv, ← h]
  · exact (yv_sum h).le

/-- The Frobenius norm satisfies the triangle inequality. -/
theorem frob_sqrt_add (A B : Matrix (Fin n) (Fin n) 𝕜) :
    √(frobSq (A + B)) ≤ √(frobSq A) + √(frobSq B) := by
  let e : Matrix (Fin n) (Fin n) 𝕜 → EuclideanSpace 𝕜 (Fin n × Fin n) :=
    fun M => toLp 2 fun x => M x.1 x.2
  have he : ∀ M, ‖e M‖ = √(frobSq M) := by
    intro M
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; rfl
  have ha : e (A + B) = e A + e B := by ext x; simp [e]
  rw [← he, ← he, ← he, ha]; exact norm_add_le _ _

theorem frob_neg (A : Matrix (Fin n) (Fin n) 𝕜) : frobSq (-A) = frobSq A := by simp [frobSq]

/-- Normalised columns of nearby matrices are close. -/
theorem yv_close (A B : Matrix (Fin n) (Fin n) 𝕜) (hB : 0 < frobSq B) (i : Fin n) :
    ‖yv A i - yv B i‖ ≤ 2 * √(frobSq (A - B)) / √(frobSq B) := by
  set a := √(frobSq A) with ha
  set b := √(frobSq B) with hb
  set e := √(frobSq (A - B)) with he
  have hb0 : 0 < b := Real.sqrt_pos.2 hB
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : a ≤ e + b := by
    have := frob_sqrt_add (A - B) B
    rwa [sub_add_cancel] at this
  have h2 : b ≤ e + a := by
    have := frob_sqrt_add (-(A - B)) A
    rwa [frob_neg, neg_sub, sub_add_cancel] at this
  have h3 : ‖colv A i - colv B i‖ ≤ e := by
    have : colv A i - colv B i = colv (A - B) i := by ext x; simp [colv]
    rw [this]; exact colv_le _ _
  have h4 : ‖colv A i‖ ≤ a := colv_le A i
  have h5 : yv A i - yv B i = b⁻¹ • (colv A i - colv B i) + (a⁻¹ - b⁻¹) • colv A i := by
    simp only [yv, ← ha, ← hb, smul_sub, sub_smul]; abel
  have h6 : ‖(a⁻¹ - b⁻¹) • colv A i‖ ≤ e / b := by
    rw [norm_smul, Real.norm_eq_abs]
    rcases ha0.eq_or_lt with h | h
    · have : ‖colv A i‖ = 0 := le_antisymm (by rwa [← h] at h4) (norm_nonneg _)
      rw [this, mul_zero]; positivity
    · have e1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
      rw [e1, abs_div, abs_of_pos (mul_pos h hb0)]
      calc _ ≤ |b - a| / (a * b) * a := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = |b - a| / b := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hb0.le
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb0.le)]
  calc _ ≤ b⁻¹ * e + e / b := add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) h6
    _ = _ := by field_simp; ring

/-- Weight of a direction: positive only if it is almost orthogonal to `Ω`. -/
noncomputable def wt (δ : ℝ) (Ω : Matrix (Fin n) (Fin l) 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  max 0 (‖y‖ ^ 2 - ‖app Ωᴴ y‖ ^ 2 / δ ^ 2)

theorem wt_nonneg (δ : ℝ) (Ω : Matrix (Fin n) (Fin l) 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    0 ≤ wt δ Ω y := le_max_left _ _

theorem wt_le (δ : ℝ) (Ω : Matrix (Fin n) (Fin l) 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    wt δ Ω y ≤ ‖y‖ ^ 2 := by
  refine max_le (sq_nonneg _) ?_
  have : 0 ≤ ‖app Ωᴴ y‖ ^ 2 / δ ^ 2 := by positivity
  linarith

theorem wt_pos {δ : ℝ} (hδ : 0 < δ) {Ω : Matrix (Fin n) (Fin l) 𝕜} {y : EuclideanSpace 𝕜 (Fin n)}
    (h : 0 < wt δ Ω y) : ‖app Ωᴴ y‖ ≤ δ * ‖y‖ := by
  have h1 : 0 < ‖y‖ ^ 2 - ‖app Ωᴴ y‖ ^ 2 / δ ^ 2 := (lt_max_iff.1 h).resolve_left (lt_irrefl _)
  have h2 : ‖app Ωᴴ y‖ ^ 2 / δ ^ 2 < ‖y‖ ^ 2 := by linarith
  rw [div_lt_iff₀ (by positivity)] at h2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow]; linarith

/-- The correction. -/
noncomputable def G1 (δ : ℝ) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  ∑ i, (wt δ Ω (yv (nys Ω Y) i) : 𝕜) • out (app (1 - prj Ω) (yv (nys Ω Y) i))

theorem G1_nuc (hn : 0 < n) (δ : ℝ) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : nuclearNorm (G1 δ Ω Y) ≤ n := by
  have h1 : ∀ i, nuclearNorm ((wt δ Ω (yv (nys Ω Y) i) : 𝕜) • out (app (1 - prj Ω) (yv (nys Ω Y) i))) ≤
      ‖yv (nys Ω Y) i‖ ^ 2 := by
    intro i
    set y := yv (nys Ω Y) i
    refine (nuc_smul_le _ _).trans ?_
    rw [abs_of_nonneg (wt_nonneg _ _ _)]
    have h2 : nuclearNorm (out (app (1 - prj Ω) y)) ≤ 1 := by
      refine (nuc_vec _ _).trans ?_
      have : ‖app (1 - prj Ω) y‖ ≤ 1 :=
        (proj_le (one_sub_prj_star _) (one_sub_prj_sq _) y).trans (yv_le _ _)
      exact mul_le_one₀ this (norm_nonneg _) this
    calc _ ≤ ‖y‖ ^ 2 * 1 := mul_le_mul (wt_le _ _ _) h2 (nuc_nonneg _) (sq_nonneg _)
      _ = _ := mul_one _
  refine (nuc_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ((yv_sum_le _).trans ?_))
  exact_mod_cast hn

/-! Measurability. -/

theorem colv_meas {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin n) (Fin n) 𝕜}
    (hf : Measurable f) (i : Fin n) : Measurable fun x => colv (f x) i := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun a => ?_)
  exact hf.eval_matrix

theorem yv_meas {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin n) (Fin n) 𝕜}
    (hf : Measurable f) (i : Fin n) : Measurable fun x => yv (f x) i :=
  ((Real.continuous_sqrt.measurable.comp (meas_frob hf)).inv).smul (colv_meas hf i)

theorem app_meas {X : Type*} [MeasurableSpace X] {a b : ℕ} {f : X → Matrix (Fin a) (Fin b) 𝕜}
    {g : X → EuclideanSpace 𝕜 (Fin b)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => app (f x) (g x) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
  change Measurable fun x => ∑ j, f x i j * (g x) j
  refine Finset.measurable_sum _ fun j _ => hf.eval_matrix.mul ?_
  exact (PiLp.continuous_apply 2 _ j).measurable.comp hg

theorem wt_meas {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin n) (Fin l) 𝕜}
    {g : X → EuclideanSpace 𝕜 (Fin n)} (δ : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => wt δ (f x) (g x) :=
  measurable_const.max ((hg.norm.pow_const 2).sub
    (((app_meas (meas_star hf) hg).norm.pow_const 2).div_const _))

theorem nys_meas {X : Type*} [MeasurableSpace X] {f g : X → Matrix (Fin n) (Fin l) 𝕜}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => nys (f x) (g x) :=
  meas_mul (meas_mul hg (meas_inv (meas_mul (meas_star hf) hg))) (meas_star hg)

theorem prj_meas {X : Type*} [MeasurableSpace X] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {f : X → Matrix ι κ 𝕜}
    (hf : Measurable f) : Measurable fun x => prj (f x) :=
  meas_mul (meas_mul hf (meas_inv (meas_mul (meas_star hf) hf))) (meas_star hf)

theorem out_meas {X : Type*} [MeasurableSpace X] {g : X → EuclideanSpace 𝕜 (Fin n)}
    (hg : Measurable g) : Measurable fun x => out (g x) := by
  have h : ∀ a, Measurable fun x => (g x) a := fun a =>
    (PiLp.continuous_apply 2 _ a).measurable.comp hg
  refine Measurable.of_eval_matrix _ fun a b => ?_
  change Measurable fun x => (g x) a * star ((g x) b)
  exact (h a).mul (RCLike.continuous_conj.measurable.comp (h b))

theorem smul_meas {X : Type*} [MeasurableSpace X] {c : X → ℝ} {f : X → Matrix (Fin n) (Fin n) 𝕜}
    (hc : Measurable c) (hf : Measurable f) : Measurable fun x => (c x : 𝕜) • f x := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  change Measurable fun x => (c x : 𝕜) * f x a b
  exact (RCLike.measurable_ofReal.comp hc).mul hf.eval_matrix

theorem sum_meas {X : Type*} [MeasurableSpace X] {f : Fin n → X → Matrix (Fin n) (Fin n) 𝕜}
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => ∑ i, f i x := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun i _ => (hf i).eval_matrix

theorem G1_meas (δ : ℝ) : Measurable (fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
    G1 δ x.1 x.2) := by
  have h1 : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 => x.1 :=
    measurable_fst
  have hN : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
    nys x.1 x.2 := nys_meas h1 measurable_snd
  have hP : Measurable fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
    1 - prj x.1 := meas_sub measurable_const (prj_meas h1)
  unfold G1
  exact sum_meas fun i => smul_meas (wt_meas δ h1 (yv_meas hN i))
    (out_meas (app_meas hP (yv_meas hN i)))

/-! The pointwise gain. -/

/-- The mass of the good directions. -/
noncomputable def hh (δ : ℝ) (Ω : Matrix (Fin n) (Fin l) 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  wt δ Ω y * ‖y‖ ^ 2

theorem hh_nonneg (δ : ℝ) (Ω : Matrix (Fin n) (Fin l) 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    0 ≤ hh δ Ω y := mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)

theorem hh_le (δ : ℝ) (Ω : Matrix (Fin n) (Fin l) 𝕜) {y : EuclideanSpace 𝕜 (Fin n)} (h : ‖y‖ ≤ 1) :
    hh δ Ω y ≤ 1 := by
  have h1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  exact mul_le_one₀ ((wt_le _ _ _).trans h1) (sq_nonneg _) h1

section
variable {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1)
  {Ω : Matrix (Fin n) (Fin l) 𝕜} (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det)
include hJ hA

theorem om_unit : IsUnit (Ωᴴ * Ω).det := by
  rw [gram_unit_iff] at hA ⊢
  intro v hv
  exact hA v (by rw [← mulVec_mulVec, hv, mulVec_zero])

theorem kap_om : kap1 Ω ≤ kap1 (Jᴴ * Ω) := by
  refine kap1_mono (om_unit hJ hA) hA ?_
  have hE : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have e : Ωᴴ * Ω - (Jᴴ * Ω)ᴴ * (Jᴴ * Ω) = ((1 - J * Jᴴ) * Ω)ᴴ * ((1 - J * Jᴴ) * Ω) := by
    have h1 : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by simp
    have h2 : (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hE]; simp
    have h3 : ((1 - J * Jᴴ) * Ω)ᴴ * ((1 - J * Jᴴ) * Ω) = Ωᴴ * ((1 - J * Jᴴ) * Ω) := by
      rw [conjTranspose_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - J * Jᴴ), h2]
    rw [h3, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
  rw [e]; exact gram_psd _

/-- One direction `y` in the range of `J`. -/
theorem dir_gain {δ : ℝ} (hδ : 0 < δ) {y : EuclideanSpace 𝕜 (Fin n)} (hy : app (J * Jᴴ) y = y) :
    hh δ Ω y * (1 - 6 * min 1 (δ * √(kap1 (Jᴴ * Ω)))) ≤
      wt δ Ω y * (‖app (pF J Ω) y‖ ^ 2 -
        ‖app (pF J Ω) y - app (1 - prj Ω) y‖ * (‖app (pF J Ω) y‖ + ‖app (1 - prj Ω) y‖)) := by
  rcases (wt_nonneg δ Ω y).eq_or_lt with h0 | h0
  · simp [hh, ← h0]
  rw [hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  set k := √(kap1 (Jᴴ * Ω)) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hw := wt_pos hδ h0
  set f := app (pF J Ω) y with hf
  set v := app (1 - prj Ω) y with hv
  have hfy : ‖f‖ ≤ ‖y‖ := (pF_app_le hJ Ω y).trans (app_star_le hJ y)
  have hvy : ‖v‖ ≤ ‖y‖ := proj_le (one_sub_prj_star _) (one_sub_prj_sq _) y
  -- `y - f` and `y - v` are projections onto ranges seen by `Ω* y`
  have e1 : y - f = app J (app (prj (Jᴴ * Ω)) (app Jᴴ y)) := by
    rw [hf, pF, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, app_sub_mat, hy, sub_sub_cancel,
      app_app, app_app, Matrix.mul_assoc]
  have hJn : ∀ x : EuclideanSpace 𝕜 (Fin q ⊕ Fin m), ‖app J x‖ = ‖x‖ := by
    intro x
    have : ‖app J x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_app, app_app, hJ, app_one, real_inner_self_eq_norm_sq]
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at this
  have root : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 2 ≤ b * c ^ 2 → a ≤ √b * c := by
    intro a b c ha hb hc h
    refine (sq_le_sq₀ ha (by positivity)).1 ?_
    rwa [mul_pow, Real.sq_sqrt hb]
  have h1 : ‖y - f‖ ≤ k * (δ * ‖y‖) := by
    rw [e1, hJn]
    have := root _ _ _ (norm_nonneg _) (kap1_nonneg _) (norm_nonneg _)
      (prj_app_sq (Jᴴ * Ω) (app Jᴴ y))
    have e3 : app (Jᴴ * Ω)ᴴ (app Jᴴ y) = app Ωᴴ y := by
      rw [app_app, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← app_app Ωᴴ, hy]
    rw [e3] at this
    exact this.trans (mul_le_mul_of_nonneg_left hw hk0)
  have h2 : ‖y - v‖ ≤ k * (δ * ‖y‖) := by
    have e2 : y - v = app (prj Ω) y := by rw [hv, app_sub_mat, app_one, sub_sub_cancel]
    rw [e2]
    have := root _ _ _ (norm_nonneg _) (kap1_nonneg _) (norm_nonneg _) (prj_app_sq Ω y)
    exact this.trans (mul_le_mul (Real.sqrt_le_sqrt (kap_om hJ hA)) hw (norm_nonneg _) hk0)
  have h3 : ‖f - v‖ ≤ 2 * (k * (δ * ‖y‖)) := by
    have : f - v = (y - v) - (y - f) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖y‖ ≤ ‖y - f‖ + ‖f‖ := by
    have := norm_add_le (y - f) f
    rwa [sub_add_cancel] at this
  have h5 : ‖f - v‖ ≤ ‖f‖ + ‖v‖ := norm_sub_le _ _
  set Y := ‖y‖
  set F := ‖f‖
  set V := ‖v‖
  set D := ‖f - v‖
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hF0 : 0 ≤ F := norm_nonneg _
  have hV0 : 0 ≤ V := norm_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  rcases le_total 1 (δ * k) with hc | hc
  · rw [min_eq_left hc]
    have : D * (F + V) ≤ (2 * Y) * (2 * Y) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith [sq_nonneg F, sq_nonneg Y]
  · rw [min_eq_right hc]
    set s := δ * k
    have hs0 : 0 ≤ s := by positivity
    have h1' : Y - s * Y ≤ F := by
      have : k * (δ * Y) = s * Y := by ring
      linarith
    have h6 : (Y - s * Y) ^ 2 ≤ F ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) h1' 2
    have h7 : D * (F + V) ≤ (2 * (s * Y)) * (2 * Y) := by
      have h3' : D ≤ 2 * (s * Y) := h3.trans (le_of_eq (by ring))
      exact mul_le_mul h3' (by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg Y)]
end

/-- The pointwise gain. -/
theorem near1_pt {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1)
    {w : Fin q ⊕ Fin m → ℝ} (hw : ∀ i, 0 < w i) {d c δ : ℝ} (hd : ∀ i, d ≤ w i)
    {Ω : Matrix (Fin n) (Fin l) 𝕜} (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det) (hδ : 0 < δ)
    (hc : 0 ≤ c) (hcd : c * nu Ω (J * dg 𝕜 w * Jᴴ * Ω) ≤ d) :
    nuclearNorm (J * dg 𝕜 w * Jᴴ - algG (G1 δ) c Ω (J * dg 𝕜 w * Jᴴ * Ω)) ≤
      RCLike.re (res (J * dg 𝕜 w * Jᴴ) Ω).trace - c * (nu Ω (J * dg 𝕜 w * Jᴴ * Ω) *
        ((∑ i, hh δ Ω (yv (nys Ω (J * dg 𝕜 w * Jᴴ * Ω)) i)) *
          (1 - 6 * min 1 (δ * √(kap1 (Jᴴ * Ω)))))) := by
  set H := J * dg 𝕜 w * Jᴴ with hHd
  have hH : H.PosSemidef := low_psd hw
  have hK : IsUnit (Ωᴴ * (H * Ω)).det := by rw [hHd, low_K hJ]; exact dg_gram hw hA
  set N := nys Ω (H * Ω) with hN
  have hν : 0 ≤ nu Ω (H * Ω) := nu_nonneg hH
  have hJH : J * Jᴴ * H = H := by
    rw [hHd]
    calc _ = J * (Jᴴ * J) * dg 𝕜 w * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one]
  have hJN : J * Jᴴ * N = N := by
    rw [hN, nys, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJH]
  have hy : ∀ i, app (J * Jᴴ) (yv N i) = yv N i := by
    intro i; rw [yv, map_smul, colv_app, hJN]
  let R' : Matrix (Fin n) (Fin n) 𝕜 := ∑ i, (wt δ Ω (yv N i) : 𝕜) • out (app (pF J Ω) (yv N i))
  have hRs : R'ᴴ = R' := by
    simp only [R', conjTranspose_sum, conjTranspose_smul, out_star, RCLike.star_def,
      RCLike.conj_ofReal]
  have hRΩ : R' * Ω = 0 := by
    simp only [R', Matrix.sum_mul, Matrix.smul_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [out_app _ (pF_star Ω), Matrix.mul_assoc, pF_mul Ω hA, Matrix.mul_zero, smul_zero]
  have hle : ∀ x : EuclideanSpace 𝕜 (Fin n),
      c * nu Ω (H * Ω) * ⟪x, app R' x⟫ ≤ ⟪x, app H x⟫ := by
    intro x
    have h1 : ⟪x, app R' x⟫ ≤ ‖app Jᴴ x‖ ^ 2 := by
      rw [sum_app, inner_sum]
      calc _ ≤ ∑ i, ‖yv N i‖ ^ 2 * ‖app Jᴴ x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hyi : ‖yv N i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (yv_le _ _)
            have h2 : ⟪x, app (out (app (pF J Ω) (yv N i))) x⟫ ≤ ‖app Jᴴ x‖ ^ 2 := by
              rw [out_app _ (pF_star Ω), ← app_app, ← app_app, real_inner_comm, inner_app, pF_star,
                real_inner_comm]
              refine (out_quad _ _).trans ?_
              calc _ ≤ 1 * ‖app (pF J Ω) x‖ ^ 2 := mul_le_mul_of_nonneg_right hyi (sq_nonneg _)
                _ ≤ _ := by
                  rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (pF_app_le hJ Ω x) 2
            rw [quad_smul]
            exact (mul_le_mul_of_nonneg_left h2 (wt_nonneg _ _ _)).trans
              (mul_le_mul_of_nonneg_right (wt_le _ _ _) (sq_nonneg _))
        _ ≤ 1 * ‖app Jᴴ x‖ ^ 2 := by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (yv_sum_le N) (sq_nonneg _)
        _ = _ := one_mul _
    calc _ ≤ c * nu Ω (H * Ω) * ‖app Jᴴ x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hν)
      _ ≤ d * ‖app Jᴴ x‖ ^ 2 := mul_le_mul_of_nonneg_right hcd (sq_nonneg _)
      _ ≤ _ := low_quad_ge hJ hd x
  have h1 := err_split (G := G1 δ Ω (H * Ω)) hH hK (mul_nonneg hc hν) hRs hRΩ hle
  refine h1.trans ?_
  have h2 : (∑ i, hh δ Ω (yv N i)) * (1 - 6 * min 1 (δ * √(kap1 (Jᴴ * Ω)))) ≤
      RCLike.re R'.trace - nuclearNorm (R' - G1 δ Ω (H * Ω)) := by
    have e1 : RCLike.re R'.trace = ∑ i, wt δ Ω (yv N i) * ‖app (pF J Ω) (yv N i)‖ ^ 2 := by
      simp only [R', trace_sum, map_sum, trace_smul, smul_eq_mul, RCLike.re_ofReal_mul, out_trace]
    have e2 : R' - G1 δ Ω (H * Ω) = ∑ i, (wt δ Ω (yv N i) : 𝕜) •
        (out (app (pF J Ω) (yv N i)) - out (app (1 - prj Ω) (yv N i))) := by
      simp only [R', G1, smul_sub, Finset.sum_sub_distrib, ← hN]
    have e3 : nuclearNorm (R' - G1 δ Ω (H * Ω)) ≤ ∑ i, wt δ Ω (yv N i) *
        (‖app (pF J Ω) (yv N i) - app (1 - prj Ω) (yv N i)‖ *
          (‖app (pF J Ω) (yv N i)‖ + ‖app (1 - prj Ω) (yv N i)‖)) := by
      rw [e2]
      refine (nuc_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (nuc_smul_le _ _).trans ?_)
      rw [abs_of_nonneg (wt_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (nuc_vec_sub _ _) (wt_nonneg _ _ _)
    rw [e1, Finset.sum_mul]
    refine le_trans ?_ (sub_le_sub_left e3 _)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact dir_gain hJ hA hδ (hy i)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hν)
  rw [mul_assoc] at h3
  linarith

/-- `hh` is Lipschitz on the unit ball. -/
theorem hh_lip {δ : ℝ} (hδ : 0 < δ) (Ω : Matrix (Fin n) (Fin l) 𝕜) {y z : EuclideanSpace 𝕜 (Fin n)}
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    |hh δ Ω y - hh δ Ω z| ≤ (4 + 2 * frobSq Ω / δ ^ 2) * ‖y - z‖ := by
  set D := ‖y - z‖
  set O := frobSq Ω with hO
  have hO0 : 0 ≤ O := frobSq_nonneg Ω
  have hD0 : 0 ≤ D := norm_nonneg _
  have sqd : ∀ a b B r : ℝ, 0 ≤ a → 0 ≤ b → a ≤ B → b ≤ B → |a - b| ≤ r →
      |a ^ 2 - b ^ 2| ≤ 2 * B * r := by
    intro a b B r ha hb haB hbB hr
    rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hr (abs_nonneg _) (by linarith)
  have h1 : |‖y‖ ^ 2 - ‖z‖ ^ 2| ≤ 2 * D := by
    simpa using sqd _ _ 1 D (norm_nonneg y) (norm_nonneg z) hy hz (abs_norm_sub_norm_le y z)
  have hO' : ∀ x : EuclideanSpace 𝕜 (Fin n), ‖app Ωᴴ x‖ ≤ √O * ‖x‖ := by
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hO0, hO, ← frobSq_conjTranspose]; exact app_norm_le _ _
  have h2 : |‖app Ωᴴ y‖ ^ 2 - ‖app Ωᴴ z‖ ^ 2| ≤ 2 * O * D := by
    have h3 := sqd _ _ (√O) (√O * D) (norm_nonneg (app Ωᴴ y)) (norm_nonneg (app Ωᴴ z))
      ((hO' y).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hy))
      ((hO' z).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hz))
      ((abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact hO' _))
    refine h3.trans (le_of_eq ?_)
    rw [show 2 * √O * (√O * D) = 2 * (√O * √O) * D by ring, Real.mul_self_sqrt hO0]
  have h3 : |wt δ Ω y - wt δ Ω z| ≤ 2 * D + 2 * O / δ ^ 2 * D := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [show ‖y‖ ^ 2 - ‖app Ωᴴ y‖ ^ 2 / δ ^ 2 - (‖z‖ ^ 2 - ‖app Ωᴴ z‖ ^ 2 / δ ^ 2) =
      (‖y‖ ^ 2 - ‖z‖ ^ 2) - (‖app Ωᴴ y‖ ^ 2 - ‖app Ωᴴ z‖ ^ 2) / δ ^ 2 by ring]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_div, abs_of_pos (by positivity : 0 < δ ^ 2), div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    field_simp
  have h4 : wt δ Ω z ≤ 1 := (wt_le _ _ _).trans (pow_le_one₀ (norm_nonneg _) hz)
  have h5 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have e : hh δ Ω y - hh δ Ω z =
      (wt δ Ω y - wt δ Ω z) * ‖y‖ ^ 2 + wt δ Ω z * (‖y‖ ^ 2 - ‖z‖ ^ 2) := by unfold hh; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖), abs_of_nonneg (wt_nonneg δ Ω z)]
  calc _ ≤ (2 * D + 2 * O / δ ^ 2 * D) * 1 + 1 * (2 * D) :=
        add_le_add (mul_le_mul h3 h5 (sq_nonneg _) (by positivity))
          (mul_le_mul h4 h1 (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem min_split {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    min 1 (a * b) ≤ s * a + b / s := by
  rcases le_total 1 (a * b) with h | h
  · rw [min_eq_left h]
    by_contra hc; push Not at hc
    have h1 : s * a < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hc
    have h2 : b / s < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hc
    have h3 : (s * a) * (b / s) = a * b := by field_simp
    nlinarith [mul_nonneg hs.le ha, div_nonneg hb hs.le]
  · rw [min_eq_right h]
    have h3 : (s * a) * (b / s) = a * b := by field_simp
    have h4 : 0 ≤ s * a := by positivity
    have h5 : 0 ≤ b / s := by positivity
    rcases le_total (s * a) 1 with h6 | h6
    · nlinarith [mul_le_mul_of_nonneg_right h6 h5]
    · linarith

end SketchReal
