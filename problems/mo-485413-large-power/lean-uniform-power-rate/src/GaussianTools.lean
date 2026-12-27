/-
Gaussian integrals and a net-free averaging bound, used for (E1) of
`../uniform-in-s-theorem-v2-20261226.md`. Everything is an inequality between Lebesgue
integrals in `[0,∞]`, so no integrability side conditions are hidden.
-/
import Mathlib

set_option autoImplicit false

namespace B301

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace

/-! ### `ex x = exp x` in `[0,∞]` -/

/-- The real exponential, as an extended nonnegative number. -/
noncomputable def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

lemma ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

lemma ex_mono {a b : ℝ} (h : a ≤ b) : ex a ≤ ex b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]; rfl

@[fun_prop]
lemma measurable_ex : Measurable ex := ENNReal.measurable_ofReal.comp Real.measurable_exp

lemma ex_ne_top (a : ℝ) : ex a ≠ ∞ := ENNReal.ofReal_ne_top

lemma two_ex_le {a b m : ℝ} (h : 2 * m ≤ a + b) : 2 * ex m ≤ ex a + ex b := by
  have h1 : 2 * Real.exp m ≤ Real.exp a + Real.exp b := by
    have e1 : Real.exp m ≤ Real.exp (a / 2) * Real.exp (b / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp a = Real.exp (a / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp b = Real.exp (b / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2))]
  calc 2 * ex m = ENNReal.ofReal (2 * Real.exp m) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp [ex]
    _ ≤ ENNReal.ofReal (Real.exp a + Real.exp b) := ENNReal.ofReal_le_ofReal h1
    _ = _ := ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le

/-! ### Gaussian integrals -/

/-- Law of a standard Gaussian vector in `ℝ^d`. -/
noncomputable abbrev gv (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma lint_pi_prod {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι => ν) = ∏ i, ∫⁻ y, f i y ∂ν := by
  have hi : iIndepFun (fun i (x : ι → α) => f i (x i)) (Measure.pi fun _ : ι => ν) :=
    iIndepFun_pi fun i => (hf i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    fun i => (hf i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ =>
    (measurePreserving_eval (fun _ : ι => ν) i).lintegral_comp (hf i)

lemma lint_lin (a : ℝ) : ∫⁻ g, ex (a * g) ∂gaussianReal 0 1 = ex (a ^ 2 / 2) := by
  have h := mgf_fun_id_gaussianReal (μ := 0) (v := 1)
  have h2 := congrFun h a
  simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at h2
  rw [ex, ← h2, ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal a)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  rfl

lemma lint_dot {d : ℕ} (a : Fin d → ℝ) : ∫⁻ x, ex (x ⬝ᵥ a) ∂gv d = ex (a ⬝ᵥ a / 2) := by
  simp only [dotProduct, ex_sum]
  rw [lint_pi_prod (gaussianReal 0 1) (fun i y => ex (y * a i)) fun i => by fun_prop,
    Finset.sum_div, ex_sum]
  exact Finset.prod_congr rfl fun i _ => by simp only [mul_comm _ (a i), lint_lin, sq]

lemma lint_sq {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫⁻ g, ex (θ * g ^ 2) ∂gaussianReal 0 1 = ENNReal.ofReal (√(1 - 2 * θ))⁻¹ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have e : ∀ x : ℝ, (gaussianPDF 0 1 * fun g => ex (θ * g ^ 2)) x
      = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - θ) * x ^ 2)) := by
    intro x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDFReal, ex, ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← Real.exp_add]
    congr 3
    · simp
    · simp only [NNReal.coe_one]; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq (by linarith)).const_mul _)
      (ae_of_all _ fun _ => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have h1 : (0 : ℝ) < 1 - 2 * θ := by linarith
  have h2 : Real.pi / (1 / 2 - θ) = (2 * Real.pi) / (1 - 2 * θ) := by
    rw [div_eq_div_iff (by linarith) h1.ne']; ring
  rw [h2, Real.sqrt_div (by positivity)]
  have : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp

lemma lint_sq_vec {θ : ℝ} (hθ : θ < 1 / 2) (d : ℕ) :
    ∫⁻ x, ex (θ * (x ⬝ᵥ x)) ∂gv d = ENNReal.ofReal (√(1 - 2 * θ))⁻¹ ^ d := by
  simp only [dotProduct, Finset.mul_sum, ex_sum]
  rw [lint_pi_prod (gaussianReal 0 1) (fun _ y => ex (θ * (y * y))) fun i => by fun_prop]
  simp only [← sq, lint_sq hθ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `E exp(θ⟨x,u⟩²) ≤ (1-2θ)^{-1/2}` for `|u| ≤ 1`, by linearising the square. -/
lemma lint_sq_dot {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < 1 / 2) {d : ℕ} (u : Fin d → ℝ)
    (hu : u ⬝ᵥ u ≤ 1) :
    ∫⁻ x, ex (θ * (x ⬝ᵥ u) ^ 2) ∂gv d ≤ ENNReal.ofReal (√(1 - 2 * θ))⁻¹ := by
  have hs : √(2 * θ) ^ 2 = 2 * θ := Real.sq_sqrt (by linarith)
  have hm : Measurable (Function.uncurry fun (x : Fin d → ℝ) (z : ℝ) =>
      ex (√(2 * θ) * (x ⬝ᵥ u) * z)) := by
    unfold dotProduct Function.uncurry; fun_prop
  calc ∫⁻ x, ex (θ * (x ⬝ᵥ u) ^ 2) ∂gv d
      = ∫⁻ x, ∫⁻ z, ex (√(2 * θ) * (x ⬝ᵥ u) * z) ∂gaussianReal 0 1 ∂gv d := by
        refine lintegral_congr fun x => ?_
        rw [lint_lin, mul_pow, hs]; congr 1; ring
    _ = ∫⁻ z, ∫⁻ x, ex (√(2 * θ) * (x ⬝ᵥ u) * z) ∂gv d ∂gaussianReal 0 1 :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ z, ex (θ * z ^ 2) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun z => ?_
        have e : ∀ x : Fin d → ℝ, √(2 * θ) * (x ⬝ᵥ u) * z = x ⬝ᵥ ((√(2 * θ) * z) • u) := by
          intro x; rw [dotProduct_smul, smul_eq_mul]; ring
        simp_rw [e]
        rw [lint_dot]
        apply ex_mono
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have : √(2 * θ) * z * (√(2 * θ) * z * (u ⬝ᵥ u)) = 2 * θ * z ^ 2 * (u ⬝ᵥ u) := by
          linear_combination (z ^ 2 * (u ⬝ᵥ u)) * hs
        rw [this]
        nlinarith [mul_nonneg h0 (sq_nonneg z)]
    _ = _ := lint_sq hθ

/-! ### Averages over a ball instead of nets -/

/-- `ℝ^d` with its Euclidean norm. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- If `g` is midpoint-convex about `c` along a symmetric set `S`, then the integral of `exp g`
over any `T ⊇ c + S` is at least `exp(g c) vol S`. -/
lemma avg_lower (g : Eu d → ℝ) (hg : Continuous g) (c : Eu d) {S T : Set (Eu d)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hsym : ∀ w ∈ S, -w ∈ S) {m : ℝ}
    (hm : ∀ w ∈ S, 2 * m ≤ g (c + w) + g (c - w)) (hST : ∀ w ∈ S, c + w ∈ T) :
    ex m * volume S ≤ ∫⁻ u in T, ex (g u) := by
  set I := ∫⁻ w, S.indicator (fun w => ex (g (c + w))) w
  have hme : Measurable fun w => ex (g (c + w)) := by fun_prop
  have h1 : I ≤ ∫⁻ u in T, ex (g u) := by
    rw [← lintegral_indicator hT, ← lintegral_add_left_eq_self _ c]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ S
    · simp [hw, hST w hw]
    · simp [hw]
  have h2 : I = ∫⁻ w, S.indicator (fun w => ex (g (c - w))) w := by
    rw [← lintegral_neg_eq_self]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ S
    · simp [hw, hsym w hw, sub_eq_add_neg]
    · have : -w ∉ S := fun h => hw (by simpa using hsym _ h)
      simp [hw, this]
  have h3 : 2 * (ex m * volume S) ≤ 2 * I := by
    calc 2 * (ex m * volume S) = ∫⁻ w, S.indicator (fun _ => 2 * ex m) w := by
          rw [lintegral_indicator_const hS, mul_assoc]
      _ ≤ ∫⁻ w, (S.indicator (fun w => ex (g (c + w))) w
            + S.indicator (fun w => ex (g (c - w))) w) := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ S
          · simpa [hw] using two_ex_le (hm w hw)
          · simp [hw]
      _ = 2 * I := by rw [lintegral_add_left (hme.indicator hS), ← h2, two_mul]
  exact ((ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3).trans h1

lemma vol_ball (x : Eu d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ d) * volume (closedBall (0 : Eu d) 1) := by
  simpa using Measure.addHaar_closedBall_mul (volume : Measure (Eu d)) x hr zero_le_one

/-- For a linear form: `∫_{|u|≤1} exp⟨a,u⟩ du ≥ 2^{-d} vol(B) exp(⟨a,u₀⟩/2)`. -/
lemma avg_linear (a u₀ : Eu d) (hu : ‖u₀‖ ≤ 1) :
    ex (⟪a, u₀⟫ / 2) * (ENNReal.ofReal ((1 / 2) ^ d) * volume (closedBall (0 : Eu d) 1))
      ≤ ∫⁻ u in closedBall (0 : Eu d) 1, ex ⟪a, u⟫ := by
  rw [← vol_ball (0 : Eu d) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine avg_lower (fun u => ⟪a, u⟫) (by fun_prop) ((1 / 2 : ℝ) • u₀) measurableSet_closedBall
    measurableSet_closedBall (fun w hw => by simpa using hw) (fun w _ => ?_) fun w hw => ?_
  · simp only [inner_add_right, inner_sub_right, inner_smul_right]; linarith
  · rw [mem_closedBall_zero_iff] at hw ⊢
    have := norm_add_le ((1 / 2 : ℝ) • u₀) w
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
    linarith

/-- Second moments of a ball are the same in all directions. -/
lemma ball_second_moment (e : Eu d) (he : ‖e‖ = 1) (r : ℝ) (i : Fin d) :
    ∫⁻ w in closedBall (0 : Eu d) r, ENNReal.ofReal (⟪e, w⟫ ^ 2)
      = ∫⁻ w in closedBall (0 : Eu d) r, ENNReal.ofReal (w i ^ 2) := by
  set b : Eu d := EuclideanSpace.single i 1
  have hb : ‖e‖ = ‖b‖ := by simp [b, he]
  set R := (ℝ ∙ (e - b))ᗮ.reflection
  have hR : R e = b := Submodule.reflection_sub hb
  rw [← (R.measurePreserving).setLIntegral_comp_preimage_emb
    R.toHomeomorph.measurableEmbedding _ (closedBall (0 : Eu d) r)]
  have hp : R ⁻¹' closedBall (0 : Eu d) r = closedBall 0 r := by
    ext w; simp
  rw [hp]
  refine lintegral_congr fun w => ?_
  have hb' : R b = e := by rw [← hR]; exact Submodule.reflection_reflection _ e
  have h1 : w i = ⟪b, w⟫ := by simp [b, EuclideanSpace.inner_single_left]
  rw [h1, ← hb', LinearIsometryEquiv.inner_map_map]

/-- A slab of half-width `ε` keeps at least half of the ball of radius `r` once `2r² ≤ dε²`. -/
lemma slab_volume (e : Eu d) (he : ‖e‖ = 1) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hd : 2 * r ^ 2 ≤ d * ε ^ 2) :
    volume (closedBall (0 : Eu d) r)
      ≤ 2 * volume (closedBall (0 : Eu d) r ∩ {w | |⟪e, w⟫| ≤ ε}) := by
  set B := closedBall (0 : Eu d) r
  set V := volume B
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  set J := ∫⁻ w in B, ENNReal.ofReal (⟪e, w⟫ ^ 2)
  have hJ : (d : ℝ≥0∞) * J ≤ ENNReal.ofReal (r ^ 2) * V := by
    calc (d : ℝ≥0∞) * J = ∑ i : Fin d, ∫⁻ w in B, ENNReal.ofReal (w i ^ 2) := by
          rw [Finset.sum_congr rfl fun i _ => (ball_second_moment e he r i).symm]
          simp [J, B]
      _ = ∫⁻ w in B, ∑ i : Fin d, ENNReal.ofReal (w i ^ 2) :=
          (lintegral_finsetSum _ fun i _ => by fun_prop).symm
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (r ^ 2) := by
          refine setLIntegral_mono (by fun_prop) fun w hw => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          rw [← EuclideanSpace.real_norm_sq_eq]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw) 2)
      _ = _ := by rw [setLIntegral_const]
  set G : Set (Eu d) := {w | |⟪e, w⟫| ≤ ε}
  have hG : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  have hM : ENNReal.ofReal (ε ^ 2) * volume (B \ G) ≤ J := by
    calc ENNReal.ofReal (ε ^ 2) * volume (B \ G) = ∫⁻ _ in B \ G, ENNReal.ofReal (ε ^ 2) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ w in B \ G, ENNReal.ofReal (⟪e, w⟫ ^ 2) := by
          refine setLIntegral_mono (by fun_prop) fun w hw => ENNReal.ofReal_le_ofReal ?_
          have h1 : ε < |⟪e, w⟫| := not_le.1 hw.2
          rw [← sq_abs ⟪e, w⟫]
          exact pow_le_pow_left₀ hε.le h1.le 2
      _ ≤ J := lintegral_mono_set Set.sdiff_subset
  have h2 : 2 * volume (B \ G) ≤ V := by
    have h3 : ENNReal.ofReal (r ^ 2) * (2 * volume (B \ G)) ≤ ENNReal.ofReal (r ^ 2) * V := by
      calc ENNReal.ofReal (r ^ 2) * (2 * volume (B \ G))
          = ENNReal.ofReal (2 * r ^ 2) * volume (B \ G) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
        _ ≤ ENNReal.ofReal (d * ε ^ 2) * volume (B \ G) := by gcongr
        _ = d * (ENNReal.ofReal (ε ^ 2) * volume (B \ G)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
        _ ≤ d * J := by gcongr
        _ ≤ _ := hJ
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hr.ne') ENNReal.ofReal_ne_top).1 h3
  have h4 : V = volume (B ∩ G) + volume (B \ G) := (measure_inter_add_sdiff B hG).symm
  have h5 : volume (B \ G) ≠ ∞ := measure_ne_top_of_subset Set.sdiff_subset hV
  have h6 : volume (B \ G) ≤ volume (B ∩ G) := by
    have : volume (B \ G) + volume (B \ G) ≤ volume (B ∩ G) + volume (B \ G) := by
      rw [← h4, ← two_mul]; exact h2
    exact (ENNReal.add_le_add_iff_right h5).1 this
  rw [h4, two_mul]
  gcongr

/-- Markov with both sides measured in units of a finite nonzero `V`. -/
lemma markov_ball {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {F : Ω → ℝ≥0∞}
    (hF : AEMeasurable F μ) {V : ℝ≥0∞} (hV0 : V ≠ 0) (hV : V ≠ ∞) {a b : ℝ} (ha : 0 < a)
    (hb : ∫⁻ x, F x ∂μ ≤ ENNReal.ofReal b * V) {A : Set Ω}
    (hA : ∀ x ∈ A, ENNReal.ofReal a * V ≤ F x) : μ A ≤ ENNReal.ofReal (b / a) := by
  have h1 : ENNReal.ofReal a * V * μ A ≤ ENNReal.ofReal b * V :=
    (mul_le_mul_right (measure_mono hA) _).trans ((mul_meas_ge_le_lintegral₀ hF _).trans hb)
  have h2 : V * (ENNReal.ofReal a * μ A) ≤ V * ENNReal.ofReal b := by
    calc _ = ENNReal.ofReal a * V * μ A := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h3 := (ENNReal.mul_le_mul_iff_right hV0 hV).1 h2
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.le_div_iff_mul_le (by simp [ha]) (by simp), mul_comm]
  exact h3

end B301
