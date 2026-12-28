import SKETCH.PartA1

/-! Conjecture 7.1(a): the bound for one embedding. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SKETCH
set_option linter.unusedSectionVars false

section main
variable {𝕜 : Type} [RCLike 𝕜] {n l r m d p : ℕ} {Θ : Type*} [MeasurableSpace Θ]
  (J : Matrix (Fin n) (Fin r ⊕ Fin m) 𝕜) (K : Matrix (Fin d) (Fin r) 𝕜) (p₀ : Fin p)
  (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜)
  (ALG : Θ → Matrix (Fin l) (Fin d) 𝕜 → Matrix (Fin l) (Fin p) 𝕜 → Matrix (Fin d) (Fin p) 𝕜)

/-- The reflected inputs have the same sketch, so their losses cannot both be small. -/
theorem pairA {pc : ℕ} (hJ : Jᴴ * J = 1) (θ : Θ) (C : Matrix (Fin r ⊕ Fin m) (Fin pc) 𝕜)
    (hCW : Cᴴ * (Jᴴ * Ω θ) = 0) (j : Fin m) (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜)
    (S : unitaryGroup (Fin m) 𝕜) (x : EuclideanSpace 𝕜 (Fin r)) :
    2 * ENNReal.ofReal (1 + ‖shift ((V⁻¹).1 * C) j S‖ ^ 2 / 4) ≤
      lossA J K p₀ Ω ALG j (θ, V, S, x) +
        lossA J K p₀ Ω ALG j (θ, V, refl (bot ((V⁻¹).1 * C)) * S, x + shift ((V⁻¹).1 * C) j S) := by
  set B := (V⁻¹).1 * C with hB
  set δ := shift B j S with hδ
  -- the reflected input has the same sketch
  have hdata : (Ω θ)ᴴ * BB J p₀ j (V, refl (bot B) * S, x + δ) = (Ω θ)ᴴ * BB J p₀ j (V, S, x) := by
    simp only [BB]
    rw [hδ, pad_diff, Matrix.mul_add, Matrix.mul_add]
    have h0 : (Ω θ)ᴴ * (J * V.1) * B = 0 := by
      have e : V.1 * ((V⁻¹).1 * C) = C := by
        rw [← Matrix.mul_assoc]
        have : V.1 * (V⁻¹).1 = 1 := mem_unitaryGroup_iff.1 V.2
        rw [this, Matrix.one_mul]
      have h1 := congrArg conjTranspose hCW
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose, conjTranspose_zero] at h1
      rw [hB, Matrix.mul_assoc, Matrix.mul_assoc J, e, ← Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc (J * V.1) B, ← Matrix.mul_assoc _ (J * V.1 * B),
      ← Matrix.mul_assoc _ (J * V.1) B, h0, Matrix.zero_mul, add_zero]
  simp only [lossA, hdata]
  set X := ALG θ ((Ω θ)ᴴ * AA J K V) ((Ω θ)ᴴ * BB J p₀ j (V, S, x)) with hX
  have g1 := res_ge (K := K) p₀ hJ j (V, S, x) X
  have g2 := res_ge (K := K) p₀ hJ j (V, refl (bot B) * S, x + δ) X
  dsimp only at g1 g2
  set g : EuclideanSpace 𝕜 (Fin r) := toLp 2 (fun a => (Kᴴ * X) a p₀)
  have g3 : ‖δ‖ ≤ ‖x + δ - g‖ + ‖x - g‖ := by
    have : δ = (x + δ - g) - (x - g) := by abel
    conv_lhs => rw [this]
    exact norm_sub_le _ _
  have h2 : ∀ t : ℝ, 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := fun t => by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [← ENNReal.ofReal_add (frobSq_nonneg _) (frobSq_nonneg _), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (‖x + δ - g‖ - ‖x - g‖), norm_nonneg δ]

/-- Normalised volume of the smaller ball. -/
noncomputable def rat (𝕜 : Type) [RCLike 𝕜] (r k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ((Measure.addHaar : Measure (EuclideanSpace 𝕜 (Fin r))) (Metric.ball 0 (k + 1)))⁻¹ *
    (Measure.addHaar : Measure (EuclideanSpace 𝕜 (Fin r))) (Metric.ball 0 (k + 1 - t))

theorem rat_meas (k : ℕ) : Measurable (rat 𝕜 r k) := by
  have : Antitone fun t : ℝ => (Measure.addHaar : Measure (EuclideanSpace 𝕜 (Fin r)))
      (Metric.ball 0 (k + 1 - t)) :=
    fun a b hab => measure_mono (Metric.ball_subset_ball (by linarith))
  exact this.measurable.const_mul _

/-- The loss lower bound attached to column `j`. -/
noncomputable def cA {pc : ℕ} (C : Matrix (Fin r ⊕ Fin m) (Fin pc) 𝕜) (j : Fin m)
    (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜) (S : unitaryGroup (Fin m) 𝕜) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖shift ((V⁻¹).1 * C) j S‖ ^ 2 / 4)

section
variable {X : Type*} [MeasurableSpace X] {pc : ℕ} (C : Matrix (Fin r ⊕ Fin m) (Fin pc) 𝕜) (j : Fin m)
  {g : X → unitaryGroup (Fin r ⊕ Fin m) 𝕜} {s : X → unitaryGroup (Fin m) 𝕜}

theorem shiftg_meas (hg : Measurable g) (hs : Measurable s) :
    Measurable fun y => shift (((g y)⁻¹).1 * C) j (s y) := by
  have hB : Measurable fun y => ((g y)⁻¹).1 * C :=
    meas_mul (meas_unitary_inv.comp hg) measurable_const
  have hb := meas_bot.comp hB
  have h := meas_mul (meas_mul (meas_mul (meas_top.comp hB) (meas_inv (meas_mul (meas_star hb) hb)))
    (meas_star hb)) (meas_unitary.comp hs)
  refine (by fun_prop : Measurable (toLp 2 : (Fin r → 𝕜) → EuclideanSpace 𝕜 (Fin r))).comp ?_
  exact Measurable.of_eval fun a => (h.eval_matrix (i := a) (j := j)).const_mul (-2)

theorem termA_meas (hg : Measurable g) (hs : Measurable s) (k : ℕ) :
    Measurable fun y => rat 𝕜 r k ‖shift (((g y)⁻¹).1 * C) j (s y)‖ * cA C j (g y) (s y) := by
  have h := (shiftg_meas C j hg hs).norm
  exact Measurable.mul ((rat_meas k).comp h)
    (ENNReal.measurable_ofReal.comp (((h.pow_const 2).div_const 4).const_add 1))
end

theorem lossA_meas' (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin l) (Fin d) 𝕜 × Matrix (Fin l) (Fin p) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (θ : Θ) (j : Fin m) :
    Measurable fun x : XA 𝕜 r m => lossA J K p₀ Ω ALG j (θ, x) :=
  (lossA_meas J K p₀ Ω ALG hΩ hA j).comp (measurable_prodMk_left (x := θ))

theorem lossA_meas'' (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin l) (Fin d) 𝕜 × Matrix (Fin l) (Fin p) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (θ : Θ) (j : Fin m) (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜) :
    Measurable fun y : unitaryGroup (Fin m) 𝕜 × EuclideanSpace 𝕜 (Fin r) =>
      lossA J K p₀ Ω ALG j (θ, V, y) :=
  (lossA_meas' J K p₀ Ω ALG hΩ hA θ j).comp (measurable_prodMk_left (x := V))

theorem volA {pc : ℕ} (hJ : Jᴴ * J = 1) (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin l) (Fin d) 𝕜 × Matrix (Fin l) (Fin p) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (θ : Θ) (C : Matrix (Fin r ⊕ Fin m) (Fin pc) 𝕜)
    (hCW : Cᴴ * (Jᴴ * Ω θ) = 0) (j : Fin m) (V : unitaryGroup (Fin r ⊕ Fin m) 𝕜) (k : ℕ) :
    ∫⁻ S, rat 𝕜 r k ‖shift ((V⁻¹).1 * C) j S‖ * cA C j V S ∂(haarU 𝕜 (Fin m)) ≤
      ∫⁻ S, ∫⁻ x, lossA J K p₀ Ω ALG j (θ, V, S, x) ∂(ballLaw 𝕜 r k) ∂(haarU 𝕜 (Fin m)) := by
  let ν : Measure (EuclideanSpace 𝕜 (Fin r)) := Measure.addHaar
  have hF : Measurable fun y : unitaryGroup (Fin m) 𝕜 × EuclideanSpace 𝕜 (Fin r) =>
      lossA J K p₀ Ω ALG j (θ, V, y) :=
    lossA_meas'' J K p₀ Ω ALG hΩ hA θ j V
  have hp := pair_ball (haarU 𝕜 (Fin m)) ν (fun y => lossA J K p₀ Ω ALG j (θ, V, y)) hF
    (refl (bot ((V⁻¹).1 * C))) (fun S => shift ((V⁻¹).1 * C) j S)
    (shiftg_meas C j measurable_const measurable_id) (cA C j V)
    (fun S x => pairA J K p₀ Ω ALG hJ θ C hCW j V S x) (k + 1)
  have hne : (ν (Metric.ball 0 (k + 1)))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (Metric.measure_ball_pos ν 0 (by positivity)).ne'
  calc _ = (ν (Metric.ball 0 (k + 1)))⁻¹ *
        ∫⁻ S, ν (Metric.ball 0 (k + 1 - ‖shift ((V⁻¹).1 * C) j S‖)) * cA C j V S
          ∂(haarU 𝕜 (Fin m)) := by
        rw [← lintegral_const_mul' _ _ hne]
        exact lintegral_congr fun S => mul_assoc _ _ _
    _ ≤ (ν (Metric.ball 0 (k + 1)))⁻¹ * ∫⁻ S, ∫⁻ x in Metric.ball 0 (k + 1),
          lossA J K p₀ Ω ALG j (θ, V, S, x) ∂ν ∂(haarU 𝕜 (Fin m)) := mul_le_mul_right hp _
    _ = _ := by
        rw [← lintegral_const_mul' _ _ hne]
        refine lintegral_congr fun S => ?_
        rw [ballLaw, lintegral_smul_measure, smul_eq_mul]

/-- Lower bound for each fixed embedding. -/
theorem coreA (hJ : Jᴴ * J = 1) (hn : n = r + m) (hrl : r + alpha 𝕜 < l) (hln : l ≤ n)
    (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin l) (Fin d) 𝕜 × Matrix (Fin l) (Fin p) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (θ : Θ) :
    ENNReal.ofReal (m + r * (n - l) / (l - r - alpha 𝕜)) ≤
      liminf (fun k => ∫⁻ x, ∑ j, lossA J K p₀ Ω ALG j (θ, x) ∂(priorA 𝕜 r m k)) atTop := by
  obtain ⟨C, hC, hCW⟩ := exists_compl (p := n - l) (Jᴴ * Ω θ) (by simp; omega)
  have hV : ∀ k V, ∫⁻ S, ∑ j, rat 𝕜 r k ‖shift ((V⁻¹).1 * C) j S‖ * cA C j V S
        ∂(haarU 𝕜 (Fin m)) ≤
      ∑ j, ∫⁻ S, ∫⁻ x, lossA J K p₀ Ω ALG j (θ, V, S, x) ∂(ballLaw 𝕜 r k) ∂(haarU 𝕜 (Fin m)) := by
    intro k V
    rw [lintegral_finsetSum (f := fun j S => rat 𝕜 r k ‖shift ((V⁻¹).1 * C) j S‖ * cA C j V S) _
      fun j _ => termA_meas C j measurable_const measurable_id k]
    exact Finset.sum_le_sum fun j _ => volA J K p₀ Ω ALG hJ hΩ hA θ C hCW j V k
  have hstep : ∀ k, ∫⁻ y : unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜,
      ∑ j, rat 𝕜 r k ‖shift ((y.1⁻¹).1 * C) j y.2‖ * cA C j y.1 y.2
        ∂((haarU 𝕜 (Fin r ⊕ Fin m)).prod (haarU 𝕜 (Fin m))) ≤
      ∫⁻ x, ∑ j, lossA J K p₀ Ω ALG j (θ, x) ∂(priorA 𝕜 r m k) := by
    intro k
    have hLj : ∀ j, Measurable fun x : XA 𝕜 r m => lossA J K p₀ Ω ALG j (θ, x) := 
      lossA_meas' J K p₀ Ω ALG hΩ hA θ
    rw [lintegral_prod (fun y : unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜 =>
        ∑ j, rat 𝕜 r k ‖shift ((y.1⁻¹).1 * C) j y.2‖ * cA C j y.1 y.2) (Finset.measurable_sum _ fun j _ =>
      termA_meas C j measurable_fst measurable_snd k).aemeasurable,
      priorA, lintegral_prod (fun x : XA 𝕜 r m => ∑ j, lossA J K p₀ Ω ALG j (θ, x)) (Finset.measurable_sum _ fun j _ => hLj j).aemeasurable]
    refine lintegral_mono fun V => (hV k V).trans (le_of_eq ?_)
    rw [lintegral_finsetSum (f := fun j y => lossA J K p₀ Ω ALG j (θ, V, y)) _ fun j _ => lossA_meas'' J K p₀ Ω ALG hΩ hA θ j V]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_prod (fun y => lossA J K p₀ Ω ALG j (θ, V, y)) (lossA_meas'' J K p₀ Ω ALG hΩ hA θ j V).aemeasurable]
  refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall hstep))
  refine le_trans ?_ (lintegral_liminf_le fun k => Finset.measurable_sum _ fun j _ =>
      termA_meas C j measurable_fst measurable_snd k)
  have hlim : ∀ y : unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜,
      liminf (fun k => ∑ j, rat 𝕜 r k ‖shift ((y.1⁻¹).1 * C) j y.2‖ * cA C j y.1 y.2) atTop =
      ENNReal.ofReal m + ENNReal.ofReal (chi ((y.1⁻¹).1 * C)) := by
    intro y
    have : Tendsto (fun k => ∑ j, rat 𝕜 r k ‖shift ((y.1⁻¹).1 * C) j y.2‖ * cA C j y.1 y.2) atTop
        (𝓝 (∑ j, 1 * cA C j y.1 y.2)) :=
      tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.mul_const (ratio_tendsto _ _)
        (Or.inl one_ne_zero)
    rw [this.liminf_eq, ← shift_sum _ y.2, ← ENNReal.ofReal_add (by positivity)
      (Finset.sum_nonneg fun j _ => by positivity)]
    simp only [one_mul, cA]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Finset.sum_add_distrib]
    simp
  simp_rw [hlim]
  have hchi : Measurable fun V : unitaryGroup (Fin r ⊕ Fin m) 𝕜 =>
      ENNReal.ofReal (chi ((V⁻¹).1 * C)) :=
    ENNReal.measurable_ofReal.comp (meas_chi.comp (meas_mul meas_unitary_inv measurable_const))
  rw [lintegral_add_left measurable_const,
    lintegral_prod (fun y : unitaryGroup (Fin r ⊕ Fin m) 𝕜 × unitaryGroup (Fin m) 𝕜 =>
      ENNReal.ofReal (chi ((y.1⁻¹).1 * C))) (hchi.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [haar_gauss (by simp; omega) C hC (fun B => ENNReal.ofReal (chi B))
    (ENNReal.measurable_ofReal.comp meas_chi) fun B T hT => by
      exact congrArg (fun M => ENNReal.ofReal (RCLike.re (trace M)))
        (quot_inv (top B) (bot B) T hT)]
  have hαl : (r : ℝ) + alpha 𝕜 < l := by exact_mod_cast hrl
  have hln' : (l : ℝ) ≤ n := by exact_mod_cast hln
  have ht := trace_gauss (𝕜 := 𝕜) (ι := Fin r) (κ := Fin m) (p := n - l) (by simp; omega)
  refine le_trans (le_of_eq ?_) (add_le_add_right ht _)
  have hnR : (n : ℝ) = r + m := by exact_mod_cast hn
  have e : (Fintype.card (Fin m) : ℝ) - (n - l : ℕ) - alpha 𝕜 = l - r - alpha 𝕜 := by
    rw [Nat.cast_sub hln, Fintype.card_fin]; linarith
  rw [e, Fintype.card_fin, Nat.cast_sub hln, ← ENNReal.ofReal_add (by positivity)
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))]
end main
end SKETCH
