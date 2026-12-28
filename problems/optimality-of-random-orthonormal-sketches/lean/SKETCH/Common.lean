import SKETCH.Gauss3

/-! Shared tools: averaging over priors, reflections, isometric embeddings. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SKETCH
set_option linter.unusedSectionVars false

/-- Averages over a sequence of priors bound the worst case, whatever the randomness `θ`. -/
theorem bayes {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (P : Measure Θ)
    [IsProbabilityMeasure P] (ν : ℕ → Measure X) [∀ k, IsProbabilityMeasure (ν k)]
    (L : ℕ → Θ × X → ℝ≥0∞) (hL : ∀ k, Measurable (L k)) (s β : ℝ≥0∞)
    (hs : ∀ k x, ∫⁻ θ, L k (θ, x) ∂P ≤ s)
    (hβ : ∀ θ, β ≤ liminf (fun k => ∫⁻ x, L k (θ, x) ∂(ν k)) atTop) : β ≤ s := by
  calc β = ∫⁻ _θ, β ∂P := by simp
    _ ≤ ∫⁻ θ, liminf (fun k => ∫⁻ x, L k (θ, x) ∂(ν k)) atTop ∂P := lintegral_mono hβ
    _ ≤ liminf (fun k => ∫⁻ θ, ∫⁻ x, L k (θ, x) ∂(ν k) ∂P) atTop :=
        lintegral_liminf_le fun k => (hL k).lintegral_prod_right'
    _ ≤ liminf (fun _ : ℕ => s) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        rw [lintegral_lintegral_swap (f := fun θ x => L k (θ, x)) (hL k).aemeasurable]
        calc _ ≤ ∫⁻ _x, s ∂(ν k) := lintegral_mono fun x => hs k x
          _ = s := by simp
    _ = s := by simp

/-- Volume of a slightly smaller ball. -/
theorem ratio_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (d : ℝ) :
    Tendsto (fun k : ℕ => (μ (Metric.ball 0 (k + 1)))⁻¹ * μ (Metric.ball 0 (k + 1 - d))) atTop
      (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal ((((k + 1 : ℝ) - d) / (k + 1)) ^ finrank ℝ E)) atTop
      (𝓝 1) := by
    have h2 : Tendsto (fun k : ℕ => (1 - d * (1 / ((k : ℝ) + 1))) ^ finrank ℝ E) atTop (𝓝 1) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d).const_sub 1
      simpa using this.pow (finrank ℝ E)
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_one] at h3
    refine h3.congr fun k => ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    congr 2; field_simp
  refine h1.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt d
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hb1 : μ (Metric.ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  have hp : (0 : ℝ) < k + 1 := by positivity
  rw [μ.addHaar_ball_of_pos 0 hp, μ.addHaar_ball_of_pos 0 (by linarith : (0 : ℝ) < k + 1 - d),
    div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.mul_inv (Or.inr hb1) (Or.inr hb0),
    ENNReal.div_eq_inv_mul]
  calc _ = (ENNReal.ofReal ((k + 1 : ℝ) ^ finrank ℝ E))⁻¹ *
        ENNReal.ofReal ((k + 1 - d : ℝ) ^ finrank ℝ E) *
        ((μ (Metric.ball 0 1))⁻¹ * μ (Metric.ball 0 1)) := by
        rw [ENNReal.inv_mul_cancel hb0 hb1, mul_one]
    _ = _ := by ring

/-- Pairing `(S, x)` with `(W S, x + δ S)` inside a ball. -/
theorem pair_ball {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure] (F : G × E → ℝ≥0∞) (hF : Measurable F)
    (W : G) (δ : G → E) (hδ : Measurable δ) (c : G → ℝ≥0∞)
    (h : ∀ S x, 2 * c S ≤ F (S, x) + F (W * S, x + δ S)) (R : ℝ) :
    ∫⁻ S, vol (Metric.ball 0 (R - ‖δ S‖)) * c S ∂μ ≤
      ∫⁻ S, ∫⁻ x in Metric.ball 0 R, F (S, x) ∂vol ∂μ := by
  let H : G × E → ℝ≥0∞ := (Set.univ ×ˢ Metric.ball 0 R).indicator F
  have hH : Measurable H := hF.indicator (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)
  have hHb : ∀ S x, x ∈ Metric.ball (0 : E) R → H (S, x) = F (S, x) := fun S x hx =>
    Set.indicator_of_mem (by exact ⟨trivial, hx⟩) _
  have e1 : ∀ S, ∫⁻ x in Metric.ball 0 R, F (S, x) ∂vol = ∫⁻ x, H (S, x) ∂vol := by
    intro S
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : E) R
    · rw [hHb S x hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, eq_comm]
      exact Set.indicator_of_notMem (fun hh => hx hh.2) _
  simp_rw [e1]
  have hWm : Measurable fun S : G => W * S := (continuous_const_mul W).measurable
  have hK : Measurable fun z : G × E => H (W * z.1, z.2 + δ z.1) :=
    hH.comp ((hWm.comp measurable_fst).prodMk (measurable_snd.add (hδ.comp measurable_fst)))
  have e2 : ∫⁻ S, ∫⁻ x, H (S, x) ∂vol ∂μ = ∫⁻ S, ∫⁻ x, H (W * S, x + δ S) ∂vol ∂μ := by
    rw [← lintegral_mul_left_eq_self _ W]
    refine lintegral_congr fun S => ?_
    exact (lintegral_add_right_eq_self (fun x => H (W * S, x)) (δ S)).symm
  have e3 : 2 * ∫⁻ S, vol (Metric.ball 0 (R - ‖δ S‖)) * c S ∂μ ≤
      2 * ∫⁻ S, ∫⁻ x, H (S, x) ∂vol ∂μ := by
    conv_rhs => rw [two_mul]
    conv_rhs => arg 2; rw [e2]
    rw [← lintegral_add_left hH.lintegral_prod_right', ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun S => ?_
    dsimp only
    rw [← lintegral_add_left (f := fun y => H (S, y)) (hH.comp measurable_prodMk_left)]
    calc _ = ∫⁻ _x in Metric.ball 0 (R - ‖δ S‖), 2 * c S ∂vol := by
          rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ x in Metric.ball 0 (R - ‖δ S‖), (H (S, x) + H (W * S, x + δ S)) ∂vol := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx => ?_
          rw [mem_ball_zero_iff] at hx
          rw [hHb _ _ (by rw [mem_ball_zero_iff]; linarith [norm_nonneg (δ S)]),
            hHb _ _ (by rw [mem_ball_zero_iff]; linarith [norm_add_le x (δ S)])]
          exact h S x
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 e3

section matrices
variable {𝕜 : Type} [RCLike 𝕜] {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- Orthogonal projection onto the range of `E` (zero if the Gram matrix is singular). -/
noncomputable def prj (E : Matrix ι κ 𝕜) : Matrix ι ι 𝕜 := E * (Eᴴ * E)⁻¹ * Eᴴ

theorem gram_inv_star (E : Matrix ι κ 𝕜) : ((Eᴴ * E)⁻¹)ᴴ = (Eᴴ * E)⁻¹ := by
  rw [conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]

theorem gram_inv_mid (E : Matrix ι κ 𝕜) :
    (Eᴴ * E)⁻¹ * (Eᴴ * E) * (Eᴴ * E)⁻¹ = (Eᴴ * E)⁻¹ := by
  by_cases h : IsUnit (Eᴴ * E).det
  · rw [nonsing_inv_mul _ h, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ h]; simp

theorem prj_star (E : Matrix ι κ 𝕜) : (prj E)ᴴ = prj E := by
  rw [prj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_inv_star,
    Matrix.mul_assoc]

theorem prj_sq (E : Matrix ι κ 𝕜) : prj E * prj E = prj E := by
  calc _ = E * ((Eᴴ * E)⁻¹ * (Eᴴ * E) * (Eᴴ * E)⁻¹) * Eᴴ := by simp only [prj, Matrix.mul_assoc]
    _ = _ := by rw [gram_inv_mid, prj]

/-- The reflection `1 - 2 Π`. -/
noncomputable def refl (E : Matrix ι κ 𝕜) : unitaryGroup ι 𝕜 :=
  ⟨1 - (prj E + prj E), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_add,
      prj_star, conjTranspose_one]
    have h := prj_sq E
    noncomm_ring
    simp only [h]
    abel⟩

/-- `tr(M (N* N)⁻¹ M*)` does not change under a common change of columns. -/
theorem quot_inv (M : Matrix ι κ 𝕜) (N : Matrix ρ κ 𝕜) (T : Matrix κ κ 𝕜) (hT : IsUnit T.det) :
    (M * T) * ((N * T)ᴴ * (N * T))⁻¹ * (M * T)ᴴ = M * (Nᴴ * N)⁻¹ * Mᴴ := by
  have hT' : IsUnit (Tᴴ).det := by rw [det_conjTranspose]; exact hT.star
  have e : (N * T)ᴴ * (N * T) = Tᴴ * ((Nᴴ * N) * T) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  calc _ = M * (T * T⁻¹) * (Nᴴ * N)⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hT, nonsing_inv_mul _ hT', Matrix.mul_one, Matrix.mul_one]

/-- `‖E (E* E)⁻¹ M*‖² = tr(M (E* E)⁻¹ M*)`. -/
theorem frob_quot (E : Matrix ι κ 𝕜) (M : Matrix ρ κ 𝕜) :
    frobSq (E * (Eᴴ * E)⁻¹ * Mᴴ) = RCLike.re (M * (Eᴴ * E)⁻¹ * Mᴴ).trace := by
  have h := frobSq_eq (E * (Eᴴ * E)⁻¹ * Mᴴ)
  have e : (E * (Eᴴ * E)⁻¹ * Mᴴ)ᴴ * (E * (Eᴴ * E)⁻¹ * Mᴴ) = M * (Eᴴ * E)⁻¹ * Mᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, gram_inv_star, conjTranspose_conjTranspose]
    calc _ = M * ((Eᴴ * E)⁻¹ * (Eᴴ * E) * (Eᴴ * E)⁻¹) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram_inv_mid]
  rw [e] at h
  rw [← h, RCLike.ofReal_re]

/-- An isometric embedding. -/
theorem exists_iso (h : Fintype.card κ ≤ Fintype.card ι) : ∃ J : Matrix ι κ 𝕜, Jᴴ * J = 1 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨(1 : Matrix ι ι 𝕜).submatrix id f, ?_⟩
  ext a b
  simp [mul_apply, one_apply, f.injective.eq_iff]
end matrices

/-- Rank of a product with one-sided inverses. -/
theorem rank_sandwich {𝕜 : Type} [RCLike 𝕜] {a b r : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hr : Fintype.card ρ = r)
    (M : Matrix (Fin a) ρ 𝕜) (N : Matrix ρ (Fin b) 𝕜) (P : Matrix ρ (Fin a) 𝕜)
    (Q : Matrix (Fin b) ρ 𝕜) (h : P * (M * N) * Q = 1) : (M * N).rank = r := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (hr ▸ M.rank_le_card_width)
  · have h1 : (1 : Matrix ρ ρ 𝕜).rank = r := by rw [rank_one, hr]
    rw [← h1, ← h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end SKETCH
