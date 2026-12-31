import SketchReal.TrueC
import SketchReal.GaussUp

/-! Second moments of Haar matrices, almost sure statements for Haar matrices, conjugate transposes
of Gaussian matrices. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

theorem frob_re (M : Matrix ι κ 𝕜) : frobSq M = RCLike.re (Mᴴ * M).trace := by
  rw [← frobSq_eq, RCLike.ofReal_re]

theorem frob_re' (M : Matrix ι κ 𝕜) : frobSq M = RCLike.re (M * Mᴴ).trace := by
  rw [← frobSq_eq', RCLike.ofReal_re]

theorem frob_pyth {X Y : Matrix ι κ 𝕜} (h : Xᴴ * Y = 0) :
    frobSq (X + Y) = frobSq X + frobSq Y := by
  have h' : Yᴴ * X = 0 := by
    have := congrArg conjTranspose h
    simpa [conjTranspose_mul] using this
  rw [frob_re, frob_re, frob_re, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    h, h']
  simp

theorem frob_smul (t : ℝ) (M : Matrix ι κ 𝕜) : frobSq ((t : 𝕜) • M) = t ^ 2 * frobSq M := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
    Finset.mul_sum]

/-- One column. -/
def colm (M : Matrix ι κ 𝕜) (j : κ) : Matrix ι Unit 𝕜 := M.submatrix id fun _ => j

theorem frob_cols (M : Matrix ι κ 𝕜) : frobSq M = ∑ j, frobSq (colm M j) := by
  rw [frobSq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp [colm]

theorem colm_mul (A : Matrix ρ ι 𝕜) (M : Matrix ι κ 𝕜) (j : κ) :
    colm (A * M) j = A * colm M j := by
  ext a b; simp [colm, mul_apply]

/-- `E ‖B V* C‖² = ‖B‖² ‖C‖² / m` for a Haar unitary matrix `V` of size `m`. -/
theorem haar_second {m : ℕ} (hm : 0 < m) (B : Matrix ι (Fin m) 𝕜) (C : Matrix (Fin m) κ 𝕜) :
    ∫⁻ V : unitaryGroup (Fin m) 𝕜, ENNReal.ofReal (frobSq (B * V.1ᴴ * C)) ∂(haarU 𝕜 (Fin m)) =
      ENNReal.ofReal (frobSq B * frobSq C / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmeas : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (c : Matrix (Fin m) τ 𝕜),
      Measurable fun V : unitaryGroup (Fin m) 𝕜 => ENNReal.ofReal (frobSq (B * V.1ᴴ * c)) := by
    intro τ _ _ c
    exact (meas_frob (meas_mul (meas_mul measurable_const (meas_star meas_unitary))
      measurable_const)).ennreal_ofReal
  let h : Matrix (Fin m) Unit 𝕜 → ℝ≥0∞ := fun c =>
    ∫⁻ V : unitaryGroup (Fin m) 𝕜, ENNReal.ofReal (frobSq (B * V.1ᴴ * c)) ∂(haarU 𝕜 (Fin m))
  have h1 : ∀ (W : unitaryGroup (Fin m) 𝕜) c, h (W.1 * c) = h c := by
    intro W c
    have := lintegral_mul_left_eq_self (μ := haarU 𝕜 (Fin m))
      (fun V : unitaryGroup (Fin m) 𝕜 => ENNReal.ofReal (frobSq (B * V.1ᴴ * (W.1 * c)))) W
    simp only [h]
    rw [← this]
    refine lintegral_congr fun V => ?_
    have hW : W.1ᴴ * W.1 = 1 := mem_unitaryGroup_iff'.1 W.2
    have e : B * (W * V).1ᴴ * (W.1 * c) = B * V.1ᴴ * c := by
      have : (W * V).1ᴴ = V.1ᴴ * W.1ᴴ := conjTranspose_mul _ _
      rw [this]
      calc _ = B * V.1ᴴ * (W.1ᴴ * W.1) * c := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW, Matrix.mul_one]
    rw [e]
  let e₀ : Matrix (Fin m) Unit 𝕜 := colm (1 : Matrix (Fin m) (Fin m) 𝕜) (⟨0, hm⟩ : Fin m)
  have he : ∀ i : Fin m, (colm (1 : Matrix (Fin m) (Fin m) 𝕜) i)ᴴ *
      colm (1 : Matrix (Fin m) (Fin m) 𝕜) i = 1 := by
    intro i; ext a b; simp [colm, mul_apply, one_apply]
  have he' : e₀ᴴ * e₀ = 1 := he _
  have h2 : ∀ c : Matrix (Fin m) Unit 𝕜, cᴴ * c = 1 → h c = h e₀ := by
    intro c hc
    obtain ⟨W, hW⟩ := frame_trans e₀ c he' hc
    rw [← hW, h1]
  have h3 : ∀ c : Matrix (Fin m) Unit 𝕜, h c = ENNReal.ofReal (frobSq c) * h e₀ := by
    intro c
    have hG : cᴴ * c = ((frobSq c : ℝ) : 𝕜) • (1 : Matrix Unit Unit 𝕜) := by
      ext a b
      have := frobSq_eq c
      rw [trace, Finset.univ_unique, Finset.sum_singleton, diag] at this
      simp [this]
    rcases (frobSq_nonneg c).eq_or_lt with h0 | h0
    · have hc : c = 0 := by
        rw [← h0] at hG
        exact conjTranspose_mul_self_eq_zero.1 (by simpa using hG)
      rw [← h0, hc]; simp [h, frobSq]
    · set t := √(frobSq c) with ht
      have ht0 : 0 < t := Real.sqrt_pos.2 h0
      have htt : t ^ 2 = frobSq c := Real.sq_sqrt h0.le
      set u : Matrix (Fin m) Unit 𝕜 := ((t⁻¹ : ℝ) : 𝕜) • c with hu
      have hcu : c = (t : 𝕜) • u := by
        rw [hu, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ ht0.ne']; simp
      have huu : uᴴ * u = 1 := by
        rw [hu, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul, smul_smul,
          RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← htt]
        have : t⁻¹ * t⁻¹ * t ^ 2 = 1 := by field_simp
        rw [this]; simp
      rw [← h2 u huu, ← htt]
      conv_lhs => rw [hcu]
      simp only [h]
      rw [← lintegral_const_mul _ (hmeas u)]
      refine lintegral_congr fun V => ?_
      rw [Matrix.mul_smul, frob_smul, ENNReal.ofReal_mul (sq_nonneg t)]
  have h4 : (m : ℝ≥0∞) * h e₀ = ENNReal.ofReal (frobSq B) := by
    calc (m : ℝ≥0∞) * h e₀ = ∑ i : Fin m, h (colm 1 i) := by
          rw [Finset.sum_congr rfl fun i _ => h2 _ (he i)]; simp
      _ = ∫⁻ V : unitaryGroup (Fin m) 𝕜, ENNReal.ofReal (frobSq B) ∂(haarU 𝕜 (Fin m)) := by
          simp only [h]
          rw [← lintegral_finsetSum _ fun i _ => hmeas _]
          refine lintegral_congr fun V => ?_
          have hV : V.1ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => frobSq_nonneg _]
          congr 1
          simp_rw [← colm_mul]
          rw [← frob_cols, Matrix.mul_one, frobSq_mul_unitary _ hV]
      _ = _ := by simp
  have h5 : h e₀ = ENNReal.ofReal (frobSq B / m) := by
    rw [ENNReal.ofReal_div_of_pos hm', ← h4, ENNReal.ofReal_natCast, mul_comm,
      ENNReal.mul_div_cancel_right (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)]
  calc _ = ∫⁻ V : unitaryGroup (Fin m) 𝕜, ∑ j, ENNReal.ofReal (frobSq (B * V.1ᴴ * colm C j))
        ∂(haarU 𝕜 (Fin m)) := by
        refine lintegral_congr fun V => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => frobSq_nonneg _, frob_cols]
        exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun j _ => by rw [colm_mul])
    _ = ∑ j, h (colm C j) := lintegral_finsetSum _ fun j _ => hmeas _
    _ = _ := by
        rw [Finset.sum_congr rfl fun j _ => h3 (colm C j), h5, ← Finset.sum_mul, 
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => frobSq_nonneg _, ← frob_cols,
          ← ENNReal.ofReal_mul (frobSq_nonneg _)]
        congr 1; ring

/-- A property that holds for almost every Gaussian matrix, and depends on the range only, holds for
almost every Haar frame. -/
theorem haar_ae {p : ℕ} (hp : p ≤ Fintype.card ι) (C : Matrix ι (Fin p) 𝕜) (hC : Cᴴ * C = 1)
    {s : Set (Matrix ι (Fin p) 𝕜)} (hs : MeasurableSet s)
    (hinv : ∀ (B : Matrix ι (Fin p) 𝕜) (T : Matrix (Fin p) (Fin p) 𝕜), IsUnit T.det →
      (B * T ∈ s ↔ B ∈ s))
    (h : ∀ᵐ g ∂(gam 𝕜 ι p), col g ∈ s) :
    ∀ᵐ U : unitaryGroup ι 𝕜 ∂(haarU 𝕜 ι), U.1ᴴ * C ∈ s := by
  have h1 := haar_gauss hp C hC (sᶜ.indicator fun _ => 1) (measurable_const.indicator hs.compl)
    (fun B T hT => by
      by_cases hB : B ∈ s
      · rw [Set.indicator_of_notMem (by simpa using (hinv B T hT).2 hB),
          Set.indicator_of_notMem (by simpa using hB)]
      · rw [Set.indicator_of_mem (by simpa using fun h => hB ((hinv B T hT).1 h)),
          Set.indicator_of_mem (by simpa using hB)])
  have h2 : ∫⁻ g, sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (col g) ∂(gam 𝕜 ι p) = 0 := by
    refine (lintegral_eq_zero_iff ?_).2 ?_
    · exact (measurable_const.indicator hs.compl).comp col_meas
    filter_upwards [h] with g hg
    exact Set.indicator_of_notMem (by simpa using hg) _
  rw [h2] at h1
  replace h1 := (lintegral_eq_zero_iff (by
    exact (measurable_const.indicator hs.compl).comp
      (meas_mul meas_unitary_inv measurable_const))).1 h1
  filter_upwards [h1] with U hU
  by_contra hn
  have : sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ((U⁻¹).1 * C) = 1 := Set.indicator_of_mem hn _
  rw [this] at hU
  simp at hU

/-- The conjugate transpose of a Gaussian matrix is Gaussian. -/
theorem gam_conj {p m : ℕ} : MeasurePreserving
    (fun (h : Fin p → EuclideanSpace 𝕜 (Fin m)) (i : Fin m) =>
      (toLp 2 (fun j => star (h j i)) : EuclideanSpace 𝕜 (Fin p)))
    (gam 𝕜 (Fin m) p) (gam 𝕜 (Fin p) m) := by
  have hst : Continuous (star : 𝕜 → 𝕜) := continuous_star
  let T : ∀ a b : ℕ, PiLp 2 (fun _ : Fin a => EuclideanSpace 𝕜 (Fin b)) →
      PiLp 2 (fun _ : Fin b => EuclideanSpace 𝕜 (Fin a)) := fun a b x =>
    toLp 2 fun i => toLp 2 fun j => star (x j i)
  have hTc : ∀ a b, Continuous (T a b) := by
    intro a b
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => hst.comp ?_)
    fun_prop
  let L : PiLp 2 (fun _ : Fin p => EuclideanSpace 𝕜 (Fin m)) →L[ℝ]
      PiLp 2 (fun _ : Fin m => EuclideanSpace 𝕜 (Fin p)) :=
    { toFun := T p m
      map_add' := fun x y => by ext i j; simp [T]
      map_smul' := fun c x => by ext i j; simp [T, RCLike.real_smul_eq_coe_mul]
      cont := hTc p m }
  have h1 := std_map_coiso L (T m p) (fun x t => by
      change ⟪T p m x, t⟫ = ⟪x, T m p t⟫
      simp only [PiLp.inner_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ⟪star (x i j), t j i⟫ = ⟪x i j, star (t j i)⟫
      have key : ∀ a b : 𝕜, RCLike.re (a * starRingEnd 𝕜 (starRingEnd 𝕜 b)) =
          RCLike.re (starRingEnd 𝕜 a * starRingEnd 𝕜 b) := by
        intro a b; rw [RCLike.conj_conj, ← map_mul, RCLike.conj_re]
      rw [real_inner_eq_re_inner 𝕜, real_inner_eq_re_inner 𝕜, RCLike.inner_apply,
        RCLike.inner_apply]
      exact key _ _)
    (fun t => by
      have : ‖T m p t‖ ^ 2 = ‖t‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change ‖star (t i j)‖ ^ 2 = ‖t i j‖ ^ 2
        rw [norm_star]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this)
  have h2 := std_pi (E := fun _ : Fin p => EuclideanSpace 𝕜 (Fin m))
  have h3 := std_pi (E := fun _ : Fin m => EuclideanSpace 𝕜 (Fin p))
  have hof : ∀ a b : ℕ, Measurable (ofLp : PiLp 2 (fun _ : Fin a => EuclideanSpace 𝕜 (Fin b)) →
      (Fin a → EuclideanSpace 𝕜 (Fin b))) := fun a b => (PiLp.continuous_ofLp 2 _).measurable
  have hto : ∀ a b : ℕ, Measurable (toLp 2 : (Fin a → EuclideanSpace 𝕜 (Fin b)) →
      PiLp 2 (fun _ : Fin a => EuclideanSpace 𝕜 (Fin b))) :=
    fun a b => (PiLp.continuous_toLp 2 _).measurable
  have e : (fun (h : Fin p → EuclideanSpace 𝕜 (Fin m)) (i : Fin m) =>
      (toLp 2 (fun j => star (h j i)) : EuclideanSpace 𝕜 (Fin p))) =
      ofLp ∘ L ∘ (toLp 2) := rfl
  have hL : Measurable L := L.continuous.measurable
  refine ⟨by rw [e]; exact (hof _ _).comp (hL.comp (hto _ _)), ?_⟩
  rw [e, ← Measure.map_map (hof _ _) (hL.comp (hto _ _)), ← Measure.map_map hL (hto _ _)]
  unfold gam
  rw [h2, h1, ← h3, Measure.map_map (hof _ _) (hto _ _)]
  exact Measure.map_id

theorem col_conj {p m : ℕ} (h : Fin p → EuclideanSpace 𝕜 (Fin m)) :
    col (fun i : Fin m => (toLp 2 (fun j => star (h j i)) : EuclideanSpace 𝕜 (Fin p))) =
      (col h)ᴴ := by
  ext i j; simp [col]

end SketchReal
