import SketchReal.Proj

/-! Upper bounds matching `inv_trace` and `trace_gauss`, and images of Gaussian matrices under
rectangular co-isometries. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal RealInnerProductSpace ComplexOrder

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem gam_rect {p : ℕ} (A : Matrix κ ι 𝕜) (h : A * Aᴴ = 1) :
    MeasurePreserving (fun h : Fin p → EuclideanSpace 𝕜 ι => fun j => app A (h j))
      (gam 𝕜 ι p) (gam 𝕜 κ p) :=
  measurePreserving_pi _ _ fun _ => ⟨(app A).continuous.measurable, std_matrix A h⟩

/-- Averages of functions of `A Ω` for a co-isometry `A`. -/
theorem gam_int {p : ℕ} (A : Matrix κ ι 𝕜) (h : A * Aᴴ = 1) (φ : Matrix κ (Fin p) 𝕜 → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ g, φ (A * col g) ∂(gam 𝕜 ι p) = ∫⁻ g, φ (col g) ∂(gam 𝕜 κ p) := by
  simp_rw [← col_app]
  exact (gam_rect A h).lintegral_comp (hφ.comp col_meas)

theorem gam_ae {p : ℕ} (A : Matrix κ ι 𝕜) (h : A * Aᴴ = 1) {s : Matrix κ (Fin p) 𝕜 → Prop}
    (hs : ∀ᵐ g ∂(gam 𝕜 κ p), s (col g)) : ∀ᵐ g ∂(gam 𝕜 ι p), s (A * col g) := by
  have := (gam_rect (p := p) A h).quasiMeasurePreserving.ae hs
  simpa only [col_app] using this

/-- Selecting rows. -/
def sel (𝕜 : Type) [RCLike 𝕜] (f : κ → ι) : Matrix κ ι 𝕜 := (1 : Matrix ι ι 𝕜).submatrix f id

theorem sel_iso {f : κ → ι} (hf : Function.Injective f) : sel 𝕜 f * (sel 𝕜 f)ᴴ = 1 := by
  ext i j; simp [sel, mul_apply, one_apply, hf.eq_iff, eq_comm]

theorem sel_mul {p : Type} [Fintype p] (f : κ → ι) (M : Matrix ι p 𝕜) :
    sel 𝕜 f * M = M.submatrix f id := by
  ext i j; simp [sel, mul_apply, one_apply]

/-- A block of at least `p` rows is almost surely injective. -/
theorem ae_block {p : ℕ} {f : κ → ι} (hf : Function.Injective f) (hp : p ≤ Fintype.card κ) :
    ∀ᵐ g ∂(gam 𝕜 ι p), IsUnit (((col g).submatrix f id)ᴴ * (col g).submatrix f id).det := by
  have := gam_ae (𝕜 := 𝕜) (sel 𝕜 f) (sel_iso hf) (s := fun M => IsUnit (Mᴴ * M).det)
    (ae_indep (𝕜 := 𝕜) (ι := κ) hp)
  simpa only [sel_mul] using this

/-- An entry is almost surely nonzero. -/
theorem ae_entry {p : ℕ} (i : ι) (j : Fin p) : ∀ᵐ g ∂(gam 𝕜 ι p), col g i j ≠ 0 := by
  have h1 : ∀ᵐ z ∂(stdGaussian (EuclideanSpace 𝕜 ι)), z i ≠ 0 := by
    filter_upwards [ae_pos (𝕜 := 𝕜) i] with z hz h
    simp [h] at hz
  exact (measurePreserving_eval (fun _ : Fin p => stdGaussian (EuclideanSpace 𝕜 ι))
    j).quasiMeasurePreserving.ae h1

theorem self_dot' {ρ : Type} [Fintype ρ] (z : ρ → 𝕜) :
    star z ⬝ᵥ z = ((∑ i, ‖z i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast; rfl

theorem inv_trace_le {p : ℕ} (hp : p ≤ Fintype.card ι)
    (hd : 3 ≤ (Fintype.card ι + 1 - p) * finrank ℝ 𝕜) :
    ∫⁻ h, ENNReal.ofReal (RCLike.re (((col h)ᴴ * col h)⁻¹).trace) ∂(gam 𝕜 ι p) ≤
      ENNReal.ofReal (p / (((Fintype.card ι + 1 - p : ℕ) * finrank ℝ 𝕜 : ℝ) - 2)) := by
  rcases p with _ | p
  · simp
  have hm : ∀ j : Fin (p + 1), Measurable fun h : Fin (p + 1) → EuclideanSpace 𝕜 ι =>
      ENNReal.ofReal (RCLike.re (((col h)ᴴ * col h)⁻¹ j j)) := fun j =>
    ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp
      (meas_inv (meas_mul (meas_star col_meas) col_meas)).eval_matrix)
  simp_rw [trace, map_sum, diag]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun j _ => inv_diag_nonneg _ j]
  rw [lintegral_finsetSum _ fun j _ => hm j]
  have hj : ∀ j : Fin (p + 1),
      ∫⁻ h, ENNReal.ofReal (RCLike.re (((col h)ᴴ * col h)⁻¹ j j)) ∂(gam 𝕜 ι (p + 1)) ≤
      ENNReal.ofReal (1 / (((Fintype.card ι + 1 - (p + 1) : ℕ) * finrank ℝ 𝕜 : ℝ) - 2)) := by
    intro j
    rw [split_col j _ (hm j)]
    calc _ ≤ ∫⁻ _h : Fin p → EuclideanSpace 𝕜 ι,
          ENNReal.ofReal (1 / (((Fintype.card ι + 1 - (p + 1) : ℕ) * finrank ℝ 𝕜 : ℝ) - 2))
            ∂(gam 𝕜 ι p) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_indep (𝕜 := 𝕜) (ι := ι) (p := p) (by omega)] with h hh
          obtain ⟨ρ, _, _, C, hcard, hC, hCh, hproj⟩ := exists_proj' (col h) hh
          rw [Fintype.card_fin] at hcard
          have hc : Fintype.card ι + 1 - (p + 1) = Fintype.card ρ := by omega
          have hf : finrank ℝ (EuclideanSpace 𝕜 ρ) = Fintype.card ρ * finrank ℝ 𝕜 := finrank_eu
          have h3 := std_inv (E := EuclideanSpace 𝕜 ρ) (by rw [hf, ← hc]; exact hd)
          rw [hc, ← Nat.cast_mul, ← hf, ← h3,
            ← std_matrix Cᴴ (by rw [conjTranspose_conjTranspose, hC]),
            lintegral_map (by fun_prop) (app Cᴴ).continuous.measurable]
          refine lintegral_mono_ae ?_
          filter_upwards [insert_indep (by omega) j h hh] with x hx
          refine ENNReal.ofReal_le_ofReal ?_
          set H := col (j.insertNth x h : Fin (p + 1) → EuclideanSpace 𝕜 ι) with hHd
          obtain ⟨c, hcx⟩ := hproj (ofLp x)
          set v : Fin (p + 1) → 𝕜 := j.insertNth 1 (-c) with hv
          set s : ℝ := ‖app Cᴴ x‖ ^ 2 with hs
          have hvj : v j = 1 := by simp [hv]
          have hHv : H *ᵥ v = C *ᵥ (Cᴴ *ᵥ ofLp x) := by
            rw [hHd, col_insert]
            have : (fun i => v (j.succAbove i)) = -c := by funext i; simp [hv]
            rw [this, hvj, mulVec_neg, ← hcx]; simp
          have hhC : (col h)ᴴ * C = 0 := by
            have := congrArg conjTranspose hCh
            simpa [conjTranspose_mul] using this
          have hGv : (Hᴴ * H) *ᵥ v = Pi.single j (s : 𝕜) := by
            rw [← mulVec_mulVec, hHv]
            funext i
            rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
            · have e1 : (Hᴴ *ᵥ (C *ᵥ (Cᴴ *ᵥ ofLp x))) i = star (ofLp x) ⬝ᵥ (C *ᵥ (Cᴴ *ᵥ ofLp x)) := by
                simp [mulVec, dotProduct, hHd, col]
              rw [e1, dotProduct_mulVec, Pi.single_eq_same]
              have e2 : star (ofLp x) ᵥ* C = star (Cᴴ *ᵥ ofLp x) := by
                rw [star_mulVec, conjTranspose_conjTranspose]
              rw [e2, self_dot', hs, EuclideanSpace.norm_sq_eq]; rfl
            · have e1 : (Hᴴ *ᵥ (C *ᵥ (Cᴴ *ᵥ ofLp x))) (j.succAbove k) =
                  ((col h)ᴴ *ᵥ (C *ᵥ (Cᴴ *ᵥ ofLp x))) k := by
                simp [mulVec, dotProduct, hHd, col]
              rw [e1, mulVec_mulVec, hhC, zero_mulVec, Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
              rfl
          have hk : v = (Hᴴ * H)⁻¹ *ᵥ Pi.single j (s : 𝕜) := by
            rw [← hGv, mulVec_mulVec, nonsing_inv_mul _ hx, one_mulVec]
          have h1 : (1 : 𝕜) = (Hᴴ * H)⁻¹ j j * (s : 𝕜) := by
            rw [← hvj]; nth_rw 1 [hk]; simp [mulVec, dotProduct, Pi.single_apply]
          have h2 : (1 : ℝ) = RCLike.re ((Hᴴ * H)⁻¹ j j) * s := by
            have := congrArg RCLike.re h1
            rwa [RCLike.one_re, RCLike.re_mul_ofReal] at this
          have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; exact one_ne_zero h2
          exact (eq_div_of_mul_eq hs0 h2.symm).le
      _ = _ := by simp
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

/-- `E tr(Q (M* M)⁻¹ Q*) ≤ q p / (m - p - α)`. -/
theorem trace_gauss_le {p : ℕ} (hp : p + alpha 𝕜 < Fintype.card κ) :
    ∫⁻ h, ENNReal.ofReal (chi (col h)) ∂(gam 𝕜 (ι ⊕ κ) p) ≤
      ENNReal.ofReal (Fintype.card ι * p / (Fintype.card κ - p - alpha 𝕜)) := by
  let F : (Fin p → EuclideanSpace 𝕜 ι) × (Fin p → EuclideanSpace 𝕜 κ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (RCLike.re (col x.1 * ((col x.2)ᴴ * col x.2)⁻¹ * (col x.1)ᴴ).trace)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp
    (meas_trace (meas_mul (meas_mul (col_meas.comp measurable_fst)
      (meas_inv (meas_mul (meas_star (col_meas.comp measurable_snd))
        (col_meas.comp measurable_snd)))) (meas_star (col_meas.comp measurable_fst)))))
  have h1 : ∫⁻ h, ENNReal.ofReal (chi (col h)) ∂(gam 𝕜 (ι ⊕ κ) p) =
      ∫⁻ x, F x ∂((gam 𝕜 ι p).prod (gam 𝕜 κ p)) := gam_rows.lintegral_comp hF
  rw [h1, lintegral_prod_symm _ hF.aemeasurable]
  have h2 : ∀ b : Fin p → EuclideanSpace 𝕜 κ, ∫⁻ t, F (t, b) ∂(gam 𝕜 ι p) =
      ENNReal.ofReal (Fintype.card ι * finrank ℝ 𝕜) *
        ENNReal.ofReal (RCLike.re (((col b)ᴴ * col b)⁻¹).trace) := by
    intro b
    obtain ⟨Z, hZ⟩ := exists_sqrt (inv_psd (col b))
    have h3 : ∀ t : Fin p → EuclideanSpace 𝕜 ι, F (t, b) =
        ENNReal.ofReal (frobSq (col t * Zᴴ)) := by
      intro t
      have := frobSq_eq' (col t * Zᴴ)
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ,
        ← hZ, ← Matrix.mul_assoc] at this
      simp only [F]
      rw [← this, RCLike.ofReal_re]
    simp_rw [h3]
    rw [gam_mul, frobSq_conjTranspose, ENNReal.ofReal_mul (by positivity), hZ, ← frobSq_eq,
      RCLike.ofReal_re]
  simp_rw [h2]
  have hm : Measurable fun b : Fin p → EuclideanSpace 𝕜 κ =>
      ENNReal.ofReal (RCLike.re (((col b)ᴴ * col b)⁻¹).trace) :=
    ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp
      (meas_trace (meas_inv (meas_mul (meas_star col_meas) col_meas))))
  rw [lintegral_const_mul _ hm]
  have hle : p ≤ Fintype.card κ := by omega
  have hd : 3 ≤ (Fintype.card κ + 1 - p) * finrank ℝ 𝕜 := by
    unfold alpha at hp
    rcases dim_cases 𝕜 with h | h <;> rw [h] at hp ⊢ <;> omega
  refine (mul_le_mul_right (inv_trace_le (𝕜 := 𝕜) hle hd) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hp' : (p : ℝ) + alpha 𝕜 < Fintype.card κ := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega)]
  unfold alpha at hp' ⊢
  rcases dim_cases 𝕜 with h | h <;> rw [h] at hp' ⊢ <;> norm_num at hp' ⊢
  · ring
  · rw [show ((Fintype.card κ : ℝ) + 1 - p) * 2 - 2 = 2 * (Fintype.card κ - p) by ring]
    have hp2 : (p : ℝ) < Fintype.card κ := by exact_mod_cast hp'
    have : (Fintype.card κ : ℝ) - p ≠ 0 := by linarith
    field_simp

end SketchReal
