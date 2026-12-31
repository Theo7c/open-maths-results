import SketchReal.Gauss2
import SketchReal.Scalar

/-! Expectations for a standard Gaussian vector indexed by `Fin q ⊕ Fin m`, real or complex. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal

namespace SketchReal

theorem dim_cases (𝕜 : Type) [RCLike 𝕜] : finrank ℝ 𝕜 = 1 ∨ finrank ℝ 𝕜 = 2 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · left; exact (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq.trans (by simp)
  · right; exact (RCLike.complexLinearIsometryEquiv h).toLinearEquiv.finrank_eq.trans (by simp)

variable (𝕜 : Type) [RCLike 𝕜] (q m : ℕ)

abbrev Eu := EuclideanSpace 𝕜 (Fin q ⊕ Fin m)

/-- Squared moduli of the coordinates. -/
def sqv (z : Eu 𝕜 q m) (i : Fin q ⊕ Fin m) : ℝ := ‖z i‖ ^ 2

/-- The conjectured constant for `ℓ = n - 1`, `r = n = q + m`. -/
noncomputable def beta : ℝ := (1 + q * finrank ℝ 𝕜 / (m * finrank ℝ 𝕜 - 2)) / m

variable {𝕜 q m}

@[fun_prop] theorem sqv_meas (i) : Measurable fun z : Eu 𝕜 q m => sqv 𝕜 q m z i := by
  unfold sqv; fun_prop

theorem ae_pos {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ∀ᵐ z ∂(stdGaussian (EuclideanSpace 𝕜 ι)), 0 < ‖z i‖ ^ 2 := by
  have hu : ‖(EuclideanSpace.single i (1 : 𝕜) : EuclideanSpace 𝕜 ι)‖ = 1 := by simp
  filter_upwards [std_inner_ne hu] with z hz
  have : z i ≠ 0 := by
    intro h; apply hz
    rw [real_inner_eq]; simp [h]
  positivity

theorem ae_pos_all : ∀ᵐ z ∂(stdGaussian (Eu 𝕜 q m)), ∀ i, 0 < sqv 𝕜 q m z i :=
  ae_all_iff.2 fun i => ae_pos i

/-- Integrals over independent coordinates. -/
theorem lint_pi {ι : Type} [Fintype ι] [DecidableEq ι] (f : EuclideanSpace 𝕜 ι → ℝ≥0∞)
    (hf : Measurable f) : ∫⁻ y : ι → 𝕜, f (toLp 2 y) ∂(Measure.pi fun _ => stdGaussian 𝕜) =
      ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace 𝕜 ι)) := by
  have hp := std_pi (E := fun _ : ι => 𝕜)
  change _ = ∫⁻ z, f z ∂(stdGaussian (PiLp 2 fun _ : ι => 𝕜))
  rw [← hp, lintegral_map hf (by fun_prop)]

/-- `E[P₀ / P]` for the two independent blocks of coordinates. -/
theorem ratio (h : 3 ≤ m * finrank ℝ 𝕜) :
    ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal ((∑ i : Fin q, ‖z (.inl i)‖ ^ 2) /
      (∑ j : Fin m, ‖z (.inr j)‖ ^ 2)) ∂(stdGaussian (Eu 𝕜 q m)) =
    ENNReal.ofReal (q * finrank ℝ 𝕜 / (m * finrank ℝ 𝕜 - 2)) := by
  have h3 : (3 : ℝ) ≤ m * finrank ℝ 𝕜 := by exact_mod_cast h
  rw [← lint_pi _ (by fun_prop)]
  have hs := (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin q ⊕ Fin m => stdGaussian 𝕜)).lintegral_comp
    (f := fun x : (Fin q → 𝕜) × (Fin m → 𝕜) => ENNReal.ofReal (∑ i, ‖x.1 i‖ ^ 2) *
      ENNReal.ofReal (1 / ∑ j, ‖x.2 j‖ ^ 2)) (by fun_prop)
  have hm := lintegral_prod_mul (μ := Measure.pi fun _ : Fin q => stdGaussian 𝕜)
    (ν := Measure.pi fun _ : Fin m => stdGaussian 𝕜)
    (f := fun x => ENNReal.ofReal (∑ i, ‖x i‖ ^ 2))
    (g := fun x => ENNReal.ofReal (1 / ∑ j, ‖x j‖ ^ 2))
    (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))
  have e1 := std_sq (E := EuclideanSpace 𝕜 (Fin q))
  have e2 := std_inv (E := EuclideanSpace 𝕜 (Fin m)) (by rw [finrank_eu]; simpa using h)
  rw [← lint_pi _ (by fun_prop)] at e1 e2
  simp only [EuclideanSpace.norm_sq_eq, finrank_eu, Fintype.card_fin] at e1 e2
  rw [e1, e2] at hm
  refine Eq.trans ?_ ((hs.trans hm).trans ?_)
  · refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
    rfl
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; ring

theorem aN_meas (j : Fin m) : Measurable fun z : Eu 𝕜 q m => aN (sqv 𝕜 q m z) j := by
  unfold aN; fun_prop
theorem wN_meas (a b : Fin m) : Measurable fun z : Eu 𝕜 q m => wN a b (sqv 𝕜 q m z) := by
  unfold wN; fun_prop
theorem sqv_nonneg (z : Eu 𝕜 q m) (i) : 0 ≤ sqv 𝕜 q m z i := sq_nonneg _
theorem aN_nonneg (z : Eu 𝕜 q m) (j : Fin m) : 0 ≤ aN (sqv 𝕜 q m z) j :=
  div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => sqv_nonneg z i) (sqv_nonneg z _))
    (sq_nonneg _)
theorem wN_nonneg (a b : Fin m) (z : Eu 𝕜 q m) : 0 ≤ wN a b (sqv 𝕜 q m z) :=
  div_nonneg (mul_nonneg (sqv_nonneg z _) (sqv_nonneg z _)) (sq_nonneg _)

/-- Averages do not change under a permutation of the coordinates. -/
theorem perm_inv (σ : Equiv.Perm (Fin q ⊕ Fin m)) (f : (Fin q ⊕ Fin m → ℝ) → ℝ≥0∞)
    (hf : Measurable fun z : Eu 𝕜 q m => f (sqv 𝕜 q m z)) :
    ∫⁻ z : Eu 𝕜 q m, f (fun i => sqv 𝕜 q m z (σ i)) ∂(stdGaussian (Eu 𝕜 q m)) =
      ∫⁻ z : Eu 𝕜 q m, f (sqv 𝕜 q m z) ∂(stdGaussian (Eu 𝕜 q m)) := by
  let A : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) 𝕜 := (1 : Matrix _ _ 𝕜).submatrix σ id
  have hA : A * Aᴴ = 1 := by
    ext i j
    simp [A, mul_apply, one_apply, σ.injective.eq_iff, eq_comm]
  have e : ∀ z : Eu 𝕜 q m, sqv 𝕜 q m (app A z) = fun i => sqv 𝕜 q m z (σ i) := by
    intro z; funext i
    simp [sqv, app_apply, A, mulVec, dotProduct, one_apply]
  conv_rhs => rw [← std_matrix A hA]
  rw [lintegral_map hf (app A).continuous.measurable]
  simp_rw [e]

theorem aN_swap (i j : Fin m) : ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (aN (sqv 𝕜 q m z) i)
      ∂(stdGaussian (Eu 𝕜 q m)) =
    ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (aN (sqv 𝕜 q m z) j) ∂(stdGaussian (Eu 𝕜 q m)) := by
  let τ := Equiv.swap i j
  let σ : Equiv.Perm (Fin q ⊕ Fin m) := Equiv.sumCongr (Equiv.refl _) τ
  rw [← perm_inv σ (fun p => ENNReal.ofReal (aN p j)) (aN_meas j).ennreal_ofReal]
  refine lintegral_congr fun z => ?_
  congr 1
  have h1 : ∑ x, sqv 𝕜 q m z (σ x) = ∑ x, sqv 𝕜 q m z x := Equiv.sum_comp σ _
  have h2 : ∑ x : Fin m, sqv 𝕜 q m z (σ (.inr x)) = ∑ x : Fin m, sqv 𝕜 q m z (.inr x) :=
    Equiv.sum_comp τ fun x => sqv 𝕜 q m z (.inr x)
  have h3 : σ (.inr j) = .inr i := by simp [σ, τ]
  rw [aN, aN, h1, h2, h3]

variable (𝕜 q m) in
theorem beta_pos (hm : 0 < m) (h : 3 ≤ m * finrank ℝ 𝕜) : 0 < beta 𝕜 q m := by
  have h3 : (3 : ℝ) ≤ m * finrank ℝ 𝕜 := by exact_mod_cast h
  have : (0 : ℝ) ≤ q * finrank ℝ 𝕜 / (m * finrank ℝ 𝕜 - 2) :=
    div_nonneg (by positivity) (by linarith)
  unfold beta; positivity

theorem aN_mean (h : 3 ≤ m * finrank ℝ 𝕜) (j : Fin m) :
    ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (aN (sqv 𝕜 q m z) j) ∂(stdGaussian (Eu 𝕜 q m)) =
      ENNReal.ofReal (beta 𝕜 q m) := by
  have hm : 0 < m := Fin.pos j
  have h3 : (3 : ℝ) ≤ m * finrank ℝ 𝕜 := by exact_mod_cast h
  have hb : (0 : ℝ) ≤ q * finrank ℝ 𝕜 / (m * finrank ℝ 𝕜 - 2) :=
    div_nonneg (by positivity) (by linarith)
  set I := ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (aN (sqv 𝕜 q m z) j) ∂(stdGaussian (Eu 𝕜 q m)) with hI
  have hsum : (m : ℝ≥0∞) * I = m * ENNReal.ofReal (beta 𝕜 q m) := by
    calc (m : ℝ≥0∞) * I = ∑ i : Fin m, ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (aN (sqv 𝕜 q m z) i)
          ∂(stdGaussian (Eu 𝕜 q m)) := by
          rw [Finset.sum_congr rfl fun i _ => aN_swap i j]; simp [hI]
      _ = ∫⁻ z : Eu 𝕜 q m, ∑ i : Fin m, ENNReal.ofReal (aN (sqv 𝕜 q m z) i)
          ∂(stdGaussian (Eu 𝕜 q m)) :=
          (lintegral_finsetSum _ fun i _ => (aN_meas i).ennreal_ofReal).symm
      _ = ∫⁻ z : Eu 𝕜 q m, (1 + ENNReal.ofReal ((∑ i : Fin q, ‖z (.inl i)‖ ^ 2) /
            (∑ j : Fin m, ‖z (.inr j)‖ ^ 2))) ∂(stdGaussian (Eu 𝕜 q m)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_pos_all] with z hz
          have hP : 0 < ∑ i : Fin m, sqv 𝕜 q m z (.inr i) :=
            Finset.sum_pos (fun i _ => hz _) ⟨j, Finset.mem_univ _⟩
          have hQ : 0 ≤ ∑ i : Fin q, sqv 𝕜 q m z (.inl i) :=
            Finset.sum_nonneg fun i _ => (hz _).le
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => aN_nonneg z i, ← ENNReal.ofReal_one]
          change _ = ENNReal.ofReal 1 + ENNReal.ofReal ((∑ i : Fin q, sqv 𝕜 q m z (.inl i)) /
            ∑ i : Fin m, sqv 𝕜 q m z (.inr i))
          rw [← ENNReal.ofReal_add zero_le_one (by positivity)]
          congr 1
          simp only [aN]
          rw [← Finset.sum_div, ← Finset.mul_sum, Fintype.sum_sum_type]
          field_simp
          ring
      _ = 1 + ENNReal.ofReal (q * finrank ℝ 𝕜 / (m * finrank ℝ 𝕜 - 2)) := by
          rw [lintegral_add_left measurable_const, ratio h]; simp
      _ = _ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hb, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; unfold beta; field_simp
  exact (ENNReal.mul_right_inj (by exact_mod_cast hm.ne') (by simp)).1 hsum

variable (𝕜 q) in
/-- `E[p_a p_b / P²]`; only `0 < κ ≤ 1` is needed. -/
noncomputable def kap (a b : Fin m) : ℝ :=
  (∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (wN a b (sqv 𝕜 q m z)) ∂(stdGaussian (Eu 𝕜 q m))).toReal

theorem kap_lint_le (a b : Fin m) :
    ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (wN a b (sqv 𝕜 q m z)) ∂(stdGaussian (Eu 𝕜 q m)) ≤ 1 := by
  calc _ ≤ ∫⁻ _z : Eu 𝕜 q m, 1 ∂(stdGaussian (Eu 𝕜 q m)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos_all] with z hz
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hP : 0 < ∑ i : Fin m, sqv 𝕜 q m z (.inr i) :=
          Finset.sum_pos (fun i _ => hz _) ⟨a, Finset.mem_univ _⟩
        have h1 : ∀ c : Fin m, sqv 𝕜 q m z (.inr c) ≤ ∑ i : Fin m, sqv 𝕜 q m z (.inr i) := fun c =>
          Finset.single_le_sum (f := fun i : Fin m => sqv 𝕜 q m z (.inr i)) (fun i _ => (hz _).le)
            (Finset.mem_univ c)
        rw [wN, div_le_one (by positivity), sq]
        exact mul_le_mul (h1 a) (h1 b) (hz _).le hP.le
    _ = 1 := by simp

theorem kap_eq (a b : Fin m) : ENNReal.ofReal (kap 𝕜 q a b) =
    ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (wN a b (sqv 𝕜 q m z)) ∂(stdGaussian (Eu 𝕜 q m)) :=
  ENNReal.ofReal_toReal ((kap_lint_le a b).trans_lt ENNReal.one_lt_top).ne

theorem kap_le (a b : Fin m) : kap 𝕜 q a b ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using kap_lint_le (𝕜 := 𝕜) (q := q) a b)

theorem kap_pos (a b : Fin m) : 0 < kap 𝕜 q a b := by
  rw [← ENNReal.ofReal_pos, kap_eq, pos_iff_ne_zero, Ne,
    lintegral_eq_zero_iff (wN_meas a b).ennreal_ofReal]
  intro h
  have : ∀ᵐ _z ∂(stdGaussian (Eu 𝕜 q m)), False := by
    filter_upwards [ae_pos_all, h] with z hz h3
    have hP : 0 < ∑ i : Fin m, sqv 𝕜 q m z (.inr i) :=
      Finset.sum_pos (fun i _ => hz _) ⟨a, Finset.mem_univ _⟩
    have : 0 < wN a b (sqv 𝕜 q m z) := by
      have := hz (.inr a); have := hz (.inr b); unfold wN; positivity
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h3
    linarith
  exact absurd (by simpa using this) (IsProbabilityMeasure.ne_zero (stdGaussian (Eu 𝕜 q m)))

/-- Integrated form of a pointwise bound. -/
theorem expect_le (h : 3 ≤ m * finrank ℝ 𝕜) (a b : Fin m) {f : Eu 𝕜 q m → ℝ} (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) {l : Fin m → ℝ} (hl : ∀ j, 0 ≤ l j) {w d e : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hb : ∀ z, (∀ i, 0 < sqv 𝕜 q m z i) →
      f z + w * wN a b (sqv 𝕜 q m z) + e ≤ ∑ j, l j * aN (sqv 𝕜 q m z) j + d) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂(stdGaussian (Eu 𝕜 q m)) ≤
      ENNReal.ofReal (beta 𝕜 q m * (∑ j, l j) + d - (w * kap 𝕜 q a b + e)) := by
  have hb0 := (beta_pos 𝕜 q m (Fin.pos a) h).le
  have hk : 0 ≤ w * kap 𝕜 q a b := mul_nonneg hw (kap_pos a b).le
  have hL : 0 ≤ ∑ j, l j := Finset.sum_nonneg fun j _ => hl j
  have key : ∫⁻ z, ENNReal.ofReal (f z) ∂(stdGaussian (Eu 𝕜 q m)) +
      ENNReal.ofReal (w * kap 𝕜 q a b + e) ≤ ENNReal.ofReal (beta 𝕜 q m * (∑ j, l j) + d) := by
    calc _ = ∫⁻ z, (ENNReal.ofReal (f z) + (ENNReal.ofReal w *
            ENNReal.ofReal (wN a b (sqv 𝕜 q m z)) + ENNReal.ofReal e))
            ∂(stdGaussian (Eu 𝕜 q m)) := by
          rw [lintegral_add_left hf.ennreal_ofReal,
            lintegral_add_left ((wN_meas a b).ennreal_ofReal.const_mul _),
            lintegral_const_mul _ (wN_meas a b).ennreal_ofReal, ← kap_eq, ← ENNReal.ofReal_mul hw,
            ENNReal.ofReal_add hk he]
          simp
      _ ≤ ∫⁻ z, ((∑ j, ENNReal.ofReal (l j) * ENNReal.ofReal (aN (sqv 𝕜 q m z) j)) +
            ENNReal.ofReal d) ∂(stdGaussian (Eu 𝕜 q m)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_pos_all] with z hz
          have h1 := wN_nonneg a b z
          have h2 : ∀ j, 0 ≤ l j * aN (sqv 𝕜 q m z) j := fun j => mul_nonneg (hl j) (aN_nonneg z j)
          simp_rw [← ENNReal.ofReal_mul (hl _)]
          rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_sum_of_nonneg fun j _ => h2 j,
            ← ENNReal.ofReal_add (by positivity) he,
            ← ENNReal.ofReal_add (hf0 z) (by positivity),
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => h2 j) hd]
          exact ENNReal.ofReal_le_ofReal (by linarith [hb z hz])
      _ = _ := by
          rw [lintegral_add_left (Finset.measurable_sum _ fun j _ =>
              (aN_meas j).ennreal_ofReal.const_mul _),
            lintegral_finsetSum _ fun j _ => (aN_meas j).ennreal_ofReal.const_mul _]
          simp_rw [lintegral_const_mul _ (aN_meas _).ennreal_ofReal, aN_mean h]
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => hl j,
            ← ENNReal.ofReal_mul hL]
          simp only [lintegral_const, measure_univ, mul_one]
          rw [← ENNReal.ofReal_add (by positivity) hd, mul_comm]
  rw [ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top key

end SketchReal
