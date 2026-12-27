import Kernels.Stieltjes
import Kernels.Mittag

/-! **Lemma 1.2** and (1.2), and **Lemma 1.3**.

The paper inverts the Laplace transform on a contour.  Here both sides are shown to have the same
Laplace transform (using the Stieltjes transforms of `a` and `b`), and a uniqueness lemma, proved
from the Weierstrass approximation theorem, finishes the proof. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.NonrealZero

/-! ### Uniqueness for Laplace transforms -/

lemma subst_neg_exp (g : ℝ → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, g t = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * g (Real.exp (-x)) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-u) * -1) (Ioi 0) u :=
    fun u _ => ((hasDerivAt_id u).neg.exp).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := fun a _ c _ h =>
    neg_injective (Real.exp_injective h)
  have himg : (fun u : ℝ => Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu : (0 : ℝ) < u := hu
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
    · intro ht
      refine ⟨-Real.log t, ?_, by simp [Real.exp_log ht.1]⟩
      have := Real.log_neg ht.1 ht.2
      simp only [mem_Ioi]; linarith
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [himg] at h2
  rw [h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp [abs_of_pos (Real.exp_pos _)]

theorem laplace_unique {f : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn f (Ici 0))
    (hb : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (3 / 2 * x))
    (h : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 3) * x)) * f x = 0) :
    ∀ x, 0 ≤ x → f x = 0 := by
  set g : ℝ → ℝ := fun t => t ^ 2 * f (-Real.log t) with hg
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0 le_rfl)
    simpa using this
  have hgc : ContinuousOn g (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · have hlim : Tendsto (fun t : ℝ => C * t ^ (1 / 2 : ℝ)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have : ContinuousAt (fun t : ℝ => C * t ^ (1 / 2 : ℝ)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
        have h2 := this.tendsto
        rw [Real.zero_rpow (by norm_num), mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have g0 : g 0 = 0 := by simp [hg]
      rw [ContinuousWithinAt, g0]
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases ht.1.eq_or_lt with rfl | h0
      · rw [g0]; simp
      · have hl : 0 ≤ -Real.log t := by linarith [Real.log_nonpos h0.le ht.2]
        have h3 := hb _ hl
        have h4 : Real.exp (3 / 2 * -Real.log t) = t ^ (-(3 / 2) : ℝ) := by
          rw [Real.rpow_def_of_pos h0]; congr 1; ring
        rw [h4] at h3
        rw [hg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
        calc _ ≤ t ^ 2 * (C * t ^ (-(3 / 2) : ℝ)) := by gcongr
          _ = C * (t ^ (2 : ℝ) * t ^ (-(3 / 2) : ℝ)) := by
            rw [Real.rpow_two]; ring
          _ = _ := by rw [← Real.rpow_add h0]; norm_num
    · refine ((continuous_pow 2).continuousWithinAt).mul ?_
      refine ContinuousWithinAt.comp (t := Ici 0) (hc _ ?_)
        (Real.continuousAt_log h0.ne').neg.continuousWithinAt ?_
      · have := Real.log_nonpos h0.le ht.2; simp only [mem_Ici]; linarith
      · intro s hs
        have := Real.log_nonpos hs.1 hs.2; simp only [mem_Ici]; linarith
  have hmom : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, t ^ n * g t = 0 := by
    intro n
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, subst_neg_exp]
    refine Eq.trans ?_ (h n)
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hg, Real.log_exp, neg_neg]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    congr 2; push_cast; ring
  have hgi : ∀ k : ℝ → ℝ, ContinuousOn k (Icc 0 1) → IntervalIntegrable k volume 0 1 :=
    fun k hk => ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hpoly : ∀ P : Polynomial ℝ, ∫ t in (0 : ℝ)..1, P.eval t * g t = 0 := by
    intro P
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul, hmom, mul_zero]
    · intro i _
      exact hgi _ ((by fun_prop : Continuous fun t : ℝ => P.coeff i * t ^ i).continuousOn.mul hgc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hsq : ∫ t in (0 : ℝ)..1, g t * g t ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hgc (ε / (M + 1)) (by positivity)
    have e : ∫ t in (0 : ℝ)..1, g t * g t = ∫ t in (0 : ℝ)..1, (g t - P.eval t) * g t := by
      have h1 := intervalIntegral.integral_sub (f := fun t => g t * g t)
        (g := fun t => P.eval t * g t) (hgi _ (hgc.mul hgc))
        (hgi _ (P.continuous.continuousOn.mul hgc))
      rw [hpoly, sub_zero] at h1
      simp_rw [sub_mul]
      exact h1.symm
    rw [e, zero_add]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => (g t - P.eval t) * g t) (C := ε) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_mul, Real.norm_eq_abs, abs_sub_comm]
        calc _ ≤ ε / (M + 1) * M := by gcongr; exact (hP t ht').le; exact hM t ht'
          _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
    refine (le_abs_self _).trans (this.trans ?_)
    simp
  have hg0 : ∀ t ∈ Icc (0 : ℝ) 1, g t = 0 := by
    intro t ht
    by_contra hne
    exact absurd hsq (not_le.2 (intervalIntegral.integral_pos zero_lt_one (hgc.mul hgc)
      (fun s _ => mul_self_nonneg _) ⟨t, ht, mul_self_pos.2 hne⟩))
  intro x hx
  have := hg0 (Real.exp (-x)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  simpa [hg] using this

/-! ### The Laplace transforms of `A` and `B` -/

section Dens

variable {κ : ℝ → ℝ} (hκ : Dens κ)
include hκ

/-- `c ∫_0^∞ e^{-xr} κ(r) dr`. -/
noncomputable def Lap (κ : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * ∫ r in Ioi (0 : ℝ), Real.exp (-(x * r)) * κ r

lemma lap_meas : AEStronglyMeasurable κ (volume.restrict (Ioi 0)) := hκ.int.1

lemma lap_bound {x : ℝ} (hx : 0 ≤ x) : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
    ‖Real.exp (-(x * r)) * κ r‖ ≤ κ r := by
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  have h0 := hκ.nonneg r hr
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left h0 (Real.exp_le_one_iff.2 (by nlinarith))

lemma lap_integrable {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun r => Real.exp (-(x * r)) * κ r) (Ioi 0) :=
  Integrable.mono' hκ.int ((by fun_prop : Continuous fun r : ℝ => Real.exp (-(x * r)))
    |>.aestronglyMeasurable.mul (lap_meas hκ)) (lap_bound hκ hx)

lemma lap_continuousOn : ContinuousOn (Lap κ) (Ici 0) := by
  refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated (bound := κ)
    (fun x hx => (lap_integrable hκ hx).1) (fun x hx => lap_bound hκ hx) hκ.int
    (Eventually.of_forall fun r => ?_))
  exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-(x * r)) * κ r).continuousOn

omit hκ in
lemma c_pos : 0 < c := div_pos sin36_pos Real.pi_pos

lemma lap_nonneg (x : ℝ) : 0 ≤ Lap κ x := by
  refine mul_nonneg c_pos.le (setIntegral_nonneg measurableSet_Ioi fun r hr => ?_)
  have := hκ.nonneg r hr
  positivity

lemma lap_le {x : ℝ} (hx : 0 ≤ x) : Lap κ x ≤ c * ∫ r in Ioi (0 : ℝ), κ r := by
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (lap_integrable hκ hx) hκ.int ?_) c_pos.le
  filter_upwards [lap_bound hκ hx] with r hr using (le_abs_self _).trans hr

lemma lap_laplace {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x => Real.exp (-(p * x)) * Lap κ x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), Real.exp (-(p * x)) * Lap κ x =
      c * ∫ r in Ioi (0 : ℝ), κ r / (p + r) := by
  have hexp : ∀ q : ℝ, 0 < q → IntegrableOn (fun x : ℝ => Real.exp (-(q * x))) (Ioi 0) := by
    intro q hq
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
  have hexpI : ∀ q : ℝ, 0 < q → ∫ x in Ioi (0 : ℝ), Real.exp (-(q * x)) = 1 / q := by
    intro q hq
    have := integral_exp_mul_Ioi (neg_neg_of_pos hq) 0
    simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq] at this
    exact this
  constructor
  · refine Integrable.mono' ((hexp p hp).mul_const (c * ∫ r in Ioi (0 : ℝ), κ r)) ?_ ?_
    · exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(p * x))).continuousOn.mul
        ((lap_continuousOn hκ).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have hx : (0 : ℝ) < x := hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (lap_nonneg hκ x))]
      exact mul_le_mul_of_nonneg_left (lap_le hκ hx.le) (Real.exp_pos _).le
  · have hint : Integrable (Function.uncurry fun x r : ℝ =>
        Real.exp (-(p * x)) * (Real.exp (-(x * r)) * κ r))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine Integrable.mono' ((hexp p hp).mul_prod hκ.int) ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ (lap_meas hκ).comp_snd)
        · exact (by fun_prop : Continuous fun z : ℝ × ℝ => Real.exp (-(p * z.1))).aestronglyMeasurable
        · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
            Real.exp (-(z.1 * z.2))).aestronglyMeasurable
      · rw [Measure.prod_restrict]
        refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun z hz => ?_
        have h1 : (0 : ℝ) < z.1 := hz.1
        have h2 : (0 : ℝ) < z.2 := hz.2
        have h0 := hκ.nonneg _ h2
        try simp only [Function.uncurry]
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_of_le_one_left h0 (Real.exp_le_one_iff.2 (by nlinarith))
    have e : ∀ x : ℝ, Real.exp (-(p * x)) * Lap κ x =
        c * ∫ r in Ioi (0 : ℝ), Real.exp (-(p * x)) * (Real.exp (-(x * r)) * κ r) := fun x => by
      rw [integral_const_mul, Lap]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_integral_swap hint]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : (0 : ℝ) < r := hr
    have e2 : ∀ x : ℝ, Real.exp (-(p * x)) * (Real.exp (-(x * r)) * κ r) =
        Real.exp (-((p + r) * x)) * κ r := fun x => by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [e2]
    rw [integral_mul_const, hexpI _ (by linarith)]
    ring

end Dens

lemma A_eq : A = Lap a := rfl
lemma B_eq : B = Lap b := rfl

theorem A_nonneg (x : ℝ) : 0 ≤ A x := lap_nonneg dens_a x
theorem B_nonneg (x : ℝ) : 0 ≤ B x := lap_nonneg dens_b x

/-- The integral defining `A(x)` converges for `x ≥ 0`. -/
theorem A_integrable {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun r => Real.exp (-(x * r)) * a r) (Ioi 0) := lap_integrable dens_a hx

/-- The integral defining `B(x)` converges for `x ≥ 0`. -/
theorem B_integrable {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun r => Real.exp (-(x * r)) * b r) (Ioi 0) := lap_integrable dens_b hx

/-! ### The Laplace transform of the Mittag-Leffler kernels -/

/-- `x^{b-1} E_{α,b}(x^α)`, real. -/
noncomputable def Sk (b x : ℝ) : ℝ := x ^ (b - 1) * MLr (9 / 5) b (x ^ (9 / 5 : ℝ))

lemma sk_continuous {b : ℝ} (hb : 1 ≤ b) : Continuous (Sk b) :=
  (continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul
    ((MLr_continuous (by norm_num) hb).comp
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num)))

lemma sk_nonneg {b : ℝ} (hb : 1 ≤ b) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Sk b x :=
  mul_nonneg (Real.rpow_nonneg hx _) (MLr_nonneg (by norm_num) hb (Real.rpow_nonneg hx _))

lemma sk_mono {b : ℝ} (hb : 1 ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Sk b x ≤ Sk b y :=
  mul_le_mul (Real.rpow_le_rpow hx hxy (by linarith))
    (MLr_mono (by norm_num) hb (Real.rpow_nonneg hx _) (Real.rpow_le_rpow hx hxy (by norm_num)))
    (MLr_nonneg (by norm_num) hb (Real.rpow_nonneg hx _)) (Real.rpow_nonneg (hx.trans hxy) _)

lemma sk_laplace {b p : ℝ} (hb : 1 ≤ b) (hp : 1 < p) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(p * x)) * Sk b x =
      p ^ (9 / 5 - b) / (p ^ (9 / 5 : ℝ) - 1) := by
  have hp0 : 0 < p := by linarith
  set F : ℕ → ℝ → ℝ := fun k x =>
    (Real.Gamma (9 / 5 * k + b))⁻¹ * (x ^ ((9 / 5 * k + b) - 1) * Real.exp (-(p * x))) with hF
  have hpos : ∀ k : ℕ, 0 < 9 / 5 * (k : ℝ) + b := fun k => by positivity
  have hFi : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (rpow_exp_integrable (by linarith [hpos k]) hp0).const_mul _
  have hq1 : p ^ (-(9 / 5) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  have hq0 : 0 < p ^ (-(9 / 5) : ℝ) := by positivity
  have hFI : ∀ k : ℕ, ∫ x in Ioi (0 : ℝ), F k x = p ^ (-b) * (p ^ (-(9 / 5) : ℝ)) ^ k := by
    intro k
    rw [hF]; simp only
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (hpos k) hp0, mul_comm _
      (Real.Gamma _), inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos (hpos k)).ne', one_div,
      Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    congr 1; ring
  have hFn : ∀ k, ∫ x in Ioi (0 : ℝ), ‖F k x‖ = ∫ x in Ioi (0 : ℝ), F k x := fun k => by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : (0 : ℝ) < x := hx
    have := Real.Gamma_pos_of_pos (hpos k)
    exact Real.norm_of_nonneg (by positivity)
  have hgeo : HasSum (fun k : ℕ => p ^ (-b) * (p ^ (-(9 / 5) : ℝ)) ^ k)
      (p ^ (-b) * (1 - p ^ (-(9 / 5) : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
  have h := hasSum_integral_of_summable_integral_norm hFi
    (by simp_rw [hFn, hFI]; exact hgeo.summable)
  simp_rw [hFI] at h
  have e : ∫ x in Ioi (0 : ℝ), Real.exp (-(p * x)) * Sk b x =
      ∫ x in Ioi (0 : ℝ), ∑' k, F k x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : (0 : ℝ) < x := hx
    simp only [Sk, MLr]
    rw [← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hF]; simp only
    rw [show 9 / 5 * (k : ℝ) + b - 1 = (b - 1) + 9 / 5 * k by ring, Real.rpow_add hx,
      Real.rpow_mul hx.le, Real.rpow_natCast]
    ring
  rw [e, h.unique hgeo, Real.rpow_sub hp0, Real.rpow_neg hp0.le, Real.rpow_neg hp0.le]
  have h1 : 1 < p ^ (9 / 5 : ℝ) := Real.one_lt_rpow hp (by norm_num)
  have h2 : 0 < p ^ b := by positivity
  have h3 : p ^ (9 / 5 : ℝ) - 1 ≠ 0 := by linarith
  have h4 : 1 - (p ^ (9 / 5 : ℝ))⁻¹ = (p ^ (9 / 5 : ℝ) - 1) / p ^ (9 / 5 : ℝ) := by
    field_simp
  rw [h4, inv_div]
  field_simp

lemma sk_integrable {b p : ℝ} (hb : 1 ≤ b) (hp : 1 < p) :
    IntegrableOn (fun x => Real.exp (-(p * x)) * Sk b x) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [sk_laplace hb hp]
  have h1 : 1 < p ^ (9 / 5 : ℝ) := Real.one_lt_rpow hp (by norm_num)
  have : 0 < p ^ (9 / 5 : ℝ) - 1 := by linarith
  have hp0 : 0 < p := by linarith
  positivity

lemma sk_growth {b : ℝ} (hb : 1 ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → Sk b x ≤ C * Real.exp (3 / 2 * x) := by
  set I := ∫ x in Ioi (0 : ℝ), Real.exp (-(3 / 2 * x)) * Sk b x with hI
  have hi := sk_integrable hb (by norm_num : (1 : ℝ) < 3 / 2)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => Real.exp (-(3 / 2 * x)) * Sk b x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (Real.exp_pos _).le (sk_nonneg hb (le_of_lt hx))
  have hI0 : 0 ≤ I := integral_nonneg_of_ae hnn
  refine ⟨3 / 2 * I, by positivity, fun x hx => ?_⟩
  have hneg : (-(3 / 2) : ℝ) < 0 := by norm_num
  have h1 : ∫ y in Ioi x, Real.exp (-(3 / 2) * y) * Sk b x ≤ I := by
    calc _ ≤ ∫ y in Ioi x, Real.exp (-(3 / 2 * y)) * Sk b y := by
          refine setIntegral_mono_on ((integrableOn_exp_mul_Ioi hneg x).mul_const _)
            (hi.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi fun y hy => ?_
          rw [neg_mul]
          exact mul_le_mul_of_nonneg_left (sk_mono hb hx (le_of_lt hy)) (Real.exp_pos _).le
      _ ≤ I := setIntegral_mono_set hi hnn (Ioi_subset_Ioi hx).eventuallyLE
  rw [integral_mul_const, integral_exp_mul_Ioi hneg, neg_div_neg_eq, neg_mul, Real.exp_neg] at h1
  have h2 := Real.exp_pos (3 / 2 * x)
  have h3 : Sk b x = 3 / 2 * ((Real.exp (3 / 2 * x))⁻¹ / (3 / 2) * Sk b x) * Real.exp (3 / 2 * x) := by
    field_simp
  rw [h3]
  gcongr

/-! ### Lemma 1.2 -/

lemma neg_axis_aux {κ : ℝ → ℝ} (hκ : Dens κ) {b : ℝ} (hb : 1 ≤ b)
    (hst : ∀ p : ℝ, 1 < p → c * ∫ r in Ioi (0 : ℝ), κ r / (p + r) =
      1 / (9 / 5 * (p - 1)) - p ^ (9 / 5 - b) / (p ^ (9 / 5 : ℝ) - 1)) {x : ℝ} (hx : 0 ≤ x) :
    Sk b x = Real.exp x / (9 / 5) - Lap κ x := by
  obtain ⟨C, hC0, hC⟩ := sk_growth hb
  set I := c * ∫ r in Ioi (0 : ℝ), κ r with hI
  have hI0 : 0 ≤ I := mul_nonneg c_pos.le (setIntegral_nonneg measurableSet_Ioi hκ.nonneg)
  have key := laplace_unique (f := fun x => Real.exp x / (9 / 5) - Lap κ x - Sk b x)
    (C := 1 + I + C) ?_ ?_ ?_ x hx
  · linarith [key]
  · exact ((Real.continuous_exp.div_const _).continuousOn.sub (lap_continuousOn hκ)).sub
      (sk_continuous hb).continuousOn
  · intro x hx
    have h1 : 0 ≤ Real.exp x / (9 / 5) := by positivity
    have h2 : Real.exp x ≤ Real.exp (3 / 2 * x) := Real.exp_le_exp.2 (by linarith)
    have h3 := lap_nonneg hκ x
    have h4 : Lap κ x ≤ I * Real.exp (3 / 2 * x) :=
      (lap_le hκ hx).trans (le_mul_of_one_le_right hI0 (Real.one_le_exp (by linarith)))
    have h5 := sk_nonneg hb hx
    have h6 := hC x hx
    rw [abs_le]
    constructor <;> nlinarith [Real.exp_pos (3 / 2 * x)]
  · intro n
    set p : ℝ := (n : ℝ) + 3 with hp
    have hp1 : 1 < p := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    have hneg : -(p - 1) < 0 := by linarith
    have i1 : IntegrableOn (fun x : ℝ => Real.exp (-(p - 1) * x) / (9 / 5)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi hneg 0).div_const _
    have i2 := lap_laplace hκ (p := p) (by linarith)
    have i3 := sk_integrable hb hp1
    have e : ∀ x : ℝ, Real.exp (-(p * x)) * (Real.exp x / (9 / 5) - Lap κ x - Sk b x) =
        Real.exp (-(p - 1) * x) / (9 / 5) - Real.exp (-(p * x)) * Lap κ x -
          Real.exp (-(p * x)) * Sk b x := fun x => by
      rw [show -(p - 1) * x = -(p * x) + x by ring, Real.exp_add]; ring
    simp_rw [e]
    have j1 := integral_sub (f := fun x : ℝ => Real.exp (-(p - 1) * x) / (9 / 5) -
      Real.exp (-(p * x)) * Lap κ x) (g := fun x => Real.exp (-(p * x)) * Sk b x)
      (i1.sub i2.1) i3
    rw [j1, integral_sub i1 i2.1, i2.2, sk_laplace hb hp1, hst p hp1,
      integral_div, integral_exp_mul_Ioi hneg]
    have : p - 1 ≠ 0 := by linarith
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    field_simp
    ring

/-- **Lemma 1.2**, real form, for `A`. -/
theorem lemma_1_2_a {x : ℝ} (hx : 0 ≤ x) :
    x ^ (alpha - 1) * MLr alpha alpha (x ^ alpha) = Real.exp x / alpha - A x :=
  neg_axis_aux dens_a (b := 9 / 5) (by norm_num)
    (fun p hp => by rw [stieltjes_a hp, sub_self, Real.rpow_zero]) hx

/-- **Lemma 1.2**, real form, for `B`. -/
theorem lemma_1_2_b {x : ℝ} (hx : 0 ≤ x) :
    x * MLr alpha 2 (x ^ alpha) = Real.exp x / alpha - B x := by
  have h := neg_axis_aux dens_b (b := 2) (by norm_num)
    (fun p hp => by rw [stieltjes_b hp]; norm_num) hx
  rw [Sk, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact h

/-- **Lemma 1.2** in the paper's notation: `x^{α-1} E_{α,α}(x^α) = e^x/α - A(x)` and
`x E_{α,2}(x^α) = e^x/α - B(x)` for `x ≥ 0`. -/
theorem lemma_1_2 {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ (alpha - 1) : ℝ) : ℂ) * ML alpha alpha ((x ^ alpha : ℝ) : ℂ) =
        ((Real.exp x / alpha - A x : ℝ) : ℂ) ∧
      (x : ℂ) * ML alpha 2 ((x ^ alpha : ℝ) : ℂ) = ((Real.exp x / alpha - B x : ℝ) : ℂ) := by
  rw [← lemma_1_2_a hx, ← lemma_1_2_b hx, ML_ofReal, ML_ofReal]
  push_cast; exact ⟨rfl, rfl⟩

/-- `c ∫ a = 1/α`. -/
theorem integral_a : c * ∫ r in Ioi (0 : ℝ), a r = 1 / alpha := by
  have h := lemma_1_2_a le_rfl
  rw [Real.zero_rpow (by norm_num [alpha]), zero_mul, Real.exp_zero, A] at h
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at h
  linarith

/-- `c ∫ b = 1/α`. -/
theorem integral_b : c * ∫ r in Ioi (0 : ℝ), b r = 1 / alpha := by
  have h := lemma_1_2_b le_rfl
  rw [zero_mul, Real.exp_zero, B] at h
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at h
  linarith

/-- **(1.2)** For `λ = -ρ^α`, `ρ > 0`, `y ≥ 0`:
`e(y) = ρ^{1-α} (e^{ρy}/α - A(ρy))` and `w(y) = ρ^{-1} (e^{ρy}/α - B(ρy))`. -/
theorem eq_1_2 {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) :
    eK alpha (-((ρ ^ alpha : ℝ) : ℂ)) y =
        ((ρ ^ (1 - alpha) * (Real.exp (ρ * y) / alpha - A (ρ * y)) : ℝ) : ℂ) ∧
      wK alpha (-((ρ ^ alpha : ℝ) : ℂ)) y =
        ((ρ⁻¹ * (Real.exp (ρ * y) / alpha - B (ρ * y)) : ℝ) : ℂ) := by
  have h0 : 0 ≤ ρ * y := by positivity
  have e : -(-((ρ ^ alpha : ℝ) : ℂ)) * ((y ^ alpha : ℝ) : ℂ) = (((ρ * y) ^ alpha : ℝ) : ℂ) := by
    rw [Real.mul_rpow hρ.le hy]; push_cast; ring
  rw [eK, wK, e, ← lemma_1_2_a h0, ← lemma_1_2_b h0, ML_ofReal, ML_ofReal]
  constructor
  · have hh : ρ ^ (1 - alpha) * (ρ * y) ^ (alpha - 1) = y ^ (alpha - 1) := by
      rw [Real.mul_rpow hρ.le hy, ← mul_assoc, ← Real.rpow_add hρ,
        show 1 - alpha + (alpha - 1) = 0 by ring, Real.rpow_zero, one_mul]
    rw [← mul_assoc, hh]; push_cast; rfl
  · rw [← mul_assoc, inv_mul_cancel_left₀ hρ.ne']; push_cast; rfl

/-! ### Lemma 1.3 -/

lemma ab_sub {r : ℝ} (hr : 0 < r) : b r - a r = b r * (1 - r ^ 2) := by rw [a_eq hr]; ring

/-- **Lemma 1.3.** `0 < N_A(s) < N_B(s)` for real `s > 0` (both values are real). -/
theorem lemma_1_3 {s : ℝ} (hs : 0 < s) :
    (N_A s).im = 0 ∧ (N_B s).im = 0 ∧ 0 < (N_A s).re ∧ (N_A s).re < (N_B s).re := by
  refine ⟨N_A_real s, N_B_real s, ?_⟩
  have hs' : -(4 / 5) < s := by linarith
  have ia := weight_integrable dens_a hs'
  have ib := weight_integrable dens_b hs'
  rw [N_A_eq, N_B_eq, sym_ofReal, sym_ofReal, Complex.ofReal_re, Complex.ofReal_re]
  have posint : ∀ g : ℝ → ℝ, IntegrableOn g (Ioi 0) → (∀ r, 0 < r → 0 ≤ g r) →
      (∀ r, 1 < r → 0 < g r) → 0 < ∫ r in Ioi (0 : ℝ), g r := by
    intro g hg h0 h1
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => h0 r hr) hg]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (1 : ℝ)) fun r hr =>
      ⟨(h1 r hr).ne', mem_Ioi.2 (lt_trans one_pos (mem_Ioi.1 hr))⟩)
    simp
  have apos : ∀ r, 0 < r → 0 < a r := fun r hr =>
    div_pos (Real.rpow_pos_of_pos hr _) (d_pos hr.le)
  have bpos : ∀ r, 0 < r → 0 < b r := fun r hr =>
    div_pos (Real.rpow_pos_of_pos hr _) (d_pos hr.le)
  constructor
  · refine posint _ ia (fun r hr => ?_) (fun r hr => ?_)
    · have := apos r hr; positivity
    · have hr0 : 0 < r := by linarith
      have := apos r hr0; positivity
  · have hab : ∫ r in Ioi (0 : ℝ), (b r - a r) = 0 := by
      rw [integral_sub b_integrable a_integrable, sub_eq_zero]
      exact mul_left_cancel₀ c_pos.ne' (integral_b.trans integral_a.symm)
    have hi : IntegrableOn (fun r => (b r - a r) * 2 ^ (-s)) (Ioi 0) :=
      (b_integrable.sub a_integrable).mul_const _
    have key : (∫ r in Ioi (0 : ℝ), b r * (1 + r) ^ (-s)) - (∫ r in Ioi (0 : ℝ), a r * (1 + r) ^ (-s)) =
        ∫ r in Ioi (0 : ℝ), (b r * (1 + r) ^ (-s) - a r * (1 + r) ^ (-s) - (b r - a r) * 2 ^ (-s)) := by
      have j1 := integral_sub (f := fun r : ℝ => b r * (1 + r) ^ (-s) - a r * (1 + r) ^ (-s))
        (g := fun r => (b r - a r) * 2 ^ (-s)) (ib.sub ia) hi
      rw [j1, integral_sub ib ia, integral_mul_const, hab]; ring
    have e : ∀ r, 0 < r →
        b r * (1 + r) ^ (-s) - a r * (1 + r) ^ (-s) - (b r - a r) * 2 ^ (-s) =
          b r * ((1 - r ^ 2) * ((1 + r) ^ (-s) - 2 ^ (-s))) := fun r hr => by
      rw [← sub_mul, ab_sub hr]; ring
    have := posint (fun r => b r * (1 + r) ^ (-s) - a r * (1 + r) ^ (-s) -
      (b r - a r) * 2 ^ (-s)) ((ib.sub ia).sub hi) (fun r hr => ?_) (fun r hr => ?_)
    · rw [← key] at this; linarith
    · try dsimp only
      rw [e r hr]
      refine mul_nonneg (bpos r hr).le ?_
      rcases le_total r 1 with h | h
      · refine mul_nonneg (by nlinarith) (sub_nonneg.2 ?_)
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      · refine mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.2 ?_)
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    · have hr0 : 0 < r := by linarith
      try dsimp only
      rw [e r hr0]
      refine mul_pos (bpos r hr0) (mul_pos_of_neg_of_neg (by nlinarith) (sub_neg.2 ?_))
      exact Real.rpow_lt_rpow_of_neg (by norm_num) (by linarith) (by linarith)

end AIM397.Kernels
