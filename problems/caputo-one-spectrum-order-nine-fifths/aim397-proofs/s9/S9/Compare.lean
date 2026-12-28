import S9.NegAxis
import S9.Growth

/-! # Section 9, step 6: comparison with an explicit function

`K(u) = Σ_n a_n u^{nβ}/Γ(1+nβ)` and `G(λ) = ∫_0^1 K(u) e_λ(1-u) du`.  On the negative axis `G` has
the same expansion as `Δ_p - Δ_0`; so `Δ_p - Δ_0 - G` is bounded on the real axis, hence constant,
hence `0`.  As `λ → +∞`, `λ(Δ_p - Δ_0) → 0` and `λG → K(1)`, so `K(1) = 0`, and for small `m`
this forces `m = 0`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Kernels

/-- `nβ`. -/
noncomputable def ka (n : ℕ) : ℝ := (n : ℝ) * Assembly.beta

lemma ka_nonneg (n : ℕ) : 0 ≤ ka n := mul_nonneg (Nat.cast_nonneg n) beta_pos.le

lemma ka_zero : ka 0 = 0 := by simp [ka]

lemma gamma_lower : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℝ, 1 ≤ x → c₀ ≤ Real.Gamma x := by
  have hc : ContinuousOn Real.Gamma (Icc 1 2) := fun x hx =>
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hx.1]).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀, h⟩ := isCompact_Icc.exists_isMinOn (s := Icc (1 : ℝ) 2) ⟨1, by simp⟩ hc
  refine ⟨min (Real.Gamma x₀) 1,
    lt_min (Real.Gamma_pos_of_pos (by linarith [hx₀.1])) one_pos, fun x hx => ?_⟩
  rcases le_total x 2 with h2 | h2
  · exact (min_le_left _ _).trans (h ⟨hx, h2⟩)
  · refine (min_le_right _ _).trans ?_
    have := Real.Gamma_strictMonoOn_Ici.monotoneOn (self_mem_Ici) (show x ∈ Ici 2 from h2) h2
    rwa [Real.Gamma_two] at this

/-- The terms of `K`. -/
noncomputable def kt (m : ℝ) (n : ℕ) (u : ℝ) : ℝ := co m n / Real.Gamma (ka n + 1) * u ^ ka n

noncomputable def Kf (m u : ℝ) : ℝ := ∑' n, kt m n u

lemma gam_n (n : ℕ) : 0 < Real.Gamma (ka n + 1) :=
  Real.Gamma_pos_of_pos (by linarith [ka_nonneg n])

lemma kt_cont (m : ℝ) (n : ℕ) : Continuous (kt m n) :=
  continuous_const.mul (Real.continuous_rpow_const (ka_nonneg n))

lemma kt_bound {c₀ : ℝ} (h0 : 0 < c₀) (hc : ∀ x : ℝ, 1 ≤ x → c₀ ≤ Real.Gamma x) (m : ℝ) (n : ℕ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖kt m n u‖ ≤ c₀⁻¹ * |co m n| := by
  have h1 := hc (ka n + 1) (by linarith [ka_nonneg n])
  have h2 : u ^ ka n ≤ 1 := Real.rpow_le_one hu.1 hu.2 (ka_nonneg n)
  have h3 : 0 ≤ u ^ ka n := Real.rpow_nonneg hu.1 _
  rw [kt, norm_mul, Real.norm_of_nonneg h3, Real.norm_eq_abs, abs_div, abs_of_pos (gam_n n)]
  calc _ ≤ |co m n| / Real.Gamma (ka n + 1) * 1 := by gcongr; exact div_nonneg (abs_nonneg _) (gam_n n).le
    _ ≤ |co m n| / c₀ := by rw [mul_one]; gcongr
    _ = _ := by rw [div_eq_inv_mul]

lemma Kf_props (m : ℝ) : ContinuousOn (Kf m) (Icc 0 1) ∧
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u ∈ Icc (0 : ℝ) 1, |Kf m u| ≤ S := by
  obtain ⟨c₀, h0, hc⟩ := gamma_lower
  have hs := (co_norm_summable m).mul_left c₀⁻¹
  exact ⟨continuousOn_tsum (fun n => (kt_cont m n).continuousOn) hs
      fun n u hu => kt_bound h0 hc m n hu,
    _, tsum_nonneg fun n => by positivity,
    fun u hu => tsum_of_norm_bounded hs.hasSum fun n => kt_bound h0 hc m n hu⟩

/-! ### Laplace transform of `K` over `(0,1)` -/

lemma rpow_laplace {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 1 ≤ ρ) :
    |(∫ u in Ioo (0 : ℝ) 1, u ^ k * Real.exp (-(ρ * u))) - Real.Gamma (k + 1) * ρ ^ (-k - 1)| ≤
      Real.exp (1 - ρ) * Real.Gamma (k + 1) := by
  have hρ0 : 0 < ρ := by linarith
  have hv : ∀ r : ℝ, 0 < r → ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(r * u)) =
      Real.Gamma (k + 1) * r ^ (-k - 1) := fun r hr => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (by linarith) hr
    rw [add_sub_cancel_right] at h
    rw [h, one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, mul_comm]
    congr 2; ring
  have hi : ∀ r : ℝ, 0 < r → IntegrableOn (fun u => u ^ k * Real.exp (-(r * u))) (Ioi 0) :=
    fun r hr => by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (by linarith) one_pos hr
      simpa using h
  have hU : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi zero_lt_one).symm
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := by rw [hU]; exact subset_union_right
  have h2 := setIntegral_union (f := fun u => u ^ k * Real.exp (-(ρ * u)))
    (Set.disjoint_left.2 fun v hv hv' => absurd hv.2 (not_lt.2 hv') : Disjoint (Ioo (0 : ℝ) 1) (Ici 1))
    measurableSet_Ici ((hi ρ hρ0).mono_set Ioo_subset_Ioi_self) ((hi ρ hρ0).mono_set hsub)
  rw [← hU] at h2
  rw [← hv ρ hρ0, h2, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  have h1 := hv 1 one_pos
  rw [Real.one_rpow, mul_one] at h1
  calc _ ≤ ∫ u in Ici (1 : ℝ), Real.exp (1 - ρ) * (u ^ k * Real.exp (-(1 * u))) := by
        refine norm_integral_le_of_norm_le (((hi 1 one_pos).mono_set hsub).const_mul _) ?_
        refine (ae_restrict_mem measurableSet_Ici).mono fun u hu => ?_
        have hu : (1 : ℝ) ≤ u := hu
        have hp : 0 ≤ u ^ k := Real.rpow_nonneg (by linarith) _
        rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hp
        nlinarith
    _ = Real.exp (1 - ρ) * ∫ u in Ici (1 : ℝ), u ^ k * Real.exp (-(1 * u)) :=
        integral_const_mul _ _
    _ ≤ Real.exp (1 - ρ) * ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(1 * u)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine setIntegral_mono_set (hi 1 one_pos) ?_ hsub.eventuallyLE
        refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
        have hu : (0 : ℝ) < u := hu
        change 0 ≤ u ^ k * Real.exp (-(1 * u))
        positivity
    _ = _ := by rw [h1]

lemma Kf_laplace (m : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    |ρ * (∫ u in Ioo (0 : ℝ) 1, Kf m u * Real.exp (-(ρ * u))) - ∑' n, ρ ^ (-(ka n)) * co m n| ≤
      ρ * Real.exp (1 - ρ) * ∑' n, |co m n| := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨c₀, h0, hc⟩ := gamma_lower
  have hs := (co_norm_summable m).mul_left c₀⁻¹
  have hpt : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, ‖kt m n u * Real.exp (-(ρ * u))‖ ≤ c₀⁻¹ * |co m n| :=
    fun n u hu => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
        (kt_bound h0 hc m n (Ioo_subset_Icc_self hu))
      exact Real.exp_le_one_iff.2 (by nlinarith [hu.1])
  have hi : ∀ n, IntegrableOn (fun u => kt m n u * Real.exp (-(ρ * u))) (Ioo 0 1) := fun n =>
    (((kt_cont m n).mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hn : Summable fun n => ∫ u in Ioo (0 : ℝ) 1, ‖kt m n u * Real.exp (-(ρ * u))‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hs
    calc _ ≤ ∫ u in Ioo (0 : ℝ) 1, c₀⁻¹ * |co m n| :=
          setIntegral_mono_on (hi n).norm (integrableOn_const (by simp)) measurableSet_Ioo (hpt n)
      _ = _ := by simp
  have h1 := (hasSum_integral_of_summable_integral_norm hi hn).mul_left ρ
  have e1 : ∫ u in Ioo (0 : ℝ) 1, ∑' n, kt m n u * Real.exp (-(ρ * u)) =
      ∫ u in Ioo (0 : ℝ) 1, Kf m u * Real.exp (-(ρ * u)) := by
    simp_rw [tsum_mul_right]; rfl
  rw [e1] at h1
  have h2 : Summable fun n => ρ ^ (-(ka n)) * co m n := by
    refine Summable.of_norm_bounded (co_norm_summable m) fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith [ka_nonneg n]))
  have h3 := h1.sub h2.hasSum
  rw [← h3.tsum_eq, ← Real.norm_eq_abs, ← tsum_mul_left]
  refine tsum_of_norm_bounded ((co_norm_summable m).mul_left _).hasSum fun n => ?_
  have hg := gam_n n
  have e2 : ∫ u in Ioo (0 : ℝ) 1, kt m n u * Real.exp (-(ρ * u)) =
      co m n / Real.Gamma (ka n + 1) * ∫ u in Ioo (0 : ℝ) 1, u ^ ka n * Real.exp (-(ρ * u)) := by
    rw [← integral_const_mul]; simp only [kt, mul_assoc]
  have e3 : ρ ^ (-(ka n)) = ρ * ρ ^ (-(ka n) - 1) := by
    rw [Real.rpow_sub_one hρ0.ne']; field_simp
  have h4 := rpow_laplace (ka_nonneg n) hρ
  set I := ∫ u in Ioo (0 : ℝ) 1, u ^ ka n * Real.exp (-(ρ * u))
  have e4 : ρ * (co m n / Real.Gamma (ka n + 1) * I) - ρ * ρ ^ (-(ka n) - 1) * co m n =
      ρ * (co m n / Real.Gamma (ka n + 1)) * (I - Real.Gamma (ka n + 1) * ρ ^ (-(ka n) - 1)) := by
    field_simp
  rw [e2, e3, e4, norm_mul, norm_mul, Real.norm_of_nonneg hρ0.le, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_of_pos hg]
  calc _ ≤ ρ * (|co m n| / Real.Gamma (ka n + 1)) * (Real.exp (1 - ρ) * Real.Gamma (ka n + 1)) := by
        gcongr
    _ = _ := by field_simp

/-! ### The function `G` -/

noncomputable def GG (m : ℝ) (lam : ℂ) : ℂ :=
  ∫ u in Ioo (0 : ℝ) 1, (Kf m u : ℂ) * eK alpha lam (1 - u)

lemma Kf_contC (m : ℝ) : ContinuousOn (fun u => (Kf m u : ℂ)) (Icc 0 1) :=
  Complex.continuous_ofReal.comp_continuousOn (Kf_props m).1

lemma GG_int_cont (m : ℝ) (lam : ℂ) :
    ContinuousOn (fun u => (Kf m u : ℂ) * eK alpha lam (1 - u)) (Icc 0 1) :=
  (Kf_contC m).mul ((e_cont lam).comp (continuous_const.sub continuous_id)).continuousOn

lemma GG_entire (m : ℝ) : Differentiable ℂ (GG m) := by
  obtain ⟨S, hS0, hS⟩ := (Kf_props m).2
  refine entire_integral (S := Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)
    (F := fun lam u => (Kf m u : ℂ) * eK alpha lam (1 - u))
    (fun lam => ((GG_int_cont m lam).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) (fun u _ => ?_) fun Λ => ?_
  · exact (differentiable_const _).mul (PK_entire one_lt_alpha one_lt_alpha.le (1 - u))
  · obtain ⟨E, hE0, hE⟩ := kernel_bounds one_lt_alpha Λ
    refine ⟨S * E, fun lam hl u hu => ?_⟩
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hS u (Ioo_subset_Icc_self hu))
      (hE lam hl (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1 (norm_nonneg _) hS0

lemma GG_growth (m : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℂ) (σ : ℝ), 1 ≤ σ → ‖lam‖ = σ ^ alpha →
    ‖GG m lam‖ ≤ C * Real.exp σ := by
  obtain ⟨S, hS0, hS⟩ := (Kf_props m).2
  refine ⟨S, hS0, fun lam σ hσ hl => ?_⟩
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun u => (Kf m u : ℂ) * eK alpha lam (1 - u)) (C := S * Real.exp σ) (by simp)
    fun u hu => by
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hS u (Ioo_subset_Icc_self hu)) ?_ (norm_nonneg _) hS0
      refine (e_growth hσ hl (by linarith [hu.2])).trans (Real.exp_le_exp.2 ?_)
      nlinarith [hu.1]
  simpa [GG] using h

lemma GG_limit (m : ℝ) : Tendsto (fun σ : ℝ => pw σ * GG m (pw σ)) atTop (𝓝 (Kf m 1 : ℂ)) := by
  have hg : ContinuousOn (fun t => (Kf m (1 - t) : ℂ)) (Icc 0 1) :=
    (Kf_contC m).comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := e_delta hg
  simp only [sub_zero] at h
  refine h.congr fun σ => ?_
  congr 1
  have h1 := cv_comm (fun t => (Kf m t : ℂ)) (eK alpha (pw σ)) (le_refl (1 : ℝ))
  rw [cv, cv] at h1
  rw [h1, GG]
  exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)

lemma A_le {x : ℝ} (hx : 0 ≤ x) : A x ≤ 1 / alpha := by
  rw [A_eq, ← integral_a]; exact lap_le dens_a hx

lemma GG_neg (m : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ‖((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) * GG m (-((ρ ^ alpha : ℝ) : ℂ)) -
      ((∑' n : ℕ, ρ ^ (-((n : ℝ) * Assembly.beta)) * (co m n / alpha) : ℝ) : ℂ)‖ ≤
        C * (ρ * Real.exp (-ρ)) := by
  obtain ⟨S, hS0, hS⟩ := (Kf_props m).2
  have hα := alpha_pos
  have hT : 0 ≤ ∑' n, |co m n| := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨S / alpha + Real.exp 1 * (∑' n, |co m n|) / alpha, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  set lam : ℂ := -((ρ ^ alpha : ℝ) : ℂ) with hlam
  set I := ∫ u in Ioo (0 : ℝ) 1, Kf m u * Real.exp (-(ρ * u)) with hI
  have hk := Kf_laplace m hρ
  rw [← hI] at hk
  have e1 : ∑' n : ℕ, ρ ^ (-((n : ℝ) * Assembly.beta)) * (co m n / alpha) =
      (∑' n, ρ ^ (-(ka n)) * co m n) / alpha := by
    rw [← tsum_div_const]; simp only [ka, mul_div_assoc]
  -- first difference
  have h1 : ‖((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) * GG m lam - ((ρ / alpha * I : ℝ) : ℂ)‖ ≤
      S / alpha * (ρ * Real.exp (-ρ)) := by
    have e2 : ((ρ / alpha * I : ℝ) : ℂ) = ∫ u in Ioo (0 : ℝ) 1,
        ((ρ / alpha * (Kf m u * Real.exp (-(ρ * u))) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_const_mul]
    have i1 : IntegrableOn (fun u => ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) *
        ((Kf m u : ℂ) * eK alpha lam (1 - u))) (Ioo 0 1) :=
      ((continuousOn_const.mul (GG_int_cont m lam)).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have i2 : IntegrableOn (fun u => ((ρ / alpha * (Kf m u * Real.exp (-(ρ * u))) : ℝ) : ℂ))
        (Ioo 0 1) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set Ioo_subset_Icc_self
      exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((Kf_props m).1.mul (by fun_prop)))
    rw [e2, GG, ← integral_const_mul, ← integral_sub i1 i2]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (f := fun u => ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) *
        ((Kf m u : ℂ) * eK alpha lam (1 - u)) - ((ρ / alpha * (Kf m u * Real.exp (-(ρ * u))) : ℝ) : ℂ))
      (C := S / alpha * (ρ * Real.exp (-ρ))) (by simp) fun u hu => by
        have hy : 0 ≤ 1 - u := by linarith [hu.2]
        have hA0 := A_nonneg (ρ * (1 - u))
        have hA1 := A_le (mul_nonneg hρ0.le hy)
        have ee : Real.exp (-ρ) * Real.exp (ρ * (1 - u)) = Real.exp (-(ρ * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have er : ρ ^ alpha * ρ ^ (1 - alpha) = ρ := by
          rw [← Real.rpow_add hρ0]; simp
        have e3 : ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) * ((Kf m u : ℂ) * eK alpha lam (1 - u)) -
            ((ρ / alpha * (Kf m u * Real.exp (-(ρ * u))) : ℝ) : ℂ) =
            ((-(Kf m u * (ρ * Real.exp (-ρ)) * A (ρ * (1 - u))) : ℝ) : ℂ) := by
          rw [hlam, (eq_1_2 hρ0 hy).1, ← ee]
          norm_cast
          calc _ = Real.exp (-ρ) * (ρ ^ alpha * ρ ^ (1 - alpha)) * Kf m u *
                (Real.exp (ρ * (1 - u)) / alpha - A (ρ * (1 - u))) -
                ρ / alpha * (Kf m u * (Real.exp (-ρ) * Real.exp (ρ * (1 - u)))) := by ring
            _ = _ := by rw [er]; ring
        rw [e3, Complex.norm_real, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg hA0,
          Real.norm_of_nonneg (by positivity : 0 ≤ ρ * Real.exp (-ρ)), Real.norm_eq_abs]
        calc _ ≤ S * (ρ * Real.exp (-ρ)) * (1 / alpha) := by
              gcongr; exact hS u (Ioo_subset_Icc_self hu)
          _ = _ := by ring
    simpa using h
  have h2 : ‖((ρ / alpha * I : ℝ) : ℂ) - (((∑' n, ρ ^ (-(ka n)) * co m n) / alpha : ℝ) : ℂ)‖ ≤
      Real.exp 1 * (∑' n, |co m n|) / alpha * (ρ * Real.exp (-ρ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real,
      show ρ / alpha * I - (∑' n, ρ ^ (-(ka n)) * co m n) / alpha =
        (ρ * I - ∑' n, ρ ^ (-(ka n)) * co m n) / alpha by ring, norm_div, Real.norm_of_nonneg hα.le,
      Real.norm_eq_abs]
    calc _ ≤ ρ * Real.exp (1 - ρ) * (∑' n, |co m n|) / alpha := by gcongr
      _ = _ := by rw [show 1 - ρ = 1 + -ρ by ring, Real.exp_add]; ring
  rw [e1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((ρ / alpha * I : ℝ) : ℂ) _).trans ?_
  rw [add_mul]; exact add_le_add h1 h2

/-! ### Small `m` -/

lemma small_mean : ∃ η : ℝ, 0 < η ∧ ∀ m : ℝ, |m| < η → Kf m 1 = 0 → m = 0 := by
  obtain ⟨c₀, h0, hc⟩ := gamma_lower
  have hα := alpha_pos
  have hα1 := one_lt_alpha
  refine ⟨min 1 (c₀ / (alpha * Real.exp 1)), by positivity, fun m hm hK => ?_⟩
  have hm1 : |m| < 1 := hm.trans_le (min_le_left _ _)
  have hm2 : |m| < c₀ / (alpha * Real.exp 1) := hm.trans_le (min_le_right _ _)
  by_contra hne
  have hpos : 0 < |m| := abs_pos.2 hne
  have hsum : Summable fun n => kt m n 1 :=
    Summable.of_norm_bounded ((co_norm_summable m).mul_left c₀⁻¹)
      fun n => kt_bound h0 hc m n (by simp)
  rw [Kf, hsum.tsum_eq_zero_add] at hK
  have e0 : kt m 0 1 = m / alpha := by simp [kt, ka_zero, co]
  have hb : ∀ n, ‖kt m (n + 1) 1‖ ≤ c₀⁻¹ * |m| ^ 2 * (1 / n.factorial) := fun n => by
    refine (kt_bound h0 hc m (n + 1) (by simp)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hd : (0 : ℝ) < (n + 1 + 1).factorial * alpha ^ (n + 1 + 1) := by positivity
    rw [co, abs_div, abs_of_pos hd, abs_pow, mul_one_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one (abs_nonneg _) hm1.le (by omega)
    · have h1 : (n.factorial : ℝ) ≤ (n + 1 + 1).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hα1.le))
  have he : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using this
  have h1 := tsum_of_norm_bounded (he.mul_left (c₀⁻¹ * |m| ^ 2)) hb
  have h2 : ∑' n, kt m (n + 1) 1 = -(m / alpha) := by rw [e0] at hK; linarith
  rw [h2, norm_neg, norm_div, Real.norm_of_nonneg hα.le, Real.norm_eq_abs] at h1
  have h3 : |m| / alpha < |m| / alpha := by
    calc _ ≤ c₀⁻¹ * |m| ^ 2 * Real.exp 1 := h1
      _ = c₀⁻¹ * |m| * Real.exp 1 * |m| := by ring
      _ < c₀⁻¹ * |m| * Real.exp 1 * (c₀ / (alpha * Real.exp 1)) := by gcongr
      _ = _ := by field_simp
  exact lt_irrefl _ h3

lemma Kf_zero (u : ℝ) : Kf 0 u = 0 := by simp [Kf, kt, co]

/-! ### The comparison -/

lemma bounded_real {g : ℝ → ℂ} (hg : Continuous g) (h1 : Tendsto g atTop (𝓝 0))
    (h2 : Tendsto g atBot (𝓝 0)) : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 h1).eventually (gt_mem_nhds one_pos))
  obtain ⟨Y, hY⟩ := eventually_atBot.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually (gt_mem_nhds one_pos))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := Y) (b := X)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 1, fun x => ?_⟩
  rcases le_total X x with h | h
  · exact (hX x h).le.trans (le_max_right _ _)
  rcases le_total x Y with h' | h'
  · exact (hY x h').le.trans (le_max_right _ _)
  · exact (hM x ⟨h', h⟩).trans (le_max_left _ _)

lemma root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ alpha⁻¹) ^ alpha = x := by
  rw [← Real.rpow_mul hx, inv_mul_cancel₀ alpha_pos.ne', Real.rpow_one]

/-- Small mean and `Φ(p) = 0` on `(0,1)` give `Δ_p = Δ_0`. -/
theorem compare (h1 : Assembly.Sec1Series) (h5 : Assembly.Sec5) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ → ℝ, ContinuousOn p (Icc 0 1) → |mean p| < η →
      (∀ v ∈ Ioo (0 : ℝ) 1, Assembly.PhiFun p v = 0) → ∀ D D₀ : ℂ → ℂ,
        IsCharFun (9 / 5) p D → IsCharFun (9 / 5) (fun _ => 0) D₀ → D = D₀ := by
  obtain ⟨η, hη, hsm⟩ := small_mean
  refine ⟨η, hη, fun p hp hmean hΦ D D₀ hD hD₀ => ?_⟩
  set m := mean p with hmdef
  have hα := alpha_pos
  have h0c : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) := continuousOn_const
  have hα2 : alpha < 2 := by norm_num [alpha]
  have dD : Differentiable ℂ D := char_entire (α := alpha) one_lt_alpha (Foundations.isPotential_of_continuousOn hp) hα2 hD
  have dD₀ : Differentiable ℂ D₀ :=
    char_entire (α := alpha) one_lt_alpha (Foundations.isPotential_of_continuousOn h0c) hα2 hD₀
  set g : ℂ → ℂ := fun z => D z - D₀ z - GG m z with hg
  have dg : Differentiable ℂ g := (dD.sub dD₀).sub (GG_entire m)
  -- positive axis
  have hDD : Tendsto (fun σ : ℝ => pw σ * (D (pw σ) - D₀ (pw σ))) atTop (𝓝 0) := by
    refine (char_limit hp hD).congr fun σ => ?_
    rw [char_zero (α := alpha) one_lt_alpha hD₀ (pw σ)]
  have hpg : Tendsto (fun σ : ℝ => pw σ * g (pw σ)) atTop (𝓝 (0 - (Kf m 1 : ℂ))) := by
    refine (hDD.sub (GG_limit m)).congr fun σ => ?_
    simp only [hg]; ring
  have hinv : Tendsto (fun σ : ℝ => (pw σ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun σ : ℝ => (((σ ^ alpha)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_atTop hα).inv_tendsto_atTop
    simpa [pw] using h
  have hpos : Tendsto (fun σ : ℝ => g (pw σ)) atTop (𝓝 0) := by
    have h := hinv.mul hpg
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    have : pw σ ≠ 0 := by
      rw [← norm_pos_iff, pw_norm hσ]; positivity
    field_simp
  -- negative axis
  have hneg : Tendsto (fun ρ : ℝ => g (-((ρ ^ alpha : ℝ) : ℂ))) atTop (𝓝 0) := by
    obtain ⟨C, hC, hC'⟩ := neg_axis h1 h5 hp hΦ hD hD₀
    obtain ⟨C₂, hC₂, hC₂'⟩ := GG_neg m
    have hz : Tendsto (fun ρ : ℝ => (C + C₂) * ρ ^ (-(4 / 5) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).const_mul (C + C₂)
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop 1] with ρ hρ
    have hρ0 : 0 < ρ := by linarith
    have a1 := hC' ρ hρ
    have a2 := hC₂' ρ hρ
    rw [← hmdef] at a1
    set lam : ℂ := -((ρ ^ alpha : ℝ) : ℂ)
    set T : ℂ := ((∑' n : ℕ, ρ ^ (-((n : ℝ) * Assembly.beta)) * (co m n / alpha) : ℝ) : ℂ)
    set w : ℝ := Real.exp (-ρ) * ρ ^ alpha with hw
    have hw0 : 0 < w := by positivity
    have e : (w : ℂ) * g lam = ((w : ℂ) * (D lam - D₀ lam) - T) - ((w : ℂ) * GG m lam - T) := by
      simp only [hg]; ring
    have a3 : ‖(w : ℂ) * g lam‖ ≤ (C + C₂) * (ρ * Real.exp (-ρ)) := by
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans ?_)
      have := le_mul_of_one_le_left (mul_nonneg hC (Real.exp_pos (-ρ)).le) hρ
      nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le] at a3
    refine le_of_mul_le_mul_left (a3.trans (le_of_eq ?_)) hw0
    have er : ρ ^ alpha * ρ ^ (-(4 / 5) : ℝ) = ρ := by
      rw [← Real.rpow_add hρ0, alpha]; norm_num
    calc _ = (C + C₂) * Real.exp (-ρ) * ρ := by ring
      _ = (C + C₂) * Real.exp (-ρ) * (ρ ^ alpha * ρ ^ (-(4 / 5) : ℝ)) := by rw [er]
      _ = _ := by rw [hw]; ring
  -- `g` is constant
  have hroot : Tendsto (fun x : ℝ => x ^ alpha⁻¹) atTop atTop := tendsto_rpow_atTop (by positivity)
  have t1 : Tendsto (fun x : ℝ => g (x : ℂ)) atTop (𝓝 0) := by
    refine (hpos.comp hroot).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [Function.comp, pw, root_pow hx]
  have t2 : Tendsto (fun x : ℝ => g (x : ℂ)) atBot (𝓝 0) := by
    refine ((hneg.comp hroot).comp tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    simp only [Function.comp, root_pow (neg_nonneg.2 hx)]
    push_cast; rw [neg_neg]
  obtain ⟨Bd', hBd⟩ := bounded_real (dg.continuous.comp Complex.continuous_ofReal) t1 t2
  obtain ⟨C₁, _, g1⟩ := char_growth hp hD
  obtain ⟨C₂, _, g2⟩ := char_growth h0c hD₀
  obtain ⟨C₃, _, g3⟩ := GG_growth m
  have hconst := entire_const dg (C := C₁ + C₂ + C₃) (B := Bd') (fun lam σ hσ hl => by
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (D lam) (D₀ lam)
    linarith [g1 lam σ hσ hl, g2 lam σ hσ hl, g3 lam σ hσ hl]) hBd
  have hzero : ∀ z, g z = 0 := fun z =>
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x : ℝ => hconst z (x : ℂ)) t1
  -- so `K(1) = 0`
  have hK : Kf m 1 = 0 := by
    have h : Tendsto (fun σ : ℝ => pw σ * g (pw σ)) atTop (𝓝 0) := by
      simp only [hzero, mul_zero]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hpg h
    rw [zero_sub, neg_eq_zero] at this
    exact_mod_cast this
  have hm0 : m = 0 := hsm m hmean hK
  funext z
  have h := hzero z
  have hG : GG m z = 0 := by simp [GG, hm0, Kf_zero]
  simp only [hg, hG, sub_zero] at h
  exact sub_eq_zero.1 h

end AIM397.S9
