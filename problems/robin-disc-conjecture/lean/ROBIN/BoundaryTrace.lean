import ROBIN.Sobolev
open MeasureTheory Set Metric Filter
open scoped Real ENNReal NNReal ContDiff Topology

/-! The trace inequality on every bounded open convex plane set: the `L²` norm of a `C¹` function on the
boundary (one-dimensional Hausdorff measure) is at most a constant times its `H¹` norm. The boundary is
parametrised by the angle about an interior point; that map is Lipschitz. -/
namespace RobinDisc

lemma eL2_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {f : X → F} {μ : Measure X}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

/-- One ray: the boundary value is controlled by the values inside, with the polar weight. -/
lemma ray {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (c e : ℂ) (he : ‖e‖ = 1) {r R ρ : ℝ} (r0 : 0 < r)
    (h1 : r ≤ ρ) (h2 : ρ ≤ R) :
    ENNReal.ofReal (r ^ 2) * ‖φ (c + ρ • e)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 + R) *
      ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal s *
        (‖φ (c + s • e)‖ₑ ^ 2 + ‖fderiv ℝ φ (c + s • e)‖ₑ ^ 2) := by
  have ρ0 : 0 < ρ := r0.trans_le h1
  have cφ := hφ.continuous
  have cd := hφ.continuous_fderiv one_ne_zero
  set P : ℝ → ℝ := fun s => φ (c + s • e)
  set Q : ℝ → ℝ := fun s => fderiv ℝ φ (c + s • e) e
  set N : ℝ → ℝ := fun s => ‖fderiv ℝ φ (c + s • e)‖
  have cP : Continuous P := by fun_prop
  have cQ : Continuous Q := by fun_prop
  have cN : Continuous N := by fun_prop
  have hd : ∀ s ∈ uIcc 0 ρ, HasDerivAt (fun s => s ^ 2 * P s ^ 2)
      (2 * s * P s ^ 2 + s ^ 2 * (2 * P s * Q s)) s := by
    intro s _
    have a1 : HasDerivAt (fun s : ℝ => c + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add c
    have a2 : HasDerivAt P (Q s) s :=
      ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s a1
    refine ((hasDerivAt_pow 2 s).mul (a2.pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; ring
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have mono : ∫ s in (0:ℝ)..ρ, (2 * s * P s ^ 2 + s ^ 2 * (2 * P s * Q s)) ≤
      ∫ s in (0:ℝ)..ρ, (2 + R) * (s * (P s ^ 2 + N s ^ 2)) := by
    refine intervalIntegral.integral_mono_on ρ0.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have q1 : |Q s| ≤ N s := by
      have := (fderiv ℝ φ (c + s • e)).le_opNorm e
      rwa [he, mul_one, Real.norm_eq_abs] at this
    have q2 : 2 * P s * Q s ≤ P s ^ 2 + N s ^ 2 := by
      nlinarith [sq_nonneg (P s - Q s), sq_abs (Q s), abs_nonneg (Q s)]
    have q3 : s ^ 2 * (2 * P s * Q s) ≤ s ^ 2 * (P s ^ 2 + N s ^ 2) := by gcongr
    have q4 : s ^ 2 * (P s ^ 2 + N s ^ 2) ≤ R * s * (P s ^ 2 + N s ^ 2) := by
      gcongr; nlinarith [hs.1, hs.2]
    nlinarith [mul_nonneg hs.1 (sq_nonneg (N s))]
  rw [ftc, intervalIntegral.integral_const_mul] at mono
  have key : r ^ 2 * P ρ ^ 2 ≤ (2 + R) * ∫ s in Ioo 0 ρ, s * (P s ^ 2 + N s ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ρ0.le]
    refine le_trans ?_ mono
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]
    gcongr
  have en : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    intro x
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg x), Real.enorm_eq_ofReal_abs]
  have en2 : ∀ s, ‖fderiv ℝ φ (c + s • e)‖ₑ ^ 2 = ENNReal.ofReal (N s ^ 2) := by
    intro s; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : IntegrableOn (fun s => s * (P s ^ 2 + N s ^ 2)) (Ioo 0 ρ) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have fin := ENNReal.ofReal_le_ofReal key
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by linarith),
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => by
        have := hs.1.le; positivity))] at fin
  rw [en]
  refine fin.trans (le_of_eq ?_)
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [en, en2, ENNReal.ofReal_mul hs.1.le, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

lemma trace_ineq {Ω : Set ℂ} (hΩ : Dom Ω) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
    eLpNorm φ 2 (μH[1].restrict (frontier Ω)) ≤
      C * (eLpNorm φ 2 (volume.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω)) := by
  obtain ⟨c, hc⟩ := hΩ.nonempty
  set V : Set ℂ := (Homeomorph.addLeft c) ⁻¹' Ω with hV
  have memV : ∀ z, z ∈ V ↔ c + z ∈ Ω := fun z => Iff.rfl
  have Vo : IsOpen V := hΩ.isOpen.preimage (Homeomorph.addLeft c).continuous
  have Vc : Convex ℝ V := hΩ.convex.translate_preimage_right c
  have V0 : (0:ℂ) ∈ V := by rw [memV]; simpa using hc
  have V0' : V ∈ 𝓝 (0:ℂ) := Vo.mem_nhds V0
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Vo 0 V0
  obtain ⟨R, R0, hR⟩ : ∃ R > 0, V ⊆ closedBall 0 R := by
    obtain ⟨R, R0, h⟩ := hΩ.bounded.subset_closedBall_lt 0 c
    refine ⟨R, R0, fun z hz => ?_⟩
    have := h ((memV z).1 hz)
    simpa [dist_eq_norm] using this
  set p := gauge V with hp
  obtain ⟨r', r'c⟩ : ∃ r' : ℝ≥0, (r' : ℝ) = r := ⟨⟨r, r0.le⟩, rfl⟩
  have Vl : LipschitzWith r'⁻¹ p :=
    Vc.lipschitzWith_gauge (NNReal.coe_pos.1 (by rw [r'c]; exact r0)) (by rw [r'c]; exact hr)
  have pl : ∀ x y, |p x - p y| ≤ ‖x - y‖ / r := by
    intro x y
    have := Vl.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_inv, r'c, ← div_eq_inv_mul] at this
  have plow : ∀ x, ‖x‖ / R ≤ p x := fun x =>
    le_gauge_of_subset_closedBall (absorbent_nhds_zero V0') R0.le hR
  set e : ℝ → ℂ := circleMap 0 1 with he
  have en : ∀ θ, ‖e θ‖ = 1 := fun θ => by simp [he]
  have el : ∀ θ θ', ‖e θ - e θ'‖ ≤ |θ - θ'| := by
    intro θ θ'
    have := (lipschitzWith_circleMap 0 1).dist_le_mul θ θ'
    simpa [dist_eq_norm, he] using this
  have ec : Continuous e := continuous_circleMap 0 1
  have pc : Continuous p := Vl.continuous
  have p1 : ∀ θ, 1 / R ≤ p (e θ) := fun θ => by simpa [en] using plow (e θ)
  have p2 : ∀ θ, p (e θ) ≤ 1 / r := fun θ => by
    have := pl (e θ) 0
    rw [hp, gauge_zero, sub_zero, sub_zero, en, ← hp] at this
    exact (le_abs_self _).trans this
  have p0 : ∀ θ, 0 < p (e θ) := fun θ => (by positivity : 0 < 1 / R).trans_le (p1 θ)
  set ρ : ℝ → ℝ := fun θ => (p (e θ))⁻¹ with hρ
  have ρ1 : ∀ θ, r ≤ ρ θ := fun θ => by
    have := inv_anti₀ (p0 θ) (p2 θ); simpa using this
  have ρ2 : ∀ θ, ρ θ ≤ R := fun θ => by
    have := inv_anti₀ (by positivity) (p1 θ); simpa using this
  have ρc : Continuous ρ := (pc.comp ec).inv₀ fun θ => (p0 θ).ne'
  set γ : ℝ → ℂ := fun θ => c + ρ θ • e θ with hγ
  have γc : Continuous γ := by fun_prop
  -- `γ` is Lipschitz
  set K : ℝ≥0 := ⟨R ^ 2 / r + R, by positivity⟩ with hK
  have γl : LipschitzWith K γ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have d1 : |ρ a - ρ b| ≤ R ^ 2 / r * |a - b| := by
      have e1 : ρ a - ρ b = ρ a * ρ b * (p (e b) - p (e a)) := by
        simp only [hρ]; field_simp [(p0 a).ne', (p0 b).ne']
      have a0 := r0.le.trans (ρ1 a)
      have b0 := r0.le.trans (ρ1 b)
      rw [e1, abs_mul, abs_of_nonneg (mul_nonneg a0 b0)]
      calc ρ a * ρ b * |p (e b) - p (e a)| ≤ R * R * (|a - b| / r) := by
            have := (pl (e b) (e a)).trans (div_le_div_of_nonneg_right (el b a) r0.le)
            rw [abs_sub_comm b a] at this
            gcongr
            · exact ρ2 a
            · exact ρ2 b
        _ = _ := by ring
    have e2 : γ a - γ b = (ρ a - ρ b) • e a + ρ b • (e a - e b) := by
      simp only [hγ]; module
    rw [dist_eq_norm, Real.dist_eq, e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, en, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (r0.le.trans (ρ1 b))]
    calc |ρ a - ρ b| + ρ b * ‖e a - e b‖ ≤ R ^ 2 / r * |a - b| + R * |a - b| := by
          gcongr
          · exact ρ2 b
          · exact el a b
      _ = (R ^ 2 / r + R) * |a - b| := by ring
  -- `γ` covers the boundary
  have cover : ∀ z ∈ frontier Ω, ∃ θ ∈ Ioc (-π) π, γ θ = z := by
    intro z hz
    have hw : z - c ∈ frontier V := by
      rw [hV, ← Homeomorph.preimage_frontier]
      simpa using hz
    have hw1 : p (z - c) = 1 := (gauge_eq_one_iff_mem_frontier Vc V0').2 hw
    have hw0 : z - c ≠ 0 := by
      intro h; rw [h, hp, gauge_zero] at hw1; exact zero_ne_one hw1
    have hn : 0 < ‖z - c‖ := norm_pos_iff.2 hw0
    refine ⟨Complex.arg (z - c), Complex.arg_mem_Ioc _, ?_⟩
    have h1 : ‖z - c‖ • e (Complex.arg (z - c)) = z - c := by
      simp only [he, circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
      exact Complex.norm_mul_exp_arg_mul_I _
    have h2 : ρ (Complex.arg (z - c)) = ‖z - c‖ := by
      have := gauge_smul_of_nonneg (s := V) hn.le (e (Complex.arg (z - c)))
      rw [h1, ← hp, hw1, smul_eq_mul] at this
      simp only [hρ]
      exact inv_eq_of_mul_eq_one_left this.symm
    simp only [hγ]
    rw [h2, h1]; ring
  -- comparison of measures
  have meas : μH[1].restrict (frontier Ω) ≤
      (K : ℝ≥0∞) • (volume.restrict (Ioo (-π) π)).map γ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.smul_apply, Measure.map_apply γc.measurable hB,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply (γc.measurable hB)]
    have sub : B ∩ frontier Ω ⊆ γ '' (γ ⁻¹' B ∩ Ioc (-π) π) := by
      rintro z ⟨h1, h2⟩
      obtain ⟨θ, hθ, rfl⟩ := cover z h2
      exact ⟨θ, ⟨h1, hθ⟩, rfl⟩
    refine (measure_mono sub).trans ((γl.hausdorffMeasure_image_le zero_le_one _).trans ?_)
    rw [hausdorffMeasure_real, ENNReal.rpow_one, smul_eq_mul]
  have rr : ENNReal.ofReal (r ^ 2) ≠ 0 := by simp [r0.ne']
  set D : ℝ≥0∞ := K * ((ENNReal.ofReal (r ^ 2))⁻¹ * ENNReal.ofReal (2 + R)) with hD
  have Dt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 rr) ENNReal.ofReal_ne_top)
  refine ⟨1 + D, by simp [Dt], fun φ hφ => ?_⟩
  have cφ := hφ.continuous
  have cd := hφ.continuous_fderiv one_ne_zero
  set H : ℂ → ℝ≥0∞ := fun z => ‖φ z‖ₑ ^ 2 + ‖fderiv ℝ φ z‖ₑ ^ 2 with hH
  have mH : Measurable H := by
    exact (cφ.enorm.measurable.pow_const 2).add (cd.enorm.measurable.pow_const 2)
  -- polar coordinates
  have polar : ∫⁻ θ in Ioo (-π) π, ∫⁻ s in Ioo 0 (ρ θ), ENNReal.ofReal s * H (c + s • e θ) ≤
      ∫⁻ z in Ω, H z := by
    have mΩ := hΩ.isOpen.measurableSet
    have t1 : ∫⁻ z in Ω, H z = ∫⁻ z, Ω.indicator H (c + z) := by
      rw [← lintegral_indicator mΩ]; exact (lintegral_add_left_eq_self _ c).symm
    have hs : ∀ q : ℝ × ℝ, Complex.polarCoord.symm q = q.1 • e q.2 := by
      rintro ⟨s, t⟩
      rw [Complex.polarCoord_symm_apply, he, circleMap, Complex.real_smul, Complex.exp_mul_I]
      push_cast; ring
    have mm : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal q.1 * Ω.indicator H (c + q.1 • e q.2) := by
      have : Measurable fun q : ℝ × ℝ => c + q.1 • e q.2 := by
        have : Continuous fun q : ℝ × ℝ => c + q.1 • e q.2 := by fun_prop
        exact this.measurable
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul ((mH.indicator mΩ).comp this)
    rw [t1, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
    simp_rw [hs, smul_eq_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ mm.aemeasurable]
    refine lintegral_mono fun θ => ?_
    calc ∫⁻ s in Ioo 0 (ρ θ), ENNReal.ofReal s * H (c + s • e θ)
        = ∫⁻ s in Ioo 0 (ρ θ), ENNReal.ofReal s * Ω.indicator H (c + s • e θ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          have : c + s • e θ ∈ Ω := by
            rw [← memV]
            refine (gauge_lt_one_iff_mem_interior Vc V0').1 ?_ |> interior_subset
            rw [gauge_smul_of_nonneg hs.1.le, smul_eq_mul]
            calc s * p (e θ) < ρ θ * p (e θ) := mul_lt_mul_of_pos_right hs.2 (p0 θ)
              _ = 1 := inv_mul_cancel₀ (p0 θ).ne'
          simp only [indicator_of_mem this]
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  have main : ∫⁻ z in frontier Ω, ‖φ z‖ₑ ^ 2 ∂μH[1] ≤ D * ∫⁻ z in Ω, H z := by
    have mφ : Measurable fun z => ‖φ z‖ₑ ^ 2 := cφ.enorm.measurable.pow_const 2
    calc ∫⁻ z in frontier Ω, ‖φ z‖ₑ ^ 2 ∂μH[1]
        ≤ ∫⁻ z, ‖φ z‖ₑ ^ 2 ∂((K : ℝ≥0∞) • (volume.restrict (Ioo (-π) π)).map γ) :=
          lintegral_mono' meas le_rfl
      _ = K * ∫⁻ θ in Ioo (-π) π, ‖φ (γ θ)‖ₑ ^ 2 := by
          rw [lintegral_smul_measure, lintegral_map mφ γc.measurable, smul_eq_mul]
      _ ≤ K * ∫⁻ θ in Ioo (-π) π, ((ENNReal.ofReal (r ^ 2))⁻¹ * ENNReal.ofReal (2 + R)) *
            ∫⁻ s in Ioo 0 (ρ θ), ENNReal.ofReal s * H (c + s • e θ) := by
          gcongr with θ
          have := ray hφ c (e θ) (en θ) r0 (ρ1 θ) (ρ2 θ)
          rw [mul_assoc]
          calc ‖φ (γ θ)‖ₑ ^ 2 = (ENNReal.ofReal (r ^ 2))⁻¹ *
                (ENNReal.ofReal (r ^ 2) * ‖φ (γ θ)‖ₑ ^ 2) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel rr ENNReal.ofReal_ne_top, one_mul]
            _ ≤ _ := by gcongr
      _ = D * ∫⁻ θ in Ioo (-π) π, ∫⁻ s in Ioo 0 (ρ θ), ENNReal.ofReal s * H (c + s • e θ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 rr)
            ENNReal.ofReal_ne_top), hD]
          simp only [mul_assoc]
      _ ≤ _ := by gcongr
  rw [hH, lintegral_add_left (cφ.enorm.measurable.pow_const 2), ← eL2_sq cφ.aestronglyMeasurable,
    ← eL2_sq cφ.aestronglyMeasurable, ← eL2_sq cd.aestronglyMeasurable] at main
  set a := eLpNorm φ 2 (volume.restrict Ω)
  set b := eLpNorm (fderiv ℝ φ) 2 (volume.restrict Ω)
  have fin : eLpNorm φ 2 (μH[1].restrict (frontier Ω)) ^ 2 ≤ ((1 + D) * (a + b)) ^ 2 := by
    refine main.trans ?_
    calc D * (a ^ 2 + b ^ 2) ≤ (1 + D) ^ 2 * (a + b) ^ 2 := by
          gcongr
          · calc D ≤ 1 + 2 * D + D ^ 2 := by
                  rw [add_right_comm, two_mul, ← add_assoc]; exact le_add_self
              _ = _ := by ring
          · calc a ^ 2 + b ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b := le_self_add
              _ = _ := by ring
      _ = _ := by ring
  by_contra hcon
  exact absurd fin (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hcon)))

end RobinDisc
