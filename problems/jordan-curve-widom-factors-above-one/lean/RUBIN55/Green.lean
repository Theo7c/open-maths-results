import Mathlib

/-! Green's formula on a round annulus or disc, for a `C²` map `G : ℂ → ℂ`. -/

open Set Filter Topology MeasureTheory

namespace RUBIN55

/-- The area form `Im (conj a * b)`. -/
def om (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

lemma om_eq (a b : ℂ) : om a b = ((starRingEnd ℂ) a * b).im := by
  simp [om, Complex.mul_im]; ring

lemma continuous_om : Continuous (fun p : ℂ × ℂ => om p.1 p.2) := by
  unfold om; fun_prop

lemma det_eq_om (L : ℂ →L[ℝ] ℂ) : L.det = om (L 1) (L Complex.I) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, om]
  ring

/-- Area integral along the circle of radius `s`, for a real-differentiable `G`. -/
noncomputable def Q (G : ℂ → ℂ) (s : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, om (G (circleMap 0 s θ)) (deriv (fun t => G (circleMap 0 s t)) θ)

lemma hasFDerivAt_om {Γ : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 Γ p) (v : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun q => om (Γ q) (fderiv ℝ Γ q v)) L p ∧
      ∀ u, L u = om (fderiv ℝ Γ p u) (fderiv ℝ Γ p v)
        + om (Γ p) (fderiv ℝ (fderiv ℝ Γ) p u v) := by
  have h1 : HasFDerivAt Γ (fderiv ℝ Γ p) p := (h.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ Γ) (fderiv ℝ (fderiv ℝ Γ) p) p :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasFDerivAt (fun q => fderiv ℝ Γ q v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ Γ) p)) p :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp p h2
  have r1 := Complex.reCLM.hasFDerivAt.comp p h1
  have i1 := Complex.imCLM.hasFDerivAt.comp p h1
  have r3 := Complex.reCLM.hasFDerivAt.comp p h3
  have i3 := Complex.imCLM.hasFDerivAt.comp p h3
  refine ⟨_, (r1.mul i3).sub (i1.mul r3), fun u => ?_⟩
  simp [om]
  ring

lemma circleMap_contDiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  simp only [circleMap, zero_add]
  exact h1.mul (h2.mul contDiff_const).cexp

/-- The two partial derivatives of `circleMap`. -/
lemma circleMap_fderiv (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) p (1, 0) = Complex.exp (p.2 * Complex.I) ∧
    fderiv ℝ (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) p (0, 1) =
      p.1 * Complex.exp (p.2 * Complex.I) * Complex.I := by
  have hd := (circleMap_contDiff.differentiable (by norm_num) p).hasFDerivAt
  constructor
  · have l : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
    have h1 := hd.comp_hasDerivAt p.1 l
    have h2 : HasDerivAt (fun s : ℝ => circleMap 0 s p.2) (Complex.exp (p.2 * Complex.I)) p.1 := by
      simpa [circleMap] using (Complex.ofRealCLM.hasDerivAt (x := p.1)).mul_const
        (Complex.exp (p.2 * Complex.I))
    exact h1.unique h2
  · have l : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
    have h1 := hd.comp_hasDerivAt p.2 l
    have h2 := hasDerivAt_circleMap 0 p.1 p.2
    have := h1.unique h2
    rw [this]; simp [circleMap]

lemma om_polar (L : ℂ →L[ℝ] ℂ) (s t : ℝ) :
    om (L (Complex.exp (t * Complex.I))) (L (s * Complex.exp (t * Complex.I) * Complex.I))
      = s * L.det := by
  have hL : ∀ x y : ℝ, L (x + y * Complex.I) = x * L 1 + y * L Complex.I := by
    intro x y
    have e : (x + y * Complex.I : ℂ) = x • (1 : ℂ) + y • Complex.I := by simp
    rw [e, map_add, map_smul, map_smul]; simp
  have e1 : Complex.exp (t * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; simp
  have e2 : (s * Complex.exp (t * Complex.I) * Complex.I : ℂ)
      = ((-(s * Real.sin t) : ℝ) : ℂ) + ((s * Real.cos t : ℝ) : ℂ) * Complex.I := by
    rw [e1]; push_cast; linear_combination (s * Complex.sin t : ℂ) * Complex.I_sq
  rw [e2, e1, hL, hL, det_eq_om]
  simp only [om, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (s * ((L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re)) *
    Real.sin_sq_add_cos_sq t

theorem strip (Γ : ℝ × ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → ContDiffAt ℝ 2 Γ p)
    (hper : ∀ p : ℝ × ℝ, Γ (p + (0, 2 * Real.pi)) = Γ p) :
    (∫ p in Icc (a, -Real.pi) (b, Real.pi), 2 * om (fderiv ℝ Γ p (1, 0)) (fderiv ℝ Γ p (0, 1)))
      = (∫ t in (-Real.pi)..Real.pi, om (Γ (b, t)) (fderiv ℝ Γ (b, t) (0, 1)))
        - ∫ t in (-Real.pi)..Real.pi, om (Γ (a, t)) (fderiv ℝ Γ (a, t) (0, 1)) := by
  have hK : ∀ p ∈ Icc (a, -Real.pi) (b, Real.pi), ContDiffAt ℝ 2 Γ p :=
    fun p hp => h p ⟨hp.1.1, hp.2.1⟩
  have hD : ∀ v, ContinuousOn (fun p => fderiv ℝ Γ p v) (Icc (a, -Real.pi) (b, Real.pi)) :=
    fun v p hp => (((hK p hp).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hG : ContinuousOn Γ (Icc (a, -Real.pi) (b, Real.pi)) :=
    fun p hp => (hK p hp).continuousAt.continuousWithinAt
  classical
  have ex : ∀ v : ℝ × ℝ, ∃ L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ), ∀ p ∈ Icc (a, -Real.pi) (b, Real.pi),
      HasFDerivAt (fun q => om (Γ q) (fderiv ℝ Γ q v)) (L p) p ∧
      ∀ u, L p u = om (fderiv ℝ Γ p u) (fderiv ℝ Γ p v)
        + om (Γ p) (fderiv ℝ (fderiv ℝ Γ) p u v) := by
    intro v
    refine ⟨fun p => if hp : p ∈ Icc (a, -Real.pi) (b, Real.pi) then
      (hasFDerivAt_om (hK p hp) v).choose else 0, fun p hp => ?_⟩
    simp only [hp, dite_true]
    exact (hasFDerivAt_om (hK p hp) v).choose_spec
  obtain ⟨f', hf'⟩ := ex (0, 1)
  obtain ⟨g', hg'⟩ := ex (1, 0)
  have key : ∀ p ∈ Icc (a, -Real.pi) (b, Real.pi), f' p (1, 0) + (-g' p) (0, 1)
      = 2 * om (fderiv ℝ Γ p (1, 0)) (fderiv ℝ Γ p (0, 1)) := by
    intro p hp
    have sym := (hK p hp).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    rw [neg_apply, (hf' p hp).2, (hg' p hp).2, sym]
    simp only [om]; ring
  have hsub : Ioo a b ×ˢ Ioo (-Real.pi) Real.pi ⊆ Icc (a, -Real.pi) (b, Real.pi) :=
    fun x hx => ⟨⟨hx.1.1.le, hx.2.1.le⟩, ⟨hx.1.2.le, hx.2.2.le⟩⟩
  have hle : (a, -Real.pi) ≤ (b, Real.pi) := ⟨hab, by simpa using by linarith [Real.pi_pos]⟩
  have main := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun q => om (Γ q) (fderiv ℝ Γ q (0, 1))) (fun q => -om (Γ q) (fderiv ℝ Γ q (1, 0)))
    f' (fun p => -g' p) (a, -Real.pi) (b, Real.pi) hle
    (continuous_om.comp_continuousOn (hG.prodMk (hD _)))
    (continuous_om.comp_continuousOn (hG.prodMk (hD _))).neg
    (fun x hx => (hf' x (hsub hx)).1) (fun x hx => (hg' x (hsub hx)).1.neg)
    (by
      refine IntegrableOn.congr_fun ?_ (fun p hp => (key p hp).symm) measurableSet_Icc
      exact (continuousOn_const.mul
        (continuous_om.comp_continuousOn ((hD _).prodMk (hD _)))).integrableOn_compact isCompact_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc key] at main
  rw [main]
  have hp2 : ∀ x : ℝ, Γ (x, Real.pi) = Γ (x, -Real.pi) := by
    intro x
    rw [← hper (x, -Real.pi)]; congr 1; ext <;> simp; ring
  have hp3 : ∀ x : ℝ, fderiv ℝ Γ (x, Real.pi) = fderiv ℝ Γ (x, -Real.pi) := by
    intro x
    have e : (fun p => Γ (p + (0, 2 * Real.pi))) = Γ := funext hper
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := Γ) (x := (x, -Real.pi)) (0, 2 * Real.pi)
    rw [e] at this
    rw [this]; congr 1; ext <;> simp; ring
  simp only [hp2, hp3]
  ring

theorem green (G : ℂ → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hG : ∀ w : ℂ, a ≤ ‖w‖ → ‖w‖ ≤ b → ContDiffAt ℝ 2 G w) :
    Q G b - Q G a = 2 * ∫ w in {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}, (fderiv ℝ G w).det := by
  set Γ : ℝ × ℝ → ℂ := fun p => G (circleMap 0 p.1 p.2) with hΓ
  have hC : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → ContDiffAt ℝ 2 G (circleMap 0 p.1 p.2) := by
    intro p hp
    have : ‖circleMap 0 p.1 p.2‖ = p.1 := by
      rw [norm_circleMap_zero, abs_of_nonneg (ha.trans hp.1)]
    exact hG _ (by rw [this]; exact hp.1) (by rw [this]; exact hp.2)
  have h : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → ContDiffAt ℝ 2 Γ p :=
    fun p hp => (hC p hp).comp p circleMap_contDiff.contDiffAt
  have hf : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → ∀ v, fderiv ℝ Γ p v =
      fderiv ℝ G (circleMap 0 p.1 p.2) (fderiv ℝ (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) p v) := by
    intro p hp v
    have := ((hC p hp).differentiableAt (by norm_num)).hasFDerivAt.comp p
      (circleMap_contDiff.differentiable (by norm_num) p).hasFDerivAt
    have e := this.fderiv
    change fderiv ℝ Γ p = _ at e
    rw [e]; rfl
  have hs := strip Γ hab h (by
    intro p; simp only [hΓ, Prod.fst_add, Prod.snd_add, add_zero]
    rw [periodic_circleMap 0 p.1 p.2])
  have hQ : ∀ s ∈ Icc a b, (∫ t in (-Real.pi)..Real.pi, om (Γ (s, t)) (fderiv ℝ Γ (s, t) (0, 1)))
      = Q G s := by
    intro s hs
    refine intervalIntegral.integral_congr fun t _ => ?_
    have l : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id t)
    have := ((h (s, t) hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t l
    have e := this.deriv
    change deriv (fun t => G (circleMap 0 s t)) t = _ at e
    simp only [e]; rfl
  rw [hQ b ⟨hab, le_rfl⟩, hQ a ⟨le_rfl, hab⟩] at hs
  rw [← hs, integral_const_mul]
  congr 1
  have hm : MeasurableSet {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  rw [← integral_indicator hm, ← Complex.integral_comp_polarCoord_symm]
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    intro p; rw [Complex.polarCoord_symm_apply]; simp [circleMap, Complex.exp_mul_I]
  have hae : (Icc (a, -Real.pi) (b, Real.pi) : Set (ℝ × ℝ))
      =ᵐ[volume] Ioo a b ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [← Icc_prod_Icc, Measure.volume_eq_prod]
    exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
  rw [setIntegral_congr_set hae]
  have hsub : Ioo a b ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rintro p ⟨h1, h2⟩; exact ⟨lt_of_le_of_lt ha h1.1, h2⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub]
  · refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : p.1 ∈ Icc a b := Ioo_subset_Icc_self hp.1
    have h0 : 0 < p.1 := lt_of_le_of_lt ha hp.1.1
    have hmem : circleMap 0 p.1 p.2 ∈ {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
      simp only [mem_ofPred_eq, norm_circleMap_zero, abs_of_pos h0]; exact hp.1
    simp only [hsymm, indicator_of_mem hmem, smul_eq_mul]
    rw [hf p hp1, hf p hp1, (circleMap_fderiv p).1, (circleMap_fderiv p).2, om_polar]
  · rintro p ⟨hp, hn⟩
    have h0 : 0 < p.1 := hp.1
    have : circleMap 0 p.1 p.2 ∉ {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
      simp only [mem_ofPred_eq, norm_circleMap_zero, abs_of_pos h0]
      exact fun h => hn ⟨h, hp.2⟩
    simp only [hsymm, indicator_of_notMem this, smul_zero]

end RUBIN55

#print axioms RUBIN55.green
