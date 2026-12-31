import NEUMANN.Arc
import NEUMANN.System
/-! The circular sector of radius 1 and angle `32/27`, in polar coordinates. -/
open MeasureTheory Set
open scoped Real ENNReal
namespace Neumann

/-- Half of the opening angle. -/
noncomputable def hh : ℝ := 16/27
/-- The open circular sector `{r e^{iθ} : 0 < r < 1, |θ| < 16/27}`. -/
def S : Set ℂ := {z | ∃ r θ : ℝ, 0 < r ∧ r < 1 ∧ |θ| < 16/27 ∧ z = r * Complex.exp (θ * Complex.I)}

lemma hh_pos : 0 < hh := by norm_num [hh]
lemma hh_lt : hh < 1 := by norm_num [hh]

/-- Polar coordinates. -/
noncomputable def E (r t : ℝ) : ℂ := r * cis t
lemma E_cont : Continuous fun p : ℝ × ℝ => E p.1 p.2 :=
  (Complex.continuous_ofReal.comp continuous_fst).mul (cis_cont.comp continuous_snd)
lemma E_eq (r t : ℝ) : E r t = ⟨r * Real.cos t, r * Real.sin t⟩ := by
  rw [E, cis_eq]; apply Complex.ext <;> simp
lemma E_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖E r t‖ = r := by
  rw [E, norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The two linear functionals cutting out the cone. -/
noncomputable def lin (s : ℝ) (z : ℂ) : ℝ := z.re * Real.sin hh + s * (z.im * Real.cos hh)
lemma lin_cont (s : ℝ) : Continuous (lin s) :=
  (Complex.continuous_re.mul continuous_const).add (continuous_const.mul (Complex.continuous_im.mul continuous_const))
lemma lin_E (r t : ℝ) : lin 1 (E r t) = r * Real.sin (hh + t) ∧ lin (-1) (E r t) = r * Real.sin (hh - t) := by
  rw [E_eq, lin, lin, Real.sin_add, Real.sin_sub]; constructor <;> simp only <;> ring
lemma lin_comb (s a b : ℝ) (z w : ℂ) : lin s (a • z + b • w) = a * lin s z + b * lin s w := by
  simp [lin]; ring

lemma polar (z : ℂ) : z = E ‖z‖ z.arg := by
  rw [E, cis]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

lemma S_iff (z : ℂ) : z ∈ S ↔ ‖z‖ < 1 ∧ 0 < lin 1 z ∧ 0 < lin (-1) z := by
  have hp := hh_pos
  have h1 := hh_lt
  have hpi := Real.pi_gt_three
  constructor
  · rintro ⟨r, t, h0, hr, ht, rfl⟩
    have e : (r:ℂ) * Complex.exp (t * Complex.I) = E r t := rfl
    rw [e, E_norm h0.le, (lin_E r t).1, (lin_E r t).2]
    have ht' : |t| < hh := ht
    rw [abs_lt] at ht'
    exact ⟨hr, mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  · rintro ⟨hr, l1, l2⟩
    have hz : z ≠ 0 := by rintro rfl; simp [lin] at l1
    have h0 := norm_pos_iff.2 hz
    have a1 := Complex.neg_pi_lt_arg z
    have a2 := Complex.arg_le_pi z
    refine ⟨‖z‖, z.arg, h0, hr, ?_, polar z⟩
    rw [polar z, (lin_E _ _).1] at l1
    rw [polar z, (lin_E _ _).2] at l2
    have s1 := (mul_pos_iff_of_pos_left h0).1 l1
    have s2 := (mul_pos_iff_of_pos_left h0).1 l2
    change |z.arg| < hh
    rw [abs_lt]; constructor
    · by_contra h; push Not at h
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(hh + z.arg)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    · by_contra h; push Not at h
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(hh - z.arg)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith

lemma S_open : IsOpen S := by
  have : S = {z | ‖z‖ < 1} ∩ ({z | 0 < lin 1 z} ∩ {z | 0 < lin (-1) z}) := by ext z; exact S_iff z
  rw [this]
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (lin_cont _)).inter (isOpen_lt continuous_const (lin_cont _)))
lemma S_convex : Convex ℝ S := by
  intro z hz w hw a b ha hb hab
  rw [S_iff] at *
  have p : ∀ x y : ℝ, 0 < x → 0 < y → 0 < a * x + b * y := by
    intro x y hx hy
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa using hy
    · have := mul_pos ha hx; have := mul_nonneg hb hy.le; linarith
  refine ⟨?_, by rw [lin_comb]; exact p _ _ hz.2.1 hw.2.1, by rw [lin_comb]; exact p _ _ hz.2.2 hw.2.2⟩
  have := convex_ball (0:ℂ) 1 (mem_ball_zero_iff.2 hz.1) (mem_ball_zero_iff.2 hw.1) ha hb hab
  exact mem_ball_zero_iff.1 this
lemma S_bdd : Bornology.IsBounded S :=
  Metric.isBounded_ball.subset fun z hz => mem_ball_zero_iff.2 ((S_iff z).1 hz).1
lemma S_ne : (E (1/2) 0) ∈ S := ⟨1/2, 0, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Integrals over the sector in polar coordinates. -/
lemma S_int {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in S, f z = ∫ r in (0:ℝ)..1, r * ∫ t in (-hh)..hh, f (E r t) := by
  have hp := hh_pos
  have h1 := hh_lt
  have hpi := Real.pi_gt_three
  rw [← integral_indicator S_open.measurableSet, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have cF : Continuous fun p : ℝ × ℝ => p.1 * f (E p.1 p.2) := continuous_fst.mul (hf.comp E_cont)
  have e1 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, p.1 • S.indicator f (Complex.polarCoord.symm p) =
      ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-hh) hh, p.1 * f (E p.1 p.2) := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, t⟩
    have hs : Complex.polarCoord.symm (r, t) = E r t := by
      rw [Complex.polarCoord_symm_apply, E, cis, Complex.exp_mul_I]; push_cast; ring
    have key : 0 < r → t ∈ Ioo (-π) π → (E r t ∈ S ↔ r < 1 ∧ t ∈ Ioo (-hh) hh) := by
      intro h0 ht
      constructor
      · rintro hz
        obtain ⟨r', t', a, b, c, e⟩ := hz
        have c' := abs_lt.1 c
        have e' : E r t = E r' t' := e
        have hr : r = r' := by rw [← E_norm h0.le t, e', E_norm a.le]
        subst hr
        have g1 := Complex.arg_mul_cos_add_sin_mul_I h0 (θ := t) ⟨ht.1, ht.2.le⟩
        have g2 := Complex.arg_mul_cos_add_sin_mul_I h0 (θ := t') ⟨by linarith [c'.1], by linarith [c'.2]⟩
        have : t = t' := by
          rw [← g1, ← g2, ← Complex.exp_mul_I, ← Complex.exp_mul_I]; exact congrArg _ e'
        subst this
        exact ⟨b, c'⟩
      · rintro ⟨a, b⟩; exact ⟨r, t, h0, a, abs_lt.2 b, rfl⟩
    by_cases h0 : 0 < r
    · by_cases ht : t ∈ Ioo (-π) π
      · by_cases hh' : r < 1 ∧ t ∈ Ioo (-hh) hh
        · rw [indicator_of_mem (show (r,t) ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π from ⟨h0, ht⟩),
            indicator_of_mem (show (r,t) ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (-hh) hh from ⟨⟨h0, hh'.1⟩, hh'.2⟩)]
          simp only [hs]
          rw [indicator_of_mem ((key h0 ht).2 hh'), smul_eq_mul]
        · rw [indicator_of_mem (show (r,t) ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π from ⟨h0, ht⟩),
            indicator_of_notMem (fun h : (r,t) ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (-hh) hh => hh' ⟨h.1.2, h.2⟩)]
          simp only [hs]
          rw [indicator_of_notMem (fun h => hh' ((key h0 ht).1 h)), smul_zero]
      · rw [indicator_of_notMem (fun h => ht h.2), indicator_of_notMem fun h => ht
          ⟨by linarith [h.2.1], by linarith [h.2.2]⟩]
    · rw [indicator_of_notMem (fun h => h0 h.1), indicator_of_notMem (fun h => h0 h.1.1)]
  rw [e1, Measure.volume_eq_prod, setIntegral_prod _ ((cF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-! The boundary. -/
lemma side_iso (t : ℝ) : Isometry fun r : ℝ => E r t := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, E, E, ← sub_mul, norm_mul, cis_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    ← dist_eq_norm]

lemma mem_closure_S (z : ℂ) : z ∈ closure S ↔ ‖z‖ ≤ 1 ∧ 0 ≤ lin 1 z ∧ 0 ≤ lin (-1) z := by
  constructor
  · intro hz
    have hc : IsClosed ({z | ‖z‖ ≤ 1} ∩ ({z | 0 ≤ lin 1 z} ∩ {z | 0 ≤ lin (-1) z})) :=
      (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (lin_cont _)).inter (isClosed_le continuous_const (lin_cont _)))
    exact closure_minimal (fun w hw => by
      have := (S_iff w).1 hw; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩) hc hz
  · rintro ⟨h1, h2, h3⟩
    have hp := (S_iff _).1 S_ne
    set p := E (1/2) 0
    have ht : Filter.Tendsto (fun t : ℝ => (1-t) • z + t • p) (nhdsWithin 0 (Ioi 0)) (nhds z) := by
      have : Continuous fun t : ℝ => (1-t) • z + t • p := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine mem_closure_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_)
    refine (S_iff _).2 ⟨?_, ?_, ?_⟩
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (by linarith [ht.2])]
      nlinarith [ht.1, ht.2, hp.1, norm_nonneg z]
    · rw [lin_comb]; have := mul_pos ht.1 hp.2.1; have := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) h2; linarith
    · rw [lin_comb]; have := mul_pos ht.1 hp.2.2; have := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) h3; linarith

lemma frontier_S : frontier S = cis '' Icc (-hh) hh ∪
    ((fun r => E r hh) '' Icc 0 1 ∪ (fun r => E r (-hh)) '' Icc 0 1) := by
  have hp := hh_pos
  have h1 := hh_lt
  have hpi := Real.pi_gt_three
  ext z
  rw [S_open.frontier_eq, mem_sdiff, mem_closure_S, S_iff]
  constructor
  · rintro ⟨⟨n, l1, l2⟩, hn⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact .inr (.inl ⟨0, by simp, by simp [E]⟩)
    have h0 := norm_pos_iff.2 hz
    have a1 := Complex.neg_pi_lt_arg z
    have a2 := Complex.arg_le_pi z
    have ez := polar z
    rw [ez, (lin_E _ _).1] at l1
    rw [ez, (lin_E _ _).2] at l2
    have s1 := (mul_nonneg_iff_of_pos_left h0).1 l1
    have s2 := (mul_nonneg_iff_of_pos_left h0).1 l2
    have b1 : -hh ≤ z.arg := by
      by_contra h; push Not at h
      have := Real.sin_pos_of_pos_of_lt_pi (x := -(hh + z.arg)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have b2 : z.arg ≤ hh := by
      by_contra h; push Not at h
      rcases a2.eq_or_lt with ha | ha
      · have := Real.sin_pos_of_pos_of_lt_pi (x := -(hh - z.arg)) (by linarith) (by linarith)
        rw [Real.sin_neg] at this; linarith
      · have := Real.sin_pos_of_pos_of_lt_pi (x := -(hh - z.arg)) (by linarith) (by linarith)
        rw [Real.sin_neg] at this; linarith
    rcases n.eq_or_lt with n | n
    · left; refine ⟨z.arg, ⟨b1, b2⟩, ?_⟩
      conv_rhs => rw [ez, n, E]
      simp
    · right
      rcases b1.eq_or_lt with b1 | b1
      · right; exact ⟨‖z‖, ⟨h0.le, n.le⟩, by simp only; rw [b1]; exact ez.symm⟩
      rcases b2.eq_or_lt with b2 | b2
      · left; exact ⟨‖z‖, ⟨h0.le, n.le⟩, by simp only; rw [← b2]; exact ez.symm⟩
      exact absurd ((S_iff z).1 ⟨‖z‖, z.arg, h0, n, abs_lt.2 ⟨b1, b2⟩, ez⟩) hn
  · have sn : ∀ x, 0 ≤ x → x ≤ 2*hh → 0 ≤ Real.sin x := fun x a b =>
      Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith)
    rintro (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · have e : cis t = E 1 t := by simp [E]
      rw [e, E_norm zero_le_one, (lin_E _ _).1, (lin_E _ _).2, one_mul, one_mul]
      exact ⟨⟨le_rfl, sn _ (by linarith [ht.1]) (by linarith [ht.2]), sn _ (by linarith [ht.2]) (by linarith [ht.1])⟩,
        fun h => lt_irrefl _ h.1⟩
    · simp only
      rw [E_norm hr.1, (lin_E _ _).1, (lin_E _ _).2, sub_self, Real.sin_zero, mul_zero]
      exact ⟨⟨hr.2, mul_nonneg hr.1 (sn _ (by linarith) (by linarith)), le_rfl⟩, fun h => lt_irrefl _ h.2.2⟩
    · simp only
      rw [E_norm hr.1, (lin_E _ _).1, (lin_E _ _).2, add_neg_cancel, Real.sin_zero, mul_zero]
      exact ⟨⟨hr.2, le_rfl, mul_nonneg hr.1 (sn _ (by linarith) (by linarith))⟩, fun h => lt_irrefl _ h.2.1⟩

lemma bdry_S {f : ℂ → ℝ} (hf : Continuous f) : bdry S f = (∫ t in (-hh)..hh, f (cis t)) +
    ((∫ r in (0:ℝ)..1, f (E r hh)) + ∫ r in (0:ℝ)..1, f (E r (-hh))) := by
  have hp := hh_pos
  have h1 := hh_lt
  have hpi := Real.pi_gt_three
  obtain ⟨a1, b1, c1⟩ := arc hh_lt.le hh_pos.le hf
  obtain ⟨a2, b2, c2⟩ := seg _ (side_iso hh) zero_le_one hf
  obtain ⟨a3, b3, c3⟩ := seg _ (side_iso (-hh)) zero_le_one hf
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have hs : 0 < Real.sin hh := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  rw [bdry, frontier_S, setIntegral_union₀ _ (c2.union c3).nullMeasurableSet b1 (b2.union b3),
    setIntegral_union₀ _ c3.nullMeasurableSet b2 b3, a1, a2, a3]
  · refine measure_mono_null ?_ ((finite_singleton (0:ℂ)).measure_zero (μH[1]))
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    simp only [E_eq, Complex.mk.injEq, Real.sin_neg] at h
    have hx0 : x = 0 := by nlinarith [mul_nonneg hx.1 hs.le, mul_nonneg hy.1 hs.le, h.2]
    simp [hx0, E]
  · refine measure_mono_null ?_ ((toFinite ({cis hh, cis (-hh)} : Set ℂ)).measure_zero (μH[1]))
    rintro _ ⟨⟨t, ht, rfl⟩, ⟨r, hr, h⟩ | ⟨r, hr, h⟩⟩
    · have hr1 := congrArg norm h
      simp only [E_norm hr.1, cis_norm] at hr1
      subst hr1; left; rw [← h]; simp [E]
    · have hr1 := congrArg norm h
      simp only [E_norm hr.1, cis_norm] at hr1
      subst hr1; right; rw [mem_singleton_iff, ← h]; simp [E]

lemma perim_S : perimeter S = 86/27 := by
  have h := bdry_S (f := fun _ => 1) continuous_const
  simp only [bdry, setIntegral_const, Measure.real, smul_eq_mul, mul_one, intervalIntegral.integral_const] at h
  rw [perimeter, h]; norm_num [hh]

lemma area_S : area S = 16/27 := by
  have h := S_int (f := fun _ => 1) continuous_const
  simp only [setIntegral_const, Measure.real, smul_eq_mul, mul_one, intervalIntegral.integral_const] at h
  rw [area, h, intervalIntegral.integral_mul_const, integral_id]; norm_num [hh]

lemma conj_E (r t : ℝ) : Complex.conjLIE (E r t) = E r (-t) := by
  rw [E_eq, E_eq]; apply Complex.ext <;> simp

/-- The sector is symmetric in the real axis. -/
lemma symm_S : Symm S Complex.conjLIE where
  isOpen := S_open
  bdd := S_bdd
  nonempty := ⟨_, S_ne⟩
  perim := by rw [perim_S]; norm_num
  invol z := by simp
  inv := by
    have k : ∀ z, z ∈ S → Complex.conjLIE z ∈ S := by
      rintro _ ⟨r, t, a, b, c, rfl⟩
      exact ⟨r, -t, a, b, by rwa [abs_neg], conj_E r t⟩
    intro z; exact ⟨fun h => by simpa using k _ h, k z⟩

end Neumann
