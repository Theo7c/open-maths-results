import S56.Density

/-!
# The integrable majorant `ω` of Proposition 6.4
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b)

/-! ## A singular power on the simplex -/

section simplex

variable {N : ℕ}

/-- `x^{-δ}`, equal to `∞` at `x ≤ 0`. -/
noncomputable def sing (δ x : ℝ) : ENNReal := ENNReal.ofReal x ^ (-δ)

lemma measurable_sing (δ : ℝ) : Measurable (sing δ) := by unfold sing; fun_prop

lemma sing_pos_eq {δ x : ℝ} (hx : 0 < x) : sing δ x = ENNReal.ofReal (x ^ (-δ)) :=
  ENNReal.ofReal_rpow_of_pos hx

lemma pos_of_sing {δ x : ℝ} (h0 : 0 < δ) (h : sing δ x ≠ ⊤) : 0 < x := by
  by_contra hx
  exact h (by rw [sing, ENNReal.ofReal_of_nonpos (not_lt.1 hx), ENNReal.zero_rpow_of_neg (by linarith)])

lemma lintegral_sing {δ : ℝ} (h1 : δ < 1 / 2) :
    ∫⁻ x in Icc (0 : ℝ) 1, sing δ x ≤ 2 := by
  rw [setLIntegral_congr Ioo_ae_eq_Icc.symm]
  have hi : IntegrableOn (fun s : ℝ => s ^ (-δ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  calc _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-δ)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x hx => sing_pos_eq hx.1
    _ = ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, x ^ (-δ)) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx =>
            Real.rpow_nonneg hx.1.le _))).symm
    _ = ENNReal.ofReal (1 / (1 - δ)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]
        congr 1; ring
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
        rw [div_le_iff₀ (by linarith)]; linarith)
    _ = 2 := by simp

lemma lintegral_simplex_sing {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) {S : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ S) : ∫⁻ x, sing δ (x i) ∂simplex S ≤ 2 * S.card := by
  have hS : S.Nonempty := ⟨i, hi⟩
  let B : Set (Fin N → ℝ) := {x | ∑ j ∈ S, x j ≤ 1}
  have hB : MeasurableSet B := measurableSet_le (measurable_sum S) measurable_const
  let F : (Fin N → ℝ) → ENNReal := B.indicator fun x => sing δ (x i)
  have hF : Measurable F := ((measurable_sing δ).comp (measurable_pi_apply i)).indicator hB
  -- lower bound through polar coordinates
  have low : ENNReal.ofReal (1 / S.card) * ∫⁻ x, sing δ (x i) ∂simplex S ≤ ∫⁻ x, F x ∂cone S := by
    rw [lintegral_cone hS hF]
    calc _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (S.card - 1)) *
          ∫⁻ x, sing δ (x i) ∂simplex S := by
          rw [lintegral_mul_const _ (by fun_prop)]
          congr 1
          have hc : IntegrableOn (fun t : ℝ => t ^ (S.card - 1)) (Ioo 0 1) :=
            ((continuous_pow _).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hc
            ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx => pow_nonneg hx.1.le _)),
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_pow]
          have : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hS.card_pos
          have h2 : ((S.card - 1 : ℕ) : ℝ) + 1 = S.card := by exact_mod_cast this
          rw [h2, this]
          simp [hS.card_pos.ne']
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (S.card - 1)) *
          ∫⁻ x, F (fun i => t * x i) ∂simplex S := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          gcongr ENNReal.ofReal _ * ?_
          refine lintegral_mono_ae ((simplex_ae hS).mono fun x hx => ?_)
          have hx1 : (fun i => t * x i) ∈ B := by
            simp only [B, mem_ofPred_eq, ← Finset.mul_sum, hx.2.2, mul_one]; exact ht.2.le
          simp only [F, indicator_of_mem hx1, sing]
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
            (mul_le_of_le_one_left (hx.1 i) ht.2.le)) h0.le
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  -- upper bound by the unit box
  have up : ∫⁻ x, F x ∂cone S ≤ 2 := by
    let ν : Fin N → Measure ℝ := fun j =>
      (if j ∈ S then volume.restrict (Ici (0 : ℝ)) else Measure.dirac 0).restrict (Icc 0 1)
    have hν : ∀ j, ν j univ ≤ 1 := by
      intro j
      simp only [ν]
      split_ifs
      · rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Icc]
        refine (measure_mono inter_subset_left).trans ?_
        simp
      · rw [Measure.restrict_apply_univ]; exact prob_le_one
    have : ∀ j, IsFiniteMeasure (ν j) := fun j => ⟨(hν j).trans_lt ENNReal.one_lt_top⟩
    have sf : ∀ j, SigmaFinite (if j ∈ S then volume.restrict (Ici (0 : ℝ)) else
        Measure.dirac 0) := by intro j; split_ifs <;> infer_instance
    calc _ ≤ ∫⁻ x, (univ.pi fun _ : Fin N => Icc (0 : ℝ) 1).indicator (fun x => sing δ (x i)) x
          ∂cone S := by
          have hae : ∀ᵐ x ∂cone S, (∀ j, 0 ≤ x j) ∧ ∀ j, j ∉ S → x j = 0 := by
            rw [cone_eq]
            have : ∀ j, ∀ᵐ x ∂(Measure.pi fun i => if i ∈ S then volume.restrict (Ici (0 : ℝ))
                else Measure.dirac 0), 0 ≤ x j ∧ (j ∉ S → x j = 0) := by
              intro j
              refine (Measure.quasiMeasurePreserving_eval _ j).ae
                (p := fun t => 0 ≤ t ∧ (j ∉ S → t = 0)) ?_
              split_ifs with hj
              · exact (ae_restrict_mem measurableSet_Ici).mono fun t ht => ⟨ht, fun h => (h hj).elim⟩
              · rw [ae_dirac_iff (by measurability)]; simp
            filter_upwards [ae_all_iff.2 this] with x hx using
              ⟨fun j => (hx j).1, fun j => (hx j).2⟩
          refine lintegral_mono_ae (hae.mono fun x hx => ?_)
          by_cases hxB : x ∈ B
          · have : x ∈ univ.pi fun _ : Fin N => Icc (0 : ℝ) 1 := by
              intro j _
              refine ⟨hx.1 j, ?_⟩
              by_cases hj : j ∈ S
              · exact (Finset.single_le_sum (fun k _ => hx.1 k) hj).trans hxB
              · rw [hx.2 j hj]; exact zero_le_one
            simp only [F, indicator_of_mem hxB, indicator_of_mem this, le_refl]
          · simp only [F, indicator_of_notMem hxB, zero_le]
      _ = ∫⁻ x, sing δ (x i) ∂Measure.pi ν := by
          rw [lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc), cone_eq,
            Measure.restrict_pi_pi]
      _ = (∏ j ∈ Finset.univ.erase i, ν j univ) * ∫⁻ t, sing δ t ∂ν i := by
          have e : ∫⁻ x, sing δ (x i) ∂Measure.pi ν =
              ∫⁻ t, sing δ t ∂(Measure.pi ν).map (Function.eval i) :=
            (lintegral_map (measurable_sing δ) (measurable_pi_apply i)).symm
          rw [e, Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul]
      _ ≤ 1 * 2 := by
          gcongr
          · exact Finset.prod_le_one' fun j _ => hν j
          · simp only [ν, if_pos hi]
            rw [Measure.restrict_restrict measurableSet_Icc]
            exact (lintegral_mono_set inter_subset_left).trans (lintegral_sing h1)
      _ = 2 := one_mul _
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  calc _ = S.card * (ENNReal.ofReal (1 / S.card) * ∫⁻ x, sing δ (x i) ∂simplex S) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hk.le,
          mul_one_div_cancel hk.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ S.card * 2 := by gcongr; exact low.trans up
    _ = _ := mul_comm _ _

end simplex

/-! ## The factors in `r` -/

variable {n : ℕ} {S : Finset (Fin (n + 1))}

/-- `((1+r)/r)^δ` for a factor `a`, `(1+r)^δ` for the factor `b`. -/
noncomputable def ww (δ : ℝ) (i : Fin (n + 1)) (r : ℝ) : ℝ :=
  if i = Fin.last n then (1 + r) ^ δ else ((1 + r) / r) ^ δ

lemma measurable_ww (δ : ℝ) (i : Fin (n + 1)) : Measurable (ww δ i) := by
  unfold ww; split_ifs <;> fun_prop

lemma ww_one {δ : ℝ} (h0 : 0 < δ) (i : Fin (n + 1)) {r : ℝ} (hr : 0 < r) : 1 ≤ ww δ i r := by
  unfold ww; split_ifs
  · exact Real.one_le_rpow (by linarith) h0.le
  · exact Real.one_le_rpow (by rw [le_div_iff₀ hr]; linarith) h0.le

/-- The bound for each `r`-integral. -/
noncomputable def AA : ℝ := 1 + (∫ r in Ioi (0 : ℝ), a r) + ∫ r in Ioi (0 : ℝ), b r

lemma a_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ a r := by
  have := cutKer_nonneg (0 : Fin 2) hr
  rwa [cutKer, if_neg (by decide)] at this

lemma b_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ b r := by
  have := cutKer_nonneg (1 : Fin 2) hr
  rwa [cutKer, if_pos (by decide)] at this

lemma cut_ww_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (i : Fin (n + 1)) {r : ℝ} (hr : 0 < r) :
    cutKer i r / (1 + r) * ww δ i r ≤ a r + b r := by
  have ha := a_nonneg hr
  have hb := b_nonneg hr
  have h2 : (1 + r) ^ δ ≤ 1 + r := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + r) (by linarith : δ ≤ 1)
  by_cases hi : i = Fin.last n
  · have e : cutKer i = b := if_pos hi
    rw [ww, if_pos hi, e]
    calc _ = b r * ((1 + r) ^ δ / (1 + r)) := by ring
      _ ≤ b r * 1 := by gcongr; rw [div_le_one (by linarith)]; exact h2
      _ ≤ _ := by linarith
  · have e : cutKer i = a := if_neg hi
    rw [ww, if_neg hi, e, Real.div_rpow (by linarith) hr.le]
    have h3 : a r / (1 + r) * ((1 + r) ^ δ / r ^ δ) ≤ a r * r ^ (-δ) := by
      rw [Real.rpow_neg hr.le]
      calc _ = a r * (r ^ δ)⁻¹ * ((1 + r) ^ δ / (1 + r)) := by ring
        _ ≤ a r * (r ^ δ)⁻¹ * 1 := by gcongr; rw [div_le_one (by linarith)]; exact h2
        _ = _ := mul_one _
    refine h3.trans ?_
    rcases le_total 1 r with h4 | h4
    · have : r ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h4 (by linarith)
      nlinarith
    · have hd : 0 ≤ b r / r ^ (alpha - 2) := by positivity
      have e1 : a r * r ^ (-δ) = r ^ (alpha - δ) / d r := by
        rw [a, sub_eq_add_neg, Real.rpow_add hr]; ring
      have hdr : 0 ≤ d r := by
        by_contra hneg
        have : 0 < r ^ (alpha - 2) := by positivity
        exact absurd hb (not_le.2 (div_neg_of_pos_of_neg this (not_le.1 hneg)))
      have : a r * r ^ (-δ) ≤ b r := by
        rw [e1, b]
        gcongr ?_ / _
        exact Real.rpow_le_rpow_of_exponent_ge hr h4 (by linarith)
      linarith

lemma AA_one : 1 ≤ AA := by
  have h2 : 0 ≤ ∫ r in Ioi (0 : ℝ), a r := setIntegral_nonneg measurableSet_Ioi fun r hr => a_nonneg hr
  have h3 : 0 ≤ ∫ r in Ioi (0 : ℝ), b r := setIntegral_nonneg measurableSet_Ioi fun r hr => b_nonneg hr
  unfold AA; linarith

/-- `∫ ∏_{i∈S} w_i(r_i)` against the cut measure. -/
lemma Ker.lintegral_ww (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (S : Finset (Fin (n + 1))) :
    ∫⁻ r, ENNReal.ofReal (∏ i ∈ S, ww δ i (r i)) ∂cutMeasure S ≤ ENNReal.ofReal (AA ^ (n + 1)) := by
  have hA := AA_one
  have := sf_cut S
  let f : Fin (n + 1) → ℝ → ℝ := fun i r => if i ∈ S then ww δ i (max r 0) else 1
  have hw0 : ∀ (i : Fin (n + 1)) (r : ℝ), 0 ≤ ww δ i (max r 0) := by
    intro i r; unfold ww; split_ifs <;> positivity
  have hf0 : ∀ i r, 0 ≤ f i r := by
    intro i r; simp only [f]; split_ifs; exacts [hw0 i r, zero_le_one]
  have hfm : ∀ i, Measurable (f i) := by
    intro i; simp only [f]; split_ifs
    · exact (measurable_ww δ i).comp (by fun_prop)
    · exact measurable_const
  have hone : ∀ i, ∫⁻ r, ENNReal.ofReal (f i r) ∂(if i ∈ S then
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
        ENNReal.ofReal (cutKer i r / (1 + r)) else Measure.dirac 0) ≤ ENNReal.ofReal AA := by
    intro i
    by_cases hi : i ∈ S
    · simp only [f, hi, if_true]
      have hk : Measurable fun r => ENNReal.ofReal (cutKer i r / (1 + r)) :=
        ((measurable_cutKer i).div (by fun_prop)).ennreal_ofReal
      have hm : Measurable fun r => ENNReal.ofReal (ww δ i (max r 0)) :=
        ((measurable_ww δ i).comp (by fun_prop)).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul _ hk hm]
      calc _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (a r + b r) := by
            refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
            have hr : 0 < r := hr
            simp only [Pi.mul_apply]
            rw [max_eq_left hr.le, ← ENNReal.ofReal_mul
              (div_nonneg (cutKer_nonneg i hr) (by linarith))]
            exact ENNReal.ofReal_le_ofReal (cut_ww_le h0 h1 i hr)
        _ = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), (a r + b r)) :=
            (ofReal_integral_eq_lintegral_ofReal (h.ha.add h.hb)
              ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
                add_nonneg (a_nonneg hr) (b_nonneg hr)))).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add h.ha h.hb]; unfold AA; linarith
    · simp only [f, hi, if_false]
      simpa using hA
  have hi : ∀ i, Integrable (f i) (if i ∈ S then
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
        ENNReal.ofReal (cutKer i r / (1 + r)) else Measure.dirac 0) := by
    intro i
    refine ⟨(hfm i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (hf0 i))]
    exact (hone i).trans_lt ENNReal.ofReal_lt_top
  calc _ = ∫⁻ r, ENNReal.ofReal (∏ i, f i (r i)) ∂cutMeasure S := by
        refine lintegral_congr_ae ((h.cut_pos S).mono fun r hr => ?_)
        dsimp only
        rw [← Finset.prod_ite_mem_eq]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [f]
        split_ifs with hi
        · rw [max_eq_left (hr i hi).le]
        · rfl
    _ = ENNReal.ofReal (∫ r, ∏ i, f i (r i) ∂cutMeasure S) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_
          (.of_forall fun r => Finset.prod_nonneg fun i _ => hf0 i _)).symm
        exact Integrable.fintype_prod_dep hi
    _ = ∏ i, ENNReal.ofReal (∫ r, f i r ∂(if i ∈ S then
          (volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
            ENNReal.ofReal (cutKer i r / (1 + r)) else Measure.dirac 0)) := by
        rw [cutMeasure, integral_fintype_prod_eq_prod,
          ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hf0 i)]
    _ ≤ ∏ _i : Fin (n + 1), ENNReal.ofReal AA := by
        refine Finset.prod_le_prod' fun i _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall (hf0 i))]
        exact hone i
    _ = _ := by simp [ENNReal.ofReal_pow (zero_le_one.trans hA)]

/-! ## The majorant -/

/-- The majorant `ω(θ,φ,r)`, with values in `[0,∞]`. -/
noncomputable def om (δ : ℝ) (S : Finset (Fin (n + 1)))
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ENNReal :=
  (n + 1 : ℕ) * (sing δ (if Fin.last n ∈ S then z.1 (Fin.last n) else z.2.1 (Fin.last n)) *
    ENNReal.ofReal (∏ i ∈ S, ww δ i (z.2.2 i)))

lemma measurable_wwprod (δ : ℝ) (S : Finset (Fin (n + 1))) :
    Measurable fun r : Fin (n + 1) → ℝ => ENNReal.ofReal (∏ i ∈ S, ww δ i (r i)) :=
  (Finset.measurable_prod _ fun i _ => (measurable_ww δ i).comp (measurable_pi_apply i)).ennreal_ofReal

lemma measurable_om (δ : ℝ) (S : Finset (Fin (n + 1))) : Measurable (om δ S) := by
  unfold om
  refine Measurable.const_mul (Measurable.mul ((measurable_sing δ).comp ?_)
    ((measurable_wwprod δ S).comp (by fun_prop))) _
  split_ifs <;> fun_prop

lemma Ker.lintegral_om (h : Ker) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∫⁻ z, om δ S z ∂zeta S ≤ ENNReal.ofReal (2 * (n + 1) ^ 2 * AA ^ (n + 1)) := by
  have := h.finCut S
  have hA := AA_one
  have hw := h.lintegral_ww h0 h1 S
  have hcard : ∀ T : Finset (Fin (n + 1)), (2 * T.card : ENNReal) ≤ 2 * (n + 1 : ℕ) := by
    intro T
    have : T.card ≤ n + 1 := by simpa using T.card_le_univ
    gcongr
  have mw := measurable_wwprod (n := n) δ S
  have ms := (measurable_sing δ).comp (measurable_pi_apply (Fin.last n) :
    Measurable fun x : Fin (n + 1) → ℝ => x (Fin.last n))
  have key : ∫⁻ z, sing δ (if Fin.last n ∈ S then z.1 (Fin.last n) else z.2.1 (Fin.last n)) *
      ENNReal.ofReal (∏ i ∈ S, ww δ i (z.2.2 i)) ∂zeta S ≤
        2 * (n + 1 : ℕ) * ENNReal.ofReal (AA ^ (n + 1)) := by
    by_cases hl : Fin.last n ∈ S
    · simp only [hl, if_true]
      rw [lintegral_prod_mul (f := fun θ : Fin (n + 1) → ℝ => sing δ (θ (Fin.last n)))
        (g := fun y : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          ENNReal.ofReal (∏ i ∈ S, ww δ i (y.2 i))) ms.aemeasurable
          (mw.comp measurable_snd).aemeasurable]
      gcongr
      · exact (lintegral_simplex_sing h0 h1 hl).trans (hcard S)
      · have := lintegral_prod_mul (μ := simplex Sᶜ) (ν := cutMeasure S) (f := fun _ => 1)
          (g := fun r : Fin (n + 1) → ℝ => ENNReal.ofReal (∏ i ∈ S, ww δ i (r i)))
          aemeasurable_const mw.aemeasurable
        simp only [one_mul] at this
        rw [this, lintegral_one]
        calc _ ≤ 1 * ENNReal.ofReal (AA ^ (n + 1)) := by
              gcongr; exact simplex_univ_le _
          _ = _ := one_mul _
    · simp only [hl, if_false]
      have hl' : Fin.last n ∈ Sᶜ := Finset.mem_compl.2 hl
      have := lintegral_prod_mul (μ := simplex S) (ν := (simplex Sᶜ).prod (cutMeasure S))
        (f := fun _ => 1) (g := fun y => sing δ (y.1 (Fin.last n)) *
          ENNReal.ofReal (∏ i ∈ S, ww δ i (y.2 i))) aemeasurable_const
          ((ms.comp measurable_fst).mul (mw.comp measurable_snd)).aemeasurable
      simp only [one_mul] at this
      rw [this, lintegral_one, lintegral_prod_mul
        (f := fun θ : Fin (n + 1) → ℝ => sing δ (θ (Fin.last n)))
        (g := fun r : Fin (n + 1) → ℝ => ENNReal.ofReal (∏ i ∈ S, ww δ i (r i)))
        ms.aemeasurable mw.aemeasurable]
      calc _ ≤ 1 * (2 * (n + 1 : ℕ) * ENNReal.ofReal (AA ^ (n + 1))) := by
            gcongr
            · exact simplex_univ_le _
            · exact (lintegral_simplex_sing h0 h1 hl').trans (hcard _)
        _ = _ := one_mul _
  unfold om
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  calc _ ≤ ((n + 1 : ℕ) : ENNReal) * (2 * (n + 1 : ℕ) * ENNReal.ofReal (AA ^ (n + 1))) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_ofNat,
          show ENNReal.ofReal ((n : ℝ) + 1) = ((n + 1 : ℕ) : ENNReal) by
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl]
        ring

/-- The pointwise bound: `(v/x_h(v))^δ ≤ ω`, and `ω ≥ 1`. -/
lemma Good.om_bound {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hg : Good S z.1 z.2.1 z.2.2) (hS : S.Nonempty) (hz : om δ S z ≠ ⊤) :
    1 ≤ (om δ S z).toReal ∧ ∀ (h : Fin n), ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ δ * tail (cutLen S z.1 z.2.1 z.2.2 t) h ^ (-δ) ≤ (om δ S z).toReal := by
  obtain ⟨θ, φ, r⟩ := z
  dsimp only at hg ⊢
  have hw1 : ∀ i ∈ S, 1 ≤ ww δ i (r i) := fun i hi => ww_one h0 i (hg.r0 i hi)
  have hP1 : 1 ≤ ∏ i ∈ S, ww δ i (r i) := by
    calc (1 : ℝ) = ∏ i ∈ S, 1 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) hw1
  have hPi : ∀ i ∈ S, ww δ i (r i) ≤ ∏ i ∈ S, ww δ i (r i) := by
    intro i hi
    rw [← Finset.mul_prod_erase _ _ hi]
    refine le_mul_of_one_le_right (zero_le_one.trans (hw1 i hi)) ?_
    calc (1 : ℝ) = ∏ i ∈ S.erase i, 1 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
        fun j hj => hw1 j (Finset.mem_of_mem_erase hj)
  set P := ∏ i ∈ S, ww δ i (r i) with hPdef
  set u := if Fin.last n ∈ S then θ (Fin.last n) else φ (Fin.last n) with hu
  have hsing : sing δ u ≠ ⊤ := by
    intro htop
    refine hz ?_
    rw [om]; dsimp only
    rw [← hu, htop, ENNReal.top_mul (by simpa using zero_lt_one.trans_le hP1),
      ENNReal.mul_top (by simp)]
  have hu0 : 0 < u := pos_of_sing h0 hsing
  have hu1 : u ≤ 1 := by
    rw [hu]; split_ifs with hl
    · rw [← hg.θS]; exact Finset.single_le_sum (fun j _ => hg.θ0 j) hl
    · rw [← hg.φS]; exact Finset.single_le_sum (fun j _ => hg.φ0 j) (Finset.mem_compl.2 hl)
  have e : (om δ S (θ, φ, r)).toReal = (n + 1 : ℝ) * (u ^ (-δ) * P) := by
    rw [om]; dsimp only
    rw [← hu, sing_pos_eq hu0, ← hPdef, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_natCast]
    push_cast; rfl
  have hud : 1 ≤ u ^ (-δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [e]
  refine ⟨one_le_mul_of_one_le_of_one_le hn1 (one_le_mul_of_one_le_of_one_le hud hP1),
    fun h t ht => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have htail : cutLen S θ φ r t (Fin.last n) ≤ tail (cutLen S θ φ r t) h :=
    Finset.single_le_sum (fun i _ => hg.len_nonneg ht' i) (Finset.mem_Ici.2 (Fin.le_last _))
  have htd : t ^ δ ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le h0.le
  have htd0 : 0 < t ^ δ := Real.rpow_pos_of_pos ht.1 _
  have hd : -δ ≤ 0 := by linarith
  by_cases hl : Fin.last n ∈ S
  · have hr := hg.r0 _ hl
    rw [if_pos hl] at hu
    have hlen : cutLen S θ φ r t (Fin.last n) = t * (u / (1 + r (Fin.last n))) := by
      rw [cutLen, if_pos hl, hu]; ring
    rw [hlen] at htail
    have hq : 0 < u / (1 + r (Fin.last n)) := by positivity
    calc _ ≤ t ^ δ * (t * (u / (1 + r (Fin.last n)))) ^ (-δ) := by
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos (by have := ht.1; positivity) htail hd
      _ = u ^ (-δ) * ww δ (Fin.last n) (r (Fin.last n)) := by
          rw [Real.mul_rpow ht.1.le hq.le, ← mul_assoc, ← Real.rpow_add ht.1, add_neg_cancel,
            Real.rpow_zero, one_mul, Real.div_rpow hu0.le (by linarith), ww, if_pos rfl,
            Real.rpow_neg (by linarith : 0 ≤ 1 + r (Fin.last n)), div_inv_eq_mul]
      _ ≤ 1 * (u ^ (-δ) * P) := by
          rw [one_mul]; gcongr; exact hPi _ hl
      _ ≤ _ := by gcongr
  · rw [if_neg hl] at hu
    -- some `θ_i ≥ 1/k`
    have hk0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    obtain ⟨i, hi, hik⟩ : ∃ i ∈ S, 1 / (S.card : ℝ) ≤ θ i := by
      refine Finset.exists_le_of_sum_le hS ?_
      rw [hg.θS, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hk0.ne']
    have hr := hg.r0 i hi
    have hil : i ≠ Fin.last n := fun h => hl (h ▸ hi)
    have hLam : 1 / S.card * (r i / (1 + r i)) ≤ 1 - Lam S θ r := by
      have e1 : 1 - Lam S θ r = ∑ j ∈ S, θ j * (r j / (1 + r j)) := by
        have e0 : 1 - Lam S θ r = ∑ j ∈ S, θ j - Lam S θ r := by rw [hg.θS]
        rw [e0, Lam, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := hg.r0 j hj
        field_simp; ring
      rw [e1]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => θ j * (r j / (1 + r j)))
        (fun j hj => ?_) hi)
      · gcongr
      · have := hg.r0 j hj
        have := hg.θ0 j
        positivity
    have hlen : 1 / S.card * (r i / (1 + r i)) * u ≤ cutLen S θ φ r t (Fin.last n) := by
      rw [cutLen, if_neg hl, ← hu]
      gcongr
      have := hg.Lam_nonneg
      nlinarith [ht.2, hLam]
    have hq : 0 < r i / (1 + r i) := by positivity
    have hk1 : ((1 : ℝ) / S.card) ^ (-δ) ≤ n + 1 := by
      rw [one_div, Real.inv_rpow hk0.le, Real.rpow_neg hk0.le, inv_inv]
      have h2 : (S.card : ℝ) ≤ n + 1 := by
        have : S.card ≤ n + 1 := by simpa using S.card_le_univ
        exact_mod_cast this
      have h3 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      calc _ ≤ (S.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h3 (by linarith)
        _ ≤ _ := by simpa using h2
    calc _ ≤ 1 * (1 / S.card * (r i / (1 + r i)) * u) ^ (-δ) := by
          exact mul_le_mul htd (Real.rpow_le_rpow_of_nonpos (by positivity)
            (hlen.trans htail) hd) (Real.rpow_nonneg (hg.tail_mem ht' h).1 _) zero_le_one
      _ = (1 / (S.card : ℝ)) ^ (-δ) * (u ^ (-δ) * ww δ i (r i)) := by
          rw [one_mul, Real.mul_rpow (by positivity) hu0.le, Real.mul_rpow (by positivity) hq.le,
            ww, if_neg hil, show (1 + r i) / r i = (r i / (1 + r i))⁻¹ from (inv_div _ _).symm,
            Real.inv_rpow hq.le δ, ← Real.rpow_neg hq.le δ]
          ring
      _ ≤ _ := by
          have h0w : 0 ≤ ww δ i (r i) := zero_le_one.trans (hw1 i hi)
          exact mul_le_mul hk1 (mul_le_mul_of_nonneg_left (hPi i hi) (by positivity))
            (by positivity) (by positivity)

end AIM397.S56
