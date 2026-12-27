import S56.Laplace

/-!
# AIM 397, Section 5: proof of the open statement `Sec5` from `Sec1Kernels`
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

variable {n : ℕ} {S : Finset (Fin (n + 1))}

/-! ## Reduction to continuous bounded `p` on the whole line -/

lemma fTerm_congr {p q : ℝ → ℝ} (h : EqOn p q (Icc 0 1)) (n : ℕ) (lam : ℂ) :
    fTerm p n lam = fTerm q n lam := by
  refine integral_congr_ae (simplex_univ_good.mono fun l hl => ?_)
  dsimp only
  congr 3
  exact funext fun i => h (tail_mem hl.1 hl.2 i)

lemma Ker.Dens_congr (hk : Ker) {p q : ℝ → ℝ} (h : EqOn p q (Icc 0 1)) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Dens p n S v = Dens q n S v := by
  rw [Dens_eq, Dens_eq]
  congr 1
  refine integral_congr_ae ((hk.good hS hS').mono fun z hz => ?_)
  simp only [Kfun, gfun]
  congr 1
  exact Finset.prod_congr rfl fun i _ => h (hz.tail_mem hv i)

lemma proper_iff : S ≠ Finset.univ ↔ Sᶜ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, Ne, Finset.compl_eq_empty_iff]

lemma Ker.E_congr (hk : Ker) {p q : ℝ → ℝ} (h : EqOn p q (Icc 0 1)) (n : ℕ) :
    EqOn (E n p) (E n q) (Icc 0 1) := by
  intro v hv
  unfold E
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hS
  rw [hk.Dens_congr h h1 (proper_iff.1 h2) hv]

/-! ## The Laplace formula -/

lemma cutFac_e (ρ : ℝ) (i : Fin n) (y : ℝ) :
    Real.exp (-(ρ * y)) * (Real.exp (ρ * y) / alpha - Afun (ρ * y)) = cutFac ρ i.castSucc y := by
  have h1 : Real.exp (-(ρ * y)) * Real.exp (ρ * y) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(ρ * y)) * ∫ r in Ioi (0 : ℝ), Real.exp (-(ρ * y * r)) * a r =
      ∫ r in Ioi (0 : ℝ), cutKer i.castSucc r * Real.exp (-(ρ * (y * (1 + r)))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    have : cutKer i.castSucc = a := if_neg (Fin.castSucc_lt_last i).ne
    simp only [this]
    rw [← mul_assoc, ← Real.exp_add, mul_comm]
    congr 2; ring
  rw [cutFac, ← h2, Afun, mul_sub, mul_div_assoc', h1]; ring

lemma cutFac_w (ρ : ℝ) (y : ℝ) :
    Real.exp (-(ρ * y)) * (Real.exp (ρ * y) / alpha - Bfun (ρ * y)) =
      cutFac ρ (Fin.last n) y := by
  have h1 : Real.exp (-(ρ * y)) * Real.exp (ρ * y) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(ρ * y)) * ∫ r in Ioi (0 : ℝ), Real.exp (-(ρ * y * r)) * b r =
      ∫ r in Ioi (0 : ℝ), cutKer (Fin.last n) r * Real.exp (-(ρ * (y * (1 + r)))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    have : cutKer (Fin.last n) = b := if_pos rfl
    simp only [this]
    rw [← mul_assoc, ← Real.exp_add, mul_comm]
    congr 2; ring
  rw [cutFac, ← h2, Bfun, mul_sub, mul_div_assoc', h1]; ring

lemma fTerm_eq (h1 : Sec1Kernels) (p : ℝ → ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) * fTerm p n (-((ρ ^ alpha : ℝ) : ℂ)) =
      ((ρ ^ (-((n - 1 : ℝ) * beta)) *
        ∫ l : Fin (n + 1) → ℝ, (∏ i, cutFac ρ i (l i)) * gfun p l ∂simplex Finset.univ : ℝ) : ℂ) := by
  have key : ∀ᵐ l ∂simplex (Finset.univ : Finset (Fin (n + 1))),
      (∏ i : Fin n, eKer (-((ρ ^ alpha : ℝ) : ℂ)) (l i.castSucc)) *
        wKer (-((ρ ^ alpha : ℝ) : ℂ)) (l (Fin.last n)) *
          ((∏ h : Fin n, p (tail l h) : ℝ) : ℂ) =
      (((ρ ^ (1 - alpha)) ^ n * ρ⁻¹ * Real.exp ρ *
        ((∏ i, cutFac ρ i (l i)) * gfun p l) : ℝ) : ℂ) := by
    filter_upwards [simplex_univ_good (n := n)] with l hl
    have e1 : ∀ i : Fin n, eKer (-((ρ ^ alpha : ℝ) : ℂ)) (l i.castSucc) =
        ((ρ ^ (1 - alpha) * (Real.exp (ρ * l i.castSucc) * cutFac ρ i.castSucc (l i.castSucc)) :
          ℝ) : ℂ) := by
      intro i
      rw [(h1.2.1 ρ (l i.castSucc) hρ (hl.1 _)).1, ← cutFac_e, ← mul_assoc (Real.exp _),
        ← Real.exp_add]
      simp
    have e2 : wKer (-((ρ ^ alpha : ℝ) : ℂ)) (l (Fin.last n)) =
        ((ρ⁻¹ * (Real.exp (ρ * l (Fin.last n)) * cutFac ρ (Fin.last n) (l (Fin.last n))) :
          ℝ) : ℂ) := by
      rw [(h1.2.1 ρ (l (Fin.last n)) hρ (hl.1 _)).2, ← cutFac_w, ← mul_assoc (Real.exp _),
        ← Real.exp_add]
      simp
    have e3 : Real.exp ρ = (∏ i : Fin n, Real.exp (ρ * l i.castSucc)) *
        Real.exp (ρ * l (Fin.last n)) := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add,
        ← Fin.sum_univ_castSucc, hl.2, mul_one]
    rw [Finset.prod_congr rfl fun i _ => e1 i, e2, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fin.prod_univ_castSucc, e3, gfun]
    ring
  rw [fTerm, integral_congr_ae key, integral_complex_ofReal, ← Complex.ofReal_mul, integral_const_mul]
  congr 1
  have e4 : Real.exp (-ρ) * Real.exp ρ = 1 := by rw [← Real.exp_add]; simp
  have e5 : ρ ^ alpha * ((ρ ^ (1 - alpha)) ^ n * ρ⁻¹) = ρ ^ (-((n - 1 : ℝ) * beta)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_neg_one, ← Real.rpow_add hρ,
      ← Real.rpow_add hρ]
    congr 1; unfold alpha beta; ring
  rw [← e5]
  linear_combination (ρ ^ alpha * ((ρ ^ (1 - alpha)) ^ n * ρ⁻¹) *
    ∫ l : Fin (n + 1) → ℝ, (∏ i, cutFac ρ i (l i)) * gfun p l ∂simplex Finset.univ) * e4

/-! ## The measures `P` and `N` -/

/-- The product measure on `(l, r)`. -/
noncomputable abbrev omg (S : Finset (Fin (n + 1))) :
    Measure ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := (simplex Finset.univ).prod (ray S)

/-- The signed density of `μ_{n,S}`, with its coefficient. -/
noncomputable def hfun (p : ℝ → ℝ) (S : Finset (Fin (n + 1)))
    (x : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ := coef S * gfun p x.1

lemma measurable_hfun {p : ℝ → ℝ} (hp : Continuous p) : Measurable (hfun p S) :=
  ((measurable_gfun hp).comp measurable_fst).const_mul _

lemma Ker.omg_good (h : Ker) (S : Finset (Fin (n + 1))) : ∀ᵐ x ∂omg S,
    ((∀ i, 0 ≤ x.1 i) ∧ ∑ i, x.1 i = 1) ∧ ∀ i ∈ S, 0 < x.2 i := by
  have := h.finRay S
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := simplex Finset.univ)
      (ν := ray S)).ae simplex_univ_good,
    (Measure.quasiMeasurePreserving_snd (μ := simplex Finset.univ)
      (ν := ray S)).ae (h.ray_pos S)] with x h1 h2 using ⟨h1, h2⟩

lemma Ker.V_nonneg (h : Ker) (S : Finset (Fin (n + 1))) : ∀ᵐ x ∂omg S, 0 ≤ Vfun S x :=
  (h.omg_good S).mono fun x hx => Finset.sum_nonneg fun i hi =>
    mul_nonneg (hx.1.1 i) (by linarith [hx.2 i hi])

lemma Ker.V_univ (h : Ker) : ∀ᵐ x ∂omg (Finset.univ : Finset (Fin (n + 1))),
    1 ≤ Vfun Finset.univ x := (h.omg_good _).mono fun x hx => by
  rw [← hx.1.2]
  exact Finset.sum_le_sum fun i hi =>
    le_mul_of_one_le_right (hx.1.1 i) (by linarith [hx.2 i hi])

lemma Ker.integrable_h (h : Ker) (S : Finset (Fin (n + 1))) {p : ℝ → ℝ} (hp : Continuous p)
    {M : ℝ} (hM : ∀ t, |p t| ≤ M) {F : ℝ → ℝ} (hF : Measurable F)
    (hF1 : ∀ v, 0 ≤ v → |F v| ≤ 1) :
    Integrable (fun x => F (Vfun S x) * hfun p S x) (omg S) := by
  have := h.finRay S
  refine (integrable_const (|coef S| * M ^ n)).mono'
    ((hF.comp measurable_Vfun).mul (measurable_hfun hp)).aestronglyMeasurable
    ((h.V_nonneg S).mono fun x hx => ?_)
  rw [norm_mul, hfun, norm_mul, ← one_mul (|coef S| * M ^ n)]
  have := gfun_bound hM x.1
  gcongr
  · exact hF1 _ hx
  · exact le_rfl
  · exact this

/-- The nonempty subsets. -/
def nesets (n : ℕ) : Finset (Finset (Fin (n + 1))) := Finset.univ.filter Finset.Nonempty

/-- `P` (with sign `+`) and `N` (with sign `-`). -/
noncomputable def muP (p : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  ∑ S ∈ nesets n, pos (omg S) (hfun p S) (Vfun S)
noncomputable def muN (p : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  ∑ S ∈ nesets n, pos (omg S) (fun x => -hfun p S x) (Vfun S)

lemma Ker.mu_sub (h : Ker) {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M)
    {F : ℝ → ℝ} (hF : Measurable F) (hF1 : ∀ v, 0 ≤ v → |F v| ≤ 1) :
    ∫ v, F v ∂muP p n - ∫ v, F v ∂muN p n =
      ∑ S ∈ nesets n, ∫ x, F (Vfun S x) * hfun p S x ∂omg S := by
  rw [muP, muN, integral_finsetSum_measure, integral_finsetSum_measure,
    ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun S _ =>
      pos_sub (measurable_hfun hp) measurable_Vfun hF (h.integrable_h S hp hM hF hF1)
  · intro S _
    exact integrable_pos (measurable_hfun hp).neg measurable_Vfun hF
      (by simpa using (h.integrable_h S hp hM hF hF1).neg)
  · intro S _
    exact integrable_pos (measurable_hfun hp) measurable_Vfun hF (h.integrable_h S hp hM hF hF1)

lemma pos_Iio {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {g V : Ω → ℝ} (hV : Measurable V)
    (h : ∀ᵐ x ∂m, 0 ≤ V x) : pos m g V (Iio 0) = 0 := by
  rw [pos, Measure.map_apply hV measurableSet_Iio]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [← compl_mem_ae_iff]
  exact h.mono fun x hx => by simpa using hx

lemma coef_abs (S : Finset (Fin (n + 1))) :
    |coef S| = (alpha ^ Sᶜ.card)⁻¹ * c ^ S.card := by
  have := alpha_pos
  have := c_pos
  rw [coef, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity), abs_of_pos (by positivity)]

lemma Ker.mu_mass (h : Ker) {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M) :
    muP p n univ + muN p n univ ≤ ENNReal.ofReal (2 ^ (n + 1) * M ^ n / n.factorial) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have ha := alpha_pos
  rw [muP, muN, Measure.finsetSum_apply, Measure.finsetSum_apply, ← Finset.sum_add_distrib]
  have h1 : ∀ S ∈ nesets n, pos (omg S) (hfun p S) (Vfun S) univ +
      pos (omg S) (fun x => -hfun p S x) (Vfun S) univ ≤
        ENNReal.ofReal (M ^ n / n.factorial) := by
    intro S _
    have := h.finRay S
    rw [pos_univ (measurable_hfun hp) measurable_Vfun]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (|coef S| * M ^ n) ∂omg S := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          rw [hfun, abs_mul]
          have := gfun_bound hM x.1
          gcongr
      _ = ENNReal.ofReal (|coef S| * M ^ n * (omg S).real univ) := by
          rw [lintegral_const, Measure.real, ENNReal.ofReal_mul (p := |coef S| * M ^ n)
            (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (omg S).real univ = 1 / n.factorial * (ray S).real univ := by
            rw [← simplex_mass, ← univ_prod_univ, measureReal_prod_prod]
          rw [e, coef_abs]
          have h2 := h.mass S
          calc _ = (alpha ^ Sᶜ.card)⁻¹ * (c ^ S.card * (ray S).real univ) *
                (M ^ n / n.factorial) := by ring
            _ ≤ 1 * (M ^ n / n.factorial) := by
                gcongr
                rw [h2, ← inv_pow, one_div, ← pow_add]
                refine pow_le_one₀ (by positivity) ?_
                unfold alpha; norm_num
            _ = _ := one_mul _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((nesets n).card : ENNReal) ≤ ENNReal.ofReal (2 ^ (n + 1)) := by
    have : (nesets n).card ≤ 2 ^ (n + 1) := (Finset.card_filter_le _ _).trans (by simp)
    calc ((nesets n).card : ENNReal) ≤ ((2 ^ (n + 1) : ℕ) : ENNReal) := by exact_mod_cast this
      _ = _ := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  refine (mul_le_mul_left h3 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_div_assoc]

/-! ## The two formulas, for bounded continuous `p` -/

lemma Ker.density_sum (h : Ker) {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M)
    {s : Set ℝ} (hs : MeasurableSet s) (hs1 : s ⊆ Ico 0 1) :
    (muP p n s).toReal - (muN p n s).toReal = -(c / alpha) * ∫ v in s, E n p v := by
  have hc := c_pos.ne'
  have ha := alpha_pos.ne'
  have h0 := h.mu_sub (n := n) hp hM (F := s.indicator fun _ => 1)
    (measurable_const.indicator hs) (fun v _ => by
      by_cases hv : v ∈ s <;> simp [hv])
  rw [integral_indicator_const _ hs, integral_indicator_const _ hs, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h0
  rw [← Measure.real, ← Measure.real, h0]
  have h2 : ∀ v, -(c / alpha) * E n p v =
      ∑ S : Finset (Fin (n + 1)) with S.Nonempty ∧ S ≠ Finset.univ,
        (-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹ * Dens p n S v := by
    intro v
    rw [E, ← mul_assoc, show -(c / alpha) * -(alpha / c) = 1 by field_simp, one_mul]
  rw [← integral_const_mul]
  simp only [h2]
  have hsI : ∀ S ∈ (Finset.univ.filter fun S : Finset (Fin (n + 1)) =>
      S.Nonempty ∧ S ≠ Finset.univ), Integrable (fun v =>
        (-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹ * Dens p n S v) (volume.restrict s) := by
    intro S hS
    obtain ⟨-, h1, h3⟩ := Finset.mem_filter.1 hS
    refine Integrable.const_mul ?_ _
    exact ((integrableOn_Ico_iff_integrableOn_Ioo).2
      (h.integrable_Dens h1 (proper_iff.1 h3) hp hM)).mono_set hs1
  rw [integral_finsetSum _ hsI, nesets]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.1⟩
  · have hS2 : S = Finset.univ := by
      by_contra h3
      have h4 := Finset.mem_sdiff.1 hS
      exact h4.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h4.1).2, h3⟩)
    subst hS2
    refine integral_eq_zero_of_ae (h.V_univ.mono fun x hx => ?_)
    have : Vfun Finset.univ x ∉ s := fun hx' => absurd (hs1 hx').2 (not_lt.2 hx)
    simp [this]
  · obtain ⟨-, h1, h3⟩ := Finset.mem_filter.1 hS
    rw [integral_const_mul, ← h.density h1 (proper_iff.1 h3) hp hM hs hs1, ← mul_assoc,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hfun, coef]
    ring

lemma Ker.laplace (h : Ker) {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ l : Fin (n + 1) → ℝ, (∏ i, cutFac ρ i (l i)) * gfun p l ∂simplex Finset.univ =
      (∫ t in Ioo (0 : ℝ) 1, p t) ^ n / (n.factorial * alpha ^ (n + 1)) +
        ((∫ v, Real.exp (-(ρ * v)) ∂muP p n) - ∫ v, Real.exp (-(ρ * v)) ∂muN p n) := by
  have hF : Measurable fun v : ℝ => Real.exp (-(ρ * v)) := by fun_prop
  have hF1 : ∀ v : ℝ, 0 ≤ v → |Real.exp (-(ρ * v))| ≤ 1 := fun v hv => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hi := fun S : Finset (Fin (n + 1)) => h.integrable_h S hp hM hF hF1
  rw [h.mu_sub hp hM hF hF1]
  have e1 : ∀ l : Fin (n + 1) → ℝ, (∏ i, cutFac ρ i (l i)) * gfun p l =
      ∑ S : Finset (Fin (n + 1)),
        ∫ r, Real.exp (-(ρ * Vfun S (l, r))) * hfun p S (l, r) ∂ray S := by
    intro l
    rw [h.expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hfun]
    rw [integral_mul_const]
    ring
  simp only [e1]
  have e2 : ∀ S : Finset (Fin (n + 1)), ∫ l : Fin (n + 1) → ℝ,
      ∫ r, Real.exp (-(ρ * Vfun S (l, r))) * hfun p S (l, r) ∂ray S ∂simplex Finset.univ =
        ∫ x, Real.exp (-(ρ * Vfun S x)) * hfun p S x ∂omg S := by
    intro S
    have := h.finRay S
    exact (integral_prod _ (hi S)).symm
  rw [integral_finsetSum _ fun S _ => by
    have := h.finRay S
    exact (hi S).integral_prod_left]
  simp only [e2]
  rw [← Finset.sum_filter_add_sum_filter_not _ Finset.Nonempty, add_comm]
  congr 1
  have e3 : (Finset.univ.filter fun S : Finset (Fin (n + 1)) => ¬S.Nonempty) = {∅} := by
    ext S; simp
  rw [e3, Finset.sum_singleton]
  have := h.finRay (∅ : Finset (Fin (n + 1)))
  have m1 : (ray (∅ : Finset (Fin (n + 1)))).real univ = 1 := by
    simpa using h.mass (∅ : Finset (Fin (n + 1)))
  have e4 : ∀ x : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      Real.exp (-(ρ * Vfun ∅ x)) * hfun p ∅ x = gfun p x.1 * (alpha ^ (n + 1))⁻¹ := by
    intro x
    simp [Vfun, hfun, coef, mul_comm]
  simp only [e4]
  rw [integral_prod_mul (fun l => gfun p l) (fun _ => (alpha ^ (n + 1))⁻¹), integral_const, m1,
    integral_gfun hp hM, one_smul]
  field_simp

/-! ## The theorem -/

/-- **Section 5** (Lemma 5.1, Corollary 5.2, formula (5.5)): the open statement `Sec5` follows
from the kernel identities of Section 1. -/
theorem sec5 (h1 : Sec1Kernels) : Sec5 := by
  intro p M hpc hpM
  refine ⟨fun v _ => E_one p v, fun n hn => ?_⟩
  have hk := Ker.of h1
  let q : ℝ → ℝ := fun t => p (projIcc 0 1 zero_le_one t)
  have hq : Continuous q := hpc.comp_continuous (by fun_prop) fun t => (projIcc 0 1 _ t).2
  have hqM : ∀ t, |q t| ≤ M := fun t => hpM _ (projIcc 0 1 _ t).2
  have hpq : EqOn p q (Icc 0 1) := fun t ht => by
    simp only [q]; rw [projIcc_of_mem zero_le_one ht]
  have hE := hk.E_congr hpq n
  refine ⟨?_, muP q n, muN q n, ?_, ?_, hk.mu_mass hq hqM, fun s hs hs1 => ?_, fun ρ hρ => ?_⟩
  · refine IntegrableOn.congr_fun ?_ (fun v hv => (hE (Ioo_subset_Icc_self hv)).symm)
      measurableSet_Ioo
    unfold E
    refine Integrable.const_mul (integrable_finsetSum _ fun S hS => ?_) _
    obtain ⟨-, h1, h3⟩ := Finset.mem_filter.1 hS
    exact (hk.integrable_Dens h1 (proper_iff.1 h3) hq hqM).const_mul _
  · rw [muP, Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun S _ => pos_Iio measurable_Vfun (hk.V_nonneg S)
  · rw [muN, Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun S _ => pos_Iio measurable_Vfun (hk.V_nonneg S)
  · rw [hk.density_sum hq hqM hs hs1]
    congr 1
    exact setIntegral_congr_fun hs fun v hv => (hE (Ico_subset_Icc_self (hs1 hv))).symm
  · rw [fTerm_congr hpq, fTerm_eq h1 q n hρ, hk.laplace hq hqM hρ]
    have : ∫ t in Ioo (0 : ℝ) 1, p t = ∫ t in Ioo (0 : ℝ) 1, q t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => hpq (Ioo_subset_Icc_self ht)
    rw [this]

end AIM397.S56
