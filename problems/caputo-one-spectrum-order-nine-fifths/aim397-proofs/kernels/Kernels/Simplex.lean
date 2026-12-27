import Kernels.Conv

/-! The simplex `Σ_n` of (1.1): Lebesgue measure in any `n` of its `n+1` coordinates, its total
mass `1/n!`, and the recursion for the iterated integrals over it. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

/-- `{l ∈ ℝⁿ : l_i ≥ 0, ∑ l_i ≤ x}`. -/
def reg (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i ≤ x}

/-- `(l_0,…,l_{n-1}) ↦ (l_0,…,l_{n-1}, 1 - l_0 - … - l_{n-1})`. -/
def fullv {n : ℕ} (l : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) l (1 - ∑ i, l i)

/-- Lebesgue measure on `Σ_n = {l_0,…,l_n ≥ 0, ∑ l_i = 1}`, in the first `n` coordinates.
`simplexMeasure_drop` shows that any other `n` coordinates give the same measure. -/
noncomputable def simplexMeasure (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  (volume.restrict (reg n 1)).map fullv

lemma measurableSet_nonneg (n : ℕ) : MeasurableSet {l : Fin n → ℝ | ∀ i, 0 ≤ l i} := by
  have e : {l : Fin n → ℝ | ∀ i, 0 ≤ l i} = ⋂ i, {l | 0 ≤ l i} := by ext l; simp
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

lemma measurableSet_reg (n : ℕ) (x : ℝ) : MeasurableSet (reg n x) :=
  (measurableSet_nonneg n).inter (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    measurable_const)

lemma reg_le {n : ℕ} {x : ℝ} {l : Fin n → ℝ} (hl : l ∈ reg n x) (i : Fin n) : l i ≤ x :=
  (Finset.single_le_sum (fun j _ => hl.1 j) (Finset.mem_univ i)).trans hl.2

lemma reg_finite (n : ℕ) (x : ℝ) : volume (reg n x) < ⊤ := by
  have h : reg n x ⊆ Icc (fun _ => 0) (fun _ => x) := fun l hl =>
    ⟨fun i => hl.1 i, fun i => reg_le hl i⟩
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top

/-! ### `fullv` and the omitted coordinate -/

lemma fullv_castSucc {n : ℕ} (l : Fin n → ℝ) (i : Fin n) : fullv l i.castSucc = l i := by
  simp [fullv]

lemma fullv_last {n : ℕ} (l : Fin n → ℝ) : fullv l (Fin.last n) = 1 - ∑ i, l i := by
  simp [fullv]

lemma fullv_sum {n : ℕ} (l : Fin n → ℝ) : ∑ i, fullv l i = 1 := by
  rw [Fin.sum_univ_castSucc, fullv_last]; simp [fullv_castSucc]

lemma fullv_continuous {n : ℕ} : Continuous (fullv (n := n)) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [fullv_last]; fun_prop
  · simp only [fullv_castSucc]; fun_prop

lemma mem_reg_iff {n : ℕ} (l : Fin n → ℝ) : l ∈ reg n 1 ↔ ∀ j, 0 ≤ fullv l j := by
  constructor
  · intro h j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [fullv_last]; linarith [h.2]
    · rw [fullv_castSucc]; exact h.1 j
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc; rwa [fullv_castSucc] at this
    · have := h (Fin.last n); rw [fullv_last] at this; linarith

/-- Omitting the coordinate `i`. -/
def drop {n : ℕ} (i : Fin (n + 1)) (L : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j => L (i.succAbove j)

lemma drop_mem_reg {n : ℕ} (i : Fin (n + 1)) (l : Fin n → ℝ) :
    drop i (fullv l) ∈ reg n 1 ↔ l ∈ reg n 1 := by
  have h := fullv_sum l
  rw [Fin.sum_univ_succAbove _ i] at h
  rw [mem_reg_iff l, Fin.forall_iff_succAbove i]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have h2 : ∑ j, fullv l (i.succAbove j) ≤ 1 := h2; linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by change ∑ j, fullv l (i.succAbove j) ≤ 1; linarith⟩

/-- The change of coordinates between two choices of the omitted coordinate preserves volume. -/
lemma drop_measurePreserving {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (fun l : Fin n → ℝ => drop i (fullv l)) volume volume := by
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · have e : (fun l : Fin n → ℝ => drop (Fin.last n) (fullv l)) = id := by
      funext l j; simp [drop, fullv]
    rw [e]; exact MeasurePreserving.id _
  · obtain _ | m := n
    · exact i'.elim0
    have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i'
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm
    have h3 : MeasurePreserving (fun p : (Fin m → ℝ) × ℝ => (p.1, 1 - ∑ j, p.1 j - p.2))
        (volume.prod volume) (volume.prod volume) :=
      MeasurePreserving.skew_product (g := fun (r : Fin m → ℝ) (t : ℝ) => 1 - ∑ j, r j - t)
        (MeasurePreserving.id volume) (by unfold Function.uncurry; fun_prop)
        (Eventually.of_forall fun r => (Measure.measurePreserving_sub_left volume (1 - ∑ j, r j)).map_eq)
    have hs1 : MeasurePreserving (Prod.swap : ℝ × (Fin m → ℝ) → _) (volume.prod volume)
        (volume.prod volume) := Measure.measurePreserving_swap
    have hs2 : MeasurePreserving (Prod.swap : (Fin m → ℝ) × ℝ → _) (volume.prod volume)
        (volume.prod volume) := Measure.measurePreserving_swap
    have h := h2.comp (hs2.comp (h3.comp (hs1.comp h1)))
    refine (congrArg (fun T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) =>
      MeasurePreserving T volume volume) ?_).mpr h
    funext l
    have hsum : ∑ j, l j = l i' + ∑ j, l (i'.succAbove j) := Fin.sum_univ_succAbove _ i'
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have e : (Fin.castSucc i').succAbove (Fin.last m) = Fin.last (m + 1) :=
        Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i').ne
      simp only [drop, e, fullv_last, hsum]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
      ring
    · have e : (Fin.castSucc i').succAbove (Fin.castSucc j) = Fin.castSucc (i'.succAbove j) :=
        Fin.castSucc_succAbove_castSucc
      simp only [drop, e, fullv_castSucc]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]

lemma measurable_drop {n : ℕ} (i : Fin (n + 1)) : Measurable (drop i) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- **The choice of the omitted coordinate does not matter**: in the coordinates other than `l_i`,
for every `i`, `simplexMeasure n` is Lebesgue measure on `{l ≥ 0, ∑ l ≤ 1}`. -/
theorem simplexMeasure_drop {n : ℕ} (i : Fin (n + 1)) :
    (simplexMeasure n).map (drop i) = volume.restrict (reg n 1) := by
  rw [simplexMeasure, Measure.map_map (measurable_drop i) fullv_continuous.measurable]
  have h := (drop_measurePreserving i).restrict_preimage (measurableSet_reg n 1)
  have e : (fun l : Fin n → ℝ => drop i (fullv l)) ⁻¹' reg n 1 = reg n 1 :=
    Set.ext fun l => drop_mem_reg i l
  rw [e] at h
  exact h.map_eq

/-- `simplexMeasure n` lives on `Σ_n`. -/
theorem simplexMeasure_mem (n : ℕ) :
    ∀ᵐ L ∂(simplexMeasure n), (∀ i, 0 ≤ L i) ∧ ∑ i, L i = 1 := by
  have hm : MeasurableSet {L : Fin (n + 1) → ℝ | (∀ i, 0 ≤ L i) ∧ ∑ i, L i = 1} :=
    (measurableSet_nonneg (n + 1)).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  rw [simplexMeasure, ae_map_iff fullv_continuous.aemeasurable hm]
  exact (ae_restrict_mem (measurableSet_reg n 1)).mono fun l hl =>
    ⟨(mem_reg_iff l).1 hl, fullv_sum l⟩

lemma fullv_embedding (n : ℕ) : MeasurableEmbedding (fullv (n := n)) := by
  have hl : Function.LeftInverse (fun (L : Fin (n + 1) → ℝ) (j : Fin n) => L j.castSucc) fullv :=
    fun l => funext fun j => fullv_castSucc l j
  exact (hl.isClosedEmbedding (by fun_prop) fullv_continuous).measurableEmbedding

lemma integral_simplex {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℂ) :
    ∫ L, F L ∂(simplexMeasure n) = ∫ l in reg n 1, F (fullv l) :=
  (fullv_embedding n).integral_map F

/-! ### The iterated integrals -/

/-- `l_0 + … + l_i`. -/
def ps {n : ℕ} (l : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, if j ≤ i then l j else 0

/-- `(∏ e(l_i)) w(x - ∑ l) ∏ q(x - l_0 - … - l_i)`. -/
noncomputable def gI (e w : ℝ → ℂ) (q : ℝ → ℝ) {n : ℕ} (x : ℝ) (l : Fin n → ℝ) : ℂ :=
  (∏ i, e (l i)) * w (x - ∑ i, l i) * ∏ i, (q (x - ps l i) : ℂ)

/-- The `n`-th iterate at `x`. -/
noncomputable def JJ (e w : ℝ → ℂ) (q : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ l in reg n x, gI e w q x l

lemma ps_measurable {n : ℕ} (i : Fin n) : Measurable fun l : Fin n → ℝ => ps l i := by
  unfold ps
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact measurable_pi_apply j
  · exact measurable_const

lemma ps_nonneg {n : ℕ} {x : ℝ} {l : Fin n → ℝ} (hl : l ∈ reg n x) (i : Fin n) : 0 ≤ ps l i :=
  Finset.sum_nonneg fun j _ => by split_ifs; exacts [hl.1 j, le_rfl]

lemma ps_le {n : ℕ} {x : ℝ} {l : Fin n → ℝ} (hl : l ∈ reg n x) (i : Fin n) : ps l i ≤ x :=
  (Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, hl.1 j]).trans hl.2

lemma ps_cons_zero {n : ℕ} (t : ℝ) (l : Fin n → ℝ) :
    ps (Fin.cons (α := fun _ => ℝ) t l) 0 = t := by
  rw [ps, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

lemma ps_cons_succ {n : ℕ} (t : ℝ) (l : Fin n → ℝ) (i : Fin n) :
    ps (Fin.cons (α := fun _ => ℝ) t l) i.succ = t + ps l i := by
  rw [ps, Fin.sum_univ_succ, ps]
  simp [Fin.succ_le_succ_iff]

lemma gI_cons (e w : ℝ → ℂ) (q : ℝ → ℝ) {n : ℕ} (x t : ℝ) (l : Fin n → ℝ) :
    gI e w q x (Fin.cons (α := fun _ => ℝ) t l) = q (x - t) * e t * gI e w q (x - t) l := by
  rw [gI, gI, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, ps_cons_zero]
  simp only [ps_cons_succ, Fin.cons_zero, Fin.cons_succ, sub_sub]
  ring

lemma gI_measurable {e w : ℝ → ℂ} {q : ℝ → ℝ} (he : Continuous e) (hw : Continuous w)
    (hq : Measurable q) {n : ℕ} (x : ℝ) : Measurable (gI e w q (n := n) x) := by
  refine ((Finset.measurable_prod _ fun i _ => he.measurable.comp (measurable_pi_apply i)).mul
    (hw.measurable.comp (measurable_const.sub
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)))).mul
    (Finset.measurable_prod _ fun i _ => ?_)
  exact Complex.measurable_ofReal.comp (hq.comp (measurable_const.sub (ps_measurable i)))

lemma prod_bound {n : ℕ} {f : Fin n → ℂ} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : ‖∏ i, f i‖ ≤ C ^ n := by
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => h i).trans ?_
  simp

lemma gI_bound {e w : ℝ → ℂ} {q : ℝ → ℝ} {E Q : ℝ} (he : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ ≤ E)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ E) (hq : ∀ t, |q t| ≤ Q) {n : ℕ} {x : ℝ} (hx : x ≤ 1)
    {l : Fin n → ℝ} (hl : l ∈ reg n x) : ‖gI e w q x l‖ ≤ E ^ n * E * Q ^ n := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (he 0 (by simp))
  have hs : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => hl.1 i
  rw [gI, norm_mul, norm_mul]
  have h1 : ‖∏ i, e (l i)‖ ≤ E ^ n := prod_bound fun i => he _ ⟨hl.1 i, (reg_le hl i).trans hx⟩
  have h2 : ‖∏ i, (q (x - ps l i) : ℂ)‖ ≤ Q ^ n := prod_bound fun i => by
    rw [Complex.norm_real]; exact hq _
  have h3 := hw (x - ∑ i, l i) ⟨by linarith [hl.2], by linarith⟩
  exact mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
    (by positivity)

lemma gI_integrable {e w : ℝ → ℂ} {q : ℝ → ℝ} {Q : ℝ} (he : Continuous e) (hw : Continuous w)
    (hq : Measurable q) (hQ : ∀ t, |q t| ≤ Q) {n : ℕ} {x : ℝ} (hx : x ≤ 1) :
    IntegrableOn (gI e w q (n := n) x) (reg n x) := by
  obtain ⟨E₁, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (he.continuousOn (s := Icc 0 1))
  obtain ⟨E₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc 0 1))
  refine Measure.integrableOn_of_bounded (M := max E₁ E₂ ^ n * max E₁ E₂ * Q ^ n)
    (reg_finite n x).ne (gI_measurable he hw hq x).aestronglyMeasurable ?_
  exact (ae_restrict_mem (measurableSet_reg n x)).mono fun l hl =>
    gI_bound (fun t ht => (h1 t ht).trans (le_max_left _ _))
      (fun t ht => (h2 t ht).trans (le_max_right _ _)) hQ hx hl

lemma JJ_zero (e w : ℝ → ℂ) (q : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : JJ e w q 0 x = w x := by
  have h : reg 0 x = univ := by ext l; simp [reg, hx]
  rw [JJ, h, Measure.restrict_univ, volume_pi, Measure.pi_of_empty, integral_dirac]
  simp [gI]

lemma cons_mem_reg {n : ℕ} {x t : ℝ} {l : Fin n → ℝ} :
    Fin.cons (α := fun _ => ℝ) t l ∈ reg (n + 1) x ↔ t ∈ Icc 0 x ∧ l ∈ reg n (x - t) := by
  simp only [reg, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => h2 i
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, by linarith⟩

/-- Peeling off `l_0`: the iterates satisfy `J_{n+1} = e * (q J_n)`. -/
theorem JJ_succ {e w : ℝ → ℂ} {q : ℝ → ℝ} {Q : ℝ} (he : Continuous e) (hw : Continuous w)
    (hq : Measurable q) (hQ : ∀ t, |q t| ≤ Q) (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    JJ e w q (n + 1) x = cv e (fun t => (q t : ℂ) * JJ e w q n t) x := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  set Φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm with hΦ
  have hΦa : ∀ p : ℝ × (Fin n → ℝ), Φ p = Fin.cons (α := fun _ => ℝ) p.1 p.2 := fun p => by
    simp [hΦ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  set F := (reg (n + 1) x).indicator (gI e w q x) with hF
  have hFi : Integrable F :=
    (integrable_indicator_iff (measurableSet_reg _ _)).2 (gI_integrable he hw hq hQ hx)
  have hFi2 : Integrable (fun p => F (Φ p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb Φ.measurableEmbedding).2 hFi
  have h1 : JJ e w q (n + 1) x = ∫ p, F (Φ p) ∂(volume.prod volume) := by
    rw [JJ, ← integral_indicator (measurableSet_reg _ _)]
    exact (hmp.integral_comp Φ.measurableEmbedding F).symm
  rw [h1, integral_prod _ hFi2, cv_comm _ _ hx, cv, ← integral_Icc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  try dsimp only
  by_cases ht : t ∈ Icc 0 x
  · rw [indicator_of_mem ht, JJ, mul_right_comm, ← integral_const_mul,
      ← integral_indicator (measurableSet_reg _ _)]
    congr 1; funext l
    rw [hΦa, hF]
    by_cases hl : l ∈ reg n (x - t)
    · rw [indicator_of_mem hl, indicator_of_mem (cons_mem_reg.2 ⟨ht, hl⟩), gI_cons]
    · rw [indicator_of_notMem hl, indicator_of_notMem fun h => hl (cons_mem_reg.1 h).2]
  · rw [indicator_of_notMem ht]
    have : ∀ l, F (Φ (t, l)) = 0 := fun l => by
      rw [hΦa, hF, indicator_of_notMem fun h => ht (cons_mem_reg.1 h).1]
    simp [this]

/-- The basic Volterra estimate. -/
lemma cv_step_bound {e g : ℝ → ℂ} {q : ℝ → ℝ} {E Q C : ℝ} {n : ℕ}
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ ≤ E) (hQ : ∀ t, |q t| ≤ Q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ n / n.factorial) :
    ‖cv e (fun t => (q t : ℂ) * g t) x‖ ≤ E * Q * C * x ^ (n + 1) / (n + 1).factorial := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (he 0 (by simp))
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  have hi : IntegrableOn (fun t : ℝ => E * Q * C / n.factorial * t ^ n) (Ioo 0 x) :=
    ((by fun_prop : Continuous fun t : ℝ => E * Q * C / n.factorial * t ^ n).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hx.2⟩
    have h1 := he (x - t) ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
    have h2 := hg t ht1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ E * (Q * (C * t ^ n / n.factorial)) :=
          mul_le_mul h1 (mul_le_mul (hQ t) h2 (norm_nonneg _) hQ0) (by positivity) hE
      _ = _ := by ring
  · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1,
      integral_pow, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simp

lemma JJ_bound {e w : ℝ → ℂ} {q : ℝ → ℝ} {E Q : ℝ} (hec : Continuous e) (hwc : Continuous w)
    (hqm : Measurable q) (he : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ ≤ E)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ E) (hQ : ∀ t, |q t| ≤ Q) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖JJ e w q n x‖ ≤ E ^ (n + 1) * Q ^ n * x ^ n / n.factorial := by
  induction n with
  | zero => intro x hx; rw [JJ_zero _ _ _ hx.1]; simpa using hw x hx
  | succ n ih =>
    intro x hx
    rw [JJ_succ hec hwc hqm hQ n hx.2]
    refine (cv_step_bound he hQ hx ih).trans (le_of_eq ?_)
    ring

/-- `vol {l ≥ 0, ∑ l ≤ x} = xⁿ/n!` for `0 ≤ x ≤ 1`. -/
lemma JJ_one (n : ℕ) : ∀ x ∈ Icc (0 : ℝ) 1,
    JJ (fun _ => 1) (fun _ => 1) (fun _ => 1) n x = ((x ^ n / n.factorial : ℝ) : ℂ) := by
  induction n with
  | zero => intro x hx; rw [JJ_zero _ _ _ hx.1]; simp
  | succ n ih =>
    intro x hx
    rw [JJ_succ (Q := 1) continuous_const continuous_const measurable_const (by simp) n hx.2, cv]
    have e : ∀ t ∈ Ioo (0 : ℝ) x, (1 : ℂ) * (((1 : ℝ) : ℂ) *
        JJ (fun _ => 1) (fun _ => 1) (fun _ => 1) n t) = ((t ^ n / n.factorial : ℝ) : ℂ) :=
      fun t ht => by rw [ih t ⟨ht.1.le, ht.2.le.trans hx.2⟩]; simp
    rw [setIntegral_congr_fun measurableSet_Ioo e, integral_complex_ofReal, integral_div,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1, integral_pow,
      Nat.factorial_succ]
    congr 1
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simp

/-- The total mass of `simplexMeasure n` is `1/n!`. -/
theorem simplexMeasure_mass (n : ℕ) : (simplexMeasure n).real univ = 1 / n.factorial := by
  have h := JJ_one n 1 (by simp)
  have h2 : ∫ _L, (1 : ℂ) ∂(simplexMeasure n) = ((1 / n.factorial : ℝ) : ℂ) := by
    rw [integral_simplex]
    rw [JJ] at h
    simpa [gI] using h
  rw [integral_const] at h2
  have h3 : ((simplexMeasure n).real univ : ℂ) = ((1 / n.factorial : ℝ) : ℂ) := by
    simpa using h2
  exact_mod_cast h3

instance (n : ℕ) : IsFiniteMeasure (simplexMeasure n) := by
  have : IsFiniteMeasure (volume.restrict (reg n 1)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact reg_finite n 1⟩
  unfold simplexMeasure; infer_instance

/-- Sampling a null set along the partial sums is a null event. -/
lemma ae_ps {S : Set ℝ} (hS : ∀ᵐ t : ℝ, t ∈ S) {n : ℕ} (i : Fin n) (x : ℝ) :
    ∀ᵐ l : Fin n → ℝ, x - ps l i ∈ S := by
  set S' := (toMeasurable volume Sᶜ)ᶜ with hS'
  have hm : MeasurableSet S' := (measurableSet_toMeasurable _ _).compl
  have hsub : S' ⊆ S := by
    rw [hS', compl_subset_comm]; exact subset_toMeasurable _ _
  have hS1 : ∀ᵐ t : ℝ, t ∈ S' := by
    rw [ae_iff]
    have : {t | t ∉ S'} = toMeasurable volume Sᶜ := by ext t; simp [hS']
    rw [this, measure_toMeasurable]; exact hS
  have hS2 : ∀ᵐ t : ℝ, t ∈ (fun y => x - y) ⁻¹' S' :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hS1
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, if j ≤ i then LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j else 0
  have hL : ∀ l, L l = ps l i := fun l => by
    simp only [L, LinearMap.sum_apply, ps]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hsurj : Function.Surjective L := fun y => ⟨Pi.single i y, by
    rw [hL, ps, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp⟩
  have h := (ae_comp_linearMap_mem_iff L volume volume hsurj
    (hm.preimage (by fun_prop : Measurable fun y : ℝ => x - y))).2 hS2
  refine h.mono fun l hl => hsub ?_
  rw [hL] at hl; exact hl

end AIM397.Kernels
