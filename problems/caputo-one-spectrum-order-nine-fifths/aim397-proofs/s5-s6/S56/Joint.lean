import S56.Cut

/-!
# AIM 397, Lemma 5.1(3): the change of variables with the cut variables included
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

variable {n : ℕ}

/-! ## Geometry of the lengths -/

/-- The conditions satisfied by almost every `(θ, φ, r)`. -/
structure Good (S : Finset (Fin (n + 1))) (θ φ r : Fin (n + 1) → ℝ) : Prop where
  θ0 : ∀ i, 0 ≤ θ i
  θS : ∑ i ∈ S, θ i = 1
  φ0 : ∀ i, 0 ≤ φ i
  φS : ∑ i ∈ Sᶜ, φ i = 1
  r0 : ∀ i ∈ S, 0 < r i

variable {S : Finset (Fin (n + 1))} {θ φ r : Fin (n + 1) → ℝ}

lemma Good.div (h : Good S θ φ r) {i} (hi : i ∈ S) :
    0 ≤ θ i / (1 + r i) ∧ θ i / (1 + r i) ≤ θ i := by
  have := h.r0 i hi
  exact ⟨div_nonneg (h.θ0 i) (by linarith), div_le_self (h.θ0 i) (by linarith)⟩

lemma Good.Lam_nonneg (h : Good S θ φ r) : 0 ≤ Lam S θ r :=
  Finset.sum_nonneg fun _ hi => (h.div hi).1

lemma Good.Lam_le (h : Good S θ φ r) : Lam S θ r ≤ 1 :=
  h.θS ▸ Finset.sum_le_sum fun _ hi => (h.div hi).2

lemma Good.one_sub (h : Good S θ φ r) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 - v * Lam S θ r ∧ 1 - v * Lam S θ r ≤ 1 := by
  have h1 := h.Lam_nonneg
  have h2 := h.Lam_le
  constructor
  · nlinarith [hv.1, hv.2, mul_le_mul hv.2 h2 h1 zero_le_one]
  · nlinarith [mul_nonneg hv.1 h1]

lemma Good.len_nonneg (h : Good S θ φ r) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (i) :
    0 ≤ cutLen S θ φ r v i := by
  unfold cutLen
  split_ifs with hi
  · have := h.r0 i hi
    exact div_nonneg (mul_nonneg hv.1 (h.θ0 i)) (by linarith)
  · exact mul_nonneg (h.one_sub hv).1 (h.φ0 i)

lemma sum_cut (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ) :
    ∑ i, f i = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i := (Finset.sum_add_sum_compl S f).symm

lemma Good.len_sum (h : Good S θ φ r) (v : ℝ) : ∑ i, cutLen S θ φ r v i = 1 := by
  have e1 : ∑ i ∈ S, cutLen S θ φ r v i = v * Lam S θ r := by
    rw [Lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [cutLen, if_pos hi, mul_div_assoc]
  have e2 : ∑ i ∈ Sᶜ, cutLen S θ φ r v i = 1 - v * Lam S θ r := by
    refine Eq.trans ?_ ((Finset.mul_sum Sᶜ φ (1 - v * Lam S θ r)).symm.trans
      (by rw [h.φS, mul_one]))
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [cutLen, if_neg (Finset.mem_compl.1 hi)]
  rw [sum_cut S, e1, e2]; ring

/-- Partial sums of nonnegative lengths of total 1 lie in `[0,1]`. -/
lemma tail_mem {l : Fin (n + 1) → ℝ} (h0 : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1) (h : Fin n) :
    tail l h ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ => h0 i,
    h1 ▸ Finset.sum_le_univ_sum_of_nonneg h0⟩

lemma Good.tail_mem (h : Good S θ φ r) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    tail (cutLen S θ φ r v) i ∈ Icc (0 : ℝ) 1 :=
  S56.tail_mem (h.len_nonneg hv) (h.len_sum v) i

lemma Good.wgt (h : Good S θ φ r) {i} (hi : i ∈ S) : wgt r i = 1 / (1 + r i) := by
  rw [S56.wgt, max_eq_left (h.r0 i hi).le]

lemma Good.lam_eq (h : Good S θ φ r) : lam S (S56.wgt r) θ = Lam S θ r :=
  Finset.sum_congr rfl fun i hi => by rw [h.wgt hi]; ring

lemma Good.splitPt_eq (h : Good S θ φ r) (v : ℝ) :
    splitPt S (S56.wgt r) θ φ v = cutLen S θ φ r v := by
  ext i
  have hl : ∑ i ∈ S, S56.wgt r i * θ i = Lam S θ r := h.lam_eq
  by_cases hi : i ∈ S
  · rw [splitPt, Finset.piecewise_eq_of_mem _ _ _ hi, cutLen, if_pos hi, h.wgt hi]; ring
  · rw [splitPt, Finset.piecewise_eq_of_notMem _ _ _ hi, cutLen, if_neg hi, hl]

/-! ## The measures -/

/-- The measure over which `D_{n,S}` integrates. -/
noncomputable abbrev zeta (S : Finset (Fin (n + 1))) :
    Measure ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
  (simplex S).prod ((simplex Sᶜ).prod (cutMeasure S))

lemma Ker.finCut (h : Ker) (S : Finset (Fin (n + 1))) : IsFiniteMeasure (cutMeasure S) := by
  have := h.finRay S
  rw [h.cutMeasure_eq S]
  have hle : (ray S).withDensity (fun r => ENNReal.ofReal (∏ i ∈ S, wgt r i)) ≤ ray S := by
    conv_rhs => rw [← withDensity_one (μ := ray S)]
    refine withDensity_mono (.of_forall fun r => ?_)
    rw [Pi.one_apply, ENNReal.ofReal_le_one]
    exact Finset.prod_le_one (fun i _ => (wgt_pos r i).le) fun i _ => wgt_le r i
  exact isFiniteMeasure_of_le _ hle

lemma Ker.cut_pos (h : Ker) (S : Finset (Fin (n + 1))) :
    ∀ᵐ r ∂cutMeasure S, ∀ i ∈ S, 0 < r i := by
  rw [h.cutMeasure_eq S]
  exact (withDensity_absolutelyContinuous _ _).ae_le (h.ray_pos S)

lemma Ker.good (h : Ker) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    ∀ᵐ z ∂zeta S, Good S z.1 z.2.1 z.2.2 := by
  have := h.finCut S
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := simplex S)
    (ν := (simplex Sᶜ).prod (cutMeasure S))).ae (simplex_ae hS)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := simplex S)
    (ν := (simplex Sᶜ).prod (cutMeasure S))).ae
      ((Measure.quasiMeasurePreserving_fst (μ := simplex Sᶜ) (ν := cutMeasure S)).ae
        (simplex_ae hS'))
  have h3 := (Measure.quasiMeasurePreserving_snd (μ := simplex S)
    (ν := (simplex Sᶜ).prod (cutMeasure S))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := simplex Sᶜ) (ν := cutMeasure S)).ae
        (h.cut_pos S))
  filter_upwards [h1, h2, h3] with z a1 a2 a3
  exact ⟨a1.1, a1.2.2, a2.1, a2.2.2, a3⟩

/-- `v^{k-1}(1-vΛ)^{j-1}` on `vΛ < 1`. -/
noncomputable def jac1 (S : Finset (Fin (n + 1))) (w θ : Fin (n + 1) → ℝ) (v : ℝ) : ℝ :=
  if v * lam S w θ < 1 then v ^ (S.card - 1) * (1 - v * lam S w θ) ^ (Sᶜ.card - 1) else 0

lemma jac_eq (w θ : Fin (n + 1) → ℝ) (v : ℝ) :
    jac S Sᶜ w θ v = (∏ i ∈ S, w i) * jac1 S w θ v := by
  unfold jac jac1; split_ifs <;> simp

lemma measurable_jac1 (S : Finset (Fin (n + 1))) :
    Measurable fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      jac1 S z.1.1 z.1.2 z.2 := by
  have h1 : Measurable fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      z.2 * lam S z.1.1 z.1.2 := by unfold lam; fun_prop
  unfold jac1
  exact Measurable.ite (measurableSet_lt h1 measurable_const)
    ((measurable_snd.pow_const _).mul ((measurable_const.sub h1).pow_const _)) measurable_const

/-- The point `(l, r)` with variables `(θ, φ, r)` and `v`. -/
noncomputable def psi (S : Finset (Fin (n + 1)))
    (z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ) :
    (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (splitPt S (wgt z.1.2.2) z.1.1 z.1.2.1 z.2, z.1.2.2)

lemma measurable_psi (S : Finset (Fin (n + 1))) : Measurable (psi S) := by
  refine Measurable.prodMk ?_ (by fun_prop)
  have hw := measurable_wgt (n := n)
  exact (measurable_splitPt S).comp (by fun_prop : Measurable fun z :
    ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      (((wgt z.1.2.2, z.1.1), z.1.2.1), z.2))

lemma measurable_jacz (S : Finset (Fin (n + 1))) : Measurable fun z :
    ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      ENNReal.ofReal (jac1 S (wgt z.1.2.2) z.1.1 z.2) := by
  have hw := measurable_wgt (n := n)
  exact ((measurable_jac1 S).comp (by fun_prop : Measurable fun z :
    ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      ((wgt z.1.2.2, z.1.1), z.2))).ennreal_ofReal

/-- The change of variables of Lemma 5.1(3) as an equality of measures. -/
theorem Ker.joint (h : Ker) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    (simplex Finset.univ).prod (ray S) =
      (((zeta S).prod (volume.restrict (Ioi (0 : ℝ)))).withDensity fun z =>
        ENNReal.ofReal (jac1 S (wgt z.1.2.2) z.1.1 z.2)).map (psi S) := by
  have := h.finRay S
  have := h.finCut S
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  let Z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ → ENNReal := fun z =>
    ENNReal.ofReal (jac1 S (wgt z.1.2.2) z.1.1 z.2) * H (psi S z)
  have hZ : Measurable Z := (measurable_jacz S).mul (hH.comp (measurable_psi S))
  have hZ1 : Measurable fun z => ∫⁻ v in Ioi (0 : ℝ), Z (z, v) := hZ.lintegral_prod_right'
  have hZ2 : Measurable fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ), Z ((z.1, φ, z.2), v)) ∂simplex Sᶜ :=
    Measurable.lintegral_prod_right' (f := fun q : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
      (Fin (n + 1) → ℝ) => ∫⁻ v in Ioi (0 : ℝ), Z ((q.1.1, q.2, q.1.2), v))
      (hZ1.comp (by fun_prop))
  have hZ3 : Measurable fun r : Fin (n + 1) → ℝ =>
      ∫⁻ θ, ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ), Z ((θ, φ, r), v)) ∂simplex Sᶜ ∂simplex S :=
    Measurable.lintegral_prod_left' hZ2
  have hw : Measurable fun r : Fin (n + 1) → ℝ => ENNReal.ofReal (∏ i ∈ S, wgt r i) :=
    (Finset.measurable_prod _ fun i _ =>
      (measurable_pi_apply i).comp measurable_wgt).ennreal_ofReal
  have hR : ∫⁻ a, H a ∂(((zeta S).prod (volume.restrict (Ioi (0 : ℝ)))).withDensity fun z =>
        ENNReal.ofReal (jac1 S (wgt z.1.2.2) z.1.1 z.2)).map (psi S) =
      ∫⁻ r, ∫⁻ θ, ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ), Z ((θ, φ, r), v)) ∂simplex Sᶜ ∂simplex S
        ∂cutMeasure S := by
    have hHp : Measurable fun z => H (psi S z) := hH.comp (measurable_psi S)
    rw [lintegral_map hH (measurable_psi S),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_jacz S) hHp]
    change ∫⁻ z, Z z ∂_ = _
    rw [lintegral_prod _ hZ.aemeasurable, lintegral_prod _ hZ1.aemeasurable]
    have e : ∀ θ : Fin (n + 1) → ℝ, ∫⁻ y, (∫⁻ v in Ioi (0 : ℝ), Z ((θ, y), v))
        ∂(simplex Sᶜ).prod (cutMeasure S) =
        ∫⁻ r, ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ), Z ((θ, φ, r), v)) ∂simplex Sᶜ ∂cutMeasure S := fun θ =>
      lintegral_prod_symm' (fun y => ∫⁻ v in Ioi (0 : ℝ), Z ((θ, y), v))
        (hZ1.comp (by fun_prop))
    rw [lintegral_congr e]
    exact lintegral_lintegral_swap (f := fun θ r => ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ),
      Z ((θ, φ, r), v)) ∂simplex Sᶜ) hZ2.aemeasurable
  rw [hR, h.cutMeasure_eq S, lintegral_withDensity_eq_lintegral_mul _ hw hZ3,
    lintegral_prod_symm' _ hH]
  refine lintegral_congr fun r => ?_
  have hsplit := lintegral_simplex_split' hS hS' disjoint_compl_right (w := wgt r) (wgt_pos r)
    (G := fun l => H (l, r)) (hH.comp (by fun_prop))
  rw [Finset.union_compl] at hsplit
  rw [hsplit, Pi.mul_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun φ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  rw [jac_eq, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (wgt_pos r i).le), mul_assoc]
  rfl

end AIM397.S56
