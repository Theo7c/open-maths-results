import WidomTree.Circ
import WidomTree.Upper
import WidomTree.Lower

/-! The preimage of the segment has capacity one. -/

open Set Filter Topology Polynomial Metric MeasureTheory AddCircle

namespace WidomTree

/-- The points where `P` takes a value `t + t⁻¹` with `|t| = 1`, that is, a value in `[-2, 2]`. -/
def tree (P : ℂ[X]) : Set ℂ := {z | ∃ t : ℂ, ‖t‖ = 1 ∧ P.eval z = t + t⁻¹}

lemma two_bound {t : ℂ} (ht : ‖t‖ = 1) : ‖t + t⁻¹‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv, ht]; norm_num

lemma tree_bound {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ tree P, ‖z‖ ≤ B := by
  obtain ⟨B, h1, hB⟩ := root_bound hP hN (V := 1) (Y := 2) le_rfl
  refine ⟨B, h1, fun z ⟨t, ht, hz⟩ => hB 1 z (by simp) ?_⟩
  rw [hom_of_ne P one_ne_zero, one_pow, one_mul, div_one, hz]
  exact two_bound ht

/-- Monic polynomials of every degree with one common bound. -/
lemma exists_family {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ∃ q : ℂ[X], q.Monic ∧ q.natDegree = k ∧
      ∀ z ∈ tree P, ‖q.eval z‖ ≤ A := by
  obtain ⟨B, h1, hB⟩ := tree_bound hP hN
  have hB0 : 0 ≤ B := by linarith
  have hBN : 1 ≤ B ^ P.natDegree := one_le_pow₀ h1
  refine ⟨B ^ P.natDegree * 2, by linarith, fun k => ?_⟩
  have hr : k % P.natDegree < P.natDegree := Nat.mod_lt _ hN
  have hpow : ∀ z ∈ tree P, ‖z ^ (k % P.natDegree)‖ ≤ B ^ P.natDegree := fun z hz => by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hB z hz) _).trans (pow_le_pow_right₀ h1 hr.le)
  have hk := Nat.div_add_mod k P.natDegree
  rcases Nat.eq_zero_or_pos (k / P.natDegree) with h0 | h0
  · refine ⟨X ^ (k % P.natDegree), monic_X_pow _, ?_, fun z hz => ?_⟩
    · rw [natDegree_X_pow]; rw [h0, mul_zero, zero_add] at hk; exact hk
    · rw [eval_pow, eval_X]; have := hpow z hz; linarith
  · obtain ⟨T, hTd, hTc, hTe⟩ := exists_cheb (k / P.natDegree)
    have hTm : T.Monic := monic_of_natDegree_le_of_coeff_eq_one _ hTd (hTc h0)
    have hTn : T.natDegree = k / P.natDegree :=
      le_antisymm hTd (le_natDegree_of_ne_zero (by rw [hTc h0]; exact one_ne_zero))
    have hcm : (T.comp P).Monic := hTm.comp hP (by omega)
    refine ⟨X ^ (k % P.natDegree) * T.comp P, (monic_X_pow _).mul hcm, ?_, fun z hz => ?_⟩
    · rw [(monic_X_pow _).natDegree_mul hcm, natDegree_X_pow, natDegree_comp, hTn, mul_comm (k / _)]
      omega
    · rw [eval_mul, norm_mul, eval_pow, eval_X, eval_comp]
      refine mul_le_mul (hpow z hz) ?_ (norm_nonneg _) (by linarith)
      obtain ⟨t, ht, hz⟩ := hz
      have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; norm_num at ht
      rw [hz, hTe t ht0, inv_pow]
      exact two_bound (by rw [norm_pow, ht, one_pow])

lemma prod_dist {E : Set ℂ} {A : ℝ}
    (hA : ∀ k : ℕ, ∃ q : ℂ[X], q.Monic ∧ q.natDegree = k ∧ ∀ z ∈ E, ‖q.eval z‖ ≤ A) {N : ℕ}
    (z : Fin N → ℂ) (hz : ∀ i, z i ∈ E) :
    ∏ p ∈ Finset.univ.sigma (fun i : Fin N => Finset.Ioi i), ‖z p.1 - z p.2‖
      ≤ (N.factorial : ℝ) * A ^ N := by
  choose p hp hpd hb using fun k : Fin N => hA k
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z p hpd hp
  have h2 := Matrix.det_le (A := Matrix.of fun i j => (p j).eval (z i))
    (abv := NormedField.toAbsoluteValue ℂ) (x := A) (fun i j => hb j _ (hz i))
  rw [← h, Matrix.det_vandermonde, Fintype.card_fin, nsmul_eq_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  change _ = ‖(∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i) : ℂ)‖
  rw [Finset.prod_sigma, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]
  exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

/-- A bounded set carrying uniformly bounded monic polynomials of all degrees has capacity at
most one. -/
theorem cap_le {E : Set ℂ} {A B : ℝ} (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B) (hA1 : 1 ≤ A)
    (hA : ∀ k : ℕ, ∃ q : ℂ[X], q.Monic ∧ q.natDegree = k ∧ ∀ z ∈ E, ‖q.eval z‖ ≤ A) :
    RUBIN55.cap E ≤ 1 := by
  refine iSup_le fun μ => iSup_le fun hPr => iSup_le fun hnull => ?_
  have hμ : ∀ᵐ z ∂μ, z ∈ E := by rw [ae_iff]; exact hnull
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx1, hx⟩ := exists_between hcon
  have hxt : x ≠ ⊤ := (hx.trans_le le_top).ne
  have hxr : 1 < x.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hxt).2 hx1
  have hδ0 : 0 < Real.log x.toReal := Real.log_pos hxr
  have hδ : ∀ M : ℕ, Real.log x.toReal ≤ ∫ p, RUBIN55.ker M p ∂(μ.prod μ) := fun M => by
    have h2 := hx.le.trans (iInf_le _ M)
    rw [integral_prod _ (RUBIN55.integrable_ker hB h1 hμ M)]
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact (ENNReal.le_ofReal_iff_toReal_le hxt (Real.exp_pos _).le).1 h2
  set δ := Real.log x.toReal
  have hL0 : 0 ≤ Real.log A := Real.log_nonneg hA1
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 + 2 * Real.log A) / δ + 1)
  have hm0 : (1 : ℝ) < m := by
    have : 0 < (4 + 2 * Real.log A) / δ := by positivity
    linarith
  have hm1 : 4 + 2 * Real.log A < (m - 1) * δ := (div_lt_iff₀ hδ0).1 (by linarith)
  have h2 := RUBIN55.card_mul_le hB h1 hμ (N := m ^ 2) (fun z hz => prod_dist hA z hz) hδ
  have hf : (((m ^ 2).factorial : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) ^ (m ^ 2) := by
    exact_mod_cast Nat.factorial_le_pow (m ^ 2)
  have hA0 : 0 < A := by linarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hf (by positivity))
  have hmp : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by push_cast; positivity
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h3
  have h4 := RUBIN55.card_pairs (m ^ 2)
  have hlog : Real.log ((m ^ 2 : ℕ) : ℝ) ≤ 2 * m := by
    push_cast
    rw [Real.log_pow]; push_cast
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)
    linarith
  set S : ℝ := ((Finset.univ.sigma (fun i : Fin (m ^ 2) => Finset.Ioi i)).card : ℝ)
  set K : ℝ := ((m ^ 2 : ℕ) : ℝ) with hK
  have h5 : K * ((K - 1) * δ) ≤ K * (2 * (2 * m + Real.log A)) := by
    have e1 : K * ((K - 1) * δ) = 2 * (S * δ) := by
      calc K * ((K - 1) * δ) = (K * (K - 1)) * δ := by ring
        _ = 2 * (S * δ) := by rw [← h4]; ring
    have e2 := mul_le_mul_of_nonneg_left hlog hmp.le
    rw [e1]; linarith
  have h6 := le_of_mul_le_mul_left h5 hmp
  have h7 : K = (m : ℝ) ^ 2 := by rw [hK]; push_cast; rfl
  rw [h7] at h6
  nlinarith

/-- The logarithm of the distance to a point of the circle has mean zero. -/
lemma log_int {a : ℂ} (ha : ‖a‖ = 1) : Integrable (fun θ => Real.log ‖e θ - a‖) mu ∧
    ∫ θ, Real.log ‖e θ - a‖ ∂mu = 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hm : Measurable fun θ : Tor => Real.log ‖e θ - a‖ :=
    Real.measurable_log.comp (e_cont.measurable.sub_const a).norm
  have hpt : ∀ x : ℝ, circleMap 0 1 x = e (x : Tor) := fun x => by simp [circleMap, e_coe]
  constructor
  · have h1 : CircleIntegrable (fun z => Real.log ‖z - a‖) 0 1 :=
      circleIntegrable_log_norm_sub_const 1
    have h2 : IntervalIntegrable (fun x : ℝ => Real.log ‖e (x : Tor) - a‖) volume 0 (2 * Real.pi) := by
      have : IntervalIntegrable (fun x : ℝ => Real.log ‖circleMap 0 1 x - a‖) volume 0
        (2 * Real.pi) := h1
      simpa only [hpt] using this
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at h2
    have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    rw [zero_add] at hmp
    have h3 : Integrable (fun θ : Tor => Real.log ‖e θ - a‖) volume :=
      (hmp.integrable_comp hm.aestronglyMeasurable).1 h2
    rw [volume_eq_smul_haarAddCircle] at h3
    exact (integrable_smul_measure (by simpa using hT) ENNReal.ofReal_ne_top).1 h3
  · have h1 : Real.circleAverage (fun z => Real.log ‖z - a‖) 0 1 = Real.log 1 :=
      circleAverage_log_norm_sub_const_of_mem_closedBall (by simp [ha])
    rw [Real.circleAverage_def, Real.log_one] at h1
    simp only [hpt] at h1
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    exact h1

lemma e_nsmul (n : ℕ) (θ : Tor) : e ((n : ℤ) • θ) = e θ ^ n := by
  rw [e, toCircle_zsmul, zpow_natCast, Circle.coe_pow]; rfl

namespace Dat
variable {P : ℂ[X]} (D : Dat P)

lemma z_mem {θ : Tor} (h : θ ∈ D.reg2) : D.z θ ∈ tree P :=
  ⟨e θ ^ P.natDegree, by rw [norm_pow, e_norm, one_pow], D.z_eq h⟩

/-- Product of the distances to the points over one value. -/
lemma fibre {θ : Tor} (h : θ ∈ D.reg2) {cc : ℂ → Tor} (hcc : ∀ ω ∈ U P, e (cc ω) = ω) {w t : ℂ}
    (ht : t ≠ 0) (hw : P.eval w = t + t⁻¹) :
    ∏ ω ∈ U P, ‖w - D.z (cc ω + θ)‖ = ‖e θ ^ P.natDegree - t‖ * ‖e θ ^ P.natDegree - t⁻¹‖ := by
  have h1 := congrArg norm (D.hom_factor h.1 (w * e θ))
  have e1 : ∀ ω ∈ U P, ‖w * e θ - D.x ω (e θ)‖ = ‖w - D.z (cc ω + θ)‖ := fun ω hω => by
    have h0 := D.root_ne (D.mem_U.1 hω)
    have h2 := e_ne θ
    have : w * e θ - D.x ω (e θ) = (w - D.z (cc ω + θ)) * e θ := by
      rw [z, e_add, hcc ω hω, x]; field_simp
    rw [this, norm_mul, e_norm, mul_one]
  rw [norm_prod, Finset.prod_congr rfl e1, hom_mul, hw] at h1
  rw [← h1, ← norm_mul, ← norm_neg]
  congr 1
  rw [mul_comm 2, pow_mul]
  field_simp
  ring

lemma reg2_rot {θ c : Tor} (hc : e c ∈ U P) (h : θ ∈ D.reg2) : c + θ ∈ D.reg2 := by
  have hc1 := D.mem_U.1 hc
  refine ⟨?_, ?_⟩
  · rw [e_add]; exact D.dom_rot hc1 h.1
  · rw [e_add, mul_inv]; exact D.dom_rot (by rw [inv_pow, hc1, inv_one]) h.2

/-- The potential of the image of Haar measure is nonnegative on the tree. -/
lemma potential {y : Tor → ℂ} (hy : Measurable y) (hyz : ∀ θ ∈ D.reg2, y θ = D.z θ) {B : ℝ}
    (hyB : ∀ θ, ‖y θ‖ ≤ B) {w : ℂ} (hw : w ∈ tree P) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ ∫ θ, Real.log (max ‖w - y θ‖ δ) ∂mu := by
  classical
  obtain ⟨t, ht, hwt⟩ := hw
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; norm_num at ht
  have hcc' : ∀ ω : ℂ, ∃ c : Tor, ω ∈ U P → e c = ω := fun ω => by
    by_cases h : ω ∈ U P
    · obtain ⟨c, hc⟩ := e_surj (D.norm_root (D.mem_U.1 h)); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose cc hcc using hcc'
  set g : Tor → ℝ := fun θ => Real.log (max ‖w - y θ‖ δ) with hg
  have hgm : Measurable g :=
    Real.measurable_log.comp ((measurable_const.sub hy).norm.max measurable_const)
  have hgi : Integrable g mu := by
    refine Integrable.of_bound hgm.aestronglyMeasurable
      (|Real.log δ| + |Real.log (max (‖w‖ + B) δ)|) (.of_forall fun θ => ?_)
    have h1 : Real.log δ ≤ g θ := Real.log_le_log hδ (le_max_right _ _)
    have h2 : g θ ≤ Real.log (max (‖w‖ + B) δ) := by
      refine Real.log_le_log (lt_max_of_lt_right hδ) (max_le_max ?_ le_rfl)
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hyB θ))
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log (max (‖w‖ + B) δ))]
    · linarith [le_abs_self (Real.log (max (‖w‖ + B) δ)), abs_nonneg (Real.log δ)]
  have hsum : ∫ θ, ∑ ω ∈ U P, g (cc ω + θ) ∂mu = P.natDegree * ∫ θ, g θ ∂mu := by
    rw [integral_finsetSum _ fun ω _ => hgi.comp_add_left (cc ω)]
    simp only [integral_add_left_eq_self]
    rw [Finset.sum_const, D.card_U, nsmul_eq_mul]
  have hN0 : ((P.natDegree : ℕ) : ℤ) ≠ 0 := by exact_mod_cast D.ne0
  have hmp : MeasurePreserving (fun θ : Tor => ((P.natDegree : ℕ) : ℤ) • θ) mu mu :=
    Measure.measurePreserving_zsmul mu hN0
  have hz : ∀ a : ℂ, ‖a‖ = 1 → Integrable (fun θ => Real.log ‖e θ ^ P.natDegree - a‖) mu ∧
      ∫ θ, Real.log ‖e θ ^ P.natDegree - a‖ ∂mu = 0 := fun a ha => by
    obtain ⟨h1, h2⟩ := log_int ha
    have hm : Measurable fun θ : Tor => Real.log ‖e θ - a‖ :=
      Real.measurable_log.comp (e_cont.measurable.sub_const a).norm
    have h3 := integral_map (μ := mu) hmp.measurable.aemeasurable
      (f := fun θ => Real.log ‖e θ - a‖) hm.aestronglyMeasurable
    rw [hmp.map_eq, h2] at h3
    simp only [← e_nsmul]
    exact ⟨(hmp.integrable_comp hm.aestronglyMeasurable).2 h1, h3.symm⟩
  have ht' : ‖t⁻¹‖ = 1 := by rw [norm_inv, ht, inv_one]
  obtain ⟨i1, z1⟩ := hz t ht
  obtain ⟨i2, z2⟩ := hz t⁻¹ ht'
  have hne : ∀ a : ℂ, ∀ᵐ θ ∂mu, e θ ^ P.natDegree - a ≠ 0 := fun a => by
    refine measure_mono_null (fun θ hθ => ?_)
      (finite_null (S := ((nthRoots P.natDegree a).toFinset : Set ℂ)) (Finset.finite_toSet _))
    have h : ¬ (e θ ^ P.natDegree - a ≠ 0) := hθ
    rw [not_not, sub_eq_zero] at h
    rw [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots (by have := D.one_le; omega)]
    exact h
  have hle : ∫ θ, (Real.log ‖e θ ^ P.natDegree - t‖ + Real.log ‖e θ ^ P.natDegree - t⁻¹‖) ∂mu
      ≤ ∫ θ, ∑ ω ∈ U P, g (cc ω + θ) ∂mu := by
    refine integral_mono_ae (i1.add i2)
      (integrable_finsetSum _ fun ω _ => hgi.comp_add_left (cc ω)) ?_
    filter_upwards [D.ae_reg2, hne t, hne t⁻¹] with θ h h1 h2
    have hf := D.fibre h hcc ht0 hwt
    have h1' := norm_ne_zero_iff.2 h1
    have h2' := norm_ne_zero_iff.2 h2
    have hp : ∀ ω ∈ U P, ‖w - D.z (cc ω + θ)‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.1 (by rw [hf]; exact mul_ne_zero h1' h2')
    change Real.log _ + Real.log _ ≤ _
    rw [← Real.log_mul h1' h2', ← hf, Real.log_prod hp]
    refine Finset.sum_le_sum fun ω hω => ?_
    have h3 := hyz _ (D.reg2_rot (c := cc ω) (by rw [hcc ω hω]; exact hω) h)
    simp only [hg, h3]
    exact Real.log_le_log ((norm_nonneg _).lt_of_ne' (hp ω hω)) (le_max_left _ _)
  rw [integral_add i1 i2, z1, z2, add_zero, hsum] at hle
  have hN : (0 : ℝ) < P.natDegree := by exact_mod_cast D.one_le
  exact nonneg_of_mul_nonneg_right hle hN

include D in
theorem one_le_cap : 1 ≤ RUBIN55.cap (tree P) := by
  classical
  obtain ⟨B, h1, hB⟩ := tree_bound D.monic D.one_le
  obtain ⟨θ0, hθ0⟩ := D.ae_reg2.exists
  let y : Tor → ℂ := fun θ => if θ ∈ D.reg2 then D.z θ else D.z θ0
  have hy : Measurable y :=
    ContinuousOn.measurable_piecewise D.z_cont continuousOn_const D.reg2_open.measurableSet
  have hyE : ∀ θ, y θ ∈ tree P := fun θ => by
    by_cases h : θ ∈ D.reg2
    · simp only [y, h, ite_true]; exact D.z_mem h
    · simp only [y, h, ite_false]; exact D.z_mem hθ0
  have hyz : ∀ θ ∈ D.reg2, y θ = D.z θ := fun θ h => by simp only [y, h, ite_true]
  set ν := mu.map y
  have hνP : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  have hEm : MeasurableSet (tree P) := by
    have : tree P = (fun z => P.eval z) ⁻¹' ((fun t : ℂ => t + t⁻¹) '' sphere 0 1) := by
      ext z
      simp only [tree, mem_ofPred_eq, mem_preimage, mem_image, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨t, h, h'⟩ => ⟨t, h, h'.symm⟩, fun ⟨t, h, h'⟩ => ⟨t, h, h'.symm⟩⟩
    rw [this]
    refine P.continuous.measurable (IsCompact.measurableSet ?_)
    refine (isCompact_sphere 0 1).image_of_continuousOn (continuousOn_id.add ?_)
    exact continuousOn_id.inv₀ fun t ht h => by
      have h' : t = 0 := h
      rw [h'] at ht; simp at ht
  have hνnull : ν (tree P)ᶜ = 0 := by
    rw [Measure.map_apply hy hEm.compl]
    have : y ⁻¹' (tree P)ᶜ = ∅ := by
      ext θ; simp [hyE θ]
    rw [this, measure_empty]
  refine le_trans ?_ (le_iSup_of_le ν (le_iSup_of_le hνP (le_iSup_of_le hνnull le_rfl)))
  refine le_iInf fun M => ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  have hν : ∀ᵐ z ∂ν, z ∈ tree P := by rw [ae_iff]; exact hνnull
  refine integral_nonneg_of_ae ?_
  filter_upwards [hν] with w hw
  have hm : Measurable fun x : ℂ => Real.log (max ‖w - x‖ (Real.exp (-(M : ℝ)))) := by fun_prop
  change (0 : ℝ) ≤ ∫ x, Real.log (max ‖w - x‖ (Real.exp (-(M : ℝ)))) ∂ν
  rw [integral_map hy.aemeasurable hm.aestronglyMeasurable]
  exact D.potential hy hyz (fun θ => hB _ (hyE θ)) hw (Real.exp_pos _)

include D in
theorem cap_eq_one : RUBIN55.cap (tree P) = 1 := by
  obtain ⟨B, h1, hB⟩ := tree_bound D.monic D.one_le
  obtain ⟨A, hA1, hA⟩ := exists_family D.monic D.one_le
  exact le_antisymm (cap_le hB h1 hA1 hA) D.one_le_cap

end Dat
end WidomTree
