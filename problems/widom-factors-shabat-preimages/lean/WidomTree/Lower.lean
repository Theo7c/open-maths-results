import WidomTree.Circ

/-! Lower bound. Almost every point of the tree is reached from two points of the circle, `v` and
`ω / v` with `ω` an `N`-th root of unity. The circle splits into the sets where `ω` is constant, and
a kernel of odd frequencies averaged over each pair gives the factor `2`. -/

open Set Filter Topology Polynomial Metric MeasureTheory AddCircle

namespace WidomTree
namespace Dat
variable {P : ℂ[X]} (D : Dat P)

/-- Points of the circle where both `v` and `1 / v` are regular. -/
def reg2 : Set Tor := {θ | e θ ∈ D.dom ∧ (e θ)⁻¹ ∈ D.dom}

/-- The point of the tree reached from `v`. -/
noncomputable def z (θ : Tor) : ℂ := D.χ (e θ) / e θ

lemma bad_finite : {v : ℂ | ∃ j, D.κ j * v ^ P.natDegree = 1}.Finite := by
  classical
  have : {v : ℂ | ∃ j, D.κ j * v ^ P.natDegree = 1}
      ⊆ ⋃ j, ((nthRoots P.natDegree (D.κ j)⁻¹).toFinset : Set ℂ) := by
    rintro v ⟨j, hj⟩
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots (by have := D.one_le; omega)]
    exact eq_inv_of_mul_eq_one_right hj
  exact (finite_iUnion fun j => Finset.finite_toSet _).subset this

lemma dom_open : IsOpen {v : ℂ | ∀ j, D.κ j * v ^ P.natDegree ≠ 1} := by
  have : {v : ℂ | ∀ j, D.κ j * v ^ P.natDegree ≠ 1} = {v : ℂ | ∃ j, D.κ j * v ^ P.natDegree = 1}ᶜ := by
    ext v; simp
  rw [this]; exact D.bad_finite.isClosed.isOpen_compl

lemma e_mem {θ : Tor} : e θ ∈ D.dom ↔ ∀ j, D.κ j * e θ ^ P.natDegree ≠ 1 :=
  ⟨fun h => h.2, fun h => ⟨(e_norm θ).le, h⟩⟩

lemma e_inv_mem {θ : Tor} : (e θ)⁻¹ ∈ D.dom ↔ ∀ j, D.κ j * (e θ)⁻¹ ^ P.natDegree ≠ 1 := by
  rw [← e_neg]; exact D.e_mem

lemma reg2_open : IsOpen D.reg2 := by
  have h1 : IsOpen {θ : Tor | e θ ∈ D.dom} := by
    simp only [D.e_mem]; exact D.dom_open.preimage e_cont
  have h2 : IsOpen {θ : Tor | (e θ)⁻¹ ∈ D.dom} := by
    have : {θ : Tor | (e θ)⁻¹ ∈ D.dom} = (fun θ => -θ) ⁻¹' {θ : Tor | e θ ∈ D.dom} := by
      ext θ; simp [e_neg]
    rw [this]; exact h1.preimage continuous_neg
  exact h1.inter h2

lemma ae_dom : ∀ᵐ θ ∂mu, e θ ∈ D.dom := by
  refine measure_mono_null (fun θ hθ => ?_) (finite_null D.bad_finite)
  have h : ¬ e θ ∈ D.dom := hθ
  rw [D.e_mem] at h; push Not at h; exact h

lemma ae_reg2 : ∀ᵐ θ ∂mu, θ ∈ D.reg2 := by
  have hm : MeasurePreserving (fun θ : Tor => -θ) mu mu := Measure.measurePreserving_neg mu
  have h2 : ∀ᵐ θ ∂mu, e (-θ) ∈ D.dom :=
    hm.quasiMeasurePreserving.ae (p := fun θ => e θ ∈ D.dom) D.ae_dom
  filter_upwards [D.ae_dom, h2] with θ h h'
  rw [e_neg] at h'
  exact ⟨h, h'⟩

lemma reg2_refl {θ c : Tor} (hc : e c ∈ U P) (h : θ ∈ D.reg2) : c - θ ∈ D.reg2 := by
  have hc1 := D.mem_U.1 hc
  refine ⟨?_, ?_⟩
  · rw [e_sub]; exact D.dom_rot hc1 h.2
  · rw [e_sub, mul_inv, inv_inv]; exact D.dom_rot (by rw [inv_pow, hc1, inv_one]) h.1

lemma z_eq {θ : Tor} (h : θ ∈ D.reg2) : P.eval (D.z θ) = e θ ^ P.natDegree + (e θ ^ P.natDegree)⁻¹ := by
  have h1 : Sol P (e θ) (D.χ (e θ)) := D.sol _ h.1.1 h.1.2
  rw [Sol, hom_of_ne P (e_ne θ)] at h1
  have h2 := pow_ne_zero P.natDegree (e_ne θ)
  have h3 : P.eval (D.z θ) = (1 + e θ ^ (2 * P.natDegree)) / e θ ^ P.natDegree := by
    rw [← h1, z]; field_simp
  rw [h3]; field_simp; ring

/-- The partner of a regular point. -/
lemma exists_partner {θ : Tor} (h : θ ∈ D.reg2) :
    ∃ c : Tor, e c ∈ U P ∧ D.z (c - θ) = D.z θ := by
  have hs : Sol P (e θ)⁻¹ (D.z θ * (e θ)⁻¹) := by
    rw [Sol, hom_mul, D.z_eq h]
    have := pow_ne_zero P.natDegree (e_ne θ)
    rw [mul_comm 2, pow_mul, inv_pow]; field_simp
  have h1 := D.hom_factor h.2 (D.z θ * (e θ)⁻¹)
  rw [hs, sub_self] at h1
  obtain ⟨ω, hω, h2⟩ := Finset.prod_eq_zero_iff.1 h1.symm
  obtain ⟨c, hc⟩ := e_surj (D.norm_root (D.mem_U.1 hω))
  refine ⟨c, by rw [hc]; exact hω, ?_⟩
  have h3 := sub_eq_zero.1 h2
  rw [z, e_sub, hc]
  rw [x] at h3
  have h4 := D.root_ne (D.mem_U.1 hω)
  have h5 := e_ne θ
  calc D.χ (ω * (e θ)⁻¹) / (ω * (e θ)⁻¹) = (ω⁻¹ * D.χ (ω * (e θ)⁻¹)) * e θ := by field_simp
    _ = D.z θ := by rw [← h3]; field_simp

lemma partner_unique {θ c c' : Tor} (h : θ ∈ D.reg2) (hc : e c ∈ U P) (hc' : e c' ∈ U P)
    (h1 : D.z (c - θ) = D.z (c' - θ)) : e c = e c' := by
  refine D.x_inj (v := (e θ)⁻¹) (D.mem_U.1 hc) (D.mem_U.1 hc') h.2 ?_
  rw [z, z, e_sub, e_sub] at h1
  have h4 := e_ne c; have h4' := e_ne c'
  have h5 := e_ne θ
  simp only [x]
  calc (e c)⁻¹ * D.χ (e c * (e θ)⁻¹) = D.χ (e c * (e θ)⁻¹) / (e c * (e θ)⁻¹) * (e θ)⁻¹ := by field_simp
    _ = _ := by rw [h1]; field_simp

/-- The part of the circle where the partner of `θ` is `c - θ`. -/
def arc (c : Tor) : Set Tor := {θ | θ ∈ D.reg2 ∧ D.z (c - θ) = D.z θ}

lemma z_cont : ContinuousOn D.z D.reg2 :=
  (D.cont.comp e_cont.continuousOn fun _ h => h.1).div e_cont.continuousOn fun θ _ => e_ne θ

lemma arc_meas {c : Tor} (hc : e c ∈ U P) : MeasurableSet (D.arc c) := by
  classical
  have hm := D.reg2_open.measurableSet
  let y : Tor → ℂ := fun θ => if θ ∈ D.reg2 then D.z θ else 0
  have hy : Measurable y :=
    ContinuousOn.measurable_piecewise D.z_cont continuousOn_const hm
  have : D.arc c = D.reg2 ∩ {θ | y (c - θ) = y θ} := by
    ext θ
    refine and_congr_right fun h => ?_
    simp only [y, mem_ofPred_eq, h, D.reg2_refl hc h, ite_true]
  rw [this]
  exact hm.inter (measurableSet_eq_fun (hy.comp (measurable_const.sub measurable_id)) hy)

lemma arc_refl {θ c : Tor} (hc : e c ∈ U P) : c - θ ∈ D.arc c ↔ θ ∈ D.arc c := by
  have key : ∀ θ, θ ∈ D.arc c → c - θ ∈ D.arc c := fun θ h =>
    ⟨D.reg2_refl hc h.1, by rw [sub_sub_cancel]; exact h.2.symm⟩
  exact ⟨fun h => by simpa using key _ h, key θ⟩

/-- `Q` on the tree, read on the circle. -/
noncomputable def F (Q : ℂ[X]) (θ : Tor) : ℂ := D.reg2.indicator (fun θ => Q.eval (D.z θ)) θ

lemma F_meas (Q : ℂ[X]) : Measurable (D.F Q) := by
  classical
  have := ContinuousOn.measurable_piecewise (s := D.reg2) (g := fun _ => (0 : ℂ))
    (Q.continuous.comp_continuousOn D.z_cont) continuousOn_const D.reg2_open.measurableSet
  convert! this using 1

lemma F_bound {Q : ℂ[X]} {B : ℝ} (hB : ∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B)
    (θ : Tor) (hB0 : 0 ≤ B) : ‖D.F Q θ‖ ≤ B := by
  by_cases h : θ ∈ D.reg2
  · rw [F, indicator_of_mem h]
    exact hB _ (e θ ^ P.natDegree) (by rw [norm_pow, e_norm, one_pow]) (D.z_eq h)
  · rw [F, indicator_of_notMem h, norm_zero]; exact hB0

/-- Moments of `Q` on the circle. -/
lemma F_moment {Q : ℂ[X]} (hQ : Q.Monic) (k : ℕ) :
    ∫ θ, D.F Q θ * e θ ^ (Q.natDegree + k) ∂mu = if k = 0 then 1 else 0 := by
  let f : ℂ → ℂ := fun v => hom Q v (D.χ v) * v ^ k
  have hcont : ContinuousOn f D.dom :=
    ((continuous_hom Q).comp_continuousOn (continuousOn_id.prodMk D.cont)).mul (by fun_prop)
  have hχd : DifferentiableOn ℂ D.χ (ball 0 1) :=
    sol_diff isOpen_ball (D.ball_sub.trans D.dom_good) (D.cont.mono D.ball_sub)
      fun v hv => D.sol v (D.ball_sub hv).1 (D.ball_sub hv).2
  have hdiff : DifferentiableOn ℂ f (ball 0 1) := by
    refine DifferentiableOn.mul ?_ (by fun_prop)
    exact ((contDiff_hom Q).differentiable (by simp)).comp_differentiableOn
      (differentiableOn_id.prodMk hχd)
  obtain ⟨B, -, hB⟩ := D.exists_bound
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) B)
    ).exists_bound_of_continuousOn (continuous_hom Q).continuousOn
  have hbd : ∀ v ∈ D.dom, ‖f v‖ ≤ K := fun v hv => by
    have h1 := hK (v, D.χ v) ⟨by simpa using hv.1, by simpa using hB v _ hv.1 (D.sol v hv.1 hv.2)⟩
    simp only [f]
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv.1)).trans h1
  have hm := mean D.ball_sub hdiff hcont hbd D.ae_dom
  have h0 : f 0 = if k = 0 then 1 else 0 := by
    simp only [f, hom_zero hQ, D.zero, one_pow, one_mul]
    split_ifs with h
    · simp [h]
    · exact zero_pow h
  rw [← h0, ← hm]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_reg2] with θ hθ
  rw [F, indicator_of_mem hθ]
  simp only [f]
  rw [hom_of_ne Q (e_ne θ), z, pow_add]; ring

lemma F_int {Q : ℂ[X]} {B : ℝ} (hB : ∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B)
    (hB0 : 0 ≤ B) {h : Tor → ℂ} (hh : Integrable h mu) :
    Integrable (fun θ => D.F Q θ * h θ) mu :=
  hh.bdd_mul (D.F_meas Q).aestronglyMeasurable (.of_forall fun θ => D.F_bound hB θ hB0)

/-- Higher moments over a fixed set are small. -/
lemma small_moment {A : Set Tor} (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ (Q : ℂ[X]) (B : ℝ), Q.Monic → 0 ≤ B →
      (∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B) →
      ∀ k : ℕ, K ≤ k → ‖∫ θ in A, D.F Q θ * e θ ^ (Q.natDegree + k) ∂mu‖ ≤ B * η := by
  have hi : Integrable (A.indicator fun _ => (1 : ℂ)) mu := (integrable_const _).indicator hA
  obtain ⟨g, hg, hgη⟩ := exists_trig hi hη
  have ci : ∀ g : C(Tor, ℂ), ∀ m : ℕ, Integrable (fun θ => e θ ^ m * g θ) mu := fun g m =>
    ((e_cont.pow m).mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have key : ∃ K : ℕ, ∀ (Q : ℂ[X]) (B : ℝ), Q.Monic → 0 ≤ B →
      (∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B) →
      ∀ k : ℕ, K ≤ k → ∫ θ, D.F Q θ * (e θ ^ (Q.natDegree + k) * g θ) ∂mu = 0 := by
    clear hgη
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨j.natAbs + 1, fun Q B hQ _ _ k hk => ?_⟩
      obtain ⟨l, hl⟩ : ∃ l : ℕ, (k : ℤ) + j = l := ⟨(k + j).toNat, by omega⟩
      have hl0 : l ≠ 0 := by omega
      have := D.F_moment hQ l
      rw [ite_eq_right hl0] at this
      rw [← this]
      refine integral_congr_ae (.of_forall fun θ => ?_)
      simp only [fourier_eq]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (e_ne _)]
      congr 2; push_cast; omega
    | zero => exact ⟨0, fun Q B _ _ _ k _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨K1, h1⟩ := hx
      obtain ⟨K2, h2⟩ := hy
      refine ⟨K1 + K2, fun Q B hQ hB0 hB k hk => ?_⟩
      simp only [ContinuousMap.add_apply, mul_add]
      rw [integral_add (D.F_int hB hB0 (ci x _)) (D.F_int hB hB0 (ci y _)),
        h1 Q B hQ hB0 hB k (by omega), h2 Q B hQ hB0 hB k (by omega), add_zero]
    | smul a x _ hx =>
      obtain ⟨K1, h1⟩ := hx
      refine ⟨K1, fun Q B hQ hB0 hB k hk => ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ a]
      rw [integral_const_mul, h1 Q B hQ hB0 hB k hk, mul_zero]
  obtain ⟨K, hK⟩ := key
  refine ⟨K, fun Q B hQ hB0 hB k hk => ?_⟩
  set m := Q.natDegree + k with hm
  have i1 : Integrable (fun θ => e θ ^ m * A.indicator (fun _ => (1 : ℂ)) θ) mu := by
    refine hi.bdd_mul (c := 1) (e_cont.pow m).aestronglyMeasurable (.of_forall fun θ => ?_)
    rw [norm_pow, e_norm, one_pow]
  have h1 : ∫ θ in A, D.F Q θ * e θ ^ m ∂mu
      = ∫ θ, D.F Q θ * (e θ ^ m * (A.indicator (fun _ => (1 : ℂ)) θ - g θ)) ∂mu := by
    simp only [mul_sub]
    rw [integral_sub (D.F_int hB hB0 i1) (D.F_int hB hB0 (ci g m)), hK Q B hQ hB0 hB k hk, sub_zero,
      ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    by_cases h : θ ∈ A <;> simp [h]
  rw [h1]
  have gi : Integrable (fun θ => ‖A.indicator (fun _ => (1 : ℂ)) θ - g θ‖) mu :=
    (hi.sub (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).norm
  refine (norm_integral_le_of_norm_le (gi.const_mul B) (.of_forall fun θ => ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_pow, e_norm, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (D.F_bound hB θ hB0) (norm_nonneg _)
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hgη hB0

/-- Reflection invariance on an arc. -/
lemma arc_integral {c : Tor} (hc : e c ∈ U P) (g : Tor → ℂ) :
    ∫ θ in D.arc c, g (c - θ) ∂mu = ∫ θ in D.arc c, g θ ∂mu := by
  rw [← integral_indicator (D.arc_meas hc), ← integral_indicator (D.arc_meas hc),
    ← integral_sub_left_eq_self ((D.arc c).indicator g) mu c]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  by_cases h : θ ∈ D.arc c
  · simp only [indicator_of_mem h, indicator_of_mem ((D.arc_refl hc).2 h)]
  · simp only [indicator_of_notMem h, indicator_of_notMem (mt (D.arc_refl hc).1 h)]

lemma F_refl {c θ : Tor} (hc : e c ∈ U P) (Q : ℂ[X]) (h : θ ∈ D.arc c) :
    D.F Q (c - θ) = D.F Q θ := by
  rw [F, F, indicator_of_mem h.1, indicator_of_mem (D.reg2_refl hc h.1), h.2]

lemma card_one (M : ℕ) : ((oddP M).filter fun p => p.1 - p.2 = 1).card = M - 1 := by
  have : (oddP M).filter (fun p => p.1 - p.2 = 1)
      = (Finset.range (M - 1)).image fun i => (i + 1, i) := by
    ext ⟨a, b⟩
    simp only [oddP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq, Nat.odd_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨b, by omega, by omega, rfl⟩
    · rintro ⟨i, h1, rfl, rfl⟩; omega
  rw [this, Finset.card_image_of_injective _ fun i j h => (Prod.mk.inj h).2, Finset.card_range]

lemma card_sub (M : ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    (((Finset.range M ×ˢ Finset.range M).filter p).card : ℝ) ≤ (M : ℝ) ^ 2 := by
  have := Finset.card_filter_le (Finset.range M ×ˢ Finset.range M) p
  rw [Finset.card_product, Finset.card_range] at this
  rw [sq]; exact_mod_cast this

/-- The kernel estimate on one arc. -/
lemma arc_bound {c : Tor} (hc : e c ∈ U P) (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ (Q : ℂ[X]) (B : ℝ), Q.Monic → 0 ≤ B →
      (∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B) → K ≤ Q.natDegree →
      ((M - 1 : ℕ) : ℝ) * ‖∫ θ in D.arc c, D.F Q θ * e θ ^ Q.natDegree ∂mu‖
        ≤ B * (M / 2 * mu.real (D.arc c) + 2 * M ^ 2 * η) := by
  classical
  have hA := D.arc_meas hc
  obtain ⟨K1, h1⟩ := D.small_moment hA hη
  obtain ⟨K2, h2⟩ := riemann hA hη
  refine ⟨K1 + K2 + 1, fun Q B hQ hB0 hB hn => ?_⟩
  set A := D.arc c with hAdef
  set n := Q.natDegree with hndef
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℂ, ‖σ‖ = 1 ∧ σ * σ = e c := by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (e c) (n := 2) (by norm_num)
    refine ⟨σ, ?_, by rw [← sq, hσ]⟩
    have : ‖σ‖ ^ 2 = 1 := by rw [← norm_pow, hσ, e_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hσ0 : σ ≠ 0 := fun h => by rw [h, norm_zero] at hσ1; norm_num at hσ1
  let q : Tor → ℂ := fun θ => (e θ * σ⁻¹) ^ n
  have hq1 : ∀ θ, ‖q θ‖ = 1 := fun θ => by simp [q, hσ1]
  have hqr : ∀ θ, q (c - θ) = (q θ)⁻¹ := fun θ => by
    simp only [q]
    rw [e_sub, ← hσ2, ← inv_pow]
    congr 1
    have := e_ne θ
    field_simp
  have hqc : Continuous q := (e_cont.mul continuous_const).pow n
  have ci : ∀ {g : Tor → ℂ}, Continuous g → Integrable g mu := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X : Tor → ℂ := fun θ => ∑ p ∈ oddP M, q θ ^ (p.1 - p.2)
  have hXc : Continuous X := continuous_finsetSum _ fun p _ => hqc.pow _
  have hXr : ∀ θ, X θ + X (c - θ) = ∑ p ∈ oddP M, (q θ ^ (p.1 - p.2) + (q θ)⁻¹ ^ (p.1 - p.2)) :=
    fun θ => by simp only [X, hqr, Finset.sum_add_distrib]
  -- upper estimate of the kernel integral
  have hup : ‖∫ θ in A, D.F Q θ * X θ ∂mu‖ ≤ B * (M / 2 * mu.real A + M ^ 2 * η / 2) := by
    have e1 : ∫ θ in A, D.F Q θ * X (c - θ) ∂mu = ∫ θ in A, D.F Q θ * X θ ∂mu := by
      rw [← D.arc_integral hc fun θ => D.F Q θ * X θ]
      refine setIntegral_congr_fun hA fun θ hθ => ?_
      simp only [D.F_refl hc Q hθ]
    have i1 : IntegrableOn (fun θ => D.F Q θ * X θ) A mu := (D.F_int hB hB0 (ci hXc)).integrableOn
    have i2 : IntegrableOn (fun θ => D.F Q θ * X (c - θ)) A mu :=
      (D.F_int hB hB0 (ci (hXc.comp (continuous_const.sub continuous_id)))).integrableOn
    have e2 : 2 * ∫ θ in A, D.F Q θ * X θ ∂mu = ∫ θ in A, D.F Q θ * (X θ + X (c - θ)) ∂mu := by
      simp only [mul_add]
      rw [integral_add i1 i2, e1]; ring
    let w : Tor → ℂ := fun θ => ∑ p ∈ evenP M, q θ ^ p.1 * (q θ)⁻¹ ^ p.2
    have hq0 : ∀ θ, q θ ≠ 0 := fun θ h => by have := hq1 θ; rw [h, norm_zero] at this; norm_num at this
    have hwc : Continuous w := continuous_finsetSum _ fun p _ =>
      (hqc.pow _).mul ((hqc.inv₀ hq0).pow _)
    have e3 : ‖∫ θ in A, D.F Q θ * (X θ + X (c - θ)) ∂mu‖ ≤ B * ‖∫ θ in A, w θ ∂mu‖ := by
      have hre : ∀ θ, w θ = ((w θ).re : ℂ) ∧ ‖X θ + X (c - θ)‖ ≤ (w θ).re := fun θ => by
        obtain ⟨r, hr, hr'⟩ := kernel M (hq1 θ)
        have : w θ = (r : ℂ) := hr
        rw [this, Complex.ofReal_re, hXr]; exact ⟨rfl, hr'⟩
      have e4 : ∫ θ in A, w θ ∂mu = ((∫ θ in A, (w θ).re ∂mu : ℝ) : ℂ) := by
        refine Eq.trans ?_ integral_ofReal
        exact integral_congr_ae (.of_forall fun θ => (hre θ).1)
      have i3 : IntegrableOn (fun θ => (w θ).re) A mu := (ci hwc).re.integrableOn
      refine (norm_integral_le_of_norm_le (i3.const_mul B) (.of_forall fun θ => ?_)).trans ?_
      · rw [norm_mul]
        exact mul_le_mul (D.F_bound hB θ hB0) (hre θ).2 (norm_nonneg _) hB0
      · rw [integral_const_mul, e4, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hB0
    have e5 : ‖∫ θ in A, w θ ∂mu‖ ≤ M * mu.real A + M ^ 2 * η := by
      simp only [w]
      have ii : ∀ p ∈ evenP M, Integrable (fun θ => q θ ^ p.1 * (q θ)⁻¹ ^ p.2) (mu.restrict A) :=
        fun p _ => (ci ((hqc.pow _).mul ((hqc.inv₀ hq0).pow _))).integrableOn
      rw [integral_finsetSum _ ii]
      have hterm : ∀ p ∈ evenP M, ‖∫ θ in A, q θ ^ p.1 * (q θ)⁻¹ ^ p.2 ∂mu‖
          ≤ (if p.1 = p.2 then mu.real A else 0) + η := fun p hp => by
        split_ifs with h
        · have : ∀ θ, q θ ^ p.1 * (q θ)⁻¹ ^ p.2 = 1 := fun θ => by
            rw [h, ← mul_pow, mul_inv_cancel₀ (hq0 θ), one_pow]
          simp only [this, setIntegral_const, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
            abs_of_nonneg measureReal_nonneg]
          linarith
        · set k : ℤ := (n : ℤ) * ((p.1 : ℤ) - p.2) with hk
          have e6 : ∀ θ, q θ ^ p.1 * (q θ)⁻¹ ^ p.2 = σ⁻¹ ^ k * e θ ^ k := fun θ => by
            have e7 : q θ ^ p.1 * (q θ)⁻¹ ^ p.2 = q θ ^ ((p.1 : ℤ) - p.2) := by
              rw [zpow_sub₀ (hq0 θ), zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
            have e8 : q θ ^ ((p.1 : ℤ) - p.2) = (e θ * σ⁻¹) ^ k := by
              rw [hk, zpow_mul, zpow_natCast]
            rw [e7, e8, mul_zpow, mul_comm]
          simp only [e6]
          rw [integral_const_mul, norm_mul, norm_zpow, norm_inv, hσ1, inv_one, one_zpow, one_mul,
            zero_add]
          refine h2 k ?_
          rw [hk, abs_mul]
          have a1 : (1 : ℤ) ≤ |(p.1 : ℤ) - p.2| := Int.one_le_abs (by omega)
          have a2 : (K2 : ℤ) ≤ |(n : ℤ)| := by rw [abs_of_nonneg (by positivity)]; omega
          nlinarith [abs_nonneg (n : ℤ)]
      refine (norm_sum_le_of_le _ hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have a1 : (((evenP M).filter fun p => p.1 = p.2).card : ℝ) ≤ M := by
        have : (evenP M).filter (fun p => p.1 = p.2) ⊆ (Finset.range M).image fun i => (i, i) := by
          rintro ⟨a, b⟩ h
          simp only [evenP, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
          exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 h.1.1.1, by rw [Prod.mk.injEq]; exact ⟨rfl, h.2⟩⟩
        have := (Finset.card_le_card this).trans Finset.card_image_le
        rw [Finset.card_range] at this; exact_mod_cast this
      have a2 := card_sub M fun p => Even (p.1 + p.2)
      exact add_le_add (mul_le_mul_of_nonneg_right a1 measureReal_nonneg)
        (mul_le_mul_of_nonneg_right a2 hη.le)
    have e7 : 2 * ‖∫ θ in A, D.F Q θ * X θ ∂mu‖ ≤ B * (M * mu.real A + M ^ 2 * η) := by
      have := e3.trans (mul_le_mul_of_nonneg_left e5 hB0)
      rwa [← e2, norm_mul, Complex.norm_ofNat] at this
    linarith
  -- the kernel integral is the wanted moment up to small terms
  have hsum : σ ^ n * ∫ θ in A, D.F Q θ * X θ ∂mu
      = ∑ p ∈ oddP M, σ ^ n * ∫ θ in A, D.F Q θ * q θ ^ (p.1 - p.2) ∂mu := by
    have ii : ∀ p ∈ oddP M, Integrable (fun θ => D.F Q θ * q θ ^ (p.1 - p.2)) (mu.restrict A) :=
      fun p _ => (D.F_int hB hB0 (ci (hqc.pow _))).integrableOn
    simp only [X, Finset.mul_sum]
    rw [integral_finsetSum _ ii, Finset.mul_sum]
  have hqd : ∀ (d : ℕ), σ ^ n * ∫ θ in A, D.F Q θ * q θ ^ d ∂mu
      = σ ^ n * σ⁻¹ ^ (n * d) * ∫ θ in A, D.F Q θ * e θ ^ (n * d) ∂mu := fun d => by
    rw [mul_assoc, ← integral_const_mul (σ⁻¹ ^ (n * d))]
    congr 1
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [q]
    rw [← pow_mul, mul_pow]; ring
  have hone : σ ^ n * ∫ θ in A, D.F Q θ * q θ ^ 1 ∂mu = ∫ θ in A, D.F Q θ * e θ ^ n ∂mu := by
    rw [hqd, mul_one, ← mul_pow, mul_inv_cancel₀ hσ0, one_pow, one_mul]
  have hbig : ∀ p ∈ (oddP M).filter (fun p => ¬ p.1 - p.2 = 1),
      ‖σ ^ n * ∫ θ in A, D.F Q θ * q θ ^ (p.1 - p.2) ∂mu‖ ≤ B * η := fun p hp => by
    simp only [oddP, Finset.mem_filter, Nat.odd_iff] at hp
    obtain ⟨m, hm⟩ : ∃ m, p.1 - p.2 = m + 2 := ⟨p.1 - p.2 - 2, by omega⟩
    rw [hqd, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hσ1, inv_one, one_pow, one_pow,
      one_mul, one_mul, hm, show n * (m + 2) = n + (n * m + n) by ring]
    exact h1 Q B hQ hB0 hB _ (by omega)
  have hlow : ((M - 1 : ℕ) : ℝ) * ‖∫ θ in A, D.F Q θ * e θ ^ n ∂mu‖
      ≤ ‖∫ θ in A, D.F Q θ * X θ ∂mu‖ + M ^ 2 * (B * η) := by
    rw [← Finset.sum_filter_add_sum_filter_not (oddP M) (fun p => p.1 - p.2 = 1)] at hsum
    have e1 : ∑ p ∈ (oddP M).filter (fun p => p.1 - p.2 = 1),
        σ ^ n * ∫ θ in A, D.F Q θ * q θ ^ (p.1 - p.2) ∂mu
        = ((M - 1 : ℕ) : ℂ) * ∫ θ in A, D.F Q θ * e θ ^ n ∂mu := by
      rw [← card_one M, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2, hone]
    rw [e1] at hsum
    have e2 := norm_sum_le_of_le _ hbig
    rw [Finset.sum_const, nsmul_eq_mul] at e2
    have e3 : (((oddP M).filter fun p => ¬ p.1 - p.2 = 1).card : ℝ) ≤ (M : ℝ) ^ 2 := by
      refine le_trans ?_ (card_sub M fun p => p.2 < p.1 ∧ Odd (p.1 - p.2))
      exact_mod_cast Finset.card_filter_le _ _
    have e4 := e2.trans (mul_le_mul_of_nonneg_right e3 (mul_nonneg hB0 hη.le))
    have e5 := norm_sub_le (σ ^ n * ∫ θ in A, D.F Q θ * X θ ∂mu)
      (∑ p ∈ (oddP M).filter (fun p => ¬ p.1 - p.2 = 1),
        σ ^ n * ∫ θ in A, D.F Q θ * q θ ^ (p.1 - p.2) ∂mu)
    rw [hsum, add_sub_cancel_right, ← hsum, norm_mul, norm_mul, norm_pow, hσ1, one_pow, one_mul,
      Complex.norm_natCast] at e5
    linarith
  nlinarith [hlow, hup, mul_nonneg (mul_nonneg (sq_nonneg (M : ℝ)) hB0) hη.le]

lemma arcs_cover {θ : Tor} (h : θ ∈ D.reg2) {cc : ℂ → Tor} (hcc : ∀ ω ∈ U P, e (cc ω) = ω) :
    ∃ ω ∈ U P, θ ∈ D.arc (cc ω) := by
  obtain ⟨c, hc, h1⟩ := D.exists_partner h
  have : cc (e c) = c := e_inj (hcc _ hc)
  exact ⟨e c, hc, h, by rw [this]; exact h1⟩

include D in
/-- **Lower bound.** -/
theorem lower {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (Q : ℂ[X]) (B : ℝ), Q.Monic → n0 ≤ Q.natDegree →
    (∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B) → 2 - ε ≤ B := by
  classical
  have hcc' : ∀ ω : ℂ, ∃ c : Tor, ω ∈ U P → e c = ω := fun ω => by
    by_cases h : ω ∈ U P
    · obtain ⟨c, hc⟩ := e_surj (D.norm_root (D.mem_U.1 h)); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose cc hcc using hcc'
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε + 4)
  have hM4 : (4 : ℝ) < M := by
    have : 0 < 4 / ε := by positivity
    linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hN0 : (0 : ℝ) < P.natDegree := by exact_mod_cast D.one_le
  set η : ℝ := 1 / (4 * M ^ 2 * P.natDegree) with hηdef
  have hη : 0 < η := by positivity
  have hK' : ∀ ω : ℂ, ∃ K : ℕ, ω ∈ U P → ∀ (Q : ℂ[X]) (B : ℝ), Q.Monic → 0 ≤ B →
      (∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ B) → K ≤ Q.natDegree →
      ((M - 1 : ℕ) : ℝ) * ‖∫ θ in D.arc (cc ω), D.F Q θ * e θ ^ Q.natDegree ∂mu‖
        ≤ B * (M / 2 * mu.real (D.arc (cc ω)) + 2 * M ^ 2 * η) := fun ω => by
    by_cases h : ω ∈ U P
    · obtain ⟨K, hK⟩ := D.arc_bound (c := cc ω) (by rw [hcc ω h]; exact h) M hη
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose K hK using hK'
  refine ⟨∑ ω ∈ U P, K ω, fun Q B hQ hn hB => ?_⟩
  have hB0 : 0 ≤ B := by
    obtain ⟨θ, hθ⟩ := D.ae_reg2.exists
    exact (norm_nonneg _).trans (hB _ _ (by rw [norm_pow, e_norm, one_pow]) (D.z_eq hθ))
  have hmeas : ∀ ω ∈ U P, MeasurableSet (D.arc (cc ω)) := fun ω h =>
    D.arc_meas (by rw [hcc ω h]; exact h)
  have hdis : Set.PairwiseDisjoint (U P : Set ℂ) fun ω => D.arc (cc ω) := by
    intro ω hω ω' hω' hne
    refine Set.disjoint_left.2 fun θ h h' => hne ?_
    have := D.partner_unique h.1 (by rw [hcc ω hω]; exact hω) (by rw [hcc ω' hω']; exact hω')
      (h.2.trans h'.2.symm)
    rwa [hcc ω hω, hcc ω' hω'] at this
  have hun : (⋃ ω ∈ U P, D.arc (cc ω)) =ᵐ[mu] univ := by
    refine eventuallyEqSet_univ.2 ?_
    filter_upwards [D.ae_reg2] with θ hθ
    obtain ⟨ω, h, h'⟩ := D.arcs_cover hθ hcc
    exact mem_iUnion₂.2 ⟨ω, h, h'⟩
  have hint : Integrable (fun θ => D.F Q θ * e θ ^ Q.natDegree) mu :=
    D.F_int hB hB0 ((e_cont.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have h1 : ∑ ω ∈ U P, ∫ θ in D.arc (cc ω), D.F Q θ * e θ ^ Q.natDegree ∂mu = 1 := by
    rw [← integral_biUnion_finset _ hmeas hdis fun ω _ => hint.integrableOn,
      setIntegral_congr_set hun, setIntegral_univ]
    simpa using D.F_moment hQ 0
  have h2 : ∑ ω ∈ U P, mu.real (D.arc (cc ω)) = 1 := by
    rw [← measureReal_biUnion_finset hdis hmeas, measureReal_congr hun, probReal_univ]
  have h3 : ((M - 1 : ℕ) : ℝ) ≤ B * (M / 2 + 1 / 2) := by
    have a1 : (1 : ℝ) ≤ ∑ ω ∈ U P, ‖∫ θ in D.arc (cc ω), D.F Q θ * e θ ^ Q.natDegree ∂mu‖ := by
      have := norm_sum_le (U P) fun ω => ∫ θ in D.arc (cc ω), D.F Q θ * e θ ^ Q.natDegree ∂mu
      rwa [h1, norm_one] at this
    calc ((M - 1 : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ)
          * ∑ ω ∈ U P, ‖∫ θ in D.arc (cc ω), D.F Q θ * e θ ^ Q.natDegree ∂mu‖ :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) a1
      _ ≤ ∑ ω ∈ U P, B * (M / 2 * mu.real (D.arc (cc ω)) + 2 * M ^ 2 * η) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ω h => hK ω h Q B hQ hB0 hB (le_trans ?_ hn)
          exact Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) h
      _ = B * (M / 2 + 1 / 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h2, Finset.sum_const,
            D.card_U, nsmul_eq_mul, hηdef]
          field_simp
          ring
  have hM1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by
    have h1 : (1 : ℝ) ≤ M := by linarith
    rw [Nat.cast_sub (by exact_mod_cast h1), Nat.cast_one]
  rw [hM1] at h3
  have h4 : 4 < ε * (M - 4) := by
    have := (div_lt_iff₀ hε).1 (show 4 / ε < M - 4 by linarith); linarith
  by_contra hlt
  push Not at hlt
  nlinarith

end Dat
end WidomTree
