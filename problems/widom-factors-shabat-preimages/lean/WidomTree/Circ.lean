import WidomTree.Dat

/-! Integration over the unit circle: mean values, approximation of indicator functions by
trigonometric polynomials, and a kernel of odd frequencies. -/

open Set Filter Topology Polynomial Metric MeasureTheory AddCircle

namespace WidomTree

noncomputable instance factPi : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The circle as an additive group. -/
abbrev Tor : Type := AddCircle (2 * Real.pi)

/-- Its normalised Haar measure. -/
noncomputable abbrev mu : Measure Tor := haarAddCircle

/-- The point of the unit circle in `ℂ`. -/
noncomputable def e (θ : Tor) : ℂ := (toCircle θ : ℂ)

lemma e_cont : Continuous e := continuous_subtype_val.comp continuous_toCircle

@[simp] lemma e_norm (θ : Tor) : ‖e θ‖ = 1 := Circle.norm_coe _

lemma e_ne (θ : Tor) : e θ ≠ 0 := Circle.coe_ne_zero _

lemma e_add (a b : Tor) : e (a + b) = e a * e b := by simp [e, toCircle_add]

lemma e_neg (a : Tor) : e (-a) = (e a)⁻¹ := by simp [e, toCircle_neg]

lemma e_sub (a b : Tor) : e (a - b) = e a * (e b)⁻¹ := by rw [sub_eq_add_neg, e_add, e_neg]

lemma e_inj : Function.Injective e := fun _ _ h =>
  injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h)

lemma e_coe (x : ℝ) : e (x : Tor) = Complex.exp (x * Complex.I) := by
  rw [e, toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]

lemma e_surj {v : ℂ} (hv : ‖v‖ = 1) : ∃ θ, e θ = v := by
  refine ⟨((v.arg : ℝ) : Tor), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I v
  rw [hv, Complex.ofReal_one, one_mul] at h
  rw [e_coe, h]

lemma fourier_eq (k : ℤ) (θ : Tor) : fourier k θ = e θ ^ k := by
  rw [fourier_apply, toCircle_zsmul, Circle.coe_zpow]; rfl

lemma integral_zpow {k : ℤ} (hk : k ≠ 0) : ∫ θ, e θ ^ k ∂mu = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) 0
  rw [fourierCoeff] at h
  simp only [neg_zero, fourier_zero, one_smul, Pi.single_apply, hk.symm, ite_false] at h
  simpa only [fourier_eq] using h

lemma finite_null {S : Set ℂ} (hS : S.Finite) : mu (e ⁻¹' S) = 0 := by
  have hnt : Nontrivial Tor := by
    obtain ⟨a, ha⟩ := e_surj (v := 1) (by simp)
    obtain ⟨b, hb⟩ := e_surj (v := -1) (by simp)
    exact ⟨a, b, fun h => by rw [h, hb] at ha; norm_num at ha⟩
  exact (hS.preimage e_inj.injOn).measure_zero _

/-- Mean value property for functions with boundary values off a finite set. -/
lemma mean {f : ℂ → ℂ} {U : Set ℂ} {K : ℝ} (hU : ball (0 : ℂ) 1 ⊆ U)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f U) (hK : ∀ v ∈ U, ‖f v‖ ≤ K)
    (hae : ∀ᵐ θ ∂mu, e θ ∈ U) : ∫ θ, f (e θ) ∂mu = f 0 := by
  let ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [ρ]; linarith
  have hρ1 : ∀ n, ρ n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [ρ]; linarith
  have hρt : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.inv_tendsto_atTop)
    simpa [ρ, one_div] using h2
  have hin : ∀ n θ, (ρ n : ℂ) * e θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball_zero_iff, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ0 n)]
    exact hρ1 n
  have hval : ∀ n, ∫ θ, f (ρ n * e θ) ∂mu = f 0 := fun n => by
    have hdc : DiffContOnCl ℂ f (ball 0 |ρ n|) := by
      refine DifferentiableOn.diffContOnCl (hd.mono ?_)
      refine closure_ball_subset_closedBall.trans (closedBall_subset_ball ?_)
      rw [abs_of_nonneg (hρ0 n)]; exact hρ1 n
    have h1 := hdc.circleAverage
    rw [Real.circleAverage_def] at h1
    rw [integral_haarAddCircle, ← h1, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [e_coe, circleMap, zero_add]
  have hlim : Tendsto (fun n => ∫ θ, f (ρ n * e θ) ∂mu) atTop (𝓝 (∫ θ, f (e θ) ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun θ => hK _ (hU (hin n θ))) ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact hd.continuousOn.comp_continuous (continuous_const.mul e_cont) (hin n)
    · filter_upwards [hae] with θ hθ
      have h1 : Tendsto (fun n => (ρ n : ℂ) * e θ) atTop (𝓝[U] (e θ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => hU (hin n θ)⟩
        have := ((Complex.continuous_ofReal.tendsto 1).comp hρt).mul_const (e θ)
        simpa using this
      exact (hc _ hθ).tendsto.comp h1
  simp only [hval] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Approximation in mean by trigonometric polynomials. -/
lemma exists_trig {h : Tor → ℂ} (hh : Integrable h mu) {η : ℝ} (hη : 0 < η) :
    ∃ g : C(Tor, ℂ), g ∈ Submodule.span ℂ (range (fourier (T := 2 * Real.pi))) ∧
      ∫ θ, ‖h θ - g θ‖ ∂mu ≤ η := by
  obtain ⟨g0, hg0, hg0i⟩ := hh.exists_boundedContinuous_integral_sub_le (half_pos hη)
  have hcl : (g0.toContinuousMap : C(Tor, ℂ)) ∈
      (Submodule.span ℂ (range (fourier (T := 2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hcl (η / 2) (half_pos hη)
  refine ⟨g, hg, ?_⟩
  have hgi : Integrable (fun θ => g θ) mu := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hp : ∀ θ, ‖h θ - g θ‖ ≤ ‖h θ - g0 θ‖ + η / 2 := fun θ => by
    have h1 : ‖g0 θ - g θ‖ ≤ η / 2 := by
      rw [← dist_eq_norm]; exact ((ContinuousMap.dist_apply_le_dist θ).trans_lt hd).le
    have h2 := norm_add_le (h θ - g0 θ) (g0 θ - g θ)
    rw [sub_add_sub_cancel] at h2; linarith
  have h3 := integral_mono (hh.sub hgi).norm ((hh.sub hg0i).norm.add (integrable_const (η / 2))) hp
  refine h3.trans ?_
  have h4 := integral_add (hh.sub hg0i).norm (integrable_const (μ := mu) (η / 2))
  simp only [integral_const, probReal_univ, one_smul] at h4
  calc _ = ∫ θ, ‖h θ - g0 θ‖ ∂mu + η / 2 := h4
    _ ≤ η := by linarith

/-- High frequencies integrate to almost nothing over a fixed set. -/
lemma riemann {A : Set Tor} (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, ∀ k : ℤ, (D : ℤ) ≤ |k| → ‖∫ θ in A, e θ ^ k ∂mu‖ ≤ η := by
  have hi : Integrable (A.indicator fun _ => (1 : ℂ)) mu := (integrable_const _).indicator hA
  obtain ⟨g, hg, hgη⟩ := exists_trig hi hη
  have hint : ∀ (k : ℤ) (g : C(Tor, ℂ)), Integrable (fun θ => e θ ^ k * g θ) mu := fun k g => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (e_cont.zpow₀ k fun θ => Or.inl (e_ne θ)).mul g.continuous
  have key : ∃ D : ℕ, ∀ k : ℤ, (D : ℤ) ≤ |k| → ∫ θ, e θ ^ k * g θ ∂mu = 0 := by
    clear hgη
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨j.natAbs + 1, fun k hk => ?_⟩
      simp only [fourier_eq, ← zpow_add₀ (e_ne _)]
      refine integral_zpow fun h => ?_
      have : k = -j := by omega
      rw [this, abs_neg] at hk; push_cast at hk; omega
    | zero => exact ⟨0, fun k _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨D1, h1⟩ := hx
      obtain ⟨D2, h2⟩ := hy
      refine ⟨D1 + D2, fun k hk => ?_⟩
      push_cast at hk
      simp only [ContinuousMap.add_apply, mul_add]
      rw [integral_add (hint k x) (hint k y), h1 k (by omega), h2 k (by omega), add_zero]
    | smul a x _ hx =>
      obtain ⟨D1, h1⟩ := hx
      refine ⟨D1, fun k hk => ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ a]
      rw [integral_const_mul, h1 k hk, mul_zero]
  obtain ⟨D, hD⟩ := key
  refine ⟨D, fun k hk => ?_⟩
  have h1 : ∫ θ in A, e θ ^ k ∂mu = ∫ θ, e θ ^ k * (A.indicator (fun _ => (1 : ℂ)) θ - g θ) ∂mu := by
    have h2 : Integrable (fun θ => e θ ^ k * A.indicator (fun _ => (1 : ℂ)) θ) mu := by
      refine hi.bdd_mul (c := 1) (e_cont.zpow₀ k fun θ => Or.inl (e_ne θ)).aestronglyMeasurable
        (.of_forall fun θ => ?_)
      rw [norm_zpow, e_norm, one_zpow]
    simp only [mul_sub]
    rw [integral_sub h2 (hint k g), hD k hk, sub_zero, ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    by_cases h : θ ∈ A <;> simp [h]
  rw [h1]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) hgη)
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [norm_mul, norm_zpow, e_norm, one_zpow, one_mul]

/-- Pairs of indices below `M` with odd positive difference. -/
def oddP (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range M).filter fun p => p.2 < p.1 ∧ Odd (p.1 - p.2)

/-- Pairs of indices below `M` with even sum. -/
def evenP (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range M).filter fun p => Even (p.1 + p.2)

/-- The odd part of the Fejér kernel is dominated by the even part. -/
lemma kernel (M : ℕ) {q : ℂ} (hq : ‖q‖ = 1) : ∃ w : ℝ,
    ∑ p ∈ evenP M, q ^ p.1 * q⁻¹ ^ p.2 = w ∧
    ‖∑ p ∈ oddP M, (q ^ (p.1 - p.2) + q⁻¹ ^ (p.1 - p.2))‖ ≤ w := by
  have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hq; norm_num at hq
  have hconj : (starRingEnd ℂ) q = q⁻¹ := (Complex.inv_eq_conj hq).symm
  set R := Finset.range M ×ˢ Finset.range M with hR
  let g : ℂ → ℂ := fun x => ∑ k ∈ Finset.range M, x ^ k
  have hg : ∀ x : ℂ, ((‖g x‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ R, x ^ p.1 * (starRingEnd ℂ) x ^ p.2 := fun x => by
    rw [hR, Finset.sum_product, ← Finset.sum_mul_sum]
    have : ∑ k ∈ Finset.range M, (starRingEnd ℂ) x ^ k = (starRingEnd ℂ) (g x) := by simp [g]
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := hg q
  have h2 := hg (-q)
  rw [map_neg, hconj] at h2
  rw [hconj] at h1
  have hs : ∀ p : ℕ × ℕ, (-q) ^ p.1 * (-q⁻¹) ^ p.2 = (-1) ^ (p.1 + p.2) * (q ^ p.1 * q⁻¹ ^ p.2) :=
    fun p => by rw [neg_pow q, neg_pow q⁻¹, pow_add]; ring
  simp only [hs] at h2
  have heven : ∑ p ∈ evenP M, q ^ p.1 * q⁻¹ ^ p.2 = (((‖g q‖ ^ 2 + ‖g (-q)‖ ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast at h1 h2 ⊢
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_div, evenP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [h.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring
  have hodd : ∑ p ∈ oddP M, (q ^ (p.1 - p.2) + q⁻¹ ^ (p.1 - p.2))
      = (((‖g q‖ ^ 2 - ‖g (-q)‖ ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast at h1 h2 ⊢
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
    have e1 : ∑ p ∈ R, (q ^ p.1 * q⁻¹ ^ p.2 - (-1) ^ (p.1 + p.2) * (q ^ p.1 * q⁻¹ ^ p.2)) / 2
        = ∑ p ∈ R.filter fun p => Odd (p.1 + p.2), q ^ p.1 * q⁻¹ ^ p.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h
      · rw [h.neg_one_pow]; ring
      · rw [(Nat.not_odd_iff_even.1 h).neg_one_pow]; ring
    rw [e1, Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not
      (R.filter fun p => Odd (p.1 + p.2)) (fun p => p.2 < p.1)]
    congr 1
    · refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p
        simp only [oddP, Finset.mem_filter, ← hR, and_assoc]
        refine and_congr_right fun _ => ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
        · have := h.2; have := h.1; rw [Nat.odd_iff] at *; omega
        · have := h.1; have := h.2; rw [Nat.odd_iff] at *; omega
      · have hlt : p.2 < p.1 := (Finset.mem_filter.1 hp).2
        rw [pow_sub₀ _ hq0 hlt.le, inv_pow]
    · refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [oddP, Finset.mem_filter, hR, Finset.mem_product, Finset.mem_range] at hp ⊢
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
        rw [Nat.odd_iff] at h4 ⊢
        exact ⟨⟨⟨h2, h1⟩, by omega⟩, by omega⟩
      · intro p hp
        simp only [oddP, Finset.mem_filter, hR, Finset.mem_product, Finset.mem_range] at hp ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
        rw [Nat.odd_iff] at h3 ⊢
        exact ⟨⟨h2, h1⟩, by omega, by omega⟩
      · intro p _; rfl
      · intro p _; rfl
      · intro p hp
        have hlt : p.2 < p.1 := by
          simp only [oddP, Finset.mem_filter] at hp; exact hp.2.1
        change q⁻¹ ^ (p.1 - p.2) = q ^ p.2 * q⁻¹ ^ p.1
        rw [pow_sub₀ _ (inv_ne_zero hq0) hlt.le, inv_pow, inv_pow, inv_inv, mul_comm]
  refine ⟨(‖g q‖ ^ 2 + ‖g (-q)‖ ^ 2) / 2, heven, ?_⟩
  rw [hodd, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖g q‖, sq_nonneg ‖g (-q)‖]

end WidomTree
