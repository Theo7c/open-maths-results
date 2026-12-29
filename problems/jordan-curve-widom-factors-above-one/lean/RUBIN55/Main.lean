import RUBIN55.Pairing
import RUBIN55.CapMain
import RUBIN55.CurveMain
import RUBIN55.LowerMain

/-! Last step, part 2: the lower bound for every monic polynomial, and `Problem55`. See PROBE.md. -/

open Set Filter Topology Metric Bornology

namespace RUBIN55

/-- Exponents of `V` on the unit circle. -/
def vx (m : ℕ) : ℕ → ℤ
  | 0 => -(m : ℤ)
  | k + 1 => (k : ℤ) + 1

/-- Coefficients of `V`. -/
noncomputable def vc (q m : ℕ) (B : ℕ → ℂ) (e : ℂ) : ℕ → ℂ
  | 0 => e * m
  | k + 1 => if k < q then -(e * (((k : ℂ) + 1) * B k)) else if k = q then 1 else 0

lemma vx_inj (m : ℕ) : Function.Injective (vx m) := by
  rintro (_ | a) (_ | b) h <;> simp only [vx] at h <;> omega

lemma vc_zero {q m : ℕ} {B : ℕ → ℂ} {e : ℂ} {k : ℕ} (hk : k ∉ Finset.range (q + 2)) :
    vc q m B e k = 0 := by
  have h : q + 2 ≤ k := by simpa using hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : ¬ j < q := by omega
  have h2 : j ≠ q := by omega
  simp [vc, h1, h2]

lemma vc_sum {M : Type*} [AddCommMonoid M] (q m : ℕ) (B : ℕ → ℂ) (e : ℂ) (g : ℕ → ℂ → M) :
    ∑ k ∈ Finset.range (q + 2), g k (vc q m B e k)
      = (∑ k ∈ Finset.range q, g (k + 1) (-(e * (((k : ℂ) + 1) * B k)))) + g (q + 1) 1
        + g 0 (e * m) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [vc, Finset.mem_range.1 hk, ite_true]
  · simp [vc]

lemma V_hasSum (q m : ℕ) (B : ℕ → ℂ) (e : ℂ) (θ : ℝ) :
    HasSum (fun k => vc q m B e k * Complex.exp (vx m k * θ * Complex.I))
      (V q m B e (circleMap 0 1 θ)) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := Finset.range (q + 2))
    (f := fun k => vc q m B e k * Complex.exp (vx m k * θ * Complex.I))
    fun k hk => by rw [vc_zero hk, zero_mul]
  convert h using 1
  rw [vc_sum q m B e fun k x => x * Complex.exp (vx m k * θ * Complex.I)]
  have hz : ∀ n : ℤ, Complex.exp (n * θ * Complex.I) = circleMap 0 1 θ ^ n := fun n => by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul, mul_assoc]
  have h1 : ∀ k : ℕ, circleMap 0 1 θ ^ ((k : ℤ) + 1) = circleMap 0 1 θ ^ (k + 1) := fun k => by
    norm_cast
  simp only [hz, vx, h1, zpow_neg, zpow_natCast, V, inv_pow]
  rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have h2 : ∀ k ∈ Finset.range q, -(e * (((k : ℂ) + 1) * B k * circleMap 0 1 θ ^ (k + 1)))
      = -(e * (((k : ℂ) + 1) * B k)) * circleMap 0 1 θ ^ (k + 1) := fun k _ => by ring
  rw [Finset.sum_congr rfl h2]; ring

lemma V_cont (q m : ℕ) (B : ℕ → ℂ) (e : ℂ) : Continuous fun θ : ℝ => V q m B e (circleMap 0 1 θ) := by
  have h1 : Continuous fun θ : ℝ => (circleMap 0 1 θ)⁻¹ :=
    (continuous_circleMap 0 1).inv₀ fun θ => circleMap_ne_center one_ne_zero
  unfold V
  fun_prop

/-- The mean square of `V` on the unit circle. -/
lemma V_sq (q m : ℕ) (B : ℕ → ℂ) (e : ℂ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖V q m B e (circleMap 0 1 θ)‖ ^ 2
      = 2 * Real.pi * (1 + ‖e‖ ^ 2 * ((m : ℝ) ^ 2
        + ∑ k ∈ Finset.range q, (((k : ℝ) + 1) * ‖B k‖) ^ 2)) := by
  have hs : Summable fun k => ‖vc q m B e k‖ :=
    summable_of_ne_finset_zero (s := Finset.range (q + 2)) fun k hk => by rw [vc_zero hk, norm_zero]
  have hP := parseval (vx_inj m) hs hs (V_hasSum q m B e) (V_hasSum q m B e)
  have hF := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := Finset.range (q + 2))
    (f := fun k => (starRingEnd ℂ) (vc q m B e k) * vc q m B e k * (2 * Real.pi))
    fun k hk => by rw [vc_zero hk]; simp
  have hE := hP.unique hF
  have hc : ∀ x : ℂ, (starRingEnd ℂ) x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hc] at hE
  rw [intervalIntegral.integral_ofReal,
    vc_sum q m B e fun _ x => ((‖x‖ ^ 2 : ℝ) : ℂ) * (2 * Real.pi)] at hE
  have hn : ∀ k : ℕ, ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := fun k => by
    have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  simp only [norm_neg, norm_mul, hn, norm_one, Complex.norm_natCast] at hE
  have hR : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖V q m B e (circleMap 0 1 θ)‖ ^ 2
      = (∑ k ∈ Finset.range q, (‖e‖ * (((k : ℝ) + 1) * ‖B k‖)) ^ 2 * (2 * Real.pi))
        + 1 ^ 2 * (2 * Real.pi) + (‖e‖ * m) ^ 2 * (2 * Real.pi) := by
    exact_mod_cast hE
  rw [hR, ← Finset.sum_mul]
  simp only [mul_pow ‖e‖, ← Finset.mul_sum]
  ring

/-- The bound for one monic polynomial of degree `q + 1`. -/
lemma sup_lower {K d M : ℝ} {ψ : ℂ → ℂ} {T F : Polynomial ℂ} {q m : ℕ} {B : ℕ → ℂ}
    (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖) (hc : ContinuousOn ψ {w | 1 ≤ ‖w‖})
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hi : InjOn ψ {w | 1 ≤ ‖w‖})
    (hT : T.Monic) (hq : T.natDegree = q + 1)
    (hB : ∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ w) - w ^ m))
    (hqm : q + 1 ≤ m) (hd0 : 0 < d) (hdB : d ≤ ((q + 1 : ℕ) : ℝ) / m * ‖B q‖)
    (hM : ∀ w : ℂ, ‖w‖ = 1 → ‖T.eval (ψ w)‖ ≤ M) : √(1 + d ^ 2 / 2) ≤ M := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hBq : 0 < ‖B q‖ := by
    by_contra h
    have : ‖B q‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, mul_zero] at hdB; linarith
  have hlim : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ => K / ‖w‖) (cobounded ℂ) (𝓝 0) :=
      tendsto_norm_cobounded_atTop.const_div_atTop _
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with w hw using hb w hw
  have hco := coefIneq ψ F m B hd (hi.mono fun w (hw : 1 < ‖w‖) => show 1 ≤ ‖w‖ from hw.le)
    hlim hB q
  have hqm' : (q : ℝ) ≤ m := by exact_mod_cast (by omega : q ≤ m)
  have hS : ∑ k ∈ Finset.range q, (((k : ℝ) + 1) * ‖B k‖) ^ 2 ≤ (m : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.range q, (((k : ℝ) + 1) * ‖B k‖) ^ 2
        ≤ ∑ k ∈ Finset.range q, (m : ℝ) * (((k : ℝ) + 1) * ‖B k‖ ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have : (k : ℝ) + 1 ≤ m := by
            exact_mod_cast (by have := Finset.mem_range.1 hk; omega : k + 1 ≤ m)
          have h0 : 0 ≤ ((k : ℝ) + 1) * ‖B k‖ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this h0]
      _ = (m : ℝ) * ∑ k ∈ Finset.range q, ((k : ℝ) + 1) * ‖B k‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (m : ℝ) * m := mul_le_mul_of_nonneg_left hco hm0.le
      _ = (m : ℝ) ^ 2 := by ring
  -- the phase
  let e : ℂ := ((d / (2 * m) / ‖B q‖ : ℝ) : ℂ) * (starRingEnd ℂ) (B q)
  have he : ‖e‖ = d / (2 * m) := by
    simp only [e]
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp
  have heB : e * B q = ((d / (2 * m) * ‖B q‖ : ℝ) : ℂ) := by
    have h1 : (starRingEnd ℂ) (B q) * B q = ((‖B q‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e]
    rw [mul_assoc, h1, ← Complex.ofReal_mul]
    congr 1; field_simp
  set l : ℝ := √(1 + d ^ 2 / 2) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 1 + d ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  -- lower bound of the mean
  have hP := pairing_circle hb hc hd hT hq hB e
  have hval : (1 + e * (((q : ℂ) + 1) * B q))
      = ((1 + d / 2 * (((q + 1 : ℕ) : ℝ) / m * ‖B q‖) : ℝ) : ℂ) := by
    have : e * (((q : ℂ) + 1) * B q) = ((q : ℂ) + 1) * (e * B q) := by ring
    rw [this, heB]; push_cast; field_simp
  have hlow : l ^ 2 ≤ ‖Real.circleAverage (fun z => T.eval (ψ z⁻¹) * V q m B e z) 0 1‖ := by
    rw [hP, hval, Complex.norm_real, hl2]
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  -- upper bound of the mean
  have hVc := V_cont q m B e
  have hsq : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖V q m B e (circleMap 0 1 θ)‖ ^ 2
      ≤ 2 * Real.pi * l ^ 2 := by
    rw [V_sq, hl2, he]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    have : (d / (2 * m)) ^ 2 * ((m : ℝ) ^ 2 + (m : ℝ) ^ 2) = d ^ 2 / 2 := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right hS ((m : ℝ) ^ 2))
      (sq_nonneg (d / (2 * m)))
    linarith
  have hint : ‖∫ θ in (0 : ℝ)..2 * Real.pi, T.eval (ψ (circleMap 0 1 θ)⁻¹)
        * V q m B e (circleMap 0 1 θ)‖
      ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
        (M / (2 * l) * ‖V q m B e (circleMap 0 1 θ)‖ ^ 2 + M * l / 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun θ _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [norm_mul]
    have h1 := hM (circleMap 0 1 θ)⁻¹ (by simp)
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    set y := ‖V q m B e (circleMap 0 1 θ)‖
    have h3 : M / (2 * l) * y ^ 2 + M * l / 2 - M * y = M / (2 * l) * (y - l) ^ 2 := by
      field_simp; ring
    have h4 : 0 ≤ M / (2 * l) * (y - l) ^ 2 := by positivity
    linarith
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have hup : ‖Real.circleAverage (fun z => T.eval (ψ z⁻¹) * V q m B e z) 0 1‖ ≤ M * l := by
    rw [Real.circleAverage, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos,
      inv_mul_le_iff₀ Real.two_pi_pos]
    refine hint.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ M / (2 * l) by positivity)
    have h6 : M / (2 * l) * (2 * Real.pi * l ^ 2) = 2 * Real.pi * (M * l / 2) := by
      field_simp
    linarith
  have h7 : l * l ≤ M * l := by rw [← sq]; exact hlow.trans hup
  exact le_of_mul_le_mul_right h7 hl0

/-- Problem 5.5 of arXiv:2411.14175v2, answered yes. -/
theorem problem55 : Problem55 := by
  obtain ⟨ρ, K, ψ, hρ, hK, hKρ, h, hh⟩ := curveFamily
  obtain ⟨c, hcρ, d, hd0, hlow⟩ := coefLower ρ K ψ hρ hK hKρ h hh
  obtain ⟨hf, hb, hc, hd, hi⟩ := h c hcρ
  have hcap := capOne c (K * ‖c‖) (ψ c) hf hb hc hd hi
  have hrange : range (fun z : Circle => ψ c z) = ψ c '' {w | ‖w‖ = 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, Circle.norm_coe z, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
  have hw1 : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal √(1 + d ^ 2 / 2) ≤ widom n (ψ c '' {w | ‖w‖ = 1}) := by
    intro n hn
    obtain ⟨m, F, B, hnm, hB, hdB⟩ := hlow n hn
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    rw [widom, hcap, one_pow, div_one]
    refine le_iInf₂ fun T hT => le_iInf fun hq => ?_
    set S := ⨆ z ∈ ψ c '' {w | ‖w‖ = 1}, ‖T.eval z‖ₑ with hS
    by_cases htop : S = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.ofReal_le_of_le_toReal ?_
      refine sup_lower hb hc hd hi hT hq hB hnm hd0 (by simpa using hdB) fun w hw => ?_
      have h1 : ‖T.eval (ψ c w)‖ₑ ≤ S :=
        le_iSup₂_of_le (f := fun z (_ : z ∈ ψ c '' {w | ‖w‖ = 1}) => ‖T.eval z‖ₑ)
          (ψ c w) ⟨w, hw, rfl⟩ le_rfl
      simpa using ENNReal.toReal_mono htop h1
  refine ⟨fun z => ψ c z, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.comp_continuous continuous_subtype_val fun z => (Circle.norm_coe z).ge
  · intro x y hxy
    exact Subtype.ext (hi (Circle.norm_coe x).ge (Circle.norm_coe y).ge hxy)
  · rw [hrange, hcap]; exact one_ne_zero
  · rw [hrange, hcap]; exact ENNReal.one_ne_top
  · rw [hrange]
    refine lt_of_lt_of_le ?_ (le_liminf_of_le (by isBoundedDefault)
      ((eventually_ge_atTop 1).mono hw1))
    rw [ENNReal.one_lt_ofReal, Real.lt_sqrt zero_le_one]
    nlinarith [sq_pos_of_pos hd0]

end RUBIN55

#print axioms RUBIN55.problem55
