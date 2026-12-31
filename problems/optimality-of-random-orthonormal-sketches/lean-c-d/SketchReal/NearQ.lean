import SketchReal.Core

/-! The near case for `q ≥ 1`. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter Topology
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {N s n l m p q : ℕ}

theorem dg_frob {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    frobSq (dg 𝕜 w) = ∑ i, w i ^ 2 := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ h => by simp [dg, diagonal_apply_ne' _ h])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [dg]

theorem low_frob {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1) (w : Fin q ⊕ Fin m → ℝ) :
    frobSq (J * dg 𝕜 w * Jᴴ) = ∑ i, w i ^ 2 := by
  rw [frobSq_mul_unitary J hJ, frobSq_unitary_mul J hJ, dg_frob]

/-- For a positive semidefinite matrix the Frobenius norm is at most the trace. -/
theorem psd_frob {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} (h : M.PosSemidef) :
    √(frobSq M) ≤ RCLike.re M.trace := by
  obtain ⟨Y, hY⟩ := exists_sqrt h
  have h1 : RCLike.re M.trace = frobSq Y := by rw [hY, ← frobSq_eq, RCLike.ofReal_re]
  rw [h1]
  refine Real.sqrt_le_iff.2 ⟨frobSq_nonneg _, ?_⟩
  rw [hY, sq]
  refine (frob_mul_le _ _).trans (le_of_eq ?_)
  rw [frobSq_conjTranspose]

/-- The leading part of `H`. -/
noncomputable def lead (w : Fin q ⊕ Fin m → ℝ) : Fin q ⊕ Fin m → ℝ :=
  Sum.elim (fun i => w (.inl i)) fun _ => 0

/-- Nyström is close to the leading part of `H`. -/
theorem nys_lead {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1) {w : Fin q ⊕ Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {Ω : Matrix (Fin n) (Fin l) 𝕜} (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det) :
    √(frobSq (nys Ω (J * dg 𝕜 w * Jᴴ * Ω) - J * dg 𝕜 (lead w) * Jᴴ)) ≤
      ∑ j, w (.inr j) + RCLike.re (res (J * dg 𝕜 w * Jᴴ) Ω).trace := by
  set H := J * dg 𝕜 w * Jᴴ with hHd
  have hK : IsUnit (Ωᴴ * (H * Ω)).det := by rw [hHd, low_K hJ]; exact dg_gram hw hA
  let t : Fin q ⊕ Fin m → ℝ := Sum.elim (fun _ => 0) fun j => w (.inr j)
  have e : nys Ω (H * Ω) - J * dg 𝕜 (lead w) * Jᴴ = J * dg 𝕜 t * Jᴴ + -res H Ω := by
    have h1 : dg 𝕜 w = dg 𝕜 (lead w) + dg 𝕜 t := by
      rw [dg, dg, dg, diagonal_add]; congr 1; funext i
      rcases i with i | i <;> simp [lead, t]
    have h2 : H = J * dg 𝕜 (lead w) * Jᴴ + J * dg 𝕜 t * Jᴴ := by
      rw [hHd, h1, Matrix.mul_add, Matrix.add_mul]
    rw [res]
    generalize nys Ω (H * Ω) = Y
    rw [h2]
    abel
  rw [e]
  refine (frob_sqrt_add _ _).trans (add_le_add ?_ ?_)
  · rw [low_frob hJ, Fintype.sum_sum_type]
    simp only [t, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_add]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ => (hw _).le, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => (hw _).le
  · rw [frob_neg]; exact psd_frob (res_psd (low_psd hw) hK)

theorem frob_int {ι : Type} [Fintype ι] [DecidableEq ι] :
    Integrable (fun g => frobSq (col g)) (gam 𝕜 ι l) := by
  refine ⟨(meas_frob col_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => frobSq_nonneg _)]
  have := gam_mul (𝕜 := 𝕜) (ι := ι) (1 : Matrix (Fin l) (Fin l) 𝕜)
  simp only [Matrix.mul_one] at this
  rw [this]; exact ENNReal.ofReal_lt_top

theorem int_aff {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (a b T : ℝ) :
    ∫ x, (a * f x + b * (1 + g x / T)) ∂μ = a * ∫ x, f x ∂μ + b * (1 + (∫ x, g x ∂μ) / T) := by
  have h1 : Integrable (fun x => a * f x) μ := hf.const_mul a
  have h2 : Integrable (fun x => g x / T) μ := hg.div_const T
  have h3 : Integrable (fun x => 1 + g x / T) μ := (integrable_const 1).add h2
  have h4 : Integrable (fun x => b * (1 + g x / T)) μ := h3.const_mul b
  rw [integral_add h1 h4, integral_const_mul, integral_const_mul,
    integral_add (integrable_const 1) h2, integral_div]
  simp

set_option maxHeartbeats 3200000 in
theorem near_q (hq : 0 < q) (hl0 : 0 < l) (hp0 : 0 < p) (hpm : p + alpha 𝕜 < m) (hc : p + l = q + m)
    (hn : q + m ≤ n) : NearGain 𝕜 n l p q m := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, s + 1 = q + m := ⟨q + m - 1, by omega⟩
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, γ₁, hδ, hγ₁, hcore⟩ := core (𝕜 := 𝕜) (N := N) (s := s) (l := l) (m := m) hm hl0
    (by omega) (by omega)
  set n' : ℝ := ((N + 1 : ℕ) : ℝ) with hn'
  have hn0 : 0 < n' := by rw [hn']; positivity
  let e : Fin (s + 1) ≃ Fin q ⊕ Fin m := (finCongr hs).trans finSumFinEquiv.symm
  have hβ := bet_pos (𝕜 := 𝕜) (q := q) hp0 hpm
  set β := bet 𝕜 q m p with hβd
  -- constants of the comparison with the leading part
  set Cf : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g => 4 + 2 * frobSq (col g) / δ ^ 2
    with hCf
  have hCi : Integrable Cf (gam 𝕜 (Fin (N + 1)) l) :=
    (integrable_const _).add ((frob_int.const_mul 2).div_const _)
  have hC0 : ∀ g, 0 ≤ Cf g := fun g => by have := frobSq_nonneg (col g); positivity
  set K := ∫ g, Cf g ∂(gam 𝕜 (Fin (N + 1)) l) + 2 * m * (1 + β) with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∫ g, Cf g ∂(gam 𝕜 (Fin (N + 1)) l) := integral_nonneg hC0
    positivity
  set M := 1 + 10 * n' ^ 2 * K / γ₁ with hM
  have hM1 : 1 ≤ M := by rw [hM]; have : 0 ≤ 10 * n' ^ 2 * K / γ₁ := by positivity
                         linarith
  have hM0 : 0 < M := by linarith
  have hKM : 5 * n' * (K / M) ≤ γ₁ / (2 * n') := by
    rw [mul_div_assoc', div_le_div_iff₀ hM0 (by positivity)]
    have : γ₁ * M = γ₁ + 10 * n' ^ 2 * K := by rw [hM]; field_simp
    nlinarith
  refine ⟨G1 δ, G1_meas δ, fun Ω Y => G1_nuc (by omega) δ Ω Y, 1 / 2, M ^ 2, γ₁ / (2 * n'),
    1 / (2 * m), by norm_num, by positivity, by positivity, by positivity,
    fun J hJ w hw hnear hlarge c hc0 hcc => ?_⟩
  set T := ∑ k, w (.inr k) with hT
  have hT0 : 0 < T := Finset.sum_pos (fun j _ => hw _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set H := J * dg 𝕜 w * Jᴴ with hHd
  set d := T / (2 * m) with hd
  have hdw : ∀ i, d ≤ w i := by
    rintro (i | j)
    · have h1 := hlarge i
      have h2 : T ≤ M ^ 2 * T := le_mul_of_one_le_left hT0.le (one_le_pow₀ hM1)
      rw [hd, div_le_iff₀ (by positivity)]
      nlinarith [hw (.inl i)]
    · have h1 := (abs_le.1 (hnear j)).1
      rw [hd, div_le_iff₀ (by positivity)]
      linarith
  have hcT : c * T ≤ d := by
    have := mul_le_mul_of_nonneg_right hcc hT0.le
    rwa [one_div, inv_mul_eq_div] at this
  -- random quantities
  let trS : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g => RCLike.re (res H (col g)).trace
  let μ : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g =>
    min 1 (δ * √(kap1 (Jᴴ * col g)))
  let y : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → Fin (N + 1) → EuclideanSpace 𝕜 (Fin (N + 1)) :=
    fun g i => yv (nys (col g) (H * col g)) i
  set B := J * dg 𝕜 (lead w) * Jᴴ with hB
  let yb : Fin (N + 1) → EuclideanSpace 𝕜 (Fin (N + 1)) := fun i => yv B i
  let x : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g =>
    nu (col g) (H * col g) * ((∑ i, hh δ (col g) (y g i)) * (1 - 6 * μ g))
  let lo : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g =>
    lowNu m (col g) (kap1 (Jᴴ * col g))
  have hA := low_ae hJ (l := l) (by omega)
  have hμ0 : ∀ g, 0 ≤ μ g := fun g => le_min zero_le_one (by positivity)
  have hμ1 : ∀ g, μ g ≤ 1 := fun g => min_le_left _ _
  -- measurability
  have mH : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin (N + 1)) => H * col g :=
    meas_const_mul _ col_meas
  have mk : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin (N + 1)) => kap1 (Jᴴ * col g) :=
    kap1_meas.comp (meas_const_mul _ col_meas)
  have mμ : Measurable μ :=
    measurable_const.min ((Real.continuous_sqrt.measurable.comp mk).const_mul δ)
  have mS : Measurable trS :=
    RCLike.measurable_re.comp (meas_trace ((res_meas H).comp col_meas))
  have mν : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin (N + 1)) => nu (col g) (H * col g) :=
    (RCLike.measurable_re.comp (meas_trace (meas_mul (meas_mul col_meas
      (meas_inv (meas_mul (meas_star col_meas) mH))) (meas_star col_meas)))).inv
  have mhh : ∀ {f : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → EuclideanSpace 𝕜 (Fin (N + 1))},
      Measurable f → Measurable fun g => hh δ (col g) (f g) := fun hf =>
    (wt_meas δ col_meas hf).mul (hf.norm.pow_const 2)
  have my : ∀ i, Measurable fun g => y g i := fun i => yv_meas (nys_meas col_meas mH) i
  have mx : Measurable x := mν.mul
    ((Finset.measurable_sum _ fun i _ => mhh (my i)).mul (measurable_const.sub (mμ.const_mul 6)))
  -- the mean of `tr S`
  have hSB : ∫⁻ g, ENNReal.ofReal (trS g) ∂(gam 𝕜 (Fin (N + 1)) l) ≤ ENNReal.ofReal (β * T) := by
    have := base_le (𝕜 := 𝕜) hpm hc hw
    rwa [← low_mean hJ] at this
  have hS0 : ∀ᵐ g ∂(gam 𝕜 (Fin (N + 1)) l), 0 ≤ trS g := hA.mono fun g hg =>
    trace_psd (res_psd (low_psd hw) (by rw [low_K hJ]; exact dg_gram hw hg))
  have hSi : Integrable trS (gam 𝕜 (Fin (N + 1)) l) := by
    refine ⟨mS.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hS0]
    exact hSB.trans_lt ENNReal.ofReal_lt_top
  have hSm : ∫ g, trS g ∂(gam 𝕜 (Fin (N + 1)) l) ≤ β * T := by
    rw [integral_eq_lintegral_of_nonneg_ae hS0 mS.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hSB
  have hν0 : ∀ g : Fin l → EuclideanSpace 𝕜 (Fin (N + 1)), 0 ≤ nu (col g) (H * col g) := fun g =>
    nu_nonneg (low_psd hw)
  have hνT : ∀ᵐ g ∂(gam 𝕜 (Fin (N + 1)) l), nu (col g) (H * col g) ≤ T := hA.mono fun g hg =>
    nu_le_tail hJ (by omega) hw hg
  have hy1 : ∀ g i, hh δ (col g) (y g i) ≤ 1 := fun g i => hh_le _ _ (yv_le _ _)
  have h5 : ∀ g, |1 - 6 * μ g| ≤ 5 := fun g =>
    abs_le.2 ⟨by linarith [hμ1 g], by linarith [hμ0 g]⟩
  have hxi : Integrable x (gam 𝕜 (Fin (N + 1)) l) := by
    refine Integrable.of_bound mx.aestronglyMeasurable (T * (n' * 5)) (hνT.mono fun g hg => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hν0 g),
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hh_nonneg _ _ _)]
    refine mul_le_mul hg (mul_le_mul ?_ (h5 g) (abs_nonneg _) hn0.le) (by
      have := abs_nonneg (1 - 6 * μ g)
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hh_nonneg δ (col g) (y g i)
      positivity) hT0.le
    refine (Finset.sum_le_sum fun i _ => hy1 g i).trans (le_of_eq ?_)
    simp [hn']
  -- the leading part
  have hq' : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨i₀⟩ := hq'
  have hBf : (M ^ 2 * T / m) ^ 2 ≤ frobSq B := by
    rw [hB, low_frob hJ]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => lead w i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ (.inl i₀)))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ hm']
    have := hlarge i₀
    simp only [lead, Sum.elim_inl]; linarith
  have hB0 : 0 < frobSq B := lt_of_lt_of_le (by positivity) hBf
  have hBs : M ^ 2 * T / m ≤ √(frobSq B) := Real.le_sqrt_of_sq_le hBf
  have hyb : ∀ i, app (J * Jᴴ) (yb i) = yb i := by
    intro i
    have : J * Jᴴ * B = B := by
      rw [hB]
      calc _ = J * (Jᴴ * J) * dg 𝕜 (lead w) * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ, Matrix.mul_one]
    simp only [yb]; rw [yv, map_smul, colv_app, this]
  -- pointwise lower bound of the gain
  let r : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g =>
    1 / M * Cf g + 2 * m / M * (1 + trS g / T)
  let low : (Fin l → EuclideanSpace 𝕜 (Fin (N + 1))) → ℝ := fun g =>
    T * ∑ i, hh δ (col g) (yb i) * (lo g - 6 * μ g) - 5 * T * n' * r g
  have hxlow : ∀ᵐ g ∂(gam 𝕜 (Fin (N + 1)) l), low g ≤ x g := by
    filter_upwards [hA, hνT, hS0] with g hg hν hS
    have hdiff : ∀ i, |hh δ (col g) (y g i) - hh δ (col g) (yb i)| ≤ r g := by
      intro i
      have a1 := hh_lip hδ (col g) (yv_le (nys (col g) (H * col g)) i) (yv_le B i)
      have a2 := yv_close (nys (col g) (H * col g)) B hB0 i
      have a3 := nys_lead hJ hw hg
      have a4 : ‖y g i - yb i‖ ≤ 2 * m / M ^ 2 * (1 + trS g / T) := by
        refine a2.trans ?_
        have hb0 : 0 < M ^ 2 * T / m := by positivity
        calc _ ≤ 2 * (T + trS g) / (M ^ 2 * T / m) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left a3 (by norm_num)) hb0 hBs
          _ = _ := by field_simp
      have a5 : |hh δ (col g) (y g i) - hh δ (col g) (yb i)| ≤ 1 := by
        have b1 := hh_nonneg δ (col g) (y g i)
        have b2 := hh_nonneg δ (col g) (yb i)
        have b3 := hy1 g i
        have b4 : hh δ (col g) (yb i) ≤ 1 := hh_le _ _ (yv_le _ _)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hq0 : 0 ≤ 2 * m / M ^ 2 * (1 + trS g / T) := by positivity
      have a6 : |hh δ (col g) (y g i) - hh δ (col g) (yb i)| ≤
          min 1 (Cf g * (2 * m / M ^ 2 * (1 + trS g / T))) :=
        le_min a5 (a1.trans (mul_le_mul_of_nonneg_left a4 (hC0 g)))
      refine a6.trans ((min_split (hC0 g) hq0 (s := 1 / M) (by positivity)).trans (le_of_eq ?_))
      simp only [r]
      field_simp
    have hlo : T * lo g ≤ nu (col g) (H * col g) := nu_low hm hl0 hJ hw hT0 hdw hg
    set ν := nu (col g) (H * col g)
    set Z := ∑ i, hh δ (col g) (y g i) with hZ
    set Zb := ∑ i, hh δ (col g) (yb i) with hZb
    have hZb0 : 0 ≤ Zb := Finset.sum_nonneg fun i _ => hh_nonneg _ _ _
    have hZZ : |Z - Zb| ≤ n' * r g := by
      rw [hZ, hZb, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hdiff i).trans (le_of_eq ?_))
      simp [hn']
    have e1 : x g = ν * Zb * (1 - 6 * μ g) + ν * ((Z - Zb) * (1 - 6 * μ g)) := by
      simp only [x]; ring
    have e2 : low g = T * (Zb * (lo g - 6 * μ g)) - 5 * T * n' * r g := by
      simp only [low, hZb, Finset.sum_mul]
    have f1 : T * (Zb * (lo g - 6 * μ g)) ≤ ν * Zb * (1 - 6 * μ g) := by
      have g1 := mul_le_mul_of_nonneg_left hlo hZb0
      have g2 := mul_le_mul_of_nonneg_left hν (mul_nonneg hZb0 (hμ0 g))
      nlinarith
    have f2 : -(5 * T * n' * r g) ≤ ν * ((Z - Zb) * (1 - 6 * μ g)) := by
      have g1 : |ν * ((Z - Zb) * (1 - 6 * μ g))| ≤ T * (n' * r g * 5) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hν0 g)]
        exact mul_le_mul hν (mul_le_mul hZZ (h5 g) (abs_nonneg _) ((abs_nonneg _).trans hZZ))
          (by positivity) hT0.le
      have := (abs_le.1 g1).1
      linarith
    rw [e1, e2]; linarith
  -- the mean of the lower bound
  have hri : Integrable r (gam 𝕜 (Fin (N + 1)) l) :=
    (hCi.const_mul _).add (((integrable_const _).add (hSi.div_const _)).const_mul _)
  have hrm : ∫ g, r g ∂(gam 𝕜 (Fin (N + 1)) l) ≤ K / M := by
    have e1 : ∫ g, r g ∂(gam 𝕜 (Fin (N + 1)) l) = 1 / M * ∫ g, Cf g ∂(gam 𝕜 (Fin (N + 1)) l) +
        2 * m / M * (1 + (∫ g, trS g ∂(gam 𝕜 (Fin (N + 1)) l)) / T) := by
      exact int_aff hCi hSi _ _ _
    have h1 : (∫ g, trS g ∂(gam 𝕜 (Fin (N + 1)) l)) / T ≤ β := by rwa [div_le_iff₀ hT0]
    rw [e1, hK, add_div]
    refine add_le_add (le_of_eq (by ring)) ?_
    calc _ ≤ 2 * m / M * (1 + β) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  let J₁ : Matrix (Fin (N + 1)) (Fin (s + 1)) 𝕜 := J.submatrix id e
  have hJ₁ : J₁ᴴ * J₁ = 1 := by
    ext a b
    have h : (J₁ᴴ * J₁) a b = (Jᴴ * J) (e a) (e b) := rfl
    rw [h, hJ]
    by_cases hab : a = b
    · subst hab; rw [one_apply_eq, one_apply_eq]
    · rw [one_apply_ne hab, one_apply_ne fun h => hab (e.injective h)]
  have hJ₁' : J₁ * J₁ᴴ = J * Jᴴ := by
    ext a b
    simp only [J₁, mul_apply, submatrix_apply, conjTranspose_apply, id]
    exact Equiv.sum_comp e fun k => J a k * star (J b k)
  have hkJ : ∀ Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜, kap1 (J₁ᴴ * Ω) = kap1 (Jᴴ * Ω) := by
    intro Ω
    unfold kap1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J₁,
      ← Matrix.mul_assoc J, hJ₁']
  have hterm : ∀ i, Integrable (fun g => hh δ (col g) (yb i) * (lo g - 6 * μ g))
      (gam 𝕜 (Fin (N + 1)) l) := by
    intro i
    refine Integrable.of_bound ((mhh measurable_const).mul
      ((lowNu_meas col_meas mk).sub (mμ.const_mul 6))).aestronglyMeasurable 7 (ae_of_all _ fun g => ?_)
    have b2 := hh_nonneg δ (col g) (yb i)
    have b4 : hh δ (col g) (yb i) ≤ 1 := hh_le _ _ (yv_le _ _)
    have b5 : 0 ≤ lo g := lowNu_nonneg _ (kap1_nonneg _)
    have b6 : lo g ≤ 1 := lowNu_le _ _
    have b7 : |lo g - 6 * μ g| ≤ 7 := abs_le.2 ⟨by linarith [hμ1 g], by linarith [hμ0 g]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg b2]
    calc _ ≤ 1 * 7 := mul_le_mul b4 b7 (abs_nonneg _) zero_le_one
      _ = 7 := one_mul _
  have hmain : γ₁ / n' ≤ ∑ i, ∫ g, hh δ (col g) (yb i) * (lo g - 6 * μ g)
      ∂(gam 𝕜 (Fin (N + 1)) l) := by
    have h1 : ∀ i, γ₁ * ‖yb i‖ ^ 4 ≤ ∫ g, hh δ (col g) (yb i) * (lo g - 6 * μ g)
        ∂(gam 𝕜 (Fin (N + 1)) l) := by
      intro i
      have := hcore J₁ hJ₁ (yb i) (by rw [hJ₁']; exact hyb i)
      simpa only [hkJ] using this
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => h1 i)
    rw [← Finset.mul_sum, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hγ₁.le
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
      (f := fun i => ‖yb i‖ ^ 2)
    rw [yv_sum hB0, Finset.card_univ, Fintype.card_fin, one_pow] at h2
    rw [inv_le_iff_one_le_mul₀ hn0]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hsumi : Integrable (fun g => ∑ i, hh δ (col g) (yb i) * (lo g - 6 * μ g))
      (gam 𝕜 (Fin (N + 1)) l) := integrable_finsetSum _ fun i _ => hterm i
  have hKx : γ₁ / (2 * n') * T ≤ ∫ g, x g ∂(gam 𝕜 (Fin (N + 1)) l) := by
    have h1 : ∫ g, low g ∂(gam 𝕜 (Fin (N + 1)) l) ≤ ∫ g, x g ∂(gam 𝕜 (Fin (N + 1)) l) :=
      integral_mono_ae ((hsumi.const_mul T).sub (hri.const_mul _)) hxi hxlow
    refine le_trans ?_ h1
    simp only [low]
    rw [integral_sub (hsumi.const_mul T) (hri.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => hterm i]
    have h2 := mul_le_mul_of_nonneg_left hmain hT0.le
    have h3 := mul_le_mul_of_nonneg_left hrm (by positivity : 0 ≤ 5 * T * n')
    have h4 := mul_le_mul_of_nonneg_left hKM hT0.le
    have h5 : T * (γ₁ / n') = 2 * (γ₁ / (2 * n') * T) := by field_simp
    have h6 : 5 * T * n' * (K / M) = T * (5 * n' * (K / M)) := by ring
    linarith
  have hfin := gain_int (μ := gam 𝕜 (Fin (N + 1)) l) mS hS0 (by positivity) hSB hxi hKx hc0.le
    (e := fun g => nuclearNorm (H - algG (G1 δ) c (col g) (H * col g))) (fun g => nuc_nonneg _) (by
      filter_upwards [hA, hνT] with g hg hν
      exact near1_pt hJ hw hdw hg hδ hc0.le ((mul_le_mul_of_nonneg_left hν hc0.le).trans hcT))
  refine hfin.trans (le_of_eq ?_)
  congr 1; ring

end SketchReal
