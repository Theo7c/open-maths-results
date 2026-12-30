import RUBIN55.CapUpper

/-! Definitions: filled Julia set, Julia set, logarithmic energy and capacity in the usual form, and
the Widom factor built on them. The least sup norm `chebNorm` is the one of `RUBIN55.Final`. -/

open Set Filter MeasureTheory Polynomial Topology

namespace WidomJulia

/-- Filled Julia set of a polynomial: the points with bounded forward orbit. -/
def filled (P : ℂ[X]) : Set ℂ :=
  {z | Bornology.IsBounded (range fun n : ℕ => (fun x => P.eval x)^[n] z)}

/-- Julia set of a polynomial: the boundary of the filled Julia set. -/
def julia (P : ℂ[X]) : Set ℂ := frontier (filled P)

/-- Positive part of `log (1 / |z - w|)`, equal to `+∞` at `z = w`. -/
noncomputable def kpos (p : ℂ × ℂ) : ENNReal := (-ENNReal.log ‖p.1 - p.2‖ₑ).toENNReal

/-- Negative part of `log (1 / |z - w|)`. -/
noncomputable def kneg (p : ℂ × ℂ) : ENNReal := (ENNReal.log ‖p.1 - p.2‖ₑ).toENNReal

/-- Logarithmic energy `I(μ) = ∬ log (1 / |z - w|) dμ(z) dμ(w)`, with value in `[-∞, +∞]`. -/
noncomputable def energy (μ : Measure ℂ) : EReal :=
  ((∫⁻ z, ∫⁻ w, kpos (z, w) ∂μ ∂μ : ENNReal) : EReal) - ((∫⁻ z, ∫⁻ w, kneg (z, w) ∂μ ∂μ : ENNReal) : EReal)

/-- Logarithmic capacity `exp (- inf I(μ))`, written as the supremum of `exp (- I(μ))` over the
Borel probability measures `μ` on `E`. -/
noncomputable def logCap (E : Set ℂ) : ENNReal :=
  ⨆ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), EReal.exp (-energy μ)

/-- The Widom factor `W_n(E) = ‖T_n‖_E / Cap(E)^n`. -/
noncomputable def widom (n : ℕ) (E : Set ℂ) : ENNReal := RUBIN55.chebNorm n E / logCap E ^ n

lemma measurable_kneg : Measurable kneg := by
  unfold kneg; fun_prop

lemma measurable_kpos : Measurable kpos := by
  unfold kpos; fun_prop

lemma kpos_diag (z : ℂ) : kpos (z, z) = ⊤ := by simp [kpos]

lemma log_enorm {x : ℂ} (hx : x ≠ 0) : ENNReal.log ‖x‖ₑ = ((Real.log ‖x‖ : ℝ) : EReal) := by
  rw [← ofReal_norm, ENNReal.log_ofReal, ite_eq_right (not_le.2 (norm_pos_iff.2 hx))]

lemma ofReal_ker (M : ℕ) (p : ℂ × ℂ) : ENNReal.ofReal (RUBIN55.ker M p) = kneg p := by
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  by_cases h : p.1 - p.2 = 0
  · simp [RUBIN55.ker, kneg, h, max_eq_right (Real.exp_pos _).le]
  · have hp := norm_pos_iff.2 h
    rw [kneg, log_enorm h, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      RUBIN55.ker]
    rcases le_total ‖p.1 - p.2‖ (Real.exp (-(M : ℝ))) with h1 | h1
    · rw [max_eq_right h1, Real.log_exp, ENNReal.ofReal_of_nonpos (by linarith),
        ENNReal.ofReal_of_nonpos]
      have := Real.log_le_log hp h1
      rw [Real.log_exp] at this; linarith
    · rw [max_eq_left h1]

lemma ofReal_neg_ker (M : ℕ) (p : ℂ × ℂ) :
    ENNReal.ofReal (-RUBIN55.ker M p) = min (kpos p) M := by
  by_cases h : p.1 - p.2 = 0
  · simp [RUBIN55.ker, kpos, h, max_eq_right (Real.exp_pos _).le]
  · have hp := norm_pos_iff.2 h
    rw [kpos, log_enorm h, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toReal_coe, RUBIN55.ker, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_min]
    congr 1
    rcases le_total ‖p.1 - p.2‖ (Real.exp (-(M : ℝ))) with h1 | h1
    · have := Real.log_le_log hp h1
      rw [Real.log_exp] at this
      rw [max_eq_right h1, Real.log_exp, min_eq_right (by linarith), neg_neg]
    · have := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at this
      rw [max_eq_left h1, min_eq_left (by linarith)]

/-- For one measure on a bounded set, the cut-off form of the energy is the energy. -/
lemma exp_neg_energy {E : Set ℂ} {B : ℝ} (hB : ∀ z ∈ E, ‖z‖ ≤ B) (h1 : 1 ≤ B)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ E) :
    EReal.exp (-energy μ) = ⨅ M : ℕ, ENNReal.ofReal (Real.exp (∫ z, ∫ w,
      Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂μ ∂μ)) := by
  have hI := RUBIN55.integrable_ker hB h1 hμ
  set N : ENNReal := ∫⁻ p, kneg p ∂(μ.prod μ) with hN
  set Q : ℕ → ENNReal := fun M => ∫⁻ p, min (kpos p) M ∂(μ.prod μ) with hQ
  have hNt : N ≠ ⊤ := by
    have := (hI 0).lintegral_lt_top
    simp only [ofReal_ker] at this
    exact this.ne
  have hQt : ∀ M, Q M ≠ ⊤ := fun M => by
    have := (hI M).neg.lintegral_lt_top
    simp only [Pi.neg_apply, ofReal_neg_ker] at this
    exact this.ne
  have hsup : ⨆ M, Q M = ∫⁻ p, kpos p ∂(μ.prod μ) := by
    rw [hQ, ← lintegral_iSup (fun M => measurable_kpos.min measurable_const)
      (fun a b hab p => min_le_min le_rfl (by exact_mod_cast hab))]
    refine lintegral_congr fun p => ?_
    have := inf_iSup_eq (kpos p) (fun M : ℕ => (M : ENNReal))
    rw [ENNReal.iSup_natCast, inf_top_eq] at this
    exact this.symm
  have hmono : Monotone Q := fun a b hab =>
    lintegral_mono fun p => min_le_min le_rfl (by exact_mod_cast hab)
  have hE : energy μ = ((⨆ M, Q M : ENNReal) : EReal) - (N : EReal) := by
    rw [energy, hsup, hN, lintegral_prod _ measurable_kpos.aemeasurable,
      lintegral_prod _ measurable_kneg.aemeasurable]
  have hval : ∀ M : ℕ, ENNReal.ofReal (Real.exp (∫ z, ∫ w,
      Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂μ ∂μ))
      = EReal.exp (-((Q M : EReal) - (N : EReal))) := fun M => by
    have e1 : ∫ z, ∫ w, Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂μ ∂μ
        = N.toReal - (Q M).toReal := by
      have := integral_prod _ (hI M)
      simp only [RUBIN55.ker] at this
      rw [← this]
      have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI M)
      simp only [ofReal_ker, ofReal_neg_ker] at h2
      exact h2
    rw [e1, ← EReal.exp_coe]
    congr 1
    rw [← EReal.coe_ennreal_toReal hNt, ← EReal.coe_ennreal_toReal (hQt M)]
    norm_cast
    ring
  simp only [hval]
  have ht : Tendsto (fun M => EReal.exp (-((Q M : EReal) - (N : EReal)))) atTop
      (𝓝 (EReal.exp (-energy μ))) := by
    rw [hE]
    have a1 : Tendsto (fun M => (Q M : EReal)) atTop (𝓝 ((⨆ M, Q M : ENNReal) : EReal)) :=
      (continuous_coe_ennreal_ereal.tendsto _).comp (tendsto_atTop_iSup hmono)
    have a2 : Tendsto (fun M => (Q M : EReal) - (N : EReal)) atTop
        (𝓝 (((⨆ M, Q M : ENNReal) : EReal) - (N : EReal))) := by
      rw [← EReal.coe_ennreal_toReal hNt]
      simp only [sub_eq_add_neg, ← EReal.coe_neg]
      exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
        (Or.inr (EReal.coe_ne_top _))).tendsto.comp (a1.prodMk_nhds tendsto_const_nhds)
    exact (ENNReal.continuous_exp.tendsto _).comp ((continuous_neg.tendsto _).comp a2)
  have hanti : Antitone fun M => EReal.exp (-((Q M : EReal) - (N : EReal))) := fun a b hab =>
    EReal.exp_monotone (EReal.neg_le_neg_iff.2
      (EReal.sub_le_sub (by exact_mod_cast hmono hab) le_rfl))
  exact tendsto_nhds_unique ht (tendsto_atTop_iInf hanti)

/-- On bounded sets the capacity of `RUBIN55.Final` is the usual logarithmic capacity. -/
theorem cap_eq_logCap {E : Set ℂ} (hE : Bornology.IsBounded E) : RUBIN55.cap E = logCap E := by
  obtain ⟨B, hB⟩ := hE.exists_norm_le
  refine iSup_congr fun μ => iSup_congr fun hP => iSup_congr fun hnull => ?_
  exact (exp_neg_energy (B := max B 1) (fun z hz => (hB z hz).trans (le_max_left _ _))
    (le_max_right _ _) μ (by rw [ae_iff]; exact hnull)).symm

end WidomJulia

#print axioms WidomJulia.cap_eq_logCap
