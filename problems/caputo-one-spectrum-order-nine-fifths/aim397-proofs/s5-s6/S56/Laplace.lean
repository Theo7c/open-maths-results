import S56.Density

/-!
# AIM 397, Section 5.1: the Laplace formula (5.1), and the open statement `Sec5`
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

variable {n : ℕ} {S : Finset (Fin (n + 1))}

/-! ## A signed density as a difference of two image measures -/

section signed

lemma abs_max_zero_le (x : ℝ) : |max x 0| ≤ |x| := by
  rw [abs_of_nonneg (le_max_right x 0)]
  exact max_le (le_abs_self _) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {g : Ω → ℝ} {V : Ω → ℝ}

/-- The image under `V` of the positive part of `g m`. -/
noncomputable def pos (m : Measure Ω) (g V : Ω → ℝ) : Measure ℝ :=
  (m.withDensity fun x => ENNReal.ofReal (g x)).map V

lemma integral_pos (hg : Measurable g) (hV : Measurable V) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ v, F v ∂pos m g V = ∫ x, max (g x) 0 * F (V x) ∂m := by
  rw [pos, integral_map hV.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

lemma integrable_pos (hg : Measurable g) (hV : Measurable V) {F : ℝ → ℝ} (hF : Measurable F)
    (hi : Integrable (fun x => F (V x) * g x) m) : Integrable F (pos m g V) := by
  rw [pos, integrable_map_measure hF.aestronglyMeasurable hV.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal (by simp)]
  refine hi.mono (Measurable.aestronglyMeasurable ?_) (.of_forall fun x => ?_)
  · exact hg.ennreal_ofReal.ennreal_toReal.smul (hF.comp hV)
  · simp only [ENNReal.toReal_ofReal', smul_eq_mul, Function.comp, norm_mul, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_max_zero_le _) (abs_nonneg _)

lemma pos_sub (hg : Measurable g) (hV : Measurable V) {F : ℝ → ℝ} (hF : Measurable F)
    (hi : Integrable (fun x => F (V x) * g x) m) :
    ∫ v, F v ∂pos m g V - ∫ v, F v ∂pos m (fun x => -g x) V = ∫ x, F (V x) * g x ∂m := by
  have aux : ∀ g' : Ω → ℝ, Measurable g' → Integrable (fun x => F (V x) * g' x) m →
      Integrable (fun x => max (g' x) 0 * F (V x)) m := by
    intro g' hg' hi'
    refine hi'.mono ((hg'.max measurable_const).mul (hF.comp hV)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_max_zero_le _) (norm_nonneg _)
  rw [integral_pos hg hV hF, integral_pos (g := fun x => -g x) hg.neg hV hF, ← integral_sub (aux g hg hi)
    (aux (fun x => -g x) hg.neg (by simpa using hi.neg))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rcases le_total (g x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma pos_univ (hg : Measurable g) (hV : Measurable V) :
    pos m g V univ + pos m (fun x => -g x) V univ = ∫⁻ x, ENNReal.ofReal |g x| ∂m := by
  rw [pos, pos, Measure.map_apply hV .univ, Measure.map_apply hV .univ, preimage_univ,
    withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ,
    ← lintegral_add_left hg.ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rcases le_total (g x) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, zero_add, abs_of_nonpos h]
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero, abs_of_nonneg h]

end signed

/-! ## The simplex -/

lemma simplex_univ_good : ∀ᵐ l ∂simplex (Finset.univ : Finset (Fin (n + 1))),
    (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 :=
  (simplex_ae Finset.univ_nonempty).mono fun _ h => ⟨h.1, h.2.2⟩

/-- `∫_Σ ∏ p(x_h) = m^n/n!`. -/
lemma integral_gfun {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M) :
    ∫ l, gfun p l ∂simplex (Finset.univ : Finset (Fin (n + 1))) =
      (∫ t in Ioo (0 : ℝ) 1, p t) ^ n / n.factorial := by
  have h := chain hp hM (0 : Fin (n + 1)) 1
  have hc : (Finset.Ioi (0 : Fin (n + 1))).card = n := by simp
  have hu : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext i; simp
  rw [hc, hu, one_pow, one_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun l => ?_)
  simp only [gfun, chainProd, one_mul, tail]
  exact (Fin.prod_Ioi_zero fun h => p (∑ j ∈ Finset.Ici h, l j)).symm

lemma simplex_mass : (simplex (Finset.univ : Finset (Fin (n + 1)))).real univ =
    1 / n.factorial := by
  have := integral_gfun (n := n) (p := fun _ => 1) continuous_const (M := 1) (by simp)
  simpa [gfun] using this

/-! ## The expansion over `S` -/

/-- The coefficient of `μ_{n,S}`, with the factor `c^k`. -/
noncomputable def coef (S : Finset (Fin (n + 1))) : ℝ :=
  (-1) ^ S.card * (alpha ^ Sᶜ.card)⁻¹ * c ^ S.card

/-- `1/α - c∫ e^{-ρl(1+r)} a_i(r) dr`, which is `e^{-ρl} ρ^{α-1} e(l)` (`i < n`). -/
noncomputable def cutFac (ρ : ℝ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  1 / alpha - c * ∫ r in Ioi (0 : ℝ), cutKer i r * Real.exp (-(ρ * (x * (1 + r))))

lemma Ker.expand (h : Ker) (ρ : ℝ) (l : Fin (n + 1) → ℝ) :
    ∏ i, cutFac ρ i (l i) =
      ∑ S : Finset (Fin (n + 1)), coef S * ∫ r, Real.exp (-(ρ * Vfun S (l, r))) ∂ray S := by
  unfold cutFac
  rw [Finset.prod_sub, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : ∀ r, Real.exp (-(ρ * Vfun S (l, r))) =
      ∏ i ∈ S, Real.exp (-(ρ * (l i * (1 + r i)))) := by
    intro r
    rw [← Real.exp_sum, Vfun, Finset.mul_sum, Finset.sum_neg_distrib]
  simp only [e]
  rw [h.integral_ray S fun i t => Real.exp (-(ρ * (l i * (1 + t)))), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, ← Finset.compl_eq_univ_sdiff, coef, one_div, inv_pow]
  ring

end AIM397.S56
