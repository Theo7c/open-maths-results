import TStarBall

/-! Rays of a convex body, the radial function of `conv(B ∪ {±D u})`, and polar coordinates. -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace TStar

/-- Formula (2) of the note: radial function of `conv(B ∪ {±D u₁})` at a unit vector `θ`,
as a function of `c = |θ · u₁|`. -/
def rhoC (D c : ℝ) : ℝ :=
  if 1 / D ≤ c then D / (c + √(1 - c ^ 2) * √(D ^ 2 - 1)) else 1

lemma rhoC_facts {D c : ℝ} (hD : 1 < D) (hc : 1 / D ≤ c) (hc1 : c ≤ 1) :
    0 < c + √(1 - c ^ 2) * √(D ^ 2 - 1) ∧ c + √(1 - c ^ 2) * √(D ^ 2 - 1) ≤ D := by
  have hD0 : 0 < D := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hs := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  have he := Real.sq_sqrt (show 0 ≤ D ^ 2 - 1 by nlinarith)
  refine ⟨by positivity, ?_⟩
  set s := √(1 - c ^ 2)
  set e := √(D ^ 2 - 1)
  refine le_of_sq_le_sq ?_ hD0.le
  nlinarith [sq_nonneg (c * e - s)]

lemma one_le_rhoC {D c : ℝ} (hD : 1 < D) (hc1 : c ≤ 1) : 1 ≤ rhoC D c := by
  unfold rhoC
  split_ifs with h
  · obtain ⟨h1, h2⟩ := rhoC_facts hD h hc1
    rwa [one_le_div h1]
  · exact le_rfl

lemma rhoC_mem_aux {K : Set E3} (hK : Convex ℝ K) (hB : closedBall 0 1 ⊆ K) {D : ℝ} (hD : 1 < D)
    {u θ : E3} (hu : ‖u‖ = 1) (hθ : ‖θ‖ = 1) (hDu : D • u ∈ K) (hc : 1 / D ≤ ⟪θ, u⟫) :
    rhoC D ⟪θ, u⟫ • θ ∈ K := by
  have hc1 : ⟪θ, u⟫ ≤ 1 := by simpa [hu, hθ] using real_inner_le_norm θ u
  obtain ⟨h1, h2⟩ := rhoC_facts hD hc hc1
  rw [rhoC, if_pos hc]
  set c := ⟪θ, u⟫ with hcdef
  have hD0 : 0 < D := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hs := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  have he := Real.sq_sqrt (show 0 ≤ D ^ 2 - 1 by nlinarith)
  have hs0 := Real.sqrt_nonneg (1 - c ^ 2)
  have he0 : 0 < √(D ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  set s := √(1 - c ^ 2)
  set e := √(D ^ 2 - 1)
  set p := D / (c + s * e) with hp
  have hp1 : 1 ≤ p := (one_le_div h1).2 h2
  have hpe : p * c + p * s * e = D := by rw [hp]; field_simp
  set k := D * (p * s) / e with hk
  have hke : k * e = D * (p * s) := by rw [hk]; field_simp
  have hk0 : 0 ≤ k := by positivity
  have hDc : 1 ≤ D * c := by rwa [div_le_iff₀ hD0, mul_comm] at hc
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one he0]
    have : 1 ≤ D * (p * c) := by nlinarith
    have : D * (p * s) * e ≤ e * e := by nlinarith
    exact le_of_mul_le_mul_right this he0
  have hn : ‖p • θ - (1 - k) • (D • u)‖ = k := by
    have h3 : ‖p • θ - (1 - k) • (D • u)‖ ^ 2 = k ^ 2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul, hu, hθ, inner_smul_left, inner_smul_right, ← hcdef, Real.norm_eq_abs,
        mul_one, mul_pow, sq_abs, RCLike.conj_to_real]
      have h4 : (p * c - (1 - k) * D) * e = p * s := by
        have : (p * c - D) = - (p * s * e) := by linarith
        calc (p * c - (1 - k) * D) * e = (p * c - D) * e + D * (k * e) := by ring
          _ = p * s * (D ^ 2 - e ^ 2) := by rw [this, hke]; ring
          _ = p * s := by rw [he]; ring
      have h5 : ((p * s) ^ 2 + (p * c - (1 - k) * D) ^ 2) * e ^ 2 = k ^ 2 * e ^ 2 := by
        calc _ = (p * s) ^ 2 * e ^ 2 + ((p * c - (1 - k) * D) * e) ^ 2 := by ring
          _ = (k * e) ^ 2 := by rw [h4, hke, he]; ring
          _ = _ := by ring
      have h6 := mul_right_cancel₀ (by positivity) h5
      rw [← h6, mul_pow, hs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hk0).1 h3
  rcases hk0.eq_or_lt with h0 | h0
  · rw [← h0, norm_eq_zero, sub_eq_zero] at hn
    rw [hn]; simpa using hDu
  · have hw : k⁻¹ • (p • θ - (1 - k) • (D • u)) ∈ K := by
      apply hB
      rw [mem_closedBall, dist_zero_right, norm_smul, hn, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
    have h := hK hDu hw (sub_nonneg.2 hk1) hk0 (by ring)
    rwa [smul_inv_smul₀ h0.ne', add_sub_cancel] at h

/-- The certain part: the segment up to `rhoC` lies in `K`. -/
theorem rhoC_mem {K : Set E3} (hK : Convex ℝ K) (hB : closedBall 0 1 ⊆ K)
    (hs : ∀ y ∈ K, -y ∈ K) {D : ℝ} (hD : 1 < D)
    {u θ : E3} (hu : ‖u‖ = 1) (hθ : ‖θ‖ = 1) (hDu : D • u ∈ K) :
    rhoC D |⟪θ, u⟫| • θ ∈ K := by
  by_cases hc : 1 / D ≤ |⟪θ, u⟫|
  · rcases abs_cases ⟪θ, u⟫ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hc ⊢
      exact rhoC_mem_aux hK hB hD hu hθ hDu hc
    · rw [h, ← inner_neg_right] at hc ⊢
      exact rhoC_mem_aux hK hB hD (by simpa) hθ (by simpa using hs _ hDu) hc
  · rw [rhoC, if_neg hc]
    exact hB (by simp [hθ])

/-- The radial function of `K` in direction `θ`. -/
theorem exists_radius {K : Set E3} (hK : Convex ℝ K) (hc : IsCompact K) (hB : closedBall 0 1 ⊆ K)
    {θ : E3} (hθ : ‖θ‖ = 1) {a : ℝ} (ha : 0 ≤ a) (haK : a • θ ∈ K) :
    ∃ ρ, a ≤ ρ ∧ ρ • θ ∈ K ∧ ∀ r, 0 < r → (r • θ ∈ K ↔ r ≤ ρ) := by
  let A : Set ℝ := {r | 0 ≤ r ∧ r • θ ∈ K}
  have hcl : IsClosed A := isClosed_Ici.inter (hc.isClosed.preimage (by fun_prop))
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hbd : BddAbove A := by
    refine ⟨R, fun r hr => ?_⟩
    have := hR hr.2
    rw [mem_closedBall, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self r).trans this
  have haA : a ∈ A := ⟨ha, haK⟩
  have hm := hcl.csSup_mem ⟨a, haA⟩ hbd
  refine ⟨sSup A, le_csSup hbd haA, hm.2, fun r hr => ⟨fun h => le_csSup hbd ⟨hr.le, h⟩, fun h => ?_⟩⟩
  have hp : 0 < sSup A := hr.trans_le h
  have h0 : (0 : E3) ∈ K := hB (by simp)
  have := hK.smul_mem_of_zero_mem h0 hm.2 (t := r / sSup A)
    ⟨by positivity, (div_le_one hp).2 h⟩
  rwa [smul_smul, div_mul_cancel₀ _ hp.ne'] at this

/-- The surface measure on the unit sphere of `ℝ³` (total mass `4π`). -/
abbrev sigma : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere

/-- Polar coordinates in `ℝ³`. -/
theorem polar {f : E3 → ℝ} (hf : Integrable f) :
    Integrable (fun θ : sphere (0 : E3) 1 => ∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (θ : E3))) sigma ∧
    ∫ y, f y = ∫ θ, ∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (θ : E3)) ∂volume ∂sigma := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ E3 - 1 = 2 := by simp
  rw [hd] at hmp
  let G : sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ := fun p => f ((p.2 : ℝ) • (p.1 : E3))
  have hG : ∀ x : ({0}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x) = f x := by
    intro x
    have : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [G, smul_smul, this]
  have hin : ∀ θ : sphere (0 : E3) 1, ∫ r, G (θ, r) ∂(Measure.volumeIoiPow 2) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (θ : E3)) := by
    intro θ
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
      ← integral_subtype_comap measurableSet_Ioi fun r : ℝ => r ^ 2 * f (r • (θ : E3))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [G, NNReal.smul_def, smul_eq_mul]
    rw [Real.coe_toNNReal _ (by positivity)]
  have hint : Integrable G (sigma.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : G ∘ homeomorphUnitSphereProd E3 = f ∘ Subtype.val := funext hG
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  constructor
  · simpa only [hin] using hint.integral_prod_left
  · simp only [← hin]
    rw [← integral_prod _ hint, ← hmp.integral_comp (Homeomorph.measurableEmbedding _)]
    simp only [hG]
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]

end TStar
