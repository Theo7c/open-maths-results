import TStarRay

/-! The two-cap inequality (T*), with an arbitrary integrable majorant, then with the supremum. -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace TStar

/-- Volume of the cap of `S` in direction `u` at height `a`. -/
def cap (S : Set E3) (u : E3) (a : ℝ) : ℝ := volume.real {y : E3 | y ∈ S ∧ a ≤ ⟪y, u⟫}

/-- Half the indicator of the two-sided cap `|y · u| ≥ a`. -/
def half (u : E3) (a : ℝ) : E3 → ℝ := {y : E3 | a ≤ |⟪y, u⟫|}.indicator fun _ => 1 / 2

/-- The test function `g` of the note. -/
def g (lam D : ℝ) (u0 u1 : E3) (q : Fin 3 → Fin 3 → ℝ) (y : E3) : ℝ :=
  half u1 (lam * D) y - half u0 lam y + quad q y

lemma measurableSet_abs (u : E3) (a : ℝ) : MeasurableSet {y : E3 | a ≤ |⟪y, u⟫|} :=
  (isClosed_le continuous_const (by fun_prop)).measurableSet

lemma measurable_half (u : E3) (a : ℝ) : Measurable (half u a) :=
  measurable_const.indicator (measurableSet_abs u a)

lemma measurable_g (lam D u0 u1 q) : Measurable (g lam D u0 u1 q) :=
  ((measurable_half _ _).sub (measurable_half _ _)).add (continuous_quad q).measurable

lemma half_bound (u : E3) (a : ℝ) (y : E3) : 0 ≤ half u a y ∧ half u a y ≤ 1 / 2 := by
  unfold half indicator; split_ifs <;> norm_num

lemma integrableOn_half {S : Set E3} (hS : IsCompact S) (u : E3) (a : ℝ) :
    IntegrableOn (half u a) S :=
  (integrableOn_const (hS.measure_lt_top.ne)).indicator (measurableSet_abs u a)

lemma integrableOn_quad {S : Set E3} (hS : IsCompact S) (q) : IntegrableOn (quad q) S :=
  (continuous_quad q).continuousOn.integrableOn_compact hS

lemma integrableOn_g {S : Set E3} (hS : IsCompact S) (lam D u0 u1 q) :
    IntegrableOn (g lam D u0 u1 q) S :=
  ((integrableOn_half hS _ _).sub (integrableOn_half hS _ _)).add (integrableOn_quad hS q)

/-- For a symmetric body, half of the two-sided cap is the one-sided cap. -/
lemma integral_half {S : Set E3} (hS : IsCompact S) (hs : ∀ y ∈ S, -y ∈ S) (u : E3) {a : ℝ}
    (ha : 0 < a) : ∫ y in S, half u a y = cap S u a := by
  let A : Set E3 := {y : E3 | y ∈ S ∧ a ≤ ⟪y, u⟫}
  have hA : MeasurableSet A := hS.measurableSet.inter
    (isClosed_le continuous_const (by fun_prop : Continuous fun y : E3 => ⟪y, u⟫)).measurableSet
  have hfin : volume A ≠ ⊤ := ((measure_mono fun y hy => hy.1).trans_lt hS.measure_lt_top).ne
  have e : S ∩ {y : E3 | a ≤ |⟪y, u⟫|} = A ∪ -A := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, Set.mem_neg, A, inner_neg_left, le_abs]
    constructor
    · rintro ⟨h, h1 | h1⟩
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨hs _ h, h1⟩
    · rintro (⟨h, h1⟩ | ⟨h, h1⟩)
      · exact ⟨h, Or.inl h1⟩
      · exact ⟨by simpa using hs _ h, Or.inr h1⟩
  have hd : Disjoint A (-A) := by
    rw [Set.disjoint_left]
    intro y h1 h2
    have h3 := h1.2
    have h4 : a ≤ ⟪-y, u⟫ := h2.2
    rw [inner_neg_left] at h4
    linarith
  have hneg : volume.real (-A) = volume.real A := by
    simp only [measureReal_def, Measure.measure_neg]
  unfold half
  rw [setIntegral_indicator (measurableSet_abs u a), setIntegral_const, e,
    measureReal_union hd hA.neg hfin (by rwa [Measure.measure_neg]), hneg, smul_eq_mul]
  change _ = volume.real A
  ring

lemma integral_g {S : Set E3} (hS : IsCompact S) (hs : ∀ y ∈ S, -y ∈ S) {lam D : ℝ}
    (hl : 0 < lam) (hD : 0 < D) (u0 u1 : E3) {q} (hq : ∫ y in S, quad q y = 0) :
    ∫ y in S, g lam D u0 u1 q y = cap S u1 (lam * D) - cap S u0 lam := by
  have h1 := integrableOn_half hS u1 (lam * D)
  have h2 := integrableOn_half hS u0 lam
  have h3 : IntegrableOn (fun y => half u1 (lam * D) y - half u0 lam y) S := h1.sub h2
  unfold g
  rw [integral_add h3 (integrableOn_quad hS q), integral_sub h1 h2, hq,
    integral_half hS hs _ (by positivity), integral_half hS hs _ hl, add_zero]

/-- `∫_1^p r² g(rθ) dr`. -/
def Phi (lam D : ℝ) (u0 u1 : E3) (q : Fin 3 → Fin 3 → ℝ) (θ : E3) (p : ℝ) : ℝ :=
  ∫ r in (1 : ℝ)..p, r ^ 2 * g lam D u0 u1 q (r • θ)

/-- The values `p` allowed at `θ`: `ρ_C(θ) ≤ p ≤ min(D, 1/|θ·u₀|)` (last bound void if
`θ·u₀ = 0`). -/
def allowed (D : ℝ) (u0 u1 θ : E3) : Set ℝ :=
  {p | rhoC D |⟪θ, u1⟫| ≤ p ∧ p ≤ D ∧ p * |⟪θ, u0⟫| ≤ 1}

/-- **(T*) with a majorant.** `M` may be any integrable function (for example a step function
coming from a certificate) which bounds `∫_1^p r² g(rθ) dr` for every allowed `p`. -/
theorem tstar_majorant {K : Set E3} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ y ∈ K, -y ∈ K) {lam D : ℝ} (hlam : 0 < lam) (hD : 1 < D) {u0 u1 : E3}
    (hu0 : ‖u0‖ = 1) (hu1 : ‖u1‖ = 1)
    (hball : closedBall 0 1 ⊆ K) (hsub : K ⊆ closedBall 0 D) (hslab : ∀ y ∈ K, |⟪y, u0⟫| ≤ 1)
    (hapex : D • u1 ∈ K) (hcap : cap K u0 lam = cap K u1 (lam * D))
    {q : Fin 3 → Fin 3 → ℝ} (htr : ∑ i, q i i = 0) (hq : ∫ y in K, quad q y = 0)
    {M : sphere (0 : E3) 1 → ℝ} (hM : Integrable M sigma)
    (hbound : ∀ θ : sphere (0 : E3) 1, ∀ p ∈ allowed D u0 u1 θ, Phi lam D u0 u1 q θ p ≤ M θ) :
    Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0 ≤ ∫ θ, M θ ∂sigma := by
  have hD0 : 0 < D := by linarith
  have hBc : IsCompact (closedBall (0 : E3) 1) := isCompact_closedBall _ _
  let f : E3 → ℝ := (K \ closedBall 0 1).indicator (g lam D u0 u1 q)
  have hm : MeasurableSet (K \ closedBall (0 : E3) 1) :=
    hcomp.measurableSet.diff hBc.measurableSet
  have hgK := integrableOn_g hcomp lam D u0 u1 q
  have hf : Integrable f := (integrable_indicator_iff hm).2 (hgK.mono_set sdiff_subset)
  have hfi : ∫ y, f y = Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0 := by
    rw [integral_indicator hm, setIntegral_sdiff hBc.measurableSet hgK hball,
      integral_g hcomp hsymm hlam hD0 u0 u1 hq, hcap,
      integral_g hBc (fun y hy => by simpa using hy) hlam hD0 u0 u1 (ball_quad htr),
      ← cap_sub hu0 hu1]
    simp only [cap]; ring
  obtain ⟨hpi, hpe⟩ := polar hf
  rw [← hfi, hpe]
  refine integral_mono hpi hM fun θ => ?_
  have hθ : ‖(θ : E3)‖ = 1 := by simp
  have hc1 : |⟪(θ : E3), u1⟫| ≤ 1 := by
    simpa [hu1, hθ] using abs_real_inner_le_norm (θ : E3) u1
  have h1 := one_le_rhoC hD hc1
  obtain ⟨ρ, hρ, hρK, hray⟩ := exists_radius hconv hcomp hball hθ (by linarith)
    (rhoC_mem hconv hball hsymm hD hu1 hθ hapex)
  have hρ1 : 1 ≤ ρ := h1.trans hρ
  have hal : ρ ∈ allowed D u0 u1 θ := by
    refine ⟨hρ, ?_, ?_⟩
    · have := hsub hρK
      rwa [mem_closedBall, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at this
    · have := hslab _ hρK
      rwa [real_inner_smul_left, abs_mul, abs_of_pos (show 0 < ρ by linarith)] at this
  refine le_of_eq_of_le ?_ (hbound θ ρ hal)
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * f (r • (θ : E3)) =
      (Ioc 1 ρ).indicator (fun r => r ^ 2 * g lam D u0 u1 q (r • (θ : E3))) r := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    have hiff : r • (θ : E3) ∈ K \ closedBall 0 1 ↔ r ∈ Ioc 1 ρ := by
      rw [mem_sdiff, hray r hr', mem_closedBall, dist_zero_right, norm_smul, hθ, mul_one,
        Real.norm_eq_abs, abs_of_pos hr', not_le, mem_Ioc, and_comm]
    by_cases h : r ∈ Ioc 1 ρ
    · rw [indicator_of_mem h]; simp only [f]; rw [indicator_of_mem (hiff.2 h)]
    · rw [indicator_of_notMem h]; simp only [f]
      rw [indicator_of_notMem (fun h' => h (hiff.1 h')), mul_zero]
  change ∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (θ : E3)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    Phi, intervalIntegral.integral_of_le hρ1]
  congr 2
  ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun h => h.2, fun h => ⟨by linarith [h.1], h⟩⟩

end TStar
