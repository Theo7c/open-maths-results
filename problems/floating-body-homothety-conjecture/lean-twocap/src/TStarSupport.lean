import TStar

/-! The supremum form of (T*), exactly as in Theorem 1 of the note, stated through the support
function. The left side of (T*) is shown to be a genuine (integrable) integral. -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace TStar

/-- Support function. -/
def supp (K : Set E3) (u : E3) : ℝ := sSup ((fun y => ⟪y, u⟫) '' K)

/-- `max_{ρ_C(θ) ≤ p ≤ min(D, 1/|θ·u₀|)} ∫_1^p r² g(rθ) dr`. -/
def supT (lam D : ℝ) (u0 u1 : E3) (q : Fin 3 → Fin 3 → ℝ) (θ : E3) : ℝ :=
  sSup (Phi lam D u0 u1 q θ '' allowed D u0 u1 θ)

/-- upper end of `allowed` -/
def top (D : ℝ) (u0 θ : E3) : ℝ := if D * |⟪θ, u0⟫| ≤ 1 then D else 1 / |⟪θ, u0⟫|

section Integrability
variable {lam D : ℝ} {u0 u1 : E3} {q : Fin 3 → Fin 3 → ℝ}

lemma allowed_eq (hD : 1 < D) {θ : E3} (h1 : 1 ≤ rhoC D |⟪θ, u1⟫|) :
    allowed D u0 u1 θ = Icc (rhoC D |⟪θ, u1⟫|) (top D u0 θ) := by
  ext p
  simp only [allowed, mem_ofPred_eq, mem_Icc, top]
  refine and_congr_right fun hp => ?_
  have hc := abs_nonneg ⟪θ, u0⟫
  split_ifs with h
  · refine ⟨fun h' => h'.1, fun h' => ⟨h', ?_⟩⟩
    nlinarith
  · have hc0 : 0 < |⟪θ, u0⟫| := by
      rcases hc.eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
    rw [le_div_iff₀ hc0]
    refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
    push Not at h
    nlinarith

lemma measurable_integrand (θ : E3) : Measurable fun r : ℝ => r ^ 2 * g lam D u0 u1 q (r • θ) :=
  (by fun_prop : Measurable fun r : ℝ => r ^ 2).mul
    ((measurable_g _ _ _ _ _).comp (by fun_prop : Measurable fun r : ℝ => r • θ))

lemma g_bound (θ : E3) (r : ℝ) :
    |r ^ 2 * g lam D u0 u1 q (r • θ)| ≤ r ^ 2 * (1 / 2 + r ^ 2 * |quad q θ|) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  have h1 := half_bound u1 (lam * D) (r • θ)
  have h2 := half_bound u0 lam (r • θ)
  unfold g
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [quad_smul, abs_mul, abs_of_nonneg (sq_nonneg r)]

lemma continuous_Phi (θ : E3) : Continuous (Phi lam D u0 u1 q θ) := by
  refine intervalIntegral.continuous_primitive (fun a b => ?_) 1
  refine ((by fun_prop : Continuous fun r : ℝ =>
    r ^ 2 * (1 / 2 + r ^ 2 * |quad q θ|)).intervalIntegrable a b).mono_fun
    (measurable_integrand θ).aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  exact (g_bound θ r).trans (le_abs_self _)

lemma quad_bound {θ : E3} (hθ : ‖θ‖ = 1) : |quad q θ| ≤ ∑ i, ∑ j, |q i j| := by
  have hi : ∀ i, |θ i| ≤ 1 := fun i => by simpa [hθ] using PiLp.norm_apply_le θ i
  unfold quad
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by
    nlinarith [hi i, hi j, abs_nonneg (θ i), abs_nonneg (θ j)])

/-- uniform bound for `Phi` -/
def bd (D : ℝ) (q : Fin 3 → Fin 3 → ℝ) : ℝ :=
  D ^ 2 * (1 / 2 + D ^ 2 * ∑ i, ∑ j, |q i j|) * (D - 1)

lemma bd_nonneg (hD : 1 < D) : 0 ≤ bd D q := by
  have : 0 ≤ ∑ i, ∑ j, |q i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have : 0 ≤ D - 1 := by linarith
  unfold bd; positivity

lemma Phi_bound {θ : E3} (hθ : ‖θ‖ = 1) {p : ℝ} (h1 : 1 ≤ p) (h2 : p ≤ D) :
    |Phi lam D u0 u1 q θ p| ≤ bd D q := by
  have h0 : 0 ≤ ∑ i, ∑ j, |q i j| := (abs_nonneg _).trans (quad_bound hθ)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := p)
    (f := fun r => r ^ 2 * g lam D u0 u1 q (r • θ))
    (C := D ^ 2 * (1 / 2 + D ^ 2 * ∑ i, ∑ j, |q i j|)) (fun r hr => by
      rw [uIoc_of_le h1] at hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hrD : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hr0 (hr.2.trans h2) 2
      refine (g_bound θ r).trans ?_
      gcongr
      exact quad_bound hθ)
  refine h.trans ?_
  rw [abs_of_nonneg (by linarith), bd]
  gcongr

lemma measurable_Phi {p : sphere (0 : E3) 1 → ℝ} (hp : Measurable p) :
    Measurable fun θ : sphere (0 : E3) 1 =>
      ∫ r, (Ioc 1 (p θ)).indicator (fun r => r ^ 2 * g lam D u0 u1 q (r • (θ : E3))) r := by
  let F : sphere (0 : E3) 1 × ℝ → ℝ := {x | 1 < x.2 ∧ x.2 ≤ p x.1}.indicator
    fun x => x.2 ^ 2 * g lam D u0 u1 q (x.2 • (x.1 : E3))
  have hF : Measurable F := by
    refine Measurable.indicator ?_ ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hp.comp measurable_fst)))
    exact (by fun_prop : Measurable fun x : sphere (0 : E3) 1 × ℝ => x.2 ^ 2).mul
      ((measurable_g _ _ _ _ _).comp
        (by fun_prop : Measurable fun x : sphere (0 : E3) 1 × ℝ => x.2 • (x.1 : E3)))
  have h := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  exact h.measurable

lemma Phi_eq (θ : E3) {p : ℝ} (hp : 1 ≤ p) : Phi lam D u0 u1 q θ p =
    ∫ r, (Ioc 1 p).indicator (fun r => r ^ 2 * g lam D u0 u1 q (r • θ)) r := by
  rw [Phi, intervalIntegral.integral_of_le hp, integral_indicator measurableSet_Ioc]

lemma sSup_dense {F : ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (hab : a ≤ b)
    (hbd : BddAbove (F '' Icc a b)) :
    sSup (F '' Icc a b) =
      ⨆ n : ℕ, F (a + (TopologicalSpace.denseSeq unitInterval n : ℝ) * (b - a)) := by
  have hmem : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ∈ Icc a b := fun t => by
    have h1 := t.2.1; have h2 := t.2.2
    constructor <;> nlinarith
  have hb : BddAbove (range fun n : ℕ =>
      F (a + (TopologicalSpace.denseSeq unitInterval n : ℝ) * (b - a))) := by
    refine hbd.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨_, hmem _, rfl⟩
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.2 hab).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have key : ∀ t : unitInterval, F (a + (t : ℝ) * (b - a)) ≤
        ⨆ n : ℕ, F (a + (TopologicalSpace.denseSeq unitInterval n : ℝ) * (b - a)) := fun t =>
      (TopologicalSpace.denseRange_denseSeq unitInterval).induction_on t
        (isClosed_le (by fun_prop) continuous_const) fun n => le_ciSup hb n
    rcases hab.eq_or_lt with h | h
    · have : p = a := le_antisymm (hp.2.trans h.ge) hp.1
      simpa [this] using key 0
    · have h' : 0 < b - a := by linarith
      have := key ⟨(p - a) / (b - a), div_nonneg (by linarith [hp.1]) h'.le,
        (div_le_one h').2 (by linarith [hp.2])⟩
      simpa [div_mul_cancel₀ _ h'.ne'] using this
  · exact ciSup_le fun n => le_csSup hbd ⟨_, hmem _, rfl⟩

lemma sphere_facts (hD : 1 < D) (hu1 : ‖u1‖ = 1) (θ : sphere (0 : E3) 1) :
    ‖(θ : E3)‖ = 1 ∧ 1 ≤ rhoC D |⟪(θ : E3), u1⟫| := by
  have hθ : ‖(θ : E3)‖ = 1 := by simp
  exact ⟨hθ, one_le_rhoC hD (by simpa [hu1, hθ] using abs_real_inner_le_norm (θ : E3) u1)⟩

lemma bddAbove_Phi (hD : 1 < D) (hu1 : ‖u1‖ = 1) (θ : sphere (0 : E3) 1) :
    BddAbove (Phi lam D u0 u1 q θ '' allowed D u0 u1 θ) := by
  obtain ⟨hθ, h1⟩ := sphere_facts hD hu1 θ
  refine ⟨bd D q, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans (Phi_bound hθ (h1.trans hp.1) hp.2.1)

/-- The left side of (T*) is an honest integral. -/
theorem integrable_supT (hD : 1 < D) (hu1 : ‖u1‖ = 1) :
    Integrable (fun θ : sphere (0 : E3) 1 => supT lam D u0 u1 q θ) sigma := by
  let a : sphere (0 : E3) 1 → ℝ := fun θ => rhoC D |⟪(θ : E3), u1⟫|
  let b : sphere (0 : E3) 1 → ℝ := fun θ => top D u0 θ
  have hc : ∀ u : E3, Measurable fun θ : sphere (0 : E3) 1 => |⟪(θ : E3), u⟫| := fun u =>
    (by fun_prop : Continuous fun θ : sphere (0 : E3) 1 => |⟪(θ : E3), u⟫|).measurable
  have hr : Measurable (rhoC D) := by
    unfold rhoC
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have ha : Measurable a := hr.comp (hc u1)
  have hb : Measurable b := by
    simp only [b, top]
    exact Measurable.ite (measurableSet_le ((hc u0).const_mul D) measurable_const)
      measurable_const ((hc u0).const_div 1)
  have he : (fun θ : sphere (0 : E3) 1 => supT lam D u0 u1 q θ) = fun θ => if a θ ≤ b θ then
      ⨆ n : ℕ, ∫ r, (Ioc 1 (a θ + (TopologicalSpace.denseSeq unitInterval n : ℝ) *
        (b θ - a θ))).indicator (fun r => r ^ 2 * g lam D u0 u1 q (r • (θ : E3))) r else 0 := by
    funext θ
    obtain ⟨hθ, h1⟩ := sphere_facts hD hu1 θ
    have hB := bddAbove_Phi (lam := lam) (u0 := u0) (q := q) hD hu1 θ
    have h1' : 1 ≤ a θ := h1
    rw [supT]
    rw [allowed_eq hD h1] at hB ⊢
    split_ifs with h
    · rw [sSup_dense (continuous_Phi _) h hB]
      refine iSup_congr fun n => Phi_eq _ ?_
      have := (TopologicalSpace.denseSeq unitInterval n).2.1
      nlinarith
    · rw [Icc_eq_empty h, image_empty, Real.sSup_empty]
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (bd D q)
    (Filter.Eventually.of_forall fun θ => ?_)
  · rw [he]
    exact Measurable.ite (measurableSet_le ha hb)
      (Measurable.iSup fun n => measurable_Phi (ha.add ((hb.sub ha).const_mul _))) measurable_const
  · obtain ⟨hθ, h1⟩ := sphere_facts hD hu1 θ
    have hP : ∀ x ∈ Phi lam D u0 u1 q θ '' allowed D u0 u1 θ, |x| ≤ bd D q := by
      rintro _ ⟨p, hp, rfl⟩
      exact Phi_bound hθ (h1.trans hp.1) hp.2.1
    rw [Real.norm_eq_abs, supT]
    rcases (Phi lam D u0 u1 q θ '' allowed D u0 u1 θ).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, Real.sSup_empty, abs_zero]; exact bd_nonneg hD
    · rw [abs_le]
      exact ⟨(abs_le.1 (hP x hx)).1.trans (le_csSup (bddAbove_Phi hD hu1 θ) hx),
        csSup_le ⟨x, hx⟩ fun y hy => (abs_le.1 (hP y hy)).2⟩

end Integrability

section Support
variable {K : Set E3}

lemma le_supp (hK : IsCompact K) (u : E3) {y : E3} (hy : y ∈ K) : ⟪y, u⟫ ≤ supp K u :=
  le_csSup (hK.image (by fun_prop)).bddAbove ⟨y, hy, rfl⟩

lemma ball_subset (hconv : Convex ℝ K) (hK : IsCompact K) (hne : K.Nonempty)
    (h : ∀ u : E3, ‖u‖ = 1 → 1 ≤ supp K u) : closedBall (0 : E3) 1 ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨f, s, hf, hs⟩ := geometric_hahn_banach_closed_point hconv hK.isClosed hxK
  let v : E3 := (InnerProductSpace.toDual ℝ E3).symm f
  have hv : ∀ y, f y = ⟪y, v⟫ := fun y => by
    rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply).symm
  obtain ⟨y0, hy0⟩ := hne
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 := hf y0 hy0
    rw [hv, h0, inner_zero_right] at h1
    rw [hv, h0, inner_zero_right] at hs
    linarith
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 := h (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have h2 : supp K (‖v‖⁻¹ • v) ≤ ‖v‖⁻¹ * s := by
    refine csSup_le ⟨_, y0, hy0, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [real_inner_smul_right, ← hv]
    exact mul_le_mul_of_nonneg_left (hf y hy).le (by positivity)
  have h3 : ‖v‖ ≤ s := by
    have := h1.trans h2
    rwa [inv_mul_eq_div, one_le_div hn] at this
  have h4 : f x ≤ ‖v‖ := by
    rw [hv]
    refine (real_inner_le_norm x v).trans ?_
    rw [mem_closedBall, dist_zero_right] at hx
    exact mul_le_of_le_one_left hn.le hx
  linarith

lemma subset_ball (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ u : E3, ‖u‖ = 1 → supp K u ≤ D) : K ⊆ closedBall (0 : E3) D := by
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  rcases eq_or_ne y 0 with rfl | h0
  · simpa using hD
  have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
  have h1 := (le_supp hK (‖y‖⁻¹ • y) hy).trans
    (h _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']))
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne'] at h1

lemma apex_mem (hK : IsCompact K) (hne : K.Nonempty) {D : ℝ} (hD : 0 < D) {u : E3} (hu : ‖u‖ = 1)
    (hsub : K ⊆ closedBall (0 : E3) D) (h : supp K u = D) : D • u ∈ K := by
  obtain ⟨y, hy, hyD⟩ := (hK.image (by fun_prop : Continuous fun y : E3 => ⟪y, u⟫)).sSup_mem
    (hne.image _)
  have h1 : ⟪y, u⟫ = D := hyD.trans h
  have h2 : ‖y‖ ≤ D := by simpa using hsub hy
  have h3 : ‖y - D • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, h1, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
    nlinarith [norm_nonneg y]
  have h4 : y - D • u = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (y - D • u)])
  rwa [sub_eq_zero.1 h4] at hy

/-- The standing assumptions of section 1 of the note, as a definition.
`t` is the common cap volume; `u0`, `u1` are directions of least and greatest width. -/
structure Setting (K : Set E3) (lam D t : ℝ) (u0 u1 : E3) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  nonempty : K.Nonempty
  symm : ∀ y ∈ K, -y ∈ K
  /-- inertia position: every trace-free quadratic form integrates to `0` over `K` -/
  inertia : ∀ q : Fin 3 → Fin 3 → ℝ, ∑ i, q i i = 0 → ∫ y in K, quad q y = 0
  /-- equation (1), the CITED Meyer–Reisner consequence of `K_t = lam K` -/
  caps : ∀ u : E3, ‖u‖ = 1 → cap K u (lam * supp K u) = t
  norm_u0 : ‖u0‖ = 1
  norm_u1 : ‖u1‖ = 1
  supp_min : ∀ u : E3, ‖u‖ = 1 → 1 ≤ supp K u
  supp_max : ∀ u : E3, ‖u‖ = 1 → supp K u ≤ D
  supp_u0 : supp K u0 = 1
  supp_u1 : supp K u1 = D

/-- In the setting, any integrable majorant has integral at least the right side of (T*). -/
theorem Setting.majorant {lam D t : ℝ} {u0 u1 : E3} (h : Setting K lam D t u0 u1)
    (hlam : 0 < lam) (hD : 1 < D) {q : Fin 3 → Fin 3 → ℝ} (htr : ∑ i, q i i = 0)
    {M : sphere (0 : E3) 1 → ℝ} (hM : Integrable M sigma)
    (hbound : ∀ θ : sphere (0 : E3) 1, ∀ p ∈ allowed D u0 u1 θ, Phi lam D u0 u1 q θ p ≤ M θ) :
    Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0 ≤ ∫ θ, M θ ∂sigma := by
  have hsub := subset_ball h.compact (by linarith) h.supp_max
  refine tstar_majorant h.convex h.compact h.symm hlam hD h.norm_u0 h.norm_u1
    (ball_subset h.convex h.compact h.nonempty h.supp_min) hsub ?_
    (apex_mem h.compact h.nonempty (by linarith) h.norm_u1 hsub h.supp_u1) ?_ htr
    (h.inertia q htr) hM hbound
  · intro y hy
    have h1 := le_supp h.compact u0 hy
    have h2 := le_supp h.compact u0 (h.symm y hy)
    rw [h.supp_u0] at h1 h2
    rw [inner_neg_left] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  · have h1 := h.caps u0 h.norm_u0
    have h2 := h.caps u1 h.norm_u1
    rw [h.supp_u0, mul_one] at h1
    rw [h.supp_u1] at h2
    rw [h1, h2]

/-- In the setting, every trace-free form gives left side ≥ right side in (T*). -/
theorem tstar_necessary {lam D t : ℝ} {u0 u1 : E3} (h : Setting K lam D t u0 u1)
    (hlam : 0 < lam) (hD : 1 < D) {q : Fin 3 → Fin 3 → ℝ} (htr : ∑ i, q i i = 0) :
    Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0 ≤
      ∫ θ : sphere (0 : E3) 1, supT lam D u0 u1 q θ ∂sigma :=
  h.majorant hlam hD htr (integrable_supT hD h.norm_u1)
    fun θ p hp => le_csSup (bddAbove_Phi hD h.norm_u1 θ) ⟨p, hp, rfl⟩

/-- **Theorem 1 of the note.** If some trace-free `q` satisfies (T*), no body `K` as in section 1
has these `lam`, `D`, `u0`, `u1` (for any cap volume `t`). -/
theorem theorem_one {lam D : ℝ} {u0 u1 : E3} (hlam : 0 < lam) (hD : 1 < D)
    (htest : ∃ q : Fin 3 → Fin 3 → ℝ, ∑ i, q i i = 0 ∧
      ∫ θ : sphere (0 : E3) 1, supT lam D u0 u1 q θ ∂sigma <
        Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0) :
    ¬ ∃ (K : Set E3) (t : ℝ), Setting K lam D t u0 u1 := by
  rintro ⟨K, t, h⟩
  obtain ⟨q, htr, hq⟩ := htest
  exact absurd (tstar_necessary h hlam hD htr) (not_le.2 hq)

/-- The form a cell certificate uses: a majorant `M` (for example a step function on sphere cells)
with integral below the right side also excludes every such `K`. -/
theorem theorem_one_majorant {lam D : ℝ} {u0 u1 : E3} (hlam : 0 < lam) (hD : 1 < D)
    {q : Fin 3 → Fin 3 → ℝ} (htr : ∑ i, q i i = 0)
    {M : sphere (0 : E3) 1 → ℝ} (hM : Integrable M sigma)
    (hbound : ∀ θ : sphere (0 : E3) 1, ∀ p ∈ allowed D u0 u1 θ, Phi lam D u0 u1 q θ p ≤ M θ)
    (hlt : ∫ θ, M θ ∂sigma < Real.pi * ∫ b in lam..(lam * D), max (1 - b ^ 2) 0) :
    ¬ ∃ (K : Set E3) (t : ℝ), Setting K lam D t u0 u1 := by
  rintro ⟨K, t, h⟩
  exact absurd (h.majorant hlam hD htr hM hbound) (not_le.2 hlt)

end Support

end TStar

#print axioms TStar.tstar_majorant
#print axioms TStar.theorem_one
#print axioms TStar.theorem_one_majorant
