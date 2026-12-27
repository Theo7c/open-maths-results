import AIM397.Sanity

/-!
# AIM 397, Section 5: polar coordinates for the simplex measures

`lintegral_cone`: Lebesgue measure on the orthant of the coordinates in `S` is
`t^{|S|-1} dt ⊗ simplex S` under `(t, θ) ↦ t θ`.
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly

variable {N : ℕ}

/-- Lebesgue measure in the coordinates in `S`, a point mass at 0 in the others. -/
noncomputable def slab (S : Finset (Fin N)) : Measure (Fin N → ℝ) :=
  Measure.pi fun i => if i ∈ S then (volume : Measure ℝ) else Measure.dirac 0

/-- The nonnegative orthant. -/
def orth (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Lebesgue measure on the orthant of the coordinates in `S`. -/
noncomputable def cone (S : Finset (Fin N)) : Measure (Fin N → ℝ) := (slab S).restrict (orth N)

instance sf_ite (S : Finset (Fin N)) (i : Fin N) :
    SigmaFinite (if i ∈ S then (volume : Measure ℝ) else Measure.dirac 0) := by
  split_ifs <;> infer_instance

instance : SigmaFinite (slab S : Measure (Fin N → ℝ)) := by unfold slab; infer_instance
instance : SigmaFinite (cone S : Measure (Fin N → ℝ)) := by unfold cone; infer_instance

lemma measurableSet_orth : MeasurableSet (orth N) := by
  simp only [orth, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

lemma measurable_upd (m : Fin N) :
    Measurable fun z : (Fin N → ℝ) × ℝ => Function.update z.1 m z.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i = m
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Splitting off the coordinate `m`. -/
lemma slab_split {S : Finset (Fin N)} {m : Fin N} (hm : m ∈ S) :
    slab S = ((slab (S.erase m)).prod volume).map fun z => Function.update z.1 m z.2 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_upd m) (MeasurableSet.univ_pi hs)]
  have : (fun z : (Fin N → ℝ) × ℝ => Function.update z.1 m z.2) ⁻¹' univ.pi s =
      (univ.pi (Function.update s m univ)) ×ˢ s m := by
    ext ⟨x, t⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h m⟩
      by_cases hi : i = m
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, ht⟩ i
      by_cases hi : i = m
      · subst hi; simpa using ht
      · simpa [Function.update_of_ne hi] using h i
  rw [this, Measure.prod_prod, slab, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase (Finset.univ) (fun i => (if i ∈ S then (volume : Measure ℝ)
      else Measure.dirac 0) (s i)) (Finset.mem_univ m)]
  simp only [Finset.notMem_erase, if_false, Function.update_self, measure_univ, one_mul, hm,
    if_true]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.ne_of_mem_erase hi
  simp [hi']

lemma lintegral_slab_split {S : Finset (Fin N)} {m : Fin N} (hm : m ∈ S)
    {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂slab S = ∫⁻ x, ∫⁻ t : ℝ, F (Function.update x m t) ∂volume ∂slab (S.erase m) := by
  rw [slab_split hm, lintegral_map hF (measurable_upd m)]
  exact lintegral_prod _ (hF.comp (measurable_upd m)).aemeasurable

/-- Scaling. -/
lemma slab_smul (S : Finset (Fin N)) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂slab S =
      ENNReal.ofReal (∏ i ∈ S, w i) * ∫⁻ x, F (fun i => w i * x i) ∂slab S := by
  have hm : Measurable fun (x : Fin N → ℝ) i => w i * x i := by fun_prop
  have h : slab S = ENNReal.ofReal (∏ i ∈ S, w i) • (slab S).map fun x i => w i * x i := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have : (fun (x : Fin N → ℝ) i => w i * x i) ⁻¹' univ.pi s =
        univ.pi fun i => (fun t => w i * t) ⁻¹' s i := by ext x; simp
    rw [this, slab, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => (hw i).le,
      ← Finset.prod_ite_mem_eq, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Real.volume_preimage_mul_left (hw i).ne', ← mul_assoc, ← ENNReal.ofReal_mul (hw i).le,
        abs_of_pos (inv_pos.2 (hw i)), mul_inv_cancel₀ (hw i).ne']
      simp
    · rw [one_mul, Measure.dirac_apply' _ (hs i),
        Measure.dirac_apply' _ ((measurable_const_mul (w i)) (hs i))]
      have h0 : (0 : ℝ) ∈ (fun t => w i * t) ⁻¹' s i ↔ (0 : ℝ) ∈ s i := by simp
      by_cases h : (0 : ℝ) ∈ s i
      · rw [indicator_of_mem h, indicator_of_mem (h0.2 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h0.1 h')]
  conv_lhs => rw [h]
  rw [lintegral_smul_measure, lintegral_map hF hm, smul_eq_mul]

/-- The part of the simplex in all coordinates of `S` but `m`, scaled by `t`. -/
def reg (S : Finset (Fin N)) (m : Fin N) (t : ℝ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ j ∈ S.erase m, x j ≤ t}

lemma measurable_sum (T : Finset (Fin N)) : Measurable fun x : Fin N → ℝ => ∑ j ∈ T, x j :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

lemma measurableSet_reg (S : Finset (Fin N)) (m : Fin N) (t : ℝ) : MeasurableSet (reg S m t) :=
  (measurableSet_orth (N := N)).inter (measurableSet_le (measurable_sum _) measurable_const)

lemma measurable_drop (S : Finset (Fin N)) (m : Fin N) (t : ℝ) :
    Measurable fun x : Fin N → ℝ => Function.update x m (t - ∑ j ∈ S.erase m, x j) :=
  (measurable_upd m).comp (measurable_id.prodMk (measurable_const.sub (measurable_sum _)))

lemma lintegral_simplex {S : Finset (Fin N)} (hS : S.Nonempty)
    {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂simplex S = ∫⁻ x in reg S (S.min' hS) 1,
      F (Function.update x (S.min' hS) (1 - ∑ j ∈ S.erase (S.min' hS), x j))
        ∂slab (S.erase (S.min' hS)) := by
  rw [simplex, dif_pos hS, lintegral_map hF (measurable_drop S _ 1)]
  rfl

/-- Polar coordinates. -/
theorem lintegral_cone {S : Finset (Fin N)} (hS : S.Nonempty)
    {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂cone S = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (S.card - 1)) *
      ∫⁻ x, F (fun i => t * x i) ∂simplex S := by
  set m := S.min' hS with hmdef
  have hm : m ∈ S := S.min'_mem hS
  -- the inner integral for fixed `t`
  have hin : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (S.card - 1)) *
      ∫⁻ x, F (fun i => t * x i) ∂simplex S =
      ∫⁻ x, (reg S m t).indicator
        (fun x => F (Function.update x m (t - ∑ j ∈ S.erase m, x j))) x ∂slab (S.erase m) := by
    intro t ht
    have ht : 0 < t := ht
    have hH : Measurable fun x : Fin N → ℝ =>
        F (Function.update x m (t - ∑ j ∈ S.erase m, x j)) := hF.comp (measurable_drop S m t)
    rw [lintegral_simplex hS (F := fun x => F (fun i => t * x i))
        (hF.comp (by fun_prop)),
      slab_smul (S.erase m) (w := fun _ => t) (fun _ => ht)
        (hH.indicator (measurableSet_reg S m t)),
      ← lintegral_indicator (measurableSet_reg _ _ _)]
    rw [← hmdef]
    simp only [Finset.prod_const, Finset.card_erase_of_mem hm]
    congr 1
    refine lintegral_congr fun x => ?_
    have hr : (fun i => t * x i) ∈ reg S m t ↔ x ∈ reg S m 1 := by
      simp only [reg, mem_ofPred_eq, ← Finset.mul_sum, mul_nonneg_iff_of_pos_left ht]
      rw [mul_le_iff_le_one_right ht]
    by_cases hx : x ∈ reg S m 1
    · rw [indicator_of_mem hx, indicator_of_mem (hr.2 hx)]
      congr 1
      ext i
      by_cases hi : i = m
      · subst hi; simp [← Finset.mul_sum, mul_sub]
      · simp [Function.update_of_ne hi]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (hr.1 h)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hin]
  have hmeas : Measurable fun z : ℝ × (Fin N → ℝ) => (reg S m z.1).indicator
      (fun x => F (Function.update x m (z.1 - ∑ j ∈ S.erase m, x j))) z.2 := by
    have h1 : MeasurableSet {z : ℝ × (Fin N → ℝ) | z.2 ∈ reg S m z.1} :=
      (measurable_snd measurableSet_orth).inter
        (measurableSet_le ((measurable_sum _).comp measurable_snd) measurable_fst)
    have h2 : Measurable fun z : ℝ × (Fin N → ℝ) =>
        F (Function.update z.2 m (z.1 - ∑ j ∈ S.erase m, z.2 j)) :=
      hF.comp ((measurable_upd m).comp (measurable_snd.prodMk
        (measurable_fst.sub ((measurable_sum _).comp measurable_snd))))
    exact h2.indicator h1
  rw [lintegral_lintegral_swap hmeas.aemeasurable, cone,
    ← lintegral_indicator measurableSet_orth,
    lintegral_slab_split hm (hF.indicator measurableSet_orth)]
  have h0 : ∀ᵐ x ∂slab (S.erase m), x m = 0 := by
    have := (Measure.quasiMeasurePreserving_eval
      (μ := fun i => if i ∈ S.erase m then (volume : Measure ℝ) else Measure.dirac 0) m).ae
      (p := fun t => t = 0) (by simp)
    exact this
  refine lintegral_congr_ae (h0.mono fun x hx0 => ?_)
  dsimp only
  by_cases hx : x ∈ orth N
  · have hs : 0 ≤ ∑ j ∈ S.erase m, x j := Finset.sum_nonneg fun i _ => hx i
    have e1 : ∀ t, (orth N).indicator F (Function.update x m t) =
        (Ici (0 : ℝ)).indicator (fun t => F (Function.update x m t)) t := by
      intro t
      have : Function.update x m t ∈ orth N ↔ t ∈ Ici (0 : ℝ) := by
        constructor
        · intro h; simpa using h m
        · intro h i
          by_cases hi : i = m
          · subst hi; simpa using h
          · simpa [Function.update_of_ne hi] using hx i
      by_cases ht : t ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem ht, indicator_of_mem (this.2 ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht (this.1 h)]
    simp only [e1]
    rw [← lintegral_sub_right_eq_self _ (∑ j ∈ S.erase m, x j), ← lintegral_indicator
      measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hn] with t ht
    simp only [indicator, mem_Ici, sub_nonneg, mem_Ioi, reg, mem_ofPred_eq]
    by_cases h : ∑ j ∈ S.erase m, x j ≤ t
    · have : 0 < t := lt_of_le_of_ne (hs.trans h) ht.symm
      simp [h, this, show ∀ i, 0 ≤ x i from hx]
    · simp [h]
  · have e1 : ∀ t, (orth N).indicator F (Function.update x m t) = 0 := by
      intro t
      refine indicator_of_notMem (fun h => hx fun i => ?_) _
      by_cases hi : i = m
      · subst hi; exact hx0.ge
      · simpa [Function.update_of_ne hi] using h i
    have e2 : ∀ t, (reg S m t).indicator
        (fun x => F (Function.update x m (t - ∑ j ∈ S.erase m, x j))) x = 0 := fun t =>
      indicator_of_notMem (fun h => hx h.1) _
    simp only [e1, e2, lintegral_zero]

end AIM397.S56
