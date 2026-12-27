import S56.Simplex

/-!
# AIM 397, Lemma 5.1(3): splitting a simplex into two

`lintegral_simplex_split`: the map `l ↦ (v, θ, φ)` of the paper, for fixed `w_i = 1/(1+r_i)`.
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly

variable {N : ℕ}

/-! ## Support and mass of the simplex measures -/

/-- `simplex S` lives on `{x ≥ 0, x = 0 off S, Σ_S x = 1}`. -/
lemma simplex_ae {S : Finset (Fin N)} (hS : S.Nonempty) :
    ∀ᵐ x ∂simplex S, (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ S → x i = 0) ∧ ∑ i ∈ S, x i = 1 := by
  have hz : MeasurableSet {x : Fin N → ℝ | ∀ i, i ∉ S → x i = 0} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hms : MeasurableSet {x : Fin N → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ S → x i = 0) ∧
      ∑ i ∈ S, x i = 1} :=
    measurableSet_orth.inter (hz.inter (measurableSet_eq_fun (measurable_sum S) measurable_const))
  set m := S.min' hS with hmdef
  have hm : m ∈ S := S.min'_mem hS
  rw [simplex, dif_pos hS, ae_map_iff (measurable_drop S _ 1).aemeasurable hms]
  have h0 : ∀ᵐ x ∂slab (S.erase m), ∀ i, i ∉ S.erase m → x i = 0 := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i ∈ S.erase m
    · exact .of_forall fun x h => absurd hi h
    · have := (Measure.quasiMeasurePreserving_eval
        (μ := fun i => if i ∈ S.erase m then (volume : Measure ℝ) else Measure.dirac 0) i).ae
        (p := fun t => t = 0) (by simp [hi])
      exact this.mono fun x hx _ => hx
  filter_upwards [ae_restrict_mem (measurableSet_reg S m 1), ae_restrict_of_ae h0] with x hx hx0
  rw [← hmdef]
  have hsum : ∑ i ∈ S.erase m, Function.update x m (1 - ∑ j ∈ S.erase m, x j) i =
      ∑ j ∈ S.erase m, x j :=
    Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases hi : i = m
    · subst hi; simpa using hx.2
    · simpa [Function.update_of_ne hi] using hx.1 i
  · have hne : i ≠ m := fun h => hi (h ▸ hm)
    rw [Function.update_of_ne hne]
    exact hx0 i fun h => hi (Finset.mem_of_mem_erase h)
  · rw [← Finset.add_sum_erase _ _ hm, hsum]; simp

/-- The simplices have volume at most 1. -/
lemma simplex_univ_le (S : Finset (Fin N)) : simplex S univ ≤ 1 := by
  by_cases hS : S.Nonempty
  · set m := S.min' hS with hmdef
    rw [simplex, dif_pos hS, Measure.map_apply (measurable_drop S _ 1) .univ, preimage_univ,
      Measure.restrict_apply_univ]
    have hsub : {x : Fin N → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ j ∈ S.erase m, x j ≤ 1} ⊆
        univ.pi fun i => if i ∈ S.erase m then Icc (0 : ℝ) 1 else univ := by
      intro x hx i _
      dsimp only
      split_ifs with hi
      · exact ⟨hx.1 i, (Finset.single_le_sum (fun j _ => hx.1 j) hi).trans hx.2⟩
      · trivial
    refine (measure_mono hsub).trans ?_
    rw [← hmdef, Measure.pi_pi]
    refine Finset.prod_le_one' fun i _ => ?_
    split_ifs <;> simp
  · rw [simplex, dif_neg hS]; simp

instance (S : Finset (Fin N)) : IsFiniteMeasure (simplex S) :=
  ⟨(simplex_univ_le S).trans_lt ENNReal.one_lt_top⟩

/-! ## The cone of a disjoint union -/

lemma cone_eq (S : Finset (Fin N)) : cone S =
    Measure.pi fun i => if i ∈ S then volume.restrict (Ici (0 : ℝ)) else Measure.dirac 0 := by
  have : orth N = univ.pi fun _ => Ici (0 : ℝ) := by ext x; simp only [orth, mem_ofPred_eq, mem_univ_pi, mem_Ici]
  rw [cone, slab, this, Measure.restrict_pi_pi]
  congr 1
  ext1 i
  split_ifs
  · rfl
  · exact Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ici).2 (le_refl (0 : ℝ)))

lemma measurable_piecewise (S : Finset (Fin N)) :
    Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => S.piecewise z.1 z.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i ∈ S
  · simp only [Finset.piecewise_eq_of_mem _ _ _ h]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact (measurable_pi_apply i).comp measurable_snd

lemma lintegral_cone_union {S S' : Finset (Fin N)} (h : Disjoint S S')
    {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂cone (S ∪ S') = ∫⁻ x, ∫⁻ y, F (S.piecewise x y) ∂cone S' ∂cone S := by
  have sf : ∀ (T : Finset (Fin N)) (i : Fin N), SigmaFinite
      (if i ∈ T then volume.restrict (Ici (0 : ℝ)) else Measure.dirac 0) := by
    intro T i; split_ifs <;> infer_instance
  have e : cone (S ∪ S') = ((cone S).prod (cone S')).map fun z => S.piecewise z.1 z.2 := by
    rw [cone_eq (S ∪ S')]
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (measurable_piecewise S) (MeasurableSet.univ_pi hs)]
    have : (fun z : (Fin N → ℝ) × (Fin N → ℝ) => S.piecewise z.1 z.2) ⁻¹' univ.pi s =
        (univ.pi fun i => if i ∈ S then s i else univ) ×ˢ
          (univ.pi fun i => if i ∈ S then univ else s i) := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, Finset.piecewise, ← forall_and]
      refine forall_congr' fun i => ?_
      split_ifs <;> simp
    rw [this, Measure.prod_prod, cone_eq, cone_eq, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · have hi' : i ∉ S' := Finset.disjoint_left.1 h hi
      simp [hi, hi']
    · simp [hi]
  rw [e, lintegral_map hF (measurable_piecewise S)]
  exact lintegral_prod _ (hF.comp (measurable_piecewise S)).aemeasurable

lemma cone_smul (S : Finset (Fin N)) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂cone S =
      ENNReal.ofReal (∏ i ∈ S, w i) * ∫⁻ x, F (fun i => w i * x i) ∂cone S := by
  rw [cone, ← lintegral_indicator measurableSet_orth, ← lintegral_indicator measurableSet_orth,
    slab_smul S hw (hF.indicator measurableSet_orth)]
  congr 1
  refine lintegral_congr fun x => ?_
  have : (fun i => w i * x i) ∈ orth N ↔ x ∈ orth N :=
    forall_congr' fun i => mul_nonneg_iff_of_pos_left (hw i)
  by_cases hx : x ∈ orth N
  · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (this.1 h)]

/-! ## The planar substitution `(t, u) = (s v, s (1 - v Λ))` -/

lemma lintegral_Ioi_scale {s : ℝ} (hs : 0 < s) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ t in Ioi (0 : ℝ), g t = ENNReal.ofReal s * ∫⁻ v in Ioi (0 : ℝ), g (s * v) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hs.ne']
  rw [lintegral_smul_measure, lintegral_map (hg.indicator measurableSet_Ioi) (by fun_prop),
    abs_of_pos hs, smul_eq_mul]
  congr 1
  refine lintegral_congr fun v => ?_
  simp [indicator, hs]

lemma lintegral_plane {L : ℝ} (hL : 0 ≤ L) {Q : ℝ × ℝ → ENNReal} (hQ : Measurable Q) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), Q (t, u) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ∫⁻ v in Ioi (0 : ℝ),
        {v | v * L < 1}.indicator (fun v => Q (s * v, s * (1 - v * L))) v := by
  let R : ℝ × ℝ → ENNReal := {z : ℝ × ℝ | z.1 * L < z.2}.indicator fun z => Q (z.1, z.2 - z.1 * L)
  have hR : Measurable R := (hQ.comp (by fun_prop)).indicator
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have e1 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), Q (t, u) = ∫⁻ s in Ioi (0 : ℝ), R (t, s) := by
    intro t ht
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_sub_right_eq_self _ (t * L)]
    refine lintegral_congr fun s => ?_
    simp only [R, indicator, mem_Ioi, sub_pos, mem_ofPred_eq]
    by_cases h : t * L < s
    · have : 0 < s := (mul_nonneg (le_of_lt ht) hL).trans_lt h
      simp [h, this]
    · simp [h]
  rw [setLIntegral_congr_fun measurableSet_Ioi e1,
    lintegral_lintegral_swap (f := fun t s => R (t, s)) hR.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  have e3 : ∫⁻ v in Ioi (0 : ℝ), {v | v * L < 1}.indicator
      (fun v => Q (s * v, s * (1 - v * L))) v = ∫⁻ v in Ioi (0 : ℝ), R (s * v, s) := by
    refine lintegral_congr fun v => ?_
    have : s * v * L < s ↔ v * L < 1 := by
      rw [mul_assoc]; exact mul_lt_iff_lt_one_right hs
    simp only [R, indicator, mem_ofPred_eq, this]
    congr 2; ring_nf
  rw [e3]
  exact lintegral_Ioi_scale (g := fun t => R (t, s)) hs (hR.comp (by fun_prop))

/-! ## The splitting -/

/-- The point with cut coordinates `v w_i θ_i` (`i ∈ S`) and uncut coordinates `(1 - vΛ) φ_i`. -/
noncomputable def splitPt (S : Finset (Fin N)) (w θ φ : Fin N → ℝ) (v : ℝ) : Fin N → ℝ :=
  S.piecewise (fun i => v * (w i * θ i)) fun i => (1 - v * ∑ i ∈ S, w i * θ i) * φ i

theorem lintegral_simplex_split {S S' : Finset (Fin N)} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (h : Disjoint S S') {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {G : (Fin N → ℝ) → ENNReal} (hG : Measurable G) :
    ∫⁻ x, G x ∂simplex (S ∪ S') = ENNReal.ofReal (∏ i ∈ S, w i) *
      ∫⁻ θ, ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ), {v | v * ∑ i ∈ S, w i * θ i < 1}.indicator (fun v =>
        ENNReal.ofReal (v ^ (S.card - 1) * (1 - v * ∑ i ∈ S, w i * θ i) ^ (S'.card - 1)) *
          G (splitPt S w θ φ v)) v) ∂simplex S' ∂simplex S := by
  classical
  let χ : ℝ → ENNReal := (Ioo (1 : ℝ) 2).indicator fun _ => 1
  have hχ : Measurable χ := measurable_const.indicator measurableSet_Ioo
  let F : (Fin N → ℝ) → ENNReal := fun x =>
    χ (∑ i ∈ S ∪ S', x i) * G fun i => x i / ∑ i ∈ S ∪ S', x i
  have hF : Measurable F := (hχ.comp (measurable_sum _)).mul
    (hG.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).div (measurable_sum _)))
  have hU : (S ∪ S').Nonempty := hS.mono Finset.subset_union_left
  set n := (S ∪ S').card - 1 with hn
  let K : ENNReal := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ n) * χ t
  have hKm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ n) * χ t :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ n)).mul hχ
  have hK : K = ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (t ^ n) := by
    simp only [K, χ]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (1 : ℝ) 2
    · have : t ∈ Ioi (0 : ℝ) := lt_trans one_pos ht.1
      simp [ht, this]
    · simp [ht, indicator]
  have hK0 : K ≠ 0 := by
    have : 1 ≤ K := by
      rw [hK]
      calc (1 : ENNReal) = ∫⁻ _ in Ioo (1 : ℝ) 2, 1 := by simp; norm_num
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun t ht => by
          rw [ENNReal.one_le_ofReal]; exact one_le_pow₀ ht.1.le
    exact (one_pos.trans_le this).ne'
  have hKt : K ≠ ⊤ := by
    have : K ≤ ENNReal.ofReal (2 ^ n) := by
      rw [hK]
      calc _ ≤ ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (2 ^ n) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht =>
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans ht.1.le) ht.2.le n)
        _ = _ := by simp; norm_num
    exact (this.trans_lt ENNReal.ofReal_lt_top).ne
  have hL : ∫⁻ x, F x ∂cone (S ∪ S') = K * ∫⁻ x, G x ∂simplex (S ∪ S') := by
    rw [lintegral_cone hU hF, ← lintegral_mul_const _
      hKm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : t ≠ 0 := (ne_of_gt ht)
    rw [mul_assoc, ← lintegral_const_mul _ hG]
    congr 1
    refine lintegral_congr_ae ((simplex_ae hU).mono fun x hx => ?_)
    simp only [F, ← Finset.mul_sum, hx.2.2, mul_one]
    congr 2
    ext i; field_simp
  -- the integrand in polar coordinates on both factors
  let Q : ((Fin N → ℝ) × (Fin N → ℝ)) × (ℝ × ℝ) → ENNReal := fun z =>
    ENNReal.ofReal (z.2.1 ^ (S.card - 1)) * (ENNReal.ofReal (z.2.2 ^ (S'.card - 1)) *
      F (S.piecewise (fun i => w i * (z.2.1 * z.1.1 i)) fun i => z.2.2 * z.1.2 i))
  have hpw : Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × (ℝ × ℝ) =>
      S.piecewise (fun i => w i * (z.2.1 * z.1.1 i)) fun i => z.2.2 * z.1.2 i :=
    (measurable_piecewise S).comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  have hQ : Measurable Q := (by fun_prop : Measurable fun z :
      ((Fin N → ℝ) × (Fin N → ℝ)) × (ℝ × ℝ) => ENNReal.ofReal (z.2.1 ^ (S.card - 1))).mul
    ((by fun_prop : Measurable fun z :
      ((Fin N → ℝ) × (Fin N → ℝ)) × (ℝ × ℝ) => ENNReal.ofReal (z.2.2 ^ (S'.card - 1))).mul
        (hF.comp hpw))
  have hR : ∫⁻ x, F x ∂cone (S ∪ S') = ENNReal.ofReal (∏ i ∈ S, w i) *
      ∫⁻ θ, ∫⁻ φ, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), Q ((θ, φ), (t, u)))
        ∂simplex S' ∂simplex S := by
    have m1 : Measurable fun x => ∫⁻ y, F (S.piecewise x y) ∂cone S' :=
      (hF.comp (measurable_piecewise S)).lintegral_prod_right'
    have m2 : Measurable fun x : Fin N → ℝ => ∫⁻ y, F (S.piecewise (fun i => w i * x i) y) ∂cone S' :=
      m1.comp (by fun_prop : Measurable fun (x : Fin N → ℝ) i => w i * x i)
    rw [lintegral_cone_union h hF, cone_smul S hw m1, lintegral_cone hS m2]
    congr 1
    have e1 : ∀ t : ℝ, ENNReal.ofReal (t ^ (S.card - 1)) *
        ∫⁻ θ, ∫⁻ y, F (S.piecewise (fun i => w i * (t * θ i)) y) ∂cone S' ∂simplex S =
        ∫⁻ θ, (∫⁻ u in Ioi (0 : ℝ), (∫⁻ φ, Q ((θ, φ), (t, u)) ∂simplex S')) ∂simplex S := by
      intro t
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun θ => ?_
      rw [lintegral_cone hS' (F := fun y => F (S.piecewise (fun i => w i * (t * θ i)) y))
          (hF.comp ((measurable_piecewise S).comp (measurable_const.prodMk measurable_id))),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_congr e1, lintegral_lintegral_swap]
    · refine lintegral_congr fun θ => ?_
      have e2 : ∀ t : ℝ, ∫⁻ u in Ioi (0 : ℝ), (∫⁻ φ, Q ((θ, φ), (t, u)) ∂simplex S') =
          ∫⁻ φ, (∫⁻ u in Ioi (0 : ℝ), Q ((θ, φ), (t, u))) ∂simplex S' := fun t =>
        lintegral_lintegral_swap (hQ.comp (by fun_prop :
          Measurable fun z : ℝ × (Fin N → ℝ) => ((θ, z.2), (t, z.1)))).aemeasurable
      rw [lintegral_congr e2, lintegral_lintegral_swap]
      exact (Measurable.lintegral_prod_right' (f := fun z : (ℝ × (Fin N → ℝ)) × ℝ =>
        Q ((θ, z.1.2), (z.1.1, z.2))) (hQ.comp (by fun_prop))).aemeasurable
    · refine Measurable.aemeasurable ?_
      refine Measurable.lintegral_prod_right' (f := fun z : (ℝ × (Fin N → ℝ)) × ℝ =>
        ∫⁻ φ, Q ((z.1.2, φ), (z.1.1, z.2)) ∂simplex S') ?_
      exact Measurable.lintegral_prod_right' (f := fun z : ((ℝ × (Fin N → ℝ)) × ℝ) ×
        (Fin N → ℝ) => Q ((z.1.1.2, z.2), (z.1.1.1, z.1.2))) (hQ.comp (by fun_prop))
  refine (ENNReal.mul_right_inj hK0 hKt).1 ?_
  rw [← hL, hR, mul_left_comm, ← lintegral_const_mul' _ _ hKt]
  congr 1
  refine lintegral_congr_ae ((simplex_ae hS).mono fun θ hθ => ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ hKt]
  refine lintegral_congr_ae ((simplex_ae hS').mono fun φ hφ => ?_)
  dsimp only
  set L := ∑ i ∈ S, w i * θ i with hLdef
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hθ.1 i)
  have hm2 : Measurable fun z : ℝ × ℝ => Q ((θ, φ), z) := hQ.comp (by fun_prop)
  rw [lintegral_plane hL0 hm2, ← lintegral_mul_const _
      hKm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  have hχt : ENNReal.ofReal (s ^ n) * χ s ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simp only [χ, indicator]; split_ifs <;> simp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ hχt]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv : 0 < v := hv
  by_cases hvL : v * L < 1
  · have h1 : 0 < 1 - v * L := sub_pos.2 hvL
    rw [indicator_of_mem (show v ∈ {v | v * L < 1} from hvL),
      indicator_of_mem (show v ∈ {v | v * L < 1} from hvL)]
    have hsum : ∑ i ∈ S ∪ S', S.piecewise (fun i => w i * (s * v * θ i))
        (fun i => s * (1 - v * L) * φ i) i = s := by
      have q1 : ∑ i ∈ S, S.piecewise (fun i => w i * (s * v * θ i))
          (fun i => s * (1 - v * L) * φ i) i = s * v * L := by
        refine Eq.trans ?_ (Finset.mul_sum S (fun i => w i * θ i) (s * v)).symm
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.piecewise_eq_of_mem _ _ _ hi]; ring
      have q2 : ∑ i ∈ S', S.piecewise (fun i => w i * (s * v * θ i))
          (fun i => s * (1 - v * L) * φ i) i = s * (1 - v * L) := by
        refine Eq.trans ?_ ((Finset.mul_sum S' φ (s * (1 - v * L))).symm.trans
          (by rw [hφ.2.2, mul_one]))
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 h hi)]
      rw [Finset.sum_union h, q1, q2]; ring
    have hpt : (fun i => S.piecewise (fun i => w i * (s * v * θ i))
        (fun i => s * (1 - v * L) * φ i) i / s) = splitPt S w θ φ v := by
      ext i
      by_cases hi : i ∈ S
      · simp only [splitPt, Finset.piecewise_eq_of_mem _ _ _ hi]; field_simp
      · simp only [splitPt, Finset.piecewise_eq_of_notMem _ _ _ hi, ← hLdef]; field_simp
    have hcard : n = 1 + (S.card - 1) + (S'.card - 1) := by
      have := hS.card_pos; have := hS'.card_pos
      rw [hn, Finset.card_union_of_disjoint h]; omega
    simp only [Q, F, hsum, hpt]
    have hp : ENNReal.ofReal s * (ENNReal.ofReal ((s * v) ^ (S.card - 1)) *
        ENNReal.ofReal ((s * (1 - v * L)) ^ (S'.card - 1))) =
        ENNReal.ofReal (s ^ n) *
          ENNReal.ofReal (v ^ (S.card - 1) * (1 - v * L) ^ (S'.card - 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_mul (by positivity), hcard]
      congr 1; rw [mul_pow, mul_pow]; ring
    calc _ = ENNReal.ofReal s * (ENNReal.ofReal ((s * v) ^ (S.card - 1)) *
        ENNReal.ofReal ((s * (1 - v * L)) ^ (S'.card - 1))) * χ s * G (splitPt S w θ φ v) := by
          ring
      _ = _ := by rw [hp]; ring
  · rw [indicator_of_notMem (show v ∉ {v | v * L < 1} from hvL),
      indicator_of_notMem (show v ∉ {v | v * L < 1} from hvL), mul_zero, mul_zero]

end AIM397.S56
