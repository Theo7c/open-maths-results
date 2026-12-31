import WidomJulia.Defs

/-! For a monic polynomial `P` of degree `N`, the map `(v, X) ↦ (v, v^N P(X / v))` of `ℂ²` is proper
and is a covering map away from its critical values. Lifting the disc gives the inverse exterior
map of the tree in the form `v ψ(1/v)`, holomorphic inside and continuous up to all but finitely
many points of the circle. -/

open Set Filter Topology Polynomial

namespace WidomTree

variable {P : ℂ[X]}

/-- `v^N P(X / v)`, a polynomial in both variables. -/
noncomputable def hom (P : ℂ[X]) (v x : ℂ) : ℂ := (P.scaleRoots v).eval x

/-- Its derivative in `X`. -/
noncomputable def homD (P : ℂ[X]) (v x : ℂ) : ℂ := (P.scaleRoots v).derivative.eval x

lemma hom_eq_sum (P : ℂ[X]) (v x : ℂ) :
    hom P v x = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * v ^ (P.natDegree - i) * x ^ i := by
  rw [hom, eval_eq_sum_range, natDegree_scaleRoots]
  simp only [coeff_scaleRoots]

lemma hom_mul (P : ℂ[X]) (v z : ℂ) : hom P v (z * v) = v ^ P.natDegree * P.eval z := by
  rw [hom_eq_sum, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ P.natDegree := by simpa [Nat.lt_succ_iff] using hi
  have h2 : v ^ P.natDegree = v ^ (P.natDegree - i) * v ^ i := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [mul_pow, h2]; ring

lemma hom_of_ne (P : ℂ[X]) {v : ℂ} (hv : v ≠ 0) (x : ℂ) :
    hom P v x = v ^ P.natDegree * P.eval (x / v) := by
  rw [← hom_mul, div_mul_cancel₀ _ hv]

lemma hom_zero (hP : P.Monic) (x : ℂ) : hom P 0 x = x ^ P.natDegree := by
  rw [hom_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [hP.coeff_natDegree]
  · intro i hi
    rw [zero_pow (by have := Finset.mem_range.1 hi; omega)]; ring

lemma hom_smul (P : ℂ[X]) {ω : ℂ} (hω : ω ^ P.natDegree = 1) (v x : ℂ) :
    hom P (ω * v) (ω * x) = hom P v x := by
  rw [hom_eq_sum, hom_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ P.natDegree := by simpa [Nat.lt_succ_iff] using hi
  have e : ω ^ (P.natDegree - i) * ω ^ i = 1 := by rw [← pow_add, Nat.sub_add_cancel h, hω]
  rw [mul_pow, mul_pow]
  linear_combination (P.coeff i * v ^ (P.natDegree - i) * x ^ i) * e

lemma contDiff_hom (P : ℂ[X]) : ContDiff ℂ ⊤ fun p : ℂ × ℂ => hom P p.1 p.2 := by
  simp only [hom_eq_sum]; fun_prop

lemma continuous_hom (P : ℂ[X]) : Continuous fun p : ℂ × ℂ => hom P p.1 p.2 :=
  (contDiff_hom P).continuous

lemma hasDerivAt_hom (P : ℂ[X]) (v x : ℂ) : HasDerivAt (hom P v) (homD P v x) x :=
  (P.scaleRoots v).hasDerivAt x

/-- The derivative in `X` factors through the critical points of `P`. -/
lemma homD_eq (hP : P.Monic) (hN : 1 ≤ P.natDegree) (v x : ℂ) :
    homD P v x = P.natDegree * (P.derivative.roots.map fun c => x - c * v).prod := by
  have hd : P.derivative.natDegree = P.natDegree - 1 := natDegree_derivative P
  have hcard : P.derivative.roots.card = P.natDegree - 1 := by
    rw [← hd]; exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hlead : P.derivative.leadingCoeff = P.natDegree := by
    rw [leadingCoeff, hd, coeff_derivative, Nat.sub_add_cancel hN, hP.coeff_natDegree, one_mul]
    push_cast [hN]; ring
  have hev : ∀ z, P.derivative.eval z = P.natDegree * (P.derivative.roots.map fun c => z - c).prod := by
    intro z
    conv_lhs => rw [(IsAlgClosed.splits P.derivative).eq_prod_roots]
    rw [hlead, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  by_cases hv : v = 0
  · subst hv
    have h1 : hom P 0 = fun x => x ^ P.natDegree := funext fun x => hom_zero hP x
    have h2 := (hasDerivAt_hom P 0 x).unique (by rw [h1]; exact hasDerivAt_pow _ x)
    rw [h2]; simp [hcard]
  · have h1 : hom P v = fun x => v ^ P.natDegree * P.eval (x / v) :=
      funext fun x => hom_of_ne P hv x
    have h2 := (hasDerivAt_hom P v x).unique (by
      rw [h1]
      exact ((P.hasDerivAt (x / v)).comp x ((hasDerivAt_id x).div_const v)).const_mul _)
    rw [h2, hev]
    have h3 : (P.derivative.roots.map fun c => x - c * v).prod
        = v ^ (P.natDegree - 1) * (P.derivative.roots.map fun c => x / v - c).prod := by
      rw [← hcard, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun c _ => ?_
      field_simp
    rw [h3]
    obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := ⟨P.natDegree - 1, by omega⟩
    rw [hm]; simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-- Solutions `X` are bounded in terms of `v` and the value. -/
lemma root_bound (hP : P.Monic) (hN : 1 ≤ P.natDegree) {V Y : ℝ} (hV : 1 ≤ V) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v x : ℂ, ‖v‖ ≤ V → ‖hom P v x‖ ≤ Y → ‖x‖ ≤ B := by
  set S : ℝ := ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * V ^ P.natDegree with hS
  refine ⟨max 1 (Y + S), le_max_left _ _, fun v x hv hy => ?_⟩
  rcases le_or_gt ‖x‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := ⟨P.natDegree - 1, by omega⟩
  have e : x ^ P.natDegree = hom P v x
      - ∑ i ∈ Finset.range P.natDegree, P.coeff i * v ^ (P.natDegree - i) * x ^ i := by
    rw [hom_eq_sum, Finset.sum_range_succ]; simp [hP.coeff_natDegree]
  have hY : 0 ≤ Y := (norm_nonneg _).trans hy
  have h2 : ‖x‖ ^ P.natDegree ≤ Y + S * ‖x‖ ^ m := by
    rw [← norm_pow, e]
    refine (norm_sub_le _ _).trans (add_le_add hy ((norm_sum_le _ _).trans ?_))
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have a1 : ‖v‖ ^ (P.natDegree - i) ≤ V ^ P.natDegree :=
      (pow_le_pow_left₀ (norm_nonneg _) hv _).trans (pow_le_pow_right₀ hV (by omega))
    have a2 : ‖x‖ ^ i ≤ ‖x‖ ^ m := pow_le_pow_right₀ h1.le (by omega)
    gcongr
  have h3 : (1 : ℝ) ≤ ‖x‖ ^ m := one_le_pow₀ h1.le
  rw [hm, pow_succ] at h2
  have h4 : ‖x‖ ^ m * ‖x‖ ≤ ‖x‖ ^ m * (Y + S) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- The two-variable map. -/
noncomputable def fam (P : ℂ[X]) (p : ℂ × ℂ) : ℂ × ℂ := (p.1, hom P p.1 p.2)

lemma contDiff_fam (P : ℂ[X]) : ContDiff ℂ ⊤ (fam P) := contDiff_fst.prodMk (contDiff_hom P)

lemma isClosedMap_fam (hP : P.Monic) (hN : 1 ≤ P.natDegree) : IsClosedMap (fam P) := by
  refine IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2
    ⟨(contDiff_fam P).continuous, fun K hK => ?_⟩)
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨B, -, hB⟩ := root_bound hP hN (V := max 1 C) (Y := C) (le_max_left _ _)
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (contDiff_fam P).continuous) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨max (max 1 C) B, fun p hp => ?_⟩
  have h := hC _ hp
  rw [fam, Prod.norm_def, max_le_iff] at h
  rw [Prod.norm_def]
  exact max_le_max (h.1.trans (le_max_right _ _)) (hB _ _ (h.1.trans (le_max_right _ _)) h.2)

/-- Local inverses where the derivative in `X` does not vanish. -/
lemma exists_equiv (P : ℂ[X]) {p : ℂ × ℂ} (h : homD P p.1 p.2 ≠ 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt (fam P) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
  have hg : HasFDerivAt (fun p : ℂ × ℂ => hom P p.1 p.2) (fderiv ℂ (fun p : ℂ × ℂ => hom P p.1 p.2) p) p :=
    ((contDiff_hom P).differentiable (by simp) p).hasFDerivAt
  set g := fderiv ℂ (fun p : ℂ × ℂ => hom P p.1 p.2) p with hgdef
  have hD : g (0, 1) = homD P p.1 p.2 := by
    have h1 : HasDerivAt (fun x : ℂ => ((p.1, x) : ℂ × ℂ)) (0, 1) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (HasFDerivAt.comp_hasDerivAt (x := p.2) (f := fun x : ℂ => ((p.1, x) : ℂ × ℂ)) hg h1).unique
      (hasDerivAt_hom P p.1 p.2)
  have hsplit : ∀ a b : ℂ, g (a, b) = g (a, 0) + b * homD P p.1 p.2 := fun a b => by
    have : ((a, b) : ℂ × ℂ) = (a, 0) + b • (0, 1) := by simp
    rw [this, map_add, map_smul, hD, smul_eq_mul]
  let L1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod g
  let L2 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((homD P p.1 p.2)⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ
      - g.comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0)))
  refine ⟨ContinuousLinearEquiv.equivOfInverse L1 L2 ?_ ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [L1, L2, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.comp_apply, _root_.zero_apply, smul_eq_mul, hsplit a b]
    ext
    · rfl
    · simp only [add_sub_cancel_left]; field_simp
  · rintro ⟨a, b⟩
    simp only [L1, L2, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.comp_apply, _root_.zero_apply, smul_eq_mul]
    ext
    · rfl
    · simp only [hsplit a (_ * _)]; field_simp; ring
  · exact hasFDerivAt_fst.prodMk hg

/-- Regular values of `fam`. -/
def reg (P : ℂ[X]) : Set (ℂ × ℂ) := {q | ∀ x, hom P q.1 x = q.2 → homD P q.1 x ≠ 0}

theorem isCoveringMapOn_fam (hP : P.Monic) (hN : 1 ≤ P.natDegree) :
    IsCoveringMapOn (fam P) (reg P) := by
  refine (isClosedMap_fam hP hN).isCoveringMapOn_of_isLocalHomeomorphOn (fun q _ => ?_) fun p hp => ?_
  · have hne : P.scaleRoots q.1 - C q.2 ≠ 0 := by
      intro h0
      have h1 : P.scaleRoots q.1 = C q.2 := sub_eq_zero.1 h0
      have h2 := natDegree_scaleRoots P q.1
      rw [h1, natDegree_C] at h2; omega
    refine ((P.scaleRoots q.1 - C q.2).roots.toFinset.finite_toSet.image
      (fun x => (q.1, x))).subset ?_
    rintro ⟨v, x⟩ hx
    have hx' : (v, hom P v x) = q := hx
    subst hx'
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_C]
    exact sub_self _
  · obtain ⟨L, hL⟩ := exists_equiv P (p := p) (hp p.2 rfl)
    exact ⟨(contDiff_fam P).contDiffAt.toOpenPartialHomeomorph _ hL (by simp),
      (contDiff_fam P).contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp), rfl⟩

/-- The points of the closed disc where the equation `v^N P(X/v) = 1 + v^{2N}` has simple roots. -/
def good (P : ℂ[X]) : Set ℂ := {v | ‖v‖ ≤ 1 ∧ (v, 1 + v ^ (2 * P.natDegree)) ∈ reg P}

/-- The equation of the exterior map. -/
def Sol (P : ℂ[X]) (v x : ℂ) : Prop := hom P v x = 1 + v ^ (2 * P.natDegree)

/-- Continuous solutions agreeing at one point agree. -/
lemma sol_unique (hP : P.Monic) (hN : 1 ≤ P.natDegree) {U : Set ℂ} (hU : IsPreconnected U)
    (hUg : U ⊆ good P) {g h : ℂ → ℂ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (h1 : ∀ v ∈ U, Sol P v (g v)) (h2 : ∀ v ∈ U, Sol P v (h v)) {v0 : ℂ} (h0 : v0 ∈ U)
    (he : g v0 = h v0) : EqOn g h U := by
  have hcov := (isCoveringMapOn_fam hP hN).isCoveringMap_restrictPreimage
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have mem : ∀ (k : ℂ → ℂ), (∀ v ∈ U, Sol P v (k v)) → ∀ v : U, ((v : ℂ), k v) ∈ fam P ⁻¹' reg P := by
    intro k hk v
    change ((v : ℂ), hom P v (k v)) ∈ reg P
    rw [hk v v.2]; exact (hUg v.2).2
  let G : U → fam P ⁻¹' reg P := fun v => ⟨(v, g v), mem g h1 v⟩
  let K : U → fam P ⁻¹' reg P := fun v => ⟨(v, h v), mem h h2 v⟩
  have hG : Continuous G := (continuous_subtype_val.prodMk
    (continuousOn_iff_continuous_domRestrict.1 hg)).subtype_mk _
  have hK : Continuous K := (continuous_subtype_val.prodMk
    (continuousOn_iff_continuous_domRestrict.1 hh)).subtype_mk _
  have := hcov.eq_of_comp_eq hG hK (by
    funext v
    apply Subtype.ext
    change ((v : ℂ), hom P v (g v)) = ((v : ℂ), hom P v (h v))
    rw [h1 v v.2, h2 v v.2]) ⟨v0, h0⟩ (Subtype.ext (Prod.ext rfl he))
  intro v hv
  exact congrArg (fun q => q.1.2) (congrFun this ⟨v, hv⟩)

/-- The lift: a continuous solution on a star around `0` made of good points. -/
lemma exists_sol (hP : P.Monic) (hN : 1 ≤ P.natDegree) {U : Set ℂ}
    (hUg : U ⊆ good P) (hstar : ∀ v ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) * v ∈ U) :
    ∃ χ : ℂ → ℂ, ContinuousOn χ (U) ∧ χ 0 = 1 ∧ ∀ v ∈ U, Sol P v (χ v) := by
  classical
  have hcov := (isCoveringMapOn_fam hP hN).isCoveringMap_restrictPreimage
  have h01 : hom P 0 1 = 1 + 0 ^ (2 * P.natDegree) := by
    rw [hom_zero hP, zero_pow (by omega)]; simp
  let H : C(unitInterval × U, reg P) :=
    ⟨fun q => ⟨((q.1 : ℝ) * (q.2 : ℂ), 1 + ((q.1 : ℝ) * (q.2 : ℂ)) ^ (2 * P.natDegree)),
      (hUg (hstar q.2 q.2.2 q.1 q.1.2.1 q.1.2.2)).2⟩, by fun_prop⟩
  by_cases hne : (U).Nonempty
  · obtain ⟨w, hw⟩ := hne
    have h0g : (0 : ℂ) ∈ U := by simpa using hstar w hw 0 le_rfl zero_le_one
    have he : ((0 : ℂ), (1 : ℂ)) ∈ fam P ⁻¹' reg P := by
      change ((0 : ℂ), hom P 0 1) ∈ reg P
      rw [h01]; exact (hUg h0g).2
    let e : fam P ⁻¹' reg P := ⟨(0, 1), he⟩
    have H0 : ∀ a : U, H (0, a) = (reg P).restrictPreimage (fam P) (ContinuousMap.const (U) e a) := by
      intro a
      apply Subtype.ext
      change (((0 : ℝ) : ℂ) * (a : ℂ), 1 + (((0 : ℝ) : ℂ) * (a : ℂ)) ^ (2 * P.natDegree)) = ((0 : ℂ), hom P 0 1)
      rw [h01]; simp
    let K := hcov.liftHomotopy H (ContinuousMap.const (U) e) H0
    have hK : ∀ v : U, fam P (K (1, v)).1 = ((v : ℂ), 1 + (v : ℂ) ^ (2 * P.natDegree)) := by
      intro v
      have := congrArg Subtype.val (congrFun (hcov.liftHomotopy_lifts H _ H0) (1, v))
      refine Eq.trans this ?_
      change (((1 : ℝ) : ℂ) * (v : ℂ), 1 + (((1 : ℝ) : ℂ) * (v : ℂ)) ^ (2 * P.natDegree)) = _
      simp
    let χ : ℂ → ℂ := fun v => if hv : v ∈ U then (K (1, ⟨v, hv⟩)).1.2 else 0
    have hχ : ∀ (v : ℂ) (hv : v ∈ U), χ v = (K (1, ⟨v, hv⟩)).1.2 := fun v hv => by
      simp only [χ, hv, dite_true]
    refine ⟨χ, ?_, ?_, fun v hv => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (U).domRestrict χ = fun v : U => (K (1, v)).1.2 :=
        funext fun v => hχ v v.2
      rw [this]
      fun_prop
    · -- the lift of the constant path is constant
      rw [hχ 0 h0g]
      have hc : Continuous fun t : unitInterval => K (t, ⟨0, h0g⟩) := by fun_prop
      have hconst := hcov.const_of_comp hc (fun s t => by
        have hs := congrFun (hcov.liftHomotopy_lifts H _ H0) (s, ⟨0, h0g⟩)
        have ht := congrFun (hcov.liftHomotopy_lifts H _ H0) (t, ⟨0, h0g⟩)
        refine (hs.trans ?_).trans ht.symm
        apply Subtype.ext
        change (((s : ℝ) : ℂ) * (0 : ℂ), 1 + (((s : ℝ) : ℂ) * (0 : ℂ)) ^ (2 * P.natDegree))
          = (((t : ℝ) : ℂ) * (0 : ℂ), 1 + (((t : ℝ) : ℂ) * (0 : ℂ)) ^ (2 * P.natDegree))
        simp only [mul_zero]) 1 0
      have hz : K (0, ⟨0, h0g⟩) = e := hcov.liftHomotopy_zero H _ H0 _
      have : K (1, ⟨0, h0g⟩) = e := hconst.trans hz
      rw [this]
    · have h := hK ⟨v, hv⟩
      have h1 : (K (1, ⟨v, hv⟩)).1.1 = v := congrArg Prod.fst h
      have h2 : hom P (K (1, ⟨v, hv⟩)).1.1 (K (1, ⟨v, hv⟩)).1.2 = _ := congrArg Prod.snd h
      rw [h1] at h2
      rw [Sol, hχ v hv]; exact h2
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ => 1, by simp [hne], rfl, by simp [hne]⟩

/-- A continuous solution is holomorphic on open sets of good points. -/
lemma sol_diff {U : Set ℂ} (hU : IsOpen U) (hUg : U ⊆ good P) {χ : ℂ → ℂ}
    (hχ : ContinuousOn χ U) (h : ∀ v ∈ U, Sol P v (χ v)) : DifferentiableOn ℂ χ U := by
  intro v hv
  have h1 : homD P v (χ v) ≠ 0 := (hUg hv).2 _ (h v hv)
  obtain ⟨L, hL⟩ := exists_equiv P (p := (v, χ v)) h1
  have hs : HasStrictFDerivAt (fam P) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v, χ v) :=
    (contDiff_fam P).contDiffAt.hasStrictFDerivAt' hL (by simp)
  have hl := hs.to_localInverse
  have hinv := hs.eventually_left_inverse
  have hc : ContinuousAt (fun u => (u, χ u)) v :=
    continuousAt_id.prodMk (hχ.continuousAt (hU.mem_nhds hv))
  have hfv : fam P (v, χ v) = (v, 1 + v ^ (2 * P.natDegree)) := Prod.ext rfl (h v hv)
  have h2 : ∀ᶠ u in 𝓝 v, χ u = (hs.localInverse (fam P) L (v, χ v) (u, 1 + u ^ (2 * P.natDegree))).2 := by
    filter_upwards [hc.eventually hinv, hU.mem_nhds hv] with u hu huU
    have : fam P (u, χ u) = (u, 1 + u ^ (2 * P.natDegree)) := Prod.ext rfl (h u huU)
    rw [← this, hu]
  have h3 : DifferentiableAt ℂ (fun u : ℂ =>
      (hs.localInverse (fam P) L (v, χ v) (u, 1 + u ^ (2 * P.natDegree))).2) v := by
    refine DifferentiableAt.snd ?_
    refine DifferentiableAt.comp v (g := hs.localInverse (fam P) L (v, χ v)) ?_ (by fun_prop)
    rw [← hfv]; exact hl.hasFDerivAt.differentiableAt
  exact (h3.congr_of_eventuallyEq h2).differentiableWithinAt

end WidomTree
