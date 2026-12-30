/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

Strict Delaunay edges survive small moves, and small moves reach general position.
-/
import DelaunaySpread.Core

open Filter Topology RealInnerProductSpace

namespace DelaunaySpread

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A strict edge survives every sufficiently small move of all the points. -/
lemma Wit.nhds {y : ι → E} {a b : ι} (h : Wit y a b) (hab : y a ≠ y b) :
    ∀ᶠ z in 𝓝 y, Wit z a b := by
  obtain ⟨v, k, h1, h2, h3⟩ := h
  let μ : (ι → E) → ℝ := fun z =>
    -(‖z a‖ ^ 2 - ‖z b‖ ^ 2 + 2 * ⟪z a - z b, v⟫) / (2 * ‖z a - z b‖ ^ 2)
  let V : (ι → E) → E := fun z => v + μ z • (z a - z b)
  let K : (ι → E) → ℝ := fun z => -(‖z a‖ ^ 2 + 2 * ⟪z a, V z⟫)
  have hd : (2 * ‖y a - y b‖ ^ 2) ≠ 0 := by
    have := sub_ne_zero.2 hab; positivity
  have hμ : ContinuousAt μ y := by
    unfold μ
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  have hV : ContinuousAt V y := by unfold V; fun_prop
  have hz : ∀ i, ContinuousAt (fun z : ι → E => z i) y :=
    fun i => (continuous_apply i).continuousAt
  have hK : ContinuousAt K y :=
    (((hz a).norm.pow 2).add (continuousAt_const.mul ((hz a).inner (𝕜 := ℝ) hV))).neg
  have hμ0 : μ y = 0 := by
    unfold pw at h1 h2
    simp only [μ, inner_sub_left]
    rw [div_eq_zero_iff]; left; linarith
  have hV0 : V y = v := by simp [V, hμ0]
  have hK0 : K y = k := by
    unfold pw at h1
    simp only [K, hV0]; linarith
  have hne : ∀ᶠ z in 𝓝 y, z a ≠ z b := by
    have hc : ContinuousAt (fun z : ι → E => z a - z b) y := by fun_prop
    filter_upwards [hc.eventually_ne (sub_ne_zero.2 hab)] with z hz using sub_ne_zero.1 hz
  have hall : ∀ᶠ z in 𝓝 y, ∀ i, i ≠ a → i ≠ b → 0 < pw (V z) (K z) (z i) := by
    rw [eventually_all]; intro i
    by_cases hi : i ≠ a ∧ i ≠ b
    · have hc : ContinuousAt (fun z : ι → E => pw (V z) (K z) (z i)) y :=
        (((hz i).norm.pow 2).add (continuousAt_const.mul ((hz i).inner (𝕜 := ℝ) hV))).add hK
      have h0 : 0 < pw (V y) (K y) (y i) := by rw [hV0, hK0]; exact h3 i hi.1 hi.2
      filter_upwards [hc.eventually (lt_mem_nhds h0)] with z hz _ _ using hz
    · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ hi
  filter_upwards [hne, hall] with z hz1 hz2
  refine ⟨V z, K z, ?_, ?_, hz2⟩
  · simp only [pw, K]; ring
  · have h6 : ⟪z a - z b, V z⟫ = -(‖z a‖ ^ 2 - ‖z b‖ ^ 2) / 2 := by
      have h7 : μ z * ‖z a - z b‖ ^ 2
          = -(‖z a‖ ^ 2 - ‖z b‖ ^ 2 + 2 * ⟪z a - z b, v⟫) / 2 := by
        have h8 : ‖z a - z b‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz1)
        simp only [μ]; field_simp
      simp only [V, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [h7]; ring
    rw [inner_sub_left] at h6
    simp only [pw, K]; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The witness as a sphere, in terms of distances. -/
lemma Wit.sphere {y : ι → E} {a b : ι} (h : Wit y a b) :
    ∃ (c : E) (R : ℝ), dist (y a) c = R ∧ dist (y b) c = R ∧
      ∀ i, i ≠ a → i ≠ b → R < dist (y i) c := by
  obtain ⟨v, k, h1, h2, h3⟩ := h
  have key : ∀ z, dist z (-v) ^ 2 = pw v k z + (‖v‖ ^ 2 - k) := by
    intro z
    rw [dist_eq_norm, sub_neg_eq_add, norm_add_sq_real, pw]; ring
  refine ⟨-v, dist (y a) (-v), rfl, ?_, ?_⟩
  · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [key, key, h1, h2]
  · intro i hia hib
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [key, key, h1]; linarith [h3 i hia hib]

end

open MeasureTheory

/-- A sphere through `d + 1` affinely independent points is unique. -/
lemma center_unique {d : ℕ} {t : Finset (Pt d)} (hi : AffineIndependent ℝ ((↑) : t → Pt d))
    (hc : t.card = d + 1) {c c' : Pt d} {R R' : ℝ} (h : ∀ x ∈ t, dist x c = R)
    (h' : ∀ x ∈ t, dist x c' = R') : c = c' := by
  have htop : vectorSpan ℝ (Set.range ((↑) : t → Pt d)) = ⊤ :=
    hi.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp [hc])
  have hle : vectorSpan ℝ (Set.range ((↑) : t → Pt d)) ≤ (ℝ ∙ (c' - c))ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
      ((h _ q.2).trans (h _ p.2).symm) ((h' _ q.2).trans (h' _ p.2).symm)
  rw [htop, top_le_iff] at hle
  have : c' - c ∈ (ℝ ∙ (c' - c))ᗮ := by rw [hle]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at this
  exact (sub_eq_zero.1 this).symm

/-- A new point can be added to a set in general position, as close as we like to any place. -/
lemma GeneralPosition.exists_insert {d : ℕ} (hd : 0 < d) {S : Finset (Pt d)}
    (hS : GeneralPosition S) (x : Pt d) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist z x < ε ∧ z ∉ S ∧ GeneralPosition (insert z S) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B1 : Set (Pt d) := ⋃ t ∈ S.powerset.filter (fun t => t.card ≤ d),
    (affineSpan ℝ (t : Set (Pt d)) : Set (Pt d))
  let Z : Finset (Pt d) → Set (Pt d) := fun t =>
    {z | ∃ (c : Pt d) (R : ℝ), dist z c = R ∧ ∀ x ∈ t, dist x c = R}
  let B2 : Set (Pt d) := ⋃ t ∈ S.powerset.filter (fun t => t.card = d + 1), Z t
  have h1 : volume B1 = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 ?_
    intro t ht
    have ht := (Finset.mem_filter.1 ht).2
    refine Measure.addHaar_affineSubspace _ _ ?_
    intro htop
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp at htop
    · have h2 : vectorSpan ℝ (t : Set (Pt d)) = ⊤ := by
        rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
      have h3 := finrank_vectorSpan_image_finset_le ℝ (id : Pt d → Pt d) t
        (n := t.card - 1) (by have := hne.card_pos; omega)
      rw [Finset.image_id, h2, finrank_top, finrank_euclideanSpace_fin] at h3
      have := hne.card_pos
      omega
  have h2 : volume B2 = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 ?_
    intro t ht
    obtain ⟨htS, htc⟩ := Finset.mem_filter.1 ht
    have hi := hS.1 t (Finset.mem_powerset.1 htS) htc.le
    by_cases hZ : (Z t).Nonempty
    · obtain ⟨z0, c0, R0, h0, h0'⟩ := hZ
      refine measure_mono_null ?_ (Measure.addHaar_sphere volume c0 R0)
      rintro z ⟨c, R, h, h'⟩
      have hcc := center_unique hi htc h' h0'
      subst hcc
      obtain ⟨w, hw⟩ : t.Nonempty := Finset.card_pos.1 (by omega)
      rw [Metric.mem_sphere, h, ← h' w hw, h0' w hw]
    · rw [Set.not_nonempty_iff_eq_empty.1 hZ]; simp
  have hB : ¬ Metric.ball x ε ⊆ B1 ∪ B2 := by
    intro hsub
    exact (Metric.measure_ball_pos volume x hε).ne' (measure_mono_null hsub (measure_union_null h1 h2))
  obtain ⟨z, hz, hzB⟩ := Set.not_subset.1 hB
  have hz1 : ∀ t ⊆ S, t.card ≤ d → z ∉ affineSpan ℝ (t : Set (Pt d)) := by
    intro t ht htc hzt
    exact hzB (Or.inl (Set.mem_biUnion (Finset.mem_coe.2
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ht, htc⟩)) hzt))
  have hz2 : ∀ t ⊆ S, t.card = d + 1 → z ∉ Z t := by
    intro t ht htc hzt
    exact hzB (Or.inr (Set.mem_biUnion (Finset.mem_coe.2
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ht, htc⟩)) hzt))
  have hzS : z ∉ S := by
    intro h
    refine hz1 {z} (by simpa using h) (by simpa using Nat.succ_le_of_lt hd) ?_
    exact subset_affineSpan ℝ _ (by simp)
  refine ⟨z, hz, hzS, ?_, ?_⟩
  · intro t ht htc
    by_cases hzt : z ∈ t
    · have hsub : t.erase z ⊆ S := by
        intro w hw
        exact (Finset.mem_insert.1 (ht (Finset.mem_of_mem_erase hw))).resolve_left
          (Finset.ne_of_mem_erase hw)
      have hcard := Finset.card_erase_of_mem hzt
      have h3 := hS.1 _ hsub (by omega)
      have h4 := hz1 _ hsub (by omega)
      refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨z, hzt⟩) ?_ ?_
      · exact h3.comp_embedding ⟨fun w : {w : t // w ≠ ⟨z, hzt⟩} => (⟨w.1.1, Finset.mem_erase.2
          ⟨fun h => w.2 (Subtype.ext h), w.1.2⟩⟩ : (t.erase z : Finset (Pt d))),
          fun a b h => Subtype.ext (Subtype.ext (congrArg (fun u => u.1) h))⟩
      · refine fun h => h4 (affineSpan_mono ℝ ?_ h)
        rintro _ ⟨w, hw, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hw (Subtype.ext h), w.2⟩)
    · refine hS.1 t ?_ htc
      intro w hw
      exact (Finset.mem_insert.1 (ht hw)).resolve_left (fun h => hzt (h ▸ hw))
  · rintro t ht ⟨c, R, hcR⟩
    by_cases hzt : z ∈ t
    · by_contra hlt
      have hsub : t.erase z ⊆ S := by
        intro w hw
        exact (Finset.mem_insert.1 (ht (Finset.mem_of_mem_erase hw))).resolve_left
          (Finset.ne_of_mem_erase hw)
      have hcard := Finset.card_erase_of_mem hzt
      obtain ⟨u, hu, huc⟩ := Finset.exists_subset_card_eq (s := t.erase z) (n := d + 1) (by omega)
      exact hz2 u (hu.trans hsub) huc
        ⟨c, R, hcR z hzt, fun w hw => hcR w (Finset.mem_of_mem_erase (hu hw))⟩
    · refine hS.2 t ?_ ⟨c, R, hcR⟩
      intro w hw
      exact (Finset.mem_insert.1 (ht hw)).resolve_left (fun h => hzt (h ▸ hw))

lemma generalPosition_empty {d : ℕ} : GeneralPosition (∅ : Finset (Pt d)) := by
  refine ⟨?_, ?_⟩
  · intro t ht _
    have : t = ∅ := Finset.subset_empty.1 ht
    subst this
    exact affineIndependent_of_subsingleton ℝ _
  · intro t ht _
    have : t = ∅ := Finset.subset_empty.1 ht
    simp [this]

/-- Every finite family can be moved into general position by less than `ε`. -/
theorem exists_generalPosition {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Pt d) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ι → Pt d, (∀ i, dist (z i) (y i) < ε) ∧ Function.Injective z ∧
      GeneralPosition (Finset.univ.image z) := by
  classical
  suffices H : ∀ I : Finset ι, ∃ z : ι → Pt d, (∀ i, dist (z i) (y i) < ε) ∧
      Set.InjOn z I ∧ GeneralPosition (I.image z) by
    obtain ⟨z, h1, h2, h3⟩ := H Finset.univ
    exact ⟨z, h1, by simpa using h2, h3⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨y, fun i => by simpa using hε, by simp, by simpa using generalPosition_empty⟩
  | insert a I ha ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    obtain ⟨w, hw1, hw2, hw3⟩ := h3.exists_insert hd (y a) hε
    have himg : I.image (Function.update z a w) = I.image z :=
      Finset.image_congr fun i hi => Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
    refine ⟨Function.update z a w, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = a
      · subst hi; simpa using hw1
      · rw [Function.update_of_ne hi]; exact h1 i
    · rw [Finset.coe_insert, Set.injOn_insert (by simpa using ha)]
      refine ⟨?_, ?_⟩
      · intro i hi j hj hij
        rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi)),
          Function.update_of_ne (fun h : j = a => ha (h ▸ hj))] at hij
        exact h2 hi hj hij
      · rw [Function.update_self, ← Finset.coe_image, himg]
        exact hw2
    · rw [Finset.image_insert, Function.update_self, himg]
      exact hw3

end DelaunaySpread
