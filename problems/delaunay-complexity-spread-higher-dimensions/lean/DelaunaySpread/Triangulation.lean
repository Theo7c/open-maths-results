/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

Strict edges belong to every Delaunay triangulation, and a set in general position with at
least `d + 1` points has a Delaunay triangulation.
-/
import DelaunaySpread.Statement

open RealInnerProductSpace

namespace DelaunaySpread

variable {d : ℕ}

/-- If an affine function is nonnegative on `s` and at most zero at a point `x` of the hull, then
`x` is in the hull of the points of `s` where it vanishes. -/
lemma mem_hull_zero {s : Finset (Pt d)} {x v : Pt d} {k : ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (Pt d))) (hs : ∀ y ∈ s, 0 ≤ ⟪y, v⟫ + k) (h : ⟪x, v⟫ + k ≤ 0) :
    x ∈ convexHull ℝ {y | y ∈ s ∧ ⟪y, v⟫ + k = 0} := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  have hsum : ∑ y ∈ s, w y * (⟪y, v⟫ + k) = ⟪x, v⟫ + k := by
    rw [← hwx, sum_inner]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul,
      real_inner_smul_left]
  have hz : ∀ y ∈ s, w y * (⟪y, v⟫ + k) = 0 := by
    have h0 : ∀ y ∈ s, 0 ≤ w y * (⟪y, v⟫ + k) := fun y hy => mul_nonneg (hw0 y hy) (hs y hy)
    exact (Finset.sum_eq_zero_iff_of_nonneg h0).1
      (le_antisymm (hsum ▸ h) (Finset.sum_nonneg h0))
  have hz' : ∀ y ∈ s, ¬ (⟪y, v⟫ + k = 0) → w y = 0 := fun y hy hne =>
    (mul_eq_zero.1 (hz y hy)).resolve_right hne
  have hset : {y | y ∈ s ∧ ⟪y, v⟫ + k = 0}
      = ((s.filter fun y => ⟪y, v⟫ + k = 0 : Finset (Pt d)) : Set (Pt d)) := by
    ext y; simp
  rw [hset, Finset.mem_convexHull']
  refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [← hw1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy' => hz' y hy ?_
    exact fun h => hy' (Finset.mem_filter.2 ⟨hy, h⟩)
  · rw [← hwx]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy' => ?_
    rw [hz' y hy (fun h => hy' (Finset.mem_filter.2 ⟨hy, h⟩)), zero_smul]

lemma dist_sq_eq (y c : Pt d) : dist y c ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, c⟫ + ‖c‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

/-- Two spheres: `s` on the first, outside the second; `x` in the hull of `s` and in the hull of
points on the second and outside the first. Then `x` is in the hull of the points of `s` on both. -/
lemma mem_hull_both {s : Finset (Pt d)} {T : Set (Pt d)} {x c c' : Pt d} {R R' : ℝ}
    (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hx : x ∈ convexHull ℝ (s : Set (Pt d))) (hxT : x ∈ convexHull ℝ T)
    (hs : ∀ y ∈ s, dist y c = R) (hs' : ∀ y ∈ s, R' ≤ dist y c')
    (hT : ∀ y ∈ T, dist y c' = R') (hT' : ∀ y ∈ T, R ≤ dist y c) :
    x ∈ convexHull ℝ {y | y ∈ s ∧ dist y c' = R'} := by
  -- the difference of the two power functions
  set v : Pt d := (2 : ℝ) • (c - c') with hv
  set k : ℝ := ‖c'‖ ^ 2 - R' ^ 2 - ‖c‖ ^ 2 + R ^ 2 with hk
  have key : ∀ y, ⟪y, v⟫ + k = (dist y c' ^ 2 - R' ^ 2) - (dist y c ^ 2 - R ^ 2) := by
    intro y
    rw [dist_sq_eq, dist_sq_eq, hv, inner_smul_right, inner_sub_right]; ring
  have h1 : ∀ y ∈ s, 0 ≤ ⟪y, v⟫ + k := by
    intro y hy
    rw [key, hs y hy]
    have := pow_le_pow_left₀ hR' (hs' y hy) 2
    linarith
  have h2 : ⟪x, v⟫ + k ≤ 0 := by
    have hconv : Convex ℝ {y : Pt d | ⟪y, v⟫ + k ≤ 0} := by
      have : {y : Pt d | ⟪y, v⟫ + k ≤ 0} = {y | innerSL ℝ v y ≤ -k} := by
        ext y; simp only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm v y]
        constructor <;> intro h <;> linarith
      rw [this]
      exact convex_halfSpace_le (innerSL ℝ v).toLinearMap.isLinear _
    refine convexHull_min ?_ hconv hxT
    intro y hy
    rw [Set.mem_ofPred_eq, key, hT y hy]
    have := pow_le_pow_left₀ hR (hT' y hy) 2
    linarith
  refine convexHull_mono ?_ (mem_hull_zero hx h1 h2)
  rintro y ⟨hy, h0⟩
  refine ⟨hy, ?_⟩
  rw [key, hs y hy] at h0
  exact (pow_left_inj₀ dist_nonneg hR' two_ne_zero).1 (by linarith)

/-- An edge with a sphere that leaves all other points strictly outside is in every Delaunay
triangulation, however ties are broken. -/
theorem IsDelaunayTriangulation.edge_mem {S : Finset (Pt d)}
    {K : Geometry.SimplicialComplex ℝ (Pt d)} (hK : IsDelaunayTriangulation S K)
    {p q : Pt d} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {c : Pt d} {R : ℝ}
    (hpc : dist p c = R) (hqc : dist q c = R) (h : ∀ z ∈ S, z ≠ p → z ≠ q → R < dist z c) :
    ({p, q} : Finset (Pt d)) ∈ K.faces := by
  classical
  have hmem : midpoint ℝ p q ∈ convexHull ℝ ({p, q} : Set (Pt d)) := by
    rw [convexHull_pair]; exact midpoint_mem_segment p q
  have hmS : midpoint ℝ p q ∈ K.space := by
    rw [hK.space_eq]
    refine convexHull_mono ?_ hmem
    rintro z (rfl | rfl) <;> simpa
  obtain ⟨s, hs, hms⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hmS
  obtain ⟨c', R', h1, h2⟩ := hK.empty_sphere s hs
  have hR : 0 ≤ R := hpc ▸ dist_nonneg
  obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces hs
  have hR' : 0 ≤ R' := h1 w hw ▸ dist_nonneg
  have hge : ∀ z ∈ S, R ≤ dist z c := by
    intro z hz
    by_cases hzp : z = p
    · rw [hzp, hpc]
    by_cases hzq : z = q
    · rw [hzq, hqc]
    exact (h z hz hzp hzq).le
  have hmid := mem_hull_both (s := s) (T := {p, q}) (c := c') (c' := c) hR' hR hms hmem h1
    (fun y hy => hge y (hK.subset s hs hy))
    (by rintro z (rfl | rfl) <;> assumption)
    (by rintro z (rfl | rfl) <;> exact h2 _ (by assumption))
  have hsub : {y | y ∈ s ∧ dist y c = R} ⊆ ({p, q} : Set (Pt d)) := by
    rintro y ⟨hy, hyR⟩
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact (h y (hK.subset s hs hy) hne.1 hne.2).ne' hyR
  have hp' : p ∈ s := by
    by_contra hps
    have : {y | y ∈ s ∧ dist y c = R} ⊆ {q} := by
      intro y hy
      rcases hsub hy with rfl | h
      · exact absurd hy.1 hps
      · exact h
    have h3 := convexHull_mono this hmid
    rw [convexHull_singleton, Set.mem_singleton_iff, midpoint_eq_right_iff] at h3
    exact hpq h3
  have hq' : q ∈ s := by
    by_contra hqs
    have : {y | y ∈ s ∧ dist y c = R} ⊆ {p} := by
      intro y hy
      rcases hsub hy with h | rfl
      · exact h
      · exact absurd hy.1 hqs
    have h3 := convexHull_mono this hmid
    rw [convexHull_singleton, Set.mem_singleton_iff, midpoint_eq_left_iff] at h3
    exact hpq h3
  refine K.down_closed hs ?_ ⟨p, by simp⟩
  intro z hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact hp'
  · rw [Finset.mem_singleton.1 hz]; exact hq'

/-- Faces of the Delaunay complex: nonempty subsets on a sphere with no point of `S` inside. -/
def delaunayFaces (S : Finset (Pt d)) : Set (Finset (Pt d)) :=
  {s | s.Nonempty ∧ s ⊆ S ∧ ∃ (c : Pt d) (R : ℝ), (∀ x ∈ s, dist x c = R) ∧ ∀ x ∈ S, R ≤ dist x c}

/-- In general position the Delaunay faces form a geometric simplicial complex. -/
def delaunayComplex (S : Finset (Pt d)) (hS : GeneralPosition S) :
    Geometry.SimplicialComplex ℝ (Pt d) where
  faces := delaunayFaces S
  isRelLowerSet_faces := by
    rintro s ⟨hne, hsS, c, R, h1, h2⟩
    refine ⟨hne, fun t hts ht => ⟨ht, hts.trans hsS, c, R, fun x hx => h1 x (hts hx), h2⟩⟩
  indep := by
    rintro s ⟨_, hsS, c, R, h1, _⟩
    exact hS.1 s hsS (hS.2 s hsS ⟨c, R, h1⟩)
  inter_subset_convexHull := by
    classical
    rintro s t ⟨⟨a, ha⟩, hsS, c, R, h1, h2⟩ ⟨⟨b, hb⟩, htS, c', R', h1', h2'⟩ x ⟨hxs, hxt⟩
    have hR : 0 ≤ R := h1 a ha ▸ dist_nonneg
    have hR' : 0 ≤ R' := h1' b hb ▸ dist_nonneg
    have k1 := mem_hull_both hR hR' hxs hxt h1 (fun y hy => h2' y (hsS hy))
      (fun y hy => h1' y hy) (fun y hy => h2 y (htS hy))
    have k2 := mem_hull_both hR' hR hxt hxs h1' (fun y hy => h2 y (htS hy))
      (fun y hy => h1 y hy) (fun y hy => h2' y (hsS hy))
    -- the points of `S` on both spheres are affinely independent
    let U : Finset (Pt d) := S.filter fun y => dist y c = R ∧ dist y c' = R'
    have hU : AffineIndependent ℝ ((↑) : U → Pt d) :=
      hS.1 U (Finset.filter_subset _ _) (hS.2 U (Finset.filter_subset _ _)
        ⟨c, R, fun y hy => (Finset.mem_filter.1 hy).2.1⟩)
    let s' : Finset (Pt d) := s.filter fun y => dist y c' = R'
    let t' : Finset (Pt d) := t.filter fun y => dist y c = R
    have hs' : s' ⊆ U := fun y hy => by
      obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hsS hy, h1 y hy, h⟩
    have ht' : t' ⊆ U := fun y hy => by
      obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨htS hy, h, h1' y hy⟩
    have e1 : {y | y ∈ s ∧ dist y c' = R'} = (s' : Set (Pt d)) := by ext y; simp [s']
    have e2 : {y | y ∈ t ∧ dist y c = R} = (t' : Set (Pt d)) := by ext y; simp [t']
    rw [e1] at k1
    rw [e2] at k2
    have k3 : x ∈ convexHull ℝ (s' : Set (Pt d)) ∩ convexHull ℝ (t' : Set (Pt d)) := ⟨k1, k2⟩
    rw [← hU.convexHull_inter hs' ht'] at k3
    refine convexHull_mono ?_ k3
    intro y hy
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hy
    exact ⟨(Finset.mem_filter.1 hy.1).1, (Finset.mem_filter.1 hy.2).1⟩

/-- Below a point in the interior of the hull there is a Delaunay face: among all affine
functions lying below `‖y‖ ^ 2` on `S`, take one that is largest at `x`. -/
lemma interior_subset_space {S : Finset (Pt d)} {x : Pt d}
    (hx : x ∈ interior (convexHull ℝ (S : Set (Pt d)))) :
    ∃ s ∈ delaunayFaces S, x ∈ convexHull ℝ (s : Set (Pt d)) := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hball : Metric.ball x δ ⊆ convexHull ℝ (S : Set (Pt d)) := hball.trans interior_subset
  -- `(v, k)` stands for the affine function `y ↦ ⟪y, v⟫ + k`
  let F : Set (Pt d × ℝ) := {a | ∀ y ∈ S, ⟪y, a.1⟫ + a.2 ≤ ‖y‖ ^ 2}
  have hFc : IsClosed F := by
    have : F = ⋂ y ∈ S, {a : Pt d × ℝ | ⟪y, a.1⟫ + a.2 ≤ ‖y‖ ^ 2} := by ext a; simp [F]
    rw [this]
    exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ S, ‖y‖ ^ 2 ≤ M := by
    obtain ⟨M, hM⟩ := (S.image fun y => ‖y‖ ^ 2).bddAbove
    exact ⟨M, fun y hy => hM (by simpa using ⟨y, hy, rfl⟩)⟩
  have hhull : ∀ a ∈ F, ∀ z ∈ convexHull ℝ (S : Set (Pt d)), ⟪z, a.1⟫ + a.2 ≤ M := by
    intro a ha z hz
    have hconv : Convex ℝ {y : Pt d | ⟪y, a.1⟫ + a.2 ≤ M} := by
      have : {y : Pt d | ⟪y, a.1⟫ + a.2 ≤ M} = {y | innerSL ℝ a.1 y ≤ M - a.2} := by
        ext y; simp only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm a.1 y]
        constructor <;> intro h <;> linarith
      rw [this]
      exact convex_halfSpace_le (innerSL ℝ a.1).toLinearMap.isLinear _
    exact convexHull_min (fun y hy => (ha y hy).trans (hM y hy)) hconv hz
  let G : Set (Pt d × ℝ) := F ∩ {a | 0 ≤ ⟪x, a.1⟫ + a.2}
  have hGc : IsClosed G := hFc.inter (isClosed_le (by fun_prop) (by fun_prop))
  have h0G : ((0 : Pt d), (0 : ℝ)) ∈ G := by
    refine ⟨fun y _ => ?_, ?_⟩
    · simp
    · simp
  have hM0 : 0 ≤ M := by simpa using hhull _ h0G.1 x (hball (Metric.mem_ball_self hδ))
  have hGb : ∀ a ∈ G, ‖a.1‖ ≤ 2 * M / δ := by
    rintro ⟨v, k⟩ ⟨ha, ha0⟩
    simp only [Set.mem_ofPred_eq] at ha0
    rcases eq_or_ne v 0 with rfl | hv
    · simp; positivity
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hz : x + (δ / 2 / ‖v‖) • v ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
      linarith
    have h1 := hhull _ ha _ (hball hz)
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have h2 : δ / 2 / ‖v‖ * ‖v‖ ^ 2 = δ / 2 * ‖v‖ := by field_simp
    rw [h2] at h1
    simp only
    rw [le_div_iff₀ hδ]
    linarith
  have hGcomp : IsCompact G := by
    refine Metric.isCompact_of_isClosed_isBounded hGc ?_
    refine (Metric.isBounded_closedBall (x := (0 : Pt d × ℝ))
      (r := 2 * M / δ + (M + ‖x‖ * (2 * M / δ)))).subset ?_
    rintro ⟨v, k⟩ ha
    have h1 := hGb _ ha
    simp only at h1
    have h2 := hhull _ ha.1 x (hball (Metric.mem_ball_self hδ))
    have h3 : (0 : ℝ) ≤ ⟪x, v⟫ + k := ha.2
    have h4 := abs_le.1 (abs_real_inner_le_norm x v)
    have h5 : ‖x‖ * ‖v‖ ≤ ‖x‖ * (2 * M / δ) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have h6 : 0 ≤ 2 * M / δ := by positivity
    have h7 : 0 ≤ ‖x‖ * (2 * M / δ) := by positivity
    simp only at h2
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (by simp only; linarith) ?_
    simp only [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [h4.2], by linarith [h4.1]⟩
  obtain ⟨⟨v, k⟩, ha, hmax⟩ := hGcomp.exists_isMaxOn ⟨_, h0G⟩
    (f := fun a : Pt d × ℝ => ⟪x, a.1⟫ + a.2) (by fun_prop)
  have hmax' : ∀ a ∈ F, ⟪x, a.1⟫ + a.2 ≤ ⟪x, v⟫ + k := by
    intro a haF
    by_cases h : 0 ≤ ⟪x, a.1⟫ + a.2
    · exact hmax ⟨haF, h⟩
    · have : (0 : ℝ) ≤ ⟪x, v⟫ + k := ha.2
      linarith
  have haF : ∀ y ∈ S, ⟪y, v⟫ + k ≤ ‖y‖ ^ 2 := ha.1
  let T : Finset (Pt d) := S.filter fun y => ⟪y, v⟫ + k = ‖y‖ ^ 2
  have hxT : x ∈ convexHull ℝ (T : Set (Pt d)) := by
    by_contra hxT
    -- separate `x` from the contact points and tilt the affine function
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hxT
    let w := (InnerProductSpace.toDual ℝ (Pt d)).symm f
    have hw : ∀ y, ⟪y, w⟫ = f y := by
      intro y; rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
    -- for small `t > 0` the function `ℓ - t (f - u)` still lies below on `S`
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ y ∈ S,
        ⟪y, v⟫ + k - t * (f y - u) ≤ ‖y‖ ^ 2 := by
      rw [Filter.eventually_all_finset]
      intro y hy
      by_cases hyT : y ∈ T
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : (0 : ℝ) < t := ht
        have h1 := hf2 y (subset_convexHull ℝ _ hyT)
        have h2 := (Finset.mem_filter.1 hyT).2
        have := mul_pos ht (sub_pos.2 h1)
        linarith
      · have hlt : ⟪y, v⟫ + k - 0 * (f y - u) < ‖y‖ ^ 2 := by
          have : ⟪y, v⟫ + k ≠ ‖y‖ ^ 2 := fun h => hyT (Finset.mem_filter.2 ⟨hy, h⟩)
          simpa using lt_of_le_of_ne (haF y hy) this
        have hc : Continuous fun t : ℝ => ⟪y, v⟫ + k - t * (f y - u) := by fun_prop
        filter_upwards [((hc.tendsto 0).eventually (gt_mem_nhds hlt)).filter_mono
          nhdsWithin_le_nhds] with t ht using ht.le
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : (0 : ℝ) < t := ht0
    have hF' : (v - t • w, k + t * u) ∈ F := by
      intro y hy
      have := ht y hy
      simp only [inner_sub_right, inner_smul_right, hw]
      linarith
    have h1 := hmax' _ hF'
    simp only [inner_sub_right, inner_smul_right, hw] at h1
    have := mul_pos ht0 (sub_pos.2 hf1)
    linarith
  have hTne : T.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨x, hxT⟩
  obtain ⟨p, hp⟩ := hTne
  have key : ∀ y, dist y ((1 / 2 : ℝ) • v) ^ 2
      = (‖y‖ ^ 2 - (⟪y, v⟫ + k)) + (k + ‖(1 / 2 : ℝ) • v‖ ^ 2) := by
    intro y; rw [dist_sq_eq, inner_smul_right]; ring
  have hp2 := (Finset.mem_filter.1 hp).2
  refine ⟨T, ⟨⟨p, hp⟩, Finset.filter_subset _ _, (1 / 2 : ℝ) • v, dist p ((1 / 2 : ℝ) • v),
    ?_, ?_⟩, hxT⟩
  · intro y hy
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [key, key, (Finset.mem_filter.1 hy).2, hp2]; ring
  · intro y hy
    refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [key, key, hp2]
    linarith [haF y hy]

/-- **Existence.** A set of at least `d + 1` points in general position has a Delaunay
triangulation, so statements about all its Delaunay triangulations are not vacuous. -/
theorem isDelaunayTriangulation_delaunayComplex (S : Finset (Pt d)) (hS : GeneralPosition S)
    (hcard : d + 1 ≤ S.card) : IsDelaunayTriangulation S (delaunayComplex S hS) := by
  refine ⟨fun s hs => hs.2.1, ?_, fun s hs => hs.2.2⟩
  have hfin : (delaunayFaces S).Finite :=
    S.powerset.finite_toSet.subset fun s hs => by simpa using hs.2.1
  have hclosed : IsClosed (delaunayComplex S hS).space := by
    unfold Geometry.SimplicialComplex.space
    exact hfin.isClosed_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hint : interior (convexHull ℝ (S : Set (Pt d))) ⊆ (delaunayComplex S hS).space := by
    intro x hx
    exact Geometry.SimplicialComplex.mem_space_iff.2 (interior_subset_space hx)
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_mono (Finset.coe_subset.2 hs.2.1) hxs
  · obtain ⟨t, htS, htc⟩ := Finset.exists_subset_card_eq hcard
    have hspan : affineSpan ℝ (S : Set (Pt d)) = ⊤ := by
      have h1 : affineSpan ℝ (Set.range ((↑) : t → Pt d)) = ⊤ :=
        (hS.1 t htS htc.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [htc])
      rw [Subtype.range_coe_subtype] at h1
      exact top_le_iff.1 (h1 ▸ affineSpan_mono ℝ (fun y hy => htS hy))
    have hne := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan
    calc convexHull ℝ (S : Set (Pt d)) ⊆ closure (convexHull ℝ (S : Set (Pt d))) := subset_closure
      _ = closure (interior (convexHull ℝ (S : Set (Pt d)))) :=
        ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne).symm
      _ ⊆ _ := closure_minimal hint hclosed

end DelaunaySpread
