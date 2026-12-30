/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

The starting points: parallel slices of a sphere, each carrying two copies of a grid.
-/
import DelaunaySpread.General
import DelaunaySpread.Triangulation

open Filter Topology RealInnerProductSpace

namespace DelaunaySpread

variable {m : ℕ}

/-- The point with first coordinate `h`, second coordinate `t`, remaining coordinates `z`. -/
noncomputable def pt (h t : ℝ) (z : Fin m → ℝ) : Pt (m + 2) :=
  WithLp.toLp 2 (Fin.cons h (Fin.cons t z : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ)

lemma dist_pt (h t h' t' : ℝ) (z z' : Fin m → ℝ) :
    dist (pt h t z) (pt h' t' z') ^ 2 = (h - h') ^ 2 + ((t - t') ^ 2 + ∑ i, (z i - z' i) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [pt, Fin.sum_univ_succ, Real.dist_eq, sq_abs]

lemma norm_pt (h t : ℝ) (z : Fin m → ℝ) :
    ‖pt h t z‖ ^ 2 = h ^ 2 + (t ^ 2 + ∑ i, z i ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [pt, Fin.sum_univ_succ, sq_abs]

/-- The axis. -/
noncomputable def ax : Pt (m + 2) := EuclideanSpace.single 0 1

lemma norm_ax : ‖(ax : Pt (m + 2))‖ = 1 := by simp [ax]

lemma inner_ax (h t : ℝ) (z : Fin m → ℝ) : ⟪pt h t z, ax⟫ = h := by
  simp [ax, pt, EuclideanSpace.inner_single_right]

/-- Height of slice `k`. -/
noncomputable def ht (r : ℝ) (k : ℕ) : ℝ := -(r / 2) + 2 * k

/-- Squared last radius: what is left of `r ^ 2` for the second coordinate. -/
noncomputable def rem (r : ℝ) (k : ℕ) (z : Fin m → ℤ) : ℝ :=
  r ^ 2 - ht r k ^ 2 - ∑ i, (2 * (z i : ℝ)) ^ 2

/-- Points of the sphere of radius `r`: slice `k`, grid point `z`, upper or lower half. -/
noncomputable def sp (r : ℝ) (k : ℕ) (z : Fin m → ℤ) (b : Bool) : Pt (m + 2) :=
  pt (ht r k) ((if b then 1 else -1) * √(rem r k z)) (fun i => 2 * (z i : ℝ))

section
variable {r : ℝ} {k : ℕ} {z : Fin m → ℤ}

lemma one_le_rem (hk : 2 * (k : ℝ) ≤ r)
    (hz : 4 * ∑ i, (z i : ℝ) ^ 2 + 1 ≤ 3 * r ^ 2 / 4) : 1 ≤ rem r k z := by
  have h1 : ht r k ^ 2 ≤ (r / 2) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> unfold ht
    · have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    · linarith
  have h2 : ∑ i, (2 * (z i : ℝ)) ^ 2 = 4 * ∑ i, (z i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold rem
  rw [h2]; linarith

lemma norm_sp (hr : 0 < r) (h : 1 ≤ rem r k z) (b : Bool) : ‖sp r k z b‖ = r := by
  refine (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
  rw [sp, norm_pt, mul_pow, Real.sq_sqrt (by linarith)]
  have : ((if b then 1 else -1 : ℝ)) ^ 2 = 1 := by cases b <;> simp
  rw [this]; unfold rem; ring

lemma inner_sp (b : Bool) : ⟪sp r k z b, ax⟫ = ht r k := inner_ax _ _ _

lemma sep_sp {k' : ℕ} {z' : Fin m → ℤ} {b b' : Bool} (h : 1 ≤ rem r k z)
    (hne : (k, z, b) ≠ (k', z', b')) : 2 ≤ dist (sp r k z b) (sp r k' z' b') := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [sp, sp, dist_pt]
  have hs : 0 ≤ ∑ i, (2 * (z i : ℝ) - 2 * (z' i : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hk : k = k'
  · subst hk
    by_cases hz : z = z'
    · subst hz
      have hb : b ≠ b' := fun h => hne (by rw [h])
      have h4 : 4 ≤ ((if b then 1 else -1) * √(rem r k z)
          - (if b' then 1 else -1) * √(rem r k z)) ^ 2 := by
        have h5 := Real.sq_sqrt (show 0 ≤ rem r k z by linarith)
        cases b <;> cases b' <;> simp at hb ⊢ <;> nlinarith
      nlinarith [sq_nonneg (ht r k - ht r k)]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
      have h1 : (1 : ℝ) ≤ ((z i : ℝ) - z' i) ^ 2 := by
        have : (1 : ℤ) ≤ (z i - z' i) ^ 2 := by
          have := sub_ne_zero.2 hi
          have : 0 < (z i - z' i) ^ 2 := by positivity
          omega
        exact_mod_cast this
      have h2 := Finset.single_le_sum (f := fun i => (2 * (z i : ℝ) - 2 * (z' i : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 := sq_nonneg (ht r k - ht r k)
      have h4 := sq_nonneg ((if b then 1 else -1) * √(rem r k z)
          - (if b' then 1 else -1) * √(rem r k z'))
      nlinarith
  · have h1 : (1 : ℝ) ≤ ((k : ℝ) - k') ^ 2 := by
      have : (1 : ℤ) ≤ ((k : ℤ) - k') ^ 2 := by
        have : (k : ℤ) - k' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk)
        have : 0 < ((k : ℤ) - k') ^ 2 := by positivity
        omega
      exact_mod_cast this
    have h2 : (ht r k - ht r k') ^ 2 = 4 * ((k : ℝ) - k') ^ 2 := by unfold ht; ring
    have h4 := sq_nonneg ((if b then 1 else -1) * √(rem r k z)
          - (if b' then 1 else -1) * √(rem r k' z'))
    rw [h2]; linarith

end

/-- Index set: slice, grid point, half; or an extra point. -/
abbrev Idx (N : ℕ) (G : Finset (Fin m → ℤ)) (X : Finset (Pt (m + 2))) :=
  (Fin N × G × Bool) ⊕ X

/-- What the construction delivers, with all moves less than `1 / 100`. `X` is an optional finite
set of extra points away from the sphere. -/
theorem config (hm : 0 < m) {r R0 : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R0) (N : ℕ) (hN2 : 2 ≤ N)
    (hN : ∀ k < N, 2 * (k : ℝ) ≤ r)
    (G : Finset (Fin m → ℤ)) (h0G : 0 ∈ G)
    (hG : ∀ z ∈ G, 4 * ∑ i, (z i : ℝ) ^ 2 + 1 ≤ 3 * r ^ 2 / 4)
    (X : Finset (Pt (m + 2))) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y)
    (hXr : ∀ x ∈ X, r + 2 ≤ ‖x‖) (hXR : ∀ x ∈ X, ‖x‖ ≤ R0) :
    ∃ S : Finset (Pt (m + 2)), GeneralPosition S ∧ (S : Set (Pt (m + 2))).Nontrivial ∧
      S.card = N * (G.card * 2) + X.card ∧
      r / 4 ≤ spread S ∧ spread S ≤ (2 * R0 + 1 / 50) / (99 / 50) ∧
      ∀ K, IsDelaunayTriangulation S K → N * (G.card * G.card) ≤ numEdges K := by
  classical
  have hr0 : 0 < r := by linarith
  let x : Idx N G X → Pt (m + 2) := Sum.elim (fun a => sp r a.1 a.2.1 a.2.2) (fun a => a)
  have hrem : ∀ (k : Fin N) (z : G), 1 ≤ rem r k z.1 := fun k z =>
    one_le_rem (hN k k.2) (hG z z.2)
  have hxs : ∀ a, ‖x (Sum.inl a)‖ = r := fun a => norm_sp hr0 (hrem _ _) _
  have hsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j) := by
    rintro (a | a) (b | b) hab
    · refine sep_sp (hrem _ _) fun h => hab ?_
      obtain ⟨k, ⟨z, hz⟩, c⟩ := a
      obtain ⟨k', ⟨z', hz'⟩, c'⟩ := b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have h1 := Fin.ext h1
      subst h1; subst h2; subst h3; rfl
    · have h1 := hXr b b.2
      have h2 := norm_sub_norm_le (b : Pt (m + 2)) (x (Sum.inl a))
      rw [hxs, ← dist_eq_norm, dist_comm] at h2
      exact le_trans (by linarith) h2
    · have h1 := hXr a a.2
      have h2 := norm_sub_norm_le (a : Pt (m + 2)) (x (Sum.inl b))
      rw [hxs, ← dist_eq_norm] at h2
      exact le_trans (by linarith) h2
    · exact hX a a.2 b b.2 fun h => hab (congrArg _ (Subtype.ext h))
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra h
    have := hsep i j h
    rw [hij, dist_self] at this
    linarith
  have hxR : ∀ i, ‖x i‖ ≤ R0 := by
    rintro (a | a)
    · rw [hxs]; exact hrR
    · exact hXR a a.2
  let A0 : Finset (Idx N G X) := Finset.univ.filter fun i => i.isLeft
  let P : Finset (Idx N G X) := Finset.univ.filter fun i => ∃ k z, i = Sum.inl (k, z, true)
  have hA0 : ∀ a, Sum.inl a ∈ A0 := fun a => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hP : ∀ k z, Sum.inl (k, z, true) ∈ P := fun k z =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, k, z, rfl⟩
  have hP' : ∀ k z, Sum.inl (k, z, false) ∉ P := by
    intro k z h
    obtain ⟨-, k', z', h⟩ := Finset.mem_filter.1 h
    exact Bool.false_ne_true (congrArg (fun a => a.2.2) (Sum.inl.inj h))
  have htf : ∀ (k k' : Fin N) (a b : G),
      (Sum.inl (k, a, true) : Idx N G X) ≠ Sum.inl (k', b, false) := fun k k' a b h =>
    Bool.false_ne_true (congrArg (fun a => a.2.2) (Sum.inl.inj h)).symm
  obtain ⟨y, hy1, hy2⟩ := core (x := x) (r := r) (e := ax) (A0 := A0) (P := P) (ε := 1 / 200)
    hr0 norm_ax hinj
    (by rintro (a | a) h
        · exact hxs a
        · simp [A0] at h)
    (by rintro (a | a) h
        · simp [A0] at h
        · have := hXr a a.2
          exact lt_of_lt_of_le (by linarith) this)
    (by norm_num)
  have hyne : ∀ i j, i ≠ j → y i ≠ y j := by
    intro i j hij h
    have h1 := hsep i j hij
    have h2 := dist_triangle_left (x i) (x j) (y i)
    have h3 := hy1 i
    have h4 := hy1 j
    rw [← h] at h4
    linarith
  -- all the edges survive in a neighbourhood
  have hev : ∀ᶠ z in 𝓝 y, ∀ (k : Fin N) (a b : G),
      Wit z (Sum.inl (k, a, true)) (Sum.inl (k, b, false)) := by
    rw [eventually_all]; intro k
    rw [eventually_all]; intro a
    rw [eventually_all]; intro b
    refine Wit.nhds (hy2 _ (hP k a) (hA0 _) _ (hA0 _) (hP' k b) ?_)
      (hyne _ _ (htf _ _ _ _))
    exact (inner_sp _).trans (inner_sp _).symm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨w, hw1, hwinj, hwgp⟩ := exists_generalPosition (by omega : 0 < m + 2) y
    (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 200))
  have hwit := hball (y := w) ((dist_pi_lt_iff hδ).2 fun i => (hw1 i).trans_le (min_le_left _ _))
  have hwx : ∀ i, dist (w i) (x i) < 1 / 100 := by
    intro i
    have h1 := dist_triangle (w i) (y i) (x i)
    have h2 := (hw1 i).trans_le (min_le_right _ _)
    have h3 := hy1 i
    linarith
  have hup : ∀ i j, dist (w i) (w j) ≤ dist (x i) (x j) + 1 / 50 := by
    intro i j
    have h1 := dist_triangle4 (w i) (x i) (x j) (w j)
    have h2 := hwx i
    have h3 := hwx j
    rw [dist_comm] at h3
    linarith
  have hlow : ∀ i j, dist (x i) (x j) - 1 / 50 ≤ dist (w i) (w j) := by
    intro i j
    have h1 := dist_triangle4 (x i) (w i) (w j) (x j)
    have h2 := hwx i
    have h3 := hwx j
    rw [dist_comm] at h2
    linarith
  set S : Finset (Pt (m + 2)) := Finset.univ.image w with hS
  have hmem : ∀ i, w i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmem' : ∀ i, w i ∈ (S : Set (Pt (m + 2))) := fun i => hmem i
  let i1 : Idx N G X := Sum.inl (⟨0, by omega⟩, ⟨0, h0G⟩, true)
  let i2 : Idx N G X := Sum.inl (⟨0, by omega⟩, ⟨0, h0G⟩, false)
  let i3 : Idx N G X := Sum.inl (⟨1, by omega⟩, ⟨0, h0G⟩, true)
  have h12 : i1 ≠ i2 := htf _ _ _ _
  have h13 : i1 ≠ i3 := fun h =>
    absurd (congrArg (fun a => a.1.val) (Sum.inl.inj h)) (by simp)
  have hnt : (S : Set (Pt (m + 2))).Nontrivial :=
    ⟨w i1, hmem' _, w i2, hmem' _, fun h => h12 (hwinj h)⟩
  have hinf : 99 / 50 ≤ (S : Set (Pt (m + 2))).infsep := by
    refine hnt.le_infsep ?_
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have h1 := hsep i j fun h => hab (h ▸ rfl)
    have h2 := hlow i j
    linarith
  have hinf0 : 0 < (S : Set (Pt (m + 2))).infsep := by linarith
  have hdiam : Metric.diam (S : Set (Pt (m + 2))) ≤ 2 * R0 + 1 / 50 := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    intro a ha b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have h1 := hup i j
    have h2 := dist_le_norm_add_norm (x i) (x j)
    linarith [hxR i, hxR j]
  -- lower bound for the diameter and upper bound for the least distance
  have hA : ∀ k : ℕ, 2 * (k : ℝ) ≤ r → r ^ 2 / 4 ≤ rem r k (0 : Fin m → ℤ) := by
    intro k hk
    have h1 : ht r k ^ 2 ≤ (r / 2) ^ 2 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      refine sq_le_sq' ?_ ?_ <;> unfold ht <;> linarith
    simp only [rem, Pi.zero_apply, Int.cast_zero, mul_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    nlinarith
  have hsq : ∀ k : ℕ, 2 * (k : ℝ) ≤ r → r / 2 ≤ √(rem r k (0 : Fin m → ℤ)) := by
    intro k hk
    refine Real.le_sqrt_of_sq_le ?_
    have := hA k hk
    linarith
  have hd12 : r ≤ dist (x i1) (x i2) := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    change r ^ 2 ≤ dist (sp r 0 0 true) (sp r 0 0 false) ^ 2
    rw [sp, sp, dist_pt]
    have h1 := hsq 0 (by simpa using hr0.le)
    simp only [sub_self]
    norm_num
    nlinarith
  have hd13 : dist (x i1) (x i3) ≤ 3 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    change dist (sp r 0 0 true) (sp r 1 0 true) ^ 2 ≤ 3 ^ 2
    rw [sp, sp, dist_pt]
    have h1 := hsq 0 (by simpa using hr0.le)
    have h2 := hsq 1 (by push_cast; linarith)
    have h3 := Real.sq_sqrt (show 0 ≤ rem r 0 (0 : Fin m → ℤ) by
      have := hA 0 (by simpa using hr0.le); nlinarith)
    have h4 := Real.sq_sqrt (show 0 ≤ rem r 1 (0 : Fin m → ℤ) by
      have := hA 1 (by push_cast; linarith); nlinarith)
    have h5 : rem r 1 (0 : Fin m → ℤ) - rem r 0 (0 : Fin m → ℤ) = 2 * r - 4 := by
      simp [rem, ht]; ring
    set a := √(rem r 0 (0 : Fin m → ℤ))
    set b := √(rem r 1 (0 : Fin m → ℤ))
    have h6 : (b - a) * (b + a) = 2 * r - 4 := by nlinarith
    have h7 : 0 ≤ b - a := by
      by_contra h
      push Not at h
      nlinarith
    have h8 : b - a ≤ 2 := by
      by_contra h
      push Not at h
      nlinarith
    have h9 : (ht r 0 - ht r 1) ^ 2 = 4 := by unfold ht; push_cast; ring
    rw [h9]
    simp only [sub_self]
    norm_num
    nlinarith
  have hlb : r / 4 ≤ spread S := by
    have h1 : r - 1 / 50 ≤ Metric.diam (S : Set (Pt (m + 2))) := by
      have h2 := Metric.dist_le_diam_of_mem S.finite_toSet.isBounded (hmem' i1) (hmem' i2)
      linarith [hlow i1 i2]
    have h2 : (S : Set (Pt (m + 2))).infsep ≤ 3 + 1 / 50 := by
      have h3 := Set.infsep_le_dist_of_mem (hmem' i1) (hmem' i3) fun h => h13 (hwinj h)
      linarith [hup i1 i3]
    unfold spread
    rw [le_div_iff₀ hinf0]
    nlinarith
  refine ⟨S, hwgp, hnt, ?_, hlb, ?_, ?_⟩
  · rw [hS, Finset.card_image_of_injective _ hwinj, Finset.card_univ]
    simp [Idx]
  · unfold spread
    exact div_le_div₀ (by linarith) hdiam (by norm_num) hinf
  · intro K hK
    let f : Fin N × G × G → Finset (Pt (m + 2)) := fun a =>
      {w (Sum.inl (a.1, a.2.1, true)), w (Sum.inl (a.1, a.2.2, false))}
    have hf : Function.Injective f := by
      rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ h
      have h1 : w (Sum.inl (k, a, true)) ∈ f (k', a', b') := h ▸ Finset.mem_insert_self _ _
      have h2 : w (Sum.inl (k, b, false)) ∈ f (k', a', b') :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h1 := (Finset.mem_insert.1 h1).resolve_right fun h =>
        htf _ _ _ _ (hwinj (Finset.mem_singleton.1 h))
      have h2 := Finset.mem_singleton.1 ((Finset.mem_insert.1 h2).resolve_left fun h =>
        htf _ _ _ _ (hwinj h).symm)
      have h1 := Sum.inl.inj (hwinj h1)
      have h2 := Sum.inl.inj (hwinj h2)
      exact Prod.ext (congrArg (fun a => a.1) h1)
        (Prod.ext (congrArg (fun a => a.2.1) h1) (congrArg (fun a => a.2.1) h2))
    have hfaces : Set.range f ⊆ {s ∈ K.faces | s.card = 2} := by
      rintro _ ⟨⟨k, a, b⟩, rfl⟩
      have hne : w (Sum.inl (k, a, true)) ≠ w (Sum.inl (k, b, false)) := fun h =>
        htf _ _ _ _ (hwinj h)
      obtain ⟨c, R, h1, h2, h3⟩ := (hwit k a b).sphere
      refine ⟨hK.edge_mem (hmem _) (hmem _) hne h1 h2 ?_, Finset.card_pair hne⟩
      intro z hz hz1 hz2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact h3 i (fun h => hz1 (h ▸ rfl)) (fun h => hz2 (h ▸ rfl))
    have hfin : {s ∈ K.faces | s.card = 2}.Finite :=
      S.powerset.finite_toSet.subset fun s hs => by simpa using hK.subset s hs.1
    have h1 := Set.ncard_le_ncard hfaces hfin
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
      Nat.card_eq_fintype_card] at h1
    simpa [numEdges] using h1

end DelaunaySpread
