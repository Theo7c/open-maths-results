/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Local
import Hull.HullB

/-!
# Finitely many cells, and the limit `M → ∞` (Part C)
-/

namespace ThreePlanes

open Filter Topology

theorem qd_cont (c : Fin 6 → ℝ) : Continuous (qd c) := by unfold qd; fun_prop

/-- Two quadratics that agree on a box are equal. -/
theorem qd_inj {c c' : Fin 6 → ℝ} {p : E} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : E, |x.1 - p.1| ≤ ε → |x.2 - p.2| ≤ ε → qd c x = qd c' x) : c = c' := by
  have a0 : |(0 : ℝ)| ≤ ε := by simpa using hε.le
  have a1 : |ε| ≤ ε := (abs_of_pos hε).le
  have a2 : |-ε| ≤ ε := by rw [abs_neg]; exact a1
  have h' : ∀ s t : ℝ, |s| ≤ ε → |t| ≤ ε → qd c (p.1 + s, p.2 + t) = qd c' (p.1 + s, p.2 + t) :=
    fun s t hs ht => h _ (by simpa using hs) (by simpa using ht)
  have e0 := h' 0 0 a0 a0
  have e1 := h' ε 0 a1 a0
  have e2 := h' (-ε) 0 a2 a0
  have e3 := h' 0 ε a0 a1
  have e4 := h' 0 (-ε) a0 a2
  have e5 := h' ε ε a1 a1
  simp only [qd] at e0 e1 e2 e3 e4 e5
  have ne : ε ≠ 0 := hε.ne'
  have ne2 : ε ^ 2 ≠ 0 := by positivity
  have c3 : c 3 = c' 3 := mul_right_cancel₀ ne2 (by linear_combination (e1 + e2) / 2 - e0)
  have c4 : c 4 = c' 4 := mul_right_cancel₀ ne2 (by linear_combination (e3 + e4) / 2 - e0)
  have c5 : c 5 = c' 5 := mul_right_cancel₀ ne2 (by linear_combination e5 - e1 - e3 + e0)
  rw [c3, c4, c5] at e0 e1 e3
  have c1 : c 1 = c' 1 := mul_right_cancel₀ ne (by linear_combination e1 - e0)
  have c2 : c 2 = c' 2 := mul_right_cancel₀ ne (by linear_combination e3 - e0)
  rw [c1, c2] at e0
  have c0 : c 0 = c' 0 := by linear_combination e0
  funext i
  fin_cases i <;> assumption

/-- The index set of the lines through the points of `A` in the three directions. -/
abbrev Ln (A : Finset E) := {a // a ∈ A} × Fin 3

/-- The affine function vanishing on the line `j`. -/
def ln {A : Finset E} (j : Ln A) (p : E) : ℝ :=
  ![p.1 - j.1.1.1, p.2 - j.1.1.2, (p.1 - p.2) - (j.1.1.1 - j.1.1.2)] j.2

/-- A sign. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The open cell with sign vector `σ`. -/
def Cell {A : Finset E} (σ : Ln A → Bool) : Set E := {p | p ∈ Qi ∧ ∀ j, 0 < sg (σ j) * ln j p}
/-- The closed cell with sign vector `σ` (inside the open triangle). -/
def CCell {A : Finset E} (σ : Ln A → Bool) : Set E := {p | p ∈ Qi ∧ ∀ j, 0 ≤ sg (σ j) * ln j p}

variable {A : Finset E}

theorem ln_cont (j : Ln A) : Continuous (ln j) := by
  obtain ⟨a, i⟩ := j
  unfold ln
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

theorem ln_comb (j : Ln A) (p q : E) (a b : ℝ) (h : a + b = 1) :
    ln j (a • p + b • q) = a * ln j p + b * ln j q := by
  obtain rfl : a = 1 - b := by linarith
  obtain ⟨c, i⟩ := j
  fin_cases i <;> simp only [ln, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem Qi_comb {p q : E} (hp : p ∈ Qi) (hq : q ∈ Qi) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : a + b = 1) : a • p + b • q ∈ Qi := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨q1, q2, q3⟩ := hq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · positivity
  · have := mul_le_mul_of_nonneg_left p2.le ha
    have := mul_lt_mul_of_pos_left q2 hb
    linarith
  · have := mul_le_mul_of_nonneg_left p3.le ha
    have := mul_lt_mul_of_pos_left q3 hb
    linarith

/-- Moving from a closed cell towards a point of the open cell. -/
theorem cell_comb {σ : Ln A → Bool} {p q : E} (hp : p ∈ CCell σ) (hq : q ∈ Cell σ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (h : a + b = 1) : a • p + b • q ∈ Cell σ := by
  refine ⟨Qi_comb hp.1 hq.1 ha hb h, fun j => ?_⟩
  rw [ln_comb j p q a b h]
  have := mul_nonneg ha (hp.2 j)
  have := mul_pos hb (hq.2 j)
  linarith

theorem cell_sub {σ : Ln A → Bool} : Cell σ ⊆ CCell σ := fun _ h => ⟨h.1, fun j => (h.2 j).le⟩

theorem cell_convex (σ : Ln A → Bool) : Convex ℝ (Cell σ) := by
  intro p hp q hq a b ha hb h
  rcases eq_or_lt_of_le hb with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simpa using hp
  · exact cell_comb (cell_sub hp) hq ha hb h

/-- Every interior point lies in the closed cell of a nonempty open cell. -/
theorem cover {p : E} (hp : p ∈ Qi) : ∃ σ : Ln A → Bool, (Cell σ).Nonempty ∧ p ∈ CCell σ := by
  classical
  set σ : Ln A → Bool := fun j => decide (0 ≤ ln j p) with hσ
  have cont : Continuous fun t : ℝ => p + t • ((2 : ℝ), (1 : ℝ)) := by fun_prop
  have t0 : Tendsto (fun t : ℝ => p + t • ((2 : ℝ), (1 : ℝ))) (𝓝[>] 0) (𝓝 p) := by
    have := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have up : ∀ j : Ln A, ∀ t : ℝ, 0 < t → ln j p < ln j (p + t • ((2 : ℝ), (1 : ℝ))) := by
    rintro ⟨a, i⟩ t ht
    fin_cases i <;> simp only [ln, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : Ln A, ln j p < 0 → ln j (p + t • ((2 : ℝ), (1 : ℝ))) < 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : ln j p < 0
    · have := (((ln_cont j).tendsto p).comp t0).eventually_lt_const hj
      filter_upwards [this] with t ht _ using ht
    · exact Eventually.of_forall fun _ a => absurd a hj
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ :=
    ((ev.and (t0.eventually (Qi_open.mem_nhds hp))).and self_mem_nhdsWithin).exists
  refine ⟨σ, ⟨_, ht2, fun j => ?_⟩, hp, fun j => ?_⟩
  · by_cases hj : 0 ≤ ln j p
    · have := up j t ht3
      simp only [hσ, hj, decide_true, sg, ite_true]; linarith
    · have := ht1 j (not_le.1 hj)
      simp only [hσ, hj, decide_false, sg, Bool.false_eq_true, ite_false]; linarith
  · by_cases hj : 0 ≤ ln j p
    · simp only [hσ, hj, decide_true, sg, ite_true]; linarith
    · simp only [hσ, hj, decide_false, sg, Bool.false_eq_true, ite_false]; linarith

theorem cell_off {K : Finset (E × ℝ)} (hA : K.image Prod.fst = A) {σ : Ln A → Bool} {p : E}
    (hp : p ∈ Cell σ) : Off K p := by
  intro k hk
  have hm : k.1 ∈ A := hA ▸ Finset.mem_image_of_mem _ hk
  have key : ∀ i, ln (A := A) (⟨k.1, hm⟩, i) p ≠ 0 := by
    intro i e
    have := hp.2 (⟨k.1, hm⟩, i)
    rw [e, mul_zero] at this
    exact lt_irrefl _ this
  exact ⟨sub_ne_zero.1 (key 0), sub_ne_zero.1 (key 1), sub_ne_zero.1 (key 2)⟩

/-- Proposition A: on each cell, `W` is one quadratic function. -/
theorem W_cell {K : Finset (E × ℝ)} {M B : ℝ} (h : Cfg K M B) (hA : K.image Prod.fst = A)
    {σ : Ln A → Bool} (hne : (Cell σ).Nonempty) : ∃ c, ∀ p ∈ CCell σ, W K M p = qd c p := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ε₀, hε₀, c, hc⟩ := W_local h hp₀.1 (cell_off hA hp₀)
  set V : Set E := {p | ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, |x.1 - p.1| ≤ ε → |x.2 - p.2| ≤ ε →
    W K M x = qd c x} with hV
  have near : ∀ p : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 p, |y.1 - p.1| < ε ∧ |y.2 - p.2| < ε := by
    intro p ε hε
    have n1 : ∀ᶠ x : E in nhds p, |x.1 - p.1| < ε :=
      (by fun_prop : Continuous fun x : E => |x.1 - p.1|).tendsto p |>.eventually_lt_const (by simpa)
    have n2 : ∀ᶠ x : E in nhds p, |x.2 - p.2| < ε :=
      (by fun_prop : Continuous fun x : E => |x.2 - p.2|).tendsto p |>.eventually_lt_const (by simpa)
    exact n1.and n2
  have Vopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨ε, hε, hp⟩
    filter_upwards [near p (ε / 2) (by positivity)] with y hy
    refine ⟨ε / 2, by positivity, fun x x1 x2 => hp x ?_ ?_⟩
    · have := abs_sub_le x.1 y.1 p.1; linarith [hy.1]
    · have := abs_sub_le x.2 y.2 p.2; linarith [hy.2]
  have sub : Cell σ ⊆ V := by
    refine (cell_convex σ).isPreconnected.subset_of_closure_inter_subset Vopen
      ⟨p₀, hp₀, ε₀, hε₀, hc⟩ ?_
    rintro p ⟨hcl, hpc⟩
    obtain ⟨ε, hε, c', hc'⟩ := W_local h hpc.1 (cell_off hA hpc)
    obtain ⟨y, hy, ε', hε', hy'⟩ :=
      mem_closure_iff_nhds.1 hcl _ (near p (ε / 2) (by positivity))
    have hy : |y.1 - p.1| < ε / 2 ∧ |y.2 - p.2| < ε / 2 := hy
    have : c' = c := by
      refine qd_inj (p := y) (ε := min ε' (ε / 2)) (lt_min hε' (by positivity)) fun x x1 x2 => ?_
      rw [← hc' x, hy' x (x1.trans (min_le_left _ _)) (x2.trans (min_le_left _ _))]
      · have := abs_sub_le x.1 y.1 p.1; linarith [hy.1, x1.trans (min_le_right _ _)]
      · have := abs_sub_le x.2 y.2 p.2; linarith [hy.2, x2.trans (min_le_right _ _)]
    exact ⟨ε, hε, this ▸ hc'⟩
  refine ⟨c, fun p hp => ?_⟩
  have cont : Continuous fun t : ℝ => (1 - t) • p + t • p₀ := by fun_prop
  have t0 : Tendsto (fun t : ℝ => (1 - t) • p + t • p₀) (𝓝[>] 0) (𝓝 p) := by
    have := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have l1 := (W_cont h hp.1).tendsto.comp t0
  have l2 := ((qd_cont c).tendsto p).comp t0
  refine tendsto_nhds_unique_of_eventuallyEq l1 l2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨ε, hε, hx⟩ := sub (cell_comb hp hp₀ (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1
    (by ring))
  exact hx _ (by simpa using hε.le) (by simpa using hε.le)

/-- The data at height zero. -/
noncomputable def flat (K : Finset (E × ℝ)) : Finset (E × ℝ) := K.image fun k => (k.1, 0)
/-- The data reflected in the horizontal plane. -/
noncomputable def refl (K : Finset (E × ℝ)) : Finset (E × ℝ) := K.image fun k => (k.1, -k.2)

theorem flat_fst (K : Finset (E × ℝ)) : (flat K).image Prod.fst = K.image Prod.fst := by
  rw [flat, Finset.image_image]; rfl

theorem refl_fst (K : Finset (E × ℝ)) : (refl K).image Prod.fst = K.image Prod.fst := by
  rw [refl, Finset.image_image]; rfl

/-- Standing assumption in this part: the data lie over the open triangle, heights in `[-m, m]`. -/
structure Dat (K : Finset (E × ℝ)) (m : ℝ) : Prop where
  inn : ∀ k ∈ K, k.1 ∈ Qi
  ht : ∀ k ∈ K, |k.2| ≤ m
  pos : 0 ≤ m

variable {K : Finset (E × ℝ)} {m : ℝ}

theorem Dat.refl (h : Dat K m) : Dat (refl K) m := by
  refine ⟨?_, ?_, h.pos⟩ <;> intro k hk <;> obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
  · exact h.inn k hk'
  · simpa using h.ht k hk'

theorem Dat.cfg (h : Dat K m) {M : ℝ} (hM : m ≤ M) : Cfg K M m :=
  ⟨h.inn, fun k hk => by linarith [(abs_le.1 (h.ht k hk)).1],
    fun k hk => (abs_le.1 (h.ht k hk)).2, by linarith [h.pos]⟩

theorem Dat.cfg0 (h : Dat K m) : Cfg (flat K) 1 0 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> intro k hk <;> obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
  · exact h.inn k hk'
  · simp
  · exact le_rfl

theorem W_anti (h : Dat K m) {M M' : ℝ} (h1 : m ≤ M) (h2 : M ≤ M') {p : E} (hp : p ∈ Q) :
    W K M' p ≤ W K M p :=
  le_W (h.cfg h1) fun u hu => W_le ⟨hu.dc, hu.ob, fun q hq => by linarith [hu.lb q hq]⟩ hp

theorem dc_comb {u : E → ℝ} {S : Set E} (hu : DC S u) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    DC S fun p => a + b * u p := by
  intro d hd x s t r h1 h2 h3 h4
  have := mul_le_mul_of_nonneg_left (hu d hd x s t r h1 h2 h3 h4) hb
  simp only; linarith

/-- Over the planar hull `{W° = 0}` the functions `W_M` stay bounded below (Lemma 8). -/
theorem W_low (h : Dat K m) {M : ℝ} (hM : m ≤ M) {p : E} (hp : p ∈ Qi)
    (h0 : W (flat K) 1 p = 0) : -m ≤ W K M p := by
  obtain ⟨V, hV, hVW⟩ := W_extend (h.cfg hM)
  have M0 := h.pos
  have e0 : 0 < 1 / (M + 1) := by have : 0 < M + 1 := by linarith
                                  positivity
  have adm : Adm (flat K) 1 (fun q => 1 / (M + 1) * m + 1 / (M + 1) * V q) := by
    refine ⟨fun d hd x a b c h1 h2 _ _ => dc_comb hV _ e0.le d hd x a b c h1 h2 trivial trivial,
      ?_, ?_⟩
    · intro k hk
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
      have a := (W_adm (h.cfg hM)).ob k hk'
      rw [← hVW _ (Qi_sub (h.inn k hk'))] at a
      have b := (abs_le.1 (h.ht k hk')).1
      have := mul_nonneg e0.le (show 0 ≤ m + V k.1 by linarith)
      simp only; linarith
    · intro q hq
      have a := (W_adm (h.cfg hM)).lb q hq
      rw [← hVW q hq] at a
      have b := mul_le_mul_of_nonneg_left (show -(M + 1) ≤ m + V q by linarith) e0.le
      have c : 1 / (M + 1) * -(M + 1) = -1 := by
        have : M + 1 ≠ 0 := by linarith
        field_simp
      linarith
  have k := W_le adm (Qi_sub hp)
  rw [h0, ← mul_add] at k
  have := (mul_nonneg_iff_of_pos_left e0).1 k
  rw [← hVW p (Qi_sub hp)]; linarith

/-- A directionally concave function on the plane is bounded below on the triangle. -/
theorem dc_bdd {u : E → ℝ} (hu : DC Set.univ u) : ∃ M : ℝ, ∀ p ∈ Q, -M ≤ u p := by
  set l := min (u (0, 0)) (min (u (1, 0)) (u (1, 1))) with hl
  have l1 : l ≤ u (0, 0) := min_le_left _ _
  have l2 : l ≤ u (1, 0) := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : l ≤ u (1, 1) := (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ d, Dir d → ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → l ≤ u x → l ≤ u y → ∀ s : ℝ,
      y = x + s • d → l ≤ u (x + (t * s) • d) := by
    intro d hd x y t t0 t1 hx hy s e
    have := dc_lam hu hd x 0 s (a := 1 - t) (b := t) (by linarith) t0 (by ring)
    rw [← e, zero_smul, add_zero, mul_zero, zero_add] at this
    have a := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - t by linarith)
    have b := mul_le_mul_of_nonneg_left hy t0
    linarith
  refine ⟨-l, fun p hp => ?_⟩
  rw [neg_neg]
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3
  have k1 : l ≤ u (b, b) := by
    have := key (1, 1) (.inr (.inr rfl)) (0, 0) (1, 1) b h1 (h2.trans h3) l1 l3 1 (by simp)
    simpa using this
  have k2 : l ≤ u (1, b) := by
    have := key (0, 1) (.inr (.inl rfl)) (1, 0) (1, 1) b h1 (h2.trans h3) l2 l3 1 (by simp)
    simpa using this
  rcases eq_or_lt_of_le (h2.trans h3) with e | e
  · obtain rfl : a = b := by linarith
    exact k1
  · have hpos : 0 < 1 - b := by linarith
    have := key (1, 0) (.inl rfl) (b, b) (1, b) ((a - b) / (1 - b)) (div_nonneg (by linarith) hpos.le)
      (by rw [div_le_one hpos]; linarith) k1 k2 (1 - b) (by simp)
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    simpa using this

/-- The condition over all concave functions of the plane, in terms of the functions `W_M`. -/
theorem all_iff (h : Dat K m) {p : E} (hp : p ∈ Qi) {z : ℝ} :
    (∀ u, DC Set.univ u → (∀ k ∈ K, k.2 ≤ u k.1) → z ≤ u p) ↔ ∀ n : ℕ, z ≤ W K (m + n) p := by
  constructor
  · intro H n
    have hc := h.cfg (M := m + n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    obtain ⟨V, hV, hVW⟩ := W_extend hc
    rw [← hVW p (Qi_sub hp)]
    refine H V hV fun k hk => ?_
    rw [hVW _ (Qi_sub (h.inn k hk))]
    exact (W_adm hc).ob k hk
  · intro H u hu hk
    obtain ⟨M, hM⟩ := dc_bdd hu
    obtain ⟨n, hn⟩ := exists_nat_ge (M - m)
    refine (H n).trans (W_le ⟨fun d hd x a b c h1 h2 _ _ => hu d hd x a b c h1 h2 trivial trivial,
      hk, fun q hq => ?_⟩ (Qi_sub hp))
    linarith [hM q hq]

/-- Points of the hull lie over the planar hull, which is `{W° = 0}`. -/
theorem flat_of_NH (h : Dat K m) (hne : K.Nonempty) {p : E} {z : ℝ}
    (H : ∀ u, DC Set.univ u → (∀ k ∈ K, k.2 ≤ u k.1) → z ≤ u p) :
    p ∈ Qi ∧ W (flat K) 1 p = 0 := by
  -- a concave function that is nonnegative on the data is nonnegative at `p`
  have key : ∀ v, DC Set.univ v → (∀ k ∈ K, 0 ≤ v k.1) → 0 ≤ v p := by
    intro v hv hk
    by_contra hlt
    push Not at hlt
    have k := H _ (dc_comb hv m (b := (|m - z| + 1) / (-v p))
      (div_nonneg (by positivity) (by linarith))) (fun k hk' => by
        have a := (abs_le.1 (h.ht k hk')).2
        have b := mul_nonneg (div_nonneg (show 0 ≤ |m - z| + 1 by positivity)
          (show 0 ≤ -v p by linarith)) (hk k hk')
        linarith)
    have e : (|m - z| + 1) / (-v p) * v p = -(|m - z| + 1) := by
      have : v p ≠ 0 := hlt.ne
      field_simp
    rw [e] at k
    linarith [le_abs_self (m - z)]
  have hpQ : p ∈ Qi := by
    obtain ⟨k₀, hk₀, hmin⟩ := K.exists_min_image (fun k => ell k.1) hne
    have a := key _ (dc_comb ell_dc (-ell k₀.1) zero_le_one) (fun k hk => by
      have := hmin k hk; linarith)
    have b := ell_pos.2 (h.inn k₀ hk₀)
    exact ell_pos.1 (by linarith)
  refine ⟨hpQ, le_antisymm (W_le_B h.cfg0 (Qi_sub hpQ)) ?_⟩
  obtain ⟨V, hV, hVW⟩ := W_extend h.cfg0
  rw [← hVW p (Qi_sub hpQ)]
  refine key V hV fun k hk => ?_
  rw [hVW _ (Qi_sub (h.inn k hk))]
  exact (W_adm h.cfg0).ob (k.1, 0) (Finset.mem_image.2 ⟨k, hk, rfl⟩)

/-- On each closed cell, the limit of the `W_M` over the planar hull is a quadratic. -/
theorem lim_cell (h : Dat K m) (hA : K.image Prod.fst = A) {σ : Ln A → Bool}
    (hne : (Cell σ).Nonempty) : ∃ c, ∀ p ∈ CCell σ, W (flat K) 1 p = 0 → ∀ z : ℝ,
      (∀ n : ℕ, z ≤ W K (m + n) p) ↔ z ≤ qd c p := by
  set s : Set E := {p | p ∈ CCell σ ∧ W (flat K) 1 p = 0} with hs
  let Φ : (Fin 6 → ℝ) →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun c p => qd c p.1
      map_add' := fun a b => by funext p; simp only [qd, Pi.add_apply]; ring
      map_smul' := fun a b => by
        funext p; simp only [qd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hcl : IsClosed (LinearMap.range Φ : Set (s → ℝ)) := Submodule.closed_of_finiteDimensional _
  have hM : ∀ n : ℕ, m ≤ m + n := fun n => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have anti : ∀ p ∈ Qi, Antitone fun n : ℕ => W K (m + n) p := fun p hp a b hab =>
    W_anti h (hM a) (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                        linarith) (Qi_sub hp)
  have bdd : ∀ p ∈ s, BddBelow (Set.range fun n : ℕ => W K (m + n) p) := by
    rintro p ⟨hp, hp0⟩
    exact ⟨-m, by rintro _ ⟨n, rfl⟩; exact W_low h (hM n) hp.1 hp0⟩
  have mem : (fun p : s => ⨅ n : ℕ, W K (m + n) p.1) ∈ (LinearMap.range Φ : Set (s → ℝ)) := by
    refine hcl.mem_of_tendsto (f := fun (n : ℕ) (p : s) => W K (m + n) p.1) (b := atTop) ?_ ?_
    · rw [tendsto_pi_nhds]
      exact fun p => tendsto_atTop_ciInf (anti p.1 p.2.1.1) (bdd p.1 p.2)
    · refine Eventually.of_forall fun n => ?_
      obtain ⟨c, hc⟩ := W_cell (h.cfg (hM n)) hA hne
      exact ⟨c, funext fun p => (hc p.1 p.2.1).symm⟩
  obtain ⟨c, hc⟩ := mem
  refine ⟨c, fun p hp hp0 z => ?_⟩
  have e : qd c p = ⨅ n : ℕ, W K (m + n) p := congrFun hc ⟨p, hp, hp0⟩
  rw [e]
  exact ⟨le_ciInf, fun hz n => hz.trans (ciInf_le (bdd p ⟨hp, hp0⟩) n)⟩

/-- The hull in normalised coordinates: over each of finitely many cells it is
`{q₀ = 0, -q₋ ≤ z ≤ q₊}` with quadratic `q₀`, `q₋`, `q₊`. -/
theorem NH_cells (h : Dat K m) (hne : K.Nonempty) :
    ∃ q₀ qp qm : {σ : Ln (K.image Prod.fst) → Bool // (Cell σ).Nonempty} → Fin 6 → ℝ,
      ∀ (p : E) (z : ℝ), (p, z) ∈ NH K ↔
        ∃ σ, p ∈ CCell σ.1 ∧ qd (q₀ σ) p = 0 ∧ z ≤ qd (qp σ) p ∧ -z ≤ qd (qm σ) p := by
  have h0 := fun σ : {σ : Ln (K.image Prod.fst) → Bool // (Cell σ).Nonempty} =>
    W_cell h.cfg0 (flat_fst K) σ.2
  have h1 := fun σ : {σ : Ln (K.image Prod.fst) → Bool // (Cell σ).Nonempty} =>
    lim_cell h rfl σ.2
  have h2 := fun σ : {σ : Ln (K.image Prod.fst) → Bool // (Cell σ).Nonempty} =>
    lim_cell h.refl (refl_fst K) σ.2
  have ff : flat (refl K) = flat K := by rw [flat, refl, Finset.image_image]; rfl
  rw [ff] at h2
  choose q₀ hq₀ using h0
  choose qp hqp using h1
  choose qm hqm using h2
  have neg : ∀ u : E → ℝ, (∀ k ∈ K, -k.2 ≤ u k.1) ↔ ∀ k ∈ refl K, k.2 ≤ u k.1 := by
    intro u
    constructor
    · intro H k hk
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
      exact H k hk'
    · intro H k hk
      exact H _ (Finset.mem_image_of_mem (fun k : E × ℝ => (k.1, -k.2)) hk)
  refine ⟨q₀, qp, qm, fun p z => ?_⟩
  rw [NH_iff]
  simp only [neg]
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨hp, hp0⟩ := flat_of_NH h hne a
    obtain ⟨σ, hσ, hpσ⟩ := cover (A := K.image Prod.fst) hp
    refine ⟨⟨σ, hσ⟩, hpσ, ?_, ?_, ?_⟩
    · rw [← hq₀ ⟨σ, hσ⟩ p hpσ]; exact hp0
    · exact (hqp ⟨σ, hσ⟩ p hpσ hp0 z).1 ((all_iff h hp).1 a)
    · exact (hqm ⟨σ, hσ⟩ p hpσ hp0 (-z)).1 ((all_iff h.refl hp).1 b)
  · rintro ⟨σ, hpσ, e0, e1, e2⟩
    have hp0 : W (flat K) 1 p = 0 := by rw [hq₀ σ p hpσ]; exact e0
    exact ⟨(all_iff h hpσ.1).2 ((hqp σ p hpσ hp0 z).2 e1),
      (all_iff h.refl hpσ.1).2 ((hqm σ p hpσ hp0 (-z)).2 e2)⟩

end ThreePlanes
