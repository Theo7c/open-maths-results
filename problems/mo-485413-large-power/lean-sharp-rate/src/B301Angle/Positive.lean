/- Bridge E6. `P(N_d) > 0` for every `d ≥ 3`. Example: three vectors with pairwise angles of 60°,
and the remaining ones orthonormal and orthogonal to them. The nonzero eigenvalues are the roots of
`8z² - 5z + 1`, not real. Near this example no real eigenvalue can dominate, so by E2 almost every
nearby configuration lies in `N_d`; and `law` charges every nonempty open set. -/
import B301Angle.Cover

open MeasureTheory Set Filter Topology Polynomial Matrix
open OMA.S_mo_485413_large_power B301

namespace B301Angle

/-! ## The example -/

/-- Entries of the example: (1,1,0), (1,0,1), (0,1,1) and then unit vectors. -/
noncomputable def exN (i k : ℕ) : ℝ :=
  if i < 3 ∧ k < 3 then (if i + k = 2 then 0 else 1) else if i = k then 1 else 0

noncomputable def exX (n : ℕ) (i k : Fin (n + 3)) : ℝ := exN i k

lemma exN_big {i k : ℕ} (h : 3 ≤ i ∨ 3 ≤ k) : exN i k = if i = k then 1 else 0 := by
  have h' : ¬ (i < 3 ∧ k < 3) := by omega
  rw [exN, if_neg h']

lemma exN_gram {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    exN a 0 * exN b 0 + exN a 1 * exN b 1 + exN a 2 * exN b 2 = if a = b then 2 else 1 := by
  interval_cases a <;> interval_cases b <;> norm_num [exN]

lemma sum_three {R : Type*} [AddCommMonoid R] {n : ℕ} (F : Fin (n + 3) → R)
    (hF : ∀ k : Fin (n + 3), 3 ≤ (k : ℕ) → F k = 0) :
    ∑ k, F k = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ := by
  have h : ∑ k : Fin n, F k.succ.succ.succ = 0 :=
    Finset.sum_eq_zero fun k _ => hF _ (by simp only [Fin.val_succ]; omega)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, h, add_zero, ← add_assoc]
  rfl

lemma gr_exX_small {n : ℕ} {i j : Fin (n + 3)} (hi : (i : ℕ) < 3) (hj : (j : ℕ) < 3) :
    gr (exX n) i j = if (i : ℕ) = j then 2 else 1 := by
  have h0 : ∀ k : Fin (n + 3), 3 ≤ (k : ℕ) → exX n i k * exX n j k = 0 := by
    intro k hk
    have hik : (i : ℕ) ≠ k := by omega
    rw [exX, exN_big (Or.inr hk), if_neg hik, zero_mul]
  exact (sum_three (fun k => exX n i k * exX n j k) h0).trans (exN_gram hi hj)

lemma gr_exX_big {n : ℕ} {i j : Fin (n + 3)} (h : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) :
    gr (exX n) i j = if (i : ℕ) = j then 1 else 0 := by
  have key : ∀ i j : Fin (n + 3), 3 ≤ (i : ℕ) →
      ∑ k, exX n i k * exX n j k = if (i : ℕ) = j then 1 else 0 := by
    intro i j hi
    rw [Finset.sum_eq_single i]
    · rw [exX, exX, exN_big (Or.inl hi), exN_big (Or.inr hi), if_pos rfl, one_mul]
      exact if_congr eq_comm rfl rfl
    · intro k _ hk
      have hik : (i : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      rw [exX, exN_big (Or.inl hi), if_neg hik, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  simp only [gr, Matrix.of_apply]
  rcases h with h | h
  · exact key i j h
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) ((key j i h).trans ?_)
    exact if_congr eq_comm rfl rfl

/-- The pencil of the example. -/
noncomputable def exP (n : ℕ) (z : ℂ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ :=
  pen (m := n + 2) (toC (gr (exX n))) z

lemma exP_apply {n : ℕ} (z : ℂ) (i j : Fin (n + 3)) :
    exP n z i j = (if (j : ℕ) ≤ i then z else 1) * ((gr (exX n) i j : ℝ) : ℂ) := by
  have h : exP n z i j = if j ≤ i then z * ((gr (exX n) i j : ℝ) : ℂ)
      else ((gr (exX n) i j : ℝ) : ℂ) := rfl
  rw [h]
  by_cases hij : j ≤ i
  · rw [if_pos hij, if_pos (Fin.le_def.1 hij)]
  · have hij' : ¬ (j : ℕ) ≤ i := fun h => hij (Fin.le_def.2 h)
    rw [if_neg hij, if_neg hij', one_mul]

lemma exP_small {n : ℕ} (z : ℂ) {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    exP n z ⟨a, by omega⟩ ⟨b, by omega⟩ =
      (if b ≤ a then z else 1) * (if a = b then 2 else 1) := by
  rw [exP_apply, gr_exX_small (i := ⟨a, by omega⟩) (j := ⟨b, by omega⟩) ha hb]
  change (if b ≤ a then z else 1) * (((if a = b then 2 else 1 : ℝ)) : ℂ) = _
  by_cases h : a = b
  · rw [if_pos h, if_pos h, Complex.ofReal_ofNat]
  · rw [if_neg h, if_neg h, Complex.ofReal_one]

lemma exP_big {n : ℕ} (z : ℂ) {i j : Fin (n + 3)} (h : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) :
    exP n z i j = if i = j then z else 0 := by
  rw [exP_apply, gr_exX_big h]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [if_neg hij, if_neg hij', Complex.ofReal_zero, mul_zero]

/-- The first three rows. -/
noncomputable def rowF (z A B C : ℂ) (a : ℕ) : ℂ :=
  (if 0 ≤ a then z else 1) * (if a = 0 then 2 else 1) * A +
  (if 1 ≤ a then z else 1) * (if a = 1 then 2 else 1) * B +
  (if 2 ≤ a then z else 1) * (if a = 2 then 2 else 1) * C

lemma rowF_zero (z A B C : ℂ) : rowF z A B C 0 = 2 * z * A + B + C := by
  have h : rowF z A B C 0 = z * 2 * A + 1 * 1 * B + 1 * 1 * C := by simp [rowF]
  rw [h]; ring

lemma rowF_one (z A B C : ℂ) : rowF z A B C 1 = z * A + 2 * z * B + C := by
  have h : rowF z A B C 1 = z * 1 * A + z * 2 * B + 1 * 1 * C := by simp [rowF]
  rw [h]; ring

lemma rowF_two (z A B C : ℂ) : rowF z A B C 2 = z * A + z * B + 2 * z * C := by
  have h : rowF z A B C 2 = z * 1 * A + z * 1 * B + z * 2 * C := by simp [rowF]
  rw [h]; ring

lemma exP_row {n : ℕ} (z : ℂ) (y : Fin (n + 3) → ℂ) {a : ℕ} (ha : a < 3) :
    (exP n z *ᵥ y) ⟨a, by omega⟩ =
      rowF z (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) (y ⟨2, by omega⟩) a := by
  have h0 : ∀ k : Fin (n + 3), 3 ≤ (k : ℕ) → exP n z ⟨a, by omega⟩ k * y k = 0 := by
    intro k hk
    have hak : (⟨a, by omega⟩ : Fin (n + 3)) ≠ k := by
      intro h
      have h1 : a = (k : ℕ) := congrArg Fin.val h
      omega
    rw [exP_big z (Or.inr hk), if_neg hak, zero_mul]
  refine (sum_three (fun k => exP n z ⟨a, by omega⟩ k * y k) h0).trans ?_
  change exP n z ⟨a, _⟩ ⟨0, _⟩ * _ + exP n z ⟨a, _⟩ ⟨1, _⟩ * _ + exP n z ⟨a, _⟩ ⟨2, _⟩ * _ = _
  rw [exP_small z ha (by norm_num : 0 < 3), exP_small z ha (by norm_num : 1 < 3),
    exP_small z ha (by norm_num : 2 < 3), rowF]

/-- Solving the three equations. -/
lemma solve_rows {z a b c : ℂ} (hz : z ≠ 0) (hq : 8 * z ^ 2 - 5 * z + 1 ≠ 0)
    (r0 : 2 * z * a + b + c = 0) (r1 : z * a + 2 * z * b + c = 0)
    (r2 : z * a + z * b + 2 * z * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have s' : z * (a + b + 2 * c) = 0 := by linear_combination r2
  have s : a + b + 2 * c = 0 := (mul_eq_zero.1 s').resolve_left hz
  have hb : b = (1 - 4 * z) * a := by linear_combination 2 * r0 - s
  have ha' : (8 * z ^ 2 - 5 * z + 1) * a = 0 := by
    linear_combination (-1 : ℂ) * r1 + (1 / 2 : ℂ) * s + (2 * z - 1 / 2) * hb
  have ha : a = 0 := (mul_eq_zero.1 ha').resolve_left hq
  have hb0 : b = 0 := by rw [hb, ha, mul_zero]
  refine ⟨ha, hb0, ?_⟩
  linear_combination (1 / 2 : ℂ) * s - (1 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hb0

lemma exP_row_big {n : ℕ} (z : ℂ) (y : Fin (n + 3) → ℂ) {i : Fin (n + 3)} (hi : 3 ≤ (i : ℕ)) :
    (exP n z *ᵥ y) i = z * y i := by
  have h : (exP n z *ᵥ y) i = ∑ k, exP n z i k * y k := rfl
  rw [h, Finset.sum_eq_single i]
  · rw [exP_big z (Or.inl hi), if_pos rfl]
  · intro k _ hk
    rw [exP_big z (Or.inl hi), if_neg hk.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The nonzero roots of the pencil are the roots of `8z² - 5z + 1`. -/
lemma exP_singular_iff {n : ℕ} {z : ℂ} (hz : z ≠ 0) :
    (∃ y, y ≠ 0 ∧ exP n z *ᵥ y = 0) ↔ 8 * z ^ 2 - 5 * z + 1 = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    by_contra hq
    have r0 := (exP_row z y (a := 0) (by norm_num)).symm.trans (congrFun h _)
    have r1 := (exP_row z y (a := 1) (by norm_num)).symm.trans (congrFun h _)
    have r2 := (exP_row z y (a := 2) (by norm_num)).symm.trans (congrFun h _)
    rw [rowF_zero, Pi.zero_apply] at r0
    rw [rowF_one, Pi.zero_apply] at r1
    rw [rowF_two, Pi.zero_apply] at r2
    obtain ⟨ha0, hb0, hc0⟩ := solve_rows hz hq r0 r1 r2
    refine hy (funext fun i => ?_)
    rcases lt_or_ge (i : ℕ) 3 with hi | hi
    · obtain ⟨i, hi'⟩ := i
      change i < 3 at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ha0
      · exact hb0
      · exact hc0
    · have h1 := (exP_row_big z y hi).symm.trans (congrFun h i)
      exact (mul_eq_zero.1 h1).resolve_left hz
  · intro hq
    let w : Fin (n + 3) → ℂ := fun i =>
      if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 1 - 4 * z else if (i : ℕ) = 2 then 2 * z - 1
      else 0
    have w0 : w ⟨0, by omega⟩ = 1 := rfl
    have w1 : w ⟨1, by omega⟩ = 1 - 4 * z := rfl
    have w2 : w ⟨2, by omega⟩ = 2 * z - 1 := rfl
    refine ⟨w, fun h => one_ne_zero (w0.symm.trans (congrFun h _)), funext fun i => ?_⟩
    rcases lt_or_ge (i : ℕ) 3 with hi | hi
    · obtain ⟨i, hi'⟩ := i
      change i < 3 at hi
      rw [exP_row z w hi, w0, w1, w2, Pi.zero_apply]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [rowF_zero]; ring
      · rw [rowF_one]; linear_combination (-1 : ℂ) * hq
      · rw [rowF_two]; ring
    · rw [exP_row_big z w hi, Pi.zero_apply]
      have : w i = 0 := by
        have i0 : (i : ℕ) ≠ 0 := by omega
        have i1 : (i : ℕ) ≠ 1 := by omega
        have i2 : (i : ℕ) ≠ 2 := by omega
        simp only [w, i0, i1, i2, if_false]
      rw [this, mul_zero]

/-- A configuration whose nonzero eigenvalues are exactly the roots of `8z² - 5z + 1`. -/
theorem exists_example (n : ℕ) : ∃ v : Fin (n + 3) → UnitSphere (n + 3),
    ∀ z : ℂ, z ≠ 0 → ((cpoly v).IsRoot z ↔ 8 * z ^ 2 - 5 * z + 1 = 0) := by
  have : Nontrivial (E (n + 3)) := inferInstance
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (n + 3)))).mpr zero_le_one
  let e : UnitSphere (n + 3) := ⟨e₀, he₀⟩
  let x : Cols (n + 3) := fun i => WithLp.toLp 2 (exX n i)
  have hx : ∀ j, x j ≠ 0 := by
    intro j hj
    have h0 : ∀ k, exX n j k = 0 := fun k => congrFun (congrArg (WithLp.ofLp) hj) k
    have h1 : gr (exX n) j j = 0 := by
      simp only [gr, Matrix.of_apply, h0, mul_zero, Finset.sum_const_zero]
    rcases lt_or_ge (j : ℕ) 3 with hj3 | hj3
    · rw [gr_exX_small hj3 hj3, if_pos rfl] at h1
      exact two_ne_zero h1
    · rw [gr_exX_big (Or.inl hj3), if_pos rfl] at h1
      exact one_ne_zero h1
  refine ⟨fun j => dir e (x j), fun z hz => ?_⟩
  have h2 := isRoot_iff_redDet (m := n + 2) e hx z
  rw [← det_pen] at h2
  exact h2.trans (Matrix.exists_mulVec_eq_zero_iff.symm.trans (exP_singular_iff hz))

/-! ## Near the example -/

lemma pow_card_le_norm_prod {c : ℝ} (hc : 0 ≤ c) (z : ℂ) (m : Multiset ℂ)
    (h : ∀ y ∈ m, c ≤ ‖z - y‖) : c ^ Multiset.card m ≤ ‖(m.map fun y => z - y).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a m))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (pow_nonneg hc _) (norm_nonneg _)

/-- If the characteristic polynomial is small at `z`, some eigenvalue is close to `z`. -/
lemma exists_root_near {d : ℕ} {v : Fin d → UnitSphere d} {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖(cpoly v).eval z‖ < c ^ d) : ∃ y, (cpoly v).IsRoot y ∧ ‖z - y‖ < c := by
  by_contra hcon
  push Not at hcon
  have hs := IsAlgClosed.splits (cpoly v)
  have hm : (cpoly v).Monic := (Matrix.charpoly_monic (matA v)).map _
  have h1 := pow_card_le_norm_prod hc z (cpoly v).roots fun y hy =>
    hcon y ((mem_roots (cpoly_ne_zero v)).1 hy)
  rw [← hs.natDegree_eq_card_roots, natDegree_cpoly, ← hs.eval_eq_prod_roots_of_monic hm z] at h1
  exact absurd h (not_lt.2 h1)

/-- If `v₀` has a nonzero eigenvalue but no nonzero real one, then near `v₀` no real eigenvalue
dominates. -/
theorem eventually_no_real {d : ℕ} {v₀ : Fin d → UnitSphere d} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hroot : (cpoly v₀).IsRoot z₀) (hreal : ∀ y : ℝ, y ≠ 0 → ¬ (cpoly v₀).IsRoot (y : ℂ)) :
    ∀ᶠ v in 𝓝 v₀, v ∉ GoodSet d ∧ v ∉ NegSet d := by
  set c : ℝ := ‖z₀‖ / 2 with hc
  have hc0 : 0 < c := half_pos (norm_pos_iff.2 hz₀)
  have hcont := continuous_eval_cpoly d
  let K : Set ℝ := Icc (-1) 1 ∩ {y | c ≤ |y|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ K, (cpoly v).eval (y : ℂ) ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h : c ≤ |(0 : ℝ)| := hy.2
      rw [abs_zero] at h
      linarith
    have h2 : Continuous fun q : (Fin d → UnitSphere d) × ℝ => (cpoly q.1).eval (q.2 : ℂ) :=
      hcont.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))
    exact (isOpen_ne_fun h2 continuous_const).mem_nhds (hreal y hy0)
  have h2 : ∀ᶠ v in 𝓝 v₀, ‖(cpoly v).eval z₀‖ < c ^ d := by
    have h3 : Continuous fun v : Fin d → UnitSphere d => ‖(cpoly v).eval z₀‖ :=
      (hcont.comp (continuous_id.prodMk continuous_const)).norm
    refine h3.continuousAt.eventually (gt_mem_nhds ?_)
    have h4 : (cpoly v₀).eval z₀ = 0 := hroot
    change ‖(cpoly v₀).eval z₀‖ < c ^ d
    rw [h4, norm_zero]
    exact pow_pos hc0 d
  filter_upwards [h1, h2] with v hv1 hv2
  obtain ⟨y, hy, hyz⟩ := exists_root_near hc0.le hv2
  have hyc : c < ‖y‖ := by
    have h3 := norm_sub_norm_le z₀ y
    have h4 : ‖z₀‖ = 2 * c := by rw [hc]; ring
    linarith
  -- a dominant real eigenvalue `t` would lie in `K`
  have key : ∀ t : ℝ, |t| < 1 → (cpoly v).IsRoot (t : ℂ) →
      (∀ z, (cpoly v).IsRoot z → z ≠ (t : ℂ) → ‖z‖ < |t|) → False := by
    intro t ht1 ht hdom
    have h3 : c < |t| := by
      by_cases hyt : y = (t : ℂ)
      · rwa [hyt, Complex.norm_real, Real.norm_eq_abs] at hyc
      · exact hyc.trans (hdom y hy hyt)
    exact hv1 t ⟨abs_le.1 ht1.le, h3.le⟩ ht
  constructor
  · rintro ⟨r, hr0, hr1, hmult, hdom⟩
    refine key r (by rwa [abs_of_pos hr0]) (isRoot_of_mult hmult) fun z hz hne => ?_
    rw [abs_of_pos hr0]
    exact hdom z hz hne
  · rintro ⟨r, hr0, hr1, hmult, hdom⟩
    refine key (-r) (by rwa [abs_neg, abs_of_pos hr0]) (isRoot_of_mult hmult) fun z hz hne => ?_
    rw [abs_neg, abs_of_pos hr0]
    exact hdom z hz hne

/-! ## Conclusion -/

/-- The registry's law charges every nonempty open set. -/
instance law_isOpenPosMeasure (d : ℕ) : (law d).IsOpenPosMeasure := by
  have h : (uniformSphere d).IsOpenPosMeasure := by
    unfold uniformSphere
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have hf : IsFiniteMeasure (uniformSphere d) := by
    refine ⟨?_⟩
    unfold uniformSphere
    rw [Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top
  unfold law
  exact Measure.pi.isOpenPosMeasure _

/-- **E6.** `P(N_d) > 0` for every `d ≥ 3`. -/
theorem law_nonreal_pos {d : ℕ} (hd : 3 ≤ d) : 0 < law d (NonrealSet d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  obtain ⟨v₀, hv₀⟩ := exists_example n
  set z₀ : ℂ := (5 + (√7 : ℝ) * Complex.I) / 16 with hz₀
  have hs : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hq : 8 * z₀ ^ 2 - 5 * z₀ + 1 = 0 := by
    rw [hz₀]
    linear_combination (1 / 32 : ℂ) * ((√7 : ℝ) : ℂ) ^ 2 * Complex.I_sq - (1 / 32 : ℂ) * hs
  have hz0 : z₀ ≠ 0 := by
    intro h
    rw [h] at hq
    norm_num at hq
  have hreal : ∀ y : ℝ, y ≠ 0 → ¬ (cpoly v₀).IsRoot (y : ℂ) := by
    intro y hy hroot
    have h1 := (hv₀ _ (Complex.ofReal_ne_zero.2 hy)).1 hroot
    have h2 : 8 * y ^ 2 - 5 * y + 1 = 0 := by exact_mod_cast h1
    nlinarith [sq_nonneg (16 * y - 5)]
  obtain ⟨U, hU, hUo, hvU⟩ :=
    eventually_nhds_iff.1 (eventually_no_real hz0 ((hv₀ _ hz0).2 hq) hreal)
  have h : ∀ᵐ v ∂law (n + 3), v ∈ U → v ∈ NonrealSet (n + 3) := by
    filter_upwards [ae_mem_cover (d := n + 3) (by omega)] with v hv hvU'
    rcases hv with (hg | hn) | hneg
    · exact absurd hg (hU v hvU').1
    · exact hn
    · exact absurd hneg (hU v hvU').2
  exact (hUo.measure_pos (law (n + 3)) ⟨v₀, hvU⟩).trans_le (measure_mono_ae h)

/-- **E6**, in the form the Corollary uses. -/
theorem law_nonreal_toReal_pos {d : ℕ} (hd : 3 ≤ d) : 0 < (law d (NonrealSet d)).toReal :=
  ENNReal.toReal_pos (law_nonreal_pos hd).ne' (measure_ne_top _ _)

end B301Angle

#print axioms B301Angle.exists_example
#print axioms B301Angle.eventually_no_real
#print axioms B301Angle.law_nonreal_pos
#print axioms B301Angle.law_nonreal_toReal_pos
