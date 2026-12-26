/- Explicit exponential tail for the largest eigenvalue of the B301 Gaussian matrix, by a sphere net -/
import B301.ProbLaw
import Mathlib

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301

/-- The adjoint `y ↦ (⟪x j, y⟫)ⱼ` of the column matrix. -/
noncomputable def adj {d : ℕ} (x : Cols d) : E d →L[ℝ] E d :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] E d).comp
    (ContinuousLinearMap.pi fun j => innerSL ℝ (x j))

theorem adj_apply {d : ℕ} (x : Cols d) (y : E d) :
    adj x y = WithLp.toLp 2 (fun j => ⟪x j, y⟫) := rfl

/-- For a fixed unit vector the adjoint is a standard Gaussian vector. -/
theorem map_adj {d : ℕ} {y : E d} (hy : ‖y‖ = 1) :
    (gaussCols d).map (fun x => adj x y) = stdGaussian (E d) := by
  have h1 : (stdGaussian (E d)).map (innerSL ℝ y) = γ := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hy]
    norm_num
  have hm : Measurable fun (x : Cols d) (j : Fin d) => innerSL ℝ y (x j) := by fun_prop
  have h2 : (gaussCols d).map (fun x j => innerSL ℝ y (x j)) = Measure.pi fun _ : Fin d => γ := by
    have : ∀ _ : Fin d, SigmaFinite ((stdGaussian (E d)).map (innerSL ℝ y)) := fun _ => by
      rw [h1]; infer_instance
    unfold gaussCols
    rw [Measure.pi_map_pi fun _ => (innerSL ℝ y).measurable.aemeasurable]
    simp only [h1]
  have h3 : (fun x : Cols d => adj x y)
      = WithLp.toLp 2 ∘ fun x j => innerSL ℝ y (x j) := by
    funext x
    simp only [adj_apply, Function.comp_def, innerSL_apply_apply, real_inner_comm]
  rw [h3, ← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hm, h2,
    ← pl_stdGaussian_eq_map]

/-- A `1/2`-net of the unit sphere with at most `5 ^ d` points. -/
theorem exists_net (d : ℕ) : ∃ C : Finset (E d), (∀ c ∈ C, ‖c‖ = 1) ∧ C.card ≤ 5 ^ d ∧
    ∀ u : E d, ‖u‖ = 1 → ∃ c ∈ C, ‖u - c‖ ≤ 1 / 2 := by
  classical
  let P : ℕ → Prop := fun n => ∃ C : Finset (E d), C.card = n ∧ (∀ c ∈ C, ‖c‖ = 1) ∧
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 1 / 2 ≤ ‖a - b‖
  have hbound : ∀ n, P n → n ≤ 5 ^ d := by
    rintro n ⟨C, rfl, h1, h2⟩
    have hinj : Function.Injective fun c : E d => (2 : ℝ) • c :=
      smul_right_injective (E d) two_ne_zero
    have h := Besicovitch.card_le_of_separated (C.image fun c : E d => (2 : ℝ) • c)
      (by
        simp only [Finset.forall_mem_image]
        intro c hc
        rw [norm_smul, h1 c hc]
        norm_num)
      (by
        simp only [Finset.forall_mem_image]
        intro a ha b hb hab
        have := h2 a ha b hb fun h => hab (by rw [h])
        rw [← smul_sub, norm_smul, Real.norm_two]
        linarith)
    rwa [Finset.card_image_of_injective _ hinj, finrank_euclideanSpace_fin] at h
  have h0 : P 0 := ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨C, hcard, h1, h2⟩ : P (Nat.findGreatest P (5 ^ d)) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨C, h1, hcard ▸ Nat.findGreatest_le _, fun u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  have huC : u ∉ C := fun h => by
    have := hcon u h
    norm_num at this
  have hP : P (Nat.findGreatest P (5 ^ d) + 1) := by
    refine ⟨insert u C, by rw [Finset.card_insert_of_notMem huC, hcard], ?_, ?_⟩
    · simpa [hu] using h1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
      · exact absurd rfl hab
      · exact (hcon b hbC).le
      · rw [norm_sub_rev]; exact (hcon a haC).le
      · exact h2 a haC b hbC hab
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ hP) hP

/-- Deterministic step: a bound on the adjoint over the net bounds `lamMax`. -/
theorem lamMax_le_of_net {d : ℕ} (hd : 0 < d) (x : Cols d) {C : Finset (E d)}
    (hC : ∀ u : E d, ‖u‖ = 1 → ∃ c ∈ C, ‖u - c‖ ≤ 1 / 2) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ c ∈ C, ‖adj x c‖ ^ 2 ≤ s / 4) : lamMax x ≤ s := by
  have hr : 0 ≤ √s := Real.sqrt_nonneg s
  have hop : ‖adj x‖ ≤ √s / 2 + ‖adj x‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
    obtain ⟨c, hc, huc⟩ := hC u hu
    have h1 : ‖adj x c‖ ≤ √s / 2 := by
      have h4 : √s ^ 2 = s := Real.sq_sqrt hs
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [h c hc])
    have h2 : ‖adj x (u - c)‖ ≤ ‖adj x‖ / 2 :=
      ((adj x).le_opNorm (u - c)).trans
        ((mul_le_mul_of_nonneg_left huc (norm_nonneg _)).trans_eq (by ring))
    calc ‖adj x u‖ = ‖adj x c + adj x (u - c)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖adj x c‖ + ‖adj x (u - c)‖ := norm_add_le _ _
      _ ≤ √s / 2 + ‖adj x‖ / 2 := add_le_add h1 h2
  have hM : ‖adj x‖ ≤ √s := by linarith
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine csSup_le ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨b, hb, rfl⟩
  have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  change ‖∑ j, b j • x j‖ ^ 2 ≤ s
  set v := ∑ j, b j • x j with hv
  have hinner : ‖v‖ ^ 2 = ⟪b, adj x v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hv]
    rw [sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, adj_apply]
    simp [mul_comm]
  have hle : ‖v‖ ^ 2 ≤ √s * ‖v‖ := by
    rw [hinner]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hb1, one_mul]
    exact ((adj x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hvs : ‖v‖ ≤ √s := by
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]; exact hr
    · exact le_of_mul_le_mul_right (by rwa [sq] at hle) h0
  calc ‖v‖ ^ 2 ≤ √s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvs 2
    _ = s := Real.sq_sqrt hs

/-- Tail at every level `t ≥ 0`. -/
theorem lamMax_tail {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    gaussCols d {x | t * d < lamMax x}
      ≤ ENNReal.ofReal (Real.exp (d * (Real.log 5 + 3 / 8 - t / 16))) := by
  obtain ⟨C, hC1, hCcard, hCnet⟩ := exists_net d
  have hsub : {x : Cols d | t * d < lamMax x}
      ⊆ ⋃ c ∈ C, (fun x => adj x c) ⁻¹' {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    refine not_le.mpr hx (lamMax_le_of_net hd x hCnet (by positivity) fun c hc => ?_)
    linarith [hcon c hc]
  have hone : ∀ c ∈ C, gaussCols d
        ((fun x => adj x c) ⁻¹' {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2})
      ≤ ENNReal.ofReal (Real.exp (d * (3 / 8) - t * d / 16)) := by
    intro c hc
    have hm : Measurable fun x : Cols d => adj x c := by
      simp only [adj_apply]
      fun_prop
    have hS : MeasurableSet {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← Measure.map_apply hm hS, map_adj (hC1 c hc)]
    have h := pl_chernoff d (t := 1 / 4) (by norm_num) (t * d / 16)
    have he : (d : ℝ) * (1 / 4 + 2 * (1 / 4) ^ 2) = d * (3 / 8) := by ring
    rwa [he] at h
  have h5 : ((5 ^ d : ℕ) : ℝ) = Real.exp (d * Real.log 5) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  calc gaussCols d {x | t * d < lamMax x}
      ≤ ∑ c ∈ C, gaussCols d
          ((fun x => adj x c) ⁻¹' {z : E d | t * d / 16 ≤ 1 / 4 * ‖z‖ ^ 2}) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ C.card • ENNReal.ofReal (Real.exp (d * (3 / 8) - t * d / 16)) :=
        Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ ((5 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (d * (3 / 8) - t * d / 16)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul' (Nat.cast_le.mpr hCcard) le_rfl
    _ = ENNReal.ofReal (Real.exp (d * (Real.log 5 + 3 / 8 - t / 16))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h5,
          ← Real.exp_add]
        congr 2
        ring

theorem log_five_le : Real.log 5 ≤ 13 / 8 := by
  have h1 : (5 : ℝ) ^ 8 ≤ Real.exp 13 := by
    have h2 : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 13
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    linarith
  have h3 := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow, Real.log_exp] at h3
  push_cast at h3
  linarith

/-- **Lemma 1.** The largest eigenvalue of `W = XᵀX / d` exceeds `36` with probability at most
`exp (-d / 4)`. -/
theorem lamMax_tail_36 {d : ℕ} (hd : 1 ≤ d) :
    gaussCols d {x | 36 < lamMax x / d} ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) / 4)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hset : {x : Cols d | 36 < lamMax x / d} = {x | 36 * d < lamMax x} := by
    ext x
    exact lt_div_iff₀ hd'
  rw [hset]
  refine (lamMax_tail hd (by norm_num)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h : Real.log 5 + 3 / 8 - 36 / 16 ≤ -(1 / 4) := by linarith [log_five_le]
  exact (mul_le_mul_of_nonneg_left h hd'.le).trans_eq (by ring)

/-- Drop-in replacement for `B301.norm_tight`. -/
theorem norm_tight_net : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ d ≥ 1,
    gaussCols d {x | K * d < (lamMax x / d) ^ 3} ≤ ENNReal.ofReal ε := by
  intro ε hε
  set L := max 0 (-Real.log ε) with hL
  have hL0 : 0 ≤ L := le_max_left _ _
  set t := 16 * (2 + L) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨t ^ 3, by positivity, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < d := by linarith
  have hsub : {x : Cols d | t ^ 3 * d < (lamMax x / d) ^ 3} ⊆ {x | t * d < lamMax x} := by
    intro x hx
    have h1 : t ^ 3 < (lamMax x / d) ^ 3 :=
      (le_mul_of_one_le_right (by positivity) hd1).trans_lt hx
    exact (lt_div_iff₀ hd').mp ((Odd.pow_lt_pow (by decide : Odd 3)).mp h1)
  refine (measure_mono hsub).trans ((lamMax_tail hd ht0.le).trans (ENNReal.ofReal_le_ofReal ?_))
  have h : Real.log 5 + 3 / 8 - t / 16 ≤ -L := by rw [ht]; linarith [log_five_le]
  have h2 : (d : ℝ) * (Real.log 5 + 3 / 8 - t / 16) ≤ Real.log ε := by
    have h3 : (d : ℝ) * (Real.log 5 + 3 / 8 - t / 16) ≤ d * -L :=
      mul_le_mul_of_nonneg_left h hd'.le
    have h4 : L ≤ d * L := le_mul_of_one_le_left hL0 hd1
    have h5 : -Real.log ε ≤ L := le_max_right _ _
    linarith
  exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hε)

end B301Rate
