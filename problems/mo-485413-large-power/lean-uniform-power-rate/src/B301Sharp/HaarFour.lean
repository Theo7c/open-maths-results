/- PORT to Lean 4.34.1 of `B301Sharp/HaarFour.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge C3, part 2: two facts about a uniform orthogonal matrix `O` (rows `q_k`).
`haar_quad` (Lemma A of C3-PAPER-20261226.md): fourth moment of `q_kᵀ Φ q_k` when `Φ` depends only
on other rows. `swap_four` (Lemma B): fourth moment of a centred linear combination of exchangeable
variables, by swapping two rows. -/
import B301Sharp.ChaosFour

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### Continuity and integrability on the orthogonal group -/

lemma continuous_entry (i j : Fin d) :
    Continuous fun O : OGrp d => (O : Matrix (Fin d) (Fin d) ℝ) i j :=
  continuous_subtype_val.matrix_elem i j

lemma int_cont {f : OGrp d → ℝ} (hf : Continuous f) : Integrable f (haarO d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma ogrp_right (O : OGrp d) :
    (O : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
  mul_eq_one_comm.1 (ogrp_left O)

lemma ogrp_mk {M : Matrix (Fin d) (Fin d) ℝ} (h : M * Mᵀ = 1) :
    M ∈ Matrix.unitaryGroup (Fin d) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-! ### A reflection with a prescribed row -/

lemma exists_row (J : Finset (Fin d)) {k : Fin d} (hk : k ∉ J) (g : Fin d → ℝ)
    (hg : ∀ l ∈ J, g l = 0) :
    ∃ V : OGrp d, (∀ l, √(∑ l, g l ^ 2) * (V : Matrix (Fin d) (Fin d) ℝ) k l = g l) ∧
      ∀ i ∈ J, ∀ l, (V : Matrix (Fin d) (Fin d) ℝ) i l = if i = l then 1 else 0 := by
  have hG : 0 ≤ ∑ l, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set r := √(∑ l, g l ^ 2) with hr
  have hr2 : r ^ 2 = ∑ l, g l ^ 2 := Real.sq_sqrt hG
  let v : Fin d → ℝ := fun l => g l - if l = k then r else 0
  have hvk : v k = g k - r := by simp [v]
  have hvJ : ∀ i ∈ J, v i = 0 := by
    intro i hi
    have h1 : i ≠ k := fun h => hk (h ▸ hi)
    simp [v, h1, hg i hi]
  set s := ∑ l, v l ^ 2 with hs
  have hs2 : s = -2 * r * v k := by
    have h1 : ∀ l, v l ^ 2 = g l ^ 2 + if l = k then r ^ 2 - 2 * r * g k else 0 := by
      intro l
      by_cases h : l = k
      · rw [h, hvk, if_pos rfl]
        ring
      · simp [v, h]
    rw [hs, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, ← hr2,
      Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), hvk]
    ring
  by_cases h0 : s = 0
  · have hv : ∀ l, v l = 0 := by
      intro l
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (v l))).1 h0 l
        (Finset.mem_univ l)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    refine ⟨1, fun l => ?_, fun i _ l => ?_⟩
    · have h1 := hv l
      change g l - (if l = k then r else 0) = 0 at h1
      change r * (1 : Matrix (Fin d) (Fin d) ℝ) k l = g l
      rw [Matrix.one_apply]
      by_cases h : l = k
      · rw [if_pos h] at h1
        rw [if_pos h.symm]
        linarith
      · rw [if_neg h] at h1
        rw [if_neg (Ne.symm h)]
        linarith
    · change (1 : Matrix (Fin d) (Fin d) ℝ) i l = _
      exact Matrix.one_apply
  · let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i l => (if i = l then 1 else 0) - 2 / s * (v i * v l)
    have hM : ∀ i l, M i l = (if i = l then 1 else 0) - 2 / s * (v i * v l) := fun _ _ => rfl
    have hMM : M * Mᵀ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 : ∀ l, M i l * Mᵀ l j = ((if i = l then (if j = l then 1 else 0) else 0) -
          (if i = l then 2 / s * (v j * v l) else 0) -
          (if j = l then 2 / s * (v i * v l) else 0)) +
          (2 / s) ^ 2 * (v i * v j) * v l ^ 2 := by
        intro l
        rw [Matrix.transpose_apply, hM, hM]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← hs, Finset.sum_ite_eq, Finset.sum_ite_eq,
        Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      have h2 : (2 / s) ^ 2 * (v i * v j) * s = 2 / s * (v j * v i) + 2 / s * (v i * v j) := by
        have h3 : (2 / s) ^ 2 * (v i * v j) * s = 2 / s * (v i * v j) * (2 / s * s) := by ring
        rw [h3, div_mul_cancel₀ _ h0]
        ring
      rw [h2]
      by_cases h : i = j
      · rw [if_pos h, if_pos h.symm]
        ring
      · rw [if_neg h, if_neg (Ne.symm h)]
        ring
    refine ⟨⟨M, ogrp_mk hMM⟩, fun l => ?_, fun i hi l => ?_⟩
    · change r * M k l = g l
      rw [hM]
      have h3 : r * (2 / s * (v k * v l)) = -v l := by
        have h4 : r * (2 / s * (v k * v l)) = -((-2 * r * v k) / s * v l) := by ring
        rw [h4, ← hs2, div_self h0, one_mul]
      rw [mul_sub, h3]
      change r * (if k = l then 1 else 0) - -(g l - if l = k then r else 0) = g l
      by_cases h : l = k
      · rw [if_pos h, if_pos h.symm]
        ring
      · rw [if_neg h, if_neg (Ne.symm h)]
        ring
    · change M i l = _
      rw [hM, hvJ i hi]
      ring

/-! ### Lemma A -/

/-- The average of the fourth power of a sum of `n` squares is at least `n^4`. -/
lemma gauss_norm_four (I : Finset (Fin d)) :
    ENNReal.ofReal ((I.card : ℝ) ^ 4) ≤
      ∫⁻ g : Fin d → ℝ, ENNReal.ofReal ((∑ l ∈ I, g l ^ 2) ^ 4) ∂gaussN d := by
  set n : ℝ := (I.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hi : ∀ l : Fin d, Integrable (fun g : Fin d → ℝ => g l ^ 2) (gaussN d) := fun l =>
    integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun z : ℝ => z ^ 2)
      (integrable_g01_pow 2)
  have hv : ∀ l : Fin d, ∫ g : Fin d → ℝ, g l ^ 2 ∂gaussN d = 1 := fun l =>
    (integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun z : ℝ => z ^ 2)
      (integrable_g01_pow 2).aestronglyMeasurable).trans g01_two
  have hI : Integrable (fun g : Fin d → ℝ => 4 * n ^ 3 * ∑ l ∈ I, g l ^ 2) (gaussN d) :=
    (integrable_finsetSum I fun l _ => hi l).const_mul _
  have h1 : ∫ g : Fin d → ℝ, 4 * n ^ 3 * ∑ l ∈ I, g l ^ 2 ∂gaussN d = 4 * n ^ 4 := by
    rw [integral_const_mul, integral_finsetSum I fun l _ => hi l,
      Finset.sum_congr rfl fun l _ => hv l, Finset.sum_const, nsmul_eq_mul, mul_one, ← hn]
    ring
  have h2 : ENNReal.ofReal (4 * n ^ 4) ≤
      ∫⁻ g : Fin d → ℝ, (ENNReal.ofReal ((∑ l ∈ I, g l ^ 2) ^ 4) + ENNReal.ofReal (3 * n ^ 4))
        ∂gaussN d := by
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun g => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    refine lintegral_mono fun g => ?_
    have h3 : 0 ≤ ∑ l ∈ I, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := ∑ l ∈ I, g l ^ 2
    have h4 : x ^ 4 + 3 * n ^ 4 - 4 * n ^ 3 * x = (x - n) ^ 2 * ((x + n) ^ 2 + 2 * n ^ 2) := by
      ring
    have h5 : 0 ≤ (x - n) ^ 2 * ((x + n) ^ 2 + 2 * n ^ 2) := by positivity
    linarith
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h2
  have h6 : ENNReal.ofReal (4 * n ^ 4) =
      ENNReal.ofReal (n ^ 4) + ENNReal.ofReal (3 * n ^ 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h6] at h2
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h2

/-- An entry of `V N Vᵀ`. -/
lemma conj_diag (V N : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    (V * N * Vᵀ) k k = ∑ l, ∑ m, V k l * N l m * V k m := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Lemma A.** `Φ` is symmetric, depends only on the rows in `J`, `∑ Φ² ≤ 1`, and the trace of
`O Φ Oᵀ` over the other rows is at most `t`. For `k ∉ J`, the fourth moment of `(O Φ Oᵀ)_kk` is
at most `8 (60 + t⁴) / n⁴` with `n` the number of rows outside `J`. -/
theorem haar_quad (J : Finset (Fin d)) {k : Fin d} (hk : k ∉ J)
    {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ} (hc : ∀ a b, Continuous fun O => Φ O a b)
    (hs : ∀ O, (Φ O)ᵀ = Φ O)
    (hJ : ∀ O O' : OGrp d, (∀ i ∈ J, ∀ a, (O : Matrix (Fin d) (Fin d) ℝ) i a =
      (O' : Matrix (Fin d) (Fin d) ℝ) i a) → Φ O = Φ O')
    (hF : ∀ O, ∑ a, ∑ b, Φ O a b ^ 2 ≤ 1) {t : ℝ}
    (ht : ∀ O : OGrp d, |∑ l ∈ Jᶜ, ((O : Matrix (Fin d) (Fin d) ℝ) * Φ O *
      (O : Matrix (Fin d) (Fin d) ℝ)ᵀ) l l| ≤ t) :
    (Jᶜ.card : ℝ) ^ 4 * ∫ O, (((O : Matrix (Fin d) (Fin d) ℝ) * Φ O *
      (O : Matrix (Fin d) (Fin d) ℝ)ᵀ) k k) ^ 4 ∂haarO d ≤ 8 * (60 + t ^ 4) := by
  let N : OGrp d → Matrix (Fin d) (Fin d) ℝ := fun O =>
    (O : Matrix (Fin d) (Fin d) ℝ) * Φ O * (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
  have hNc : ∀ l m, Continuous fun O => N O l m := by
    intro l m
    have h : (fun O => N O l m) = fun O : OGrp d => ∑ b, (∑ a,
        (O : Matrix (Fin d) (Fin d) ℝ) l a * Φ O a b) * (O : Matrix (Fin d) (Fin d) ℝ) m b := by
      funext O
      simp only [N, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h]
    exact continuous_finsetSum _ fun b _ => (continuous_finsetSum _ fun a _ =>
      (continuous_entry l a).mul (hc a b)).mul (continuous_entry m b)
  let B : OGrp d → Matrix (Fin d) (Fin d) ℝ := fun O =>
    Matrix.of fun l m => if l ∈ J ∨ m ∈ J then 0 else N O l m
  have hBa : ∀ O l m, B O l m = if l ∈ J ∨ m ∈ J then 0 else N O l m := fun _ _ _ => rfl
  have hNs : ∀ O, (N O)ᵀ = N O := by
    intro O
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hs O, Matrix.mul_assoc]
  have hBs : ∀ O, (B O)ᵀ = B O := by
    intro O
    ext l m
    rw [Matrix.transpose_apply, hBa, hBa]
    have h1 : N O m l = N O l m := congrFun (congrFun (hNs O) l) m
    by_cases hl : l ∈ J <;> by_cases hm : m ∈ J <;> simp [hl, hm, h1]
  have hBF : ∀ O, ∑ l, ∑ m, B O l m ^ 2 ≤ 1 := by
    intro O
    have hP : (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ = 1 := by
      rw [Matrix.transpose_transpose]
      exact ogrp_left O
    have h1 := sum_sq_conj hP (Φ O)
    rw [Matrix.transpose_transpose] at h1
    refine le_trans ?_ (h1.le.trans (hF O))
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
    rw [hBa]
    split_ifs
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
    · exact le_rfl
  have hBt : ∀ O, |(B O).trace| ≤ t := by
    intro O
    have h1 : (B O).trace = ∑ l ∈ Jᶜ, N O l l := by
      unfold Matrix.trace
      rw [← Finset.sum_subset (Finset.subset_univ Jᶜ)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [Matrix.diag_apply, hBa, if_neg]
        rw [or_self]
        exact Finset.mem_compl.1 hl
      · intro l _ hl
        rw [Matrix.diag_apply, hBa, if_pos]
        rw [Finset.mem_compl, not_not] at hl
        exact Or.inl hl
    rw [h1]
    exact ht O
  -- the masked quadratic form
  have hBq : ∀ O (g : Fin d → ℝ), g ⬝ᵥ B O *ᵥ g = ∑ l, ∑ m,
      (if l ∈ J then 0 else g l) * N O l m * (if m ∈ J then 0 else g m) := by
    intro O g
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hBa]
    by_cases h1 : l ∈ J <;> by_cases h2 : m ∈ J <;> simp [h1, h2, mul_assoc]
  -- one fixed `g`
  have hfix : ∀ g : Fin d → ℝ, ENNReal.ofReal ((∑ l ∈ Jᶜ, g l ^ 2) ^ 4) *
      ∫⁻ O, ENNReal.ofReal (N O k k ^ 4) ∂haarO d =
      ∫⁻ O, ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 4) ∂haarO d := by
    intro g
    let g' : Fin d → ℝ := fun l => if l ∈ J then 0 else g l
    have hsum : ∑ l, g' l ^ 2 = ∑ l ∈ Jᶜ, g l ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ Jᶜ)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        simp only [g', if_neg (Finset.mem_compl.1 hl)]
      · intro l _ hl
        rw [Finset.mem_compl, not_not] at hl
        simp [g', hl]
    obtain ⟨V, hV1, hV2⟩ := exists_row J hk g' fun l hl => by simp [g', hl]
    have h1 := lintegral_mul_left_eq_self (μ := haarO d)
      (fun O : OGrp d => ENNReal.ofReal (N O k k ^ 4)) V
    rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun O => ?_
    have hΦ : Φ (V * O) = Φ O := by
      refine hJ _ _ fun i hi a => ?_
      change ((V : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ)) i a = _
      simp only [Matrix.mul_apply, hV2 i hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have hN : N (V * O) = (V : Matrix (Fin d) (Fin d) ℝ) * N O *
        (V : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
      change ((V : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ)) * Φ (V * O) *
        ((V : Matrix (Fin d) (Fin d) ℝ) * (O : Matrix (Fin d) (Fin d) ℝ))ᵀ = _
      rw [hΦ, Matrix.transpose_mul]
      simp only [N, Matrix.mul_assoc]
    have hG : 0 ≤ ∑ l, g' l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hform : (∑ l ∈ Jᶜ, g l ^ 2) * N (V * O) k k = g ⬝ᵥ B O *ᵥ g := by
      rw [hN, conj_diag, hBq, ← hsum]
      set r := √(∑ l, g' l ^ 2) with hr
      rw [← Real.sq_sqrt hG, ← hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change _ = g' l * N O l m * g' m
      rw [← hV1 l, ← hV1 m]
      ring
    change ENNReal.ofReal ((∑ l ∈ Jᶜ, g l ^ 2) ^ 4) * ENNReal.ofReal (N (V * O) k k ^ 4) = _
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, hform]
  -- average over `g`
  have hNm : ∀ l m, Measurable fun O => N O l m := fun l m => (hNc l m).measurable
  have hmeas : Measurable (Function.uncurry fun (g : Fin d → ℝ) (O : OGrp d) =>
      ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 4)) := by
    have h1 : (Function.uncurry fun (g : Fin d → ℝ) (O : OGrp d) =>
        ENNReal.ofReal ((g ⬝ᵥ B O *ᵥ g) ^ 4)) = fun p : (Fin d → ℝ) × OGrp d =>
        ENNReal.ofReal ((∑ l, ∑ m, (if l ∈ J then 0 else p.1 l) * N p.2 l m *
          (if m ∈ J then 0 else p.1 m)) ^ 4) := by
      funext p
      change ENNReal.ofReal ((p.1 ⬝ᵥ B p.2 *ᵥ p.1) ^ 4) = _
      rw [hBq]
    have h2 : ∀ l : Fin d, Measurable fun p : (Fin d → ℝ) × OGrp d =>
        if l ∈ J then (0 : ℝ) else p.1 l := by
      intro l
      by_cases h : l ∈ J
      · simp only [h, if_true]
        exact measurable_const
      · simp only [h, if_false]
        exact (measurable_pi_apply l).comp measurable_fst
    rw [h1]
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 4)
    exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun m _ =>
      ((h2 l).mul ((hNm l m).comp measurable_snd)).mul (h2 m)
  set L := ∫⁻ O, ENNReal.ofReal (N O k k ^ 4) ∂haarO d with hL
  have hI : Integrable (fun O => N O k k ^ 4) (haarO d) := int_cont ((hNc k k).pow 4)
  have hLr : L = ENNReal.ofReal (∫ O, N O k k ^ 4 ∂haarO d) :=
    (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun O => by positivity)).symm
  have hsw : ∫⁻ g : Fin d → ℝ, ENNReal.ofReal ((∑ l ∈ Jᶜ, g l ^ 2) ^ 4) * L ∂gaussN d ≤
      ENNReal.ofReal (8 * (60 + t ^ 4)) := by
    rw [lintegral_congr hfix, lintegral_lintegral_swap hmeas.aemeasurable]
    refine (lintegral_mono fun O => quad_four (hBs O) (hBF O) (hBt O)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hLt : L ≠ ∞ := by
    rw [hLr]
    exact ENNReal.ofReal_ne_top
  rw [lintegral_mul_const' _ _ hLt] at hsw
  have h3 : ENNReal.ofReal ((Jᶜ.card : ℝ) ^ 4) * L ≤ ENNReal.ofReal (8 * (60 + t ^ 4)) :=
    (mul_le_mul_left (gauss_norm_four Jᶜ) L).trans hsw
  rw [hLr, ← ENNReal.ofReal_mul (by positivity)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-! ### Lemma B -/

/-- Rows can be permuted by a left multiplication. -/
lemma exists_perm (σ : Equiv.Perm (Fin d)) : ∃ V : OGrp d, ∀ (O : OGrp d) (i j : Fin d),
    ((V * O : OGrp d) : Matrix (Fin d) (Fin d) ℝ) i j =
      (O : Matrix (Fin d) (Fin d) ℝ) (σ i) j := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i l => if σ i = l then 1 else 0
  have hM : ∀ i l, M i l = if σ i = l then 1 else 0 := fun _ _ => rfl
  have hMM : M * Mᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hM, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (σ.injective h').symm]
  refine ⟨⟨M, ogrp_mk hMM⟩, fun O i j => ?_⟩
  change (M * (O : Matrix (Fin d) (Fin d) ℝ)) i j = _
  rw [Matrix.mul_apply]
  simp only [hM, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `∑_{a,b} (ℓ_a - ℓ_b)(y_a - y_b)` over a finite set. -/
lemma sum_sum_diff (I : Finset (Fin d)) (l y : Fin d → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, (l a - l b) * (y a - y b) =
      2 * I.card * ∑ a ∈ I, l a * y a - 2 * ((∑ a ∈ I, l a) * ∑ a ∈ I, y a) := by
  have h1 : ∀ a b, (l a - l b) * (y a - y b) =
      l a * y a - l a * y b - l b * y a + l b * y b := fun a b => by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Effect of a swap on a linear combination. -/
lemma sum_swap_diff (I : Finset (Fin d)) (c y : Fin d → ℝ) {a b : Fin d} (ha : a ∈ I)
    (hb : b ∈ I) :
    ∑ k ∈ I, c k * y k - ∑ k ∈ I, c k * y (Equiv.swap a b k) = (c a - c b) * (y a - y b) := by
  have h1 : ∀ k ∈ I, c k * y k - c k * y (Equiv.swap a b k) =
      (if k = a then c a * (y a - y b) else 0) + (if k = b then c b * (y b - y a) else 0) := by
    intro k _
    by_cases h : k = a
    · subst h
      rw [Equiv.swap_apply_left, if_pos rfl]
      by_cases h' : k = b
      · subst h'
        simp
      · rw [if_neg h']
        ring
    · rw [if_neg h]
      by_cases h' : k = b
      · subst h'
        rw [Equiv.swap_apply_right, if_pos rfl]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne h h', if_neg h']
        ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' I a, Finset.sum_ite_eq' I b, if_pos ha, if_pos hb]
  ring

lemma swap_step {D F : ℝ} : D * F ^ 3 - D * (F - D) ^ 3 ≤
    3 / 2 * (D ^ 2 * F ^ 2) + 3 / 2 * (D ^ 2 * (F - D) ^ 2) := by
  have h : 3 / 2 * (D ^ 2 * F ^ 2) + 3 / 2 * (D ^ 2 * (F - D) ^ 2) -
      (D * F ^ 3 - D * (F - D) ^ 3) = 1 / 2 * (D ^ 2) ^ 2 := by ring
  have h0 : 0 ≤ 1 / 2 * (D ^ 2) ^ 2 := by positivity
  linarith

/-- **Lemma B.** If swapping two rows in `I` swaps the corresponding `y`, then
`E (∑_{k ∈ I} (ℓ_k - m) y_k)^4 ≤ (9/4) w^4 E (∑_{k ∈ I} y_k²)²`, where `m` is the mean of `ℓ`. -/
theorem swap_four (I : Finset (Fin d)) (hI : I.Nonempty) {y : OGrp d → Fin d → ℝ}
    (hc : ∀ k, Continuous fun O => y O k)
    (hsw : ∀ a ∈ I, ∀ b ∈ I, ∀ O O' : OGrp d, (∀ i j, (O' : Matrix (Fin d) (Fin d) ℝ) i j =
      (O : Matrix (Fin d) (Fin d) ℝ) (Equiv.swap a b i) j) → ∀ k, y O' k = y O (Equiv.swap a b k))
    {l : Fin d → ℝ} {w m : ℝ} (hw : ∀ a ∈ I, ∀ b ∈ I, |l a - l b| ≤ w)
    (hm : ∑ k ∈ I, l k = I.card * m) :
    ∫ O, (∑ k ∈ I, (l k - m) * y O k) ^ 4 ∂haarO d ≤
      9 / 4 * w ^ 4 * ∫ O, (∑ k ∈ I, y O k ^ 2) ^ 2 ∂haarO d := by
  have hn : (0 : ℝ) < I.card := Nat.cast_pos.2 hI.card_pos
  let F : OGrp d → ℝ := fun O => ∑ k ∈ I, (l k - m) * y O k
  let S : OGrp d → ℝ := fun O => ∑ k ∈ I, y O k ^ 2
  let D : Fin d → Fin d → OGrp d → ℝ := fun a b O => (l a - l b) * (y O a - y O b)
  have cF : Continuous F := continuous_finsetSum _ fun k _ => continuous_const.mul (hc k)
  have cS : Continuous S := continuous_finsetSum _ fun k _ => (hc k).pow 2
  have cD : ∀ a b, Continuous (D a b) := fun a b => continuous_const.mul ((hc a).sub (hc b))
  have hS0 : ∀ O, 0 ≤ S O := fun O => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- one swap
  have h1 : ∀ a ∈ I, ∀ b ∈ I,
      ∫ O, D a b O * F O ^ 3 ∂haarO d ≤ 3 / 2 * ∫ O, D a b O ^ 2 * F O ^ 2 ∂haarO d := by
    intro a ha b hb
    obtain ⟨V, hV⟩ := exists_perm (Equiv.swap a b)
    have hy : ∀ O k, y (V * O) k = y O (Equiv.swap a b k) := fun O k =>
      hsw a ha b hb O (V * O) (hV O) k
    have hD : ∀ O, D a b (V * O) = -D a b O := by
      intro O
      simp only [D, hy, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    have hF : ∀ O, F (V * O) = F O - D a b O := by
      intro O
      have h : ∑ k ∈ I, (l k - m) * y O k - ∑ k ∈ I, (l k - m) * y O (Equiv.swap a b k) =
          ((l a - m) - (l b - m)) * (y O a - y O b) :=
        sum_swap_diff I (fun k => l k - m) (y O) ha hb
      simp only [F, D, hy]
      linarith
    have e1 : ∫ O, D a b O * (F O - D a b O) ^ 3 ∂haarO d = -∫ O, D a b O * F O ^ 3 ∂haarO d := by
      have h := integral_mul_left_eq_self (μ := haarO d) (fun O => D a b O * F O ^ 3) V
      rw [← h, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun O => ?_)
      simp only [hD, hF]
      ring
    have e2 : ∫ O, D a b O ^ 2 * (F O - D a b O) ^ 2 ∂haarO d =
        ∫ O, D a b O ^ 2 * F O ^ 2 ∂haarO d := by
      have h := integral_mul_left_eq_self (μ := haarO d) (fun O => D a b O ^ 2 * F O ^ 2) V
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun O => ?_)
      simp only [hD, hF]
      ring
    have i1 : Integrable (fun O => D a b O * F O ^ 3) (haarO d) :=
      int_cont ((cD a b).mul (cF.pow 3))
    have i2 : Integrable (fun O => D a b O * (F O - D a b O) ^ 3) (haarO d) :=
      int_cont ((cD a b).mul ((cF.sub (cD a b)).pow 3))
    have i3 : Integrable (fun O => 3 / 2 * (D a b O ^ 2 * F O ^ 2)) (haarO d) :=
      (int_cont (((cD a b).pow 2).mul (cF.pow 2))).const_mul _
    have i4 : Integrable (fun O => 3 / 2 * (D a b O ^ 2 * (F O - D a b O) ^ 2)) (haarO d) :=
      (int_cont (((cD a b).pow 2).mul ((cF.sub (cD a b)).pow 2))).const_mul _
    have h : ∫ O, (D a b O * F O ^ 3 - D a b O * (F O - D a b O) ^ 3) ∂haarO d ≤
        ∫ O, (3 / 2 * (D a b O ^ 2 * F O ^ 2) + 3 / 2 * (D a b O ^ 2 * (F O - D a b O) ^ 2))
          ∂haarO d :=
      integral_mono (i1.sub i2) (i3.add i4) fun O => swap_step (D := D a b O) (F := F O)
    rw [integral_sub i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul, e1, e2] at h
    linarith
  -- sum over all swaps
  have h2 : ∀ O, ∑ a ∈ I, ∑ b ∈ I, D a b O = 2 * I.card * F O := by
    intro O
    have e : ∑ a ∈ I, ∑ b ∈ I, D a b O = _ := sum_sum_diff I l (y O)
    rw [e, hm]
    simp only [F, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h3 : ∀ O, ∑ a ∈ I, ∑ b ∈ I, D a b O ^ 2 ≤ w ^ 2 * (2 * I.card * S O) := by
    intro O
    have e := sum_sum_diff I (y O) (y O)
    have e1 : ∑ a ∈ I, ∑ b ∈ I, D a b O ^ 2 ≤
        ∑ a ∈ I, ∑ b ∈ I, w ^ 2 * ((y O a - y O b) * (y O a - y O b)) := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      have h := pow_le_pow_left₀ (abs_nonneg _) (hw a ha b hb) 2
      rw [sq_abs] at h
      have h' := mul_le_mul_of_nonneg_right h (mul_self_nonneg (y O a - y O b))
      calc D a b O ^ 2 = (l a - l b) ^ 2 * ((y O a - y O b) * (y O a - y O b)) := by
            simp only [D]
            ring
        _ ≤ _ := h'
    refine e1.trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
    rw [e]
    have e2 : ∑ a ∈ I, y O a * y O a = S O := Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [e2]
    have := mul_self_nonneg (∑ a ∈ I, y O a)
    linarith
  have h4 : 2 * I.card * ∫ O, F O ^ 4 ∂haarO d =
      ∑ a ∈ I, ∑ b ∈ I, ∫ O, D a b O * F O ^ 3 ∂haarO d := by
    rw [← integral_const_mul]
    have e : ∀ O, 2 * I.card * F O ^ 4 = ∑ a ∈ I, ∑ b ∈ I, D a b O * F O ^ 3 := by
      intro O
      simp only [← Finset.sum_mul]
      rw [h2]
      ring
    simp only [e]
    have j : ∀ a b, Integrable (fun O => D a b O * F O ^ 3) (haarO d) := fun a b =>
      int_cont ((cD a b).mul (cF.pow 3))
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => j a b]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => j a b
  have h5 : ∑ a ∈ I, ∑ b ∈ I, ∫ O, D a b O ^ 2 * F O ^ 2 ∂haarO d ≤
      ∫ O, w ^ 2 * (2 * I.card * S O) * F O ^ 2 ∂haarO d := by
    have e : ∑ a ∈ I, ∑ b ∈ I, ∫ O, D a b O ^ 2 * F O ^ 2 ∂haarO d =
        ∫ O, ∑ a ∈ I, ∑ b ∈ I, D a b O ^ 2 * F O ^ 2 ∂haarO d := by
      have j : ∀ a b, Integrable (fun O => D a b O ^ 2 * F O ^ 2) (haarO d) := fun a b =>
        int_cont (((cD a b).pow 2).mul (cF.pow 2))
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => j a b]
      exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => j a b).symm
    rw [e]
    refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      int_cont (((cD a b).pow 2).mul (cF.pow 2)))
      (int_cont ((continuous_const.mul (continuous_const.mul cS)).mul (cF.pow 2))) fun O => ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h3 O) (sq_nonneg _)
  have h6 : ∫ O, w ^ 2 * (2 * I.card * S O) * F O ^ 2 ∂haarO d ≤
      2 * I.card * (1 / 3 * ∫ O, F O ^ 4 ∂haarO d + 3 / 4 * w ^ 4 * ∫ O, S O ^ 2 ∂haarO d) := by
    have i1 : Integrable (fun O => 1 / 3 * F O ^ 4) (haarO d) := (int_cont (cF.pow 4)).const_mul _
    have i2 : Integrable (fun O => 3 / 4 * w ^ 4 * S O ^ 2) (haarO d) :=
      (int_cont (cS.pow 2)).const_mul _
    rw [← integral_const_mul (1 / 3 : ℝ), ← integral_const_mul (3 / 4 * w ^ 4),
      ← integral_add i1 i2, ← integral_const_mul]
    refine integral_mono (int_cont ((continuous_const.mul (continuous_const.mul cS)).mul
      (cF.pow 2))) ((i1.add i2).const_mul _) fun O => ?_
    have e : 2 * I.card * (1 / 3 * F O ^ 4 + 3 / 4 * w ^ 4 * S O ^ 2) -
        w ^ 2 * (2 * I.card * S O) * F O ^ 2 =
        2 * I.card * (1 / 3 * (F O ^ 2 - 3 / 2 * w ^ 2 * S O) ^ 2) := by ring
    have e' : 0 ≤ 2 * (I.card : ℝ) * (1 / 3 * (F O ^ 2 - 3 / 2 * w ^ 2 * S O) ^ 2) := by
      positivity
    change w ^ 2 * (2 * I.card * S O) * F O ^ 2 ≤
      2 * I.card * (1 / 3 * F O ^ 4 + 3 / 4 * w ^ 4 * S O ^ 2)
    linarith
  have h7 : ∑ a ∈ I, ∑ b ∈ I, ∫ O, D a b O * F O ^ 3 ∂haarO d ≤
      3 / 2 * ∑ a ∈ I, ∑ b ∈ I, ∫ O, D a b O ^ 2 * F O ^ 2 ∂haarO d := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => h1 a ha b hb
  change ∫ O, F O ^ 4 ∂haarO d ≤ 9 / 4 * w ^ 4 * ∫ O, S O ^ 2 ∂haarO d
  have h8 : 2 * (I.card : ℝ) * ∫ O, F O ^ 4 ∂haarO d ≤ 2 * I.card *
      (3 / 2 * (1 / 3 * ∫ O, F O ^ 4 ∂haarO d + 3 / 4 * w ^ 4 * ∫ O, S O ^ 2 ∂haarO d)) := by
    rw [h4]
    refine h7.trans ?_
    have h9 := mul_le_mul_of_nonneg_left (h5.trans h6) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  have h10 := le_of_mul_le_mul_left h8 (by positivity)
  linarith

end B301Sharp

#print axioms B301Sharp.haar_quad
#print axioms B301Sharp.swap_four
