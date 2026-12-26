/- Shared definitions for F3 and F4: the matrix with its smallest eigenvalue replaced by the second
one, as a function of `b = (μ₂, μ₃, …)` and the eigenvectors `O` only. The dimension is `m + 1 + 1`
and `b : Fin (m + 1) → ℝ`. -/
import B301Sharp.RFour
import B301Sharp.TwoCluster
import B301Sharp.GapLaw

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {m : ℕ}

/-- The eigenvalues `(μ₂, μ₂, μ₃, …) / d`. -/
noncomputable def lamT (b : Fin (m + 1) → ℝ) : Fin (m + 1 + 1) → ℝ := fun k =>
  (Fin.cons (b 0) b : Fin (m + 1 + 1) → ℝ) k / ((m + 1 + 1 : ℕ) : ℝ)

/-- The norm event `‖W‖ ≤ 36`, as an event about `b`. -/
def BS (m : ℕ) : Set (Fin (m + 1) → ℝ) := {b | ∀ i, b i ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)}

/-- `X₀` as a function of `b` and `O`. -/
noncomputable def Xb (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) : ℝ :=
  X0 (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ (lamT b) 0
    (b 0 / ((m + 1 + 1 : ℕ) : ℝ))

/-- `Ã` as a function of `b` and `O`. -/
noncomputable def Ab (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) : ℝ :=
  Atilde (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ (lamT b) 0 1
    (b 0 / ((m + 1 + 1 : ℕ) : ℝ))

/-- `E[κ Ã² ; B]`: the main term. `kapW (-1/2)` is `κ` times the marginal weight of `b`. -/
noncomputable def mainI (m : ℕ) : ℝ≥0∞ :=
  wishC (m + 2) (m + 2) * ∫⁻ O : OGrp (m + 1 + 1), (∫⁻ b in ordPos (m + 1),
    ENNReal.ofReal (kapW (-1 / 2) b) *
      (ENNReal.ofReal (Ab b O ^ 2) * (BS m).indicator 1 b)) ∂haarO (m + 1 + 1)

lemma dpos (m : ℕ) : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)

lemma measurableSet_BS (m : ℕ) : MeasurableSet (BS m) := by
  have h1 : BS m = ⋂ i, {b : Fin (m + 1) → ℝ | b i ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)} := by
    ext b
    simp only [BS, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h1]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

lemma lamT_zero (b : Fin (m + 1) → ℝ) : lamT b 0 = b 0 / ((m + 1 + 1 : ℕ) : ℝ) := by
  unfold lamT
  rw [Fin.cons_zero]

lemma lamT_succ (b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    lamT b j.succ = b j / ((m + 1 + 1 : ℕ) : ℝ) := by
  unfold lamT
  rw [Fin.cons_succ]

lemma lamT_one (b : Fin (m + 1) → ℝ) : lamT b 1 = b 0 / ((m + 1 + 1 : ℕ) : ℝ) := lamT_succ b 0

lemma lamT_pos {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (k : Fin (m + 1 + 1)) :
    0 < lamT b k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [lamT_zero]
    exact div_pos (hb.2 0) (dpos m)
  · rw [lamT_succ]
    exact div_pos (hb.2 j) (dpos m)

lemma lamT_le {b : Fin (m + 1) → ℝ} (hb : b ∈ BS m) (k : Fin (m + 1 + 1)) : lamT b k ≤ 36 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [lamT_zero, div_le_iff₀ (dpos m)]
    exact hb 0
  · rw [lamT_succ, div_le_iff₀ (dpos m)]
    exact hb j

lemma update_lamT (b : Fin (m + 1) → ℝ) :
    Function.update (lamT b) 0 (b 0 / ((m + 1 + 1 : ℕ) : ℝ)) = lamT b := by
  rw [← lamT_zero, Function.update_eq_self]

lemma update_div (μ : Fin (m + 1 + 1) → ℝ) :
    Function.update (fun i => μ i / ((m + 1 + 1 : ℕ) : ℝ)) 0
      (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)) = lamT (tl μ) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Function.update_self, lamT_zero]
  · rw [Function.update_of_ne (Fin.succ_ne_zero j), lamT_succ]
    rfl

/-- `X₀` of the matrix itself. -/
lemma X0_eq_Xb (μ : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    X0 (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ
      (fun i => μ i / ((m + 1 + 1 : ℕ) : ℝ)) 0 (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)) =
      Xb (tl μ) O := by
  rw [← X0_update _ _ _ _ (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)), update_div]
  rfl

/-- `Ã` of the matrix itself. -/
lemma Atilde_eq_Ab (μ : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    Atilde (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ
      (fun i => μ i / ((m + 1 + 1 : ℕ) : ℝ)) 0 1 (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)) =
      Ab (tl μ) O := by
  rw [← Atilde_update _ _ _ _ _ (tl μ 0 / ((m + 1 + 1 : ℕ) : ℝ)), update_div]
  rfl

/-- The deflated matrix. -/
lemma deflated_lamT (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    deflated (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ (lamT b) 0
      (b 0 / ((m + 1 + 1 : ℕ) : ℝ)) =
      (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ * Matrix.diagonal (lamT b) *
        ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ := by
  unfold deflated
  rw [update_lamT]

/-- The form used by `A_two`. -/
lemma Ab_sq (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    Ab b O ^ 2 = Apart (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ
      ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ * Matrix.diagonal (lamT b) *
        ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ) 0 1 ^ 2 := by
  unfold Ab Atilde
  rw [sq_abs, deflated_lamT]

lemma Xb_formula (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    Xb b O = √(∑ i, ∑ j, b 0 / ((m + 1 + 1 : ℕ) : ℝ) / lamT b i *
      (b 0 / ((m + 1 + 1 : ℕ) : ℝ) / lamT b j) * Rmat O (lamT b) i j ^ 2) +
        b 0 / ((m + 1 + 1 : ℕ) : ℝ) := by
  unfold Xb X0
  rw [update_lamT, deflated_lamT, xiSq_eq]

lemma Ab_formula (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    Ab b O = |(Rmat O (lamT b) 0 1 - Rmat O (lamT b) 1 0) / 2| := by
  set P : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
    (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ with hP
  set W := P * Matrix.diagonal (lamT b) * Pᵀ with hW
  have h0 : Ab b O = |Apart P W 0 1| := by
    unfold Ab Atilde
    rw [deflated_lamT]
  have hR : Rmat O (lamT b) = Spart P W + Apart P W := by
    rw [← Spart_add_Apart, hW, hP]
    unfold Rmat
    simp only [Matrix.transpose_transpose]
  have h1 : Rmat O (lamT b) 0 1 = Spart P W 0 1 + Apart P W 0 1 := by
    rw [hR, Matrix.add_apply]
  have h2 : Rmat O (lamT b) 1 0 = Spart P W 1 0 + Apart P W 1 0 := by
    rw [hR, Matrix.add_apply]
  rw [h0, h1, h2, Spart_symm P W 0 1, Apart_antisymm P W 0 1]
  congr 1
  ring

lemma Xb_nonneg {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (O : OGrp (m + 1 + 1)) :
    0 ≤ Xb b O := by
  rw [Xb_formula]
  exact add_nonneg (Real.sqrt_nonneg _) (div_pos (hb.2 0) (dpos m)).le

lemma Ab_nonneg (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) : 0 ≤ Ab b O := by
  rw [Ab_formula]
  exact abs_nonneg _

/-- `Ã ≤ X₀`. -/
lemma Ab_le_Xb {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (O : OGrp (m + 1 + 1)) :
    Ab b O ≤ Xb b O := by
  rw [Ab_formula, Xb_formula]
  set t : ℝ := b 0 / ((m + 1 + 1 : ℕ) : ℝ) with ht
  have ht0 : 0 < t := div_pos (hb.2 0) (dpos m)
  set R := Rmat O (lamT b) with hR
  let F : Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ := fun i j =>
    t / lamT b i * (t / lamT b j) * R i j ^ 2
  have hF : ∀ i j, 0 ≤ F i j := fun i j =>
    mul_nonneg (mul_nonneg (div_nonneg ht0.le (lamT_pos hb i).le)
      (div_nonneg ht0.le (lamT_pos hb j).le)) (sq_nonneg _)
  have hone : ∀ i j, F i j ≤ ∑ i, ∑ j, F i j := fun i j =>
    (Finset.single_le_sum (f := fun j => F i j) (fun j _ => hF i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, F i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hF i j) (Finset.mem_univ i))
  have e0 : t / lamT b 0 = 1 := by rw [lamT_zero, ← ht, div_self ht0.ne']
  have e1 : t / lamT b 1 = 1 := by rw [lamT_one, ← ht, div_self ht0.ne']
  have h1 : R 0 1 ^ 2 ≤ ∑ i, ∑ j, F i j := by
    have h := hone 0 1
    simp only [F, e0, e1, one_mul] at h
    exact h
  have h2 : R 1 0 ^ 2 ≤ ∑ i, ∑ j, F i j := by
    have h := hone 1 0
    simp only [F, e0, e1, one_mul] at h
    exact h
  have h3 : |(R 0 1 - R 1 0) / 2| ≤ √(∑ i, ∑ j, F i j) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    nlinarith [sq_nonneg (R 0 1 + R 1 0)]
  exact h3.trans (le_add_of_nonneg_right ht0.le)

/-! ### Measurability -/

lemma measurable_lamT (k : Fin (m + 1 + 1)) :
    Measurable fun b : Fin (m + 1) → ℝ => lamT b k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [lamT_zero]
    exact (measurable_pi_apply 0).div_const _
  · simp only [lamT_succ]
    exact (measurable_pi_apply j).div_const _

lemma measurable_Rb (i j : Fin (m + 1 + 1)) :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Rmat q.2 (lamT q.1) i j := by
  have h : (fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Rmat q.2 (lamT q.1) i j) =
      fun q => ∑ k, lamT q.1 k * (yy q.2 i j k - (if i = j then 1 else 0) /
        ((m + 1 + 1 : ℕ) : ℝ)) :=
    funext fun q => R_eq q.2 (Nat.succ_pos _) (lamT q.1) i j
  rw [h]
  exact Finset.measurable_fun_sum _ fun k _ =>
    ((measurable_lamT k).comp measurable_fst).mul
      (((continuous_yy i j k).measurable.comp measurable_snd).sub_const _)

lemma measurable_Xb :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Xb q.1 q.2 := by
  simp only [Xb_formula]
  have ht : Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) =>
      q.1 0 / ((m + 1 + 1 : ℕ) : ℝ) :=
    ((measurable_pi_apply 0).comp measurable_fst).div_const _
  have hl : ∀ k, Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => lamT q.1 k :=
    fun k => (measurable_lamT k).comp measurable_fst
  refine Measurable.add ?_ ht
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ =>
      ((ht.div (hl i)).mul (ht.div (hl j))).mul ((measurable_Rb i j).pow_const 2))

lemma measurable_Ab :
    Measurable fun q : (Fin (m + 1) → ℝ) × OGrp (m + 1 + 1) => Ab q.1 q.2 := by
  simp only [Ab_formula]
  exact continuous_abs.measurable.comp
    (((measurable_Rb 0 1).sub (measurable_Rb 1 0)).div_const 2)

lemma continuous_Xb (b : Fin (m + 1) → ℝ) : Continuous fun O : OGrp (m + 1 + 1) => Xb b O := by
  simp only [Xb_formula]
  exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_Rmat (Nat.succ_pos _) (lamT b) i j).pow 2))).add continuous_const

end B301Sharp

#print axioms B301Sharp.Ab_le_Xb
#print axioms B301Sharp.measurable_Xb
#print axioms B301Sharp.measurable_Ab
#print axioms B301Sharp.Ab_sq
