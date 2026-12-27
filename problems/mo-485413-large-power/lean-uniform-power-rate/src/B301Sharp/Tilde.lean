/- PORT to Lean 4.34.1 of `B301Sharp/Tilde.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Shared definitions for F3 and F4: the matrix with its smallest eigenvalue replaced by the second
one, as a function of `b = (μ₂, μ₃, …)` and the eigenvectors `O` only. The dimension is `m + 1 + 1`
and `b : Fin (m + 1) → ℝ`. -/
import B301Sharp.RFour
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

/-- The deflated matrix. -/
lemma deflated_lamT (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    deflated (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ (lamT b) 0
      (b 0 / ((m + 1 + 1 : ℕ) : ℝ)) =
      (O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ * Matrix.diagonal (lamT b) *
        ((O : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)ᵀ)ᵀ := by
  unfold deflated
  rw [update_lamT]

lemma Xb_formula (b : Fin (m + 1) → ℝ) (O : OGrp (m + 1 + 1)) :
    Xb b O = √(∑ i, ∑ j, b 0 / ((m + 1 + 1 : ℕ) : ℝ) / lamT b i *
      (b 0 / ((m + 1 + 1 : ℕ) : ℝ) / lamT b j) * Rmat O (lamT b) i j ^ 2) +
        b 0 / ((m + 1 + 1 : ℕ) : ℝ) := by
  unfold Xb X0
  rw [update_lamT, deflated_lamT, xiSq_eq]

lemma Xb_nonneg {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (O : OGrp (m + 1 + 1)) :
    0 ≤ Xb b O := by
  rw [Xb_formula]
  exact add_nonneg (Real.sqrt_nonneg _) (div_pos (hb.2 0) (dpos m)).le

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

lemma continuous_Xb (b : Fin (m + 1) → ℝ) : Continuous fun O : OGrp (m + 1 + 1) => Xb b O := by
  simp only [Xb_formula]
  exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_Rmat (Nat.succ_pos _) (lamT b) i j).pow 2))).add continuous_const

end B301Sharp
