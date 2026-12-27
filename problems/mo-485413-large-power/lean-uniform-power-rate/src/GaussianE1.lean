/-
The event (E1) of Lemma 1 in `../uniform-in-s-theorem-v2-20261226.md`, for a square matrix with
independent standard Gaussian entries: `‖W‖ ≤ 5`, `‖T‖ ≤ C₀ = 41`, `1/2 ≤ Δ ≤ 2`, outside
probability `5 exp(-d/200)` when `d ≥ 22000`. Then the Nash bound with only (E2) assumed.
-/
import Mathlib
import GaussianNorm
import GaussianLower
import GaussianDiag

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The paper's (E1), with `W = XᵀX/d`, `Δ = diag W`, `T = Δ - 1 + S`. -/
def EventE1 (C₀ : ℝ) (X : Mat) : Prop :=
  ‖gram ((1 / √d : ℝ) • X)‖ ≤ 5 ∧
    ‖delta ((1 / √d : ℝ) • X) - 1 + skew ((1 / √d : ℝ) • X)‖ ≤ C₀ ∧
    ∀ i, 1 / 2 ≤ gram ((1 / √d : ℝ) • X) i i ∧ gram ((1 / √d : ℝ) • X) i i ≤ 2

/-- The paper's lower bound in (E2) for the indices `j ≥ K`; `K = 0` gives all `j`. -/
def EventE2 (K c₁ : ℝ) (X : Mat) : Prop :=
  ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
    c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 / √d : ℝ) • X) k

lemma gram_scaled (x : Fin d → Fin d → ℝ) (i j : Fin d) :
    gram ((1 / √d : ℝ) • mat x) i j = (x i ⬝ᵥ x j) / d := by
  have h : (1 / √d : ℝ) * (1 / √d) = 1 / d := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg d), one_mul]
  have e : gram ((1 / √d : ℝ) • mat x) = (1 / d : ℝ) • gram (mat x) := by
    rw [gram, transpose_smul, smul_mul_smul_comm, h, gram]
  rw [e, Matrix.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]
  rfl

/-- (E1) follows from bounds on `‖X‖`, the strictly triangular part and the column lengths. -/
lemma eventE1_of (hd : 0 < d) (x : Fin d → Fin d → ℝ) (h1 : ‖mat x‖ ^ 2 ≤ 5 * d)
    (h2 : ‖lowerPart x‖ ≤ 20 * d)
    (h3 : ∀ i, 1 / 2 * (d : ℝ) ≤ x i ⬝ᵥ x i ∧ x i ⬝ᵥ x i ≤ 2 * d) : EventE1 41 (mat x) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiag : ∀ i, 1 / 2 ≤ (x i ⬝ᵥ x i) / (d : ℝ) ∧ (x i ⬝ᵥ x i) / (d : ℝ) ≤ 2 := fun i =>
    ⟨(le_div_iff₀ hd0).2 (h3 i).1, (div_le_iff₀ hd0).2 (h3 i).2⟩
  refine ⟨?_, ?_, fun i => by rw [gram_scaled]; exact hdiag i⟩
  · rw [gram, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have e : 1 / √d * ‖mat x‖ * (1 / √d * ‖mat x‖) = ‖mat x‖ ^ 2 / d := by
      have := Real.mul_self_sqrt hd0.le
      field_simp
      rw [Real.sq_sqrt hd0.le, mul_comm]
    rw [e]
    exact (div_le_iff₀ hd0).2 h1
  · have e : delta ((1 / √d : ℝ) • mat x) - 1 + skew ((1 / √d : ℝ) • mat x)
        = diagonal (fun i => (x i ⬝ᵥ x i) / (d : ℝ) - 1)
          + ((1 / d : ℝ) • lowerPart x - (1 / d : ℝ) • (lowerPart x)ᵀ) := by
      ext i j
      simp only [delta, skew, ell, Matrix.add_apply, Matrix.sub_apply, transpose_apply, of_apply,
        gram_scaled, lowerPart, Matrix.smul_apply, smul_eq_mul, diagonal_apply, one_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h.ne, h.le, h, h.not_ge, h.not_gt, div_eq_inv_mul]
      · simp
      · simp [h.ne', h.le, h, h.not_ge, h.not_gt, div_eq_inv_mul]
    have n1 : ‖(diagonal (fun i => (x i ⬝ᵥ x i) / (d : ℝ) - 1) : Mat)‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hdiag i).1, (hdiag i).2]
    have n2 : ‖(1 / d : ℝ) • lowerPart x‖ ≤ 20 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hd0]
      linarith
    have n3 : ‖(1 / d : ℝ) • (lowerPart x)ᵀ‖ ≤ 20 := by
      rw [← transpose_smul, norm_transpose']; exact n2
    rw [e]
    linarith [norm_add_le (diagonal (fun i => (x i ⬝ᵥ x i) / (d : ℝ) - 1) : Mat)
      ((1 / d : ℝ) • lowerPart x - (1 / d : ℝ) • (lowerPart x)ᵀ),
      norm_sub_le ((1 / d : ℝ) • lowerPart x) ((1 / d : ℝ) • (lowerPart x)ᵀ)]

lemma union_num (hd : 22000 ≤ d) :
    2 * Real.exp (-(d / 200 : ℝ)) + Real.exp (-(d : ℝ))
      + d * (Real.exp (-(0.15 * d)) + Real.exp (-(0.09 * d))) ≤ 5 * Real.exp (-(d / 200 : ℝ)) := by
  have hd0 : (22000 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Real.exp (-(d : ℝ)) ≤ Real.exp (-(d / 200 : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(0.15 * d : ℝ)) ≤ Real.exp (-(0.09 * d)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 : (d : ℝ) ≤ Real.exp (0.085 * d) := by
    have h4 := Real.add_one_le_exp (0.0425 * d : ℝ)
    have e : Real.exp (0.085 * d : ℝ) = Real.exp (0.0425 * d) * Real.exp (0.0425 * d) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith
  have h5 : d * Real.exp (-(0.09 * d : ℝ)) ≤ Real.exp (-(d / 200 : ℝ)) := by
    calc _ ≤ Real.exp (0.085 * d) * Real.exp (-(0.09 * d : ℝ)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  nlinarith

/-- (E1) for the matrix with independent standard Gaussian columns. -/
theorem eventE1_colLaw (hd : 22000 ≤ d) :
    colLaw d {x | ¬ EventE1 41 (mat x)} ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ))) := by
  set A := {x : Fin d → Fin d → ℝ | 5 * (d : ℝ) < ‖mat x‖ ^ 2}
  set B := {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d ∧ 20 * (d : ℝ) < ‖lowerPart x‖}
  set U := fun i : Fin d => {x : Fin d → Fin d → ℝ | 2 * (d : ℝ) < x i ⬝ᵥ x i}
  set L := fun i : Fin d => {x : Fin d → Fin d → ℝ | x i ⬝ᵥ x i < 1 / 2 * (d : ℝ)}
  have hsub : {x : Fin d → Fin d → ℝ | ¬ EventE1 41 (mat x)} ⊆ (A ∪ B) ∪ ⋃ i, (U i ∪ L i) := by
    intro x hx
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    obtain ⟨⟨hA, hB⟩, hD⟩ := hn
    have hA' : ‖mat x‖ ^ 2 ≤ 5 * d := not_lt.1 hA
    exact hx (eventE1_of (by omega) x hA' (not_lt.1 fun h => hB ⟨hA', h⟩)
      fun i => ⟨not_lt.1 (hD i).2, not_lt.1 (hD i).1⟩)
  calc _ ≤ colLaw d ((A ∪ B) ∪ ⋃ i, (U i ∪ L i)) := measure_mono hsub
    _ ≤ (colLaw d A + colLaw d B) + ∑ i, (colLaw d (U i) + colLaw d (L i)) := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
        exact (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun i _ => measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (2 * Real.exp (-(d / 200 : ℝ))) + ENNReal.ofReal (Real.exp (-(d : ℝ))))
          + ∑ _i : Fin d, (ENNReal.ofReal (Real.exp (-(0.15 * d)))
            + ENNReal.ofReal (Real.exp (-(0.09 * d)))) := by
        gcongr
        · exact norm_tail hd
        · exact lowerPart_tail d
        · exact col_tail_upper _
        · exact col_tail_lower _
    _ = ENNReal.ofReal (2 * Real.exp (-(d / 200 : ℝ)) + Real.exp (-(d : ℝ))
          + d * (Real.exp (-(0.15 * d)) + Real.exp (-(0.09 * d)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (union_num hd)

/-! ### Any random matrix with independent standard Gaussian entries -/

section RandomMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `X` has independent standard Gaussian entries. -/
structure IsGaussianMatrix (X : Ω → Mat) (P : Measure Ω) : Prop where
  law : ∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P
  indep : iIndepFun (fun (p : Fin d × Fin d) ω => X ω p.1 p.2) P

lemma map_columns {X : Ω → Mat} (hX : IsGaussianMatrix X P) :
    AEMeasurable (fun ω j i => X ω i j) P ∧ P.map (fun ω j i => X ω i j) = colLaw d := by
  have hm : ∀ p : Fin d × Fin d, AEMeasurable (fun ω => X ω p.2 p.1) P :=
    fun p => (hX.law p.2 p.1).aemeasurable
  have hi : iIndepFun (fun (p : Fin d × Fin d) ω => X ω p.2 p.1) P :=
    hX.indep.precomp (g := Prod.swap) Prod.swap_injective
  have h1 : P.map (fun ω (p : Fin d × Fin d) => X ω p.2 p.1)
      = Measure.infinitePi fun _ : Fin d × Fin d => gaussianReal 0 1 := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).1 hi, Measure.infinitePi_eq_pi]
    congr 1
    funext p
    exact (hX.law p.2 p.1).map_eq
  have hm2 : AEMeasurable (fun ω (p : Fin d × Fin d) => X ω p.2 p.1) P := AEMeasurable.of_eval hm
  refine ⟨AEMeasurable.of_eval fun j => AEMeasurable.of_eval fun i => hm (j, i), ?_⟩
  have h2 := Measure.infinitePi_map_curry (ι := Fin d) (κ := Fin d)
    (fun _ _ => gaussianReal 0 1)
  rw [← h1, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm2] at h2
  simp only [Measure.infinitePi_eq_pi] at h2
  exact h2

/-- Failure probabilities may be computed with the column law. -/
lemma gaussian_transfer {X : Ω → Mat} (hX : IsGaussianMatrix X P) (p : Mat → Prop) :
    P {ω | ¬ p (X ω)} ≤ colLaw d {x | ¬ p (mat x)} := by
  obtain ⟨h1, h2⟩ := map_columns hX
  rw [← h2]
  refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply h1 _)
  have e : mat (fun j i => X ω i j) = X ω := rfl
  simpa [e] using hω

/-- **(E1) of Lemma 1, with explicit constants.** For `d ≥ 22000`, a `d × d` matrix with
independent standard Gaussian entries satisfies `‖W‖ ≤ 5`, `‖T‖ ≤ 41` and `1/2 ≤ Δ ≤ 2`
outside probability `5 exp(-d/200)`. -/
theorem gaussian_E1 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d) :
    P {ω | ¬ EventE1 41 (X ω)} ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ))) :=
  (gaussian_transfer hX (EventE1 41)).trans (eventE1_colLaw hd)

/-- **The Nash bound with (E1) proved**: only (E2) is still assumed. Outside an event of
probability `5 exp(-d/200)`, whenever (E2) holds, (3c) holds for every `m ≥ 1`. -/
theorem gaussian_nash_of_E2 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d) :
    P {ω | ¬ ∀ K c₁ : ℝ, 0 ≤ K → 0 < c₁ → EventE2 K c₁ (X ω) → ∀ m : ℕ, 1 ≤ m →
        frobSq (projProduct (X ω) ^ m) ≤ 4 * K + 2 * √2 * (6 + 41) / √c₁ * (d / √m) ∧
          frobSq (symA ((1 / √d : ℝ) • X ω) ^ m)
            ≤ 4 * K + 2 * √2 * (6 + 41) / √c₁ * (d / √m)}
      ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ))) := by
  refine (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω hE => hω ?_)).trans (gaussian_E1 hX hd)
  intro K c₁ hK hc₁ hE2 m hm
  have hc : (1 / √d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  exact paper_nash (X ω) hc hK hc₁ (fun i => (hE.2.2 i).1) hE.1 hE.2.1 hE2 hm

/-- The hypothesis is satisfiable: Gaussian matrices exist. -/
theorem exists_gaussianMatrix (d : ℕ) :
    IsGaussianMatrix (fun x : Fin d × Fin d → ℝ =>
      (of fun i j => x (i, j) : Matrix (Fin d) (Fin d) ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) where
  law i j := ⟨(measurable_pi_apply (i, j)).aemeasurable,
    (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) (i, j)).map_eq⟩
  indep := iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id

end RandomMatrix

end B301

#print axioms B301.norm_tail
#print axioms B301.lint_expo
#print axioms B301.lowerPart_tail
#print axioms B301.col_tail_upper
#print axioms B301.col_tail_lower
#print axioms B301.gaussian_E1
#print axioms B301.gaussian_nash_of_E2
#print axioms B301.exists_gaussianMatrix
