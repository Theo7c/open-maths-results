import SketchReal.Main
import SketchReal.Full
import SketchReal.GenNys

/-! Restatement of the results without abbreviations, non-vacuity checks and axioms. -/

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder

namespace SketchReal

/-- The real case written out in full for `n = r = 3`, `ℓ = 2`, `q = 0`, constant `1/3`. -/
example : ¬ ∀ (Θ : Type) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (Ω : Θ → Matrix (Fin 3) (Fin 2) ℝ), Measurable Ω → (∀ᵐ θ ∂P, (Ω θ).rank = 2) →
    ∀ ALG : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Measurable (fun x : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ => ALG x.1 x.2) →
      ENNReal.ofReal (1 / 3) ≤
        ⨆ (H : Matrix (Fin 3) (Fin 3) ℝ) (_ : H.PosSemidef) (_ : H.rank = 3),
          (∫⁻ θ, ENNReal.ofReal (nuclearNorm (H - ALG (Ω θ) (H * Ω θ))) ∂P) /
            ENNReal.ofReal (tailNuc 0 H) := by
  intro hN
  refine not_nystromOptimalAt ℝ 0 2 (by simp [alpha_real]) ?_
  intro Θ _ P _ Ω h1 h2 ALG h3
  refine le_trans (le_of_eq ?_) (hN Θ P Ω h1 h2 ALG h3)
  congr 1
  norm_num [alpha_real]

/-- The real parameters `(n, ℓ, r, q) = (4, 3, 4, 1)` are allowed; the constant there is `2/3`. -/
example : 1 + alpha ℝ < 3 ∧ (3 : ℕ) ≤ 4 ∧
    (((4 : ℕ) - (3 : ℕ) : ℝ) / ((4 : ℕ) - (1 : ℕ))) * (1 + (1 : ℕ) / ((3 : ℕ) - (1 : ℕ) - alpha ℝ)) =
      2 / 3 := by
  norm_num [alpha_real]

/-- The supremum runs over a nonempty set: the identity is admissible. -/
example (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef ∧
    (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := ⟨PosSemidef.one, by simp⟩

/-- The error divided by is positive for every admissible `H`, so no quotient is degenerate. -/
theorem tailNuc_pos {𝕜 : Type} [RCLike 𝕜] {q k : ℕ} (h : q < k + 1)
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) (hH : H.PosSemidef) (hr : H.rank = k + 1) :
    0 < tailNuc q H := by
  obtain ⟨m, hk⟩ : ∃ m, q + m = k + 1 := ⟨k + 1 - q, by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨U, l, hU, hU', rfl, hl⟩ := exists_diag hk hm H (posDef_of_rank H hH hr)
  exact (Finset.sum_pos (fun j _ => hl.pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).trans_le
    (tail_ge hk U hU' hl)

/-- Sanity check of `nuclearNorm`: at least the trace of the identity. -/
example (n : ℕ) : (n : ℝ) ≤ nuclearNorm (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have := compress_le (1 : Matrix (Fin n) (Fin n) ℝ) 1 (by simp) (by simp)
  simpa using this

/-! ### The exact list for part (c), and part (d) -/

/-- The exact list over `ℝ`, with the definition of `NystromOptimalAt` written out. -/
example (n l r q : ℕ) (hq : q + 1 < l) (hlr : l ≤ r) (hrn : r ≤ n) :
    (∀ (Θ : Type) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
      (Ω : Θ → Matrix (Fin n) (Fin l) ℝ), Measurable Ω → (∀ᵐ θ ∂P, (Ω θ).rank = l) →
      ∀ ALG : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin n) ℝ,
        Measurable (fun x : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin l) ℝ => ALG x.1 x.2) →
        ENNReal.ofReal (((r - l : ℝ) / (r - q)) * (1 + q / (l - q - 1))) ≤
          ⨆ (H : Matrix (Fin n) (Fin n) ℝ) (_ : H.PosSemidef) (_ : H.rank = r),
            (∫⁻ θ, ENNReal.ofReal (nuclearNorm (H - ALG (Ω θ) (H * Ω θ))) ∂P) /
              ENNReal.ofReal (tailNuc q H)) ↔
      (r = l ∨ (q = 0 ∧ 2 * r ≤ n)) := by
  have h := nystrom_iff ℝ (n := n) (l := l) (r := r) (q := q) (by rwa [alpha_real]) hlr hrn
  rw [← h, NystromOptimalAt, alpha_real, Nat.cast_one]

/-- Both sides of the list occur, over `ℝ` and over `ℂ`, also with `r < n`. -/
example : NystromOptimalAt.{0} ℝ 6 2 3 0 ∧ ¬ NystromOptimalAt.{0} ℝ 5 2 3 0 ∧
    NystromOptimalAt.{0} ℝ 5 3 3 1 ∧ ¬ NystromOptimalAt.{0} ℝ 100 3 4 1 := by
  refine ⟨(nystrom_iff ℝ ?_ ?_ ?_).2 ?_, fun h => ?_, (nystrom_iff ℝ ?_ ?_ ?_).2 ?_, fun h => ?_⟩
  all_goals first
    | (have := (nystrom_iff ℝ (by norm_num [alpha_real]) (by norm_num) (by norm_num)).1 h
       norm_num at this)
    | norm_num [alpha_real]

example : NystromOptimalAt.{0} ℂ 4 1 2 0 ∧ ¬ NystromOptimalAt.{0} ℂ 3 1 2 0 := by
  refine ⟨(nystrom_iff ℂ ?_ ?_ ?_).2 ?_, fun h => ?_⟩
  all_goals first
    | (have := (nystrom_iff ℂ (by norm_num [alpha_complex]) (by norm_num) (by norm_num)).1 h
       norm_num at this)
    | norm_num [alpha_complex]

/-- Allowed sizes for part (d): `(d, n, k, ℓ, r, q) = (4, 3, 4, 2, 3, 0)` over `ℝ`. -/
example := genNys_not_optimal ℝ (d := 4) (n := 3) (k := 4) (l := 2) (r := 3) (q := 0)
  (by norm_num [alpha_real]) (by norm_num [alpha_real]) le_rfl (by norm_num) (by norm_num) le_rfl

end SketchReal

#check @SketchReal.not_nystromOptimalAt
#check @SketchReal.fails_for_every_q
#check @SketchReal.partC
#check @SketchReal.partC_pos
#print axioms SketchReal.not_nystromOptimalAt
#print axioms SketchReal.fails_for_every_q
#print axioms SketchReal.partC
#print axioms SketchReal.partC_pos
#print axioms SketchReal.tailNuc_pos
#check @SketchReal.nystrom_iff
#check @SketchReal.nystrom_false
#check @SketchReal.genNys_not_optimal
#print axioms SketchReal.nystrom_iff
#print axioms SketchReal.nystrom_false
#print axioms SketchReal.true_of_eq
#print axioms SketchReal.true_of_zero
#print axioms SketchReal.genNys_not_optimal
#print axioms SketchReal.gnp_eq
#print axioms SketchReal.pinv_spec
