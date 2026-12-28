import DENSQ2.Integers

/-! # The standard interval satisfies (B1), so Theorem 1(b) is not vacuous -/

namespace DENSQ2
open Set Filter Topology
open scoped ENNReal

/-- `[-1, 1]` in `R^1`. -/
def interval : Set (Fin 1 → ℝ) := {b | |b 0| ≤ 1}

lemma inBox_interval {r : ℚ} (hr : r ≠ 0) :
    inBox univ interval r = (fun (t : ℤ) (_ : Fin 1) => t) '' (Finset.Icc (-⌊|r|⌋) ⌊|r|⌋) := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  ext x
  simp only [inBox, interval, mem_ofPred_eq, mem_univ, true_and, mem_image, Finset.mem_coe,
    Finset.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨x 0, ?_, by ext m; rw [Subsingleton.elim m 0]⟩
    have h1 : |(x 0 : ℝ)| ≤ |(r:ℝ)| := by
      rw [h 0, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
    exact Int.le_floor.2 (by exact_mod_cast h1)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => t / r, ?_, fun m => by field_simp⟩
    have h1 : ((|t| : ℤ) : ℚ) ≤ |r| := Int.le_floor.1 ht
    have h2 : |(t : ℝ)| ≤ |(r:ℝ)| := by exact_mod_cast h1
    rw [abs_div]
    exact div_le_one_of_le₀ h2 (abs_nonneg _)

lemma b1_interval : B1 interval := by
  refine ⟨2, by norm_num, ?_⟩
  have h : Tendsto (fun r : ℚ => |r|) rInf atTop := tendsto_comap
  have hrinf : Tendsto (fun r : ℚ => |(r:ℝ)|) rInf atTop := by
    have := (tendsto_ratCast_atTop_iff (R := ℝ)).2 h
    simpa using this
  have h1 : Tendsto (fun y : ℝ => 2 * ((⌊y⌋₊ : ℝ) / y) + y⁻¹) atTop (𝓝 2) := by
    simpa using ((tendsto_nat_floor_div_atTop (R := ℝ)).const_mul 2).add tendsto_inv_atTop_zero
  refine (h1.comp hrinf).congr' ?_
  filter_upwards [h.eventually_ge_atTop 1] with r hr
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr0
  have hinj : Function.Injective (fun (t : ℤ) (_ : Fin 1) => t) := fun a b h => congrFun h 0
  have hf0 : 0 ≤ ⌊|r|⌋ := Int.floor_nonneg.2 (abs_nonneg r)
  rw [inBox_interval hr0, ncard_image_of_injective _ hinj, ncard_coe_finset, Int.card_Icc]
  have hfl : ((⌊|(r:ℝ)|⌋₊ : ℕ) : ℤ) = ⌊|r|⌋ := by
    rw [Int.natCast_floor_eq_floor (abs_nonneg _)]
    exact_mod_cast Rat.floor_cast (α := ℝ) |r|
  have hc : (((⌊|r|⌋ + 1 - -⌊|r|⌋).toNat : ℕ) : ℝ) = 2 * (⌊|(r:ℝ)|⌋₊ : ℝ) + 1 := by
    have : (((⌊|r|⌋ + 1 - -⌊|r|⌋).toNat : ℕ) : ℤ) = 2 * (⌊|(r:ℝ)|⌋₊ : ℤ) + 1 := by
      rw [hfl]; omega
    exact_mod_cast this
  rw [hc]
  simp only [Function.comp]
  field_simp

/-- The answer to (Q2) over `Z` in one line: a closed, openly Eulerian subset of `Z` of
asymptotic density 0 (counting in `[-|r|, |r|]`) whose closure has measure at least `1 - ε`. -/
theorem answer_Z (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ∃ X : Set (Fin 1 → ℤ),
    IsClosedIn Zp X ∧ OpenlyEulerian Zp X ∧ ENNReal.ofReal (1 - ε) ≤ haar Zp (hat Zp X) ∧
    HasDensity X interval 0 := by
  obtain ⟨X, h2, h3, h4, h5⟩ := theorem1bZ 1 le_rfl ε h0 h1
  refine ⟨X, h2, h3, h4, (h5 interval ?_).2 b1_interval⟩
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset fun b hb => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro m; rw [Subsingleton.elim m 0]; exact hb

end DENSQ2
