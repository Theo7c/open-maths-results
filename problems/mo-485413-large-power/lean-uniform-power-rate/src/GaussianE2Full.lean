/-
The lower half of (E2) of Lemma 1 in `../uniform-in-s-theorem-v2-20261226.md` exactly as stated:
for every `ε > 0` there is `c_ε > 0` with `g_k ≥ c_ε k²/d²` for all `1 ≤ k ≤ d` at once, outside
probability `ε`, for every `d ≥ 1`. Then (3c) with no event assumed.
-/
import Mathlib
import GaussianE2
import Spread

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- A small `g_{k+1}` gives a slow subspace of dimension `k + 1`. -/
lemma slow_of_small (hd : 0 < d) (x : Fin d → Fin d → ℝ) (k : Fin d) {c₁ : ℝ}
    (h : gEig ((1 / √d : ℝ) • mat x) k < c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) :
    x ∈ Slow (c₁ * ((k : ℝ) + 1) ^ 2 / d) (((k : ℕ) + 1) / 2) (((k : ℕ) + 2) / 2) d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨E, h1, h2⟩ := exists_low_subspace ((1 / √d : ℝ) • mat x) k
  refine ⟨E, by omega, fun u hu => ?_⟩
  have h4 := h2 u hu
  have hs : (1 / √d : ℝ) * (1 / √d) = 1 / d := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hd0.le, one_mul]
  rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs,
    mat_mulVec, one_div, inv_mul_le_iff₀ hd0] at h4
  refine h4.trans ?_
  calc (d : ℝ) * (gEig ((1 / √d : ℝ) • mat x) k * ‖u‖ ^ 2)
      ≤ d * (c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 * ‖u‖ ^ 2) := by gcongr
    _ = _ := by field_simp

lemma log_twelve : Real.log 12 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- One eigenvalue: `P(g_k < t⁴ k²/(4e⁸d²)) ≤ t^k`. -/
lemma single_eig_prob (hd : 0 < d) (k : Fin d) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) :
    colLaw d {x | gEig ((1 / √d : ℝ) • mat x) k
        < t ^ 4 / (4 * Real.exp 8) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
      ≤ ENNReal.ofReal (t ^ ((k : ℕ) + 1)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht
  set c₁ := t ^ 4 / (4 * Real.exp 8)
  have hc₁ : 0 < c₁ := by positivity
  set L := 4 - 2 * Real.log t
  have hL : 0 ≤ L := by simp only [L]; linarith
  have hexp : Real.exp (2 * L) = Real.exp 8 / t ^ 4 := by
    have : 2 * L = 8 - (4 : ℕ) * Real.log t := by simp only [L]; push_cast; ring
    rw [this, Real.exp_sub, Real.exp_nat_mul, Real.exp_log ht0]
  have hcθ : Real.exp (2 * L) * c₁ = 1 / 4 := by
    rw [hexp]; simp only [c₁]
    have := Real.exp_pos 8
    field_simp
  set K : ℝ := (k : ℝ) + 1
  have hK : 0 < K := by positivity
  have hρ : c₁ * K ^ 2 / d * (2 * d / ((((k : ℕ) + 1) / 2 : ℕ) + 1)) < 4 * c₁ * K := by
    have h3 : K < 2 * ((((k : ℕ) + 1) / 2 : ℕ) + 1 : ℝ) := by
      simp only [K]
      exact_mod_cast (by omega : (k : ℕ) + 1 < 2 * (((k : ℕ) + 1) / 2 + 1))
    set r1 : ℝ := (((k : ℕ) + 1) / 2 : ℕ) + 1
    have hr1 : 0 < r1 := by positivity
    have e : c₁ * K ^ 2 / d * (2 * d / r1) = 2 * (c₁ * K) * K / r1 := by field_simp
    rw [e, div_lt_iff₀ hr1]
    have := mul_lt_mul_of_pos_left h3 (by positivity : 0 < 2 * (c₁ * K))
    linarith
  refine (measure_mono fun x hx => slow_of_small hd x k hx).trans
    ((slow_prob (by positivity) hL hρ _ d 0 (by omega)).trans ?_)
  set l : ℕ := ((k : ℕ) + 2) / 2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ ((k : ℕ) + 2) / 2)
  have hl2 : K ≤ 2 * l := by
    simp only [K]
    exact_mod_cast (by omega : (k : ℕ) + 1 ≤ 2 * (((k : ℕ) + 2) / 2))
  have e : ENNReal.ofReal (t ^ ((k : ℕ) + 1)) = ex (K * Real.log t) := by
    have : K * Real.log t = ((k : ℕ) + 1 : ℕ) * Real.log t := by simp only [K]; push_cast; ring
    rw [ex, this, Real.exp_nat_mul, Real.exp_log ht0]
  rw [e]
  refine ex_mono ?_
  have h1 : (Real.exp (2 * L) - 1) / 2 * (4 * c₁ * K) ≤ l := by
    have e1 : (Real.exp (2 * L) - 1) / 2 * (4 * c₁ * K)
        = 2 * K * (Real.exp (2 * L) * c₁) - 2 * (c₁ * K) := by ring
    rw [e1, hcθ]
    have : 0 < c₁ * K := by positivity
    linarith
  have h2 : (l : ℝ) * (Real.log 12 + (Real.exp (2 * L) - 1) / 2 * (4 * c₁ * K)) ≤ l * (3 + l) :=
    mul_le_mul_of_nonneg_left (add_le_add log_twelve h1) (by linarith)
  have h3 : (l : ℝ) * (l + 1) * Real.log t ≤ 2 * l * Real.log t :=
    mul_le_mul_of_nonpos_right (by nlinarith) hlog
  have h4 : 2 * (l : ℝ) * Real.log t ≤ K * Real.log t := mul_le_mul_of_nonpos_right hl2 hlog
  have h5 : L * l * (l + 1) / 2 = 2 * (l * (l + 1)) - l * (l + 1) * Real.log t := by
    simp only [L]; ring
  rw [h5]
  push_cast
  nlinarith

/-- All eigenvalues at once, columns form. -/
theorem eventE2_full_colLaw (hd : 0 < d) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    colLaw d {x | ¬ EventE2 0 (t ^ 4 / (4 * Real.exp 8)) (mat x)} ≤ ENNReal.ofReal (2 * t) := by
  let A : Fin d → Set (Fin d → Fin d → ℝ) := fun k =>
    {x | gEig ((1 / √d : ℝ) • mat x) k
      < t ^ 4 / (4 * Real.exp 8) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
  have hsub : {x : Fin d → Fin d → ℝ | ¬ EventE2 0 (t ^ 4 / (4 * Real.exp 8)) (mat x)}
      ⊆ ⋃ k, A k := by
    intro x hx
    have hx' : ¬ EventE2 0 (t ^ 4 / (4 * Real.exp 8)) (mat x) := hx
    unfold EventE2 at hx'
    push Not at hx'
    obtain ⟨k, -, h2⟩ := hx'
    exact Set.mem_iUnion.2 ⟨k, h2⟩
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, t ^ (k + 1) ≤ 2 * t - t ^ n * (2 * t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : 0 ≤ t ^ n * (t * (1 - 2 * t)) := by
        have : 0 ≤ 1 - 2 * t := by linarith
        positivity
      rw [pow_succ]
      nlinarith
  calc _ ≤ colLaw d (⋃ k, A k) := measure_mono hsub
    _ ≤ ∑ k, colLaw d (A k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin d, ENNReal.ofReal (t ^ ((k : ℕ) + 1)) :=
        Finset.sum_le_sum fun k _ => single_eig_prob hd k ht0 (by linarith)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range d, t ^ (k + 1)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
          Fin.sum_univ_eq_sum_range fun k => t ^ (k + 1)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((hsum d).trans (by
        have : 0 ≤ t ^ d * (2 * t) := by positivity
        linarith))

section RandomMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **(E2), lower half, all `1 ≤ k ≤ d`, explicit.** For `0 < ε ≤ 1` and every `d ≥ 1`,
`g_k ≥ c_ε k²/d²` for all `k` at once outside probability `ε`, `c_ε = ε⁴/(64 e⁸)`. -/
theorem gaussian_E2_full {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 0 < d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    P {ω | ¬ EventE2 0 (ε ^ 4 / (64 * Real.exp 8)) (X ω)} ≤ ENNReal.ofReal ε := by
  have h := eventE2_full_colLaw hd (half_pos hε) (by linarith)
  have e : (ε / 2) ^ 4 / (4 * Real.exp 8) = ε ^ 4 / (64 * Real.exp 8) := by
    have := Real.exp_pos 8
    field_simp
    ring
  rw [e, mul_div_cancel₀ _ (two_ne_zero)] at h
  exact (gaussian_transfer hX _).trans h

/-- **(3c) for Gaussian matrices, no event assumed.** For `d ≥ 22000` and `0 < ε ≤ 1`, outside
probability `5 exp(-d/200) + ε`, for every `m ≥ 1` at once,
`‖A^m‖_F², ‖A₀^m‖_F² ≤ C_ε d/√m`. -/
theorem gaussian_nash_full {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    P {ω | ¬ ∀ m : ℕ, 1 ≤ m →
        frobSq (projProduct (X ω) ^ m)
            ≤ 2 * √2 * (6 + 41) / √(ε ^ 4 / (64 * Real.exp 8)) * (d / √m) ∧
          frobSq (symA ((1 / √d : ℝ) • X ω) ^ m)
            ≤ 2 * √2 * (6 + 41) / √(ε ^ 4 / (64 * Real.exp 8)) * (d / √m)}
      ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ)) + ε) := by
  rw [ENNReal.ofReal_add (by positivity) hε.le]
  refine (measure_mono (t := {ω | ¬ EventE1 41 (X ω)}
      ∪ {ω | ¬ EventE2 0 (ε ^ 4 / (64 * Real.exp 8)) (X ω)}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans
      (add_le_add (gaussian_E1 hX hd) (gaussian_E2_full hX (by omega) hε hε1)))
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  obtain ⟨h1, h2⟩ := hn
  refine hω fun m hm => ?_
  have hc : (1 / √d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  simpa using paper_nash (X ω) hc le_rfl (by positivity) (fun i => (h1.2.2 i).1) h1.1 h1.2.1 h2 hm

end RandomMatrix

end B301

#print axioms B301.gaussian_E2_full
#print axioms B301.gaussian_nash_full
