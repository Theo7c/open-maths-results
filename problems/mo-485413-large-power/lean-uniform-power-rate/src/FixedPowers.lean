/-
**(M5)** For each fixed `s ≥ 2` the inequality `tr A^s ≥ ‖A^s‖_F²` fails with probability at most
`exp(-c_s d)` for all large `d`; hence for all `2 ≤ s < S₀` at once.
-/
import Mathlib
import PowerLimits
import McDiarmid
import PowerDiff

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma trBd_outer (y : Fin d → ℝ) : TrBd (vecMulVec (nv y) (nv y)) 1 := fun Y => by
  rw [trace_mul_comm, qf_eq_trace, one_mul]
  by_cases h : y = 0
  · subst h; simp [nv_zero, qf]
  · exact abs_qf_le Y (nv_dot h)

/-- **Changing one column changes the product by trace norm at most two.** -/
lemma pp_diff (x : Fin d → Fin d → ℝ) (j : Fin d) (y : Fin d → ℝ) (n : ℕ) :
    TrBd (pp (Function.update x j y) n - pp x n) 2 := by
  have hz : TrBd (0 : Mat) 2 := fun Y => by
    rw [Matrix.zero_mul, trace_zero, abs_zero]; positivity
  induction n with
  | zero => simpa [pp] using hz
  | succ n ih =>
    rcases lt_trichotomy n (j : ℕ) with h | h | h
    · rw [pp_update x j y (by omega : n + 1 ≤ j), sub_self]; exact hz
    · rw [pp, pp, pp_update x j y h.le, ← Matrix.sub_mul]
      have e : ∀ P Q : Mat, (1 - P) - (1 - Q) = Q + (-1 : ℝ) • P := fun P Q => by
        rw [neg_one_smul]; abel
      rw [e]
      have h1 := (trBd_outer (colN x n)).add
        ((trBd_outer (colN (Function.update x j y) n)).smul (-1))
      refine (h1.mul_right (by norm_num) (pp x n)).mono ?_
      have := norm_pp_le x n
      norm_num; linarith
    · rw [pp, pp, colN_update x j y (by omega), ← Matrix.mul_sub]
      refine (ih.mul_left (by norm_num) _).mono ?_
      have := norm_proj_le (colN x n)
      linarith

lemma pow_diff {A B : Mat} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (h : TrBd (A - B) 2) (s : ℕ) :
    TrBd (A ^ s - B ^ s) (2 * s) := by
  induction s with
  | zero => intro Y; simp
  | succ s ih =>
    have e : A ^ (s + 1) - B ^ (s + 1) = A ^ s * (A - B) + (A ^ s - B ^ s) * B := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    refine ((h.mul_left (by norm_num) (A ^ s)).add (ih.mul_right (by positivity) B)).mono ?_
    have h1 := norm_pow_le_one hA s
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- The normalised failure functional: positive exactly when `‖A^s‖_F² > tr A^s`. -/
noncomputable def defect (s : ℕ) (x : Fin d → Fin d → ℝ) : ℝ :=
  ntr (pp x d ^ s * (pp x d)ᵀ ^ s) - ntr (pp x d ^ s)

lemma ntr_le_of_trBd {M : Mat} {τ : ℝ} (h : TrBd M τ) (hτ : 0 ≤ τ) : |ntr M| ≤ τ / d := by
  rw [ntr, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  gcongr
  exact h.abs_trace_le hτ

lemma defect_bd (s : ℕ) : BD (6 * s / d) 2 (defect (d := d) s) where
  meas := (m_ntr ((em_pow (em_pp d) s).mul (em_pow (em_pp d).tr s))).sub
    (m_ntr (em_pow (em_pp d) s))
  bdd x := by
    have h1 := norm_pp_le x d
    have h2 : ‖(pp x d)ᵀ‖ ≤ 1 := by rwa [norm_transpose']
    have h3 := norm_pow_le_one h1 s
    have h4 := norm_pow_le_one h2 s
    refine (abs_sub _ _).trans ?_
    have h5 : |ntr (pp x d ^ s * (pp x d)ᵀ ^ s)| ≤ 1 := (abs_ntr_le _).trans
      ((norm_mul_le _ _).trans (by
        calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h3 h4 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1))
    linarith [(abs_ntr_le (pp x d ^ s)).trans h3]
  diff x j y := by
    set A := pp (Function.update x j y) d
    set B := pp x d
    have hA : ‖A‖ ≤ 1 := norm_pp_le _ d
    have hB : ‖B‖ ≤ 1 := norm_pp_le _ d
    have hAt : ‖Aᵀ‖ ≤ 1 := by rwa [norm_transpose']
    have h := pow_diff hA hB (pp_diff x j y d) s
    have hs : (0 : ℝ) ≤ 2 * s := by positivity
    have k1 := ntr_le_of_trBd h hs
    have k2 := ntr_le_of_trBd ((h.mul_right hs (Aᵀ ^ s)).mono (mul_le_of_le_one_left hs
      (norm_pow_le_one hAt s))) hs
    have k3 := ntr_le_of_trBd ((h.mul_right hs ((B ^ s)ᵀ)).mono (mul_le_of_le_one_left hs
      (by rw [norm_transpose']; exact norm_pow_le_one hB s))) hs
    have e : ntr (B ^ s * (Aᵀ ^ s - Bᵀ ^ s)) = ntr ((A ^ s - B ^ s) * (B ^ s)ᵀ) := by
      rw [ntr, ntr, ← trace_transpose, transpose_mul, transpose_sub, transpose_pow, transpose_pow,
        transpose_transpose, transpose_transpose]
    have e2 : defect s (Function.update x j y) - defect s x
        = ntr ((A ^ s - B ^ s) * Aᵀ ^ s) + ntr (B ^ s * (Aᵀ ^ s - Bᵀ ^ s)) - ntr (A ^ s - B ^ s) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ntr_sub, ntr_sub, ntr_sub]
      change ntr (A ^ s * Aᵀ ^ s) - ntr (A ^ s) - (ntr (B ^ s * Bᵀ ^ s) - ntr (B ^ s)) = _
      ring
    rw [e2, e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k2 k3)) k1).trans
      (le_of_eq (by ring)))

lemma defect_le_iff (hd : 0 < d) (s : ℕ) (x : Fin d → Fin d → ℝ) :
    frobSq (projProduct (mat x) ^ s) ≤ (projProduct (mat x) ^ s).trace ↔ defect s x ≤ 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [defect, ntr, ntr, pp_eq, frobSq_eq_trace, transpose_pow, trace_mul_comm, sub_nonpos,
    div_le_div_iff_of_pos_right hd0]

/-- **(M5)**: `P(E_s) ≤ exp(-c_s d)` for every fixed `s ≥ 2` and all `d ≥ d(s)`. -/
theorem gaussian_fixed_power {s : ℕ} (hs : 2 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (d : ℕ), d₀ ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
        P {ω | ¬ frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
          ≤ ENNReal.ofReal (Real.exp (-(c * d))) := by
  have hg := limB_lt_limA hs
  set g : ℝ := (limA s - limB s) / 2 with hgdef
  have hg0 : 0 < g := by rw [hgdef]; linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  obtain ⟨d₁, h1⟩ := eventually_atTop.1 ((margin_tendsto s).eventually
    (lt_mem_nhds (show g < limA s - limB s by rw [hgdef]; linarith)))
  refine ⟨g ^ 2 / (72 * s ^ 2), by positivity, max d₁ 1, fun d hd Ω _ P _ X hX => ?_⟩
  have hd1 : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h2 := h1 d (by omega)
  have h3 : ∫ z, defect s z ∂colLaw d ≤ -g := by
    have : ∫ z, defect s z ∂colLaw d
        = -∫ z, (ntr (pp z d ^ s) - ntr (pp z d ^ s * (pp z d)ᵀ ^ s)) ∂colLaw d := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun z => by simp [defect])
    rw [this]; linarith
  refine (gaussian_transfer hX fun M : Matrix (Fin d) (Fin d) ℝ =>
    frobSq (projProduct M ^ s) ≤ (projProduct M ^ s).trace).trans ?_
  refine (measure_mono fun z hz => ?_).trans ((bounded_differences (ν := gv d) (defect_bd (d := d) s)
    (by positivity) hd1 hg0.le).trans (le_of_eq ?_))
  · have hz' : ¬ defect s z ≤ 0 := fun h => hz ((defect_le_iff hd1 s z).2 h)
    change g ≤ defect s z - ∫ z, defect s z ∂colLaw d
    linarith [not_le.1 hz']
  · rw [ex]; congr 3; field_simp; ring

/-- The finite range `2 ≤ s < S₀` of section 8: one constant for the whole range. -/
theorem gaussian_small_powers (S₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (d : ℕ), d₀ ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
        P {ω | ¬ ∀ s : ℕ, 2 ≤ s → s < S₀ →
            frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
          ≤ ENNReal.ofReal (S₀ * Real.exp (-(c * d))) := by
  induction S₀ with
  | zero => exact ⟨1, one_pos, 0, fun d _ Ω _ P _ X _ => by simp⟩
  | succ S ih =>
    obtain ⟨c, hc, d₀, h⟩ := ih
    rcases Nat.lt_or_ge S 2 with hS | hS
    · refine ⟨c, hc, d₀, fun d _ Ω _ P _ X _ => ?_⟩
      have : {ω | ¬ ∀ s : ℕ, 2 ≤ s → s < S + 1 →
            frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro s h1 h2; omega
      rw [this]; simp
    obtain ⟨c', hc', d₁, h'⟩ := gaussian_fixed_power hS
    refine ⟨min c c', lt_min hc hc', max d₀ d₁, fun d hd Ω _ P _ X hX => ?_⟩
    have h1 := h d (by omega) hX
    have h2 := h' d (by omega) hX
    calc _ ≤ P ({ω | ¬ ∀ s : ℕ, 2 ≤ s → s < S →
            frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
          ∪ {ω | ¬ frobSq (projProduct (X ω) ^ S) ≤ (projProduct (X ω) ^ S).trace}) := by
          refine measure_mono fun ω hω => ?_
          by_contra hn
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
          refine hω fun s a b => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | b
          · exact hn.1 s a b
          · subst b; exact hn.2
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 h2)
      _ ≤ ENNReal.ofReal (S * Real.exp (-(min c c' * d)))
          + ENNReal.ofReal (Real.exp (-(min c c' * d))) := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; push_cast; ring

end B301

#print axioms B301.gaussian_fixed_power
#print axioms B301.gaussian_small_powers
