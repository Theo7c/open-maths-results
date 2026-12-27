/-
Small-ball probabilities for (E2): a Gaussian vector is rarely close to the span of few other
vectors, and a cascade of such events has a Gaussian-type (exponent quadratic in `l`) bound.
-/
import Mathlib
import GaussianTools

set_option autoImplicit false

namespace B301

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {d n : ℕ}

/-- `z` is within squared distance `ρ` of a linear combination of the `y_i`. -/
def Near (ρ : ℝ) (z : Fin d → ℝ) (y : Fin n → Fin d → ℝ) : Prop :=
  ∃ c : Fin n → ℝ, (z - ∑ i, c i • y i) ⬝ᵥ (z - ∑ i, c i • y i) < ρ

/-- Some column is near the span of the others; remove it; repeat `l` times. -/
def Cascade (ρ : ℝ) : (l n : ℕ) → Set (Fin n → Fin d → ℝ)
  | 0, _ => Set.univ
  | _ + 1, 0 => ∅
  | l + 1, n + 1 => ⋃ j : Fin (n + 1), {x | Near ρ (x j) (fun i => x (j.succAbove i)) ∧
      (fun i => x (j.succAbove i)) ∈ Cascade ρ l n}

lemma isOpen_near (ρ : ℝ) :
    IsOpen {p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) | Near ρ p.1 p.2} := by
  have : {p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) | Near ρ p.1 p.2}
      = ⋃ c : Fin n → ℝ, {p | (p.1 - ∑ i, c i • p.2 i) ⬝ᵥ (p.1 - ∑ i, c i • p.2 i) < ρ} := by
    ext p; simp [Near]
  rw [this]
  exact isOpen_iUnion fun c => isOpen_lt (by unfold dotProduct; fun_prop) continuous_const

lemma isOpen_cascade (ρ : ℝ) : ∀ l n : ℕ, IsOpen (Cascade (d := d) ρ l n)
  | 0, _ => isOpen_univ
  | _ + 1, 0 => isOpen_empty
  | l + 1, n + 1 => by
    refine isOpen_iUnion fun j => IsOpen.inter ?_ ?_
    · exact (isOpen_near ρ).preimage
        (f := fun x : Fin (n + 1) → Fin d → ℝ => (x j, fun i => x (j.succAbove i))) (by fun_prop)
    · exact (isOpen_cascade ρ l n).preimage
        (f := fun x : Fin (n + 1) → Fin d → ℝ => fun i => x (j.succAbove i)) (by fun_prop)

/-- Orthonormal vectors orthogonal to `n ≤ d - m` given vectors, completed to a basis. -/
lemma exists_adapted_basis (y : Fin n → Eu d) {m : ℕ} (h : n + m ≤ d) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (Eu d), ∀ i : Fin d, (i : ℕ) < m → ∀ j, ⟪b i, y j⟫ = 0 := by
  set S := Submodule.span ℝ (Set.range y)
  have h1 : Module.finrank ℝ S ≤ n :=
    (finrank_range_le_card (R := ℝ) y).trans (by simp)
  have h2 : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
    simpa using S.finrank_add_finrank_orthogonal
  have hm : m ≤ Module.finrank ℝ Sᗮ := by omega
  let o := stdOrthonormalBasis ℝ Sᗮ
  let v : Fin d → Eu d := fun i => if hi : (i : ℕ) < m then (o ⟨i, hi.trans_le hm⟩ : Eu d) else 0
  have hv : Orthonormal ℝ (Set.domRestrict {i : Fin d | (i : ℕ) < m} v) := by
    have h3 : Orthonormal ℝ fun i : {i : Fin d | (i : ℕ) < m} =>
        ((o ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Sᗮ) : Eu d) := by
      refine (o.orthonormal.comp (fun i : {i : Fin d | (i : ℕ) < m} =>
        (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin _)) ?_).comp_linearIsometry Sᗮ.subtypeₗᵢ
      intro a b hab
      exact Subtype.ext (Fin.ext (by simpa using hab))
    convert h3 using 1
    funext i
    have : (i.1 : ℕ) < m := i.2
    change v i.1 = _
    simp only [v, this, dite_true]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, fun i hi j => ?_⟩
  rw [hb i hi]
  simp only [v, hi, dite_true]
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j))
    (o ⟨i, hi.trans_le hm⟩).2

lemma lint_partial_sq {θ : ℝ} (hθ : θ < 1 / 2) (b : OrthonormalBasis (Fin d) ℝ (Eu d)) {m : ℕ}
    (hm : m ≤ d) :
    ∫⁻ z, ex (θ * ∑ i : Fin d, if (i : ℕ) < m then ⟪b i, WithLp.toLp 2 z⟫ ^ 2 else 0) ∂gv d
      = ENNReal.ofReal (√(1 - 2 * θ))⁻¹ ^ m := by
  let F : Eu d → ℝ≥0∞ := fun w => ex (θ * ∑ i : Fin d, if (i : ℕ) < m then ⟪b i, w⟫ ^ 2 else 0)
  have hF : Measurable F := by
    refine measurable_ex.comp (Continuous.measurable (continuous_const.mul
      (continuous_finsetSum _ fun i _ => ?_)))
    split_ifs <;> fun_prop
  have h1 : ∫⁻ z, F (WithLp.toLp 2 z) ∂gv d = ∫⁻ w, F w ∂stdGaussian (Eu d) := by
    rw [← map_pi_eq_stdGaussian, lintegral_map hF (by fun_prop)]
  have h2 : ∫⁻ w, F w ∂stdGaussian (Eu d) = ∫⁻ x, F (∑ i, x i • b i) ∂gv d := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map hF (by fun_prop)]
  have h3 : ∀ x : Fin d → ℝ, F (∑ i, x i • b i)
      = ∏ i : Fin d, (if (i : ℕ) < m then ex (θ * x i ^ 2) else 1) := by
    intro x
    have : ∀ i, ⟪b i, ∑ j, x j • b j⟫ = x i := fun i => by
      rw [b.orthonormal.inner_right_fintype]
    simp only [F, this, Finset.mul_sum, ex_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [ex_zero]
  change ∫⁻ z, F (WithLp.toLp 2 z) ∂gv d = _
  rw [h1, h2]
  simp_rw [h3]
  rw [lint_pi_prod (gaussianReal 0 1)
    (fun (i : Fin d) y => if (i : ℕ) < m then ex (θ * y ^ 2) else 1)
    fun i => by split_ifs <;> fun_prop]
  have h4 : ∀ i : Fin d, ∫⁻ y, (if (i : ℕ) < m then ex (θ * y ^ 2) else 1) ∂gaussianReal 0 1
      = if (i : ℕ) < m then ENNReal.ofReal (√(1 - 2 * θ))⁻¹ else 1 := by
    intro i
    split_ifs
    · exact lint_sq hθ
    · simp
  simp_rw [h4]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.univ.filter fun i : Fin d => (i : ℕ) < m).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right hm]
  exact this

/-- A Gaussian vector is near the span of `n ≤ d - m` fixed vectors with probability at most
`exp(θρ - Λm)`, `θ = (exp(2Λ)-1)/2`. -/
lemma near_prob_gen (y : Fin n → Fin d → ℝ) {m : ℕ} (h : n + m ≤ d) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    gv d {z | Near ρ z y} ≤ ex ((Real.exp (2 * L) - 1) / 2 * ρ - L * m) := by
  obtain ⟨b, hb⟩ := exists_adapted_basis (fun i => WithLp.toLp 2 (y i)) h
  set θ : ℝ := (Real.exp (2 * L) - 1) / 2 with hθ
  have hθ0 : 0 ≤ θ := by
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * L)
    rw [hθ]; linarith
  have hq : (√(1 - 2 * (-θ)))⁻¹ = Real.exp (-L) := by
    have : 1 - 2 * (-θ) = Real.exp L ^ 2 := by
      rw [← Real.exp_nat_mul, hθ]; push_cast; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg]
  let F : (Fin d → ℝ) → ℝ≥0∞ := fun z =>
    ex (-θ * ∑ i : Fin d, if (i : ℕ) < m then ⟪b i, WithLp.toLp 2 z⟫ ^ 2 else 0)
  have hF : Measurable F := by
    refine measurable_ex.comp (Continuous.measurable (continuous_const.mul
      (continuous_finsetSum _ fun i _ => ?_)))
    split_ifs <;> fun_prop
  have hup : ∫⁻ z, F z ∂gv d ≤ ENNReal.ofReal (Real.exp (-(L * m))) * 1 := by
    rw [lint_partial_sq (by linarith) b (by omega), mul_one, ← ENNReal.ofReal_pow (by positivity),
      hq, ← Real.exp_nat_mul]
    exact (congrArg (fun t => ENNReal.ofReal (Real.exp t)) (by ring)).le
  refine (markov_ball _ hF.aemeasurable one_ne_zero ENNReal.one_ne_top
    (Real.exp_pos (-(θ * ρ))) hup fun z hz => ?_).trans (le_of_eq ?_)
  · obtain ⟨c, hc⟩ := hz
    rw [mul_one]
    refine ex_mono ?_
    set w : Eu d := WithLp.toLp 2 (z - ∑ i, c i • y i)
    have hw : ‖w‖ ^ 2 < ρ := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [w, dotProduct, sq] using hc
    have e : ∀ i : Fin d, (i : ℕ) < m → ⟪b i, WithLp.toLp 2 z⟫ = ⟪b i, w⟫ := by
      intro i hi
      have : w = WithLp.toLp 2 z - ∑ j, c j • WithLp.toLp 2 (y j) := by
        simp [w, WithLp.toLp_sub, WithLp.toLp_sum, WithLp.toLp_smul]
      rw [this, inner_sub_right, inner_sum]
      simp [inner_smul_right, hb i hi]
    have h1 : (∑ i : Fin d, if (i : ℕ) < m then ⟪b i, WithLp.toLp 2 z⟫ ^ 2 else 0) ≤ ‖w‖ ^ 2 := by
      rw [← b.sum_sq_inner_right w]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · rw [e i hi]
      · exact sq_nonneg _
    nlinarith
  · rw [← Real.exp_sub, ex]; congr 2; ring

/-- The case `Λ = 4`. -/
lemma near_prob (y : Fin n → Fin d → ℝ) {m : ℕ} (h : n + m ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gv d {z | Near ρ z y} ≤ ex (1491 * ρ - 4 * m) := by
  refine (near_prob_gen y h ρ (by norm_num : (0 : ℝ) ≤ 4)).trans (ex_mono ?_)
  have h1 : Real.exp (2 * 4) ≤ 2983 := by
    have e : Real.exp (2 * 4) = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 8).trans (by norm_num)
  generalize Real.exp (2 * 4) = e at h1 ⊢
  nlinarith

/-- **Cascade bound**: `l` successive near-dependencies among `n = d - q` Gaussian columns. -/
theorem cascade_prob (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ l n q : ℕ, n + q = d →
    (Measure.pi fun _ : Fin n => gv d) (Cascade ρ l n)
      ≤ ex (l * (Real.log d + 1491 * ρ) - 4 * l * q - 2 * l * (l + 1))
  | 0, n, q, _ => by simp [Cascade, ex_zero]
  | l + 1, 0, q, _ => by simp [Cascade]
  | l + 1, n + 1, q, h => by
    have ih := cascade_prob hd hρ l n (q + 1) (by omega)
    set C : Set (Fin n → Fin d → ℝ) := Cascade ρ l n
    have hC : MeasurableSet C := (isOpen_cascade ρ l n).measurableSet
    have hj : ∀ j : Fin (n + 1), (Measure.pi fun _ : Fin (n + 1) => gv d)
        {x | Near ρ (x j) (fun i => x (j.succAbove i)) ∧ (fun i => x (j.succAbove i)) ∈ C}
        ≤ ex (1491 * ρ - 4 * (q + 1 : ℕ)) * (Measure.pi fun _ : Fin n => gv d) C := by
      intro j
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gv d) j
      set A : Set ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) := {p | Near ρ p.1 p.2 ∧ p.2 ∈ C}
      have hA : MeasurableSet A := (isOpen_near ρ).measurableSet.inter (measurable_snd hC)
      have e := hmp.measure_preimage hA.nullMeasurableSet
      calc _ = ((gv d).prod (Measure.pi fun _ : Fin n => gv d)) A := e
        _ = ∫⁻ y, gv d ((fun z => (z, y)) ⁻¹' A) ∂(Measure.pi fun _ : Fin n => gv d) :=
            Measure.prod_apply_symm hA
        _ ≤ ∫⁻ y, C.indicator (fun _ => ex (1491 * ρ - 4 * (q + 1 : ℕ))) y
              ∂(Measure.pi fun _ : Fin n => gv d) := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ C
            · rw [Set.indicator_of_mem hy]
              refine (measure_mono fun z hz => ?_).trans (near_prob y (m := q + 1) (by omega) hρ)
              exact hz.1
            · rw [Set.indicator_of_notMem hy]
              refine (measure_mono_null (fun z hz => ?_) measure_empty).le
              exact hy hz.2
        _ = _ := lintegral_indicator_const hC _
    have hn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ ex (Real.log d) := by
      rw [ex, Real.exp_log (by exact_mod_cast hd), ENNReal.ofReal_natCast]
      exact_mod_cast (by omega : n + 1 ≤ d)
    calc _ ≤ ∑ j : Fin (n + 1), (Measure.pi fun _ : Fin (n + 1) => gv d)
          {x | Near ρ (x j) (fun i => x (j.succAbove i)) ∧ (fun i => x (j.succAbove i)) ∈ C} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin (n + 1), ex (1491 * ρ - 4 * (q + 1 : ℕ))
            * (Measure.pi fun _ : Fin n => gv d) C := Finset.sum_le_sum fun j _ => hj j
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * (ex (1491 * ρ - 4 * (q + 1 : ℕ))
            * (Measure.pi fun _ : Fin n => gv d) C) := by simp
      _ ≤ ex (Real.log d) * (ex (1491 * ρ - 4 * (q + 1 : ℕ))
            * ex (l * (Real.log d + 1491 * ρ) - 4 * l * (q + 1 : ℕ) - 2 * l * (l + 1))) := by
          gcongr
      _ = _ := by
          rw [← ex_add, ← ex_add]; congr 1; push_cast; ring

end B301

#print axioms B301.cascade_prob
