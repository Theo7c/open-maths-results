/-
M5, step 1: a bounded differences inequality for independent, identically distributed coordinates,
with the crude constant `exp(-t²/(2nc²))`.  (Mathlib's Azuma inequality is not used; coordinates are
averaged out one at a time and Hoeffding's lemma is applied to each.)
-/
import Mathlib
import GaussianE2Upper

set_option autoImplicit false

namespace B301

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

section
variable {n : ℕ} {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- Resampling one coordinate preserves the product law. -/
lemma resample (j : Fin n) :
    MeasurePreserving (fun p : (Fin n → α) × α => update p.1 j p.2)
      ((Measure.pi fun _ : Fin n => ν).prod ν) (Measure.pi fun _ : Fin n => ν) := by
  have hm : Measurable fun p : (Fin n → α) × α => update p.1 j p.2 := measurable_update'
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have h1 : Measurable (s.indicator (1 : (Fin n → α) → ℝ≥0∞)) := measurable_one.indicator hs
  have h := lint_update ν h1 j
  rw [lintegral_indicator_one hs] at h
  have h2 := lintegral_prod (μ := Measure.pi fun _ : Fin n => ν) (ν := ν)
    (fun p : (Fin n → α) × α => s.indicator (1 : (Fin n → α) → ℝ≥0∞) (update p.1 j p.2))
    (h1.comp hm).aemeasurable
  rw [h, ← lintegral_indicator_one (hs), lintegral_map h1 hm, h2]

/-- Average over coordinate `j`. -/
noncomputable def avgAt (j : Fin n) (f : (Fin n → α) → ℝ) (x : Fin n → α) : ℝ :=
  ∫ y, f (update x j y) ∂ν

/-- Measurable, bounded, with differences at most `c` in each coordinate. -/
structure BD (c K : ℝ) (f : (Fin n → α) → ℝ) : Prop where
  meas : Measurable f
  bdd : ∀ x, |f x| ≤ K
  diff : ∀ x j y, |f (update x j y) - f x| ≤ c

variable {ν} {c K : ℝ} {f : (Fin n → α) → ℝ}

lemma BD.meas_up (h : BD c K f) (x : Fin n → α) (j : Fin n) :
    Measurable fun y => f (update x j y) := h.meas.comp (measurable_update x)

lemma BD.int_up (h : BD c K f) (x : Fin n → α) (j : Fin n) :
    Integrable (fun y => f (update x j y)) ν :=
  Integrable.of_bound (h.meas_up x j).aestronglyMeasurable K (ae_of_all _ fun _ => h.bdd _)

lemma abs_int_le {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ]
    {g : β → ℝ} {C : ℝ} (h : ∀ y, |g y| ≤ C) : |∫ y, g y ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ h)
  simpa using this

lemma BD.avg (h : BD c K f) (j : Fin n) (hc : 0 ≤ c) : BD c K (avgAt ν j f) where
  meas := by
    have h1 : Measurable fun p : (Fin n → α) × α => f (update p.1 j p.2) :=
      h.meas.comp measurable_update'
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  bdd x := abs_int_le fun _ => h.bdd _
  diff x i y := by
    unfold avgAt
    rw [← integral_sub (h.int_up _ _) (h.int_up _ _)]
    refine abs_int_le fun z => ?_
    by_cases hij : i = j
    · subst hij; simpa using hc
    · rw [update_comm hij]; exact h.diff _ _ _

lemma BD.integral_avg (h : BD c K f) (j : Fin n) :
    ∫ x, avgAt ν j f x ∂(Measure.pi fun _ : Fin n => ν) = ∫ x, f x ∂(Measure.pi fun _ : Fin n => ν) := by
  have hr := resample (n := n) ν j
  have hi : Integrable (fun p : (Fin n → α) × α => f (update p.1 j p.2))
      ((Measure.pi fun _ : Fin n => ν).prod ν) :=
    Integrable.of_bound (h.meas.comp hr.measurable).aestronglyMeasurable K
      (ae_of_all _ fun _ => h.bdd _)
  have h1 := integral_map hr.measurable.aemeasurable (f := f)
    (by rw [hr.map_eq]; exact h.meas.aestronglyMeasurable)
  rw [hr.map_eq, integral_prod _ hi] at h1
  exact h1.symm

/-- Hoeffding's lemma for one coordinate. -/
lemma BD.exp_step (h : BD c K f) (hc : 0 ≤ c) (j : Fin n) (l : ℝ) :
    ∫⁻ x, ex (l * f x) ∂(Measure.pi fun _ : Fin n => ν)
      ≤ ex (c ^ 2 * l ^ 2 / 2) * ∫⁻ x, ex (l * avgAt ν j f x) ∂(Measure.pi fun _ : Fin n => ν) := by
  have hm : Measurable fun x => ex (l * f x) := measurable_ex.comp (h.meas.const_mul l)
  have hm2 : Measurable fun x => ex (l * avgAt ν j f x) :=
    measurable_ex.comp ((h.avg j hc).meas.const_mul l)
  rw [lint_update ν hm j, ← lintegral_const_mul _ hm2]
  refine lintegral_mono fun x => ?_
  have hs := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun y => f (update x j y))
    (a := f x - c) (b := f x + c) (h.meas_up x j).aemeasurable (ae_of_all _ fun y => by
      have := abs_le.1 (h.diff x j y)
      constructor <;> linarith)
  have h1 := hs.mgf_le l
  have hi := hs.integrable_exp_mul l
  have e : ∀ y, ex (l * f (update x j y))
      = ex (l * avgAt ν j f x) * ENNReal.ofReal (Real.exp (l * (f (update x j y)
        - ∫ y, f (update x j y) ∂ν))) := by
    intro y
    change _ = _ * ex _
    rw [← ex_add]; congr 1; unfold avgAt; ring
  simp only [e]
  have hme : Measurable fun y => ENNReal.ofReal (Real.exp (l * (f (update x j y)
      - ∫ y, f (update x j y) ∂ν))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((h.meas_up x j).sub_const _).const_mul l))
  rw [lintegral_const_mul _ hme,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), mul_comm]
  gcongr
  refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
  congr 1
  have : ((((‖f x + c - (f x - c)‖₊ / 2) ^ 2 : NNReal)) : ℝ) = c ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show f x + c - (f x - c) = 2 * c by ring, abs_mul,
      abs_of_nonneg hc]
    norm_num
  rw [this]

/-- Averages over the first `k` coordinates. -/
noncomputable def avgs (ν : Measure α) (f : (Fin n → α) → ℝ) : ℕ → (Fin n → α) → ℝ
  | 0 => f
  | k + 1 => if h : k < n then avgAt ν ⟨k, h⟩ (avgs ν f k) else avgs ν f k

lemma avgs_facts (h : BD c K f) (hc : 0 ≤ c) (l : ℝ) (k : ℕ) (hk : k ≤ n) :
    BD c K (avgs ν f k)
    ∧ ∫ x, avgs ν f k x ∂(Measure.pi fun _ : Fin n => ν) = ∫ x, f x ∂(Measure.pi fun _ : Fin n => ν)
    ∧ (∀ x (i : Fin n) y, (i : ℕ) < k → avgs ν f k (update x i y) = avgs ν f k x)
    ∧ ∫⁻ x, ex (l * f x) ∂(Measure.pi fun _ : Fin n => ν) ≤ ex (k * (c ^ 2 * l ^ 2 / 2))
      * ∫⁻ x, ex (l * avgs ν f k x) ∂(Measure.pi fun _ : Fin n => ν) := by
  induction k with
  | zero => exact ⟨h, rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _), by simp [avgs, ex_zero]⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hk' : k < n := by omega
    have e : avgs ν f (k + 1) = avgAt ν ⟨k, hk'⟩ (avgs ν f k) := by simp [avgs, hk']
    rw [e]
    refine ⟨h1.avg _ hc, (h1.integral_avg _).trans h2, fun x i y hi => ?_, h4.trans ?_⟩
    · unfold avgAt
      by_cases hij : i = ⟨k, hk'⟩
      · subst hij; simp
      · have : (i : ℕ) < k := by
          have : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
          omega
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        rw [update_comm hij, h3 _ _ _ this]
    · refine (mul_le_mul_right (h1.exp_step hc ⟨k, hk'⟩ l) _).trans ?_
      rw [← mul_assoc, ← ex_add]
      refine le_of_eq ?_
      congr 2
      push_cast; ring

/-- **Bounded differences.** -/
theorem bounded_differences (h : BD c K f) (hc : 0 < c) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => ν) {x | f x - ∫ z, f z ∂(Measure.pi fun _ : Fin n => ν) ≥ t}
      ≤ ex (-(t ^ 2 / (2 * n * c ^ 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l : ℝ := t / (n * c ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  set m := ∫ z, f z ∂(Measure.pi fun _ : Fin n => ν)
  obtain ⟨h1, h2, h3, h4⟩ := avgs_facts (ν := ν) h hc.le l n le_rfl
  have hconst : ∀ x x', avgs ν f n x = avgs ν f n x' := by
    intro x x'
    have : ∀ S : Finset (Fin n), avgs ν f n (S.piecewise x' x) = avgs ν f n x := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert j S _ ih => rw [Finset.piecewise_insert, h3 _ _ _ j.2, ih]
    have h5 := this Finset.univ
    rw [Finset.piecewise_univ] at h5
    exact h5.symm
  have hm : ∀ x, avgs ν f n x = m := by
    intro x
    have e : avgs ν f n = fun _ => avgs ν f n x := funext fun z => hconst z x
    rw [e] at h2
    simpa using h2
  simp only [hm] at h4
  have h5 : ∫⁻ x, ex (l * f x) ∂(Measure.pi fun _ : Fin n => ν)
      ≤ ex (n * (c ^ 2 * l ^ 2 / 2) + l * m) := by
    refine h4.trans (le_of_eq ?_)
    rw [ex_add]; simp
  have hmeas : Measurable fun x => ex (l * f x) := measurable_ex.comp (h.meas.const_mul l)
  have h6 := mul_meas_ge_le_lintegral hmeas (ex (l * (m + t)))
    (μ := Measure.pi fun _ : Fin n => ν)
  have h7 : (Measure.pi fun _ : Fin n => ν) {x | f x - m ≥ t}
      ≤ (Measure.pi fun _ : Fin n => ν) {x | ex (l * (m + t)) ≤ ex (l * f x)} := by
    refine measure_mono fun x hx => ex_mono ?_
    have : t ≤ f x - m := hx
    gcongr; linarith
  calc _ ≤ _ := h7
    _ = ex (-(l * (m + t))) * (ex (l * (m + t))
        * (Measure.pi fun _ : Fin n => ν) {x | ex (l * (m + t)) ≤ ex (l * f x)}) := by
        rw [← mul_assoc, ← ex_add]; simp [ex_zero]
    _ ≤ ex (-(l * (m + t))) * ex (n * (c ^ 2 * l ^ 2 / 2) + l * m) := by
        gcongr; exact h6.trans h5
    _ = _ := by
        rw [← ex_add]; congr 1; rw [hl]; field_simp; ring

end

end B301

#print axioms B301.bounded_differences
