import SwitchQ.Cost
import SwitchQ.Rec

/-! # The upper bound -/

open Finset Real MeasureTheory
open scoped Classical ENNReal

namespace SwitchQ

variable {n : ℕ}

namespace Src
variable {q : Par n} {lam : E n → ℝ} (c : Src q lam)

instance : MeasurableSpace (St n × Act n) := ⊤

/-- State and action at time `t`. -/
noncomputable def SA (t : ℕ) (ω : c.Om) : St n × Act n := (c.Qr t ω, ⟨c.Mt t ω, c.mat_match _ _ ω⟩)

lemma SA_loc (t : ℕ) : Loc t (c.SA t) := by
  intro ω ω' hh
  unfold SA
  simp only [c.Qr_loc t ω ω' hh, c.Mt_loc t ω ω' hh]

/-- Its law. -/
noncomputable def law' (t : ℕ) (p : St n × Act n) : ℝ≥0∞ := (c.Q.map (c.SA t)) {p}

lemma sum_law (t : ℕ) (g : St n × Act n → ℝ≥0∞) :
    ∑' p, c.law' t p * g p = ∫⁻ ω, g (c.SA t ω) ∂c.Q := by
  have h1 : Measurable (c.SA t) := (c.SA_loc t).measurable c.ν
  have : MeasurableSingletonClass (St n × Act n) := ⟨fun _ => trivial⟩
  rw [← lintegral_map (μ := c.Q) (f := g) (g := c.SA t) (fun _ _ => trivial) h1, lintegral_countable']
  exact tsum_congr fun p => mul_comm _ _

/-- Real arrivals in the first slot. -/
lemma arr_law (A : Finset (E n)) : c.Q {ω | c.At' 0 ω = A} = arr lam A := by
  have hall : ∀ S : Set (Sym (q.m + 1)), MeasurableSet S := fun S => S.toFinite.measurableSet
  have h1 : {ω : c.Om | c.At' 0 ω = A} = (fun ω : c.Om => ω 0) ⁻¹'
      (Set.univ.pi fun e => if e ∈ A then Rl (q.m + 1) else (Rl (q.m + 1))ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro rfl e
      by_cases h : ω 0 e ∈ Rl (q.m + 1)
      · rw [if_pos (by simp [At', h])]; exact h
      · rw [if_neg (by simp [At', h])]; exact h
    · intro h
      ext e
      have := h e
      by_cases hA : e ∈ A
      · rw [if_pos hA] at this; simp [At', this, hA]
      · rw [if_neg hA] at this; simp only [At', mem_filter, mem_univ, true_and, hA, iff_false]; exact this
  have hm : MeasurableSet (Set.univ.pi fun e : E n => if e ∈ A then Rl (q.m + 1) else (Rl (q.m + 1))ᶜ) :=
    MeasurableSet.univ_pi fun e => hall _
  rw [h1, (slot_preserving c.ν).measure_preimage hm.nullMeasurableSet, Measure.pi_pi]
  unfold arr
  refine prod_congr rfl fun e _ => ?_
  have h2 : (c.ν e) (Rl (q.m + 1)) = ENNReal.ofReal (lam e) := by
    rw [← c.hR e, ofReal_measureReal]
  split_ifs
  · exact h2
  · rw [prob_compl_eq_one_sub (hall _), h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
    rw [← c.hR e]; exact measureReal_nonneg

lemma step_law (t : ℕ) (g : St n → ℝ≥0∞) : ∫⁻ ω, g (c.Qr (t + 1) ω) ∂c.Q =
    ∫⁻ ω, ex lam (c.Qr t ω) (fixM (c.Qr t ω) (c.Mt t ω)) g ∂c.Q := by
  have hA : Loc 1 (c.At' 0) := by
    intro ω ω' hh; unfold At'; rw [hh 0 (by norm_num)]
  have h1 : ∀ ω, g (c.Qr (t + 1) ω) = ∑ A, g (next (c.Qr t ω) (fixM (c.Qr t ω) (c.Mt t ω)) A) *
      if c.At' 0 (sh t ω) = A then 1 else 0 := by
    intro ω
    have e1 : c.At' 0 (sh t ω) = c.At' t ω := by unfold At' sh; simp
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, e1]; rfl
  have hl : ∀ A, Loc t fun ω => g (next (c.Qr t ω) (fixM (c.Qr t ω) (c.Mt t ω)) A) := fun A =>
    (c.Qr_loc t).comp₂ (c.Mt_loc t) fun x M => g (next x (fixM x M) A)
  have hl2 : ∀ A, Loc 1 fun ω : c.Om => if c.At' 0 ω = A then (1 : ℝ≥0∞) else 0 := fun A =>
    hA.comp fun a => if a = A then (1 : ℝ≥0∞) else 0
  simp_rw [h1]
  unfold ex
  have m1 : ∀ A, Measurable fun ω : c.Om => g (next (c.Qr t ω) (fixM (c.Qr t ω) (c.Mt t ω)) A) *
      (if c.At' 0 (sh t ω) = A then (1 : ℝ≥0∞) else 0) := fun A =>
    ((hl A).measurable c.ν).mul (((hl2 A).shift t).measurable c.ν)
  have m2 : ∀ A, Measurable fun ω : c.Om => arr lam A *
      g (next (c.Qr t ω) (fixM (c.Qr t ω) (c.Mt t ω)) A) := fun A => ((hl A).measurable c.ν).const_mul _
  rw [lintegral_finset_sum _ fun A _ => m1 A, lintegral_finset_sum _ fun A _ => m2 A]
  refine sum_congr rfl fun A _ => ?_
  have h2 := lintegral_mul_sh c.ν (hl A) (hl2 A)
  refine h2.trans ?_
  rw [lintegral_const_mul _ ((hl A).measurable c.ν), mul_comm]
  congr 1
  rw [← c.arr_law A]
  have hm : MeasurableSet {ω : c.Om | c.At' 0 ω = A} := by
    have : MeasurableSpace (Finset (E n)) := ⊤
    have h3 : Measurable fun ω : c.Om => decide (c.At' 0 ω = A) := (hA.comp fun a => decide (a = A)).measurable c.ν
    have h4 : {ω : c.Om | c.At' 0 ω = A} = (fun ω : c.Om => decide (c.At' 0 ω = A)) ⁻¹' {true} := by
      ext; simp
    rw [h4]; exact h3 (measurableSet_singleton _)
  rw [← lintegral_indicator_one hm]
  refine lintegral_congr fun ω => ?_
  simp [Set.indicator_apply]

include c in
/-- A stationary policy at least as good as the causal schedule. -/
theorem exists_policy (h : IsRate lam) : ∃ (pol : Policy n) (ν : St n → ℝ≥0∞),
    (∀ x ≠ 0, ∃ e ∈ pol.1 x, x e ≠ 0) ∧ Stationary lam pol ν ∧ meanQ ν ≤ ENNReal.ofReal (Dt q) := by
  have hD : 0 ≤ Dt q := mul_nonneg (by positivity) Z0
  refine exists_stationary h c.law' (fun g => ?_) (fun t g => ?_) (Dt q) (Dt q * q.b0) hD
    (mul_nonneg hD (Nat.cast_nonneg _)) (fun T => ?_)
  · rw [c.sum_law 0 fun p => g p.1]
    have : ∀ ω, g (c.SA 0 ω).1 = g 0 := fun ω => rfl
    simp_rw [this]; simp
  · rw [c.sum_law (t+1) fun p => g p.1, c.sum_law t fun p => ex lam p.1 (fixM p.1 p.2.1) g]
    exact c.step_law t g
  · have h1 : ∀ t, ∑' p, c.law' t p * (tot p.1 : ℝ≥0∞) =
        ENNReal.ofReal (∫ ω, (tot (c.Qr t ω) : ℝ) ∂c.Q) := by
      intro t
      rw [c.sum_law t fun p => (tot p.1 : ℝ≥0∞),
        ofReal_integral_eq_lintegral_ofReal (c.int_nat ((c.Qr_loc t).comp tot))
          (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_natCast]; rfl
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => integral_nonneg fun _ => Nat.cast_nonneg _]
    exact ENNReal.ofReal_le_ofReal (c.causal_cost T)

end Src

lemma load_row (lam : E n → ℝ) (i : Fin n) : ∑ j, lam (i, j) ≤ load lam :=
  (le_max_left _ _).trans (le_ciSup (f := fun i => max (∑ j, lam (i, j)) (∑ j, lam (j, i)))
    (Set.finite_range _).bddAbove i)
lemma load_col (lam : E n → ℝ) (j : Fin n) : ∑ i, lam (i, j) ≤ load lam :=
  (le_max_right _ _).trans (le_ciSup (f := fun i => max (∑ j, lam (i, j)) (∑ j, lam (j, i)))
    (Set.finite_range _).bddAbove j)

lemma K_le (q : Par n) : (q.K : ℝ) ≤ 5 * (1 + log n) := by
  have hn := q.hn
  have h1 : q.K ≤ Nat.log 2 n + 1 + 3 := by
    unfold Par.K
    refine Nat.clog_le_of_le_pow ?_
    have := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n).le
    rw [pow_add]; omega
  have h2 : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have h3 := log_two_gt_d9
  have h4 : (0:ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have h5 : (q.K : ℝ) ≤ Nat.log 2 n + 4 := by exact_mod_cast h1
  nlinarith

lemma Hb_le (q : Par n) : q.Hb ≤ 8 * (1 + log n) := by
  have h1 := K_le q
  have hn := q.n1
  have h2 : log (2 * n) = log 2 + log n := log_mul (by norm_num) (by linarith)
  have h3 := log_two_lt_d9
  have h4 := log_nonneg hn
  unfold Par.Hb Par.L; rw [h2]; linarith

/-- The upper bound: exponent one up to logarithms, for every size, rates and load. -/
theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_ : 1 ≤ n) (lam : E n → ℝ), IsRate lam →
    0 < load lam → load lam < 1 →
    Qstar lam ≤ ENNReal.ofReal (C * n * (1 + log n) ^ 3 / (1 - load lam)) := by
  refine ⟨2 ^ 55, by norm_num, fun n hn lam h hl0 hl1 => ?_⟩
  set r := max (load lam) (1 / 2) with hr
  have hr0 : 0 < r := lt_max_of_lt_left hl0
  have hr1 : r < 1 := max_lt hl1 (by norm_num)
  have hrow : ∀ i, ∑ j, lam (i, j) ≤ r := fun i => (load_row lam i).trans (le_max_left _ _)
  have hcol : ∀ j, ∑ i, lam (i, j) ≤ r := fun j => (load_col lam j).trans (le_max_left _ _)
  obtain ⟨P, p1, p2, p3, p4⟩ := exists_dominating hn lam (fun e => (h e).1) r hr0 hrow hcol
  let q : Par n := ⟨P, p2, fun v => by rcases v with i | i; exacts [p3 i, p4 i], r, le_max_right _ _, hr1, hn⟩
  obtain ⟨c⟩ := exists_src q lam (fun e => (h e).1) p1
  obtain ⟨pol, ν, hs, hν, hm⟩ := c.exists_policy h
  refine (Qstar_le_of_stationary hn h hr0 hr1 hrow hcol pol ν hs hν).trans (hm.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  set l := 1 + log n with hl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl1' : 1 ≤ l := by have := log_nonneg hn1; rw [hl]; linarith
  have h1 := K_le q
  have h2 := Hb_le q
  have h3 := q.K1'
  have h4 := Src.Hb0 (q := q)
  have hε : q.ε = 1 - r := rfl
  have h5 : 1 - load lam ≤ 2 * q.ε := by
    rw [hε, hr]
    rcases le_total (load lam) (1/2) with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h']; linarith
  have h6 : (q.K:ℝ) * q.K * q.Hb ≤ 5 * l * (5 * l) * (8 * l) := by gcongr
  have h7 : 0 < q.ε := q.ε0
  unfold Src.Dt Src.Z
  rw [← mul_div_assoc, div_le_div_iff₀ h7 (by linarith)]
  have h8 : 0 ≤ (n:ℝ) * l ^ 3 := by positivity
  calc _ = 2 ^ 46 * n * (q.K * q.K * q.Hb) * (1 - load lam) := by ring
    _ ≤ 2 ^ 46 * n * (5 * l * (5 * l) * (8 * l)) * (2 * q.ε) := by
        have : 0 ≤ (q.K:ℝ) * q.K * q.Hb := by positivity
        have h9 : 0 ≤ 1 - load lam := by linarith
        gcongr
    _ = 2 ^ 46 * 400 * (n * l ^ 3 * q.ε) := by ring
    _ ≤ 2 ^ 55 * (n * l ^ 3 * q.ε) := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg h8 h7.le)
    _ = _ := by ring

end SwitchQ
