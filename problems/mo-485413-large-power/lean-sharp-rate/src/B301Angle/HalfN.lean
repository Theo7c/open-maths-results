/- Bridge E4. On `N_d` the failure at `s` is decided by the sign of `cos sθ`, so its probability
tends to half the probability of `N_d`. -/
import B301Angle.Cover
import B301Angle.TracePow
import B301Angle.Half

open MeasureTheory Set Filter Topology Polynomial Matrix
open OMA.S_mo_485413_large_power B301

namespace B301Angle

variable {d : ℕ}

/-- The registry's failure event at the power `s`. -/
def FailSet (d s : ℕ) : Set (Fin d → UnitSphere d) :=
  {v | Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}

lemma failProb_eq (d s : ℕ) : failProb d s = law d (FailSet d s) := rfl

lemma measurableSet_failSet (d s : ℕ) : MeasurableSet (FailSet d s) := measurableSet_fail d s

lemma charpoly_cx (v : Fin d → UnitSphere d) : (cx (matA v)).charpoly = cpoly v :=
  Matrix.charpoly_map _ _

/-- If the main part, divided by `r^s`, is at most `-ε` (at least `ε`) for the power `s`, then for
large `s` there is failure (no failure). -/
lemma sign_decides (v : Fin d → UnitSphere d) {r : ℝ} (hr : 0 < r) {g : ℕ → ℝ}
    (h : Tendsto (fun s : ℕ => ((matA v ^ s).trace - ∑ i, ∑ j, (matA v ^ s) i j ^ 2
      - r ^ s * g s) / r ^ s) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, (g s ≤ -ε → v ∈ FailSet d s) ∧ (ε ≤ g s → v ∉ FailSet d s) := by
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with s hs
  have hp : 0 < r ^ s := pow_pos hr s
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt] at hs
  obtain ⟨h1, h2⟩ := hs
  constructor
  · intro hg
    change (matA v ^ s).trace < ∑ i, ∑ j, (matA v ^ s) i j ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hg hp.le]
  · intro hg hv
    change (matA v ^ s).trace < ∑ i, ∑ j, (matA v ^ s) i j ^ 2 at hv
    nlinarith [mul_le_mul_of_nonneg_left hg hp.le]

/-- The roots split as a simple root and the rest. -/
lemma roots_eq_cons {v : Fin d → UnitSphere d} {z : ℂ} (h : (cpoly v).rootMultiplicity z = 1) :
    ∃ m : Multiset ℂ, (cpoly v).roots = z ::ₘ m ∧ z ∉ m := by
  classical
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem
    ((mem_roots (cpoly_ne_zero v)).2 (isRoot_of_mult h))
  refine ⟨m, hm, fun hz => ?_⟩
  rw [← count_roots, hm, Multiset.count_cons_self] at h
  have := Multiset.count_pos.2 hz
  omega

lemma isRoot_of_mem {v : Fin d → UnitSphere d} {z : ℂ} (h : z ∈ (cpoly v).roots) :
    (cpoly v).IsRoot z := (mem_roots (cpoly_ne_zero v)).1 h

/-- On `N_d`: `tr A^s - ‖A^s‖² = r^s (2 cos sθ + o(1))`. -/
theorem asymp_nonreal {v : Fin d → UnitSphere d} (hv : v ∈ NonrealSet d) :
    0 < ‖domRoot v‖ ∧ Tendsto (fun s : ℕ => ((matA v ^ s).trace
      - ∑ i, ∑ j, (matA v ^ s) i j ^ 2
      - ‖domRoot v‖ ^ s * (2 * Real.cos ((s : ℝ) * domAngle v))) / ‖domRoot v‖ ^ s)
      atTop (𝓝 0) := by
  have hs := domRoot_spec hv
  set z := domRoot v with hz
  have hz0 : z ≠ 0 := fun h => by
    have := hs.1
    rw [h, Complex.zero_im] at this
    exact lt_irrefl _ this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hr1 : ‖z‖ < 1 := norm_lt_one_of_isRoot hs.isRoot fun h => by
    have := hs.1
    rw [h, Complex.one_im] at this
    exact lt_irrefl _ this
  have hne : (starRingEnd ℂ) z ≠ z := fun h => hs.1.ne' (Complex.conj_eq_iff_im.1 h)
  obtain ⟨m₁, hm₁, hzm⟩ := roots_eq_cons hs.2.1
  obtain ⟨m₂, hm₂, hzm'⟩ := roots_eq_cons (mult_conj v z hs.2.1)
  -- the conjugate lies in the rest
  have hc : (starRingEnd ℂ) z ∈ m₁ := by
    have h1 : (starRingEnd ℂ) z ∈ (cpoly v).roots := by
      rw [hm₂]
      exact Multiset.mem_cons_self _ _
    rw [hm₁, Multiset.mem_cons] at h1
    exact h1.resolve_left hne
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hc
  have hcm : (starRingEnd ℂ) z ∉ m := by
    classical
    intro h
    have h1 := mult_conj v z hs.2.1
    rw [← count_roots, hm₁, hm, Multiset.count_cons_of_ne hne, Multiset.count_cons_self] at h1
    have := Multiset.count_pos.2 h
    omega
  have hroots : (cx (matA v)).charpoly.roots = {z, (starRingEnd ℂ) z} + m := by
    rw [charpoly_cx, hm₁, hm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have h := trace_sub_frob (matA v) hr hr1 {z, (starRingEnd ℂ) z} m hroots (by
      intro y hy
      rcases Multiset.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · rw [Multiset.mem_singleton.1 hy, RCLike.norm_conj]) (by
      intro y hy
      have hy1 : y ∈ m₁ := by
        rw [hm]
        exact Multiset.mem_cons_of_mem hy
      refine hs.2.2 y (isRoot_of_mem (by rw [hm₁]; exact Multiset.mem_cons_of_mem hy1)) ?_ ?_
      · rintro rfl
        exact hzm hy1
      · rintro rfl
        exact hcm hy)
  refine ⟨hr, h.congr fun s => ?_⟩
  have hpow : (z ^ s).re = ‖z‖ ^ s * Real.cos ((s : ℝ) * domAngle v) := by
    have h1 : z ^ s = ((‖z‖ ^ s : ℝ) : ℂ) *
        Complex.exp ((((s : ℝ) * domAngle v : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
      congr 2
      rw [domAngle, ← hz]
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hsum : ((({z, (starRingEnd ℂ) z} : Multiset ℂ).map fun y => y ^ s).sum).re =
      ‖z‖ ^ s * (2 * Real.cos ((s : ℝ) * domAngle v)) := by
    have h1 : (({z, (starRingEnd ℂ) z} : Multiset ℂ).map fun y => y ^ s).sum =
        z ^ s + (starRingEnd ℂ) (z ^ s) := by
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, map_pow]
    rw [h1, Complex.add_re, Complex.conj_re, hpow]
    ring
  rw [hsum]

/-- **E4.** `P(N_d and failure at s) → P(N_d)/2`. -/
theorem fail_nonreal (d : ℕ) : Tendsto (fun s : ℕ => law d (FailSet d s ∩ NonrealSet d)) atTop
    (𝓝 (law d (NonrealSet d) / 2)) := by
  have h := half_of_sign (ν := (law d).restrict (NonrealSet d)) (measurable_domAngle d)
    (angle_fourier d) (F := FailSet d) (measurableSet_failSet d) (by
      rw [ae_restrict_iff' (measurableSet_nonrealSet d)]
      refine Eventually.of_forall fun v hv ε hε => ?_
      obtain ⟨hr, hlim⟩ := asymp_nonreal hv
      filter_upwards [sign_decides v hr hlim (by positivity : 0 < 2 * ε)] with s hs
      exact ⟨fun h1 => hs.1 (by linarith), fun h1 => hs.2 (by linarith)⟩)
  have h1 := ENNReal.tendsto_ofReal h
  have e1 : ENNReal.ofReal (((law d).restrict (NonrealSet d)).real univ / 2) =
      law d (NonrealSet d) / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ofReal_measureReal (measure_ne_top _ _),
      Measure.restrict_apply_univ, ENNReal.ofReal_ofNat]
  rw [e1] at h1
  refine h1.congr fun s => ?_
  rw [ofReal_measureReal (measure_ne_top _ _), Measure.restrict_apply (measurableSet_failSet d s)]

end B301Angle

#print axioms B301Angle.asymp_nonreal
#print axioms B301Angle.fail_nonreal
