/- Bridge F4, part 3: the two open inputs of `B301Fin.Inputs` are proved, from
* the events (`F4Events`), the exceptional set (`F4Exc`),
* `M_lower` and `M_upper` (`F4Main`: the probability of the main event against `mainI`),
* `main_term_dim` (`B301Fin.MainTerm`: `mainI` against `kapM`). -/
import B301Sharp.F4Exc
import B301Sharp.F4Main
import B301Fin.MainTerm
import B301Fin.Inputs

open MeasureTheory Filter Topology Set
open scoped ENNReal
open OMA.S_mo_485413_large_power

namespace B301Sharp

/-- The exceptional set, for a suitable `u`. -/
lemma exc_small {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) : ∀ᶠ m : ℕ in atTop, ∃ u : ℝ,
    ((m + 1 + 1 + 1 : ℕ) : ℝ) * (eigO (m + 1 + 1 + 1) (excF m ε u)).toReal ≤
      3 * 10 ^ 10 * ε + ε / 4 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun m : ℕ => ((m + 1 + 1 + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have h3 : Tendsto (fun m : ℕ => ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    h1.comp h2
  filter_upwards [eventually_ge_atTop 1, h3.eventually_ge_atTop 100,
    h3.eventually_ge_atTop (excK ε / (ε / 4))] with m hm hy hK
  have hD0 : (0 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hy3 : ((m + 1 + 1 + 1 : ℕ) : ℝ) = (((m + 1 + 1 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
    norm_num
  set y : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) with hyd
  have hy0 : 0 < y := by linarith
  have hu1 : y⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hy
  refine ⟨y⁻¹, ?_⟩
  have h4 := prob_excF hm hε hε4 (inv_pos.2 hy0) hu1
  have h5 := excR_size hε (by linarith : 1 ≤ y)
  rw [← hy3] at h5
  have h6 : excK ε / y ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)] at hK
    rw [div_le_iff₀ hy0]
    linarith
  have h7 := mul_le_mul_of_nonneg_left h4 hD0
  linarith

lemma mainI_ne_top {m : ℕ} (hm : 1 ≤ m) : mainI (m + 1) ≠ ⊤ := by
  have h1 : 4 * mainI (m + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      (M_lower hm)
  have h2 : mainI (m + 1) ≤ 4 * mainI (m + 1) := by
    calc mainI (m + 1) = 1 * mainI (m + 1) := (one_mul _).symm
      _ ≤ 4 * mainI (m + 1) := mul_le_mul' (by norm_num) le_rfl
  exact ne_top_of_le_ne_top h1 h2

lemma toReal_four (x : ℝ≥0∞) : (4 * x).toReal = 4 * x.toReal := by
  rw [ENNReal.toReal_mul]
  norm_num

lemma M_lower_real {m : ℕ} (hm : 1 ≤ m) :
    4 * (mainI (m + 1)).toReal ≤ (eigO (m + 1 + 1 + 1) (Mset (m + 1))).toReal +
      16 * 10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) (M_lower hm)
  rwa [toReal_four, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h

lemma M_upper_real {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    (eigO (m + 1 + 1 + 1) (Mset (m + 1))).toReal ≤
      4 * (mainI (m + 1)).toReal + δ / ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
  filter_upwards [M_upper hδ, eventually_ge_atTop 1] with m h hm
  have h4 : 4 * mainI (m + 1) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (mainI_ne_top hm)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add h4 ENNReal.ofReal_ne_top, toReal_four,
    ENNReal.toReal_ofReal (by positivity)] at h'

/-- `4 d mainI` is close to `(4/3) kapM`, indexed by `m = d - 3`. -/
lemma main_close {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop,
    |4 * ((m + 1 + 1 + 1 : ℕ) : ℝ) * (mainI (m + 1)).toReal -
      4 / 3 * (B301Lim.kapM (m + 1)).toReal| < η := by
  have h1 := (B301Fin.main_term_dim.comp (tendsto_add_atTop_nat 3)).abs
  rw [abs_zero] at h1
  exact h1.eventually_lt_const hη

/-- Pass from `m` to `d = m + 3`. -/
lemma shift_three {P : ℕ → Prop} (h : ∀ᶠ m : ℕ in atTop, P (m + 1 + 1 + 1)) :
    ∀ᶠ d : ℕ in atTop, P d := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + 3, fun d hd => ?_⟩
  have h1 := hN (d - 3) (by omega)
  have h2 : d - 3 + 1 + 1 + 1 = d := by omega
  rwa [h2] at h1

/-- **Input 1.** -/
theorem mainLower : B301Fin.MainLower := by
  refine ⟨3 * 10 ^ 10 + 1, by norm_num, fun ε hε hε4 => ?_⟩
  refine shift_three (P := fun d : ℕ => 4 / 3 * (B301Lim.kapM (d - 2)).toReal -
    (3 * 10 ^ 10 + 1) * ε ≤ (d : ℝ) * (law d (B301Angle.NonrealSet d)).toReal) ?_
  have h2 : Tendsto (fun m : ℕ => ((m + 1 + 1 + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  filter_upwards [exc_small hε hε4, main_close (by positivity : 0 < ε / 4),
    eventually_ge_atTop 1, h2.eventually_ge_atTop (16 * 10 ^ 16 / (ε / 4))] with m h3 h4 hm h5
  obtain ⟨u, hu⟩ := h3
  have hD0 : (0 : ℝ) < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have h6 := M_lower_real hm
  have h7 := nonreal_ge (m := m) (u := u) hε hε4
  change 4 / 3 * (B301Lim.kapM (m + 1)).toReal - (3 * 10 ^ 10 + 1) * ε ≤
    ((m + 1 + 1 + 1 : ℕ) : ℝ) *
      (law (m + 1 + 1 + 1) (B301Angle.NonrealSet (m + 1 + 1 + 1))).toReal
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have h8 := mul_le_mul_of_nonneg_left h6 hD0.le
  have h9 := mul_le_mul_of_nonneg_left h7 hD0.le
  have h10 : D * (16 * 10 ^ 16 / D ^ 2) ≤ ε / 4 := by
    have e : D * (16 * 10 ^ 16 / D ^ 2) = 16 * 10 ^ 16 / D := by
      field_simp <;> ring
    rw [div_le_iff₀ (by positivity)] at h5
    rw [e, div_le_iff₀ hD0]
    linarith
  rw [mul_add] at h8
  rw [mul_sub] at h9
  have h11 := (abs_lt.1 h4).1
  have e1 : 4 * D * (mainI (m + 1)).toReal = D * (4 * (mainI (m + 1)).toReal) := by ring
  rw [e1] at h11
  linarith

/-- **Input 2.** -/
theorem mainUpper : B301Fin.MainUpper := by
  refine ⟨3 * 10 ^ 10 + 1, by norm_num, fun ε hε hε4 => ?_⟩
  refine shift_three (P := fun d : ℕ => (d : ℝ) * (1 - (law d (B301Angle.GoodSet d)).toReal) ≤
    4 / 3 * (B301Lim.kapM (d - 2)).toReal + (3 * 10 ^ 10 + 1) * ε) ?_
  filter_upwards [exc_small hε hε4, main_close (by positivity : 0 < ε / 4),
    M_upper_real (by positivity : 0 < ε / 4)] with m h3 h4 h6
  obtain ⟨u, hu⟩ := h3
  have hD0 : (0 : ℝ) < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have h7 := good_le (m := m) (u := u) hε hε4
  change ((m + 1 + 1 + 1 : ℕ) : ℝ) *
      (1 - (law (m + 1 + 1 + 1) (B301Angle.GoodSet (m + 1 + 1 + 1))).toReal) ≤
    4 / 3 * (B301Lim.kapM (m + 1)).toReal + (3 * 10 ^ 10 + 1) * ε
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have h8 := mul_le_mul_of_nonneg_left h6 hD0.le
  have h9 := mul_le_mul_of_nonneg_left h7 hD0.le
  have h10 : D * (ε / 4 / D) = ε / 4 := mul_div_cancel₀ _ hD0.ne'
  rw [mul_add, h10] at h8
  rw [mul_add] at h9
  have h11 := (abs_lt.1 h4).2
  have e1 : 4 * D * (mainI (m + 1)).toReal = D * (4 * (mainI (m + 1)).toReal) := by ring
  rw [e1] at h11
  linarith

end B301Sharp

#check @B301Sharp.mainLower
#print axioms B301Sharp.mainLower
#check @B301Sharp.mainUpper
#print axioms B301Sharp.mainUpper
