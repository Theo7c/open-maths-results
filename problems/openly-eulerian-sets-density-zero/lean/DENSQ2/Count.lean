import Mathlib

/-! # Counting lemmas over the integers -/

namespace DENSQ2
open Set Filter Topology

lemma pow_count {y : ℝ} (hy : 1 ≤ y) :
    {j : ℕ | (2:ℝ) ^ j ≤ y}.Finite ∧
      ({j : ℕ | (2:ℝ) ^ j ≤ y}.ncard : ℝ) ≤ 1 + Real.log y / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnn : 0 ≤ Real.log y / Real.log 2 := div_nonneg (Real.log_nonneg hy) h2.le
  have hsub : {j : ℕ | (2:ℝ) ^ j ≤ y} ⊆ Finset.range (⌊Real.log y / Real.log 2⌋₊ + 1) := by
    intro j hj
    simp only [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ h2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hj
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have h := ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [ncard_coe_finset, Finset.card_range] at h
  have h' : ({j : ℕ | (2:ℝ) ^ j ≤ y}.ncard : ℝ) ≤ (⌊Real.log y / Real.log 2⌋₊ : ℝ) + 1 := by
    exact_mod_cast h
  linarith [Nat.floor_le hnn]

/-- Points `≠ z` of `z + q Z` in `[-T, T]`, when `q ≥ 2|z|`. -/
def rest (z q : ℤ) (T : ℕ) : Set ℤ := {x | x ≠ z ∧ q ∣ x - z ∧ |x| ≤ T}

lemma rest_finite (z q : ℤ) (T : ℕ) : (rest z q T).Finite :=
  (finite_Icc (-(T:ℤ)) T).subset fun _ hx => abs_le.1 hx.2.2

lemma rest_aux {z q : ℤ} {T : ℕ} (hq : 0 < q) (hz : 2 * |z| ≤ q) {t : ℤ} (ht : t ≠ 0)
    (hx : |z + q * t| ≤ T) : q * |t| ≤ 2 * T := by
  have h1 : 1 ≤ |t| := Int.one_le_abs ht
  have h2 : q * |t| = |q * t| := by rw [abs_mul, abs_of_pos hq]
  have h3 : |q * t| ≤ |z + q * t| + |z| := by
    calc |q * t| = |(z + q * t) - z| := by ring_nf
      _ ≤ _ := abs_sub _ _
  nlinarith

lemma rest_card {z q : ℤ} {T : ℕ} (hq : 0 < q) (hz : 2 * |z| ≤ q) :
    q * (rest z q T).ncard ≤ 4 * T := by
  set M : ℤ := 2 * T / q with hM
  have hM0 : 0 ≤ M := Int.ediv_nonneg (by positivity) hq.le
  have hsub : rest z q T ⊆ ((Finset.Icc (-M) M).erase 0).image fun t => z + q * t := by
    rintro x ⟨hx, ⟨t, ht⟩, hxT⟩
    have hxe : x = z + q * t := by linarith
    have ht0 : t ≠ 0 := by rintro rfl; apply hx; simpa using hxe
    have h := rest_aux hq hz ht0 (hxe ▸ hxT)
    have : |t| ≤ M := (Int.le_ediv_iff_mul_le hq).2 (by linarith)
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨t, ⟨ht0, abs_le.1 this⟩, hxe.symm⟩
  have h := ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [ncard_coe_finset] at h
  have h2 := h.trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (by simp [hM0]), Int.card_Icc] at h2
  have h3 : ((rest z q T).ncard : ℤ) ≤ 2 * M := by omega
  have h4 : q * M ≤ 2 * T := Int.mul_ediv_self_le hq.ne'
  nlinarith

lemma rest_nonempty {z q : ℤ} {T : ℕ} (hq : 0 < q) (hz : 2 * |z| ≤ q)
    (h : (rest z q T).Nonempty) : q ≤ 2 * T := by
  obtain ⟨x, hx, ⟨t, ht⟩, hxT⟩ := h
  have hxe : x = z + q * t := by linarith
  have ht0 : t ≠ 0 := by rintro rfl; apply hx; simpa using hxe
  have h := rest_aux hq hz ht0 (hxe ▸ hxT)
  have h1 : 1 ≤ |t| := Int.one_le_abs ht0
  nlinarith

/-- Total number of removed points in `[-T, T]`. -/
lemma rest_union {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (z q : ℕ → ℤ)
    (T : ℕ) (Y : Set ℤ)
    (hY : ∀ x ∈ Y, ∃ j, 0 < q j ∧ 2 * |z j| ≤ q j ∧ (2:ℝ) ^ (j+2) / ε ≤ q j ∧ x ∈ rest (z j) (q j) T) :
    Y.Finite ∧ (Y.ncard : ℝ) ≤ 2 * T * ε := by
  classical
  let good : ℕ → Prop := fun j => 0 < q j ∧ 2 * |z j| ≤ q j ∧ (2:ℝ) ^ (j+2) / ε ≤ q j
  let R : ℕ → Finset ℤ := fun j => if good j then (rest_finite (z j) (q j) T).toFinset else ∅
  have hsub : Y ⊆ (Finset.range (2*T+1)).biUnion R := by
    intro x hx
    obtain ⟨j, hq, hz, he, hxr⟩ := hY x hx
    simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, Finset.mem_range]
    refine ⟨j, ?_, by simp only [R]; rw [if_pos ⟨hq, hz, he⟩]; simpa using hxr⟩
    have h2 : (q j : ℝ) ≤ 2 * T := by exact_mod_cast rest_nonempty hq hz ⟨x, hxr⟩
    have h3 : (2:ℝ) ^ j ≤ 2 ^ (j+2) / ε := by
      rw [le_div_iff₀ h0, pow_add]
      nlinarith [pow_pos (two_pos (α := ℝ)) j]
    have h4 : (2:ℝ) ^ j ≤ 2 * T := by linarith
    have h5 : 2 ^ j ≤ 2 * T := by exact_mod_cast h4
    have := Nat.lt_two_pow_self (n := j)
    omega
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hR : ∀ j, ((R j).card : ℝ) ≤ T * ε * (1/2) ^ j := by
    intro j
    by_cases h : good j
    · have hc := rest_card (T := T) h.1 h.2.1
      have hc' : (q j : ℝ) * (R j).card ≤ 4 * T := by
        have : (R j).card = (rest (z j) (q j) T).ncard := by
          simp only [R, if_pos h]
          rw [ncard_eq_toFinset_card _ (rest_finite _ _ _)]
        rw [this]; exact_mod_cast hc
      have h6 := mul_le_mul_of_nonneg_right h.2.2 (Nat.cast_nonneg (α := ℝ) (R j).card)
      have h7 : (2:ℝ) ^ (j+2) / ε * (R j).card ≤ 4 * T := h6.trans hc'
      rw [div_mul_eq_mul_div, div_le_iff₀ h0, pow_add] at h7
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    · simp only [R, if_neg h, Finset.card_empty, Nat.cast_zero]; positivity
  have h := ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [ncard_coe_finset] at h
  calc (Y.ncard : ℝ) ≤ ∑ j ∈ Finset.range (2*T+1), ((R j).card : ℝ) := by
        exact_mod_cast h.trans Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (2*T+1), T * ε * (1/2) ^ j := Finset.sum_le_sum fun j _ => hR j
    _ = T * ε * ∑ j ∈ Finset.range (2*T+1), (1/2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ T * ε * 2 := by gcongr; exact sum_geometric_two_le _
    _ = _ := by ring

/-- A sequence with `|k_j| ≥ 2^j` has few terms in `[-T, T]`. -/
lemma sparse_count {β : Type*} (k : ℕ → β) (Y : Set β) {y : ℝ} (hy : 1 ≤ y)
    (h : ∀ x ∈ Y, ∃ j, x = k j ∧ (2:ℝ) ^ j ≤ y) :
    Y.Finite ∧ (Y.ncard : ℝ) ≤ 1 + Real.log y / Real.log 2 := by
  obtain ⟨hf, hc⟩ := pow_count hy
  have hsub : Y ⊆ k '' {j : ℕ | (2:ℝ) ^ j ≤ y} := by
    intro x hx
    obtain ⟨j, rfl, hj⟩ := h x hx
    exact ⟨j, hj, rfl⟩
  refine ⟨(hf.image k).subset hsub, le_trans ?_ hc⟩
  exact_mod_cast (ncard_le_ncard hsub (hf.image k)).trans (ncard_image_le hf)

/-- `log T / T → 0`, in the two forms used. -/
lemma log_ratio (C : ℝ) : Tendsto (fun y : ℝ => C * (1 + Real.log y) / y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have := (h2.add h1).const_mul C
  simp only [add_zero, mul_zero] at this
  refine this.congr fun y => ?_
  simp only [div_eq_mul_inv]; ring

end DENSQ2
