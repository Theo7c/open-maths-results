import RitzEnd.Formula2

/-! Lemma 2: the coordinate test, `n_+(u) <= p(u)`. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

theorem z_le_z {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : z b ≤ z a := by
  unfold z
  exact one_div_le_one_div_of_le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab 2)

theorem z_lt_z {a b : ℝ} (ha : 0 < a) (hab : a < b) : z b < z a := by
  unfold z
  exact one_div_lt_one_div_of_lt (pow_pos ha 2) (pow_lt_pow_left₀ hab ha.le two_ne_zero)

theorem form_shiftedZ {k : ℕ} (c : Fin k → ℝ) (u : ℝ) (x : Fin k → ℂ) :
    form (shiftedZ c u) x = ∑ i, (z (c i) - z u) * ‖x i‖ ^ 2 :=
  form_diagonal (fun i => z (c i) - z u) x

theorem form_shiftedG {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ)
    (x : Fin k → ℂ) :
    form (shiftedG A c Δ u) x =
      (zHead c - z u) * nsq (Aᴴ *ᵥ x) - ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r x) := by
  have hP : projector A = Aᴴᴴ * Aᴴ := by
    rw [projector, Matrix.conjTranspose_conjTranspose]
  rw [shiftedG, realScale, form_sub, form_smul, hP, form_gram, form_classKernel]
  ring

theorem lemma2Coordinate : Lemma2Coordinate := by
  intro d k p X Y A c Δ hG hΔ u hu0 hu1
  obtain ⟨_, hpk, _, hA, _, hmono, hc⟩ := hG
  have hA' : Aᴴ * A = 1 := hA
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hσ0 : 0 ≤ sig u := Real.sqrt_nonneg _
  have hσ1 : sig u < 1 := by
    have hσ2 : sig u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith [pow_pos hu0 2]
  have hcard : below c u = Fintype.card {i : Fin k // c i < u} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hcard]
  apply formIndex_le_of_test (fun i : {i : Fin k // c i < u} => LinearMap.proj i.val)
  intro x hx
  have hx0 : ∀ i, c i < u → x i = 0 := fun i hi => hx ⟨i, hi⟩
  have hform : form (plusForm A c Δ u) x =
      (1 + sig u) * form (shiftedZ c u) x - (2 * sig u) * form (shiftedG A c Δ u) x := by
    rw [plusForm, form_sub, realScale, realScale, form_smul, form_smul]
  have hw : form (shiftedZ c u) x ≤ 0 := by
    rw [form_shiftedZ]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : c i < u
    · simp [hx0 i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (z_le_z hu0 (not_lt.1 hi))) (sq_nonneg _)
  have hmain : form (shiftedZ c u) x ≤ form (shiftedG A c Δ u) x := by
    by_cases hS : (Finset.univ.filter fun i => u ≤ c i).Nonempty
    swap
    · have hx' : x = 0 := by
        funext i
        refine hx0 i (not_le.1 fun h => hS ⟨i, ?_⟩)
        simpa using h
      rw [hx', form_at_zero, form_at_zero]
    let m := (Finset.univ.filter fun i => u ≤ c i).min' hS
    have hm : u ≤ c m := (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2
    have hlow : ∀ i, i < m → x i = 0 := by
      intro i hi
      refine hx0 i (not_le.1 fun h => ?_)
      exact (not_le.2 hi) (Finset.min'_le _ i (by simpa using h))
    have htail : ∀ r, r < m → tailv r x = x := by
      intro r hr
      funext i
      unfold tailv
      split
      · rfl
      · next h => exact (hlow i (lt_of_le_of_lt (not_lt.1 h) hr)).symm
    have hzm : z (c m) - z u ≤ 0 := sub_nonpos.2 (z_le_z hu0 hm)
    have hsum : ∑ r, (if r < m then gap c r else 0) = zHead c - z (c m) := by
      rw [z_eq_head_sub c m]
      ring
    have hw' : form (shiftedZ c u) x = (z (c m) - z u) * nsq x -
        ∑ r, (if r < m then 0 else gap c r * nsq (tailv r x)) := by
      have h1 : form (shiftedZ c u) x = ∑ i, z (c i) * ‖x i‖ ^ 2 - z u * nsq x := by
        rw [form_shiftedZ, nsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ r, gap c r * nsq (tailv r x) =
          (∑ r, (if r < m then gap c r else 0)) * nsq x +
            ∑ r, (if r < m then 0 else gap c r * nsq (tailv r x)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r < m
        · simp [hr, htail r hr]
        · simp [hr]
      rw [h1, form_zDiag, h2, hsum]
      ring
    have hΔsum : ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r x) ≤
        (zHead c - z (c m)) * nsq (Aᴴ *ᵥ x) +
          ∑ r, (if r < m then 0 else gap c r * nsq (tailv r x)) := by
      rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : r < m
      · simp only [if_pos hr, htail r hr, add_zero]
        exact class_le_gap hΔ r _
      · simp only [if_neg hr, zero_mul, zero_add]
        have hg : 0 ≤ gap c r := by
          unfold gap
          split
          · next h =>
            exact sub_nonneg.2 (z_le_z (hc r).1
              (hmono.monotone (Fin.le_def.2 (Nat.le_succ _))))
          · exact le_rfl
        exact (class_le_gap hΔ r _).trans
          (mul_le_mul_of_nonneg_left (isometry_adjoint_le A hA' _) hg)
    have h3 := mul_le_mul_of_nonpos_left (isometry_adjoint_le A hA' x) hzm
    rw [form_shiftedG, hw']
    linarith
  rw [hform]
  nlinarith [mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 2 * sig u by linarith),
    mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 - sig u by linarith) hw]

end OMA.S_g_knyazev_argentati_sine.Endpoint
