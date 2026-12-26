/- Closing half of F4, part 1. No hypotheses. `P(Good_d) + P(N_d) + P(Neg_d) = 1` for `d ≥ 2`, and
`F(d) = P(N_d)/2 + P(Neg_d)` in real numbers, where `F(d)` is the registry's limsup. -/
import B301Angle.Limsup
import B301Angle.Positive

open MeasureTheory Set Filter Topology
open OMA.S_mo_485413_large_power B301 B301Angle

namespace B301Fin

/-- `F(d) = limsup_{s→∞} P(tr A^s < ‖A^s‖_F²)`, as in the registry statement. -/
noncomputable def failLimsup (d : ℕ) : ENNReal := limsup (fun s : ℕ => failProb d s) atTop

/-- The registry law is a probability measure for `d ≥ 2`. -/
lemma law_univ {d : ℕ} (hd : 2 ≤ d) : law d univ = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have : Nontrivial (E (n + 2)) := inferInstance
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (n + 2)))).mpr zero_le_one
  let e : UnitSphere (n + 2) := ⟨e₀, he₀⟩
  rw [law_apply e MeasurableSet.univ]
  simp

lemma nullMeasurableSet_neg {d : ℕ} (hd : 2 ≤ d) : NullMeasurableSet (NegSet d) (law d) :=
  (measurableSet_oddFail d).nullMeasurableSet.congr (oddFail_ae_eq hd)

/-- The three events have total probability 1. -/
theorem prob_total {d : ℕ} (hd : 2 ≤ d) :
    (law d (GoodSet d)).toReal + (law d (NonrealSet d)).toReal + (law d (NegSet d)).toReal = 1 := by
  have hneg := nullMeasurableSet_neg hd
  have hN : NullMeasurableSet (NonrealSet d) (law d) := (measurableSet_nonrealSet d).nullMeasurableSet
  have h1 : law d (NonrealSet d ∪ NegSet d) = law d (NonrealSet d) + law d (NegSet d) :=
    measure_union₀ hneg (disjoint_neg_nonreal d).symm.aedisjoint
  have hdis : Disjoint (GoodSet d) (NonrealSet d ∪ NegSet d) :=
    Set.disjoint_union_right.2 ⟨disjoint_good_nonreal d, disjoint_good_neg d⟩
  have h2 : law d (GoodSet d ∪ (NonrealSet d ∪ NegSet d)) =
      law d (GoodSet d) + law d (NonrealSet d ∪ NegSet d) :=
    measure_union₀ (hN.union hneg) hdis.aedisjoint
  have h3 : law d (GoodSet d ∪ (NonrealSet d ∪ NegSet d)) = 1 := by
    have h4 : (GoodSet d ∪ (NonrealSet d ∪ NegSet d) : Set (Fin d → UnitSphere d)) =ᵐ[law d]
        univ := by
      refine eventuallyEq_univ.2 ?_
      filter_upwards [ae_mem_cover hd] with v hv
      rw [← Set.union_assoc]
      exact hv
    rw [measure_congr h4, law_univ hd]
  rw [h2, h1] at h3
  have h5 := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h5
  linarith

/-- `P(N_d) ≤ 1 - P(Good_d)`. -/
lemma nonreal_le {d : ℕ} (hd : 2 ≤ d) :
    (law d (NonrealSet d)).toReal ≤ 1 - (law d (GoodSet d)).toReal := by
  have h1 := prob_total hd
  have h2 : 0 ≤ (law d (NegSet d)).toReal := ENNReal.toReal_nonneg
  linarith

/-- E5 in real numbers. -/
lemma failLimsup_toReal {d : ℕ} (hd : 2 ≤ d) : (failLimsup d).toReal =
    (law d (NonrealSet d)).toReal / 2 + (law d (NegSet d)).toReal := by
  have h : failLimsup d = law d (NonrealSet d) / 2 + law d (NegSet d) := failLimsup_eq hd
  have h1 : law d (NonrealSet d) / 2 ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
  rw [h, ENNReal.toReal_add h1 (measure_ne_top _ _), ENNReal.toReal_div, ENNReal.toReal_ofNat]

/-- `F(d)` through `P(N_d)` and `P(Good_d)` only. -/
theorem failLimsup_good {d : ℕ} (hd : 2 ≤ d) : (failLimsup d).toReal =
    (1 - (law d (GoodSet d)).toReal) - (law d (NonrealSet d)).toReal / 2 := by
  have h1 := prob_total hd
  rw [failLimsup_toReal hd]
  linarith

/-- `F(d) > 0` for every `d ≥ 3`. -/
theorem failLimsup_pos {d : ℕ} (hd : 3 ≤ d) : 0 < (failLimsup d).toReal := by
  have h1 := law_nonreal_toReal_pos hd
  have h2 : 0 ≤ (law d (NegSet d)).toReal := ENNReal.toReal_nonneg
  rw [failLimsup_toReal (by omega)]
  linarith

end B301Fin

#print axioms B301Fin.prob_total
#print axioms B301Fin.failLimsup_good
#print axioms B301Fin.failLimsup_pos
