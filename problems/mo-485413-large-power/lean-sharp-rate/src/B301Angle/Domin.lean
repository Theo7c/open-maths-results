/- The set `N_d`, the dominant root in the upper half plane and its angle, on the registry's
configuration space; measurability. `cpoly` and `NonrealSet` repeat, word for word, the
definitions in `B301Sharp/SharpTarget.lean` (that file ends in `sorry`, so it is not imported). -/
import B301.Final

open MeasureTheory Set Filter Topology Polynomial
open OMA.S_mo_485413_large_power B301

namespace B301Angle

noncomputable def cpoly {d : ℕ} (v : Fin d → UnitSphere d) : Polynomial ℂ :=
  (matA v).charpoly.map (algebraMap ℝ ℂ)

def NonrealSet (d : ℕ) : Set (Fin d → UnitSphere d) :=
  {v | ∃ z₀ : ℂ, z₀.im ≠ 0 ∧ (cpoly v).rootMultiplicity z₀ = 1 ∧
    ∀ z : ℂ, (cpoly v).IsRoot z → z ≠ z₀ → z ≠ (starRingEnd ℂ) z₀ → ‖z‖ < ‖z₀‖}

variable {d : ℕ}

lemma cpoly_ne_zero (v : Fin d → UnitSphere d) : cpoly v ≠ 0 :=
  ((Matrix.charpoly_monic (matA v)).map _).ne_zero

lemma eval_conj (p : ℝ[X]) (z : ℂ) : (p.map (algebraMap ℝ ℂ)).eval ((starRingEnd ℂ) z) =
    (starRingEnd ℂ) ((p.map (algebraMap ℝ ℂ)).eval z) := by
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_conj]

lemma mult_one_iff (v : Fin d → UnitSphere d) (z : ℂ) : (cpoly v).rootMultiplicity z = 1 ↔
    (cpoly v).eval z = 0 ∧ (derivative (cpoly v)).eval z ≠ 0 := by
  have h0 := cpoly_ne_zero v
  have h1 : 0 < (cpoly v).rootMultiplicity z ↔ (cpoly v).eval z = 0 := rootMultiplicity_pos h0
  have h2 : 1 < (cpoly v).rootMultiplicity z ↔
      (cpoly v).eval z = 0 ∧ (derivative (cpoly v)).eval z = 0 :=
    one_lt_rootMultiplicity_iff_isRoot h0
  constructor
  · intro h
    refine ⟨h1.1 (by omega), fun h3 => ?_⟩
    have := h2.2 ⟨h1.1 (by omega), h3⟩
    omega
  · rintro ⟨h3, h4⟩
    have h5 := h1.2 h3
    have h6 : ¬ 1 < (cpoly v).rootMultiplicity z := fun h => h4 (h2.1 h).2
    omega

lemma mult_conj (v : Fin d → UnitSphere d) (z : ℂ) (h : (cpoly v).rootMultiplicity z = 1) :
    (cpoly v).rootMultiplicity ((starRingEnd ℂ) z) = 1 := by
  rw [mult_one_iff] at h ⊢
  have e1 : (cpoly v).eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) ((cpoly v).eval z) :=
    eval_conj _ z
  have e2 : (derivative (cpoly v)).eval ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((derivative (cpoly v)).eval z) := by
    rw [cpoly, derivative_map]
    exact eval_conj _ z
  rw [e1, e2, h.1, map_zero]
  exact ⟨rfl, fun h3 => h.2 ((map_eq_zero _).1 h3)⟩

/-- `z` is the dominant eigenvalue in the open upper half plane. -/
def IsDom (v : Fin d → UnitSphere d) (z₀ : ℂ) : Prop :=
  0 < z₀.im ∧ (cpoly v).rootMultiplicity z₀ = 1 ∧
    ∀ z : ℂ, (cpoly v).IsRoot z → z ≠ z₀ → z ≠ (starRingEnd ℂ) z₀ → ‖z‖ < ‖z₀‖

lemma mem_nonrealSet_iff (v : Fin d → UnitSphere d) : v ∈ NonrealSet d ↔ ∃ z, IsDom v z := by
  constructor
  · rintro ⟨z, h1, h2, h3⟩
    rcases lt_or_gt_of_ne h1 with h | h
    · refine ⟨(starRingEnd ℂ) z, by simpa using h, mult_conj v z h2, fun y hy hy1 hy2 => ?_⟩
      rw [Complex.conj_conj] at hy2
      rw [RCLike.norm_conj]
      exact h3 y hy hy2 hy1
    · exact ⟨z, h, h2, h3⟩
  · rintro ⟨z, h1, h2, h3⟩
    exact ⟨z, h1.ne', h2, h3⟩

lemma IsDom.isRoot {v : Fin d → UnitSphere d} {z : ℂ} (h : IsDom v z) : (cpoly v).IsRoot z :=
  ((mult_one_iff v z).1 h.2.1).1

lemma IsDom.unique {v : Fin d → UnitSphere d} {z y : ℂ} (hz : IsDom v z) (hy : IsDom v y) :
    z = y := by
  by_contra hne
  have h1 : ∀ {a b : ℂ}, IsDom v a → IsDom v b → a ≠ (starRingEnd ℂ) b := by
    intro a b ha hb hab
    have := ha.1
    rw [hab, Complex.conj_im] at this
    linarith [hb.1]
  exact lt_asymm (hz.2.2 y hy.isRoot (Ne.symm hne) (h1 hy hz))
    (hy.2.2 z hz.isRoot hne (h1 hz hy))

lemma continuous_eval_cpoly (d : ℕ) :
    Continuous fun q : (Fin d → UnitSphere d) × ℂ => (cpoly q.1).eval q.2 := by
  have h : (fun q : (Fin d → UnitSphere d) × ℂ => (cpoly q.1).eval q.2) = fun q =>
      (Matrix.of fun i j => (if i = j then q.2 else 0) - ((matA q.1 i j : ℝ) : ℂ)).det := by
    funext q
    rw [cpoly, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    congr 1
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h1 : Continuous fun q : (Fin d → UnitSphere d) × ℂ => ((matA q.1 i j : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (((continuous_matA d).comp continuous_fst).matrix_elem i j)
  simp only [Matrix.of_apply]
  split_ifs
  · exact continuous_snd.sub h1
  · exact continuous_const.sub h1

/-- Projection along `ℂ` of (closed ∩ open) is Borel. -/
lemma measurable_proj {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A U : Set (Y × ℂ)} (hA : IsClosed A) (hU : IsOpen U) :
    MeasurableSet (Prod.fst '' (A ∩ U)) := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have h : Prod.fst '' (A ∩ U) = ⋃ n : ℕ, ⋃ k : ℕ,
      (Prod.fst : Y × Metric.closedBall (0 : ℂ) k → Y) ''
        ((fun q => (q.1, (q.2 : ℂ))) ⁻¹' (A ∩ F n)) := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨y, z⟩, ⟨hz1, hz2⟩, rfl⟩
      rw [← hFU] at hz2
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz2
      obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
      exact ⟨n, k, (y, ⟨z, by simpa using hk⟩), ⟨hz1, hn⟩, rfl⟩
    · rintro ⟨n, k, ⟨y, z⟩, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨(y, z), ⟨hz1, hFU ▸ mem_iUnion.2 ⟨n, hz2⟩⟩, rfl⟩
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => ?_
  have : CompactSpace (Metric.closedBall (0 : ℂ) k) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  exact (hA.inter (hF n)).preimage (by fun_prop)

lemma measurableSet_graph (d : ℕ) :
    MeasurableSet {q : (Fin d → UnitSphere d) × ℂ | IsDom q.1 q.2} := by
  have hc := continuous_eval_cpoly d
  have h1 : MeasurableSet {q : (Fin d → UnitSphere d) × ℂ | 0 < q.2.im} :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)).measurableSet
  have h2 : MeasurableSet {q : (Fin d → UnitSphere d) × ℂ | (cpoly q.1).eval q.2 = 0} :=
    (isClosed_eq hc continuous_const).measurableSet
  have h3 : MeasurableSet {q : (Fin d → UnitSphere d) × ℂ |
      (derivative (cpoly q.1)).eval q.2 ≠ 0} := by
    have hd : Measurable fun q : (Fin d → UnitSphere d) × ℂ =>
        deriv (fun z => (cpoly q.1).eval z) q.2 :=
      measurable_deriv_with_param (f := fun v z => (cpoly v).eval z) hc
    simp only [Polynomial.deriv] at hd
    exact (hd (measurableSet_singleton 0)).compl
  set A : Set (((Fin d → UnitSphere d) × ℂ) × ℂ) :=
    {q | (cpoly q.1.1).eval q.2 = 0 ∧ ‖q.1.2‖ ≤ ‖q.2‖} with hA
  set U : Set (((Fin d → UnitSphere d) × ℂ) × ℂ) :=
    {q | q.2 ≠ q.1.2 ∧ q.2 ≠ (starRingEnd ℂ) q.1.2} with hU
  have c1 : Continuous fun q : ((Fin d → UnitSphere d) × ℂ) × ℂ => q.1.2 :=
    continuous_snd.comp continuous_fst
  have c2 : Continuous fun q : ((Fin d → UnitSphere d) × ℂ) × ℂ => q.2 := continuous_snd
  have c3 : Continuous fun q : ((Fin d → UnitSphere d) × ℂ) × ℂ => (cpoly q.1.1).eval q.2 :=
    hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hAc : IsClosed A :=
    (isClosed_eq c3 continuous_const).inter (isClosed_le c1.norm c2.norm)
  have hUo : IsOpen U := by
    exact IsOpen.inter (isOpen_ne_fun c2 c1)
      (isOpen_ne_fun c2 (Complex.continuous_conj.comp c1))
  have h4 := (measurable_proj hAc hUo).compl
  have he : {q : (Fin d → UnitSphere d) × ℂ | IsDom q.1 q.2} =
      ({q | 0 < q.2.im} ∩ ({q | (cpoly q.1).eval q.2 = 0} ∩
        {q | (derivative (cpoly q.1)).eval q.2 ≠ 0})) ∩ (Prod.fst '' (A ∩ U))ᶜ := by
    ext ⟨v, z⟩
    simp only [mem_ofPred_eq, mem_inter_iff, IsDom, mult_one_iff, mem_compl_iff]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨⟨a, b⟩, ?_⟩
      rintro ⟨⟨q, y⟩, ⟨⟨hy1, hy2⟩, hy3, hy4⟩, rfl⟩
      exact absurd (c y hy1 hy3 hy4) (not_lt.2 hy2)
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨a, b, fun y hy hy1 hy2 => ?_⟩
      by_contra hlt
      exact c ⟨((v, z), y), ⟨⟨hy, not_lt.1 hlt⟩, hy1, hy2⟩, rfl⟩
  rw [he]
  exact (h1.inter (h2.inter h3)).inter h4

/-- Borel sets of dominant roots pull back to Borel sets of configurations. -/
lemma measurableSet_dom (d : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet {v : Fin d → UnitSphere d | ∃ z ∈ B, IsDom v z} := by
  have h1 : MeasurableSet ({q : (Fin d → UnitSphere d) × ℂ | IsDom q.1 q.2} ∩
      Prod.snd ⁻¹' B) := (measurableSet_graph d).inter (measurable_snd hB)
  have h2 := h1.image_of_measurable_injOn (f := Prod.fst) measurable_fst (by
    rintro ⟨v, z⟩ ⟨hz, -⟩ ⟨v', y⟩ ⟨hy, -⟩ hvv
    obtain rfl : v = v' := hvv
    exact Prod.ext rfl (IsDom.unique (v := v) hz hy))
  convert h2 using 1
  ext v
  constructor
  · rintro ⟨z, hz, hd⟩
    exact ⟨(v, z), ⟨hd, hz⟩, rfl⟩
  · rintro ⟨⟨v, z⟩, ⟨hd, hz⟩, rfl⟩
    exact ⟨z, hz, hd⟩

theorem measurableSet_nonrealSet (d : ℕ) : MeasurableSet (NonrealSet d) := by
  convert measurableSet_dom d MeasurableSet.univ using 1
  ext v
  simp [mem_nonrealSet_iff]

open Classical in
/-- The dominant root in the upper half plane on `N_d`, and `0` elsewhere. -/
noncomputable def domRoot (v : Fin d → UnitSphere d) : ℂ :=
  if h : ∃ z, IsDom v z then h.choose else 0

lemma domRoot_spec {v : Fin d → UnitSphere d} (h : v ∈ NonrealSet d) : IsDom v (domRoot v) := by
  have h' := (mem_nonrealSet_iff v).1 h
  rw [domRoot, dif_pos h']
  exact h'.choose_spec

theorem measurable_domRoot (d : ℕ) : Measurable (domRoot : (Fin d → UnitSphere d) → ℂ) := by
  classical
  intro B hB
  have h : domRoot ⁻¹' B = {v : Fin d → UnitSphere d | ∃ z ∈ B, IsDom v z} ∪
      ((NonrealSet d)ᶜ ∩ {_v | (0 : ℂ) ∈ B}) := by
    ext v
    by_cases hv : v ∈ NonrealSet d
    · have hs := domRoot_spec hv
      constructor
      · intro hvB
        exact Or.inl ⟨_, hvB, hs⟩
      · rintro (⟨z, hz, hd⟩ | ⟨hn, -⟩)
        · change domRoot v ∈ B
          rwa [hs.unique hd]
        · exact absurd hv hn
    · have h0 : domRoot v = 0 := dif_neg fun h => hv ((mem_nonrealSet_iff v).2 h)
      constructor
      · intro hvB
        refine Or.inr ⟨hv, ?_⟩
        have : domRoot v ∈ B := hvB
        rwa [h0] at this
      · rintro (⟨z, hz, hd⟩ | ⟨-, hB0⟩)
        · exact absurd ((mem_nonrealSet_iff v).2 ⟨z, hd⟩) hv
        · change domRoot v ∈ B
          rw [h0]
          exact hB0
  rw [h]
  exact (measurableSet_dom d hB).union
    ((measurableSet_nonrealSet d).compl.inter (MeasurableSet.const _))

/-- The angle `θ` of the dominant pair `r e^{±iθ}`. -/
noncomputable def domAngle (v : Fin d → UnitSphere d) : ℝ := (domRoot v).arg

theorem measurable_domAngle (d : ℕ) : Measurable (domAngle : (Fin d → UnitSphere d) → ℝ) :=
  Complex.measurable_arg.comp (measurable_domRoot d)

/-- On `N_d` the angle lies in `(0,π)`. -/
theorem domAngle_mem {v : Fin d → UnitSphere d} (h : v ∈ NonrealSet d) :
    domAngle v ∈ Ioo 0 Real.pi := by
  have him := (domRoot_spec h).1
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h0 => ?_,
    lt_of_le_of_ne (Complex.arg_le_pi _) fun h0 => ?_⟩
  · exact him.ne (Complex.arg_eq_zero_iff.1 h0.symm).2.symm
  · exact him.ne (Complex.arg_eq_pi_iff.1 h0).2.symm

end B301Angle

#print axioms B301Angle.measurable_domAngle
