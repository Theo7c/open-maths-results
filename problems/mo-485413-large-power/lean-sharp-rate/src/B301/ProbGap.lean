/- B3-01 probability half: Parts 5 and 6: gap and smallest eigenvalue -/
import B301.ProbResolvent

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

/-! ## Helpers for this module (prefix `pg_`)

### Unit normals -/

/-- Fewer than `d` vectors in `ℝ^d` have a common unit normal. -/
theorem pg_exists_unit_normal {d k : ℕ} (hk : k < d) (v : Fin k → E d) :
    ∃ w : E d, ‖w‖ = 1 ∧ ∀ j, ⟪v j, w⟫ = 0 := by
  let f : E d →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun j => innerₛₗ ℝ (v j)
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have hj : ∀ j, ⟪v j, u⟫ = 0 := fun j => congrFun (LinearMap.mem_ker.mp hu) j
  refine ⟨‖u‖⁻¹ • u, ?_, fun j => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right, hj j, mul_zero]

/-- Fewer than `d - 1` vectors in `ℝ^d` have two orthonormal common normals. -/
theorem pg_exists_normal_pair {d k : ℕ} (hk : k + 1 < d) (v : Fin k → E d) :
    ∃ w₀ w₁ : E d, ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫ = 0 ∧
      (∀ j, ⟪v j, w₀⟫ = 0) ∧ ∀ j, ⟪v j, w₁⟫ = 0 := by
  obtain ⟨w₀, h₀, hv₀⟩ := pg_exists_unit_normal (Nat.lt_of_succ_lt hk) v
  obtain ⟨w₁, h₁, hv₁⟩ := pg_exists_unit_normal hk (Fin.cons w₀ v : Fin (k + 1) → E d)
  exact ⟨w₀, w₁, h₀, h₁, by simpa using hv₁ 0, hv₀, fun j => by simpa using hv₁ j.succ⟩

theorem pg_continuous_inner {d : ℕ} (w : E d) : Continuous fun x : E d => ⟪w, x⟫ :=
  continuous_const.inner continuous_id

theorem pg_measurable_inner {d : ℕ} (w : E d) : Measurable fun x : E d => ⟪w, x⟫ :=
  (pg_continuous_inner w).measurable

/-! ### Tonelli in one or two columns -/

theorem pg_mp {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm
      (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n + 1) => μ) :=
  MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) (fun _ => μ) i)

/-- Almost-everywhere inclusion of events. -/
theorem pg_measure_le_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (hp : ∀ᵐ x ∂μ, p x) {s t : Set α} (h : ∀ x, p x → x ∈ s → x ∈ t) : μ s ≤ μ t := by
  have hsub : s ⊆ t ∪ {x | ¬ p x} := by
    intro x hx
    by_cases hpx : p x
    · exact Or.inl (h x hpx hx)
    · exact Or.inr hpx
  calc μ s ≤ μ (t ∪ {x | ¬ p x}) := measure_mono hsub
    _ ≤ μ t + μ {x | ¬ p x} := measure_union_le _ _
    _ = μ t := by rw [ae_iff.mp hp, add_zero]

/-- Measure of a set in a product of `n + 1` copies, sliced in coordinate `i`. -/
theorem pg_measure_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) {s : Set (Fin (n + 1) → α)} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin (n + 1) => μ) s
      = ∫⁻ x', μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s}
          ∂(Measure.pi fun _ : Fin n => μ) := by
  have he := pg_mp μ i
  exact (he.measure_preimage hs.nullMeasurableSet).symm.trans
    (Measure.prod_apply_symm (he.measurable hs))

/-- The slice measure is a measurable function of the other coordinates. -/
theorem pg_measurable_slice {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin (n + 1)) {s : Set (Fin (n + 1) → α)}
    (hs : MeasurableSet s) :
    Measurable fun x' : Fin n → α => μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s} := by
  have hs' : MeasurableSet
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm ⁻¹' s) :=
    (MeasurableEquiv.measurable _) hs
  exact measurable_measure_prodMk_right (μ := μ) hs'

/-- A bound that is uniform over slices bounds the whole probability. -/
theorem pg_slice {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) {s : Set (Fin (n + 1) → α)} (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ x' : Fin n → α, μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s} ≤ c) :
    (Measure.pi fun _ : Fin (n + 1) => μ) s ≤ c := by
  rw [pg_measure_eq μ i hs]
  calc ∫⁻ x', μ {a | (i.insertNth a x' : Fin (n + 1) → α) ∈ s} ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫⁻ _, c ∂(Measure.pi fun _ : Fin n => μ) := lintegral_mono fun x' => h x'
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- Tonelli for a function, sliced in coordinate `j`. -/
theorem pg_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (j : Fin (n + 1)) {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (h : ∀ x' : Fin n → α, ∫⁻ b, f (j.insertNth b x' : Fin (n + 1) → α) ∂μ ≤ c) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤ c := by
  have he := pg_mp μ j
  have h1 : ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫⁻ x', ∫⁻ b, f (j.insertNth b x' : Fin (n + 1) → α) ∂μ
          ∂(Measure.pi fun _ : Fin n => μ) :=
    (he.lintegral_comp hf).symm.trans (lintegral_prod_symm' _ (hf.comp he.measurable))
  rw [h1]
  calc ∫⁻ x', ∫⁻ b, f (j.insertNth b x' : Fin (n + 1) → α) ∂μ ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫⁻ _, c ∂(Measure.pi fun _ : Fin n => μ) := lintegral_mono fun x' => h x'
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- Two-step version: first coordinate `i`, then coordinate `j` of the rest. -/
theorem pg_slice_two {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) {s : Set (Fin (n + 2) → α)}
    (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ x' : Fin n → α, ∫⁻ b, μ {a | (i.insertNth a
        (j.insertNth b x' : Fin (n + 1) → α) : Fin (n + 2) → α) ∈ s} ∂μ ≤ c) :
    (Measure.pi fun _ : Fin (n + 2) => μ) s ≤ c := by
  rw [pg_measure_eq μ i hs]
  exact pg_lintegral_le μ j (pg_measurable_slice μ i hs) h

/-! ## Part 5 (e). Gap bound. ELEMENTARY ROUTE

No eigenvectors, no positivity of `mu`, no rank assumption, and no measurable selection. -/

/-- "`l₁ ≤ (1-δ) l₂`" for `X Xᵀ`, in variational form: `u` witnesses a small value and `w` a
hyperplane on which the quadratic form is large. Meaningful for `d ≥ 2`. -/
def GapAmb {d : ℕ} (δ : ℝ) (x : Cols d) : Prop :=
  ∃ w u : UnitSphere d, ∀ y : E d,
    (∑ j, ⟪x j, (u : E d)⟫ ^ 2) * ‖y - ⟪(w : E d), y⟫ • (w : E d)‖ ^ 2
      ≤ (1 - δ) * ∑ j, ⟪x j, y - ⟪(w : E d), y⟫ • (w : E d)⟫ ^ 2

/-- The witness set whose projection is the gap event. -/
theorem pg_isClosed_witness {d : ℕ} (δ : ℝ) :
    IsClosed {p : (UnitSphere d × UnitSphere d) × Cols d | ∀ y : E d,
      (∑ j, ⟪p.2 j, (p.1.2 : E d)⟫ ^ 2) * ‖y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d)‖ ^ 2
        ≤ (1 - δ) * ∑ j, ⟪p.2 j, y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d)⟫ ^ 2} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun y => ?_
  have c1 : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d => (p.1.1 : E d) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d => (p.1.2 : E d) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have cj : ∀ j, Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d => p.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  have cP : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
      y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d) := by
    have cI : Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
        ⟪(p.1.1 : E d), y⟫ := c1.inner continuous_const
    exact continuous_const.sub (cI.smul c1)
  have cL : ∀ j, Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
      ⟪p.2 j, (p.1.2 : E d)⟫ := fun j => (cj j).inner c2
  have cR : ∀ j, Continuous fun p : (UnitSphere d × UnitSphere d) × Cols d =>
      ⟪p.2 j, y - ⟪(p.1.1 : E d), y⟫ • (p.1.1 : E d)⟫ := fun j => (cj j).inner cP
  exact isClosed_le
    ((continuous_finsetSum _ fun j _ => (cL j).pow 2).mul (cP.norm.pow 2))
    (continuous_const.mul (continuous_finsetSum _ fun j _ => (cR j).pow 2))

/-- Closed, hence measurable: projection of a closed set along a compact factor. -/
theorem isClosed_gapAmb {d : ℕ} (δ : ℝ) : IsClosed {x : Cols d | GapAmb δ x} := by
  have h := isClosedMap_snd_of_compactSpace _ (pg_isClosed_witness (d := d) δ)
  convert h using 1
  ext x
  constructor
  · rintro ⟨w, u, hwu⟩
    exact ⟨((w, u), x), hwu, rfl⟩
  · rintro ⟨⟨⟨w, u⟩, x'⟩, hwu, rfl⟩
    exact ⟨w, u, hwu⟩

/-- For FIXED other columns: a kernel vector `w₀` and a minimiser `w₁` on `w₀^⊥`. -/
theorem exists_kernel_and_minimiser {n : ℕ} (x' : Fin (n + 1) → E (n + 2)) :
    ∃ (w₀ w₁ : E (n + 2)) (m : ℝ), ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫ = 0 ∧ 0 ≤ m ∧
      (∀ j, ⟪x' j, w₀⟫ = 0) ∧ (∑ j, ⟪x' j, w₁⟫ ^ 2 = m) ∧
      ∀ y, ⟪w₀, y⟫ = 0 → m * ‖y‖ ^ 2 ≤ ∑ j, ⟪x' j, y⟫ ^ 2 := by
  obtain ⟨w₀, h₀, hk⟩ := pg_exists_unit_normal (Nat.lt_succ_self (n + 1)) x'
  obtain ⟨z, hz, hz0⟩ := pg_exists_unit_normal (d := n + 2) (k := 1) (by omega) (fun _ => w₀)
  have hQ : Continuous fun y : E (n + 2) => ∑ j, ⟪x' j, y⟫ ^ 2 :=
    continuous_finsetSum _ fun j _ => (pg_continuous_inner (x' j)).pow 2
  have hK : IsCompact (Metric.sphere (0 : E (n + 2)) 1 ∩ {y | ⟪w₀, y⟫ = 0}) :=
    (isCompact_sphere _ _).inter_right
      (isClosed_eq (pg_continuous_inner w₀) continuous_const)
  obtain ⟨w₁, ⟨hs, ho⟩, hmin⟩ := hK.exists_isMinOn
    ⟨z, mem_sphere_zero_iff_norm.mpr hz, hz0 0⟩ hQ.continuousOn
  refine ⟨w₀, w₁, ∑ j, ⟪x' j, w₁⟫ ^ 2, h₀, mem_sphere_zero_iff_norm.mp hs, ho,
    Finset.sum_nonneg fun _ _ => sq_nonneg _, hk, rfl, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    simp
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E (n + 2)) 1 ∩ {y | ⟪w₀, y⟫ = 0} := by
    constructor
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · show ⟪w₀, ‖y‖⁻¹ • y⟫ = 0
      rw [real_inner_smul_right, hy, mul_zero]
  have h : ∑ j, ⟪x' j, w₁⟫ ^ 2 ≤ ∑ j, ⟪x' j, ‖y‖⁻¹ • y⟫ ^ 2 := isMinOn_iff.mp hmin _ hmem
  have hsc : ∑ j, ⟪x' j, ‖y‖⁻¹ • y⟫ ^ 2 = ‖y‖⁻¹ ^ 2 * ∑ j, ⟪x' j, y⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, mul_pow]
  rw [hsc] at h
  calc (∑ j, ⟪x' j, w₁⟫ ^ 2) * ‖y‖ ^ 2
      ≤ (‖y‖⁻¹ ^ 2 * ∑ j, ⟪x' j, y⟫ ^ 2) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ∑ j, ⟪x' j, y⟫ ^ 2 := by
        rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]

/-- The normalised test vector. The degenerate case `b₀ = b₁ = 0` uses `w₀` itself. -/
theorem pg_test_vector {n : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (x' : Fin (n + 1) → E (n + 2)) (w₀ w₁ : E (n + 2)) (m : ℝ)
    (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫ = 0) (hm : 0 ≤ m)
    (hker : ∀ j, ⟪x' j, w₀⟫ = 0) (hw₁ : ∑ j, ⟪x' j, w₁⟫ ^ 2 = m)
    (x₀ : E (n + 2)) (hb : δ * ⟪w₀, x₀⟫ ^ 2 ≤ (1 - δ) * ⟪w₁, x₀⟫ ^ 2) :
    ∃ u : E (n + 2), ‖u‖ = 1 ∧ ⟪x₀, u⟫ ^ 2 + ∑ j, ⟪x' j, u⟫ ^ 2 ≤ (1 - δ) * m := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪w₀, x₀⟫ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪w₁, x₀⟫ := ⟨_, rfl⟩
  have hp' : ⟪x₀, w₀⟫ = p := by rw [real_inner_comm w₀ x₀, hp]
  have hq' : ⟪x₀, w₁⟫ = q := by rw [real_inner_comm w₁ x₀, hq]
  rw [← hp, ← hq] at hb
  by_cases hN : p ^ 2 + q ^ 2 = 0
  · have hp0 : p = 0 := by
      have : p ^ 2 = 0 := by linarith [sq_nonneg p, sq_nonneg q]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    refine ⟨w₀, h₀, ?_⟩
    have hsum : ∑ j, ⟪x' j, w₀⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hker j]; norm_num
    rw [hp', hp0, hsum]
    have := mul_nonneg hpos.le hm
    linarith
  · have hNpos : 0 < p ^ 2 + q ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hN)
    obtain ⟨v, hv⟩ : ∃ v, v = q • w₀ - p • w₁ := ⟨_, rfl⟩
    have hvv : ⟪v, v⟫ = p ^ 2 + q ^ 2 := by
      rw [hv]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    have hvn : ‖v‖ ^ 2 = p ^ 2 + q ^ 2 := by rw [← real_inner_self_eq_norm_sq, hvv]
    have hvne : ‖v‖ ≠ 0 := by
      intro h
      rw [h] at hvn
      apply hN
      rw [← hvn]
      norm_num
    have hx₀v : ⟪x₀, v⟫ = 0 := by
      rw [hv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hp', hq']
      ring
    have hxv : ∀ j, ⟪x' j, v⟫ = -p * ⟪x' j, w₁⟫ := by
      intro j
      rw [hv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hker j]
      ring
    have hSv : ∑ j, ⟪x' j, v⟫ ^ 2 = p ^ 2 * m := by
      rw [← hw₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxv j]
      ring
    have hSu : ∑ j, ⟪x' j, ‖v‖⁻¹ • v⟫ ^ 2 = ‖v‖⁻¹ ^ 2 * (p ^ 2 * m) := by
      rw [← hSv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_pow]
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvne]
    · rw [hSu, real_inner_smul_right, hx₀v, mul_zero, inv_pow, hvn]
      have h1 : p ^ 2 ≤ (1 - δ) * (p ^ 2 + q ^ 2) := by linarith
      have h2 : p ^ 2 * m ≤ (1 - δ) * (p ^ 2 + q ^ 2) * m := mul_le_mul_of_nonneg_right h1 hm
      calc (0 : ℝ) ^ 2 + (p ^ 2 + q ^ 2)⁻¹ * (p ^ 2 * m)
          = (p ^ 2 + q ^ 2)⁻¹ * (p ^ 2 * m) := by ring
        _ ≤ (p ^ 2 + q ^ 2)⁻¹ * ((1 - δ) * (p ^ 2 + q ^ 2) * m) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hNpos).le
        _ = ((p ^ 2 + q ^ 2)⁻¹ * (p ^ 2 + q ^ 2)) * ((1 - δ) * m) := by ring
        _ = (1 - δ) * m := by rw [inv_mul_cancel₀ hN, one_mul]

/-- Deterministic test vector `b₁ w₀ - b₀ w₁`, orthogonal to the new column `x₀`. -/
theorem gapAmb_of_projections {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (x' : Fin (n + 1) → E (n + 2)) (w₀ w₁ : E (n + 2)) (m : ℝ)
    (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫ = 0) (hm : 0 ≤ m)
    (hker : ∀ j, ⟪x' j, w₀⟫ = 0) (hw₁ : ∑ j, ⟪x' j, w₁⟫ ^ 2 = m)
    (hmin : ∀ y, ⟪w₀, y⟫ = 0 → m * ‖y‖ ^ 2 ≤ ∑ j, ⟪x' j, y⟫ ^ 2)
    (x₀ : E (n + 2)) (hb : δ * ⟪w₀, x₀⟫ ^ 2 ≤ (1 - δ) * ⟪w₁, x₀⟫ ^ 2) :
    GapAmb δ (Fin.cons x₀ x' : Cols (n + 2)) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨u, hu, hSu⟩ := pg_test_vector hδ1 x' w₀ w₁ m h₀ h₁ h01 hm hker hw₁ x₀ hb
  refine ⟨⟨w₀, mem_sphere_zero_iff_norm.mpr h₀⟩, ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩,
    fun y => ?_⟩
  show (∑ j, ⟪(Fin.cons x₀ x' : Cols (n + 2)) j, u⟫ ^ 2) * ‖y - ⟪w₀, y⟫ • w₀‖ ^ 2
      ≤ (1 - δ) * ∑ j, ⟪(Fin.cons x₀ x' : Cols (n + 2)) j, y - ⟪w₀, y⟫ • w₀⟫ ^ 2
  have hP : ⟪w₀, y - ⟪w₀, y⟫ • w₀⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h₀]
    ring
  generalize y - ⟪w₀, y⟫ • w₀ = z at hP ⊢
  have key : ∀ v : E (n + 2), ∑ j, ⟪(Fin.cons x₀ x' : Cols (n + 2)) j, v⟫ ^ 2
      = ⟪x₀, v⟫ ^ 2 + ∑ j, ⟪x' j, v⟫ ^ 2 := fun v =>
    (Fin.sum_univ_succ _).trans (by simp only [Fin.cons_zero, Fin.cons_succ])
  rw [key u, key z]
  have hz := hmin z hP
  calc (⟪x₀, u⟫ ^ 2 + ∑ j, ⟪x' j, u⟫ ^ 2) * ‖z‖ ^ 2
      ≤ ((1 - δ) * m) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hSu (sq_nonneg _)
    _ = (1 - δ) * (m * ‖z‖ ^ 2) := mul_assoc _ _ _
    _ ≤ (1 - δ) * (⟪x₀, z⟫ ^ 2 + ∑ j, ⟪x' j, z⟫ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        linarith [sq_nonneg ⟪x₀, z⟫]

/-- Conditional form: for every fixed `x'`. -/
theorem gap_slice {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (x' : Fin (n + 1) → E (n + 2)) :
    stdGaussian (E (n + 2)) {x₀ | ¬ GapAmb δ (Fin.cons x₀ x' : Cols (n + 2))}
      ≤ ENNReal.ofReal √(2 * δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have hq0 : 0 ≤ δ / (1 - δ) := (div_pos hδ hpos).le
  obtain ⟨w₀, w₁, m, h₀, h₁, h01, hm, hker, hw₁, hmin⟩ := exists_kernel_and_minimiser x'
  have hsub : {x₀ | ¬ GapAmb δ (Fin.cons x₀ x' : Cols (n + 2))}
      ⊆ (fun x : E (n + 2) => (⟪w₀, x⟫, ⟪w₁, x⟫)) ⁻¹'
        {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} := by
    intro x₀ hx
    by_contra hcon
    have h : √(δ / (1 - δ)) * |⟪w₀, x₀⟫| ≤ |⟪w₁, x₀⟫| := not_lt.mp hcon
    have h2 : (√(δ / (1 - δ)) * |⟪w₀, x₀⟫|) ^ 2 ≤ |⟪w₁, x₀⟫| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) h 2
    rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt hq0] at h2
    refine hx (gapAmb_of_projections hδ (by linarith) x' w₀ w₁ m h₀ h₁ h01 hm hker hw₁ hmin x₀ ?_)
    calc δ * ⟪w₀, x₀⟫ ^ 2 = (1 - δ) * (δ / (1 - δ) * ⟪w₀, x₀⟫ ^ 2) := by
          rw [← mul_assoc, ← mul_div_assoc, mul_comm (1 - δ) δ, mul_div_assoc,
            div_self hpos.ne', mul_one]
      _ ≤ (1 - δ) * ⟪w₁, x₀⟫ ^ 2 := mul_le_mul_of_nonneg_left h2 hpos.le
  have hf : Measurable fun x : E (n + 2) => (⟪w₀, x⟫, ⟪w₁, x⟫) :=
    (pg_measurable_inner w₀).prodMk (pg_measurable_inner w₁)
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  calc stdGaussian (E (n + 2)) {x₀ | ¬ GapAmb δ (Fin.cons x₀ x' : Cols (n + 2))}
      ≤ stdGaussian (E (n + 2)) ((fun x : E (n + 2) => (⟪w₀, x⟫, ⟪w₁, x⟫)) ⁻¹'
          {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|}) := measure_mono hsub
    _ = ((stdGaussian (E (n + 2))).map fun x => (⟪w₀, x⟫, ⟪w₁, x⟫))
          {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} := (Measure.map_apply hf hmeas).symm
    _ = (γ.prod γ) {p : ℝ × ℝ | |p.2| < √(δ / (1 - δ)) * |p.1|} := by
        rw [map_pair_stdGaussian w₀ w₁ h₀ h₁ h01]
    _ ≤ ENNReal.ofReal √(δ / (1 - δ)) := gaussian_ratio (Real.sqrt_nonneg _)
    _ ≤ ENNReal.ofReal √(2 * δ) := by
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        rw [div_le_iff₀ hpos]
        have h3 : 0 ≤ δ * (1 - 2 * δ) := mul_nonneg hδ.le (by linarith)
        linarith [h3, (by ring : 2 * δ * (1 - δ) = δ + δ * (1 - 2 * δ))]

/-- **(e)** `Pr(l₁/l₂ > 1-δ) ≤ √(2δ)`, by `measurePreserving_piFinSuccAbove` and Tonelli. -/
theorem gap_bound {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    gaussCols d {x | ¬ GapAmb δ x} ≤ ENNReal.ofReal √(2 * δ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hs : MeasurableSet {x : Cols (n + 2) | ¬ GapAmb δ x} :=
    (isClosed_gapAmb δ).measurableSet.compl
  unfold gaussCols
  refine pg_slice (stdGaussian (E (n + 2))) 0 hs fun x' => ?_
  have e : ∀ a : E (n + 2),
      (Fin.insertNth 0 a x' : Fin (n + 2) → E (n + 2)) = Fin.cons a x' :=
    fun a => Fin.insertNth_zero' a x'
  refine le_trans (measure_mono fun a ha => ?_) (gap_slice hδ hδ1 x')
  have ha' : ¬ GapAmb δ (Fin.insertNth 0 a x' : Cols (n + 2)) := ha
  rw [e] at ha'
  exact ha'

/-! ## Part 6 (f). Smallest eigenvalue, and `Sig = O_P(1)`. ELEMENTARY ROUTE

### Algebra of `R = M⁻¹` -/

theorem pg_gram_mul_inv {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) :
    gramM x * invM x = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hx))

theorem pg_inv_mul_gram {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) :
    invM x * gramM x = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hx))

/-- For dependent columns Mathlib's inverse is `0`. -/
theorem pg_invM_eq_zero {d : ℕ} {x : Cols d} (hx : ¬ LinearIndependent ℝ x) : invM x = 0 :=
  Matrix.nonsing_inv_apply_not_isUnit _ fun h =>
    hx (Matrix.det_gram_ne_zero_iff_linearIndependent.mp h.ne_zero)

/-- The dual vector `X R e_i`. -/
def pgDual {d : ℕ} (x : Cols d) (i : Fin d) : E d := ∑ l, invM x l i • x l

theorem pg_inner_dual {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i k : Fin d) :
    ⟪x k, pgDual x i⟫ = if k = i then 1 else 0 := by
  have h := congrFun (congrFun (pg_gram_mul_inv hx) k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, pgDual, inner_sum]
  exact Finset.sum_congr rfl fun l _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)

/-- A vector orthogonal to all columns but the `i`-th is a multiple of the dual vector. -/
theorem pg_eq_smul_dual {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i : Fin d) (w : E d)
    (hw : ∀ k, k ≠ i → ⟪x k, w⟫ = 0) : w = ⟪x i, w⟫ • pgDual x i := by
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : ∀ k, ⟪x k, w - ⟪x i, w⟫ • pgDual x i⟫ = 0 := by
    intro k
    rw [inner_sub_right, real_inner_smul_right, pg_inner_dual hx]
    by_cases hk : k = i
    · rw [if_pos hk, hk, mul_one, sub_self]
    · rw [if_neg hk, hw k hk, mul_zero, sub_zero]
  have hall : ∀ z : E d, ⟪z, w - ⟪x i, w⟫ • pgDual x i⟫ = 0 := by
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨k, rfl⟩ := hz; exact hv k
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (w - ⟪x i, w⟫ • pgDual x i)))

/-- `1/R_ii` is the squared component of `x i` along a unit normal of the other columns. -/
theorem pg_residual {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) (i : Fin d) {w : E d}
    (hw1 : ‖w‖ = 1) (hw : ∀ k, k ≠ i → ⟪x k, w⟫ = 0) : (invM x i i)⁻¹ = ⟪w, x i⟫ ^ 2 := by
  have h := pg_eq_smul_dual hx i w hw
  have h1 : ⟪w, pgDual x i⟫ = invM x i i * ⟪x i, w⟫ := by
    rw [pgDual, inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_comm (x i) w]
    · intro l _ hl
      rw [real_inner_smul_right, real_inner_comm (x l) w, hw l hl, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : ⟪w, w⟫ = ⟪x i, w⟫ * ⟪w, pgDual x i⟫ :=
    (congrArg (fun z => ⟪w, z⟫) h).trans (real_inner_smul_right _ _ _)
  rw [real_inner_self_eq_norm_sq, hw1, one_pow, h1] at h2
  refine inv_eq_of_mul_eq_one_right ?_
  rw [real_inner_comm (x i) w]
  linarith [h2, (by ring : invM x i i * ⟪x i, w⟫ ^ 2 = ⟪x i, w⟫ * (invM x i i * ⟪x i, w⟫))]

/-- Quadratic form of the Gram matrix. -/
theorem pg_norm_comb_sq {d : ℕ} (x : Cols d) (c : Fin d → ℝ) :
    ‖∑ j, c j • x j‖ ^ 2 = dotProduct c ((gramM x).mulVec c) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  show _ = ∑ a, c a * ∑ b, gramM x a b * c b
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)

theorem pg_lamMin_nonneg {d : ℕ} (x : Cols d) : 0 ≤ lamMin x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨c, _, rfl⟩
  exact sq_nonneg _

/-- The variational inequality for an arbitrary vector. -/
theorem pg_lamMin_le {d : ℕ} (x : Cols d) (c : E d) :
    lamMin x * ‖c‖ ^ 2 ≤ ‖∑ j, c j • x j‖ ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    simp
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hmem : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hbdd : BddBelow ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, _, rfl⟩
    exact sq_nonneg _
  have h1 : lamMin x ≤ ‖∑ j, (‖c‖⁻¹ • c) j • x j‖ ^ 2 := csInf_le hbdd ⟨_, hmem, rfl⟩
  have h2 : ∑ j, (‖c‖⁻¹ • c) j • x j = ‖c‖⁻¹ • ∑ j, c j • x j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [h2, norm_smul, norm_inv, norm_norm, mul_pow] at h1
  calc lamMin x * ‖c‖ ^ 2
      ≤ (‖c‖⁻¹ ^ 2 * ‖∑ j, c j • x j‖ ^ 2) * ‖c‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ‖∑ j, c j • x j‖ ^ 2 := by
        rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]

/-- The same in matrix language. -/
theorem pg_lam_quad {d : ℕ} (x : Cols d) (c : Fin d → ℝ) :
    lamMin x * dotProduct c c ≤ dotProduct c ((gramM x).mulVec c) := by
  have h := pg_lamMin_le x (WithLp.toLp 2 c)
  have h1 : ‖(WithLp.toLp 2 c : E d)‖ ^ 2 = dotProduct c c := by
    rw [EuclideanSpace.real_norm_sq_eq]
    show ∑ a, c a ^ 2 = ∑ a, c a * c a
    exact Finset.sum_congr rfl fun a _ => sq (c a)
  rw [h1] at h
  rw [← pg_norm_comb_sq]
  exact h

/-- Column `i` of a right inverse solves the linear system with right-hand side `e_i`. -/
theorem pg_mulVec_col {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A * B = 1) (i : Fin d) :
    A.mulVec (fun j => B j i) = Pi.single i 1 := by
  funext k
  have hk := congrFun (congrFun h k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at hk
  show ∑ l, A k l * B l i = _
  rw [hk, Pi.single_apply]

/-- Test vector `R e_i`: `l₁ ≤ R_ii / ∑_j R_ji²`. Same as `g²/(1+|a|²)` in [E] section C. -/
theorem lamMin_le_inv_col {d : ℕ} (x : Cols d) (hx : LinearIndependent ℝ x) (i : Fin d) :
    lamMin x ≤ invM x i i / ∑ j, invM x j i ^ 2 := by
  have hcol := pg_mulVec_col (pg_gram_mul_inv hx) i
  have h := pg_lam_quad x (fun j => invM x j i)
  rw [hcol, dotProduct_single_one] at h
  have hcc : dotProduct (fun j => invM x j i) (fun j => invM x j i) = ∑ j, invM x j i ^ 2 := by
    show ∑ j, invM x j i * invM x j i = _
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [hcc] at h
  have hpos : 0 < ∑ j, invM x j i ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_
    have hz : ∀ j, invM x j i = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (invM x j i)).mp h0.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have h1 : (∑ l, gramM x i l * invM x l i) = 1 := by
      have := congrFun (congrFun (pg_gram_mul_inv hx) i) i
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 : (∑ l, gramM x i l * invM x l i) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hz l, mul_zero]
    linarith
  rw [le_div_iff₀ hpos]
  exact h

/-! ### One-dimensional Gaussian facts along a unit vector -/

theorem pg_map_inner_unit {d : ℕ} {w : E d} (hw : ‖w‖ = 1) :
    (stdGaussian (E d)).map (fun x => ⟪w, x⟫) = γ := by
  have h := map_inner_stdGaussian w
  have hn : ‖w‖₊ = 1 := NNReal.eq hw
  rw [hn, one_pow] at h
  exact h

theorem pg_integral_sq : ∫ z, z ^ 2 ∂γ = 1 := by
  have h := variance_of_integral_eq_zero (μ := γ) (X := fun z : ℝ => z) aemeasurable_id'
    integral_id_gaussianReal
  exact h.symm.trans (variance_fun_id_gaussianReal.trans NNReal.coe_one)

theorem pg_lintegral_sq : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂γ = 1 := by
  have hint : Integrable (fun z : ℝ => z ^ 2) γ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => sq_nonneg z),
    pg_integral_sq, ENNReal.ofReal_one]

theorem pg_lintegral_inner_sq {d : ℕ} {w : E d} (hw : ‖w‖ = 1) :
    ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d) = 1 := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
  have h : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂((stdGaussian (E d)).map fun x => ⟪w, x⟫)
      = ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d) :=
    lintegral_map hm (pg_measurable_inner w)
  rw [← h, pg_map_inner_unit hw]
  exact pg_lintegral_sq

/-- Markov for one squared projection. -/
theorem pg_sq_tail {d : ℕ} {w : E d} (hw : ‖w‖ = 1) {s : ℝ} (hs : 0 < s) :
    stdGaussian (E d) {a | s ≤ ⟪w, a⟫ ^ 2} ≤ ENNReal.ofReal (1 / s) := by
  have hf : Measurable fun a : E d => ENNReal.ofReal (⟪w, a⟫ ^ 2) :=
    ((pg_measurable_inner w).pow_const 2).ennreal_ofReal
  calc stdGaussian (E d) {a | s ≤ ⟪w, a⟫ ^ 2}
      ≤ stdGaussian (E d) {a | ENNReal.ofReal s ≤ ENNReal.ofReal (⟪w, a⟫ ^ 2)} :=
        measure_mono fun a ha => ENNReal.ofReal_le_ofReal ha
    _ ≤ (∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d)) / ENNReal.ofReal s :=
        meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.mpr hs).ne'
          ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / s) := by
        rw [pg_lintegral_inner_sq hw, ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_one]

/-- `1/R_ii` is the squared distance of `x i` to the span of the others: chi-square, one degree
of freedom. Markov's inequality is enough. -/
theorem residual_tail {d : ℕ} (i : Fin d) {s : ℝ} (hs : 0 < s) :
    gaussCols d {x | s < (invM x i i)⁻¹} ≤ ENNReal.ofReal (1 / s) := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    have hS : MeasurableSet {x : Cols (n + 1) | s < (invM x i i)⁻¹} :=
      measurableSet_lt measurable_const (measurable_invM_entry i i).inv
    unfold gaussCols
    refine pg_slice (stdGaussian (E (n + 1))) i hS fun x' => ?_
    obtain ⟨w, hw1, hw⟩ := pg_exists_unit_normal (Nat.lt_succ_self n) x'
    refine (measure_mono ?_).trans (pg_sq_tail hw1 hs)
    intro a ha
    have ha' : s < (invM (i.insertNth a x' : Cols (n + 1)) i i)⁻¹ := ha
    show s ≤ ⟪w, a⟫ ^ 2
    by_cases hx : LinearIndependent ℝ (i.insertNth a x' : Cols (n + 1))
    · have hperp : ∀ k, k ≠ i → ⟪(i.insertNth a x' : Cols (n + 1)) k, w⟫ = 0 := by
        intro k hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]
        exact hw j
      rw [pg_residual hx i hw1 hperp, Fin.insertNth_apply_same] at ha'
      exact ha'.le
    · rw [pg_invM_eq_zero hx, Matrix.zero_apply, inv_zero] at ha'
      exact absurd ha' (not_lt.mpr hs.le)

/-! ### Small ball for one coefficient -/

/-- `|⟨z,a⟩| < τ |z|²` has probability at most `τ |z|`. -/
theorem pg_small_ball {d : ℕ} (z : E d) {τ : ℝ} (hτ : 0 ≤ τ) :
    stdGaussian (E d) {a | |⟪z, a⟫| < τ * ‖z‖ ^ 2} ≤ ENNReal.ofReal (τ * ‖z‖) := by
  by_cases hz : z = 0
  · have : {a : E d | |⟪z, a⟫| < τ * ‖z‖ ^ 2} = ∅ := by
      ext a
      simp [hz]
    rw [this]
    simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hsub : {a : E d | |⟪z, a⟫| < τ * ‖z‖ ^ 2}
      ⊆ (fun a => ⟪‖z‖⁻¹ • z, a⟫) ⁻¹' {t : ℝ | |t| < τ * ‖z‖} := by
    intro a ha
    have ha' : |⟪z, a⟫| < τ * ‖z‖ ^ 2 := ha
    show |⟪‖z‖⁻¹ • z, a⟫| < τ * ‖z‖
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hn)]
    calc ‖z‖⁻¹ * |⟪z, a⟫| < ‖z‖⁻¹ * (τ * ‖z‖ ^ 2) :=
          mul_lt_mul_of_pos_left ha' (inv_pos.mpr hn)
      _ = (‖z‖⁻¹ * ‖z‖) * (τ * ‖z‖) := by ring
      _ = τ * ‖z‖ := by rw [inv_mul_cancel₀ hn.ne', one_mul]
  have hmeas : MeasurableSet {t : ℝ | |t| < τ * ‖z‖} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (pg_measurable_inner (‖z‖⁻¹ • z)) hmeas, pg_map_inner_unit hu]
  exact gaussian_small_ball (mul_nonneg hτ hn.le)

/-- The regression identity: with `q_a = ⟨w_a, x_j⟩` and `z = q₀ w₀ + q₁ w₁`,
`R_ii ⟨z, x_i⟩ + R_ji (q₀² + q₁²) = 0`, and `q ≠ 0`. -/
theorem pg_coeff_identity {d : ℕ} {x : Cols d} (hx : LinearIndependent ℝ x) {i j : Fin d}
    (hij : j ≠ i) {w₀ w₁ : E d} (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫ = 0)
    (hw₀ : ∀ k, k ≠ i → k ≠ j → ⟪x k, w₀⟫ = 0) (hw₁ : ∀ k, k ≠ i → k ≠ j → ⟪x k, w₁⟫ = 0)
    {q₀ q₁ : ℝ} (hq₀ : ⟪x j, w₀⟫ = q₀) (hq₁ : ⟪x j, w₁⟫ = q₁) :
    0 < q₀ ^ 2 + q₁ ^ 2 ∧
      invM x i i * ⟪q₀ • w₀ + q₁ • w₁, x i⟫ + invM x j i * (q₀ ^ 2 + q₁ ^ 2) = 0 := by
  have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
  -- `q ≠ 0`: otherwise `w₀` and `w₁` are both multiples of the dual vector
  have hq : q₀ ^ 2 + q₁ ^ 2 ≠ 0 := by
    intro h0
    have hq0 : q₀ = 0 := by
      have : q₀ ^ 2 = 0 := by linarith [sq_nonneg q₀, sq_nonneg q₁]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have hq1 : q₁ = 0 := by
      have : q₁ ^ 2 = 0 := by linarith [sq_nonneg q₀, sq_nonneg q₁]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have e₀ := pg_eq_smul_dual hx i w₀ fun k hk => by
      by_cases hkj : k = j
      · rw [hkj, hq₀, hq0]
      · exact hw₀ k hk hkj
    have e₁ := pg_eq_smul_dual hx i w₁ fun k hk => by
      by_cases hkj : k = j
      · rw [hkj, hq₁, hq1]
      · exact hw₁ k hk hkj
    have a00 : ⟪w₀, w₀⟫ = ⟪x i, w₀⟫ * ⟪w₀, pgDual x i⟫ :=
      (congrArg (fun z => ⟪w₀, z⟫) e₀).trans (real_inner_smul_right _ _ _)
    have a01 : ⟪w₀, w₁⟫ = ⟪x i, w₁⟫ * ⟪w₀, pgDual x i⟫ :=
      (congrArg (fun z => ⟪w₀, z⟫) e₁).trans (real_inner_smul_right _ _ _)
    have a11 : ⟪w₁, w₁⟫ = ⟪x i, w₁⟫ * ⟪w₁, pgDual x i⟫ :=
      (congrArg (fun z => ⟪w₁, z⟫) e₁).trans (real_inner_smul_right _ _ _)
    rw [h00] at a00
    rw [h01] at a01
    rw [h11] at a11
    have hne : ⟪w₀, pgDual x i⟫ ≠ 0 := by
      intro h
      rw [h, mul_zero] at a00
      exact one_ne_zero a00
    have hz : ⟪x i, w₁⟫ = 0 := (mul_eq_zero.mp a01.symm).resolve_right hne
    rw [hz, zero_mul] at a11
    exact one_ne_zero a11
  refine ⟨lt_of_le_of_ne (by positivity) (Ne.symm hq), ?_⟩
  -- the vector `w = q₁ w₀ - q₀ w₁` is orthogonal to every column but the `i`-th
  have hperp : ∀ k, k ≠ i → ⟪x k, q₁ • w₀ - q₀ • w₁⟫ = 0 := by
    intro k hk
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    by_cases hkj : k = j
    · rw [hkj, hq₀, hq₁]
      ring
    · rw [hw₀ k hk hkj, hw₁ k hk hkj]
      ring
  have ew := pg_eq_smul_dual hx i _ hperp
  have hww : ⟪q₁ • w₀ - q₀ • w₁, q₁ • w₀ - q₀ • w₁⟫ = q₀ ^ 2 + q₁ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    ring
  have hzw : ⟪q₀ • w₀ + q₁ • w₁, q₁ • w₀ - q₀ • w₁⟫ = 0 := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    ring
  have b1 : ⟪q₁ • w₀ - q₀ • w₁, q₁ • w₀ - q₀ • w₁⟫
      = ⟪x i, q₁ • w₀ - q₀ • w₁⟫ * ⟪q₁ • w₀ - q₀ • w₁, pgDual x i⟫ :=
    (congrArg (fun z => ⟪q₁ • w₀ - q₀ • w₁, z⟫) ew).trans (real_inner_smul_right _ _ _)
  have b2 : ⟪q₀ • w₀ + q₁ • w₁, q₁ • w₀ - q₀ • w₁⟫
      = ⟪x i, q₁ • w₀ - q₀ • w₁⟫ * ⟪q₀ • w₀ + q₁ • w₁, pgDual x i⟫ :=
    (congrArg (fun z => ⟪q₀ • w₀ + q₁ • w₁, z⟫) ew).trans (real_inner_smul_right _ _ _)
  have hβ : ⟪x i, q₁ • w₀ - q₀ • w₁⟫ ≠ 0 := by
    intro h
    rw [h, zero_mul, hww] at b1
    exact hq b1
  have hzd : ⟪q₀ • w₀ + q₁ • w₁, pgDual x i⟫ = 0 := by
    rw [hzw] at b2
    exact (mul_eq_zero.mp b2.symm).resolve_left hβ
  -- expand the dual vector: only the columns `i` and `j` contribute
  have hzk : ∀ k, k ≠ i ∧ k ≠ j → invM x k i * ⟪q₀ • w₀ + q₁ • w₁, x k⟫ = 0 := by
    rintro k ⟨hki, hkj⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x k) w₀,
      real_inner_comm (x k) w₁, hw₀ k hki hkj, hw₁ k hki hkj]
    ring
  have hzj : ⟪q₀ • w₀ + q₁ • w₁, x j⟫ = q₀ ^ 2 + q₁ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x j) w₀,
      real_inner_comm (x j) w₁, hq₀, hq₁]
    ring
  have hexp : ⟪q₀ • w₀ + q₁ • w₁, pgDual x i⟫
      = ∑ k, invM x k i * ⟪q₀ • w₀ + q₁ • w₁, x k⟫ := by
    rw [pgDual, inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  rw [hexp, Fintype.sum_eq_add i j (Ne.symm hij) hzk, hzj] at hzd
  exact hzd

/-- Real arithmetic behind the inclusion of events. -/
theorem pg_coeff_arith {r ρ p N τ : ℝ} (hN : 0 < N) (hid : r * p + ρ * N = 0)
    (h : |ρ| < τ * |r|) : |p| < τ * N := by
  have hr : 0 < |r| := by
    rcases (abs_nonneg r).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      exact absurd h (not_lt.mpr (abs_nonneg ρ))
    · exact h0
  have h1 : |r| * |p| = |ρ| * N := by
    have : r * p = -(ρ * N) := by linarith
    rw [← abs_mul, this, abs_neg, abs_mul, abs_of_pos hN]
  have h2 : |r| * |p| < |r| * (τ * N) := by
    rw [h1]
    calc |ρ| * N < (τ * |r|) * N := mul_lt_mul_of_pos_right h hN
      _ = |r| * (τ * N) := by ring
  exact lt_of_mul_lt_mul_left h2 hr.le

/-- `τ ‖z‖` integrates to at most `√2 τ` when `‖z‖² = q₀² + q₁²`; via `2√2 t ≤ t² + 2`. -/
theorem pg_norm_le {t : ℝ} : t ≤ √2 / 4 * t ^ 2 + √2 / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 ≤ √2 / 4 * (t - √2) ^ 2 :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (sq_nonneg _)
  have h4 : √2 / 4 * (t - √2) ^ 2 = √2 / 4 * t ^ 2 - √2 ^ 2 / 2 * t + √2 ^ 2 * √2 / 4 := by ring
  rw [h4, h2] at h3
  linarith

theorem pg_lintegral_norm {d : ℕ} {w₀ w₁ : E d} (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h01 : ⟪w₀, w₁⟫ = 0) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ b, ENNReal.ofReal (τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖) ∂stdGaussian (E d)
      ≤ ENNReal.ofReal (√2 * τ) := by
  have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
  have hA : 0 ≤ τ * (√2 / 4) := by positivity
  have hB : 0 ≤ τ * (√2 / 2) := by positivity
  have hm : ∀ w : E d, Measurable fun b : E d => ENNReal.ofReal (⟪w, b⟫ ^ 2) := fun w =>
    ((pg_measurable_inner w).pow_const 2).ennreal_ofReal
  have hpt : ∀ b : E d, ENNReal.ofReal (τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖)
      ≤ (ENNReal.ofReal (τ * (√2 / 4)) * ENNReal.ofReal (⟪w₀, b⟫ ^ 2)
          + ENNReal.ofReal (τ * (√2 / 4)) * ENNReal.ofReal (⟪w₁, b⟫ ^ 2))
        + ENNReal.ofReal (τ * (√2 / 2)) := by
    intro b
    have hsq : ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖ ^ 2 = ⟪w₀, b⟫ ^ 2 + ⟪w₁, b⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_comm b w₀, real_inner_comm b w₁]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    have hle := pg_norm_le (t := ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖)
    rw [hsq] at hle
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_add (mul_nonneg hA (sq_nonneg _)) (mul_nonneg hA (sq_nonneg _)),
      ← ENNReal.ofReal_add
        (add_nonneg (mul_nonneg hA (sq_nonneg _)) (mul_nonneg hA (sq_nonneg _))) hB]
    refine ENNReal.ofReal_le_ofReal ?_
    calc τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖
        ≤ τ * (√2 / 4 * (⟪w₀, b⟫ ^ 2 + ⟪w₁, b⟫ ^ 2) + √2 / 2) :=
          mul_le_mul_of_nonneg_left hle hτ.le
      _ = τ * (√2 / 4) * ⟪w₀, b⟫ ^ 2 + τ * (√2 / 4) * ⟪w₁, b⟫ ^ 2 + τ * (√2 / 2) := by ring
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_add_left ((hm w₀).const_mul _),
    lintegral_const_mul _ (hm w₀), lintegral_const_mul _ (hm w₁), pg_lintegral_inner_sq h₀,
    pg_lintegral_inner_sq h₁, lintegral_const, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_add (add_nonneg hA hA) hB]
  congr 1
  ring

/-- Small ball for one regression coefficient `a_j = -R_ji/R_ii`, uniform in `d`, `i`, `j`. -/
theorem coeff_small_ball {d : ℕ} {i j : Fin d} (hij : j ≠ i) {τ : ℝ} (hτ : 0 < τ) :
    gaussCols d {x | |invM x j i| < τ * |invM x i i|} ≤ ENNReal.ofReal (√2 * τ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := by
    have h1 := Fin.val_ne_of_ne hij
    have h2 := i.isLt
    have h3 := j.isLt
    exact ⟨d - 2, by omega⟩
  have hS : MeasurableSet {x : Cols (n + 2) | |invM x j i| < τ * |invM x i i|} :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_invM_entry j i))
      ((continuous_abs.measurable.comp (measurable_invM_entry i i)).const_mul τ)
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
  unfold gaussCols
  refine pg_slice_two (stdGaussian (E (n + 2))) i j' hS fun x' => ?_
  obtain ⟨w₀, w₁, h₀, h₁, h01, hv₀, hv₁⟩ := pg_exists_normal_pair (Nat.lt_succ_self (n + 1)) x'
  refine (lintegral_mono fun b => ?_).trans (pg_lintegral_norm h₀ h₁ h01 hτ)
  refine (measure_mono ?_).trans (pg_small_ball (⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁) hτ.le)
  intro a ha
  show |⟪⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁, a⟫| < τ * ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖ ^ 2
  obtain ⟨x, hxdef⟩ : ∃ x : Cols (n + 2),
      x = i.insertNth a (j'.insertNth b x' : Fin (n + 1) → E (n + 2)) := ⟨_, rfl⟩
  have ha' : |invM x (i.succAbove j') i| < τ * |invM x i i| := by rw [hxdef]; exact ha
  have hxi : x i = a := by rw [hxdef, Fin.insertNth_apply_same]
  have hxj : x (i.succAbove j') = b := by
    rw [hxdef, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  have hxk : ∀ k, k ≠ i → k ≠ i.succAbove j' → ∃ l, x k = x' l := by
    intro k hk hkj
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    have hk' : k' ≠ j' := fun h => hkj (by rw [h])
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk'
    exact ⟨l, by rw [hxdef, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]⟩
  by_cases hx : LinearIndependent ℝ x
  · have hid := pg_coeff_identity hx hij h₀ h₁ h01
      (fun k hk hkj => by obtain ⟨l, hl⟩ := hxk k hk hkj; rw [hl]; exact hv₀ l)
      (fun k hk hkj => by obtain ⟨l, hl⟩ := hxk k hk hkj; rw [hl]; exact hv₁ l)
      (q₀ := ⟪b, w₀⟫) (q₁ := ⟪b, w₁⟫) (by rw [hxj]) (by rw [hxj])
    have h00 : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
    have h11 : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
    have h10 : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm w₀ w₁]; exact h01
    have hsq : ‖⟪b, w₀⟫ • w₀ + ⟪b, w₁⟫ • w₁‖ ^ 2 = ⟪b, w₀⟫ ^ 2 + ⟪b, w₁⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      ring
    rw [hsq]
    have h2 := hid.2
    rw [hxi] at h2
    exact pg_coeff_arith hid.1 h2 ha'
  · rw [pg_invM_eq_zero hx, Matrix.zero_apply, Matrix.zero_apply, abs_zero, mul_zero] at ha'
    exact absurd ha' (lt_irrefl 0)

/-! ### At least half of the coefficients are not small -/

/-- Deterministic count: a small sum of squares forces at least half of the terms to be small. -/
theorem pg_count {ι : Type*} (J : Finset ι) (r : ι → ℝ) {R τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∑ j ∈ J, r j ^ 2 < τ ^ 2 * (J.card : ℝ) / 2 * R ^ 2) :
    (J.card : ℝ) / 2 ≤ ∑ j ∈ J, (if |r j| < τ * |R| then (1 : ℝ) else 0) := by
  have h1 : ∀ j ∈ J, τ ^ 2 * R ^ 2 * (1 - (if |r j| < τ * |R| then (1 : ℝ) else 0))
      ≤ r j ^ 2 := by
    intro j _
    by_cases hj : |r j| < τ * |R|
    · rw [if_pos hj, sub_self, mul_zero]
      exact sq_nonneg _
    · rw [if_neg hj, sub_zero, mul_one]
      have h2 : (τ * |R|) ^ 2 ≤ |r j| ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hτ (abs_nonneg _)) (not_lt.mp hj) 2
      rwa [mul_pow, sq_abs, sq_abs] at h2
  have h2 := Finset.sum_le_sum h1
  have h3 : ∑ j ∈ J, τ ^ 2 * R ^ 2 * (1 - (if |r j| < τ * |R| then (1 : ℝ) else 0))
      = τ ^ 2 * R ^ 2 * ((J.card : ℝ)
        - ∑ j ∈ J, (if |r j| < τ * |R| then (1 : ℝ) else 0)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h3] at h2
  generalize ∑ j ∈ J, (if |r j| < τ * |R| then (1 : ℝ) else 0) = N at h2 ⊢
  by_contra hc
  have hc' : 0 ≤ (J.card : ℝ) / 2 - N := by linarith [not_le.mp hc]
  have h4 : 0 ≤ τ ^ 2 * R ^ 2 * ((J.card : ℝ) / 2 - N) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hc'
  have h5 : τ ^ 2 * R ^ 2 * ((J.card : ℝ) - N)
      = τ ^ 2 * (J.card : ℝ) / 2 * R ^ 2 + τ ^ 2 * R ^ 2 * ((J.card : ℝ) / 2 - N) := by ring
  linarith

/-- At least half of the coefficients are not small. -/
theorem coeff_sum_lower {d : ℕ} (hd : 2 ≤ d) (i : Fin d) {τ : ℝ} (hτ : 0 < τ) :
    gaussCols d {x | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2} ≤ ENNReal.ofReal (2 * √2 * τ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hcard : (((Finset.univ.erase i).card : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hT : ∀ j, MeasurableSet {x : Cols d | |invM x j i| < τ * |invM x i i|} := fun j =>
    measurableSet_lt (continuous_abs.measurable.comp (measurable_invM_entry j i))
      ((continuous_abs.measurable.comp (measurable_invM_entry i i)).const_mul τ)
  have hfm : ∀ j, Measurable
      ({x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞)) :=
    fun j => measurable_one.indicator (hT j)
  have hF : Measurable fun x : Cols d => ∑ j ∈ Finset.univ.erase i,
      {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x :=
    Finset.measurable_fun_sum _ fun j _ => hfm j
  have hsub : {x : Cols d | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2}
      ⊆ {x | ENNReal.ofReal (((d : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.univ.erase i,
        {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x} := by
    intro x hx
    have hx' : ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2 := hx
    rw [← hcard] at hx'
    have h : ((Finset.univ.erase i).card : ℝ) / 2 ≤ ∑ j ∈ Finset.univ.erase i,
        (if |invM x j i| < τ * |invM x i i| then (1 : ℝ) else 0) :=
      pg_count (Finset.univ.erase i) (fun j => invM x j i) hτ.le hx'
    rw [hcard] at h
    show ENNReal.ofReal (((d : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.univ.erase i,
      {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    have hnn : ∀ j ∈ Finset.univ.erase i,
        (0 : ℝ) ≤ (if |invM x j i| < τ * |invM x i i| then (1 : ℝ) else 0) := by
      intro j _
      split_ifs <;> norm_num
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : |invM x j i| < τ * |invM x i i|
    · rw [if_pos hj, ENNReal.ofReal_one]
      refine Eq.symm (Set.indicator_of_mem ?_ _)
      exact hj
    · rw [if_neg hj, ENNReal.ofReal_zero]
      refine Eq.symm (Set.indicator_of_notMem ?_ _)
      exact hj
  have hint : ∫⁻ x, ∑ j ∈ Finset.univ.erase i,
      {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
        ∂gaussCols d ≤ ENNReal.ofReal (((d : ℝ) - 1) * (√2 * τ)) := by
    rw [lintegral_finsetSum _ fun j _ => hfm j]
    calc ∑ j ∈ Finset.univ.erase i, ∫⁻ x,
          {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
            ∂gaussCols d
        ≤ ∑ _j ∈ Finset.univ.erase i, ENNReal.ofReal (√2 * τ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [lintegral_indicator_one (hT j)]
          exact coeff_small_ball (Finset.ne_of_mem_erase hj) hτ
      _ = ENNReal.ofReal (((d : ℝ) - 1) * (√2 * τ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
  calc gaussCols d {x | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2}
      ≤ gaussCols d {x | ENNReal.ofReal (((d : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.univ.erase i,
        {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ∑ j ∈ Finset.univ.erase i,
          {x : Cols d | |invM x j i| < τ * |invM x i i|}.indicator (1 : Cols d → ℝ≥0∞) x
            ∂gaussCols d) / ENNReal.ofReal (((d : ℝ) - 1) / 2) :=
        meas_ge_le_lintegral_div hF.aemeasurable (ENNReal.ofReal_pos.mpr hD).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (((d : ℝ) - 1) * (√2 * τ)) / ENNReal.ofReal (((d : ℝ) - 1) / 2) :=
        ENNReal.div_le_div_right hint _
    _ = ENNReal.ofReal (2 * √2 * τ) := by
        rw [← ENNReal.ofReal_div_of_pos hD]
        congr 1
        have hne : (d : ℝ) - 1 ≠ 0 := by
          have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
          exact this.ne'
        rw [div_div_eq_mul_div, div_eq_iff hne]
        ring

/-! ### Tightness of `d l₁(M)` -/

/-- Deterministic combination of the residual bound and the coefficient bound. -/
theorem pg_lamMin_bound {d : ℕ} (hd : 2 ≤ d) {x : Cols d} (hx : LinearIndependent ℝ x)
    (i : Fin d) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (h1 : (invM x i i)⁻¹ ≤ s)
    (h2 : τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2) :
    lamMin x ≤ 4 * s / τ ^ 2 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  have hK : 0 ≤ 4 * s / τ ^ 2 / d := by positivity
  have hle := lamMin_le_inv_col x hx i
  have hsum0 : 0 ≤ ∑ j, invM x j i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases le_or_gt (invM x i i) 0 with hR | hR
  · exact hle.trans ((div_nonpos_of_nonpos_of_nonneg hR hsum0).trans hK)
  · have hsub : ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2 ≤ ∑ j, invM x j i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => sq_nonneg _
    have hc : 0 < τ ^ 2 * ((d : ℝ) - 1) / 2 := by positivity
    have hP : 0 < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2 := mul_pos hc (pow_pos hR 2)
    have hcoef : (τ ^ 2 * ((d : ℝ) - 1) / 2)⁻¹ ≤ 4 / (τ ^ 2 * d) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hc (mul_pos hτ2 hd0)]
      have h3 : 0 ≤ τ ^ 2 * ((d : ℝ) - 2) := mul_nonneg hτ2.le (by linarith)
      linarith [(by ring : 4 * (τ ^ 2 * ((d : ℝ) - 1) / 2)
        = 1 * (τ ^ 2 * d) + τ ^ 2 * ((d : ℝ) - 2))]
    calc lamMin x ≤ invM x i i / ∑ j, invM x j i ^ 2 := hle
      _ ≤ invM x i i / (τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2) :=
          div_le_div_of_nonneg_left hR.le hP (h2.trans hsub)
      _ = (invM x i i)⁻¹ * (τ ^ 2 * ((d : ℝ) - 1) / 2)⁻¹ := by
          have hRne := hR.ne'
          have hcne := hc.ne'
          generalize τ ^ 2 * ((d : ℝ) - 1) / 2 = c at hcne ⊢
          rw [div_eq_iff (mul_ne_zero hcne (pow_ne_zero 2 hRne))]
          calc invM x i i = ((invM x i i)⁻¹ * invM x i i) * (c⁻¹ * c) * invM x i i := by
                rw [inv_mul_cancel₀ hRne, inv_mul_cancel₀ hcne, one_mul, one_mul]
            _ = (invM x i i)⁻¹ * c⁻¹ * (c * invM x i i ^ 2) := by ring
      _ ≤ s * (4 / (τ ^ 2 * d)) :=
          mul_le_mul h1 hcoef (inv_pos.mpr hc).le hs.le
      _ = 4 * s / τ ^ 2 / d := by
          ring

/-- **(f)** `l₁(M) = O_P(1/d)`. -/
theorem lamMin_tight : ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀,
    gaussCols d {x | K / d < lamMin x} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have h2pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨s, hsdef⟩ : ∃ s, s = 2 / ε := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = ε / (4 * √2) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have es : 1 / s = ε / 2 := by rw [hsdef, one_div_div]
  have eτ : 2 * √2 * τ = ε / 2 := by
    calc 2 * √2 * τ = (√2 / √2) * (ε / 2) := by rw [hτdef]; ring
      _ = ε / 2 := by rw [div_self h2pos.ne', one_mul]
  refine ⟨4 * s / τ ^ 2, by positivity, 2, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := hd
  obtain ⟨i⟩ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsub : ∀ x : Cols d, (colMat x).det ≠ 0 → x ∈ {x : Cols d | 4 * s / τ ^ 2 / d < lamMin x} →
      x ∈ {x : Cols d | s < (invM x i i)⁻¹} ∪
        {x : Cols d | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
          < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2} := by
    intro x hx hxE
    have hxE' : 4 * s / τ ^ 2 / d < lamMin x := hxE
    by_cases hA : s < (invM x i i)⁻¹
    · exact Or.inl hA
    by_cases hB : ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
        < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2
    · exact Or.inr hB
    have hb := pg_lamMin_bound hd2 ((linearIndependent_iff_det x).mpr hx) i hs hτ
      (not_lt.mp hA) (not_lt.mp hB)
    exact absurd hxE' (not_lt.mpr hb)
  calc gaussCols d {x | 4 * s / τ ^ 2 / d < lamMin x}
      ≤ gaussCols d ({x | s < (invM x i i)⁻¹} ∪
        {x | ∑ j ∈ Finset.univ.erase i, invM x j i ^ 2
          < τ ^ 2 * ((d : ℝ) - 1) / 2 * invM x i i ^ 2}) :=
        pg_measure_le_of_ae (gaussCols_ae_det_ne_zero d) hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / s) + ENNReal.ofReal (2 * √2 * τ) :=
        add_le_add (residual_tail i hs) (coeff_sum_lower hd2 i hτ)
    _ = ENNReal.ofReal ε := by
        rw [es, eτ, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-! ### Comparison of `Sig` with the resolvent -/

/-- Entrywise comparison `λ R_aa ≤ (λ + t) G_aa`, with no spectral theorem. -/
theorem pg_diag_ineq {d : ℕ} {M R G : Matrix (Fin d) (Fin d) ℝ} {lam t : ℝ}
    (hsym : ∀ u v : Fin d → ℝ, dotProduct u (M.mulVec v) = dotProduct (M.mulVec u) v)
    (hMR : M * R = 1) (hRM : R * M = 1)
    (hG : (M + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * G = 1)
    (hlam : 0 ≤ lam) (ht : 0 < t)
    (hq : ∀ c : Fin d → ℝ, lam * dotProduct c c ≤ dotProduct c (M.mulVec c)) (a : Fin d) :
    lam * R a a ≤ (lam + t) * G a a := by
  obtain ⟨g, hgdef⟩ : ∃ g : Fin d → ℝ, g = fun j => G j a := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : Fin d → ℝ, h = R.mulVec g := ⟨_, rfl⟩
  have hMh : M.mulVec h = g := by
    rw [hhdef, Matrix.mulVec_mulVec, hMR, Matrix.one_mulVec]
  have hg : M.mulVec g + t • g = Pi.single a 1 := by
    have := pg_mulVec_col hG a
    rw [← hgdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this
  have hr : (fun j => R j a) = g + t • h := by
    have h1 : M.mulVec (g + t • h) = Pi.single a 1 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMh, hg]
    calc (fun j => R j a) = R.mulVec (Pi.single a 1) :=
          (Matrix.mulVec_single_one R a).symm
      _ = R.mulVec (M.mulVec (g + t • h)) := by rw [h1]
      _ = g + t • h := by rw [Matrix.mulVec_mulVec, hRM, Matrix.one_mulVec]
  have hRaa : R a a = g a + t * h a := congrFun hr a
  have hGaa : G a a = g a := by rw [hgdef]
  have hga : g a = dotProduct g (M.mulVec g) + t * dotProduct g g := by
    calc g a = dotProduct g (Pi.single a 1) := (dotProduct_single_one g a).symm
      _ = dotProduct g (M.mulVec g + t • g) := by rw [hg]
      _ = _ := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hha : h a = dotProduct g g + t * dotProduct h g := by
    calc h a = dotProduct h (Pi.single a 1) := (dotProduct_single_one h a).symm
      _ = dotProduct h (M.mulVec g + t • g) := by rw [hg]
      _ = dotProduct h (M.mulVec g) + t * dotProduct h g := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = _ := by rw [hsym h g, hMh]
  have I1 := hq g
  have I0 : lam * dotProduct h h ≤ dotProduct h g := by
    have := hq h
    rwa [hMh] at this
  have hhh : 0 ≤ dotProduct h h := Finset.sum_nonneg fun k _ => mul_self_nonneg (h k)
  have hgg : 0 ≤ dotProduct g g := Finset.sum_nonneg fun k _ => mul_self_nonneg (g k)
  have hCS : dotProduct h g ^ 2 ≤ dotProduct h h * dotProduct g g := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h g
    have e1 : ∑ k, h k ^ 2 = dotProduct h h := Finset.sum_congr rfl fun k _ => sq (h k)
    have e2 : ∑ k, g k ^ 2 = dotProduct g g := Finset.sum_congr rfl fun k _ => sq (g k)
    rw [e1, e2] at h1
    exact h1
  have I2 : lam * dotProduct h g ≤ dotProduct g g := by
    have hs0 : 0 ≤ dotProduct h g := (mul_nonneg hlam hhh).trans I0
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact hgg
    · refine le_of_mul_le_mul_left ?_ h0
      calc dotProduct h g * (lam * dotProduct h g) = lam * dotProduct h g ^ 2 := by ring
        _ ≤ lam * (dotProduct h h * dotProduct g g) := mul_le_mul_of_nonneg_left hCS hlam
        _ = (lam * dotProduct h h) * dotProduct g g := by ring
        _ ≤ dotProduct h g * dotProduct g g := mul_le_mul_of_nonneg_right I0 hgg
  have I3 : lam * h a ≤ g a := by
    have h1 : t * (lam * dotProduct h g) ≤ t * dotProduct g g :=
      mul_le_mul_of_nonneg_left I2 ht.le
    calc lam * h a = lam * dotProduct g g + t * (lam * dotProduct h g) := by rw [hha]; ring
      _ ≤ dotProduct g (M.mulVec g) + t * dotProduct g g := add_le_add I1 h1
      _ = g a := hga.symm
  have I4 : t * (lam * h a) ≤ t * g a := mul_le_mul_of_nonneg_left I3 ht.le
  rw [hRaa, hGaa]
  calc lam * (g a + t * h a) = lam * g a + t * (lam * h a) := by ring
    _ ≤ lam * g a + t * g a := by linarith
    _ = (lam + t) * g a := by ring

theorem pg_gram_symm {d : ℕ} (x : Cols d) (u v : Fin d → ℝ) :
    dotProduct u ((gramM x).mulVec v) = dotProduct ((gramM x).mulVec u) v := by
  have hT : (gramM x).transpose = gramM x := by
    ext a b
    exact real_inner_comm (x a) (x b)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]

theorem Sig_le_resolvent {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d)
    (hx : LinearIndependent ℝ x) : Sig x ≤ (lamMin x + t) * (res t x).trace := by
  have hG : (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * res t x = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_shift ht x).isUnit)
  have h : ∀ a, lamMin x * invM x a a ≤ (lamMin x + t) * res t x a a :=
    pg_diag_ineq (pg_gram_symm x) (pg_gram_mul_inv hx) (pg_inv_mul_gram hx) hG
      (pg_lamMin_nonneg x) ht (pg_lam_quad x)
  show lamMin x * ∑ a, invM x a a ≤ (lamMin x + t) * ∑ a, res t x a a
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => h a

/-- Second-moment Markov bound for the resolvent trace at `t = 1/d`. -/
theorem pg_trace_tail {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B) :
    gaussCols d {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2}
      ≤ ENNReal.ofReal (3 / B ^ 2) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ht : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd0
  have hcont : Continuous fun x : Cols d => (res (1 / (d : ℝ)) x).trace ^ 2 := by
    have h1 : Continuous fun x : Cols d => ∑ a, res (1 / (d : ℝ)) x a a :=
      continuous_finsetSum _ fun a _ => continuous_res_entry ht a a
    exact h1.pow 2
  have hint : Integrable (fun x : Cols d => (res (1 / (d : ℝ)) x).trace ^ 2) (gaussCols d) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable ((d / (1 / (d : ℝ))) ^ 2)
      (ae_of_all _ fun x => ?_)
    obtain ⟨h0, h1⟩ := trace_res_bounds ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := gaussCols d)
    (f := fun x : Cols d => (res (1 / (d : ℝ)) x).trace ^ 2)
    (ae_of_all _ fun x : Cols d => sq_nonneg ((res (1 / (d : ℝ)) x).trace)) hint ((B * d) ^ 2)
  have hM2 := hM.trans (resolvent_second_moment hd)
  have hreal : (gaussCols d).real {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2}
      ≤ 3 / B ^ 2 := by
    rw [le_div_iff₀ (pow_pos hB 2)]
    have hd2 : 0 < (d : ℝ) ^ 2 := pow_pos hd0 2
    refine le_of_mul_le_mul_right ?_ hd2
    calc _ = (B * d) ^ 2 *
          (gaussCols d).real {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2} := by ring
      _ ≤ 3 * (d : ℝ) ^ 2 := hM2
  rw [← ofReal_measureReal (measure_ne_top (gaussCols d) _)]
  exact ENNReal.ofReal_le_ofReal hreal

theorem Sig_tight : ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀,
    gaussCols d {x | S < Sig x} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK, d₀, hd₀⟩ := lamMin_tight (ε / 2) hε2
  obtain ⟨B, hBdef⟩ : ∃ B, B = √(6 / ε) := ⟨_, rfl⟩
  have h6 : 0 < 6 / ε := by positivity
  have hB : 0 < B := by rw [hBdef]; exact Real.sqrt_pos.mpr h6
  have hB2 : 3 / B ^ 2 = ε / 2 := by
    rw [hBdef, Real.sq_sqrt h6.le]
    rw [div_div_eq_mul_div]
    ring
  refine ⟨(K + 1) * B, by positivity, max d₀ 1, fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le Nat.one_pos ((le_max_right d₀ 1).trans hd)
  have hd2 : d ≥ d₀ := (le_max_left d₀ 1).trans hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have ht : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd0
  have hsub : ∀ x : Cols d, (colMat x).det ≠ 0 → x ∈ {x : Cols d | (K + 1) * B < Sig x} →
      x ∈ {x : Cols d | K / d < lamMin x} ∪
        {x : Cols d | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2} := by
    intro x hx hxE
    have hxE' : (K + 1) * B < Sig x := hxE
    by_cases hA : K / d < lamMin x
    · exact Or.inl hA
    by_cases hC : (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2
    · exact Or.inr hC
    have hl : lamMin x ≤ K / d := not_lt.mp hA
    have hT2 : (res (1 / (d : ℝ)) x).trace ^ 2 < (B * d) ^ 2 := not_le.mp hC
    have hT : (res (1 / (d : ℝ)) x).trace < B * d :=
      lt_of_pow_lt_pow_left₀ 2 (mul_pos hB hd0).le hT2
    have hS := Sig_le_resolvent ht x ((linearIndependent_iff_det x).mpr hx)
    have hb : Sig x ≤ (K + 1) * B := by
      calc Sig x ≤ (lamMin x + 1 / (d : ℝ)) * (res (1 / (d : ℝ)) x).trace := hS
        _ ≤ (K / d + 1 / d) * (B * d) :=
            mul_le_mul (by linarith) hT.le (trace_res_bounds ht x).1 (by positivity)
        _ = (K + 1) * B := by
            have := hd0.ne'
            rw [← add_div, div_mul_eq_mul_div, div_eq_iff this]
            ring
    exact absurd hxE' (not_lt.mpr hb)
  calc gaussCols d {x | (K + 1) * B < Sig x}
      ≤ gaussCols d ({x | K / d < lamMin x} ∪
        {x | (B * d) ^ 2 ≤ (res (1 / (d : ℝ)) x).trace ^ 2}) :=
        pg_measure_le_of_ae (gaussCols_ae_det_ne_zero d) hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (3 / B ^ 2) :=
        add_le_add (hd₀ d hd2) (pg_trace_tail hd1 hB)
    _ = ENNReal.ofReal ε := by
        rw [hB2, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end

end B301
