import SwitchQ.Cuts

/-! # Independent slots

The probability space is a sequence of independent slots; in each slot every pair independently gets a
symbol from a finite set `Y`. -/

open Finset MeasureTheory Real ProbabilityTheory

namespace SwitchQ

section
variable {ι Y : Type} [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]

/-- The law of the whole sequence of slots. -/
noncomputable def Pr : Measure (ℕ → ι → Y) := Measure.infinitePi fun _ => Measure.pi ν

instance : IsProbabilityMeasure (Pr ν) := by unfold Pr; infer_instance

/-- Drop the first `k` slots. -/
def sh (k : ℕ) (ω : ℕ → ι → Y) : ℕ → ι → Y := fun t => ω (k + t)

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
@[simp] lemma sh_sh (j k : ℕ) (ω : ℕ → ι → Y) : sh j (sh k ω) = sh (k + j) ω := by
  funext t; simp [sh, add_assoc]

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
@[simp] lemma sh_zero (ω : ℕ → ι → Y) : sh 0 ω = ω := by
  funext t; simp [sh]

/-- `f` only looks at the first `k` slots. -/
def Loc {β : Type} (k : ℕ) (f : (ℕ → ι → Y) → β) : Prop :=
  ∀ ω ω', (∀ t < k, ω t = ω' t) → f ω = f ω'

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
lemma Loc.mono {β : Type} {k k' : ℕ} {f : (ℕ → ι → Y) → β} (h : Loc k f) (hk : k ≤ k') : Loc k' f :=
  fun ω ω' hh => h ω ω' fun t ht => hh t (ht.trans_le hk)

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
lemma Loc.comp {β γ : Type} {k : ℕ} {f : (ℕ → ι → Y) → β} (h : Loc k f) (g : β → γ) :
    Loc k fun ω => g (f ω) := fun ω ω' hh => congrArg g (h ω ω' hh)

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
lemma Loc.comp₂ {β γ δ : Type} {k : ℕ} {f : (ℕ → ι → Y) → β} {g : (ℕ → ι → Y) → γ} (h : Loc k f)
    (h' : Loc k g) (F : β → γ → δ) : Loc k fun ω => F (f ω) (g ω) := fun ω ω' hh => by
  simp only [h ω ω' hh, h' ω ω' hh]

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
lemma Loc.shift {β : Type} {k : ℕ} {f : (ℕ → ι → Y) → β} (h : Loc k f) (j : ℕ) :
    Loc (j + k) fun ω => f (sh j ω) := fun ω ω' hh => h _ _ fun t ht => by
  simp only [sh]; exact hh _ (by omega)

omit [Fintype ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- A function of the slots in `[j, j+k)` factors through the restriction to them. -/
lemma Loc.factor {β : Type} {k : ℕ} {f : (ℕ → ι → Y) → β} (h : Loc k f) (j : ℕ) :
    ∃ F : ((i : Ico j (j + k)) → ι → Y) → β, ∀ ω, f (sh j ω) = F fun i => ω i.1 := by
  classical
  refine ⟨fun x => f fun t => if ht : j + t ∈ Ico j (j + k) then x ⟨j + t, ht⟩ else
    fun _ => Classical.arbitrary Y, fun ω => h _ _ fun t ht => ?_⟩
  have : j + t ∈ Ico j (j + k) := by rw [mem_Ico]; omega
  simp only [this, dite_true, sh]

omit [Nonempty Y] in
lemma meas_of_fin {β : Type} [MeasurableSpace β] {I : Finset ℕ} (F : ((i : I) → ι → Y) → β) :
    Measurable F := measurable_of_countable F

omit [Fintype ι] [Fintype Y] [Nonempty Y] in
lemma restr_meas (I : Finset ℕ) : Measurable fun (ω : ℕ → ι → Y) (i : I) => ω i.1 := by
  fun_prop

include ν in
lemma Loc.measurable {β : Type} [MeasurableSpace β] {k : ℕ} {f : (ℕ → ι → Y) → β} (h : Loc k f) :
    Measurable f := by
  obtain ⟨F, hF⟩ := h.factor 0
  have : f = F ∘ fun ω (i : Ico 0 (0 + k)) => ω i.1 := by
    funext ω; rw [← sh_zero ω, hF]; simp
  rw [this]; exact (meas_of_fin F).comp (restr_meas _)

lemma Loc.integrable {k : ℕ} {f : (ℕ → ι → Y) → ℝ} (h : Loc k f) : Integrable f (Pr ν) := by
  obtain ⟨F, hF⟩ := h.factor 0
  have hF' : ∀ ω, f ω = F fun i => ω i.1 := fun ω => by rw [← hF, sh_zero]
  obtain ⟨C, hC⟩ := (Set.finite_range fun x => ‖F x‖).bddAbove
  refine Integrable.of_bound (h.measurable ν).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => ?_)
  rw [hF']; exact hC ⟨_, rfl⟩

lemma sh_preserving (k : ℕ) : MeasurePreserving (sh k) (Pr ν) (Pr ν) := by
  classical
  refine ⟨by unfold sh; fun_prop, ?_⟩
  unfold Pr
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (by unfold sh; fun_prop) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : sh k ⁻¹' (Set.pi s t) = Set.pi (s.map ⟨(k + ·), add_right_injective k⟩ : Finset ℕ)
      fun i => t (i - k) := by
    ext ω; simp [sh, Set.mem_pi]
  rw [this, Measure.infinitePi_pi _ fun i _ => ht _, prod_map]
  simp

lemma integral_sh {k : ℕ} {f : (ℕ → ι → Y) → ℝ} {j : ℕ} (h : Loc k f) :
    ∫ ω, f (sh j ω) ∂(Pr ν) = ∫ ω, f ω ∂(Pr ν) := by
  conv_rhs => rw [← (sh_preserving ν j).map_eq]
  rw [integral_map (sh_preserving ν j).measurable.aemeasurable (h.measurable ν).aestronglyMeasurable]

/-- Functions of disjoint time windows are independent. -/
lemma indep_windows {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ] {j k : ℕ}
    {f : (ℕ → ι → Y) → β} {g : (ℕ → ι → Y) → γ} (hf : Loc j f) (hg : Loc k g) :
    IndepFun f (fun ω => g (sh j ω)) (Pr ν) := by
  classical
  have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → ι → Y) => ω i) (Pr ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi ν) (X := fun _ x => x) fun _ => measurable_id
  have h2 := h1.indepFun_finset (Ico 0 (0 + j)) (Ico j (j + k)) (by
    rw [Finset.disjoint_left]; intro a ha hb; rw [mem_Ico] at ha hb; omega) fun i => measurable_pi_apply i
  obtain ⟨F, hF⟩ := hf.factor 0
  obtain ⟨G, hG⟩ := hg.factor j
  have h3 := h2.comp (meas_of_fin F) (meas_of_fin G)
  have e1 : f = F ∘ fun ω (i : Ico 0 (0 + j)) => ω i.1 := by
    funext ω; rw [← sh_zero ω, hF]; simp
  have e2 : (fun ω => g (sh j ω)) = G ∘ fun ω (i : Ico j (j + k)) => ω i.1 := by
    funext ω; exact hG ω
  rw [e1, e2]; exact h3

lemma integral_mul_sh {j k : ℕ} {f g : (ℕ → ι → Y) → ℝ} (hf : Loc j f) (hg : Loc k g) :
    ∫ ω, f ω * g (sh j ω) ∂(Pr ν) = (∫ ω, f ω ∂(Pr ν)) * ∫ ω, g ω ∂(Pr ν) := by
  have h := (indep_windows ν hf hg).integral_mul_eq_mul_integral
    (hf.measurable ν).aestronglyMeasurable
    ((hg.measurable ν).comp (sh_preserving ν j).measurable).aestronglyMeasurable
  have h2 := integral_sh ν (j := j) hg
  rw [← h2, ← h]; rfl

lemma lintegral_mul_sh {j k : ℕ} {f g : (ℕ → ι → Y) → ENNReal} (hf : Loc j f) (hg : Loc k g) :
    ∫⁻ ω, f ω * g (sh j ω) ∂(Pr ν) = (∫⁻ ω, f ω ∂(Pr ν)) * ∫⁻ ω, g ω ∂(Pr ν) := by
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf.measurable ν)
    ((hg.measurable ν).comp (sh_preserving ν j).measurable) (indep_windows ν hf hg)
  have h2 : ∫⁻ ω, g (sh j ω) ∂(Pr ν) = ∫⁻ ω, g ω ∂(Pr ν) := by
    conv_rhs => rw [← (sh_preserving ν j).map_eq]
    rw [lintegral_map (hg.measurable ν) (sh_preserving ν j).measurable]
  rw [← h2]
  exact h

omit [Fintype Y] [MeasurableSingletonClass Y] in
lemma slot_preserving : MeasurePreserving (fun ω : ℕ → ι → Y => ω 0) (Pr ν) (Measure.pi ν) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.pi ν) 0

/-- Means of products over slots and pairs. -/
lemma integral_prod_slots (h : ι → Y → ℝ) (b : ℕ) :
    ∫ ω, ∏ t ∈ range b, ∏ i, h i (ω t i) ∂(Pr ν) = (∏ i, ∫ y, h i y ∂(ν i)) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hloc : ∀ b, Loc b fun ω : ℕ → ι → Y => ∏ t ∈ range b, ∏ i, h i (ω t i) := by
      intro b ω ω' hh
      exact prod_congr rfl fun t ht => by rw [hh t (mem_range.1 ht)]
    have h1 : ∀ ω : ℕ → ι → Y, ∏ t ∈ range (b+1), ∏ i, h i (ω t i) =
        (∏ t ∈ range 1, ∏ i, h i (ω t i)) * ∏ t ∈ range b, ∏ i, h i (sh 1 ω t i) := by
      intro ω
      rw [prod_range_succ', mul_comm]
      simp [sh, add_comm]
    simp_rw [h1]
    rw [integral_mul_sh ν (hloc 1) (hloc b), ih, pow_succ, mul_comm]
    congr 1
    simp only [prod_range_one]
    rw [← integral_fintype_prod_eq_prod, ← (slot_preserving ν).map_eq,
      integral_map (slot_preserving ν).measurable.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] in
/-- The exponential moment of a centred indicator. -/
lemma mgf_indicator [Finite Y] [MeasurableSingletonClass Y] (μ : Measure Y) [IsProbabilityMeasure μ] (A : Set Y) [DecidablePred (· ∈ A)]
    (s : ℝ) (hs : |s| ≤ 1) :
    ∫ y, exp (s * ((if y ∈ A then 1 else 0) - μ.real A)) ∂μ ≤ exp (s ^ 2 * μ.real A) := by
  classical
  set p := μ.real A with hp
  have hA : MeasurableSet A := A.toFinite.measurableSet
  have h1 : ∀ y, exp (s * ((if y ∈ A then 1 else 0) - p)) =
      exp (-(s * p)) * (1 + (exp s - 1) * A.indicator (fun _ => (1:ℝ)) y) := by
    intro y
    by_cases h : y ∈ A
    · simp only [h, if_true, Set.indicator_of_mem]
      rw [show s * (1 - p) = -(s * p) + s by ring, exp_add]; ring
    · simp only [h, if_false, Set.indicator_of_notMem, not_false_eq_true]
      rw [show s * (0 - p) = -(s * p) by ring]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((integrable_indicator_const (1:ℝ) hA (by simp)).const_mul _), integral_const_mul,
    integral_indicator_const _ hA]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have h2 : exp s - 1 ≤ s + s ^ 2 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le hs)).2; linarith
  have hp0 : 0 ≤ p := measureReal_nonneg
  calc exp (-(s * p)) * (1 + (exp s - 1) * p) ≤ exp (-(s * p)) * exp ((s + s ^ 2) * p) := by
        gcongr
        have := add_one_le_exp ((s + s ^ 2) * p)
        nlinarith
    _ = _ := by rw [← exp_add]; ring_nf
where
  integrable_indicator_const {α : Type} [MeasurableSpace α] {μ : Measure α} (c : ℝ) {s : Set α}
      (hs : MeasurableSet s) (h : μ s ≠ ⊤) : Integrable (s.indicator fun _ => c) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const h)

variable (A A' : ι → Set Y) [∀ i, DecidablePred (· ∈ A i)] [∀ i, DecidablePred (· ∈ A' i)]

/-- Number of slots among the first `b` in which pair `i` got a symbol of `A i`. -/
def cnt (b : ℕ) (ω : ℕ → ι → Y) (i : ι) : ℕ := #{t ∈ range b | ω t i ∈ A i}

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
lemma cnt_loc (b : ℕ) : Loc b (cnt A b) := by
  intro ω ω' h; funext i
  exact congrArg card (filter_congr fun t ht => by rw [h t (mem_range.1 ht)])

omit [Fintype ι] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
lemma cnt_add (b c : ℕ) (ω : ℕ → ι → Y) (i : ι) :
    cnt A (b + c) ω i = cnt A b ω i + cnt A c (sh b ω) i := by
  unfold cnt
  rw [card_filter, card_filter, card_filter, sum_range_add]; rfl

/-- Centred counts have small exponential moments. -/
theorem mgf_cnt (P : ι → ℝ) (hA : ∀ i, (ν i).real (A i) ≤ P i) (hA' : ∀ i, (ν i).real (A' i) ≤ P i)
    (b : ℕ) :
    MGF (Pr ν) P b (fun i ω => cnt A b ω i - b * (ν i).real (A i))
      (fun i ω => cnt A' b ω i - b * (ν i).real (A' i)) := by
  intro s s' hs hs' hss
  let h : ι → Y → ℝ := fun i y => exp (s i * ((if y ∈ A i then 1 else 0) - (ν i).real (A i)) +
    s' i * ((if y ∈ A' i then 1 else 0) - (ν i).real (A' i)))
  have e1 : ∀ ω : ℕ → ι → Y, exp (∑ i, (s i * (cnt A b ω i - b * (ν i).real (A i)) +
      s' i * (cnt A' b ω i - b * (ν i).real (A' i)))) = ∏ t ∈ range b, ∏ i, h i (ω t i) := by
    intro ω
    simp only [h]
    simp_rw [← exp_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib]
    simp only [cnt, card_filter, sum_const, card_range, nsmul_eq_mul, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [e1]
  refine ⟨Loc.integrable ν (k := b) fun ω ω' hh =>
    prod_congr rfl fun t ht => by rw [hh t (mem_range.1 ht)], ?_⟩
  rw [integral_prod_slots]
  have h2 : ∀ i, ∫ y, h i y ∂(ν i) ≤ exp ((s i ^ 2 + s' i ^ 2) * P i) := by
    intro i
    rcases hss i with h0 | h0
    · simp only [h, h0, zero_mul, zero_add]
      refine (mgf_indicator (ν i) (A' i) (s' i) (hs' i)).trans (exp_le_exp.2 ?_)
      nlinarith [mul_le_mul_of_nonneg_left (hA' i) (sq_nonneg (s' i))]
    · simp only [h, h0, zero_mul, add_zero]
      refine (mgf_indicator (ν i) (A i) (s i) (hs i)).trans (exp_le_exp.2 ?_)
      nlinarith [mul_le_mul_of_nonneg_left (hA i) (sq_nonneg (s i))]
  calc _ ≤ (∏ i, exp ((s i ^ 2 + s' i ^ 2) * P i)) ^ b := by
        exact pow_le_pow_left₀ (prod_nonneg fun i _ => integral_nonneg fun y => (exp_pos _).le)
          (prod_le_prod₀ (fun i _ => integral_nonneg fun y => (exp_pos _).le) fun i _ => h2 i) b
    _ = _ := by rw [← exp_sum, ← exp_nat_mul]

/-- A second-moment bound out of the exponential moment bound. -/
lemma second_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ι → ℝ} {b : ℝ} (hb : 1 ≤ b) {x x' : ι → Ω → ℝ} (h : MGF μ P b x x') (hP : ∀ i, 0 ≤ P i)
    (T : Finset ι) (hT : ∑ i ∈ T, P i ≤ 1) (hint : Integrable (fun ω => (∑ i ∈ T, x i ω) ^ 2) μ) :
    ∫ ω, (∑ i ∈ T, x i ω) ^ 2 ∂μ ≤ 4 * b := by
  classical
  set s := (√b)⁻¹ with hs
  have hb0 : 0 < b := by linarith
  have hsb : 0 < √b := sqrt_pos.2 hb0
  have hs0 : 0 < s := inv_pos.2 hsb
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 hb)
  have hss : b * s ^ 2 = 1 := by rw [hs, inv_pow, sq_sqrt hb0.le, mul_inv_cancel₀ hb0.ne']
  have key : ∀ σ : ℝ, |σ| = 1 → Integrable (fun ω => exp (σ * (s * ∑ i ∈ T, x i ω))) μ ∧
      ∫ ω, exp (σ * (s * ∑ i ∈ T, x i ω)) ∂μ ≤ exp 1 := by
    intro σ hσ
    have h1 := h (fun i => if i ∈ T then σ * s else 0) (fun _ => 0) (fun i => by
      split_ifs
      · rw [abs_mul, hσ, one_mul, abs_of_pos hs0]; exact hs1
      · simp) (by simp) (by simp)
    have e1 : ∀ ω, ∑ i, ((if i ∈ T then σ * s else 0) * x i ω + 0 * x' i ω) =
        σ * (s * ∑ i ∈ T, x i ω) := by
      intro ω; simp [ite_mul, ← mul_sum, mul_assoc]
    simp_rw [e1] at h1
    refine ⟨h1.1, h1.2.trans (exp_le_exp.2 ?_)⟩
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
    have : ∑ i, ((if i ∈ T then σ * s else 0) ^ 2 + (0:ℝ) ^ 2) * P i = s ^ 2 * ∑ i ∈ T, P i := by
      rw [mul_sum, ← sum_filter_mem_eq' T]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [mul_pow, hσ2]; ring
      · simp
    rw [this, ← mul_assoc, hss, one_mul]; exact hT
  have a1 := key 1 (by simp)
  have a2 := key (-1) (by simp)
  have h3 : ∀ ω, (∑ i ∈ T, x i ω) ^ 2 ≤ b * (exp (1 * (s * ∑ i ∈ T, x i ω)) +
      exp (-1 * (s * ∑ i ∈ T, x i ω)) - 2) := by
    intro ω
    set y := ∑ i ∈ T, x i ω
    have h4 := one_add_sq_div_two_le_cosh (s * y)
    rw [cosh_eq] at h4
    have h5 : y ^ 2 = b * (s * y) ^ 2 := by rw [mul_pow, ← mul_assoc, hss, one_mul]
    rw [h5, one_mul, neg_one_mul]
    gcongr
    linarith
  calc _ ≤ ∫ ω, b * (exp (1 * (s * ∑ i ∈ T, x i ω)) + exp (-1 * (s * ∑ i ∈ T, x i ω)) - 2) ∂μ :=
        integral_mono hint (((a1.1.add a2.1).sub (integrable_const _)).const_mul _) h3
    _ = b * (∫ ω, exp (1 * (s * ∑ i ∈ T, x i ω)) ∂μ + ∫ ω, exp (-1 * (s * ∑ i ∈ T, x i ω)) ∂μ - 2) := by
        have i1 : ∫ ω, (exp (1 * (s * ∑ i ∈ T, x i ω)) + exp (-1 * (s * ∑ i ∈ T, x i ω)) - 2) ∂μ =
            ∫ ω, (exp (1 * (s * ∑ i ∈ T, x i ω)) + exp (-1 * (s * ∑ i ∈ T, x i ω))) ∂μ - ∫ _, 2 ∂μ :=
          integral_sub (a1.1.add a2.1) (integrable_const _)
        have i2 : ∫ ω, (exp (1 * (s * ∑ i ∈ T, x i ω)) + exp (-1 * (s * ∑ i ∈ T, x i ω))) ∂μ =
            ∫ ω, exp (1 * (s * ∑ i ∈ T, x i ω)) ∂μ + ∫ ω, exp (-1 * (s * ∑ i ∈ T, x i ω)) ∂μ :=
          integral_add a1.1 a2.1
        rw [integral_const_mul, i1, i2]; simp
    _ ≤ b * 4 := by
        have := exp_one_lt_d9
        gcongr
        linarith [a1.2, a2.2]
    _ = _ := by ring
where
  sum_filter_mem_eq' {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) {f : ι → ℝ} :
      ∑ i, (if i ∈ T then f i else 0) = ∑ i ∈ T, f i := by simp
  one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
    have h1 : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
      have := cosh_two_mul (x / 2)
      rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)] at this
      rw [this, cosh_sq]; ring
    have h2 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
      rw [sq_le_sq]
      rcases le_total 0 (x / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_iff.2 h)]; exact self_le_sinh_iff.2 h
      · rw [abs_of_nonpos h, abs_of_nonpos (sinh_nonpos_iff.2 h)]
        linarith [sinh_le_self_iff.2 h]
    rw [h1]; linarith [h2, show (x/2)^2 = x^2/4 by ring]

end
end SwitchQ
