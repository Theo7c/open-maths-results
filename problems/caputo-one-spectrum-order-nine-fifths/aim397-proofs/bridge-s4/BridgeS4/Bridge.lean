import AIM397.Interface
import Kernels.Main

/-!
# AIM 397: Sections 1 and 3 in the form of the assembly interface

NOT CERTIFIED.  Proves `Sec1Series`, `Sec1Kernels` and `Sec3` of `AIM397.Interface`, exactly as
stated there, from the results of `../kernels`.  No new mathematics except `simplex_univ`: the two
descriptions of Lebesgue measure on the simplex agree.
-/

open MeasureTheory Set

namespace AIM397.BridgeS4

open AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-! ## The definitions agree -/

lemma beta_eq : Kernels.beta = Assembly.beta := by
  norm_num [Kernels.beta, Assembly.beta, NonrealZero.alpha]

lemma alpha_eq : alpha = 9 / 5 := rfl

lemma eKer_eq : Assembly.eKer = Kernels.eK alpha := rfl
lemma wKer_eq : Assembly.wKer = Kernels.wK alpha := rfl
lemma a_eq : Assembly.a = Kernels.a := rfl
lemma Afun_eq : Assembly.Afun = Kernels.A := rfl
lemma Bfun_eq : Assembly.Bfun = Kernels.B := rfl
lemma N_A_eq : Assembly.N_A = Kernels.N_A := rfl

/-! ## The two simplex measures agree -/

/-- `(l_1,…,l_n) ↦ (1 - l_1 - … - l_n, l_1, …, l_n)`. -/
def consv {n : ℕ} (l : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (1 - ∑ i, l i) l

lemma measurable_consv {n : ℕ} : Measurable (consv (n := n)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [consv, Fin.cons_zero]; fun_prop
  · simp only [consv, Fin.cons_succ]; fun_prop

lemma simplexMeasure_consv (n : ℕ) :
    Kernels.simplexMeasure n = (volume.restrict (Kernels.reg n 1)).map consv := by
  rw [← Kernels.simplexMeasure_drop (0 : Fin (n + 1)),
    Measure.map_map measurable_consv (Kernels.measurable_drop 0)]
  conv_lhs => rw [← Measure.map_id (μ := Kernels.simplexMeasure n)]
  refine Measure.map_congr ?_
  filter_upwards [Kernels.simplexMeasure_mem n] with L hL
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have := hL.2
    rw [Fin.sum_univ_succ] at this
    simp only [id, Function.comp, consv, Fin.cons_zero, Kernels.drop, Fin.succAbove_zero]
    linarith
  · simp [consv, Kernels.drop]

/-- The interface's measure on the full simplex is the one of `../kernels`. -/
theorem simplex_univ (n : ℕ) :
    simplex (Finset.univ : Finset (Fin (n + 1))) = Kernels.simplexMeasure n := by
  have hmin : (Finset.univ : Finset (Fin (n + 1))).min' Finset.univ_nonempty = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_univ _)) (Fin.zero_le _)
  rw [simplexMeasure_consv, simplex, dif_pos Finset.univ_nonempty, hmin]
  set m : Fin (n + 1) → Measure ℝ := fun i =>
    if i ∈ Finset.univ.erase (0 : Fin (n + 1)) then (volume : Measure ℝ) else Measure.dirac 0
    with hm
  have hσ : ∀ i, SigmaFinite (m i) := by
    intro i; simp only [hm]; split_ifs <;> infer_instance
  have h0 : m 0 = Measure.dirac 0 := by simp [hm]
  have hs : (fun j : Fin n => m ((0 : Fin (n + 1)).succAbove j)) = fun _ => volume := by
    funext j; simp [hm]
  set z : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun l => Fin.cons (α := fun _ => ℝ) 0 l with hz
  have hzm : Measurable z := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hz, Fin.cons_zero]; fun_prop
    · simp only [hz, Fin.cons_succ]; fun_prop
  have hpi : Measure.pi m = (volume : Measure (Fin n → ℝ)).map z := by
    have h := (measurePreserving_piFinSuccAbove m 0).symm
    rw [h0, hs, Measure.dirac_prod] at h
    have h2 := h.map_eq
    have hmk : Measurable (Prod.mk (0 : ℝ) : (Fin n → ℝ) → ℝ × (Fin n → ℝ)) :=
      measurable_prodMk_left
    rw [Measure.map_map (MeasurableEquiv.measurable _) hmk] at h2
    rw [← h2, volume_pi]
    congr 1
    funext l i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [hz, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hsum : ∀ x : Fin (n + 1) → ℝ, ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), x j =
      ∑ j : Fin n, x j.succ := by
    intro x
    have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ (0 : Fin (n + 1)))
    rw [Fin.sum_univ_succ] at this
    linarith
  simp only [hsum]
  have hS : MeasurableSet {x : Fin (n + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ j : Fin n, x j.succ ≤ 1} :=
    (Kernels.measurableSet_nonneg (n + 1)).inter
      (measurableSet_le (f := fun x : Fin (n + 1) → ℝ => ∑ j : Fin n, x j.succ) (g := fun _ => 1)
        (Finset.measurable_sum _ fun j _ => measurable_pi_apply (Fin.succ j)) measurable_const)
  have hpre : z ⁻¹' {x : Fin (n + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ j : Fin n, x j.succ ≤ 1} =
      Kernels.reg n 1 := by
    ext l
    simp [hz, Kernels.reg, Fin.forall_fin_succ]
  rw [hpi, Measure.restrict_map hzm hS, hpre, Measure.map_map ?_ hzm]
  · congr 1
    funext l i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hz, consv]
    · simp [hz, consv]
  · refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne (Fin.succ_ne_zero j)]; fun_prop

lemma fTerm_eq (p : ℝ → ℝ) (n : ℕ) (lam : ℂ) :
    fTerm p n lam = Kernels.fN alpha p n lam := by
  rw [fTerm, simplex_univ, Kernels.fN]
  refine integral_congr_ae (.of_forall fun l => ?_)
  simp only [eKer_eq, wKer_eq, tail, Complex.ofReal_prod]

/-! ## `Sec1Series` -/

lemma isPotential_of_continuousOn {p : ℝ → ℝ} (hp : ContinuousOn p (Icc (0 : ℝ) 1)) :
    IsPotential p := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  refine ⟨(hp.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo, M, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hM t (Ioo_subset_Icc_self ht)

/-- Lemma 1.1, as stated in the interface. -/
theorem sec1Series : Sec1Series := by
  intro p hp D hD lam
  have hq := isPotential_of_continuousOn hp
  have h1 : (1 : ℝ) < alpha := by norm_num [alpha_eq]
  have h2 : alpha < 2 := by norm_num [alpha_eq]
  have he : (fun n => fTerm p n lam) = fun n => Kernels.fN alpha p n lam :=
    funext fun n => fTerm_eq p n lam
  constructor
  · obtain ⟨Q, -, hQ⟩ := Kernels.fN_bound h1 hq
    obtain ⟨E, -, hE⟩ := hQ ‖lam‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Kernels.majorant_summable E Q)
    rw [fTerm_eq]; exact hE n lam le_rfl
  · rw [he]; exact ((Kernels.lemma_1_1 h1 h2 hq).2.2.1 D hD).1 lam

/-! ## `Sec1Kernels` -/

/-- Lemma 1.2 in the form (1.2), (1.3) and Lemma 1.3, as stated in the interface. -/
theorem sec1Kernels : Sec1Kernels := by
  have hsub : {s : ℂ | 0 < s.re} ⊆ {s : ℂ | -(4 / 5) < s.re} := fun s (hs : 0 < s.re) => by
    change -(4 / 5) < s.re; linarith
  refine ⟨⟨Kernels.a_integrable, NonrealZero.b_integrable, Kernels.integral_a,
    Kernels.integral_b⟩, fun ρ y hρ hy => Kernels.eq_1_2 hρ hy,
    fun s hs => ⟨Kernels.N_A_integrable (by linarith), Kernels.N_B_integrable' (by linarith)⟩,
    Kernels.N_A_analytic.differentiableOn.mono hsub,
    Kernels.N_B_analytic.differentiableOn.mono hsub, fun s hs => Kernels.lemma_1_3 hs⟩

/-! ## `Sec3` -/

/-- Lemma 3.1, the zeros, an admissible line and Corollary 3.2, as stated in the interface. -/
theorem sec3 : Sec3 := by
  refine ⟨?_, Kernels.N_B_zeros_finite, ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, -, h⟩ := Kernels.lemma_3_1
    rw [beta_eq] at h
    exact ⟨C, h⟩
  · obtain ⟨δ, h1, h2, h3⟩ := Kernels.exists_line
    exact ⟨δ, h1, h2, h3⟩
  · obtain ⟨C, hC, h⟩ := Kernels.corollary_3_2 (by linarith [hδ.2.1] : 1 ≤ 3 / 2 - δ) hδ.2.2
    exact ⟨C, hC, h⟩

end AIM397.BridgeS4
