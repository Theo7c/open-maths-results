import SketchReal.Near1

/-! The Gaussian average behind the near case `q ≥ 1`: a direction that is almost orthogonal to `Ω`
gains more than it loses, because its row is independent of the other rows. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter Topology
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {N s l m : ℕ}

instance gaussian_open : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

instance std_open {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : (stdGaussian E).IsOpenPosMeasure := by
  constructor
  intro U hU hne h0
  have hc : Continuous fun x : Fin (finrank ℝ E) → ℝ => ∑ i, x i • stdOrthonormalBasis ℝ E i := by
    fun_prop
  rw [stdGaussian, Measure.map_apply hc.measurable hU.measurableSet] at h0
  refine (hU.preimage hc).measure_ne_zero _ ?_ h0
  obtain ⟨u, hu⟩ := hne
  refine ⟨fun i => (stdOrthonormalBasis ℝ E).repr u i, ?_⟩
  change ∑ i, (stdOrthonormalBasis ℝ E).repr u i • stdOrthonormalBasis ℝ E i ∈ U
  rwa [(stdOrthonormalBasis ℝ E).sum_repr]

instance gam_open {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} :
    (gam 𝕜 ι p).IsOpenPosMeasure := by
  have h : ∀ _i : Fin p, (stdGaussian (EuclideanSpace 𝕜 ι)).IsOpenPosMeasure := fun _ => std_open
  unfold gam
  exact Measure.pi.isOpenPosMeasure _

theorem col_cont {ι : Type} [Fintype ι] {p : ℕ} :
    Continuous (col : (Fin p → EuclideanSpace 𝕜 ι) → Matrix ι (Fin p) 𝕜) := by
  refine continuous_matrix fun i j => ?_
  simp only [col, of_apply]; fun_prop

theorem frob_cont {ι κ : Type} [Fintype ι] [Fintype κ] :
    Continuous (frobSq : Matrix ι κ 𝕜 → ℝ) := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).norm).pow 2

/-- The Gaussian mass of a small ball is positive. -/
theorem ball_pos {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} {δ : ℝ} :
    0 < ∫ t, max 0 (1 - frobSq (col t) / δ ^ 2) ∂(gam 𝕜 ι p) := by
  have hc : Continuous fun t : Fin p → EuclideanSpace 𝕜 ι => max 0 (1 - frobSq (col t) / δ ^ 2) :=
    continuous_const.max (continuous_const.sub ((frob_cont.comp col_cont).div_const _))
  have h0 : ∀ t : Fin p → EuclideanSpace 𝕜 ι, 0 ≤ max 0 (1 - frobSq (col t) / δ ^ 2) :=
    fun t => le_max_left _ _
  have h1 : ∀ t : Fin p → EuclideanSpace 𝕜 ι, max 0 (1 - frobSq (col t) / δ ^ 2) ≤ 1 := fun t =>
    max_le zero_le_one (by have := div_nonneg (frobSq_nonneg (col t)) (sq_nonneg δ); linarith)
  have hi : Integrable (fun t : Fin p → EuclideanSpace 𝕜 ι => max 0 (1 - frobSq (col t) / δ ^ 2))
      (gam 𝕜 ι p) := Integrable.of_bound hc.aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (h0 t)]; exact h1 t)
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  refine hc.isOpen_support.measure_pos _ ⟨0, ?_⟩
  have : frobSq (col (0 : Fin p → EuclideanSpace 𝕜 ι)) = 0 := by simp [frobSq, col]
  simp [Function.mem_support, this]

theorem kap1_pos {ι : Type} [Fintype ι] [DecidableEq ι] (hl : 0 < l) {A : Matrix ι (Fin l) 𝕜}
    (h : IsUnit (Aᴴ * A).det) : 0 < kap1 A := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have h1 : (Aᴴ * A).PosDef := (gram_psd A).posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h)
  exact (RCLike.pos_iff.1 h1.inv.trace_pos).1

/-- The bracket after the special row is split off. -/
noncomputable def brk (m : ℕ) (h : s ≤ N) (δ : ℝ) (B : Matrix (Fin N) (Fin l) 𝕜) : ℝ :=
  min 1 ((2 * m * ((1 + frobSq B) * kap1 (B.submatrix (Fin.castLE h) id)))⁻¹) -
    6 * min 1 (δ * √(kap1 (B.submatrix (Fin.castLE h) id)))

theorem sub_meas {X : Type*} [MeasurableSpace X] {ι κ ρ : Type} [Fintype ι] [Fintype κ]
    {f : X → Matrix ι κ 𝕜} (hf : Measurable f) (e : ρ → ι) :
    Measurable fun x => (f x).submatrix e id :=
  Measurable.of_eval_matrix _ fun _ _ => hf.eval_matrix

theorem min_abs {a : ℝ} (h : 0 ≤ a) : |min 1 a| ≤ 1 := by
  rw [abs_of_nonneg (le_min zero_le_one h)]; exact min_le_left _ _

theorem brk_pos (hm : 0 < m) (hl : 0 < l) (hls : l ≤ s) (h : s ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ∫ b, brk m h δ (col b) ∂(gam 𝕜 (Fin N) l) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let k : (Fin l → EuclideanSpace 𝕜 (Fin N)) → ℝ := fun b =>
    kap1 ((col b).submatrix (Fin.castLE h) id)
  have hk : Measurable k := kap1_meas.comp (sub_meas col_meas _)
  have hk0 : ∀ b, 0 ≤ k b := fun b => kap1_nonneg _
  let a : (Fin l → EuclideanSpace 𝕜 (Fin N)) → ℝ := fun b =>
    min 1 ((2 * m * ((1 + frobSq (col b)) * k b))⁻¹)
  have hf0 : ∀ b : Fin l → EuclideanSpace 𝕜 (Fin N), 0 ≤ frobSq (col b) := fun b => frobSq_nonneg _
  have ha0 : ∀ b, 0 ≤ (2 * m * ((1 + frobSq (col b)) * k b))⁻¹ := fun b => by
    have := hf0 b; have := hk0 b; positivity
  have ham : Measurable a := measurable_const.min
    ((((measurable_const.add (meas_frob col_meas)).mul hk).const_mul _).inv)
  have hai : Integrable a (gam 𝕜 (Fin N) l) := Integrable.of_bound ham.aestronglyMeasurable 1
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact min_abs (ha0 b))
  have hblock := ae_block (𝕜 := 𝕜) (f := (Fin.castLE h : Fin s → Fin N)) (p := l)
    (Fin.castLE_injective h) (by simpa using hls)
  have hapos : 0 < ∫ b, a b ∂(gam 𝕜 (Fin N) l) := by
    have h0 : 0 ≤ ∫ b, a b ∂(gam 𝕜 (Fin N) l) :=
      integral_nonneg fun b => le_min zero_le_one (ha0 b)
    refine h0.lt_of_ne' fun h1 => ?_
    rw [integral_eq_zero_iff_of_nonneg (fun b => le_min zero_le_one (ha0 b)) hai] at h1
    obtain ⟨b, hb1, hb2⟩ := (h1.and hblock).exists
    have h2 : 0 < k b := kap1_pos hl hb2
    have h4 : (0 : ℝ) < 1 + frobSq (col b) := by have := hf0 b; linarith
    have h5 : (0 : ℝ) < 2 * m := by positivity
    have h3 : 0 < a b := lt_min zero_lt_one (inv_pos.2 (mul_pos h5 (mul_pos h4 h2)))
    exact h3.ne' hb1
  let e : ℕ → (Fin l → EuclideanSpace 𝕜 (Fin N)) → ℝ := fun j b =>
    min 1 (1 / ((j : ℝ) + 1) * √(k b))
  have hem : ∀ j, Measurable (e j) := fun j =>
    measurable_const.min ((Real.continuous_sqrt.measurable.comp hk).const_mul _)
  have he0 : ∀ (j : ℕ) b, 0 ≤ 1 / ((j : ℝ) + 1) * √(k b) := fun j b =>
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hei : ∀ j, Integrable (e j) (gam 𝕜 (Fin N) l) := fun j =>
    Integrable.of_bound (hem j).aestronglyMeasurable 1
      (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact min_abs (he0 j b))
  have hlim : Tendsto (fun j => ∫ b, e j b ∂(gam 𝕜 (Fin N) l)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := gam 𝕜 (Fin N) l) (F := e)
      (f := fun _ => 0) (fun _ => 1) (fun j => (hem j).aestronglyMeasurable) (integrable_const 1)
      (fun j => ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact min_abs (he0 j b))
      (ae_of_all _ fun b => by
        have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) * √(k b)) atTop (𝓝 (0 * √(k b))) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).min h1
        rw [zero_mul, min_eq_right zero_le_one] at h2
        exact h2)
    simpa using this
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).2 ((∫ b, a b ∂(gam 𝕜 (Fin N) l)) / 6)
    (by positivity)).exists
  refine ⟨1 / ((j : ℝ) + 1), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · change 0 < ∫ b, (a b - 6 * e j b) ∂(gam 𝕜 (Fin N) l)
    rw [integral_sub hai ((hei j).const_mul 6), integral_const_mul]
    linarith

/-- First row and remaining rows. -/
def hd (Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜) : Matrix Unit (Fin l) 𝕜 := Ω.submatrix (fun _ => 0) id
def tl (Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜) : Matrix (Fin N) (Fin l) 𝕜 := Ω.submatrix Fin.succ id

theorem frob_hd_tl (Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜) :
    frobSq Ω = frobSq (hd Ω) + frobSq (tl Ω) := by
  simp [frobSq, hd, tl, Fin.sum_univ_succ]

/-- The standard form of the integrand. -/
noncomputable def Phi (m : ℕ) (h : s ≤ N) (δ : ℝ) (Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜) : ℝ :=
  max 0 (1 - frobSq (hd Ω) / δ ^ 2) *
    (lowNu m Ω (kap1 (Ω.submatrix (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → _) id)) -
      6 * min 1 (δ * √(kap1 (Ω.submatrix
        (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1)) id))))

theorem Phi_meas (m : ℕ) (h : s ≤ N) (δ : ℝ) :
    Measurable (Phi m h δ : Matrix (Fin (N + 1)) (Fin l) 𝕜 → ℝ) := by
  have hk : Measurable fun Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜 => kap1 (Ω.submatrix
      (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1)) id) :=
    kap1_meas.comp (sub_meas measurable_id _)
  exact (measurable_const.max (measurable_const.sub ((meas_frob (sub_meas measurable_id _)).div_const _))).mul
    ((lowNu_meas measurable_id hk).sub
      ((measurable_const.min ((Real.continuous_sqrt.measurable.comp hk).const_mul δ)).const_mul 6))

theorem Phi_abs (m : ℕ) (h : s ≤ N) {δ : ℝ} (hδ : 0 < δ) (Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜) :
    |Phi m h δ Ω| ≤ 7 := by
  set k := kap1 (Ω.submatrix (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1)) id) with hk
  have hk0 : 0 ≤ k := kap1_nonneg _
  have h1 : 0 ≤ max 0 (1 - frobSq (hd Ω) / δ ^ 2) := le_max_left _ _
  have h2 : max 0 (1 - frobSq (hd Ω) / δ ^ 2) ≤ 1 :=
    max_le zero_le_one (by have := div_nonneg (frobSq_nonneg (hd Ω)) (sq_nonneg δ); linarith)
  have h3 := lowNu_nonneg (m := m) Ω hk0
  have h4 := lowNu_le (m := m) Ω k
  have h5 : 0 ≤ min 1 (δ * √k) := le_min zero_le_one (by positivity)
  have h6 : min 1 (δ * √k) ≤ 1 := min_le_left _ _
  unfold Phi
  rw [← hk, abs_mul, abs_of_nonneg h1]
  have h7 : |lowNu m Ω k - 6 * min 1 (δ * √k)| ≤ 7 := abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ 1 * 7 := mul_le_mul h2 h7 (abs_nonneg _) zero_le_one
    _ = 7 := one_mul _

/-- Splitting off the first row. -/
theorem gam_hd_tl : MeasurePreserving
    (fun g : Fin l → EuclideanSpace 𝕜 (Fin (N + 1)) =>
      ((fun j => (toLp 2 (fun _ => g j 0) : EuclideanSpace 𝕜 Unit)),
       (fun j => (toLp 2 (fun i : Fin N => g j i.succ) : EuclideanSpace 𝕜 (Fin N)))))
    (gam 𝕜 (Fin (N + 1)) l) ((gam 𝕜 Unit l).prod (gam 𝕜 (Fin N) l)) := by
  let f : Unit ⊕ Fin N → Fin (N + 1) := Sum.elim (fun _ => 0) Fin.succ
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h
    · rfl
    · exact absurd h (Fin.succ_ne_zero b).symm
    · exact absurd h (Fin.succ_ne_zero a)
    · exact congrArg _ (Fin.succ_injective _ h)
  have h1 := gam_rows.comp (gam_rect (p := l) (sel 𝕜 f) (sel_iso hf))
  convert h1 using 1
  funext g
  have h2 : ∀ j i, (app (sel 𝕜 f) (g j)) i = g j (f i) := by
    intro j i; simp [app_apply, sel, mulVec, dotProduct, one_apply]
  refine Prod.ext ?_ ?_ <;> funext j <;> ext i <;> simp [h2, f]

theorem Phi_pos (hm : 0 < m) (hl : 0 < l) (hls : l ≤ s) (h : s ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < ∫ g, Phi m h δ (col g) ∂(gam 𝕜 (Fin (N + 1)) l) := by
  obtain ⟨δ, hδ, hδ1, hb⟩ := brk_pos (𝕜 := 𝕜) hm hl hls h
  refine ⟨δ, hδ, ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let F : (Fin l → EuclideanSpace 𝕜 Unit) × (Fin l → EuclideanSpace 𝕜 (Fin N)) → ℝ := fun x =>
    max 0 (1 - frobSq (col x.1) / δ ^ 2) * brk m h δ (col x.2)
  have hFm : Measurable F := by
    have hk : Measurable fun b : Fin l → EuclideanSpace 𝕜 (Fin N) =>
      kap1 ((col b).submatrix (Fin.castLE h) id) := kap1_meas.comp (sub_meas col_meas _)
    have h1 : Measurable fun b : Fin l → EuclideanSpace 𝕜 (Fin N) => brk m h δ (col b) :=
      (measurable_const.min ((((measurable_const.add (meas_frob col_meas)).mul hk).const_mul _).inv)).sub
        ((measurable_const.min ((Real.continuous_sqrt.measurable.comp hk).const_mul δ)).const_mul 6)
    exact (measurable_const.max (measurable_const.sub ((meas_frob (col_meas.comp measurable_fst)).div_const _))).mul
      (h1.comp measurable_snd)
  have hFi : ∫ x, F x ∂((gam 𝕜 Unit l).prod (gam 𝕜 (Fin N) l)) =
      (∫ t, max 0 (1 - frobSq (col t) / δ ^ 2) ∂(gam 𝕜 Unit l)) *
        ∫ b, brk m h δ (col b) ∂(gam 𝕜 (Fin N) l) :=
    integral_prod_mul (L := ℝ) (fun t => max 0 (1 - frobSq (col t) / δ ^ 2))
      fun b => brk m h δ (col b)
  have hpos : 0 < ∫ x, F x ∂((gam 𝕜 Unit l).prod (gam 𝕜 (Fin N) l)) := by
    rw [hFi]; exact mul_pos ball_pos hb
  rw [← gam_hd_tl.map_eq, integral_map gam_hd_tl.measurable.aemeasurable hFm.aestronglyMeasurable]
    at hpos
  refine hpos.trans_le (integral_mono_ae ?_ ?_ ?_)
  · refine Integrable.of_bound (hFm.comp gam_hd_tl.measurable).aestronglyMeasurable 7
      (ae_of_all _ fun g => ?_)
    set b : Fin l → EuclideanSpace 𝕜 (Fin N) := fun j => toLp 2 fun i => g j i.succ
    set t : Fin l → EuclideanSpace 𝕜 Unit := fun j => toLp 2 fun _ => g j 0
    have hk0 := kap1_nonneg ((col b).submatrix (Fin.castLE h) id)
    have hf0 := frobSq_nonneg (col b)
    have h1 : 0 ≤ max 0 (1 - frobSq (col t) / δ ^ 2) := le_max_left _ _
    have h2 : max 0 (1 - frobSq (col t) / δ ^ 2) ≤ 1 :=
      max_le zero_le_one (by have := div_nonneg (frobSq_nonneg (col t)) (sq_nonneg δ); linarith)
    have h3 : |brk m h δ (col b)| ≤ 7 := by
      have a1 : 0 ≤ (2 * m * ((1 + frobSq (col b)) * kap1 ((col b).submatrix (Fin.castLE h) id)))⁻¹ := by
        positivity
      have a2 : 0 ≤ δ * √(kap1 ((col b).submatrix (Fin.castLE h) id)) := by positivity
      have a3 := abs_le.1 (min_abs a1)
      have a4 : 0 ≤ min 1 (δ * √(kap1 ((col b).submatrix (Fin.castLE h) id))) :=
        le_min zero_le_one a2
      have a5 : min 1 (δ * √(kap1 ((col b).submatrix (Fin.castLE h) id))) ≤ 1 := min_le_left _ _
      have a6 : 0 ≤ min 1 ((2 * m * ((1 + frobSq (col b)) *
        kap1 ((col b).submatrix (Fin.castLE h) id)))⁻¹) := le_min zero_le_one a1
      unfold brk
      exact abs_le.2 ⟨by linarith, by linarith [a3.2]⟩
    change |max 0 (1 - frobSq (col t) / δ ^ 2) * brk m h δ (col b)| ≤ 7
    rw [abs_mul, abs_of_nonneg h1]
    calc _ ≤ 1 * 7 := mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
      _ = 7 := one_mul _
  · exact Integrable.of_bound ((Phi_meas m h δ).comp col_meas).aestronglyMeasurable 7
      (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact Phi_abs m h hδ _)
  · filter_upwards [ae_block (𝕜 := 𝕜) (p := l)
      (f := fun i : Fin s => (Fin.castLE h i).succ)
      ((Fin.succ_injective _).comp (Fin.castLE_injective h)) (by simpa using hls),
      ae_block (𝕜 := 𝕜) (p := l) (f := (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1)))
      (Fin.castLE_injective _) (by simp; omega)] with g h1 h2
    set Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜 := col g with hΩ
    have e1 : col (fun j => (toLp 2 (fun _ => g j 0) : EuclideanSpace 𝕜 Unit)) = hd Ω := by
      ext i j; rfl
    have e2 : col (fun j => (toLp 2 (fun i : Fin N => g j i.succ) : EuclideanSpace 𝕜 (Fin N))) =
        tl Ω := by ext i j; rfl
    change max 0 (1 - frobSq (col fun j => (toLp 2 (fun _ => g j 0) : EuclideanSpace 𝕜 Unit)) / δ ^ 2) *
      brk m h δ (col fun j => (toLp 2 (fun i : Fin N => g j i.succ) : EuclideanSpace 𝕜 (Fin N))) ≤
        Phi m h δ Ω
    rw [e1, e2]
    rcases (le_max_left 0 (1 - frobSq (hd Ω) / δ ^ 2)).eq_or_lt with h0 | h0
    · unfold Phi; rw [← h0]; simp
    unfold Phi
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have h3 : 0 < 1 - frobSq (hd Ω) / δ ^ 2 := (lt_max_iff.1 h0).resolve_left (lt_irrefl _)
    have h4 : frobSq (hd Ω) ≤ 1 := by
      have : frobSq (hd Ω) / δ ^ 2 < 1 := by linarith
      rw [div_lt_one (by positivity)] at this
      exact this.le.trans (pow_le_one₀ hδ.le hδ1)
    set B := (tl Ω).submatrix (Fin.castLE h) id with hB
    set A := Ω.submatrix (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1)) id with hA
    have hBA : B = tl A := by ext i j; simp [hB, hA, tl]
    have hB' : IsUnit (Bᴴ * B).det := h1
    have hk : kap1 A ≤ kap1 B := by
      refine kap1_mono h2 hB' ?_
      have e : Aᴴ * A - Bᴴ * B = (hd A)ᴴ * hd A := by
        rw [sub_eq_iff_eq_add, hBA]
        ext i j
        simp [mul_apply, hd, tl, Fin.sum_univ_succ]
      rw [e]; exact gram_psd _
    have hkA := kap1_pos hl h2
    have hkB := kap1_pos hl hB'
    have hfA : 0 < frobSq Ω := by
      refine (frobSq_nonneg Ω).lt_of_ne' fun h5 => ?_
      have h6 : ∀ i j, Ω i j = 0 := by
        intro i j
        have h7 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg ‖Ω i j‖)).1 h5 i (Finset.mem_univ _)
        have h8 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖Ω i j‖)).1 h7 j
          (Finset.mem_univ _)
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h8)
      have h9 := (gram_unit_iff A).1 h2 (Pi.single ⟨0, hl⟩ 1) (by
        funext i; simp [hA, mulVec, dotProduct, h6])
      have := congrFun h9 ⟨0, hl⟩
      simp at this
    have hfr : frobSq Ω ≤ 1 + frobSq (tl Ω) := by rw [frob_hd_tl]; linarith
    refine sub_le_sub ?_ ?_
    · refine min_le_min le_rfl (inv_anti₀ (by positivity) ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul hfr hk hkA.le (by linarith)
    · refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) hδ.le

/-- Rotation to the standard form. -/
theorem to_std (h : s ≤ N) {J : Matrix (Fin (N + 1)) (Fin (s + 1)) 𝕜} (hJ : Jᴴ * J = 1)
    {y : EuclideanSpace 𝕜 (Fin (N + 1))} (hy : app (J * Jᴴ) y = y) (hy0 : y ≠ 0) (δ : ℝ) :
    ∃ V : unitaryGroup (Fin (N + 1)) 𝕜, ∀ Ω : Matrix (Fin (N + 1)) (Fin l) 𝕜,
      hh δ Ω y * (lowNu m Ω (kap1 (Jᴴ * Ω)) - 6 * min 1 (δ * √(kap1 (Jᴴ * Ω)))) =
        ‖y‖ ^ 4 * Phi m h δ (V.1ᴴ * Ω) := by
  have hρ : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set ρ := ‖y‖ with hρd
  let x : EuclideanSpace 𝕜 (Fin (s + 1)) := ρ⁻¹ • app Jᴴ y
  have hx : ‖x‖ = 1 := by
    have h1 : ‖app Jᴴ y‖ ^ 2 = ρ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_app, app_app, conjTranspose_conjTranspose, hy,
        real_inner_self_eq_norm_sq]
    have h2 : ‖app Jᴴ y‖ = ρ := by rwa [sq_eq_sq₀ (norm_nonneg _) hρ.le] at h1
    rw [norm_smul, h2, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_cancel₀ hρ.ne']
  let X : Matrix (Fin (s + 1)) Unit 𝕜 := Matrix.of fun i _ => x i
  have hX : Xᴴ * X = 1 := by
    ext a b
    have h1 : (∑ i, ‖x i‖ ^ 2 : ℝ) = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
    have h2 : (Xᴴ * X) a b = ((∑ i, ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [X, mul_apply, conjTranspose_apply, of_apply, RCLike.star_def, RCLike.conj_mul]
      push_cast; rfl
    rw [h2, h1]; simp
  obtain ⟨V₁, hV₁⟩ := extend_frame (fun _ : Unit => (0 : Fin (s + 1)))
    (fun _ _ _ => rfl) X hX
  have hV₁u : V₁.1ᴴ * V₁.1 = 1 := mem_unitaryGroup_iff'.1 V₁.2
  have hV₁u' : V₁.1 * V₁.1ᴴ = 1 := mem_unitaryGroup_iff.1 V₁.2
  have hJ₂ : (J * V₁.1)ᴴ * (J * V₁.1) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hV₁u]
  obtain ⟨V, hV⟩ := extend_frame (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1))
    (Fin.castLE_injective _) (J * V₁.1) hJ₂
  refine ⟨V, fun Ω => ?_⟩
  have hVu' : V.1 * V.1ᴴ = 1 := mem_unitaryGroup_iff.1 V.2
  -- first rows of `V* Ω`
  have e1 : (V.1ᴴ * Ω).submatrix (Fin.castLE (Nat.succ_le_succ h) : Fin (s + 1) → Fin (N + 1)) id =
      V₁.1ᴴ * (Jᴴ * Ω) := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul]
    ext a b
    simp only [submatrix_apply, mul_apply (M := V.1ᴴ), mul_apply (M := (J * V₁.1)ᴴ),
      conjTranspose_apply, hV, id]
  have e2 : kap1 (V₁.1ᴴ * (Jᴴ * Ω)) = kap1 (Jᴴ * Ω) := by
    unfold kap1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc _ V₁.1,
      ← Matrix.mul_assoc V₁.1, hV₁u', Matrix.one_mul]
  have e3 : frobSq (V.1ᴴ * Ω) = frobSq Ω :=
    frobSq_unitary_mul V.1ᴴ (by rw [conjTranspose_conjTranspose]; exact hVu') Ω
  have hVy : ∀ i, V.1 i 0 = (ρ⁻¹ : ℝ) * y i := by
    intro i
    have h1 : V.1 i 0 = (J * V₁.1) i 0 := hV i 0
    have h2 : ∀ a, V₁.1 a 0 = x a := fun a => hV₁ a ()
    rw [h1, mul_apply]
    simp only [h2]
    have h3 : (app J x) i = ∑ a, J i a * x a := by simp [app_apply, mulVec, dotProduct]
    rw [← h3]
    simp only [x, map_smul, app_app, hy]
    simp [RCLike.real_smul_eq_coe_mul]
  have e4 : frobSq (hd (V.1ᴴ * Ω)) = ‖app Ωᴴ y‖ ^ 2 / ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    simp only [frobSq, hd, Finset.univ_unique, Finset.sum_singleton, submatrix_apply, id]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (V.1ᴴ * Ω) 0 k = ((ρ⁻¹ : ℝ) : 𝕜) * star ((app Ωᴴ y) k) := by
      rw [mul_apply]
      simp only [app_apply, mulVec, dotProduct, conjTranspose_apply, hVy, star_mul', star_sum,
        star_star, RCLike.star_def, RCLike.conj_ofReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_mul, RCLike.conj_conj]; ring
    rw [h1, norm_mul, norm_star, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hρ.le), mul_pow]
    field_simp
  have e5 : hh δ Ω y = ρ ^ 4 * max 0 (1 - frobSq (hd (V.1ᴴ * Ω)) / δ ^ 2) := by
    rw [hh, wt, ← hρd, e4, show ρ ^ 4 = ρ ^ 2 * ρ ^ 2 by ring, mul_assoc,
      mul_max_of_nonneg _ _ (sq_nonneg ρ), mul_zero, mul_comm]
    congr 2
    field_simp
  unfold Phi
  rw [e1, e2, e5, lowNu, lowNu, e3, mul_assoc]

/-- The average gain of one direction. -/
theorem core (hm : 0 < m) (hl : 0 < l) (hls : l ≤ s) (h : s ≤ N) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ ∀ J : Matrix (Fin (N + 1)) (Fin (s + 1)) 𝕜, Jᴴ * J = 1 →
      ∀ y : EuclideanSpace 𝕜 (Fin (N + 1)), app (J * Jᴴ) y = y →
        γ * ‖y‖ ^ 4 ≤ ∫ g, hh δ (col g) y * (lowNu m (col g) (kap1 (Jᴴ * col g)) -
          6 * min 1 (δ * √(kap1 (Jᴴ * col g)))) ∂(gam 𝕜 (Fin (N + 1)) l) := by
  obtain ⟨δ, hδ, hp⟩ := Phi_pos (𝕜 := 𝕜) hm hl hls h
  refine ⟨δ, _, hδ, hp, fun J hJ y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [hh]
  obtain ⟨V, hV⟩ := to_std (m := m) (l := l) h hJ hy hy0 δ
  simp_rw [hV]
  rw [integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  have hmp := gam_unitary (𝕜 := 𝕜) (p := l) V.1ᴴ (by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff'.1 V.2)
  have h1 := integral_map (μ := gam 𝕜 (Fin (N + 1)) l) hmp.measurable.aemeasurable
    (f := fun g => Phi m h δ (col g)) ((Phi_meas m h δ).comp col_meas).aestronglyMeasurable
  rw [hmp.map_eq] at h1
  rw [h1]
  simp_rw [col_app]

end SketchReal
