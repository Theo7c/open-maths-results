/- Bridge "Model", used by F3 and F4. The Gaussian matrix in eigenvalue coordinates and the passage
back to the law of `d` independent uniform directions.

`eigD d` is the law of the ordered eigenvalues of `XᵀX`; `eigO d` is that law times Haar measure.
`Wp p = (1/d) Oᵀ diag(μ) O`. The transfer theorem `transfer_le` says: if every pair in a measurable
set `K` forces every direction tuple `v` with this Wishart matrix into `S`, then
`eigO d K ≤ law d S`, for ANY set `S` (no measurability is assumed). -/
import B301Sharp.NormTail
import B301Sharp.GapLaw
import B301Sharp.HaarStep
import B301.Final
import B301Angle.Cover

open MeasureTheory ProbabilityTheory Set Matrix TopologicalSpace
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_485413_large_power

namespace B301Sharp

variable {d : ℕ}

/-! ### Exchange of rows and columns -/

lemma gaussN_box (u : Fin d → Set ℝ) :
    gaussN d (Set.pi univ u) = ∏ j, gaussianReal 0 1 (u j) := Measure.pi_pi _ _

lemma measurable_swapG : Measurable fun (G : Fin d → Fin d → ℝ) (i l : Fin d) => G l i :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun l =>
    (measurable_pi_apply i).comp (measurable_pi_apply l)

lemma map_swapG : (Measure.pi fun _ : Fin d => gaussN d).map
    (fun (G : Fin d → Fin d → ℝ) (i l : Fin d) => G l i) =
      Measure.pi fun _ : Fin d => gaussN d := by
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ : Fin d => Set.pi univ '' Set.pi univ fun _ : Fin d => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi) (fun _ => ?_) ?_
  · exact
      { set := fun _ => univ
        set_mem := fun _ => ⟨fun _ => univ, fun _ _ => by simp, Set.pi_univ _⟩
        finite := fun _ => measure_lt_top _ _
        spanning := iUnion_const _ }
  · intro s hs
    have hs' : ∀ i, ∃ t : Fin d → Set ℝ, (∀ j, MeasurableSet (t j)) ∧ Set.pi univ t = s i := by
      intro i
      obtain ⟨t, ht, h⟩ := hs i
      exact ⟨t, fun j => ht j (mem_univ j), h⟩
    choose t ht hts using hs'
    obtain rfl : (fun i => Set.pi univ (t i)) = s := funext hts
    have hbox : MeasurableSet (Set.pi univ fun i => Set.pi univ (t i)) :=
      MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun j => ht i j
    have hpre : (fun (G : Fin d → Fin d → ℝ) (i l : Fin d) => G l i) ⁻¹'
        (Set.pi univ fun i => Set.pi univ (t i)) =
        Set.pi univ fun l => Set.pi univ fun i => t i l := by
      ext G
      exact ⟨fun h l _ i _ => h i (mem_univ i) l (mem_univ l),
        fun h i _ l _ => h l (mem_univ l) i (mem_univ i)⟩
    rw [Measure.map_apply measurable_swapG hbox, hpre, Measure.pi_pi]
    simp only [gaussN_box]
    exact Finset.prod_comm

/-! ### The orthogonal group as a topological space -/

instance : SecondCountableTopology (OGrp d) := by
  haveI : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : MetrizableSpace (OGrp d) := by
  haveI : MetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MetrizableSpace (Fin d → Fin d → ℝ))
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

/-! ### The eigenvalue law -/

/-- The law of the ordered eigenvalues of `XᵀX`, `X` a `d × d` Gaussian matrix. -/
noncomputable def eigD (d : ℕ) : Measure (Fin d → ℝ) :=
  (Measure.pi fun _ : Fin d => gaussN d).map (eigG (le_refl d))

instance : IsProbabilityMeasure (eigD d) :=
  Measure.isProbabilityMeasure_map (measurable_eigG (le_refl d)).aemeasurable

lemma lint_eigD {F : (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ μ, F μ ∂eigD d =
      ∫⁻ G, F (eigG (le_refl d) G) ∂(Measure.pi fun _ : Fin d => gaussN d) :=
  lintegral_map hF (measurable_eigG (le_refl d))

/-- The weight form of the eigenvalue law. -/
lemma lint_eigD_wish {F : (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ μ, F μ ∂eigD d = wishC d d *
      ∫⁻ μ in ordPos d, ENNReal.ofReal (wishW (((d : ℝ) - d - 1) / 2) μ) * F μ :=
  (lint_eigD hF).trans (eigenvalue_density (le_refl d) hF)

lemma ae_ordPos : ∀ᵐ μ ∂eigD d, μ ∈ ordPos d := by
  have hm : MeasurableSet (ordPos d)ᶜ := (measurableSet_ordPos d).compl
  have h1 : eigD d (ordPos d)ᶜ = 0 := by
    rw [← lintegral_indicator_one hm, lint_eigD_wish (measurable_one.indicator hm)]
    have h2 : ∫⁻ μ in ordPos d, ENNReal.ofReal (wishW (((d : ℝ) - d - 1) / 2) μ) *
        (ordPos d)ᶜ.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) μ = ∫⁻ _ in ordPos d, 0 := by
      refine setLIntegral_congr_fun (measurableSet_ordPos d) fun μ hμ => ?_
      have h3 : (ordPos d)ᶜ.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) μ = 0 :=
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hμ) _
      change _ * (ordPos d)ᶜ.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) μ = 0
      rw [h3, mul_zero]
    rw [h2, lintegral_zero, mul_zero]
  exact h1

/-- Eigenvalues and, independently, uniform eigenvectors. -/
noncomputable def eigO (d : ℕ) : Measure ((Fin d → ℝ) × OGrp d) := (eigD d).prod (haarO d)

instance : IsProbabilityMeasure (eigO d) := by
  unfold eigO
  infer_instance

lemma ae_ordPos_fst : ∀ᵐ p ∂eigO d, p.1 ∈ ordPos d :=
  Measure.quasiMeasurePreserving_fst.ae ae_ordPos

/-! ### The matrix -/

lemma dmat_self (μ : Fin d → ℝ) : dmat d μ = Matrix.diagonal μ :=
  congrArg Matrix.diagonal (funext fun i => dif_pos i.2)

/-- `(1/d) Oᵀ diag(μ) O`. -/
noncomputable def Wp (p : (Fin d → ℝ) × OGrp d) : Matrix (Fin d) (Fin d) ℝ :=
  (d : ℝ)⁻¹ • ((p.2 : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal p.1 *
    (p.2 : Matrix (Fin d) (Fin d) ℝ))

/-- The entries of `Wp`, as a point of a product space. -/
noncomputable def mW (p : (Fin d → ℝ) × OGrp d) : Fin d → Fin d → ℝ := fun i j => Wp p i j

lemma continuous_mW : Continuous (mW : (Fin d → ℝ) × OGrp d → Fin d → Fin d → ℝ) := by
  have hO : Continuous fun p : (Fin d → ℝ) × OGrp d => (p.2 : Matrix (Fin d) (Fin d) ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hD : Continuous fun p : (Fin d → ℝ) × OGrp d => Matrix.diagonal p.1 :=
    continuous_fst.matrix_diagonal
  have h : Continuous fun p : (Fin d → ℝ) × OGrp d => (p.2 : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      Matrix.diagonal p.1 * (p.2 : Matrix (Fin d) (Fin d) ℝ) :=
    (hO.matrix_transpose.matrix_mul hD).matrix_mul hO
  exact continuous_pi fun i => continuous_pi fun j =>
    continuous_const.mul (h.matrix_elem i j)

lemma of_diagonal (μ : Fin d → ℝ) :
    Matrix.of (fun i j => Matrix.diagonal μ i j) = Matrix.diagonal μ := by
  ext i j
  rfl

lemma measurable_diagPair : Measurable fun p : (Fin d → ℝ) × OGrp d =>
    ((fun i j => Matrix.diagonal p.1 i j : Fin d → Fin d → ℝ), p.2) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact measurable_const

lemma measurable_conjDiag {f : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞}
    (hf : Measurable fun M : Fin d → Fin d → ℝ => f (Matrix.of M)) :
    Measurable fun p : (Fin d → ℝ) × OGrp d =>
      f ((p.2 : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal p.1 *
        (p.2 : Matrix (Fin d) (Fin d) ℝ)) := by
  have h := (measurable_conj_pair hf).comp (measurable_diagPair (d := d))
  simp only [Function.comp_def, of_diagonal] at h
  exact h

lemma lint_eigO_prod {G : (Fin d → ℝ) × OGrp d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂eigO d = wishC d d * ∫⁻ μ in ordPos d,
      ENNReal.ofReal (wishW (((d : ℝ) - d - 1) / 2) μ) * ∫⁻ O, G (μ, O) ∂haarO d := by
  have h1 : ∫⁻ p, G p ∂eigO d = ∫⁻ μ, ∫⁻ O, G (μ, O) ∂haarO d ∂eigD d :=
    lintegral_prod _ hG.aemeasurable
  rw [h1]
  exact lint_eigD_wish hG.lintegral_prod_right'

lemma lint_eigO_mat {f : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞}
    (hf : Measurable fun M : Fin d → Fin d → ℝ => f (Matrix.of M)) :
    ∫⁻ p, f ((p.2 : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal p.1 *
        (p.2 : Matrix (Fin d) (Fin d) ℝ)) ∂eigO d =
      ∫⁻ G : Fin d → Fin d → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN d) := by
  have h2 := wishart_haar (le_refl d) hf
  simp only [dmat_self] at h2
  exact (lint_eigO_prod (measurable_conjDiag hf)).trans h2.symm

/-- Events of the matrix have the same probability in both models. -/
lemma eigO_mW {C : Set (Fin d → Fin d → ℝ)} (hC : MeasurableSet C) :
    eigO d (mW ⁻¹' C) = (Measure.pi fun _ : Fin d => gaussN d)
      {G | (fun i j => (d : ℝ)⁻¹ * gramS G i j) ∈ C} := by
  let f : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞ := fun M =>
    C.indicator 1 fun i j => (d : ℝ)⁻¹ * M i j
  have hs : Measurable fun M : Fin d → Fin d → ℝ => fun i j => (d : ℝ)⁻¹ * M i j :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
      have h0 : Measurable fun M : Fin d → Fin d → ℝ => M i j :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact h0.const_mul _
  have hf : Measurable fun M : Fin d → Fin d → ℝ => f (Matrix.of M) :=
    (measurable_one.indicator hC).comp hs
  have hG : Measurable fun G : Fin d → Fin d → ℝ => fun i j : Fin d =>
      (d : ℝ)⁻¹ * gramS G i j := by
    simp only [gramS_apply]
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    fun_prop
  have h1 := lint_eigO_mat hf
  have h2 : eigO d (mW ⁻¹' C) = ∫⁻ p, f ((p.2 : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      Matrix.diagonal p.1 * (p.2 : Matrix (Fin d) (Fin d) ℝ)) ∂eigO d :=
    (lintegral_indicator_one (continuous_mW.measurable hC)).symm
  have h3 : ∫⁻ G : Fin d → Fin d → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN d) =
      (Measure.pi fun _ : Fin d => gaussN d)
        {G | (fun i j => (d : ℝ)⁻¹ * gramS G i j) ∈ C} := lintegral_indicator_one (hG hC)
  exact h2.trans (h1.trans h3)

/-! ### Transfer to the law of the directions -/

lemma gaussCols_wish {C : Set (Fin d → Fin d → ℝ)} (hC : MeasurableSet C) :
    B301.gaussCols d {x | (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ C} =
      (Measure.pi fun _ : Fin d => gaussN d)
        {G | (fun i j => (d : ℝ)⁻¹ * gramS G i j) ∈ C} := by
  have hx : ∀ i l : Fin d, Measurable fun x : B301.Cols d => x i l := fun i l =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) l).measurable.comp (measurable_pi_apply i)
  have hm : Measurable fun x : B301.Cols d => fun i j : Fin d =>
      (d : ℝ)⁻¹ * ∑ l, x i l * x j l :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (Finset.measurable_fun_sum _ fun l _ => (hx i l).mul (hx j l)).const_mul _
  have hT : MeasurableSet {x : B301.Cols d |
      (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ C} := hm hC
  have e1 := (congrArg (fun ν : Measure (B301.Cols d) => ν {x : B301.Cols d |
    (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ C}) (map_rowsE (d := d))).symm.trans
      (Measure.map_apply measurable_rowsE hT)
  have e2 := (congrArg (fun ν : Measure (Fin d → Fin d → ℝ) => ν (rowsE ⁻¹' {x : B301.Cols d |
    (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ C})) (map_swapG (d := d))).symm.trans
      (Measure.map_apply measurable_swapG (measurable_rowsE hT))
  refine e1.trans (e2.trans (congrArg _ ?_))
  ext G
  simp only [Set.mem_setOf_eq, gramS_apply]
  exact Iff.rfl

/-- **Transfer.** `S` need not be measurable. -/
theorem transfer_le (hd : 0 < d) {K : Set ((Fin d → ℝ) × OGrp d)} (hK : MeasurableSet K)
    {S : Set (Fin d → UnitSphere d)}
    (h : ∀ p ∈ K, p.1 ∈ ordPos d → ∀ (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
      (v : Fin d → UnitSphere d), B301.HasDirections x c v → B301.wish x = Wp p → v ∈ S) :
    eigO d K ≤ law d S := by
  haveI : Nontrivial (B301.E d) := by
    haveI := Fin.pos_iff_nonempty.mp hd
    infer_instance
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : B301.E d))).mpr zero_le_one
  let e : UnitSphere d := ⟨e₀, he₀⟩
  set K1 : Set ((Fin d → ℝ) × OGrp d) := K ∩ Prod.fst ⁻¹' ordPos d with hK1d
  have hK1 : MeasurableSet K1 := hK.inter (measurable_fst (measurableSet_ordPos d))
  have h0 : eigO d K ≤ eigO d K1 := by
    refine measure_mono_ae ?_
    filter_upwards [ae_ordPos_fst] with p hp
    exact fun hpK => ⟨hpK, hp⟩
  refine h0.trans (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨K', hsub, hcomp, hlt⟩ := hK1.exists_isCompact_lt_add (measure_ne_top (eigO d) K1)
    (ε := (ε : ℝ≥0∞)) (ENNReal.coe_ne_zero.2 hε.ne')
  refine hlt.le.trans (add_le_add ?_ le_rfl)
  have hC : MeasurableSet (mW '' K') := (hcomp.image continuous_mW).measurableSet
  have h1 : eigO d K' ≤ eigO d (mW ⁻¹' (mW '' K')) := measure_mono (subset_preimage_image _ _)
  have h2 : eigO d K' ≤ B301.gaussCols d
      {x | (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ mW '' K'} :=
    h1.trans ((eigO_mW hC).trans (gaussCols_wish hC).symm).le
  have hmeas : Measurable fun (x : B301.Cols d) (j : Fin d) => B301.dir e (x j) :=
    measurable_pi_lambda _ fun j => (B301.measurable_dir e).comp (measurable_pi_apply j)
  have h3 : B301.gaussCols d {x | (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ mW '' K'} ≤
      B301.gaussCols d ((fun (x : B301.Cols d) (j : Fin d) => B301.dir e (x j)) ⁻¹' S) := by
    refine measure_mono_ae ?_
    filter_upwards [B301.gaussCols_ne_zero hd] with x hx
    intro hxT
    obtain ⟨p, hp, hpe⟩ : (fun i j => (d : ℝ)⁻¹ * ∑ l, x i l * x j l) ∈ mW '' K' := hxT
    refine h p (hsub hp).1 (hsub hp).2 _ _ _ (B301.fin_hasDirections e hx) ?_
    ext i j
    exact (congrFun (congrFun hpe i) j).symm
  have h4 : B301.gaussCols d ((fun (x : B301.Cols d) (j : Fin d) => B301.dir e (x j)) ⁻¹' S) ≤
      law d S := by
    rw [B301.law_eq_map_gaussCols e]
    exact Measure.le_map_apply hmeas.aemeasurable S
  exact h2.trans (h3.trans h4)

/-- The form for `Good_d`, from the matrix criterion. -/
theorem good_ge (hd : 0 < d) {K : Set ((Fin d → ℝ) × OGrp d)} (hK : MeasurableSet K)
    (h : ∀ p ∈ K, p.1 ∈ ordPos d → B301.PencilDom (Wp p)) :
    eigO d K ≤ law d (B301Angle.GoodSet d) := by
  have h1 : eigO d K ≤ law d {v | B301.DomReal (matA v)} :=
    transfer_le hd hK fun p hp ho x c v hx hW =>
      B301.domReal_of_pencilDom x c v hx (by rw [hW]; exact h p hp ho)
  refine h1.trans (measure_mono_ae ?_)
  filter_upwards [B301Angle.ae_good_of_domReal hd] with v hv
  exact hv

/-- `1 - P(Good_d)` is at most the probability of any measurable exceptional set outside which the
criterion holds. -/
theorem one_sub_good_le (hd : 0 < d) {Z : Set ((Fin d → ℝ) × OGrp d)} (hZ : MeasurableSet Z)
    (h : ∀ p ∉ Z, p.1 ∈ ordPos d → B301.PencilDom (Wp p)) :
    1 - (law d (B301Angle.GoodSet d)).toReal ≤ (eigO d Z).toReal := by
  have h1 := good_ge hd hZ.compl fun p hp => h p hp
  have hS : law d (B301Angle.GoodSet d) ≠ ∞ := measure_ne_top _ _
  have h2 := ENNReal.toReal_mono hS h1
  have h3 : (eigO d Zᶜ).toReal = 1 - (eigO d Z).toReal := by
    have h4 := measure_add_measure_compl (μ := eigO d) hZ
    rw [measure_univ] at h4
    have h5 := congrArg ENNReal.toReal h4
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h5
    linarith
  linarith

/-! ### The two simple exceptional events -/

/-- The diagonal event for `Wp`. -/
lemma eigO_diag (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    eigO d {p | ∃ i, u ≤ |Wp p i i - 1|} ≤
      ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  have hC : MeasurableSet {M : Fin d → Fin d → ℝ | ∃ i, u ≤ |M i i - 1|} := by
    have h1 : {M : Fin d → Fin d → ℝ | ∃ i, u ≤ |M i i - 1|} =
        ⋃ i, {M : Fin d → Fin d → ℝ | u ≤ |M i i - 1|} := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rw [h1]
    refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
    have c1 : Continuous fun M : Fin d → Fin d → ℝ => M i i :=
      (continuous_apply i).comp (continuous_apply i)
    have c2 : Continuous fun M : Fin d → Fin d → ℝ => M i i - 1 := c1.sub continuous_const
    have h2 : Continuous fun M : Fin d → Fin d → ℝ => |M i i - 1| := c2.abs
    exact h2.measurable
  refine ((eigO_mW hC).le.trans (measure_mono ?_)).trans (diag_tail hd hu hu1)
  rintro G ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have h3 : u ≤ |(d : ℝ)⁻¹ * gramS G i i - 1| := hi
  rwa [inv_mul_eq_div] at h3

lemma measurableSet_diag (u : ℝ) :
    MeasurableSet {p : (Fin d → ℝ) × OGrp d | ∃ i, u ≤ |Wp p i i - 1|} := by
  have h1 : {p : (Fin d → ℝ) × OGrp d | ∃ i, u ≤ |Wp p i i - 1|} =
      ⋃ i, {p : (Fin d → ℝ) × OGrp d | u ≤ |mW p i i - 1|} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact Iff.rfl
  rw [h1]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
  have h2 : Continuous fun p : (Fin d → ℝ) × OGrp d => |mW p i i - 1| :=
    (((continuous_apply i).comp ((continuous_apply i).comp continuous_mW)).sub
      continuous_const).abs
  exact h2.measurable

/-- The norm event. -/
lemma eigD_norm (hd : 1 ≤ d) :
    eigD d {μ | ∃ i, 36 * (d : ℝ) < μ i} ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) / 4)) := by
  have hm : MeasurableSet {μ : Fin d → ℝ | ∃ i, 36 * (d : ℝ) < μ i} := by
    have h1 : {μ : Fin d → ℝ | ∃ i, 36 * (d : ℝ) < μ i} =
        ⋃ i, {μ : Fin d → ℝ | 36 * (d : ℝ) < μ i} := by
      ext μ
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rw [h1]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  refine (Measure.map_apply (measurable_eigG (le_refl d)) hm).le.trans
    ((measure_mono ?_).trans (norm_tail hd))
  rintro G ⟨i, hi⟩
  exact ⟨Fin.castLE (le_refl d) (Fin.rev i), hi⟩

end B301Sharp

#check @B301Sharp.transfer_le
#print axioms B301Sharp.transfer_le
#print axioms B301Sharp.one_sub_good_le
#print axioms B301Sharp.eigO_diag
#print axioms B301Sharp.eigD_norm
