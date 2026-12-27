/-
The transfer to independent uniform unit vectors and the final statement (step M12):
`uniform_power_rate`. The model (`UnitSphere`, `law`, `matA`, `failProb`) is the registry one, ported
unchanged in `port/OMAStatements`.
-/
import SectionSeven
import B301.SphereLaw

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open OMA.S_mo_485413_large_power

variable {d : ℕ}

/-- No failure at any power `s ≥ 2`, for the sample `v`. -/
def GoodSample (v : Fin d → UnitSphere d) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∑ i, ∑ j, (matA v ^ s) i j ^ 2 ≤ (matA v ^ s).trace

lemma continuous_matA : Continuous (matA : (Fin d → UnitSphere d) → Matrix (Fin d) (Fin d) ℝ) := by
  have hp : ∀ i : Fin d, Continuous fun v : Fin d → UnitSphere d => proj (v i) := fun i => by
    unfold proj
    have h : Continuous fun v : Fin d → UnitSphere d =>
        fun j => (v i : EuclideanSpace ℝ (Fin d)) j := by fun_prop
    exact continuous_const.sub (h.matrix_vecMulVec h)
  have h := continuous_list_prod (f := fun (i : Fin d) (v : Fin d → UnitSphere d) => proj (v i))
    (List.finRange d).reverse fun i _ => hp i
  refine h.congr fun v => ?_
  rw [matA, List.ofFn_eq_map, List.map_reverse]

lemma isClosed_good : IsClosed {v : Fin d → UnitSphere d | GoodSample v} := by
  simp only [GoodSample, Set.setOf_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le ?_ ?_
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_matA.pow s).matrix_elem i j).pow 2
  · exact (continuous_matA.pow s).matrix_trace

/-- With nonzero columns, the product of projections of the normalised columns is `projProduct`. -/
lemma matA_dir (e : UnitSphere d) (x : Cols d) (hx : ∀ j, x j ≠ 0) :
    matA (fun j => dir e (x j)) = projProduct (colMat x) := by
  rw [matA, projProduct]
  congr 3
  funext i
  have h1 : ∀ j, ((dir e (x i) : UnitSphere d) : EuclideanSpace ℝ (Fin d)) j
      = ‖x i‖⁻¹ * x i j := fun j => by
    simp only [dir, dif_neg (hx i)]; simp
  have h2 : ∑ a, colMat x a i ^ 2 = ‖x i‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (x i)).symm
  rw [proj, h2]
  congr 1
  ext a b
  simp only [vecMulVec_apply, h1, Matrix.smul_apply, smul_eq_mul, colMat, Matrix.of_apply]
  rw [← inv_pow]; ring

/-- The entries, read as columns in `EuclideanSpace`. -/
def toCols (y : Fin d × Fin d → ℝ) : Cols d := fun j => WithLp.toLp 2 fun i => y (i, j)

lemma measurable_toCols : Measurable (toCols : (Fin d × Fin d → ℝ) → Cols d) :=
  Measurable.of_eval fun j => (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (Measurable.of_eval fun i => measurable_pi_apply (i, j))

lemma map_toCols : (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1).map toCols
    = gaussCols d := by
  have h : (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1).map
      (fun (y : Fin d × Fin d → ℝ) (j i : Fin d) => y (i, j)) = colLaw d :=
    (map_columns (exists_gaussianMatrix d)).2
  have hT : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) := WithLp.measurable_toLp 2 _
  have h2 : (colLaw d).map (fun x j => (WithLp.toLp 2 (x j) : E d)) = gaussCols d := by
    haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin d => γ).map
        (WithLp.toLp 2 : (Fin d → ℝ) → E d)) := by
      rw [← pl_stdGaussian_eq_map]; infer_instance
    rw [colLaw, Measure.pi_map_pi fun _ => hT.aemeasurable, gaussCols, pl_stdGaussian_eq_map]
  have m1 : Measurable fun (x : Fin d → Fin d → ℝ) j => (WithLp.toLp 2 (x j) : E d) :=
    Measurable.of_eval fun j => hT.comp (measurable_pi_apply j)
  have m2 : Measurable fun (y : Fin d × Fin d → ℝ) (j i : Fin d) => y (i, j) :=
    Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply (i, j)
  rw [← h2, ← h, Measure.map_map m1 m2]
  rfl

/-- **The uniform power rate.** One absolute constant `C` such that for every `d ≥ 1`: for `d`
independent uniform unit vectors in `ℝ^d` and `A = (I - v_d v_dᵀ) ⋯ (I - v_1 v_1ᵀ)`, the probability
that `tr A^s < ‖A^s‖_F²` for SOME integer `s ≥ 2` is at most `C/d`. -/
theorem uniform_power_rate : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    law d {v | ∃ s : ℕ, 2 ≤ s ∧ (matA v ^ s).trace < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}
      ≤ ENNReal.ofReal (C / d) := by
  obtain ⟨C, hC, h⟩ := gaussian_all_powers
  refine ⟨C, hC, fun d hd => ?_⟩
  have hset : {v : Fin d → UnitSphere d | ∃ s : ℕ, 2 ≤ s ∧
      (matA v ^ s).trace < ∑ i, ∑ j, (matA v ^ s) i j ^ 2} = {v | GoodSample v}ᶜ := by
    ext v; simp [GoodSample]
  have hm : MeasurableSet ({v : Fin d → UnitSphere d | GoodSample v}ᶜ) :=
    isClosed_good.measurableSet.compl
  let e : UnitSphere d := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  have hdir : Measurable fun (x : Cols d) j => dir e (x j) :=
    Measurable.of_eval fun j => (measurable_dir e).comp (measurable_pi_apply j)
  have hpre : MeasurableSet {x : Cols d | (fun j => dir e (x j)) ∈
      ({v : Fin d → UnitSphere d | GoodSample v}ᶜ)} := hdir hm
  rw [hset, law_apply e hm, ← map_toCols, Measure.map_apply measurable_toCols hpre]
  refine le_trans (measure_mono_ae ?_) (h d hd (exists_gaussianMatrix d))
  have hne : ∀ᵐ x ∂((Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1).map toCols),
      ∀ j, (x : Cols d) j ≠ 0 := by rw [map_toCols]; exact gaussCols_ne_zero hd
  filter_upwards [ae_of_ae_map measurable_toCols.aemeasurable hne] with y hy hbad hgood
  refine hbad fun s hs => ?_
  rw [matA_dir e _ hy]
  exact hgood s hs

/-- The same bound for one power at a time, in the notation of the registry. -/
theorem failProb_le : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ s : ℕ, 2 ≤ s →
    failProb d s ≤ ENNReal.ofReal (C / d) := by
  obtain ⟨C, hC, h⟩ := uniform_power_rate
  refine ⟨C, hC, fun d hd s hs => le_trans (measure_mono ?_) (h d hd)⟩
  intro v hv
  exact ⟨s, hs, hv⟩

/-- The registry question, as a corollary (it was already answered in the registry by others). -/
theorem registry_main :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := failProb_le
  have h0 : Tendsto (fun d : ℕ => ENNReal.ofReal (C / d)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
    rwa [ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop 2).mono fun s hs => h d hd s hs)

end B301

#print axioms B301.uniform_power_rate
#print axioms B301.failProb_le
#print axioms B301.registry_main
