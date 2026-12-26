/- Rest of the linear-algebra half. -/
import OMAStatements.S_mo_485413_large_power
import B301.LargePower

open Matrix Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace B301

/-! ## B. From the good event to the registry statement

`Good_d` need not be measurable. The hypothesis is about the OUTER measure of the complement,
`law d (Good d)ᶜ → 0`. Do not replace it by `law d (Good d) → 1`: for a non-measurable set that is
weaker. If the probability half produces a measurable `E ⊆ Good d`, `measure_mono` gives this form. -/

section Measure

open OMA.S_mo_485413_large_power

/-- Reverse Fatou for sets, with no measurability assumption on `G`. -/
lemma limsup_measure_le_compl {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : ℕ → Set α) (hF : ∀ s, MeasurableSet (F s)) (G : Set α)
    (hG : ∀ x ∈ G, ∀ᶠ s in atTop, x ∉ F s) :
    limsup (fun s => μ (F s)) atTop ≤ μ Gᶜ := by
  let U : ℕ → Set α := fun N => ⋃ s, F (s + N)
  have hUm : ∀ N, MeasurableSet (U N) := fun N => MeasurableSet.iUnion fun s => hF (s + N)
  have hUa : Antitone U := by
    intro N M hNM x hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨s + (M - N), ?_⟩
    have he : s + (M - N) + N = s + M := by omega
    rw [he]
    exact hs
  have hlim : Tendsto (fun N => μ (U N)) atTop (𝓝 (μ (⋂ N, U N))) :=
    tendsto_measure_iInter_atTop (fun N => (hUm N).nullMeasurableSet) hUa
      ⟨0, measure_ne_top μ _⟩
  have hle : ∀ s, μ (F s) ≤ μ (U s) := fun s =>
    measure_mono fun x hx => Set.mem_iUnion.2 ⟨0, by rw [zero_add]; exact hx⟩
  have hsub : (⋂ N, U N) ⊆ Gᶜ := by
    intro x hx hxG
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hG x hxG)
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hx N)
    exact hN (s + N) (Nat.le_add_left N s) hs
  calc limsup (fun s => μ (F s)) atTop
      ≤ limsup (fun s => μ (U s)) atTop := limsup_le_limsup (Eventually.of_forall hle)
    _ = μ (⋂ N, U N) := hlim.limsup_eq
    _ ≤ μ Gᶜ := measure_mono hsub

instance uniformSphere_finite (d : ℕ) : IsFiniteMeasure (uniformSphere d) := by
  refine ⟨?_⟩
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

instance law_finite (d : ℕ) : IsFiniteMeasure (law d) := by
  unfold law
  infer_instance

lemma continuous_ofFn_reverse_prod {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Monoid M] [ContinuousMul M] : ∀ (k : ℕ) (f : Fin k → X → M), (∀ i, Continuous (f i)) →
      Continuous fun x => (List.ofFn fun i => f i x).reverse.prod
  | 0, _, _ => by simpa using continuous_const
  | k + 1, f, hf => by
    have ih := continuous_ofFn_reverse_prod k (fun i => f i.succ) fun i => hf i.succ
    have h := ih.mul (hf 0)
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

lemma continuous_matA (d : ℕ) : Continuous (matA : (Fin d → UnitSphere d) → _) := by
  unfold matA
  refine continuous_ofFn_reverse_prod d
    (fun (i : Fin d) (v : Fin d → UnitSphere d) => proj (v i)) fun i => ?_
  unfold proj
  have hc : Continuous fun v : Fin d → UnitSphere d =>
      fun j => ((v i : EuclideanSpace ℝ (Fin d)) j) :=
    continuous_pi fun j => (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_apply i)))
  exact continuous_const.sub (hc.matrix_vecMulVec hc)

/-- The failure event is open, hence measurable. -/
lemma measurableSet_fail (d s : ℕ) :
    MeasurableSet {v : Fin d → UnitSphere d |
      Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2} := by
  have hp : Continuous fun v : Fin d → UnitSphere d => matA v ^ s := (continuous_matA d).pow s
  refine (isOpen_lt hp.matrix_trace ?_).measurableSet
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hp.matrix_elem i j).pow 2

/-- For each fixed `d`. -/
theorem limsup_failProb_le (d : ℕ) (Good : Set (Fin d → UnitSphere d))
    (hG : ∀ v ∈ Good, DomReal (matA v)) :
    limsup (fun s => failProb d s) atTop ≤ law d Goodᶜ := by
  refine limsup_measure_le_compl (law d) _ (measurableSet_fail d) Good fun v hv => ?_
  filter_upwards [eventually_sq_le_trace (matA v) (hG v hv)] with s hs
  exact not_lt.2 hs

/-- **Part (b).** The conclusion is the registry statement, word for word. -/
theorem registry_of_good (Good : ∀ d, Set (Fin d → UnitSphere d))
    (hG : ∀ d, ∀ v ∈ Good d, DomReal (matA v))
    (hP : Tendsto (fun d => law d (Good d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun d => limsup_failProb_le d (Good d) (hG d))

end Measure

/-! ## C. Exact reduction of matA -/

section Reduction

open OMA.S_mo_485413_large_power

/-- `f (k-1) * ... * f 0`. -/
def prodRev {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => f k * prodRev f k

/-- The registry's reversed `List.ofFn` product has the last factor leftmost. -/
lemma ofFn_reverse_prod {M : Type*} [Monoid M] (f : ℕ → M) (k : ℕ) :
    (List.ofFn fun i : Fin k => f i).reverse.prod = prodRev f k := by
  induction k with
  | zero => simp [prodRev]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simpa [prodRev] using congrArg (f k * ·) ih

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Partial products of the sweep, `P k = (1 - u_{k-1} u_{k-1}ᵀ) ... (1 - u_0 u_0ᵀ)`. -/
def sweep (u : ℕ → m → ℝ) (k : ℕ) : Matrix m m ℝ :=
  prodRev (fun j => 1 - vecMulVec (u j) (u j)) k

lemma sweep_succ (u : ℕ → m → ℝ) (k : ℕ) :
    sweep u (k + 1) = sweep u k - vecMulVec (u k) (u k ᵥ* sweep u k) := by
  change (1 - vecMulVec (u k) (u k)) * sweep u k = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul]

/-- Telescoping: `A = 1 - Σ u_j c_jᵀ` with rows `c_jᵀ = u_jᵀ P_j`. No unit length is used. -/
lemma sweep_eq (u : ℕ → m → ℝ) (k : ℕ) :
    sweep u k = 1 - ∑ j ∈ Finset.range k, vecMulVec (u j) (u j ᵥ* sweep u j) := by
  induction k with
  | zero => simp [sweep, prodRev]
  | succ k ih => rw [sweep_succ, Finset.sum_range_succ, ← sub_sub, ← ih]

/-- The triangular relation `(1 + L_V) C = Vᵀ`, one row at a time. -/
lemma sweep_rows (u : ℕ → m → ℝ) (x : m → ℝ) (k : ℕ) :
    x ᵥ* sweep u k + ∑ j ∈ Finset.range k, (x ⬝ᵥ u j) • (u j ᵥ* sweep u j) = x := by
  induction k with
  | zero => simp [sweep, prodRev]
  | succ k ih =>
    rw [sweep_succ, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, Finset.sum_range_succ]
    calc _ = x ᵥ* sweep u k + ∑ j ∈ Finset.range k, (x ⬝ᵥ u j) • (u j ᵥ* sweep u j) := by abel
      _ = x := ih

/-- `1 - VC` and `1 - CV` have the same characteristic polynomial; no invertibility. -/
lemma charpoly_one_sub_mul_comm (V C : Matrix m m ℝ) :
    (1 - V * C).charpoly = (1 - C * V).charpoly := by
  have h1 : 1 - V * C = (-V) * C - Matrix.scalar m (-1 : ℝ) := by
    rw [map_neg, map_one, sub_neg_eq_add, Matrix.neg_mul]; abel
  have h2 : 1 - C * V = C * (-V) - Matrix.scalar m (-1 : ℝ) := by
    rw [map_neg, map_one, sub_neg_eq_add, Matrix.mul_neg]; abel
  rw [h1, h2, Matrix.charpoly_sub_scalar, Matrix.charpoly_sub_scalar,
    Matrix.charpoly_mul_comm (-V) C]

variable {d : ℕ}

/-- Coordinates of the registry's unit vectors. -/
def coord (v : Fin d → UnitSphere d) (i : Fin d) : Fin d → ℝ :=
  fun j => (v i : EuclideanSpace ℝ (Fin d)) j

/-- Gram matrix of a family of columns. -/
def gram (x : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => x i ⬝ᵥ x j

/-- Lower triangular part WITH the diagonal; `low W = D + L`. -/
def low (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if j ≤ i then W i j else 0

lemma det_low (W : Matrix (Fin d) (Fin d) ℝ) : (low W).det = ∏ i, W i i := by
  have h : (low W).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp [low, not_le.2 hij']
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [low]

/-! Helpers for section C (prefix `det_`). -/

lemma det_cx_sub {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ) :
    cx (M - N) = cx M - cx N := map_sub _ _ _

lemma det_cx_add {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ) :
    cx (M + N) = cx M + cx N := map_add _ _ _

lemma det_cx_mul {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ) :
    cx (M * N) = cx M * cx N := map_mul _ _ _

lemma det_cx_one {n : Type*} [Fintype n] [DecidableEq n] :
    cx (1 : Matrix n n ℝ) = 1 := map_one _

lemma det_cx_smul {n : Type*} [Fintype n] [DecidableEq n] (a : ℝ) (M : Matrix n n ℝ) :
    cx (a • M) = (a : ℂ) • cx M := by
  ext i j
  simp only [cx_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

lemma det_low_apply (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    low W i j = if j ≤ i then W i j else 0 := rfl

lemma det_gram_apply (x : Fin d → Fin d → ℝ) (i j : Fin d) : gram x i j = x i ⬝ᵥ x j := rfl

lemma det_coord_unit (v : Fin d → UnitSphere d) (i : Fin d) : coord v i ⬝ᵥ coord v i = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (v i : EuclideanSpace ℝ (Fin d))
  have hn : ‖(v i : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.1 (v i).2
  rw [hn, one_pow] at h
  calc coord v i ⬝ᵥ coord v i
      = ∑ j, ((v i : EuclideanSpace ℝ (Fin d)) j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => (sq _).symm
    _ = 1 := h.symm

/-- The registry's vectors extended by 0 to all of `ℕ`. -/
def detExt (v : Fin d → UnitSphere d) : ℕ → Fin d → ℝ :=
  fun j => if h : j < d then coord v ⟨j, h⟩ else 0

lemma detExt_coe (v : Fin d → UnitSphere d) (i : Fin d) : detExt v (i : ℕ) = coord v i := by
  unfold detExt
  rw [dif_pos i.is_lt]

lemma det_matA_eq_sweep (v : Fin d → UnitSphere d) : matA v = sweep (detExt v) d := by
  have h1 : (fun i : Fin d => proj (v i)) =
      fun i : Fin d => 1 - vecMulVec (detExt v (i : ℕ)) (detExt v (i : ℕ)) := by
    funext i
    rw [detExt_coe]
    rfl
  have h2 : matA v = (List.ofFn fun i : Fin d => proj (v i)).reverse.prod := rfl
  rw [h2, h1]
  exact ofFn_reverse_prod (fun j => 1 - vecMulVec (detExt v j) (detExt v j)) d

/-- A sum over `Fin d` cut off at `i` is a sum over `range (i + 1)`. -/
lemma det_sum_le (f : ℕ → ℝ) (i : Fin d) :
    ∑ j : Fin d, (if (j : ℕ) ≤ (i : ℕ) then f (j : ℕ) else 0) =
      ∑ j ∈ Finset.range ((i : ℕ) + 1), f j := by
  have h1 := Finset.sum_range (n := d) (fun j : ℕ => if j ≤ (i : ℕ) then f j else 0)
  rw [← h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have hi := i.is_lt
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `matA v = 1 - V C` and `low(VᵀV) C = Vᵀ`, with `V` the matrix of columns `v i`.
Sketch: extend `coord v` to `u : ℕ → _` by 0; `ofFn_reverse_prod`, `sweep_eq` and
`Finset.sum_range` give the first claim; `sweep_rows` at `x = u i, k = i` gives row `i` of the
second, the diagonal entry of `low` being `v i ⬝ v i = 1`. -/
lemma matA_factor (v : Fin d → UnitSphere d) :
    ∃ C : Matrix (Fin d) (Fin d) ℝ,
      matA v = 1 - (Matrix.of fun k i => coord v i k) * C ∧
      low (gram (coord v)) * C = Matrix.of fun i k => coord v i k := by
  refine ⟨Matrix.of fun i k => (detExt v (i : ℕ) ᵥ* sweep (detExt v) (i : ℕ)) k, ?_, ?_⟩
  · rw [det_matA_eq_sweep, sweep_eq, Finset.sum_range]
    congr 1
    ext k j
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.of_apply, detExt_coe]
  · ext i k
    have hrow := congrFun (sweep_rows (detExt v) (detExt v (i : ℕ)) (i : ℕ)) k
    rw [Pi.add_apply, Finset.sum_apply] at hrow
    have hterm : ∀ j : Fin d,
        low (gram (coord v)) i j *
            (Matrix.of fun (i : Fin d) k =>
              (detExt v (i : ℕ) ᵥ* sweep (detExt v) (i : ℕ)) k) j k =
          if (j : ℕ) ≤ (i : ℕ) then
            (detExt v (i : ℕ) ⬝ᵥ detExt v (j : ℕ)) *
              (detExt v (j : ℕ) ᵥ* sweep (detExt v) (j : ℕ)) k
          else 0 := by
      intro j
      rw [det_low_apply, Matrix.of_apply, det_gram_apply, ← detExt_coe v i, ← detExt_coe v j]
      by_cases hij : j ≤ i
      · have hij' : (j : ℕ) ≤ (i : ℕ) := hij
        rw [if_pos hij, if_pos hij']
      · have hij' : ¬ (j : ℕ) ≤ (i : ℕ) := hij
        rw [if_neg hij, if_neg hij', zero_mul]
    have hone : detExt v (i : ℕ) ⬝ᵥ detExt v (i : ℕ) = 1 := by
      rw [detExt_coe, det_coord_unit]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => hterm j,
      det_sum_le (fun n => (detExt v (i : ℕ) ⬝ᵥ detExt v n) *
        (detExt v n ᵥ* sweep (detExt v) n) k) i,
      Finset.sum_range_succ, hone, one_mul, add_comm, Matrix.of_apply, ← detExt_coe v i]
    exact hrow

lemma det_isUnit_low (v : Fin d → UnitSphere d) : IsUnit (low (gram (coord v))).det := by
  have h1 : (low (gram (coord v))).det = 1 := by
    rw [det_low]
    exact Finset.prod_eq_one fun i _ => det_coord_unit v i
  rw [h1]
  exact isUnit_one

/-- Exact reduction with unit vectors. `V` need not be invertible. -/
theorem charpoly_matA (v : Fin d → UnitSphere d) :
    (matA v).charpoly =
      (1 - (low (gram (coord v)))⁻¹ * gram (coord v)).charpoly := by
  obtain ⟨C, hA, hC⟩ := matA_factor v
  have hdet : IsUnit (low (gram (coord v))).det := det_isUnit_low v
  have hC' : C = (low (gram (coord v)))⁻¹ * Matrix.of fun i k => coord v i k := by
    rw [← hC, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  have hG : (Matrix.of fun i k => coord v i k) * (Matrix.of fun k i => coord v i k)
      = gram (coord v) := by
    ext i j
    simp [Matrix.mul_apply, gram, dotProduct]
  rw [hA, charpoly_one_sub_mul_comm, hC', Matrix.mul_assoc, hG]

/-- Normalised Gram matrix `W = XᵀX/d`; `x i` is column `i`. -/
noncomputable def wish (x : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (d : ℝ)⁻¹ • gram x

/-- `x` has the directions of `v` and positive lengths `c`. -/
def HasDirections (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d) : Prop :=
  (∀ i, 0 < c i) ∧ ∀ i, x i = c i • coord v i

/-- `lam` solves the eigenvalue pencil of `W`: `W y = (1 - lam)(D+L) y` for some `y ≠ 0`. -/
def Pencil (W : Matrix (Fin d) (Fin d) ℝ) (lam : ℂ) : Prop :=
  ∃ y : Fin d → ℂ, y ≠ 0 ∧ ((lam - 1) • cx (low W) + cx W) *ᵥ y = 0

/-- Real form of the scaling `gram x = S * gram v * S`, entry by entry. -/
lemma det_wish_apply (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (i j : Fin d) :
    wish x i j = (d : ℝ)⁻¹ * (c i * c j * gram (coord v) i j) := by
  have h1 : wish x i j = (d : ℝ)⁻¹ * (x i ⬝ᵥ x j) := rfl
  rw [h1, hx.2 i, hx.2 j, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    det_gram_apply]
  ring

lemma det_low_wish_apply (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (i j : Fin d) :
    low (wish x) i j = (d : ℝ)⁻¹ * (c i * c j * low (gram (coord v)) i j) := by
  rw [det_low_apply, det_low_apply]
  by_cases hij : j ≤ i
  · rw [if_pos hij, if_pos hij, det_wish_apply x c v hx]
  · rw [if_neg hij, if_neg hij, mul_zero, mul_zero]

/-- The pencil of `wish x` is a rescaling of the pencil of the unit vectors. -/
lemma det_pencil_scale (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (lam : ℂ) (y : Fin d → ℂ) (i : Fin d) :
    (((lam - 1) • cx (low (wish x)) + cx (wish x)) *ᵥ y) i =
      ((d : ℂ)⁻¹ * (c i : ℂ)) *
        (((lam - 1) • cx (low (gram (coord v))) + cx (gram (coord v))) *ᵥ
          fun j => (c j : ℂ) * y j) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cx_apply]
  rw [det_low_wish_apply x c v hx, det_wish_apply x c v hx]
  push_cast
  ring

lemma det_pencil_gram (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (lam : ℂ) :
    Pencil (wish x) lam ↔ ∃ y : Fin d → ℂ, y ≠ 0 ∧
      ((lam - 1) • cx (low (gram (coord v))) + cx (gram (coord v))) *ᵥ y = 0 := by
  have hc : ∀ i, (c i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hx.1 i).ne'
  constructor
  · rintro ⟨y, hy, hy0⟩
    refine ⟨fun j => (c j : ℂ) * y j, ?_, ?_⟩
    · intro h0
      apply hy
      funext j
      have h1 : (c j : ℂ) * y j = 0 := congrFun h0 j
      exact (mul_eq_zero.1 h1).resolve_left (hc j)
    · funext i
      have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (by
        have := i.is_lt
        omega)).ne'
      have h1 := det_pencil_scale x c v hx lam y i
      rw [hy0] at h1
      have h2 := h1.symm
      rw [Pi.zero_apply] at h2
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (inv_ne_zero hd) (hc i))
  · rintro ⟨y, hy, hy0⟩
    have hback : (fun j => (c j : ℂ) * ((c j : ℂ)⁻¹ * y j)) = y := by
      funext j
      exact mul_inv_cancel_left₀ (hc j) (y j)
    refine ⟨fun j => (c j : ℂ)⁻¹ * y j, ?_, ?_⟩
    · intro h0
      apply hy
      funext j
      have h1 : (c j : ℂ)⁻¹ * y j = 0 := congrFun h0 j
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (hc j))
    · funext i
      rw [det_pencil_scale x c v hx lam _ i, hback, hy0, Pi.zero_apply, mul_zero]

/-- Left multiplication by `low G` clears the inverse. -/
lemma det_clear_inverse (Lo G : Matrix (Fin d) (Fin d) ℝ) (h : IsUnit Lo.det) (lam : ℂ) :
    cx Lo * (Matrix.scalar (Fin d) lam - cx (1 - Lo⁻¹ * G)) = (lam - 1) • cx Lo + cx G := by
  have h1 : cx Lo * cx (Lo⁻¹ * G) = cx G := by
    rw [← det_cx_mul, Matrix.mul_nonsing_inv_cancel_left _ _ h]
  have h2 : (Matrix.scalar (Fin d) lam : Matrix (Fin d) (Fin d) ℂ) = lam • 1 := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [h2, det_cx_sub, det_cx_one, Matrix.mul_sub, Matrix.mul_sub, h1, Matrix.mul_smul,
    Matrix.mul_one, sub_smul, one_smul]
  abel

lemma det_clear_iff (Lo G : Matrix (Fin d) (Fin d) ℝ) (h : IsUnit Lo.det) (lam : ℂ)
    (y : Fin d → ℂ) :
    (Matrix.scalar (Fin d) lam - cx (1 - Lo⁻¹ * G)) *ᵥ y = 0 ↔
      ((lam - 1) • cx Lo + cx G) *ᵥ y = 0 := by
  rw [← det_clear_inverse Lo G h lam, ← Matrix.mulVec_mulVec]
  constructor
  · intro h0
    rw [h0, Matrix.mulVec_zero]
  · intro h0
    have h1 := congrArg (fun z => cx Lo⁻¹ *ᵥ z) h0
    have h2 : cx Lo⁻¹ * cx Lo = 1 := by
      rw [← det_cx_mul, Matrix.nonsing_inv_mul _ h, det_cx_one]
    simp only [Matrix.mulVec_zero] at h1
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h1
    exact h1

/-- **Part (c), form used below.** No inverse, no `mu`, no invertibility of `W`.
Sketch: from `charpoly_matA`, `det(lam - A) = det((lam-1) low G + G)` since `det (low G) = 1`;
scaling by `S` and `d` multiplies it by a nonzero factor (`d > 0` if any eigenvalue exists); then
`Matrix.mem_spectrum_iff_isRoot_charpoly`, `Matrix.eval_charpoly`, `Matrix.charpoly_map`,
`Matrix.exists_mulVec_eq_zero_iff`. -/
theorem mem_spectrum_matA_iff (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) (lam : ℂ) :
    lam ∈ spectrum ℂ (cx (matA v)) ↔ Pencil (wish x) lam := by
  have hmap : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (cx M).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := fun M => Matrix.charpoly_map M _
  have hchar : (cx (matA v)).charpoly =
      (cx (1 - (low (gram (coord v)))⁻¹ * gram (coord v))).charpoly := by
    rw [hmap, hmap, charpoly_matA]
  rw [det_pencil_gram x c v hx, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar,
    Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun y =>
    and_congr_right fun _ => det_clear_iff _ _ (det_isUnit_low v) lam y

end Reduction

/-! ## D. Deterministic criterion

Stated for one positive definite `W`, without square roots: `x* W y` replaces the inner product
after the substitution `W^{1/2}`. The draft's `B` corresponds to the pencil `Q y = z W y` with
`Q = l (D + 2K) = l (2 low W - W)`. -/

section Criterion

variable {d : ℕ}

/-- `x* M y`. -/
noncomputable def sesq (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) : ℂ :=
  star x ⬝ᵥ (cx M *ᵥ y)

/-- `|y|^2`. -/
noncomputable def nsq (y : Fin d → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2

/-- `K = (L - Lᵀ)/2`. -/
noncomputable def skewK (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ)⁻¹ • (low W - (low W)ᵀ)

/-- `Q = l (D + 2K)`. -/
noncomputable def Qmat (W : Matrix (Fin d) (Fin d) ℝ) (l : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  l • ((2 : ℝ) • low W - W)

/-! ### D.0 Algebra of `sesq` -/

lemma det_sesq_eq (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq M x y = ∑ i, ∑ j, star (x i) * ((M i j : ℂ) * y j) := by
  simp only [sesq, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, cx_apply]

lemma det_sesq_smul_right (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (x y : Fin d → ℂ) :
    sesq M x (c • y) = c * sesq M x y := by
  unfold sesq
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma det_sesq_smul_left (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (x y : Fin d → ℂ) :
    sesq M (c • x) y = star c * sesq M x y := by
  unfold sesq
  rw [star_smul, smul_dotProduct, smul_eq_mul]

lemma det_sesq_sub_right (M : Matrix (Fin d) (Fin d) ℝ) (x y z : Fin d → ℂ) :
    sesq M x (y - z) = sesq M x y - sesq M x z := by
  unfold sesq
  rw [Matrix.mulVec_sub, dotProduct_sub]

lemma det_sesq_add_mat (M N : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (M + N) x y = sesq M x y + sesq N x y := by
  unfold sesq
  rw [det_cx_add, Matrix.add_mulVec, dotProduct_add]

lemma det_sesq_sub_mat (M N : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (M - N) x y = sesq M x y - sesq N x y := by
  unfold sesq
  rw [det_cx_sub, Matrix.sub_mulVec, dotProduct_sub]

lemma det_sesq_smul_mat (a : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (a • M) x y = (a : ℂ) * sesq M x y := by
  unfold sesq
  rw [det_cx_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `conj (x* M y) = y* Mᵀ x` for real `M`. -/
lemma det_sesq_star (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    star (sesq M x y) = sesq Mᵀ y x := by
  rw [det_sesq_eq, det_sesq_eq, star_sum]
  simp only [star_sum]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hM : star ((M j i : ℝ) : ℂ) = ((M j i : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [star_mul', star_mul', star_star, hM, Matrix.transpose_apply]
  ring

lemma det_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_eq_conj_mul_self.symm

lemma det_cx_diagonal (e : Fin d → ℝ) :
    cx (Matrix.diagonal e) = Matrix.diagonal fun i => (e i : ℂ) := by
  ext i j
  rw [cx_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, Complex.ofReal_zero]

lemma det_sesq_diagonal (e : Fin d → ℝ) (a b : Fin d → ℂ) :
    sesq (Matrix.diagonal e) a b = ∑ i, (e i : ℂ) * (star (a i) * b i) := by
  unfold sesq
  rw [det_cx_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma det_sesq_diagonal_self (e : Fin d → ℝ) (a : Fin d → ℂ) :
    sesq (Matrix.diagonal e) a a = ((∑ i, e i * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [det_sesq_diagonal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [det_star_mul, Complex.ofReal_mul]

lemma det_sesq_one_self (a : Fin d → ℂ) : sesq 1 a a = ((nsq a : ℝ) : ℂ) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ => (1 : ℝ) :=
    Matrix.diagonal_one.symm
  rw [h1, det_sesq_diagonal_self]
  simp only [one_mul]
  rfl

lemma det_nsq_nonneg (y : Fin d → ℂ) : 0 ≤ nsq y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma det_nsq_pos {y : Fin d → ℂ} (hy : y ≠ 0) : 0 < nsq y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : 0 < ‖y i‖ := norm_pos_iff.2 hi
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos hi' 2⟩

lemma det_cx_mulVec_ofReal (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (i : Fin d) :
    (cx M *ᵥ fun j => (u j : ℂ)) i = (((M *ᵥ u) i : ℝ) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, cx_apply, Complex.ofReal_sum, Complex.ofReal_mul]

lemma det_ofReal_ne_zero {u : Fin d → ℝ} (hu : u ≠ 0) : (fun i => (u i : ℂ)) ≠ 0 := by
  intro h0
  apply hu
  funext i
  have h1 : (u i : ℂ) = 0 := congrFun h0 i
  exact Complex.ofReal_eq_zero.1 h1

/-! Orthogonal diagonalisation, as plain real matrix identities. -/

lemma det_diagonalize {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHermitian) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      W = P * Matrix.diagonal hW.eigenvalues * Pᵀ := by
  have hs : star (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  refine ⟨(hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ), ?_, ?_, ?_⟩
  · rw [← hs]
    exact Unitary.coe_star_mul_self hW.eigenvectorUnitary
  · rw [← hs]
    exact Unitary.coe_mul_star_self hW.eigenvectorUnitary
  · have h := hW.spectral_theorem
    have hid : (RCLike.ofReal ∘ hW.eigenvalues : Fin d → ℝ) = hW.eigenvalues := by
      funext i
      simp
    calc W = Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues)) := h
      _ = (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
          star (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) :=
        Unitary.conjStarAlgAut_apply _ _
      _ = _ := by rw [hs, hid]

/-- Coordinates of `y` in the orthonormal basis given by the columns of `P`. -/
def detCo (P : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℂ) : Fin d → ℂ := cx Pᵀ *ᵥ y

lemma det_sesq_conj (P M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℂ) :
    sesq (P * M * Pᵀ) x y = sesq M (detCo P x) (detCo P y) := by
  have hP : (cx Pᵀ)ᴴ = cx P := by
    ext i j
    rw [Matrix.conjTranspose_apply, cx_apply, cx_apply, Matrix.transpose_apply]
    exact Complex.conj_ofReal _
  unfold sesq detCo
  rw [Matrix.star_mulVec, hP, ← Matrix.dotProduct_mulVec]
  simp only [det_cx_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma det_nsq_co {P : Matrix (Fin d) (Fin d) ℝ} (hP : P * Pᵀ = 1) (y : Fin d → ℂ) :
    nsq (detCo P y) = nsq y := by
  have h1 := det_sesq_conj P 1 y y
  rw [Matrix.mul_one, hP, det_sesq_one_self, det_sesq_one_self] at h1
  exact (Complex.ofReal_injective h1).symm

lemma det_co_back {P : Matrix (Fin d) (Fin d) ℝ} (hP : Pᵀ * P = 1) (a : Fin d → ℂ) :
    detCo P (cx P *ᵥ a) = a := by
  unfold detCo
  rw [Matrix.mulVec_mulVec, ← det_cx_mul, hP, det_cx_one, Matrix.one_mulVec]

lemma det_transpose_eq {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) : Wᵀ = W := by
  have h1 : Wᴴ = W := hW.isHermitian
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1

/-- For positive definite `W`, `y* W y` is a positive real number. -/
lemma det_posDef_sesq {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) {y : Fin d → ℂ}
    (hy : y ≠ 0) : ∃ t : ℝ, 0 < t ∧ sesq W y y = (t : ℂ) := by
  obtain ⟨P, -, hP, hWP⟩ := det_diagonalize hW.isHermitian
  refine ⟨∑ i, hW.isHermitian.eigenvalues i * ‖detCo P y i‖ ^ 2, ?_, ?_⟩
  · have hne : detCo P y ≠ 0 := by
      intro h0
      have h1 := det_nsq_co hP y
      have h2 := det_nsq_pos hy
      rw [← h1, h0] at h2
      simp [nsq] at h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : 0 < ‖detCo P y i‖ := norm_pos_iff.2 hi
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hW.eigenvalues_pos j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hW.eigenvalues_pos i) (pow_pos hi' 2)⟩
  · have h1 := det_sesq_conj P (Matrix.diagonal hW.isHermitian.eigenvalues) y y
    rw [← hWP, det_sesq_diagonal_self] at h1
    exact h1

/-- Check of the two descriptions of `Q`; needs `W` symmetric. -/
lemma Qmat_eq (W : Matrix (Fin d) (Fin d) ℝ) (hW : Wᵀ = W) (l : ℝ) :
    Qmat W l = l • (Matrix.diagonal (fun i => W i i) + (2 : ℝ) • skewK W) := by
  ext i j
  have hs : W j i = W i j := congrFun (congrFun hW i) j
  have hL : Qmat W l i j = l * (2 * low W i j - W i j) := rfl
  have hR : (l • (Matrix.diagonal (fun i => W i i) + (2 : ℝ) • skewK W)) i j =
      l * (Matrix.diagonal (fun i => W i i) i j +
        2 * ((2 : ℝ)⁻¹ * (low W i j - low W j i))) := rfl
  rw [hL, hR, det_low_apply, det_low_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_neg (not_le.2 hij), if_pos hij.le, Matrix.diagonal_apply_ne _ hij.ne, hs]
    ring
  · subst hij
    rw [if_pos le_rfl, Matrix.diagonal_apply_eq]
    ring
  · rw [if_pos hij.le, if_neg (not_le.2 hij), Matrix.diagonal_apply_ne _ hij.ne']
    ring

lemma det_skewK_transpose (W : Matrix (Fin d) (Fin d) ℝ) :
    (skewK W)ᵀ = (-1 : ℝ) • skewK W := by
  ext i j
  have h1 : (skewK W)ᵀ i j = (2 : ℝ)⁻¹ * (low W j i - low W i j) := rfl
  have h2 : ((-1 : ℝ) • skewK W) i j = -1 * ((2 : ℝ)⁻¹ * (low W i j - low W j i)) := rfl
  rw [h1, h2]
  ring

/-- `y* K y` is purely imaginary. -/
lemma det_skewK_re (W : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℂ) :
    (sesq (skewK W) y y).re = 0 := by
  have h1 := det_sesq_star (skewK W) y y
  rw [det_skewK_transpose, det_sesq_smul_mat] at h1
  have h2 := congrArg Complex.re h1
  have h3 : (star (sesq (skewK W) y y)).re = (sesq (skewK W) y y).re := Complex.conj_re _
  have h4 : (((-1 : ℝ) : ℂ) * sesq (skewK W) y y).re = -(sesq (skewK W) y y).re := by
    rw [Complex.re_ofReal_mul]
    ring
  rw [h3, h4] at h2
  linarith

/-- Real and imaginary parts of `y* Q y`. -/
lemma det_Q_self (W : Matrix (Fin d) (Fin d) ℝ) (hW : Wᵀ = W) (l : ℝ) (y : Fin d → ℂ) :
    (sesq (Qmat W l) y y).re = l * ∑ i, W i i * ‖y i‖ ^ 2 ∧
      (sesq (Qmat W l) y y).im = 2 * l * (sesq (skewK W) y y).im := by
  have h1 : sesq (Qmat W l) y y = (l : ℂ) * (((∑ i, W i i * ‖y i‖ ^ 2 : ℝ) : ℂ) +
      ((2 : ℝ) : ℂ) * sesq (skewK W) y y) := by
    rw [Qmat_eq W hW l, det_sesq_smul_mat, det_sesq_add_mat, det_sesq_smul_mat,
      det_sesq_diagonal_self]
  have hK := det_skewK_re W y
  constructor
  · rw [h1, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, hK]
    ring
  · rw [h1, Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im]
    ring

/-- Data common to the draft and to proof.md. `l` is the smallest eigenvalue `l_1`, `gap` says
`l_1/l_2 ≤ 1 - δ`, `ρ` bounds `max |D_ii - 1|`, `m` is a lower bound for `min D_ii`, `w` bounds
`‖W‖`, `k` bounds `‖K‖`, `η` bounds `‖E‖`. All norm bounds are inequalities on vectors. -/
structure CritData (W : Matrix (Fin d) (Fin d) ℝ) (l δ ρ η k w m : ℝ) : Prop where
  posDef : W.PosDef
  δ_pos : 0 < δ
  δ_lt : δ < 1
  ρ_nonneg : 0 ≤ ρ
  η_nonneg : 0 ≤ η
  k_nonneg : 0 ≤ k
  m_pos : 0 < m
  m_le_w : m ≤ w
  gap : ∃ i₀, posDef.isHermitian.eigenvalues i₀ = l ∧
    ∀ i, i ≠ i₀ → l ≤ (1 - δ) * posDef.isHermitian.eigenvalues i
  diag_near : ∀ i, |W i i - 1| ≤ ρ
  diag_low : ∀ i, m ≤ W i i
  normW : ∀ y, (sesq W y y).re ≤ w * nsq y
  normK : ∀ y, ‖sesq (skewK W) y y‖ ≤ k * nsq y
  normE : ∀ x y, 2 * l * ‖sesq (skewK W) x y‖ ≤
    η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re

variable {W : Matrix (Fin d) (Fin d) ℝ} {l δ ρ η k w m : ℝ}

lemma CritData.l_pos (h : CritData W l δ ρ η k w m) : 0 < l := by
  obtain ⟨i₀, hi, -⟩ := h.gap
  rw [← hi]
  exact h.posDef.eigenvalues_pos i₀

lemma CritData.low_eig (h : CritData W l δ ρ η k w m) (i : Fin d) :
    l ≤ h.posDef.isHermitian.eigenvalues i := by
  obtain ⟨i₀, hi, hg⟩ := h.gap
  by_cases hii : i = i₀
  · rw [hii, hi]
  · have h1 := hg i hii
    have h2 := mul_pos h.δ_pos (h.posDef.eigenvalues_pos i)
    linarith

/-! Trace formula and Cauchy-Schwarz for `normE`. -/

/-- `x* K y` against `Σ K_ij² / (e_i e_j)`, with `E_i e_i = 1`. -/
lemma det_cauchy (K : Matrix (Fin d) (Fin d) ℝ) (e E : Fin d → ℝ) (he : ∀ i, 0 < e i)
    (hE : ∀ i, 0 < E i) (hEe : ∀ i, E i * e i = 1) (a b : Fin d → ℂ) :
    ‖sesq K a b‖ ^ 2 ≤ (∑ i, ∑ j, E i * K i j * E j * K i j) *
      ((∑ i, e i * ‖a i‖ ^ 2) * ∑ j, e j * ‖b j‖ ^ 2) := by
  have hn : ‖sesq K a b‖ ≤ ∑ p : Fin d × Fin d, ‖a p.1‖ * (|K p.1 p.2| * ‖b p.2‖) := by
    rw [det_sesq_eq, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h1 : ‖star (a i) * ((K i j : ℂ) * b j)‖ = ‖a i‖ * (|K i j| * ‖b j‖) := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq h1
  have hcs : (∑ p : Fin d × Fin d, ‖a p.1‖ * (|K p.1 p.2| * ‖b p.2‖)) ^ 2 ≤
      (∑ p : Fin d × Fin d, E p.1 * K p.1 p.2 * E p.2 * K p.1 p.2) *
        ∑ p : Fin d × Fin d, (e p.1 * ‖a p.1‖ ^ 2) * (e p.2 * ‖b p.2‖ ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
    · intro p _
      have h1 : E p.1 * K p.1 p.2 * E p.2 * K p.1 p.2 =
          E p.1 * E p.2 * K p.1 p.2 ^ 2 := by ring
      rw [h1]
      exact mul_nonneg (mul_pos (hE _) (hE _)).le (sq_nonneg _)
    · intro p _
      exact mul_nonneg (mul_nonneg (he _).le (sq_nonneg _))
        (mul_nonneg (he _).le (sq_nonneg _))
    · intro p _
      apply le_of_eq
      have h1 := hEe p.1
      have h2 := hEe p.2
      have h3 : |K p.1 p.2| ^ 2 = K p.1 p.2 ^ 2 := sq_abs _
      calc (‖a p.1‖ * (|K p.1 p.2| * ‖b p.2‖)) ^ 2
          = |K p.1 p.2| ^ 2 * (‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2) := by ring
        _ = K p.1 p.2 ^ 2 * (‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2) := by rw [h3]
        _ = (E p.1 * e p.1) * (E p.2 * e p.2) *
              (K p.1 p.2 ^ 2 * (‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2)) := by
            rw [h1, h2, one_mul, one_mul]
        _ = _ := by ring
  have hprod : ∑ p : Fin d × Fin d, (e p.1 * ‖a p.1‖ ^ 2) * (e p.2 * ‖b p.2‖ ^ 2) =
      (∑ i, e i * ‖a i‖ ^ 2) * ∑ j, e j * ‖b j‖ ^ 2 := by
    rw [Finset.sum_mul_sum]
    exact Fintype.sum_prod_type _
  have hT : ∑ p : Fin d × Fin d, E p.1 * K p.1 p.2 * E p.2 * K p.1 p.2 =
      ∑ i, ∑ j, E i * K i j * E j * K i j := Fintype.sum_prod_type _
  rw [hprod, hT] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

/-- `tr(W⁻¹ K W⁻¹ Kᵀ)` in the eigenbasis of `W`. -/
lemma det_trace_eq (P K : Matrix (Fin d) (Fin d) ℝ) (E : Fin d → ℝ) :
    ((P * Matrix.diagonal E * Pᵀ) * K * (P * Matrix.diagonal E * Pᵀ) * Kᵀ).trace =
      ∑ i, ∑ j, E i * (Pᵀ * K * P) i j * E j * (Pᵀ * K * P) i j := by
  have h1 : (P * Matrix.diagonal E * Pᵀ) * K * (P * Matrix.diagonal E * Pᵀ) * Kᵀ =
      P * (Matrix.diagonal E * Pᵀ * K * P * Matrix.diagonal E * Pᵀ * Kᵀ) := by
    simp only [Matrix.mul_assoc]
  have h2 : (Matrix.diagonal E * Pᵀ * K * P * Matrix.diagonal E * Pᵀ * Kᵀ) * P =
      (Matrix.diagonal E * (Pᵀ * K * P) * Matrix.diagonal E) * (Pᵀ * K * P)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]

lemma det_inv_eq {P W : Matrix (Fin d) (Fin d) ℝ} {e E : Fin d → ℝ} (hP : Pᵀ * P = 1)
    (hP' : P * Pᵀ = 1) (hW : W = P * Matrix.diagonal e * Pᵀ) (hEe : ∀ i, E i * e i = 1) :
    W⁻¹ = P * Matrix.diagonal E * Pᵀ := by
  apply Matrix.inv_eq_right_inv
  have hdd : Matrix.diagonal e * Matrix.diagonal E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [mul_comm]
    exact hEe i
  calc W * (P * Matrix.diagonal E * Pᵀ)
      = P * Matrix.diagonal e * (Pᵀ * P) * Matrix.diagonal E * Pᵀ := by
        rw [hW]
        simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal e * Matrix.diagonal E) * Pᵀ := by
        rw [hP, Matrix.mul_one, Matrix.mul_assoc P]
    _ = 1 := by rw [hdd, Matrix.mul_one, hP']

/-- How the probability half can supply `normE`: `‖E‖_F^2 = 4 l^2 tr(W⁻¹ K W⁻¹ Kᵀ)`. -/
lemma normE_of_trace (hW : W.PosDef) (hl : 0 < l) (hη : 0 ≤ η)
    (h : 4 * l ^ 2 * (W⁻¹ * skewK W * W⁻¹ * (skewK W)ᵀ).trace ≤ η ^ 2) (x y : Fin d → ℂ) :
    2 * l * ‖sesq (skewK W) x y‖ ≤
      η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re := by
  obtain ⟨P, hP, hP', hWP⟩ := det_diagonalize hW.isHermitian
  set e := hW.isHermitian.eigenvalues with he_def
  have he : ∀ i, 0 < e i := fun i => hW.eigenvalues_pos i
  have hEe : ∀ i, (e i)⁻¹ * e i = 1 := fun i => inv_mul_cancel₀ (he i).ne'
  have hinv : W⁻¹ = P * Matrix.diagonal (fun i => (e i)⁻¹) * Pᵀ :=
    det_inv_eq hP hP' hWP hEe
  set K' := Pᵀ * skewK W * P with hK'_def
  have hKback : skewK W = P * K' * Pᵀ := by
    calc skewK W = (P * Pᵀ) * skewK W * (P * Pᵀ) := by
          rw [hP', Matrix.one_mul, Matrix.mul_one]
      _ = P * K' * Pᵀ := by
          rw [hK'_def]
          simp only [Matrix.mul_assoc]
  have hSx : (sesq W x x).re = ∑ i, e i * ‖detCo P x i‖ ^ 2 := by
    have h1 := det_sesq_conj P (Matrix.diagonal e) x x
    rw [← hWP, det_sesq_diagonal_self] at h1
    rw [h1, Complex.ofReal_re]
  have hSy : (sesq W y y).re = ∑ i, e i * ‖detCo P y i‖ ^ 2 := by
    have h1 := det_sesq_conj P (Matrix.diagonal e) y y
    rw [← hWP, det_sesq_diagonal_self] at h1
    rw [h1, Complex.ofReal_re]
  have hs : sesq (skewK W) x y = sesq K' (detCo P x) (detCo P y) := by
    have h1 := det_sesq_conj P K' x y
    rwa [← hKback] at h1
  rw [hinv, det_trace_eq, ← hK'_def] at h
  have hcs := det_cauchy K' e (fun i => (e i)⁻¹) he (fun i => inv_pos.2 (he i)) hEe
    (detCo P x) (detCo P y)
  rw [← hs, ← hSx, ← hSy] at hcs
  have hx0 : 0 ≤ (sesq W x x).re := by
    rw [hSx]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (he i).le (sq_nonneg _)
  have hy0 : 0 ≤ (sesq W y y).re := by
    rw [hSy]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (he i).le (sq_nonneg _)
  have hL : 0 ≤ 2 * l * ‖sesq (skewK W) x y‖ :=
    mul_nonneg (mul_nonneg zero_le_two hl.le) (norm_nonneg _)
  have hR : 0 ≤ η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re :=
    mul_nonneg (mul_nonneg hη (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine (pow_le_pow_iff_left₀ hL hR two_ne_zero).1 ?_
  have h4 : (0 : ℝ) ≤ 4 * l ^ 2 := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left hcs h4
  have hstep2 := mul_le_mul_of_nonneg_right h (mul_nonneg hx0 hy0)
  calc (2 * l * ‖sesq (skewK W) x y‖) ^ 2
      = 4 * l ^ 2 * ‖sesq (skewK W) x y‖ ^ 2 := by ring
    _ ≤ _ := hstep1
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ η ^ 2 * ((sesq W x x).re * (sesq W y y).re) := hstep2
    _ = η ^ 2 * (Real.sqrt (sesq W x x).re ^ 2 * Real.sqrt (sesq W y y).re ^ 2) := by
        rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    _ = (η * Real.sqrt (sesq W x x).re * Real.sqrt (sesq W y y).re) ^ 2 := by ring

/-! ### D.1 Sign of a determinant along a segment -/

lemma det_mul_det_pos (M F : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin d → ℝ, y ≠ 0 → (M + t • F) *ᵥ y ≠ 0) :
    0 < M.det * (M + F).det := by
  let f : ℝ → ℝ := fun t => (M + t • F).det
  have hf : Continuous f :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact h t ht y hy hy0
  have h0 : f 0 = M.det := by simp [f]
  have h1 : f 1 = (M + F).det := by simp [f]
  rw [← h0, ← h1]
  by_contra hcon
  have hcon' : f 0 * f 1 ≤ 0 := not_lt.1 hcon
  have hz : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [Set.mem_uIcc]
    rcases le_total (f 0) 0 with ha | ha
    · rcases le_total (f 1) 0 with hb | hb
      · -- both nonpositive and product nonpositive: one vanishes
        have h01 : f 0 * f 1 = 0 := le_antisymm hcon' (mul_nonneg_of_nonpos_of_nonpos ha hb)
        rcases mul_eq_zero.1 h01 with e | e
        · exact absurd e (hne 0 (by simp))
        · exact absurd e (hne 1 (by simp))
      · exact Or.inl ⟨ha, hb⟩
    · rcases le_total (f 1) 0 with hb | hb
      · exact Or.inr ⟨hb, ha⟩
      · have h01 : f 0 * f 1 = 0 := le_antisymm hcon' (mul_nonneg ha hb)
        rcases mul_eq_zero.1 h01 with e | e
        · exact absurd e (hne 0 (by simp))
        · exact absurd e (hne 1 (by simp))
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hf.continuousOn hz
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact hne t ht hft

/-! Spectral coordinates for `CritData`. -/

/-- Everything about the spectrum of `W` that the criterion uses, in coordinates. -/
lemma det_critCoords (h : CritData W l δ ρ η k w m) :
    ∃ (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₀ : Fin d),
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ W = P * Matrix.diagonal e * Pᵀ ∧ (∀ i, 0 < e i) ∧
      (∀ i, l ≤ e i) ∧ e i₀ = l ∧ ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i := by
  obtain ⟨P, hP, hP', hWP⟩ := det_diagonalize h.posDef.isHermitian
  obtain ⟨i₀, hi, hg⟩ := h.gap
  exact ⟨P, h.posDef.isHermitian.eigenvalues, i₀, hP, hP', hWP,
    fun i => h.posDef.eigenvalues_pos i, h.low_eig, hi, hg⟩

lemma det_sesq_W {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ}
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (y : Fin d → ℂ) :
    sesq W y y = ((∑ i, e i * ‖detCo P y i‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := det_sesq_conj P (Matrix.diagonal e) y y
  rw [← hWP, det_sesq_diagonal_self] at h1
  exact h1

lemma det_l_nsq_le (h : CritData W l δ ρ η k w m) (y : Fin d → ℂ) :
    l * nsq y ≤ (sesq W y y).re := by
  obtain ⟨P, e, i₀, -, hP', hWP, -, hle, -, -⟩ := det_critCoords h
  rw [det_sesq_W hWP, Complex.ofReal_re, ← det_nsq_co hP' y]
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

/-- Diagonal perturbation, Schwarz in the form `2ab ≤ a² + b²`. -/
lemma det_diagonal_bound (g : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ i, |g i| ≤ r)
    (x y : Fin d → ℂ) :
    ‖sesq (Matrix.diagonal g) x y‖ ≤ r * ((nsq x + nsq y) / 2) := by
  have hsum : r * ((nsq x + nsq y) / 2) = ∑ i, r * ((‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    rfl
  rw [det_sesq_diagonal, hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖x i‖ * ‖y i‖ ≤ (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2 := by
    linarith [two_mul_le_add_sq ‖x i‖ ‖y i‖]
  exact mul_le_mul (hg i) h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hr

/-- `l - Q = l (1 - D) - 2 l K`. -/
lemma det_perturbation (hW : Wᵀ = W) :
    l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l =
      l • Matrix.diagonal (fun i => 1 - W i i) - (2 * l) • skewK W := by
  have h1 : Matrix.diagonal (fun i => 1 - W i i) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal fun i => W i i := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [Qmat_eq W hW, h1, smul_sub, smul_add, smul_smul, mul_comm l 2]
  abel

/-- The form bound `‖x* (l - Q) y‖ ≤ (ρ + η) S`, when `x` and `y` have the same two norms. -/
lemma det_perturbation_bound (h : CritData W l δ ρ η k w m) (x y : Fin d → ℂ) (S : ℝ)
    (hS : 0 ≤ S) (hx : (sesq W x x).re = S) (hy : (sesq W y y).re = S) :
    ‖sesq (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l) x y‖ ≤ (ρ + η) * S := by
  have hl := h.l_pos
  rw [det_perturbation (det_transpose_eq h.posDef), det_sesq_sub_mat, det_sesq_smul_mat,
    det_sesq_smul_mat]
  have hg : ∀ i, |1 - W i i| ≤ ρ := fun i => by
    rw [abs_sub_comm]
    exact h.diag_near i
  have h1 := det_diagonal_bound (fun i => 1 - W i i) ρ h.ρ_nonneg hg x y
  have hx1 := det_l_nsq_le h x
  have hy1 := det_l_nsq_le h y
  rw [hx] at hx1
  rw [hy] at hy1
  have h2 : ‖(l : ℂ) * sesq (Matrix.diagonal fun i => 1 - W i i) x y‖ ≤ ρ * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    calc l * ‖sesq (Matrix.diagonal fun i => 1 - W i i) x y‖
        ≤ l * (ρ * ((nsq x + nsq y) / 2)) := mul_le_mul_of_nonneg_left h1 hl.le
      _ = ρ * ((l * nsq x + l * nsq y) / 2) := by ring
      _ ≤ ρ * S := mul_le_mul_of_nonneg_left (by linarith) h.ρ_nonneg
  have h3 : ‖((2 * l : ℝ) : ℂ) * sesq (skewK W) x y‖ ≤ η * S := by
    have h4 := h.normE x y
    rw [hx, hy, mul_assoc η, Real.mul_self_sqrt hS] at h4
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * l)]
    exact h4
  calc _ ≤ ‖(l : ℂ) * sesq (Matrix.diagonal fun i => 1 - W i i) x y‖ +
        ‖((2 * l : ℝ) : ℂ) * sesq (skewK W) x y‖ := norm_sub_le _ _
    _ ≤ (ρ + η) * S := by linarith

/-- `x W - l` in the eigenbasis. -/
lemma det_shift_eq {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (x : ℝ) :
    x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ) =
      P * Matrix.diagonal (fun i => x * e i - l) * Pᵀ := by
  have h1 : Matrix.diagonal (fun i => x * e i - l) =
      x • Matrix.diagonal e - l • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij, mul_zero, mul_zero, sub_zero]
  rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hP', ← hWP]

lemma det_shift_det {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (x : ℝ) :
    (x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)).det = ∏ i, (x * e i - l) := by
  have h1 : P.det * P.det = 1 := by
    have h2 := congrArg Matrix.det hP'
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  rw [det_shift_eq hP' hWP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  linear_combination (∏ i, (x * e i - l)) * h1

/-- No matrix on the segment from `x W - l` to `x W - Q` is singular. The signs `ε` turn the
diagonal form `Σ (x e_i - l)|a_i|²` into one bounded below by `(δ/4) Σ e_i |a_i|²`. -/
lemma det_segment (h : CritData W l δ ρ η k w m) (hs : ρ + η < δ / 4)
    {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (x : ℝ) (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hx : ∀ i, δ / 4 * e i ≤ ε i * (x * e i - l)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin d → ℝ, y ≠ 0 →
      ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) *ᵥ y ≠ 0 := by
  intro t ht y hy hz
  let yc : Fin d → ℂ := fun i => (y i : ℂ)
  have hyc : yc ≠ 0 := det_ofReal_ne_zero hy
  let a : Fin d → ℂ := detCo P yc
  let y' : Fin d → ℂ := cx P *ᵥ fun i => (ε i : ℂ) * a i
  have hy' : detCo P y' = fun i => (ε i : ℂ) * a i := det_co_back hP _
  let S : ℝ := ∑ i, e i * ‖a i‖ ^ 2
  have hSy : (sesq W yc yc).re = S := by
    have h1 := congrArg Complex.re (det_sesq_W hWP yc)
    rw [Complex.ofReal_re] at h1
    exact h1
  have hSy' : (sesq W y' y').re = S := by
    rw [det_sesq_W hWP, Complex.ofReal_re, hy']
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ‖(ε i : ℂ) * a i‖ ^ 2 = ‖a i‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hε i, one_mul]
    exact congrArg (e i * ·) h1
  have hSpos : 0 < S := by
    obtain ⟨r, hr, hr'⟩ := det_posDef_sesq h.posDef hyc
    rw [hr', Complex.ofReal_re] at hSy
    rw [← hSy]
    exact hr
  have hM : sesq (x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) y' yc =
      ((∑ i, ε i * (x * e i - l) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_shift_eq hP' hWP, det_sesq_conj, det_sesq_diagonal, hy', Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star ((ε i : ℂ) * a i) * a i = (ε i : ℂ) * ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : star (ε i : ℂ) = (ε i : ℂ) := Complex.conj_ofReal _
      rw [star_mul', h2, mul_assoc, det_star_mul]
    have h3 : ((x * e i - l : ℝ) : ℂ) * (star ((ε i : ℂ) * a i) * a i) =
        ((ε i * (x * e i - l) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_mul (ε i * (x * e i - l)), Complex.ofReal_mul (ε i)]
      ring
    exact h3
  have hzc : cx ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) *ᵥ yc = 0 := by
    funext i
    have h1 := det_cx_mulVec_ofReal ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) y i
    rw [hz, Pi.zero_apply, Complex.ofReal_zero] at h1
    exact h1
  have h0 : sesq ((x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      t • (l • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l)) y' yc = 0 := by
    unfold sesq
    rw [hzc, dotProduct_zero]
  rw [det_sesq_add_mat, det_sesq_smul_mat] at h0
  have hF := det_perturbation_bound h y' yc S hSpos.le hSy' hSy
  have hnorm : ‖sesq (x • W - l • (1 : Matrix (Fin d) (Fin d) ℝ)) y' yc‖ ≤ (ρ + η) * S := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hF
  rw [hM, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hlow : δ / 4 * S ≤ ∑ i, ε i * (x * e i - l) * ‖a i‖ ^ 2 := by
    change δ / 4 * ∑ i, e i * ‖a i‖ ^ 2 ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)
  have h5 := mul_lt_mul_of_pos_right hs hSpos
  linarith [le_abs_self (∑ i, ε i * (x * e i - l) * ‖a i‖ ^ 2)]

/-- Draft A.1: a real eigenvalue near 1.
Sketch: apply `det_mul_det_pos` to `M = x W - l`, `F = l - Q` at `x = 1 ± δ/4`. If
`(xW - l) y = t (Q - l) y`, pair with `y'`, the vector `y` with the eigen-coordinate `i₀` negated
if `x < 1`. The left side is `Σ |x l_i - l| c_i^2 ≥ (δ/4) y·Wy`, the right at most
`(ρ + η) y·Wy`. `det (xW - l) = ∏ (x l_i - l)` is positive at `1 + δ/4`, negative at `1 - δ/4`.
Then the intermediate value theorem in `x`. -/
theorem exists_real_root (h : CritData W l δ ρ η k w m) (hs : ρ + η < δ / 4) :
    ∃ z₁ : ℝ, |z₁ - 1| < δ / 4 ∧ ∃ u : Fin d → ℝ, u ≠ 0 ∧ (z₁ • W - Qmat W l) *ᵥ u = 0 := by
  obtain ⟨P, e, i₀, hP, hP', hWP, he, hle, hi, hg⟩ := det_critCoords h
  have hl := h.l_pos
  have hδ := h.δ_pos
  -- the right end `1 + δ/4`
  have hup : 0 < ((1 + δ / 4) • W - Qmat W l).det := by
    have hfac : ∀ i, δ / 4 * e i ≤ (1 + δ / 4) * e i - l := fun i => by
      linarith [hle i]
    have hseg := det_segment h hs hP hP' hWP (1 + δ / 4) (fun _ => 1) (fun _ => one_pow 2)
      (fun i => by
        rw [one_mul]
        exact hfac i)
    have hprod := det_mul_det_pos _ _ hseg
    rw [sub_add_sub_cancel, det_shift_det hP' hWP] at hprod
    have hpos : 0 < ∏ i, ((1 + δ / 4) * e i - l) := Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (mul_pos (by linarith) (he i)) (hfac i)
    exact (mul_pos_iff_of_pos_left hpos).1 hprod
  -- the left end `1 - δ/4`
  have hdown : ((1 - δ / 4) • W - Qmat W l).det < 0 := by
    have hfac : ∀ i, i ≠ i₀ → δ / 4 * e i ≤ (1 - δ / 4) * e i - l := fun i hii => by
      have h1 := hg i hii
      have h2 := mul_pos hδ (he i)
      linarith
    have hfac0 : (1 - δ / 4) * e i₀ - l = -(δ / 4 * e i₀) := by
      rw [hi]
      ring
    have hseg := det_segment h hs hP hP' hWP (1 - δ / 4) (fun i => if i = i₀ then -1 else 1)
      (fun i => by
        by_cases hii : i = i₀
        · simp [hii]
        · simp [hii])
      (fun i => by
        by_cases hii : i = i₀
        · rw [hii, if_pos rfl, hfac0]
          linarith
        · rw [if_neg hii, one_mul]
          exact hfac i hii)
    have hprod := det_mul_det_pos _ _ hseg
    rw [sub_add_sub_cancel, det_shift_det hP' hWP] at hprod
    have hneg : ∏ i, ((1 - δ / 4) * e i - l) < 0 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (1 - δ / 4) * e i - l)
        (Finset.mem_univ i₀)]
      refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun i hiE => ?_)
      · change (1 - δ / 4) * e i₀ - l < 0
        rw [hfac0]
        linarith [mul_pos (by linarith : 0 < δ / 4) (he i₀)]
      · exact lt_of_lt_of_le (mul_pos (by linarith) (he i))
          (hfac i (Finset.ne_of_mem_erase hiE))
    by_contra hcon
    have h1 := mul_nonpos_of_nonpos_of_nonneg hneg.le (not_lt.1 hcon)
    linarith
  have hcont : Continuous fun x : ℝ => (x • W - Qmat W l).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => (x • W - Qmat W l).det) (1 - δ / 4))
      ((fun x : ℝ => (x • W - Qmat W l).det) (1 + δ / 4)) := ⟨hdown, hup⟩
  obtain ⟨z₁, hz, hz0⟩ := intermediate_value_Ioo (by linarith : 1 - δ / 4 ≤ 1 + δ / 4)
    hcont.continuousOn hmem
  have hz0' : (z₁ • W - Qmat W l).det = 0 := hz0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz0'
  refine ⟨z₁, abs_lt.2 ⟨?_, ?_⟩, u, hu, hu0⟩
  · linarith [hz.1]
  · linarith [hz.2]

/-! ### D.2 Every different eigenvalue -/

/-- Bessel's inequality at one coordinate, for two orthonormal vectors in the weighted space.
Proof: `c = conj(a_k) a + conj(b_k) b` has weighted norm `T = |a_k|² + |b_k|²`, and its `k`-th
coordinate is `T`, so `e_k T² ≤ T`. -/
lemma det_bessel (e : Fin d → ℝ) (he : ∀ i, 0 ≤ e i) (a b : Fin d → ℂ)
    (h1 : ∑ i, e i * ‖a i‖ ^ 2 = 1) (h2 : ∑ i, e i * ‖b i‖ ^ 2 = 1)
    (h12 : ∑ i, (e i : ℂ) * (star (a i) * b i) = 0) (j : Fin d) :
    e j * (‖a j‖ ^ 2 + ‖b j‖ ^ 2) ≤ 1 := by
  let c : Fin d → ℂ := fun i => star (a j) * a i + star (b j) * b i
  have hpt : ∀ i, e i * ‖c i‖ ^ 2 =
      ‖a j‖ ^ 2 * (e i * ‖a i‖ ^ 2) + ‖b j‖ ^ 2 * (e i * ‖b i‖ ^ 2) +
        2 * ((a j * star (b j)) * ((e i : ℂ) * (star (a i) * b i))).re := by
    intro i
    change e i * ‖star (a j) * a i + star (b j) * b i‖ ^ 2 = _
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have s1 : ∑ i, ‖a j‖ ^ 2 * (e i * ‖a i‖ ^ 2) = ‖a j‖ ^ 2 := by
    rw [← Finset.mul_sum, h1, mul_one]
  have s2 : ∑ i, ‖b j‖ ^ 2 * (e i * ‖b i‖ ^ 2) = ‖b j‖ ^ 2 := by
    rw [← Finset.mul_sum, h2, mul_one]
  have s3 : ∑ i, 2 * ((a j * star (b j)) * ((e i : ℂ) * (star (a i) * b i))).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, h12, mul_zero, Complex.zero_re,
      mul_zero]
  have hsum : ∑ i, e i * ‖c i‖ ^ 2 = ‖a j‖ ^ 2 + ‖b j‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      s1, s2, s3, add_zero]
  have hcj : ‖c j‖ ^ 2 = (‖a j‖ ^ 2 + ‖b j‖ ^ 2) ^ 2 := by
    have h3 : c j = ((‖a j‖ ^ 2 + ‖b j‖ ^ 2 : ℝ) : ℂ) := by
      change star (a j) * a j + star (b j) * b j = _
      rw [det_star_mul, det_star_mul, ← Complex.ofReal_add]
    rw [h3, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsingle : e j * ‖c j‖ ^ 2 ≤ ∑ i, e i * ‖c i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => e i * ‖c i‖ ^ 2)
      (fun i _ => mul_nonneg (he i) (sq_nonneg _)) (Finset.mem_univ j)
  rw [hcj, hsum] at hsingle
  have hT : 0 ≤ ‖a j‖ ^ 2 + ‖b j‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  generalize ‖a j‖ ^ 2 + ‖b j‖ ^ 2 = T at hsingle hT ⊢
  rcases hT.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact zero_le_one
  · by_contra hcon
    have h4 := mul_lt_mul_of_pos_right (not_le.1 hcon) hpos
    have h5 : e j * T * T = e j * T ^ 2 := by ring
    rw [one_mul, h5] at h4
    linarith

/-- The gap in summed form. -/
lemma det_gap_sum {e : Fin d → ℝ} {i₀ : Fin d} (hi : e i₀ = l)
    (hg : ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i) (a : Fin d → ℂ) :
    l * nsq a ≤ (1 - δ) * ∑ i, e i * ‖a i‖ ^ 2 + δ * (e i₀ * ‖a i₀‖ ^ 2) := by
  have h1 : ∑ i, (if i = i₀ then δ * (e i * ‖a i‖ ^ 2) else 0) =
      δ * (e i₀ * ‖a i₀‖ ^ 2) := by
    rw [Finset.sum_ite_eq' Finset.univ i₀ fun i => δ * (e i * ‖a i‖ ^ 2),
      if_pos (Finset.mem_univ i₀)]
  unfold nsq
  rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hii : i = i₀
  · rw [if_pos hii, hii, hi]
    apply le_of_eq
    ring
  · rw [if_neg hii, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg i hii) (sq_nonneg _)

/-- `Σ l_1/l_i (|a_i|^2 + |b_i|^2) ≤ 2 - δ`, in W-orthonormal form.
Sketch: coordinates `√l_i ⟨q_i, y⟩` are orthonormal; Bessel at the coordinate `i₀`. -/
lemma pair_bound (h : CritData W l δ ρ η k w m) (y₁ y₂ : Fin d → ℂ)
    (h1 : sesq W y₁ y₁ = 1) (h2 : sesq W y₂ y₂ = 1) (h12 : sesq W y₁ y₂ = 0) :
    l * (nsq y₁ + nsq y₂) ≤ 2 - δ := by
  obtain ⟨P, e, i₀, -, hP', hWP, he, -, hi, hg⟩ := det_critCoords h
  have e1 : ∑ i, e i * ‖detCo P y₁ i‖ ^ 2 = 1 := by
    rw [det_sesq_W hWP] at h1
    exact Complex.ofReal_injective (h1.trans Complex.ofReal_one.symm)
  have e2 : ∑ i, e i * ‖detCo P y₂ i‖ ^ 2 = 1 := by
    rw [det_sesq_W hWP] at h2
    exact Complex.ofReal_injective (h2.trans Complex.ofReal_one.symm)
  have e12 : ∑ i, (e i : ℂ) * (star (detCo P y₁ i) * detCo P y₂ i) = 0 := by
    have h3 := det_sesq_conj P (Matrix.diagonal e) y₁ y₂
    rw [← hWP, det_sesq_diagonal, h12] at h3
    exact h3.symm
  have hB := det_bessel e (fun i => (he i).le) _ _ e1 e2 e12 i₀
  have g1 := det_gap_sum hi hg (detCo P y₁)
  have g2 := det_gap_sum hi hg (detCo P y₂)
  rw [e1, det_nsq_co hP'] at g1
  rw [e2, det_nsq_co hP'] at g2
  have hB' := mul_le_mul_of_nonneg_left hB h.δ_pos.le
  linarith

/-- Smallest eigenvalue as a quadratic form bound. -/
lemma l_nsq_le (h : CritData W l δ ρ η k w m) (y : Fin d → ℂ) :
    l * nsq y ≤ (sesq W y y).re :=
  det_l_nsq_le h y

/-- Rescale to `x* W x = 1` by a real factor. -/
lemma det_normalise (hW : W.PosDef) {y : Fin d → ℂ} (hy : y ≠ 0) :
    ∃ s : ℝ, (s : ℂ) * (s : ℂ) * sesq W y y = 1 := by
  obtain ⟨t, ht, htt⟩ := det_posDef_sesq hW hy
  refine ⟨(Real.sqrt t)⁻¹, ?_⟩
  have h1 : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  rw [htt, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_one]

lemma det_sesq_scale (M : Matrix (Fin d) (Fin d) ℝ) (s r : ℝ) (x y : Fin d → ℂ) :
    sesq M ((s : ℂ) • x) ((r : ℂ) • y) = (s : ℂ) * (r : ℂ) * sesq M x y := by
  have h1 : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal _
  rw [det_sesq_smul_left, det_sesq_smul_right, h1, mul_assoc]

/-- A solution of `(z W - Q) y = 0`, tested against any `x`. -/
lemma det_eigen_test (Q : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) (y : Fin d → ℂ)
    (hy0 : (z • cx W - cx Q) *ᵥ y = 0) (x : Fin d → ℂ) : sesq Q x y = z * sesq W x y := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hy0
  unfold sesq
  rw [← hy0, dotProduct_smul, smul_eq_mul]

/-- Cast of a real solution to `ℂ`. -/
lemma det_eigen_cast (Q : Matrix (Fin d) (Fin d) ℝ) (z₁ : ℝ) (u : Fin d → ℝ)
    (hu0 : (z₁ • W - Q) *ᵥ u = 0) :
    ((z₁ : ℂ) • cx W - cx Q) *ᵥ (fun i => (u i : ℂ)) = 0 := by
  rw [← det_cx_smul, ← det_cx_sub]
  funext i
  rw [det_cx_mulVec_ofReal, hu0, Pi.zero_apply, Pi.zero_apply, Complex.ofReal_zero]

/-- For distinct eigenvalues of the pencil, remove from the second eigenvector its component along
the first. The Rayleigh value of what is left is still `z`. Only `z ≠ z₁` is used, so no
statement about algebraic multiplicity is needed. -/
lemma exists_orthogonal_rayleigh (hW : W.PosDef) (Q : Matrix (Fin d) (Fin d) ℝ) (z₁ : ℝ) (z : ℂ)
    (hne : z ≠ (z₁ : ℂ)) (u : Fin d → ℝ) (hu : u ≠ 0) (hu0 : (z₁ • W - Q) *ᵥ u = 0)
    (y : Fin d → ℂ) (hy : y ≠ 0) (hy0 : (z • cx W - cx Q) *ᵥ y = 0) :
    ∃ u' y' : Fin d → ℂ, sesq W u' u' = 1 ∧ sesq W y' y' = 1 ∧ sesq W u' y' = 0 ∧
      sesq Q u' u' = (z₁ : ℂ) ∧ sesq Q y' y' = z := by
  let v : Fin d → ℂ := fun i => (u i : ℂ)
  have hv : v ≠ 0 := det_ofReal_ne_zero hu
  have hQv : ∀ x, sesq Q x v = (z₁ : ℂ) * sesq W x v :=
    det_eigen_test Q (z₁ : ℂ) v (det_eigen_cast Q z₁ u hu0)
  have hQy : ∀ x, sesq Q x y = z * sesq W x y := det_eigen_test Q z y hy0
  obtain ⟨t, ht, htt⟩ := det_posDef_sesq hW hv
  have htC : sesq W v v ≠ 0 := by
    rw [htt]
    exact Complex.ofReal_ne_zero.2 ht.ne'
  let c : ℂ := sesq W v y / sesq W v v
  let q : Fin d → ℂ := y - c • v
  have hvq : sesq W v q = 0 := by
    change sesq W v (y - c • v) = 0
    rw [det_sesq_sub_right, det_sesq_smul_right]
    change sesq W v y - sesq W v y / sesq W v v * sesq W v v = 0
    rw [div_mul_cancel₀ _ htC, sub_self]
  have hqv : sesq W q v = 0 := by
    have h1 := det_sesq_star W v q
    rw [det_transpose_eq hW, hvq, star_zero] at h1
    exact h1.symm
  have hq : q ≠ 0 := by
    intro h0
    have hyv : y = c • v := sub_eq_zero.1 h0
    obtain ⟨r, hr, hrr⟩ := det_posDef_sesq hW hy
    have h1 : sesq Q y y = (z₁ : ℂ) * sesq W y y := by
      have h2 : sesq Q y (c • v) = (z₁ : ℂ) * sesq W y (c • v) := by
        rw [det_sesq_smul_right, det_sesq_smul_right, hQv]
        ring
      rwa [← hyv] at h2
    rw [hQy, hrr] at h1
    exact hne (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1)
  have hWqy : sesq W q q = sesq W q y := by
    change sesq W q (y - c • v) = _
    rw [det_sesq_sub_right, det_sesq_smul_right, hqv, mul_zero, sub_zero]
  have hQq : sesq Q q q = z * sesq W q q := by
    rw [hWqy]
    change sesq Q q (y - c • v) = _
    rw [det_sesq_sub_right, det_sesq_smul_right, hQv, hqv, hQy, mul_zero, mul_zero, sub_zero]
  obtain ⟨s, hs⟩ := det_normalise hW hv
  obtain ⟨r, hr⟩ := det_normalise hW hq
  refine ⟨(s : ℂ) • v, (r : ℂ) • q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_sesq_scale, hs]
  · rw [det_sesq_scale, hr]
  · rw [det_sesq_scale, hvq, mul_zero]
  · rw [det_sesq_scale, hQv]
    linear_combination (z₁ : ℂ) * hs
  · rw [det_sesq_scale, hQq]
    linear_combination z * hr

/-- The diagonal part of `y* Q y` between `m |y|²` and `(1 + ρ) |y|²`. -/
lemma det_diag_sum_bounds (h : CritData W l δ ρ η k w m) (y : Fin d → ℂ) :
    m * nsq y ≤ ∑ i, W i i * ‖y i‖ ^ 2 ∧ ∑ i, W i i * ‖y i‖ ^ 2 ≤ (1 + ρ) * nsq y := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h.diag_low i) (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [(abs_le.1 (h.diag_near i)).2]

/-- Arithmetic of `other_root_bounds`. `N, N₁` are the norms, `D, D₁` the diagonal parts,
`A` stands for `2 l ‖y* K y‖`. -/
lemma det_root_arith {N N₁ D D₁ A b : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hk : 0 ≤ k)
    (hm : 0 < m) (hw : 0 < w) (hN : 0 < N) (hD : m * N ≤ D) (hDu : D ≤ (1 + ρ) * N)
    (hD₁ : D₁ ≤ (1 + ρ) * N₁) (hp : l * (N₁ + N) ≤ 2 - δ) (hN1 : l * N ≤ 1)
    (hN₁1 : l * N₁ ≤ 1) (hwN : 1 ≤ w * N) (hb : |b| ≤ A) (hA0 : 0 ≤ A) (hAη : A ≤ η)
    (hAk : A ≤ 2 * l * (k * N)) :
    0 < l * D ∧ l * D + l * D₁ ≤ 2 - δ + 2 * ρ ∧ b ^ 2 ≤ (2 * k / m * η) * (l * D) ∧
      l ^ 2 ≤ (l * w / m) * (l * D) := by
  have hinv : m⁻¹ * m = 1 := inv_mul_cancel₀ hm.ne'
  refine ⟨mul_pos hl (lt_of_lt_of_le (mul_pos hm hN) hD), ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hDu hl.le
    have h2 := mul_le_mul_of_nonneg_left hD₁ hl.le
    have h3 := mul_le_mul_of_nonneg_left hN1 hρ
    have h4 := mul_le_mul_of_nonneg_left hN₁1 hρ
    have h5 : l * ((1 + ρ) * N) = l * N + ρ * (l * N) := by ring
    have h6 : l * ((1 + ρ) * N₁) = l * N₁ + ρ * (l * N₁) := by ring
    have h7 : l * (N₁ + N) = l * N₁ + l * N := by ring
    linarith
  · have h1 : b ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg b) hb 2
    have h2 : A ^ 2 ≤ η * (2 * l * (k * N)) := by
      rw [sq]
      exact mul_le_mul hAη hAk hA0 hη
    have hcoef : 0 ≤ 2 * k / m * η :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two hk) hm.le) hη
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hl.le) hcoef
    have h4 : 2 * k / m * η * (l * (m * N)) = η * (2 * l * (k * N)) := by
      linear_combination (2 * k * η * l * N) * hinv
    linarith
  · have hcoef : 0 ≤ l * w / m := div_nonneg (mul_nonneg hl.le hw.le) hm.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hl.le) hcoef
    have h4 : l * w / m * (l * (m * N)) = l ^ 2 * (w * N) := by
      linear_combination (l ^ 2 * w * N) * hinv
    have h5 := mul_le_mul_of_nonneg_left hwN (sq_nonneg l)
    linarith

/-- Draft A.2 and the estimates of A.3, for one eigenvalue `z ≠ z₁`.
Sketch: with `y'` above, `z.re = l Σ W_ii |y'_i|^2`, `|z.im| = 2l ‖sesq K y' y'‖`; use `pair_bound`,
`l_nsq_le`, `diag_near`, `diag_low`, `normW`, `normK`, `normE`. -/
theorem other_root_bounds (h : CritData W l δ ρ η k w m) (z₁ : ℝ) (z : ℂ) (hne : z ≠ (z₁ : ℂ))
    (u : Fin d → ℝ) (hu : u ≠ 0) (hu0 : (z₁ • W - Qmat W l) *ᵥ u = 0)
    (y : Fin d → ℂ) (hy : y ≠ 0) (hy0 : (z • cx W - cx (Qmat W l)) *ᵥ y = 0) :
    0 < z.re ∧ z.re + z₁ ≤ 2 - δ + 2 * ρ ∧ z.im ^ 2 ≤ (2 * k / m * η) * z.re ∧
      l ^ 2 ≤ (l * w / m) * z.re := by
  obtain ⟨u', y', hu1, hy1, huy, hQu, hQy⟩ :=
    exists_orthogonal_rayleigh h.posDef (Qmat W l) z₁ z hne u hu hu0 y hy hy0
  have hl := h.l_pos
  have hsym := det_transpose_eq h.posDef
  have hu1' : (sesq W u' u').re = 1 := by rw [hu1, Complex.one_re]
  have hy1' : (sesq W y' y').re = 1 := by rw [hy1, Complex.one_re]
  have hzre : z.re = l * ∑ i, W i i * ‖y' i‖ ^ 2 := by
    rw [← (det_Q_self W hsym l y').1, hQy]
  have hzim : z.im = 2 * l * (sesq (skewK W) y' y').im := by
    rw [← (det_Q_self W hsym l y').2, hQy]
  have hz₁ : z₁ = l * ∑ i, W i i * ‖u' i‖ ^ 2 := by
    rw [← (det_Q_self W hsym l u').1, hQu, Complex.ofReal_re]
  have hw : 0 < w := lt_of_lt_of_le h.m_pos h.m_le_w
  have hwN := h.normW y'
  rw [hy1'] at hwN
  have hN : 0 < nsq y' := by
    rcases (det_nsq_nonneg y').eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hwN
      linarith
    · exact h0
  have hN1 := l_nsq_le h y'
  rw [hy1'] at hN1
  have hN₁1 := l_nsq_le h u'
  rw [hu1'] at hN₁1
  have h2l : 0 ≤ 2 * l := by linarith
  have hE := h.normE y' y'
  rw [hy1', Real.sqrt_one, mul_one, mul_one] at hE
  have hb : |2 * l * (sesq (skewK W) y' y').im| ≤ 2 * l * ‖sesq (skewK W) y' y'‖ := by
    rw [abs_mul, abs_of_nonneg h2l]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) h2l
  have hfin := det_root_arith (δ := δ) hl h.ρ_nonneg h.η_nonneg h.k_nonneg h.m_pos hw hN
    (det_diag_sum_bounds h y').1 (det_diag_sum_bounds h y').2 (det_diag_sum_bounds h u').2
    (pair_bound h u' y' hu1 hy1 huy) hN1 hN₁1 hwN hb (mul_nonneg h2l (norm_nonneg _)) hE
    (mul_le_mul_of_nonneg_left (h.normK y') h2l)
  rw [hzre, hzim, hz₁]
  exact hfin

/-! ### D.3 Real arithmetic -/

lemma comparison_arith {l a b δ ρ c₁ c₂ z₁ : ℝ} (ha : 0 < a) (hb : b ^ 2 ≤ c₁ * a)
    (hl : l ^ 2 ≤ c₂ * a) (hc : 2 * ρ + c₁ + c₂ ≤ δ / 2) (hsum : a + z₁ ≤ 2 - δ + 2 * ρ)
    (hz : 1 - δ / 4 < z₁) (hz0 : 0 < z₁) :
    z₁ * (a ^ 2 + b ^ 2 + l ^ 2) < a * (z₁ ^ 2 + l ^ 2) := by
  have h1 : a + c₁ + c₂ < z₁ := by linarith
  have h2 : a ^ 2 + b ^ 2 + l ^ 2 < a * z₁ := by
    nlinarith [mul_lt_mul_of_pos_left h1 ha]
  have h3 := mul_lt_mul_of_pos_left h2 hz0
  nlinarith [mul_nonneg ha.le (sq_nonneg l)]

/-- `lam = (z - l)/(z + l)`; larger `Re z/(|z|^2 + l^2)` means smaller modulus. -/
lemma mobius_lt {l z₁ : ℝ} {z : ℂ} (hl : 0 < l) (hz : 0 < z.re) (hz₁ : l < z₁)
    (h : z₁ * (z.re ^ 2 + z.im ^ 2 + l ^ 2) < z.re * (z₁ ^ 2 + l ^ 2)) :
    ‖(z - l) / (z + l)‖ < (z₁ - l) / (z₁ + l) := by
  have hzl : z + (l : ℂ) ≠ 0 := by
    intro h0
    have h0' := congrArg Complex.re h0
    simp at h0'
    linarith
  have hp : 0 < ‖z + (l : ℂ)‖ := norm_pos_iff.2 hzl
  have hq : 0 < z₁ + l := by linarith
  rw [norm_div, div_lt_div_iff₀ hp hq]
  have e1 : ‖z - (l : ℂ)‖ ^ 2 = (z.re - l) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have e2 : ‖z + (l : ℂ)‖ ^ 2 = (z.re + l) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hp.le) ?_
  rw [mul_pow, mul_pow, e1, e2]
  nlinarith [mul_lt_mul_of_pos_left h hl]

/-! ### D.4 The criterion -/

/-- The pencil conclusion: the same shape as `DomReal`. -/
def PencilDom (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Pencil W (r : ℂ) ∧
    ∀ lam : ℂ, Pencil W lam → lam ≠ (r : ℂ) → ‖lam‖ < r

/-- Change of variable `lam = (z - l)/(z + l)` between the two pencils:
`(z + l)((lam - 1) low W + W) = z W - Q`. -/
lemma pencil_iff (hl : l ≠ 0) (z : ℂ) (hz : z + l ≠ 0) :
    Pencil W ((z - l) / (z + l)) ↔
      ∃ y : Fin d → ℂ, y ≠ 0 ∧ (z • cx W - cx (Qmat W l)) *ᵥ y = 0 := by
  have hlam : (z + l) * ((z - l) / (z + l) - 1) = -(2 * (l : ℂ)) := by
    have h1 : (z - l) / (z + l) * (z + l) = z - l := div_mul_cancel₀ _ hz
    linear_combination h1
  have hmat : (z + l) • (((z - l) / (z + l) - 1) • cx (low W) + cx W) =
      z • cx W - cx (Qmat W l) := by
    ext i j
    have hQ : cx (Qmat W l) i j = (l : ℂ) * (2 * (low W i j : ℂ) - (W i j : ℂ)) := by
      have h1 : Qmat W l i j = l * (2 * low W i j - W i j) := rfl
      rw [cx_apply, h1]
      push_cast
      ring
    rw [Matrix.sub_apply, hQ]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, cx_apply]
    linear_combination (low W i j : ℂ) * hlam
  unfold Pencil
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [← hmat, Matrix.smul_mulVec, smul_eq_zero]
  exact ⟨Or.inr, fun h0 => h0.resolve_left hz⟩

/-- `lam = 1` is excluded because `W` is invertible, so every `lam` has the form above, with
`z = l (1 + lam)/(1 - lam)`; then `z + l = 2 l/(1 - lam) ≠ 0`. -/
lemma exists_z_of_pencil (hW : W.PosDef) (hl : 0 < l) (lam : ℂ) (h : Pencil W lam) :
    ∃ z : ℂ, z + l ≠ 0 ∧ lam = (z - l) / (z + l) := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hne : 1 - lam ≠ 0 := by
    intro h0
    have hlam : lam = 1 := (sub_eq_zero.1 h0).symm
    obtain ⟨y, hy, hy0⟩ := h
    rw [hlam, sub_self, zero_smul, zero_add] at hy0
    obtain ⟨t, ht, htt⟩ := det_posDef_sesq hW hy
    unfold sesq at htt
    rw [hy0, dotProduct_zero] at htt
    exact Complex.ofReal_ne_zero.2 ht.ne' htt.symm
  have hi : (1 - lam) * (1 - lam)⁻¹ = 1 := mul_inv_cancel₀ hne
  have h1 : (l : ℂ) * (1 + lam) / (1 - lam) + l = 2 * l / (1 - lam) := by
    linear_combination (-(l : ℂ)) * hi
  have h2 : (l : ℂ) * (1 + lam) / (1 - lam) - l = 2 * l * lam / (1 - lam) := by
    linear_combination (l : ℂ) * hi
  have h3 : (2 * l / (1 - lam) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hlC) hne
  refine ⟨(l : ℂ) * (1 + lam) / (1 - lam), ?_, ?_⟩
  · rw [h1]
    exact h3
  · rw [h1, h2, eq_div_iff h3]
    ring

/-- **Part (d), main version.** One threshold line covers both sources: it is implied by the
draft's constants, and differs from proof.md (2) only by the extra term `2ρ`. -/
theorem criterion (h : CritData W l δ ρ η k w m) (hs1 : ρ + η < δ / 4)
    (hs2 : 2 * ρ + 2 * k / m * η + l * w / m ≤ δ / 2) : PencilDom W := by
  obtain ⟨z₁, hz₁, u, hu, hu0⟩ := exists_real_root h hs1
  have hl := h.l_pos
  have hδ := h.δ_pos
  have hδ1 := h.δ_lt
  have hzlow : 1 - δ / 4 < z₁ := by linarith [(abs_lt.1 hz₁).1]
  have hz0 : 0 < z₁ := by linarith
  have hlw : l ≤ l * w / m := by
    rw [le_div_iff₀ h.m_pos]
    exact mul_le_mul_of_nonneg_left h.m_le_w hl.le
  have hkη : 0 ≤ 2 * k / m * η :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two h.k_nonneg) h.m_pos.le) h.η_nonneg
  have hlz : l < z₁ := by linarith [h.ρ_nonneg]
  have hq : 0 < z₁ + l := by linarith
  have hqC : (z₁ : ℂ) + (l : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨(z₁ - l) / (z₁ + l), div_pos (by linarith) hq, (div_lt_one hq).2 (by linarith), ?_, ?_⟩
  · push_cast
    refine (pencil_iff hl.ne' (z₁ : ℂ) hqC).2 ⟨fun i => (u i : ℂ), ?_, ?_⟩
    · intro h0
      exact hu (funext fun i => by simpa using congrFun h0 i)
    · exact det_eigen_cast (Qmat W l) z₁ u hu0
  · intro lam hlam hne
    obtain ⟨z, hz, rfl⟩ := exists_z_of_pencil h.posDef hl lam hlam
    obtain ⟨y, hy, hy0⟩ := (pencil_iff hl.ne' z hz).1 hlam
    have hzz : z ≠ (z₁ : ℂ) := by
      rintro rfl
      exact hne (by push_cast; rfl)
    obtain ⟨ha, hsum, hb, hl2⟩ := other_root_bounds h z₁ z hzz u hu hu0 y hy hy0
    exact mobius_lt hl ha hlz (comparison_arith ha hb hl2 hs2 hsum hzlow hz0)

/-- The draft's section A, with its own constants. -/
theorem criterion_draft (h : CritData W l δ ρ η k w m) (h1 : ρ ≤ δ / 16) (h2 : ρ + η < δ / 4)
    (h3 : 2 * k / m * η + l * w / m ≤ δ / 8) : PencilDom W :=
  criterion h h2 (by linarith [h.δ_pos])

end Criterion

/-! ### D.5 Interface with the probability half -/

section Interface

open OMA.S_mo_485413_large_power

theorem domReal_of_pencilDom {d : ℕ} (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (v : Fin d → UnitSphere d) (hx : HasDirections x c v) (h : PencilDom (wish x)) :
    DomReal (matA v) := by
  obtain ⟨r, h0, h1, hr, hd⟩ := h
  refine ⟨r, h0, h1, (mem_spectrum_matA_iff x c v hx _).2 hr, fun z hz hne => ?_⟩
  exact hd z ((mem_spectrum_matA_iff x c v hx z).1 hz) hne

/-- What the probability half must deliver: for each `d` a set of directions `v`, each coming from
some columns `x` with `PencilDom (wish x)`, whose complement has outer measure tending to 0. -/
theorem registry_of_pencil (Good : ∀ d, Set (Fin d → UnitSphere d))
    (hG : ∀ d, ∀ v ∈ Good d, ∃ x c, HasDirections x c v ∧ PencilDom (wish x))
    (hP : Tendsto (fun d => law d (Good d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) :=
  registry_of_good Good (fun d v hv => by
    obtain ⟨x, c, hx, h⟩ := hG d v hv
    exact domReal_of_pencilDom x c v hx h) hP

end Interface

end B301
