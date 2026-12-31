import SketchReal.Nuc
import SketchReal.Meas

/-! The embedding (`k` columns in dimension `k + 1`), the algorithm and the Nyström residual. -/

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate

namespace SketchReal

variable {𝕜 : Type} [RCLike 𝕜] {k : ℕ}

/-- `k` columns spanning the orthogonal complement of `z` (when `z 0 ≠ 0`). -/
def Om (z : Fin (k + 1) → 𝕜) : Matrix (Fin (k + 1)) (Fin k) 𝕜 :=
  Matrix.of fun i j => Fin.cases (-conj (z j.succ)) (fun i' => if i' = j then conj (z 0) else 0) i

@[simp] theorem Om_zero (z : Fin (k + 1) → 𝕜) (j) : Om z 0 j = -conj (z j.succ) := rfl
@[simp] theorem Om_succ (z : Fin (k + 1) → 𝕜) (i j) :
    Om z i.succ j = if i = j then conj (z 0) else 0 := rfl

/-- `Ω (Ω* H Ω)⁻¹ Ω*`, from `Ω` and `K = Ω* H Ω`. -/
noncomputable def mid (Ω : Matrix (Fin (k + 1)) (Fin k) 𝕜) (K : Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := Ω * K⁻¹ * Ωᴴ

/-- Nyström approximation plus `c / tr (Ω (Ω*HΩ)⁻¹ Ω*)` times the projection onto the complement
of the range of `Ω`. It uses only `Ω` and `Y = H Ω`. -/
noncomputable def alg (c : ℝ) (Ω Y : Matrix (Fin (k + 1)) (Fin k) 𝕜) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  Y * (Ωᴴ * Y)⁻¹ * Yᴴ + ((c : 𝕜) * (mid Ω (Ωᴴ * Y)).trace⁻¹) • (1 - mid Ω (Ωᴴ * Ω))

theorem alg_meas (c : ℝ) : Measurable (fun x : Matrix (Fin (k + 1)) (Fin k) 𝕜 ×
    Matrix (Fin (k + 1)) (Fin k) 𝕜 => alg c x.1 x.2) := by
  have h1 : Measurable fun x : Matrix (Fin (k + 1)) (Fin k) 𝕜 ×
    Matrix (Fin (k + 1)) (Fin k) 𝕜 => x.1 := measurable_fst
  have h2 : Measurable fun x : Matrix (Fin (k + 1)) (Fin k) 𝕜 ×
    Matrix (Fin (k + 1)) (Fin k) 𝕜 => x.2 := measurable_snd
  have hK := meas_mul (meas_star h1) h2
  have hG := meas_mul (meas_star h1) h1
  have m1 := meas_mul (meas_mul h1 (meas_inv hK)) (meas_star h1)
  have m2 := meas_sub (measurable_const (a := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)))
    (meas_mul (meas_mul h1 (meas_inv hG)) (meas_star h1))
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact ((meas_mul (meas_mul h2 (meas_inv hK)) (meas_star h2)).eval_matrix).add
    ((measurable_const.mul (meas_trace m1).inv).mul m2.eval_matrix)

theorem Om_meas : Measurable (Om : (Fin (k + 1) → 𝕜) → _) := by
  have hz : ∀ i, Measurable fun z : Fin (k + 1) → 𝕜 => conj (z i) := fun i =>
    RCLike.continuous_conj.measurable.comp (measurable_pi_apply i)
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (hz _).neg
  · by_cases h : i = j
    · simpa [h] using hz 0
    · simp [h]

theorem Om_perp (z : Fin (k + 1) → 𝕜) : star z ᵥ* Om z = 0 := by
  ext j
  simp [vecMul, dotProduct, Fin.sum_univ_succ]
  ring

theorem Om_orth (z : Fin (k + 1) → 𝕜) : vecMulVec z (star z) * Om z = 0 := by
  rw [vecMulVec_mul, Om_perp]; ext i j; simp [vecMulVec_apply]

theorem Om_orth' (z : Fin (k + 1) → 𝕜) : (Om z)ᴴ * vecMulVec z (star z) = 0 := by
  rw [← outer_star, ← conjTranspose_mul, Om_orth, conjTranspose_zero]

theorem Om_inj (z : Fin (k + 1) → 𝕜) (h : z 0 ≠ 0) : Function.Injective (Om z).mulVec := by
  have hc : conj (z 0) ≠ 0 := by simpa using h
  intro x y hxy
  ext j
  have := congrFun hxy j.succ
  simpa [mulVec, dotProduct, hc] using this

theorem Om_rank (z : Fin (k + 1) → 𝕜) (h : z 0 ≠ 0) : (Om z).rank = k := by
  have := LinearMap.finrank_range_of_inj (f := (Om z).mulVecLin) (Om_inj z h)
  simpa [rank] using this

/-- Matrices orthogonal to `z` factor through `Om z`. -/
theorem Om_factor (z : Fin (k + 1) → 𝕜) (h : z 0 ≠ 0) (X : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)
    (hX : star z ᵥ* X = 0) : ∃ L : Matrix (Fin k) (Fin (k + 1)) 𝕜, X = Om z * L := by
  have hc : conj (z 0) ≠ 0 := by simpa using h
  refine ⟨Matrix.of fun i j => X i.succ j / conj (z 0), ?_⟩
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · have h1 := congrFun hX j
    simp only [vecMul, dotProduct, Fin.sum_univ_succ, Pi.star_apply, RCLike.star_def,
      Pi.zero_apply] at h1
    rw [mul_apply]
    simp only [Om_zero, of_apply, neg_mul, Finset.sum_neg_distrib, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [eq_div_iff hc]
    linear_combination h1
  · simp [mul_apply, mul_div_cancel₀ _ hc]

section
variable (z : Fin (k + 1) → 𝕜) (h0 : z 0 ≠ 0) (H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)
  (hH : H.PosDef)
include h0 hH

theorem K_unit : IsUnit ((Om z)ᴴ * (H * Om z)).det := by
  have := hH.conjTranspose_mul_mul_same (Om_inj z h0)
  rw [Matrix.mul_assoc] at this
  exact (isUnit_iff_isUnit_det _).1 this.isUnit

theorem h_ne : star z ⬝ᵥ (H⁻¹ *ᵥ z) ≠ 0 :=
  (hH.inv.dotProduct_mulVec_pos (x := z) (fun h => h0 (by simp [h]))).ne'

/-- `Ω (Ω* H Ω)⁻¹ Ω* = H⁻¹ - H⁻¹ z z* H⁻¹ / (z* H⁻¹ z)`. -/
theorem mid_eq : mid (Om z) ((Om z)ᴴ * (H * Om z)) =
    H⁻¹ - (star z ⬝ᵥ (H⁻¹ *ᵥ z))⁻¹ • (H⁻¹ * vecMulVec z (star z) * H⁻¹) := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have hK := K_unit z h0 H hH
  have hh := h_ne z h0 H hH
  set h := star z ⬝ᵥ (H⁻¹ *ᵥ z) with hdef
  set Z := vecMulVec z (star z) with hZ
  set O := Om z with hO
  have hZZ : Z * H⁻¹ * Z = h • Z := by
    rw [Matrix.mul_assoc, hZ, mul_vecMulVec, vecMulVec_mul_vecMulVec, hdef, vecMulVec_smul]
  set E := mid O (Oᴴ * (H * O)) - (H⁻¹ - h⁻¹ • (H⁻¹ * Z * H⁻¹)) with hE
  have E1 : E * (H * O) = 0 := by
    have a1 : mid O (Oᴴ * (H * O)) * (H * O) = O := by
      rw [mid, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.mul_one]
    have a2 : H⁻¹ * (H * O) = O := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
    rw [hE, Matrix.sub_mul, Matrix.sub_mul, a1, a2, Matrix.smul_mul, Matrix.mul_assoc _ H⁻¹, a2,
      Matrix.mul_assoc, hZ, hO, Om_orth]
    simp
  have E2 : E * Z = 0 := by
    have b1 : mid O (Oᴴ * (H * O)) * Z = 0 := by
      rw [mid, Matrix.mul_assoc, hO, hZ, Om_orth', Matrix.mul_zero]
    have b2 : H⁻¹ * Z * H⁻¹ * Z = h • (H⁻¹ * Z) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Z, hZZ, Matrix.mul_smul]
    rw [hE, Matrix.sub_mul, Matrix.sub_mul, b1, Matrix.smul_mul, b2, smul_smul,
      inv_mul_cancel₀ hh, one_smul]
    simp
  obtain ⟨L, hL⟩ := Om_factor z h0 (1 - h⁻¹ • (H⁻¹ * Z)) (by
    rw [vecMul_sub, vecMul_one, vecMul_smul, hZ, mul_vecMulVec, vecMul_vecMulVec, ← hdef, smul_smul,
      inv_mul_cancel₀ hh, one_smul, sub_self])
  have hdec : H = H * O * L + h⁻¹ • Z := by
    rw [Matrix.mul_assoc, hO, ← hL, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
    simp
  have hEH : E * H = 0 := by
    conv_lhs => rw [hdec]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, E1, Matrix.mul_smul, E2]; simp
  have : E = 0 := by
    have := congrArg (· * H⁻¹) hEH
    simpa [Matrix.mul_assoc, mul_nonsing_inv _ hd] using this
  exact sub_eq_zero.1 this

/-- Nyström misses exactly `z z* / (z* H⁻¹ z)`. -/
theorem nystrom_residual :
    H - (H * Om z) * ((Om z)ᴴ * (H * Om z))⁻¹ * (H * Om z)ᴴ =
      (star z ⬝ᵥ (H⁻¹ *ᵥ z))⁻¹ • vecMulVec z (star z) := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have e : (H * Om z) * ((Om z)ᴴ * (H * Om z))⁻¹ * (H * Om z)ᴴ =
      H * mid (Om z) ((Om z)ᴴ * (H * Om z)) * H := by
    rw [conjTranspose_mul, hH.isHermitian.eq, mid]; simp only [Matrix.mul_assoc]
  rw [e, mid_eq z h0 H hH, Matrix.mul_sub, mul_nonsing_inv _ hd, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  have : H * (H⁻¹ * vecMulVec z (star z) * H⁻¹) * H = vecMulVec z (star z) := by
    calc _ = (H * H⁻¹) * vecMulVec z (star z) * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hd, nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_one]
  rw [this, sub_sub_cancel]

theorem mid_trace : (mid (Om z) ((Om z)ᴴ * (H * Om z))).trace =
    H⁻¹.trace - (star z ⬝ᵥ (H⁻¹ *ᵥ z))⁻¹ * (star z ⬝ᵥ ((H⁻¹ * H⁻¹) *ᵥ z)) := by
  rw [mid_eq z h0 H hH, trace_sub, trace_smul, smul_eq_mul]
  congr 2
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm, ← dotProduct_mulVec]
end

theorem mid_one (z : Fin (k + 1) → 𝕜) (h0 : z 0 ≠ 0) :
    1 - mid (Om z) ((Om z)ᴴ * Om z) = (star z ⬝ᵥ z)⁻¹ • vecMulVec z (star z) := by
  have := mid_eq z h0 1 PosDef.one
  simp only [Matrix.one_mul, inv_one, Matrix.mul_one, one_mulVec] at this
  rw [this, sub_sub_cancel]

end SketchReal
