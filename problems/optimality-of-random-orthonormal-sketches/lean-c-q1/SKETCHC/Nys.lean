import SKETCHC.Nuc
import SKETCHC.Scalar
import SKETCHC.Meas

/-! The embedding, the algorithm and its exact error. -/

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate

namespace SKETCHC

/-- Two columns spanning the complement of `z` (when `z 0 ≠ 0`). -/
def Om (z : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![-conj (z 1), -conj (z 2); conj (z 0), 0; 0, conj (z 0)]

/-- `z` read off from `Om z`. -/
def zOf (Ω : Matrix (Fin 3) (Fin 2) ℂ) : Fin 3 → ℂ := ![conj (Ω 1 0), -conj (Ω 0 0), -conj (Ω 0 1)]

theorem zOf_Om (z : Fin 3 → ℂ) : zOf (Om z) = z := by
  ext i; fin_cases i <;> simp [zOf, Om]

/-- `g = det K / tr (adj(Ω*Ω) K)`, with `K = Ω* H Ω`. -/
noncomputable def gD (Ω Y : Matrix (Fin 3) (Fin 2) ℂ) : ℂ :=
  (Ωᴴ * Y).det / (adjugate (Ωᴴ * Ω) * (Ωᴴ * Y)).trace

/-- Nyström plus `c g` times the projection onto `z`. -/
noncomputable def alg (c : ℝ) (Ω Y : Matrix (Fin 3) (Fin 2) ℂ) : M3 :=
  Y * (Ωᴴ * Y)⁻¹ * Yᴴ +
    ((c : ℂ) * gD Ω Y / (star (zOf Ω) ⬝ᵥ zOf Ω)) • vecMulVec (zOf Ω) (star (zOf Ω))

theorem alg_meas (c : ℝ) :
    Measurable (fun x : Matrix (Fin 3) (Fin 2) ℂ × Matrix (Fin 3) (Fin 2) ℂ => alg c x.1 x.2) := by
  have h1 : Measurable fun x : Matrix (Fin 3) (Fin 2) ℂ × Matrix (Fin 3) (Fin 2) ℂ => x.1 :=
    measurable_fst
  have h2 : Measurable fun x : Matrix (Fin 3) (Fin 2) ℂ × Matrix (Fin 3) (Fin 2) ℂ => x.2 :=
    measurable_snd
  have hK := meas_mul (meas_star h1) h2
  have hc : Measurable (fun z : ℂ => conj z) := Complex.continuous_conj.measurable
  have hz : ∀ i, Measurable fun x : Matrix (Fin 3) (Fin 2) ℂ × Matrix (Fin 3) (Fin 2) ℂ =>
      zOf x.1 i := by
    intro i
    fin_cases i
    · exact hc.comp h1.eval_matrix
    · exact (hc.comp h1.eval_matrix).neg
    · exact (hc.comp h1.eval_matrix).neg
  have hg : Measurable fun x : Matrix (Fin 3) (Fin 2) ℂ × Matrix (Fin 3) (Fin 2) ℂ =>
      gD x.1 x.2 :=
    (meas_det hK).div (meas_trace (meas_mul
      ((Continuous.matrix_adjugate continuous_id).measurable.comp (meas_mul (meas_star h1) h1)) hK))
  have hd : Measurable fun x : Matrix (Fin 3) (Fin 2) ℂ × Matrix (Fin 3) (Fin 2) ℂ =>
      star (zOf x.1) ⬝ᵥ zOf x.1 :=
    Finset.measurable_sum _ fun i _ => (hc.comp (hz i)).mul (hz i)
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact ((meas_mul (meas_mul h2 (meas_inv hK)) (meas_star h2)).eval_matrix).add
    (((measurable_const.mul hg).div hd).mul ((hz i).mul (hc.comp (hz j))))

theorem Om_meas : Measurable Om := by
  have hc : Measurable (fun z : ℂ => conj z) := Complex.continuous_conj.measurable
  have hz : ∀ i, Measurable fun z : Fin 3 → ℂ => conj (z i) := fun i =>
    hc.comp (measurable_pi_apply i)
  refine Measurable.of_eval_matrix _ fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (hz 1).neg
  · exact (hz 2).neg
  · exact hz 0
  · exact measurable_const
  · exact measurable_const
  · exact hz 0

theorem Om_orth (z : Fin 3 → ℂ) : vecMulVec z (star z) * Om z = 0 := by
  ext i j
  fin_cases j <;> simp [mul_apply, vecMulVec_apply, Fin.sum_univ_three, Om] <;> ring

theorem Om_orth' (z : Fin 3 → ℂ) : (Om z)ᴴ * vecMulVec z (star z) = 0 := by
  rw [← outer_star, ← conjTranspose_mul, Om_orth, conjTranspose_zero]

theorem Om_rank (z : Fin 3 → ℂ) (h : z 0 ≠ 0) : (Om z).rank = 2 := by
  apply le_antisymm
  · simpa using (Om z).rank_le_width
  · have hc : conj (z 0) ≠ 0 := by simpa using h
    have e : (!![0, (conj (z 0))⁻¹, 0; 0, 0, (conj (z 0))⁻¹] : Matrix (Fin 2) (Fin 3) ℂ) * Om z = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three, Om, hc]
    have := rank_mul_le_right
      (!![0, (conj (z 0))⁻¹, 0; 0, 0, (conj (z 0))⁻¹] : Matrix (Fin 2) (Fin 3) ℂ) (Om z)
    rw [e, rank_one] at this
    simpa using this

/-- Matrices orthogonal to `z` factor through `Om z`. -/
theorem Om_factor (z : Fin 3 → ℂ) (h : z 0 ≠ 0) (X : M3) (hX : star z ᵥ* X = 0) :
    ∃ L : Matrix (Fin 2) (Fin 3) ℂ, X = Om z * L := by
  have hc : conj (z 0) ≠ 0 := by simpa using h
  refine ⟨Matrix.of ![fun j => X 1 j / conj (z 0), fun j => X 2 j / conj (z 0)], ?_⟩
  ext i j
  have h1 := congrFun hX j
  simp only [vecMul, dotProduct, Fin.sum_univ_three, Pi.star_apply, RCLike.star_def,
    Pi.zero_apply] at h1
  rw [mul_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [Om]
    field_simp
    linear_combination h1
  · simp [Om]; field_simp
  · simp [Om]; field_simp

theorem det_K (z : Fin 3 → ℂ) (H : M3) : ((Om z)ᴴ * (H * Om z)).det =
    (conj (z 0) * z 0) * (star z ⬝ᵥ (adjugate H *ᵥ z)) := by
  rw [det_fin_two]
  simp [mul_apply, Om, Fin.sum_univ_three, dotProduct, mulVec, adjugate_fin_three]
  ring

theorem tr_K (z : Fin 3 → ℂ) (H : M3) :
    (adjugate ((Om z)ᴴ * Om z) * ((Om z)ᴴ * (H * Om z))).trace =
    (conj (z 0) * z 0) * ((star z ⬝ᵥ z) * H.trace - star z ⬝ᵥ (H *ᵥ z)) := by
  simp only [adjugate_fin_two, trace, diag, mul_apply, conjTranspose_apply, Fin.sum_univ_three,
    Fin.sum_univ_two, dotProduct, mulVec, Pi.star_apply]
  simp [Om]
  ring

/-- Nyström misses exactly `z z* / (z* H⁻¹ z)`. -/
theorem nystrom_residual (z : Fin 3 → ℂ) (h0 : z 0 ≠ 0) (H : M3) (hH : Hᴴ = H)
    (hd : IsUnit H.det) (hh : star z ⬝ᵥ (H⁻¹ *ᵥ z) ≠ 0) :
    H - (H * Om z) * ((Om z)ᴴ * (H * Om z))⁻¹ * (H * Om z)ᴴ =
      (star z ⬝ᵥ (H⁻¹ *ᵥ z))⁻¹ • vecMulVec z (star z) := by
  set h := star z ⬝ᵥ (H⁻¹ *ᵥ z) with hdef
  set Z := vecMulVec z (star z) with hZ
  set O := Om z with hO
  have hc : conj (z 0) ≠ 0 := by simpa using h0
  have hK : IsUnit (Oᴴ * (H * O)).det := by
    rw [hO, det_K, isUnit_iff_ne_zero]
    have : adjugate H = H.det • H⁻¹ := by
      rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ hd, one_smul]
    rw [this, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hc h0) (mul_ne_zero hd.ne_zero hh)
  have hY : (H * O)ᴴ = Oᴴ * H := by rw [conjTranspose_mul, hH]
  have hZZ : Z * (H⁻¹ * Z) = h • Z := by
    rw [hZ, mul_vecMulVec, vecMulVec_mul_vecMulVec, hdef, vecMulVec_smul]
  set E := H - (H * O) * (Oᴴ * (H * O))⁻¹ * (H * O)ᴴ - h⁻¹ • Z with hE
  have E1 : E * O = 0 := by
    rw [hE, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, hZ, Om_orth, smul_zero, sub_zero, hY]
    have : H * O * (Oᴴ * (H * O))⁻¹ * (Oᴴ * H) * O =
        H * O * ((Oᴴ * (H * O))⁻¹ * (Oᴴ * (H * O))) := by simp only [Matrix.mul_assoc]
    rw [this, nonsing_inv_mul _ hK, Matrix.mul_one, sub_self]
  have E2 : E * (H⁻¹ * Z) = 0 := by
    have a : H * (H⁻¹ * Z) = Z := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
    have b : H * O * (Oᴴ * (H * O))⁻¹ * (Oᴴ * H) * (H⁻¹ * Z) = 0 := by
      have : H * O * (Oᴴ * (H * O))⁻¹ * (Oᴴ * H) * (H⁻¹ * Z) =
        H * O * (Oᴴ * (H * O))⁻¹ * (Oᴴ * (H * (H⁻¹ * Z))) := by simp only [Matrix.mul_assoc]
      rw [this, a, hO, hZ, Om_orth', Matrix.mul_zero]
    rw [hE, Matrix.sub_mul, Matrix.sub_mul, hY, a, b, sub_zero, Matrix.smul_mul, hZZ, smul_smul,
      inv_mul_cancel₀ hh, one_smul, sub_self]
  obtain ⟨L, hL⟩ := Om_factor z h0 (1 - h⁻¹ • (H⁻¹ * Z)) (by
    rw [vecMul_sub, vecMul_one, vecMul_smul, hZ, mul_vecMulVec, vecMul_vecMulVec, ← hdef, smul_smul,
      inv_mul_cancel₀ hh, one_smul, sub_self])
  have : E = 0 := by
    calc E = E * (1 - h⁻¹ • (H⁻¹ * Z)) + h⁻¹ • (E * (H⁻¹ * Z)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, sub_add_cancel]
      _ = 0 := by rw [hL, ← hO, ← Matrix.mul_assoc E O L, E1, E2]; simp
  exact sub_eq_zero.1 this

end SKETCHC
