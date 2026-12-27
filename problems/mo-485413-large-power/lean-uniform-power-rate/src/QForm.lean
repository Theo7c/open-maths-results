/-
M4, step 2: for a standard Gaussian vector `x` and a fixed matrix `M`, the quadratic form of `M` at
`x/|x|` is within `C ‖M‖/√d` of `tr M/d` on average.
-/
import Mathlib
import Resolvent
import GaussianE2Tail

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `E (z²-1)²` (its value, `2`, is not needed). -/
noncomputable def kap : ℝ := ∫ z, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1

lemma kap_nonneg : 0 ≤ kap := integral_nonneg fun _ => sq_nonneg _

lemma memLp_sq_sub : MemLp (fun z : ℝ => z ^ 2 - 1) 2 (gaussianReal 0 1) := by
  have h4 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) z
  have h2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine ((h4.sub (h2.const_mul 2)).add (integrable_const 1)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma integral_sq_sub : ∫ z, (z ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) (by fun_prop) (by simp)
  rw [variance_id_gaussianReal] at h2
  have hi : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [integral_sub hi (integrable_const _)]
  have h3 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using h2.symm
  rw [h3]; simp

lemma diag_var (l : Fin d → ℝ) :
    ∫⁻ z, ENNReal.ofReal ((∑ i, l i * (z i ^ 2 - 1)) ^ 2) ∂gv d
      = ENNReal.ofReal (kap * ∑ i, l i ^ 2) := by
  have hmp := fun a : Fin d => measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) a
  have hm : ∀ i, MemLp (fun z : Fin d → ℝ => l i * (z i ^ 2 - 1)) 2 (gv d) := fun i =>
    (memLp_sq_sub.comp_measurePreserving (hmp i)).const_mul (l i)
  have hi : iIndepFun (fun (i : Fin d) (z : Fin d → ℝ) => l i * (z i ^ 2 - 1)) (gv d) :=
    iIndepFun_pi (X := fun i (z : ℝ) => l i * (z ^ 2 - 1)) fun i =>
      (((measurable_id.pow_const 2).sub_const 1).const_mul (l i)).aemeasurable
  have h0 : ∀ i, ∫ z, l i * (z i ^ 2 - 1) ∂gv d = 0 := fun i => by
    have h := integral_map (μ := gv d) (hmp i).measurable.aemeasurable
      (f := fun z : ℝ => l i * (z ^ 2 - 1)) (by fun_prop)
    rw [(hmp i).map_eq, integral_const_mul, integral_sq_sub, mul_zero] at h
    exact h.symm
  have h2 : ∀ i, variance (fun z : Fin d → ℝ => l i * (z i ^ 2 - 1)) (gv d) = kap * l i ^ 2 := by
    intro i
    rw [variance_of_integral_eq_zero (hm i).aestronglyMeasurable.aemeasurable (h0 i)]
    have h := integral_map (μ := gv d) (hmp i).measurable.aemeasurable
      (f := fun z : ℝ => (l i * (z ^ 2 - 1)) ^ 2) (by fun_prop)
    rw [(hmp i).map_eq] at h
    refine h.symm.trans ?_
    simp only [mul_pow, integral_const_mul]
    rw [kap, mul_comm]
  have hS : MemLp (fun z : Fin d → ℝ => ∑ i, l i * (z i ^ 2 - 1)) 2 (gv d) :=
    memLp_finsetSum _ fun i _ => hm i
  have h3 := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hm i)
    (fun i _ j _ hij => hi.indepFun hij)
  have hSm : Measurable fun z : Fin d → ℝ => ∑ i, l i * (z i ^ 2 - 1) :=
    Finset.measurable_fun_sum _ fun i _ => by fun_prop
  have e0 : (∑ i, fun z : Fin d → ℝ => l i * (z i ^ 2 - 1))
      = fun z => ∑ i, l i * (z i ^ 2 - 1) := by funext z; simp
  rw [e0, variance_of_integral_eq_zero hSm.aemeasurable ?_] at h3
  · rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).1 hS) (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    simp only [h2, ← Finset.mul_sum] at h3
    exact h3
  · rw [integral_finsetSum _ fun i _ => (hm i).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun i _ => h0 i

/-- `E (xᵀMx - tr M)² ≤ C d ‖M‖²`. -/
lemma quad_var (M : Mat) :
    ∫⁻ x, ENNReal.ofReal ((qf M x - M.trace) ^ 2) ∂gv d ≤ ENNReal.ofReal (kap * (d * ‖M‖ ^ 2)) := by
  set N : Mat := (1 / 2 : ℝ) • (M + Mᵀ) with hN
  have hG : N.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hN]
    simp [add_comm]
  have hNn : ‖N‖ ≤ ‖M‖ := by
    rw [hN, norm_smul]
    have := norm_add_le M Mᵀ
    rw [norm_transpose'] at this
    norm_num; linarith
  have hq : ∀ x, qf M x = qf N x := by
    intro x
    have : x ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ x := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    rw [qf, qf, hN, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, this, smul_eq_mul]
    ring
  have ht : M.trace = N.trace := by rw [hN, trace_smul, trace_add, trace_transpose, smul_eq_mul]; ring
  let T : (Fin d → ℝ) → Fin d → ℝ := fun y => (hG.eigenvectorBasis.repr (WithLp.toLp 2 y)).ofLp
  have hT : ∀ y, T y = (hG.eigenvectorUnitary : Mat)ᵀ *ᵥ y := by
    intro y
    ext i
    simp only [T, OrthonormalBasis.repr_apply_apply, mulVec, dotProduct, transpose_apply,
      IsHermitian.eigenvectorUnitary_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have hsp : N = (hG.eigenvectorUnitary : Mat) * diagonal hG.eigenvalues
      * (hG.eigenvectorUnitary : Mat)ᵀ := by
    have := hG.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have hqs : ∀ x, qf N x = ∑ i, hG.eigenvalues i * T x i ^ 2 := by
    intro x
    rw [qf]
    conv_lhs => rw [hsp]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_transpose, ← hT, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]; ring
  have htr : N.trace = ∑ i, hG.eigenvalues i := by
    simpa using hG.trace_eq_sum_eigenvalues
  have hev : ∀ i, hG.eigenvalues i ^ 2 ≤ ‖M‖ ^ 2 := by
    intro i
    have h1 : (hG.eigenvectorBasis i).ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp = 1 := by
      have := hG.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa [dotProduct, sq] using this
    have h2 : qf N (hG.eigenvectorBasis i).ofLp = hG.eigenvalues i := by
      rw [qf, hG.mulVec_eigenvectorBasis, dotProduct_smul, h1]; simp
    have h3 := abs_qf_le N h1
    rw [h2] at h3
    rw [← sq_abs]
    gcongr
    exact h3.trans hNn
  have e : ∀ x, ENNReal.ofReal ((qf M x - M.trace) ^ 2)
      = (fun z : Fin d → ℝ => ENNReal.ofReal ((∑ i, hG.eigenvalues i * (z i ^ 2 - 1)) ^ 2)) (T x) := by
    intro x
    simp only [hq, ht, hqs, htr, mul_sub, mul_one, Finset.sum_sub_distrib]
  simp only [e]
  rw [(gv_isometry hG.eigenvectorBasis.repr).lintegral_comp
    (f := fun z : Fin d → ℝ => ENNReal.ofReal ((∑ i, hG.eigenvalues i * (z i ^ 2 - 1)) ^ 2))
    (by fun_prop), diag_var]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ kap_nonneg)
  calc _ ≤ ∑ _i : Fin d, ‖M‖ ^ 2 := Finset.sum_le_sum fun i _ => hev i
    _ = _ := by simp

/-- The unit vector `x/|x|` (zero for `x = 0`). -/
noncomputable def nv (x : Fin d → ℝ) : Fin d → ℝ := (√(x ⬝ᵥ x))⁻¹ • x

lemma dot_self_pos {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h => hx (dotProduct_self_eq_zero.1 h.symm)

lemma nv_dot {x : Fin d → ℝ} (hx : x ≠ 0) : nv x ⬝ᵥ nv x = 1 := by
  have h := dot_self_pos hx
  have h2 : √(x ⬝ᵥ x) * √(x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt h.le
  have h3 : √(x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [nv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  rw [sq, h2]

lemma nv_outer (x : Fin d → ℝ) : vecMulVec (nv x) (nv x) = (x ⬝ᵥ x)⁻¹ • vecMulVec x x := by
  have h2 : √(x ⬝ᵥ x) * √(x ⬝ᵥ x) = x ⬝ᵥ x :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [nv, smul_vecMulVec, vecMulVec_smul, smul_smul, ← mul_inv, h2]

lemma measurable_nv : Measurable (nv : (Fin d → ℝ) → Fin d → ℝ) := by
  have : Measurable fun x : Fin d → ℝ => x ⬝ᵥ x := by simp only [dotProduct]; fun_prop
  exact (this.sqrt.inv).smul measurable_id

/-- The constant of the next lemma. -/
noncomputable def Cq : ℝ := kap + 1

/-- `E |vᵀMv - tr M/d| ≤ C ‖M‖/√d` for `v = x/|x|`. -/
theorem quad_dev (hd : 0 < d) (M : Mat) {m : ℝ} (hM : ‖M‖ ≤ m) :
    ∫⁻ x, ENNReal.ofReal |qf M (nv x) - ntr M| ∂gv d ≤ ENNReal.ofReal (Cq * m / √d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  have hs2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0.le
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hM
  rcases hm0.eq_or_lt with h0 | hmp
  · have : M = 0 := norm_le_zero_iff.1 (h0 ▸ hM)
    subst this
    simp [qf, ntr]
  -- pointwise bound by squares
  set c : ℝ := (2 * m * d * √d)⁻¹ with hc
  set c' : ℝ := m * (2 * d * √d)⁻¹ with hc'
  have hc0 : 0 ≤ c := by positivity
  have hc0' : 0 ≤ c' := by positivity
  have key : ∀ x : Fin d → ℝ, x ≠ 0 → |qf M (nv x) - ntr M|
      ≤ c * (qf M x - M.trace) ^ 2 + c' * (qf (1 : Mat) x - (1 : Mat).trace) ^ 2 + m / √d := by
    intro x hx
    have hr := dot_self_pos hx
    have e1 : qf M (nv x) = (x ⬝ᵥ x)⁻¹ * qf M x := by
      rw [← qf_eq_trace, nv_outer, Matrix.mul_smul, trace_smul, qf_eq_trace, smul_eq_mul]
    have e2 : qf (1 : Mat) x = x ⬝ᵥ x := by simp [qf]
    have h1 : |qf M (nv x)| ≤ m := (abs_qf_le M (nv_dot hx)).trans hM
    rw [e2, trace_one, Fintype.card_fin]
    set r := x ⬝ᵥ x
    have e3 : qf M (nv x) - ntr M
        = (qf M x - M.trace) / d - qf M (nv x) * ((r - d) / d) := by
      rw [e1, ntr]; field_simp; ring
    set u := qf M x - M.trace
    set w := r - d
    have amgm : ∀ a : ℝ, |a| / d ≤ a ^ 2 * (2 * d * √d)⁻¹ + (2 * √d)⁻¹ := by
      intro a
      have : 0 ≤ (|a| - √d) ^ 2 := sq_nonneg _
      have h : |a| * (2 * √d) ≤ a ^ 2 + d := by nlinarith [sq_abs a]
      rw [div_le_iff₀ hd0]
      have h' : (a ^ 2 * (2 * d * √d)⁻¹ + (2 * √d)⁻¹) * d = (a ^ 2 + d) / (2 * √d) := by
        field_simp
      rw [h', le_div_iff₀ (by positivity)]
      exact h
    have a1 := amgm (u / m)
    have a2 := amgm w
    have b1 : |u| / d = m * (|u / m| / d) := by
      rw [abs_div, abs_of_pos hmp]; field_simp
    have b2 : m * ((u / m) ^ 2 * (2 * d * √d)⁻¹) = c * u ^ 2 := by rw [hc]; field_simp
    calc |qf M (nv x) - ntr M| ≤ |u| / d + m * (|w| / d) := by
          rw [e3]
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_mul, abs_div, abs_of_pos hd0]
          gcongr
      _ ≤ m * ((u / m) ^ 2 * (2 * d * √d)⁻¹ + (2 * √d)⁻¹)
          + m * (w ^ 2 * (2 * d * √d)⁻¹ + (2 * √d)⁻¹) := by rw [b1]; gcongr
      _ = _ := by rw [mul_add, b2, hc']; field_simp; ring
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  haveI : NullSingletonClass (gv d) := Measure.pi_nullSingletonClass (⟨0, hd⟩ : Fin d)
  have hae : ∀ᵐ x ∂gv d, x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  have mq : ∀ N : Mat, Measurable fun x : Fin d → ℝ => qf N x := fun N => by
    simp only [qf, dotProduct, mulVec]; fun_prop
  have i1 := quad_var M
  have i2 := quad_var (1 : Mat)
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal c * ENNReal.ofReal ((qf M x - M.trace) ^ 2)
          + ENNReal.ofReal c' * ENNReal.ofReal ((qf (1 : Mat) x - (1 : Mat).trace) ^ 2)
          + ENNReal.ofReal (m / √d)) ∂gv d := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hc0', ← ENNReal.ofReal_add
          (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (key x hx)
    _ = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal ((qf M x - M.trace) ^ 2) ∂gv d
          + ENNReal.ofReal c' * ∫⁻ x, ENNReal.ofReal ((qf (1 : Mat) x - (1 : Mat).trace) ^ 2) ∂gv d
          + ENNReal.ofReal (m / √d) := by
        have m1 := mq M
        have m2 := mq 1
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        simp
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (kap * (d * m ^ 2))
          + ENNReal.ofReal c' * ENNReal.ofReal (kap * (d * 1 ^ 2)) + ENNReal.ofReal (m / √d) := by
        gcongr
        · refine i1.trans (ENNReal.ofReal_le_ofReal ?_)
          have := kap_nonneg
          gcongr
        · refine i2.trans (ENNReal.ofReal_le_ofReal ?_)
          have := kap_nonneg
          have := norm_one_mat_le (d := d)
          gcongr
    _ = _ := by
        have := kap_nonneg
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hc0', ← ENNReal.ofReal_add
          (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hc, hc', Cq]; field_simp; ring

end B301

#print axioms B301.quad_dev
