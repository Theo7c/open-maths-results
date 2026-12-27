/-
Step M4 of `uniform-power-rate.md` (G7), matrix part: the effect of ONE new factor `1 - vvᵀ` on
`τ(R_x)` and `τ(R_x R_yᵀ)`, `R_x = (1 - xA)⁻¹`, `τ = tr/d`, while `x`, `y` move along the
characteristics. Deterministic: the errors are expressed through `|vᵀMv - τ(M)|` for seven
matrices `M`, which depend on `A` only.
-/
import Mathlib
import NashLemma
import GaussianNorm
import SkewMoment
import Extract

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `(1 - xA)⁻¹`. -/
noncomputable def res (x : ℝ) (A : Mat) : Mat := (1 - x • A)⁻¹

/-- `tr/d`. -/
noncomputable def ntr (M : Mat) : ℝ := M.trace / d

/-- `vᵀMv`. -/
def qf (M : Mat) (v : Fin d → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)

lemma norm_one_mat_le : ‖(1 : Mat)‖ ≤ 1 := norm_le_one_of_dot fun x => by simp

lemma abs_ntr_le (M : Mat) : |ntr M| ≤ ‖M‖ := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp [ntr]
  have h0 : (0 : ℝ) < d := by exact_mod_cast h
  rw [ntr, abs_div, abs_of_pos h0, div_le_iff₀ h0, trace]
  calc _ ≤ ∑ i, |M i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖M‖ := Finset.sum_le_sum fun i _ => entry_le_norm M i i
    _ = _ := by simp [mul_comm]

lemma ntr_add (M N : Mat) : ntr (M + N) = ntr M + ntr N := by simp [ntr, add_div]
lemma ntr_sub (M N : Mat) : ntr (M - N) = ntr M - ntr N := by simp [ntr, sub_div]
lemma ntr_smul (c : ℝ) (M : Mat) : ntr (c • M) = c * ntr M := by simp [ntr, mul_div_assoc]
lemma ntr_mul_comm (M N : Mat) : ntr (M * N) = ntr (N * M) := by rw [ntr, ntr, trace_mul_comm]
lemma ntr_one (h : 0 < d) : ntr (1 : Mat) = 1 := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp [ntr, this]

lemma qf_eq_trace (M : Mat) (v : Fin d → ℝ) : (M * vecMulVec v v).trace = qf M v := by
  rw [mul_vecMulVec, trace_vecMulVec, qf, dotProduct_comm]

lemma abs_qf_le (M : Mat) {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) : |qf M v| ≤ ‖M‖ := by
  have h1 := dot_mulVec_le M v
  rw [hv, mul_one] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (M *ᵥ v)
  have h3 : ∑ i, v i ^ 2 = 1 := by rw [← hv]; simp [dotProduct, sq]
  have h4 : ∑ i, (M *ᵥ v) i ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by simp [dotProduct, sq]
  rw [h3, h4, one_mul] at h2
  exact abs_le_of_sq_le_sq (h2.trans h1) (norm_nonneg _)

lemma res_facts {A : Mat} (hA : ‖A‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 8) :
    (1 - x • A) * res x A = 1 ∧ res x A * (1 - x • A) = 1 ∧ ‖res x A‖ ≤ 8 / 7 ∧
      ‖res x A - 1‖ ≤ 1 / 7 := by
  have hn : ‖x • A‖ ≤ 1 / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |x| * ‖A‖ ≤ (1 / 8 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  have hu : IsUnit (1 - x • A).det := (Matrix.isUnit_iff_isUnit_det _).1
    (isUnit_one_sub_of_norm_lt_one (by linarith))
  have h1 : (1 - x • A) * res x A = 1 := mul_nonsing_inv _ hu
  have h2 : res x A * (1 - x • A) = 1 := nonsing_inv_mul _ hu
  have e : res x A - 1 = x • A * res x A := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    rw [← h1]; abel
  have h3 : ‖res x A - 1‖ ≤ 1 / 8 * ‖res x A‖ := by
    rw [e]; exact (norm_mul_le _ _).trans (by gcongr)
  have h4 : ‖res x A‖ ≤ ‖res x A - 1‖ + ‖(1 : Mat)‖ := by simpa using norm_add_le (res x A - 1) 1
  have h5 := norm_one_mat_le (d := d)
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- Rank-one update of the resolvent. -/
lemma res_update {A : Mat} (hA : ‖A‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 8) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ v = 1) :
    res x ((1 - vecMulVec v v) * A)
      = res x A - (qf (res x A) v)⁻¹ • (res x A * vecMulVec v v * (res x A - 1)) := by
  obtain ⟨h1, -, -, h4⟩ := res_facts hA hx
  set R := res x A
  set V := vecMulVec v v with hV
  have hr : qf R v ≠ 0 := by
    have h5 := (abs_qf_le (R - 1) hv).trans h4
    have h6 : qf (R - 1) v = qf R v - 1 := by simp [qf, sub_mulVec, hv]
    rw [h6] at h5
    have := (abs_le.1 h5).1
    intro h; rw [h] at this; norm_num at this
  have hxAR : x • A * R = R - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    rw [← h1]; abel
  have hVV : V * V = V := by
    rw [hV, vecMulVec_mul_vecMulVec, hv, one_smul]
  have hVRV : V * R * V = qf R v • V := by
    rw [hV, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, vecMulVec_smul]; rfl
  have e1 : (1 - x • ((1 - V) * A)) = (1 - x • A) + V * (x • A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, smul_sub, Matrix.mul_smul]; abel
  refine Matrix.inv_eq_right_inv ?_
  have e2 : (1 - x • ((1 - V) * A)) * R = 1 + V * (R - 1) := by
    rw [e1, Matrix.add_mul, h1, Matrix.mul_assoc, hxAR]
  have e3 : (1 + V * (R - 1)) * V = qf R v • V := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVRV, hVV]
    abel
  rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, e3,
    Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  abel

lemma res_transpose (x : ℝ) (A : Mat) : (res x A)ᵀ = res x Aᵀ := by
  rw [res, res, transpose_nonsing_inv]; simp

/-- The same for the transposed matrix. -/
lemma res_update' {A : Mat} (hA : ‖A‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 8) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ v = 1) :
    res x ((1 - vecMulVec v v) * A)ᵀ
      = res x Aᵀ - (qf (res x Aᵀ) v)⁻¹ • ((res x Aᵀ - 1) * vecMulVec v v * res x Aᵀ) := by
  have hq : qf (res x A) v = qf (res x Aᵀ) v := by
    rw [← res_transpose, qf, qf, mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  rw [← res_transpose, res_update hA hx hv, transpose_sub, transpose_smul, transpose_mul,
    transpose_mul, transpose_sub, res_transpose, transpose_one, transpose_vecMulVec, hq,
    Matrix.mul_assoc]

lemma trace_update {A : Mat} (hA : ‖A‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 8) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ v = 1) :
    ntr (res x ((1 - vecMulVec v v) * A))
      = ntr (res x A) - (1 / d) * (qf ((res x A - 1) * res x A) v * (qf (res x A) v)⁻¹) := by
  rw [res_update hA hx hv, ntr_sub, ntr_smul, ntr, ntr,
    trace_mul_comm (res x A * vecMulVec v v), ← Matrix.mul_assoc, qf_eq_trace]
  ring

lemma trace_update2 {A : Mat} (hA : ‖A‖ ≤ 1) {x y : ℝ} (hx : |x| ≤ 1 / 8) (hy : |y| ≤ 1 / 8)
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    ntr (res x ((1 - vecMulVec v v) * A) * res y ((1 - vecMulVec v v) * A)ᵀ)
      = ntr (res x A * res y Aᵀ)
        - (1 / d) * (qf ((res x A - 1) * res y Aᵀ * res x A) v * (qf (res x A) v)⁻¹)
        - (1 / d) * (qf (res y Aᵀ * res x A * (res y Aᵀ - 1)) v * (qf (res y Aᵀ) v)⁻¹)
        + (1 / d) * (qf ((res x A - 1) * (res y Aᵀ - 1)) v * qf (res y Aᵀ * res x A) v
            * (qf (res x A) v)⁻¹ * (qf (res y Aᵀ) v)⁻¹) := by
  rw [res_update hA hx hv, res_update' hA hy hv]
  set R := res x A
  set S := res y Aᵀ
  set V := vecMulVec v v with hV
  set r := (qf R v)⁻¹
  set r' := (qf S v)⁻¹
  have t1 : (R * V * (R - 1) * S).trace = qf ((R - 1) * S * R) v := by
    rw [← qf_eq_trace, ← hV, Matrix.mul_assoc (R * V), trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t2 : (R * ((S - 1) * V * S)).trace = qf (S * R * (S - 1)) v := by
    rw [← qf_eq_trace, ← hV, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t3 : (R * V * (R - 1) * ((S - 1) * V * S)).trace
      = qf ((R - 1) * (S - 1)) v * qf (S * R) v := by
    have hVMV : V * ((R - 1) * (S - 1)) * V = qf ((R - 1) * (S - 1)) v • V := by
      rw [hV, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, vecMulVec_smul]; rfl
    have e : R * V * (R - 1) * ((S - 1) * V * S) = R * (V * ((R - 1) * (S - 1)) * V) * S := by
      simp only [Matrix.mul_assoc]
    rw [e, hVMV, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_mul_comm, ← Matrix.mul_assoc,
      hV, qf_eq_trace, smul_eq_mul]
  have e : (R - r • (R * V * (R - 1))) * (S - r' • ((S - 1) * V * S))
      = R * S - r • (R * V * (R - 1) * S) - r' • (R * ((S - 1) * V * S))
        + (r * r') • (R * V * (R - 1) * ((S - 1) * V * S)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm r' r]
    abel
  rw [e, ntr_add, ntr_sub, ntr_sub, ntr_smul, ntr_smul, ntr_smul]
  simp only [ntr]
  rw [t1, t2, t3]
  ring

/-! ### Moving `x` -/

lemma exp_defect {u : ℝ} (hu : |u| ≤ 1) : |1 - Real.exp (-u) - u| ≤ u ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := -u) (by rwa [abs_neg])
  rw [neg_sq] at this
  rwa [show 1 - Real.exp (-u) - u = -(Real.exp (-u) - 1 - -u) by ring, abs_neg]

lemma res_move {A : Mat} (hA : ‖A‖ ≤ 1) {x x' u : ℝ} (hx : |x| ≤ 1 / 8) (hx' : |x'| ≤ 1 / 8)
    (hu : |u| ≤ 1) (h : x = x' * Real.exp (-u)) :
    ‖res x' A - res x A‖ ≤ |u| / 2 ∧
      ‖res x' A - res x A - u • (res x' A * (res x' A - 1))‖ ≤ u ^ 2 / 2 := by
  obtain ⟨-, h2, h3, -⟩ := res_facts hA hx
  obtain ⟨g1, -, g3, g4⟩ := res_facts hA hx'
  set R₀ := res x A
  set R := res x' A
  set η := 1 - Real.exp (-u) with hη
  have hxAR : x' • A * R = R - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul] at g1
    rw [← g1]; abel
  have e : R - R₀ = η • (R₀ * (R - 1)) := by
    have e1 : R₀ * ((1 - x • A) - (1 - x' • A)) * R = R - R₀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, g1, Matrix.mul_one]
    have e2 : (1 - x • A) - (1 - x' • A) = η • (x' • A) := by
      rw [h, hη, smul_smul, sub_sub_sub_cancel_left, ← sub_smul]; congr 1; ring
    rw [← e1, ← hxAR, e2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hd := exp_defect hu
  have hη1 : |η| ≤ 2 * |u| := by
    have h1 : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    calc |η| = |(1 - Real.exp (-u) - u) + u| := by rw [hη]; congr 1; ring
      _ ≤ |1 - Real.exp (-u) - u| + |u| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hP : ‖R₀ * (R - 1)‖ ≤ 8 / 49 := (norm_mul_le _ _).trans (by
    calc ‖R₀‖ * ‖R - 1‖ ≤ (8 / 7 : ℝ) * (1 / 7) := by gcongr
      _ = _ := by norm_num)
  have h5 : ‖R - R₀‖ ≤ |u| / 2 := by
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |η| * ‖R₀ * (R - 1)‖ ≤ 2 * |u| * (8 / 49) := by gcongr
      _ ≤ _ := by linarith [abs_nonneg u]
  refine ⟨h5, ?_⟩
  have e2 : R - R₀ - u • (R * (R - 1)) = (η - u) • (R₀ * (R - 1)) - u • ((R - R₀) * (R - 1)) := by
    rw [sub_smul, ← e, Matrix.sub_mul, smul_sub]; abel
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h6 : ‖(R - R₀) * (R - 1)‖ ≤ |u| / 2 * (1 / 7) := (norm_mul_le _ _).trans (by gcongr)
  have h7 : |η - u| * ‖R₀ * (R - 1)‖ ≤ u ^ 2 * (8 / 49) := by gcongr
  have h8 : |u| * ‖(R - R₀) * (R - 1)‖ ≤ |u| * (|u| / 2 * (1 / 7)) := by gcongr
  have h9 : |u| * (|u| / 2 * (1 / 7)) = u ^ 2 / 14 := by rw [← sq_abs u]; ring
  linarith [sq_nonneg u]

/-- First order effect of moving `x` and `y` on the two traces. -/
lemma move_traces {A : Mat} (hA : ‖A‖ ≤ 1) {x x' u y y' w m : ℝ} (hx : |x| ≤ 1 / 8)
    (hx' : |x'| ≤ 1 / 8) (hu : |u| ≤ m) (h : x = x' * Real.exp (-u)) (hy : |y| ≤ 1 / 8)
    (hy' : |y'| ≤ 1 / 8) (hw : |w| ≤ m) (h' : y = y' * Real.exp (-w)) (hm : m ≤ 1) :
    let R := res x' A
    let S := res y' Aᵀ
    |ntr R - ntr (res x A) - u * ntr (R * (R - 1))| ≤ m ^ 2 ∧
      |ntr R - ntr (res x A)| ≤ m ∧ |ntr S - ntr (res y Aᵀ)| ≤ m ∧
      |ntr (R * S) - ntr (res x A * res y Aᵀ) - u * ntr (R * (R - 1) * S)
        - w * ntr (R * S * (S - 1))| ≤ 2 * m ^ 2 ∧
      |ntr (R * S) - ntr (res x A * res y Aᵀ)| ≤ 2 * m := by
  intro R S
  have hAt : ‖Aᵀ‖ ≤ 1 := by rwa [norm_transpose']
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hu
  obtain ⟨r1, r2⟩ := res_move hA hx hx' (hu.trans hm) h
  obtain ⟨s1, s2⟩ := res_move hAt hy hy' (hw.trans hm) h'
  obtain ⟨-, -, g3, g4⟩ := res_facts hA hx'
  obtain ⟨-, -, k3, k4⟩ := res_facts hAt hy'
  obtain ⟨-, -, k3', -⟩ := res_facts hAt hy
  change ‖R - res x A‖ ≤ _ at r1
  change ‖R - res x A - u • (R * (R - 1))‖ ≤ _ at r2
  change ‖S - res y Aᵀ‖ ≤ _ at s1
  change ‖S - res y Aᵀ - w • (S * (S - 1))‖ ≤ _ at s2
  change ‖R‖ ≤ _ at g3
  change ‖S‖ ≤ _ at k3
  set R₀ := res x A
  set S₀ := res y Aᵀ
  have hu2 : u ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; gcongr
  have hw2 : w ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ntr_sub, ← ntr_smul, ← ntr_sub]
    exact (abs_ntr_le _).trans (by linarith [sq_nonneg m])
  · rw [← ntr_sub]; exact (abs_ntr_le _).trans (by linarith)
  · rw [← ntr_sub]; exact (abs_ntr_le _).trans (by linarith)
  · rw [← ntr_sub, ← ntr_smul, ← ntr_sub, ← ntr_smul, ← ntr_sub]
    refine (abs_ntr_le _).trans ?_
    have e : R * S - R₀ * S₀ - u • (R * (R - 1) * S) - w • (R * S * (S - 1))
        = (R - R₀ - u • (R * (R - 1))) * S + R * (S - S₀ - w • (S * (S - 1)))
          - (R - R₀) * (S - S₀) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc]
      abel
    rw [e]
    have a1 : ‖(R - R₀ - u • (R * (R - 1))) * S‖ ≤ m ^ 2 / 2 * (8 / 7) :=
      (norm_mul_le _ _).trans (by gcongr; exact r2.trans (by linarith))
    have a2 : ‖R * (S - S₀ - w • (S * (S - 1)))‖ ≤ 8 / 7 * (m ^ 2 / 2) :=
      (norm_mul_le _ _).trans (by gcongr; exact s2.trans (by linarith))
    have a3 : ‖(R - R₀) * (S - S₀)‖ ≤ m / 2 * (m / 2) :=
      (norm_mul_le _ _).trans (by gcongr <;> linarith)
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    nlinarith [sq_nonneg m]
  · rw [← ntr_sub]
    refine (abs_ntr_le _).trans ?_
    have e : R * S - R₀ * S₀ = R * (S - S₀) + (R - R₀) * S₀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have a1 : ‖R * (S - S₀)‖ ≤ 8 / 7 * (m / 2) :=
      (norm_mul_le _ _).trans (by gcongr; linarith)
    have a2 : ‖(R - R₀) * S₀‖ ≤ m / 2 * (8 / 7) :=
      (norm_mul_le _ _).trans (by gcongr; linarith)
    refine (norm_add_le _ _).trans ?_
    linarith

end
end B301
