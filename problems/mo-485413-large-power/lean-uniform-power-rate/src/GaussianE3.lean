/-
The probability event (E3) for Gaussian matrices, with an absolute constant, and Lemma 3 and
Corollary 4 with no event assumed.
-/
import Mathlib
import Shift
import Average
import Tails
import GaussianE2Tail

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### The smoothing matrix `(1 + W/β)⁻¹` -/

noncomputable def rQ (β : ℝ) (B : Mat) : Mat := (1 + β⁻¹ • gram B)⁻¹

lemma specFn_smul (B : Mat) (c : ℝ) (f : ℝ → ℝ) : specFn B (fun g => c * f g) = c • specFn B f := by
  have e : (diagonal fun i => c * f ((isHermitian_gram B).eigenvalues i) : Mat)
      = c • diagonal fun i => f ((isHermitian_gram B).eigenvalues i) := by
    rw [← diagonal_smul]; rfl
  simp only [specFn, e, Matrix.mul_smul, Matrix.smul_mul]

lemma rQ_right {β : ℝ} (hβ : 0 < β) (B : Mat) :
    (1 + β⁻¹ • gram B) * specFn B (fun g => 1 / (1 + β⁻¹ * g)) = 1 := by
  have h : (1 : Mat) + β⁻¹ • gram B = specFn B fun g => 1 + β⁻¹ * g := by
    rw [← specFn_add B (fun _ => 1) fun g => β⁻¹ * g, specFn_one, specFn_smul B _ fun g => g,
      specFn_id]
  rw [h, specFn_mul, ← specFn_one B]
  refine specFn_congr B fun x hx => ?_
  have : 0 < 1 + β⁻¹ * x := by positivity
  field_simp

lemma rQ_eq {β : ℝ} (hβ : 0 < β) (B : Mat) : rQ β B = specFn B fun g => 1 / (1 + β⁻¹ * g) :=
  inv_eq_right_inv (rQ_right hβ B)

/-- `x ↦ (1 + W/β)⁻¹`. -/
noncomputable def qx (β : ℝ) (x : Fin d → Fin d → ℝ) : Mat := (1 + β⁻¹ • wmat x)⁻¹

lemma qx_eq (β : ℝ) (x : Fin d → Fin d → ℝ) : qx β x = rQ β ((1 / √d : ℝ) • mat x) := rfl

lemma em_qx (β : ℝ) : EM (qx β : (Fin d → Fin d → ℝ) → Mat) := by
  have hc : Continuous fun x : Fin d → Fin d → ℝ => 1 + β⁻¹ • wmat x := by
    have h : Continuous (wmat : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
      continuous_matrix fun i j => by
        simp only [wmat, gram_scaled, dotProduct]
        fun_prop
    have h' : Continuous fun x : Fin d → Fin d → ℝ => β⁻¹ • wmat x := h.const_smul β⁻¹
    exact continuous_const.add h'
  intro i j
  simp only [qx, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hc.matrix_det.measurable.inv.mul
    (hc.matrix_adjugate.matrix_elem i j).measurable

lemma qx_act {β : ℝ} (hβ : 0 < β) (V : Mat) (hV : V * Vᵀ = 1) (x : Fin d → Fin d → ℝ) :
    qx β (act V x) = V * qx β x * Vᵀ := by
  have h := rQ_right hβ ((1 / √d : ℝ) • mat x)
  rw [← rQ_eq hβ, ← qx_eq] at h
  change (1 + β⁻¹ • wmat x) * qx β x = 1 at h
  refine inv_eq_right_inv ?_
  have e : (1 : Mat) + β⁻¹ • wmat (act V x) = V * (1 + β⁻¹ • wmat x) * Vᵀ := by
    rw [wmat_act, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e]
  calc _ = V * (1 + β⁻¹ • wmat x) * (Vᵀ * V) * qx β x * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * ((1 + β⁻¹ • wmat x) * qx β x) * Vᵀ := by
        rw [mul_eq_one_comm.1 hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, hV]

/-! ### Its Hilbert–Schmidt norm on (E2) -/

lemma sum_tail (k : ℕ) (hk : 1 ≤ k) :
    ∑ j : Fin d, (if (j : ℕ) + 1 < k then (1 : ℝ) else 12000 * (k : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹)
      ≤ 24001 * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j + 1 < k then (1 : ℝ)
    else 12000 * (k : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹) d, Finset.sum_ite, ← Finset.mul_sum]
  have h1 : ∑ _j ∈ (Finset.range d).filter (fun j => j + 1 < k), (1 : ℝ) ≤ k := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range d).filter (fun j => j + 1 < k) ⊆ Finset.range k := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 : ∑ j ∈ (Finset.range d).filter (fun j => ¬ j + 1 < k), (((j : ℝ) + 1) ^ 2)⁻¹ ≤ (2 : ℝ) / (k : ℝ) := by
    have e : ∑ j ∈ (Finset.range d).filter (fun j => ¬ j + 1 < k), (((j : ℝ) + 1) ^ 2)⁻¹
        = ∑ i ∈ ((Finset.range d).filter (fun j => ¬ j + 1 < k)).image (fun j : ℕ => j + 1),
          (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.succ_injective h)]
      exact Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [e]
    have h3 := sum_Ioo_inv_sq_le (α := ℝ) (k - 1) (d + 1)
    have h4 : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
    rw [h4] at h3
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => by positivity).trans h3
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    omega
  have h5 : 12000 * (k : ℝ) ^ 2 * (2 / k) = 24000 * k := by field_simp; norm_num
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 12000 * (k : ℝ) ^ 2)
  linarith

lemma frobSq_rQ_le (hd : 0 < d) (X : Mat) {K : ℝ} (h2 : EventE2 K (1 / 12000) X) (k : ℕ)
    (hk : 1 ≤ k) (hK : K ≤ k) :
    frobSq (rQ ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) ((1 / √d : ℝ) • X)) ≤ 24001 * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set β := (k : ℝ) ^ 2 / (d : ℝ) ^ 2 with hβd
  have hβ : 0 < β := by positivity
  set B := (1 / √d : ℝ) • X
  rw [rQ_eq hβ, frobSq_eq_trace, specFn_transpose, specFn_mul, trace_specFn]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_tail k hk)
  have hg : 0 ≤ gEig B j := gEig_nonneg B j
  set h := 1 / (1 + β⁻¹ * gEig B j) with hh
  have hp : 0 < 1 + β⁻¹ * gEig B j := by positivity
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by
    rw [hh, div_le_one hp]; linarith [mul_nonneg (inv_nonneg.2 hβ.le) hg]
  have hhh : h * h ≤ h := mul_le_of_le_one_left h0 h1
  split_ifs with hj
  · linarith
  · refine hhh.trans ?_
    have hjk : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast not_lt.1 hj
    have h3 := h2 j (hK.trans hjk)
    have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [hh, div_le_iff₀ hp]
    have h4 : 12000 * (k : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹
        * (β⁻¹ * (1 / 12000 * ((j : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2)) = 1 := by
      rw [hβd]; field_simp
    have h5 : 12000 * (k : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹
        * (β⁻¹ * (1 / 12000 * ((j : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2))
        ≤ 12000 * (k : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹ * (β⁻¹ * gEig B j) := by gcongr
    have h6 : 0 ≤ 12000 * (k : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹ := by positivity
    linarith

/-! ### One scale `k` -/

noncomputable def cL : ℝ := 1 / 17600000000
noncomputable def AL : ℝ := 1 + CAbs
noncomputable def KL : ℝ := (AL ^ 2 + 2) / cL

lemma CAbs_pos : 0 < CAbs := by unfold CAbs; have := cAbs_pos; positivity

lemma KL_pos : 0 < KL := by unfold KL cL; positivity

/-- The bad event at scale `k`. -/
def BadK (k : ℕ) (X : Mat) : Prop :=
  ‖X‖ ^ 2 ≤ 5 * d ∧ EventE2 (8 * Real.log d) (1 / 12000) X ∧
    KL * √(k / d) < ‖lowProj ((1 / √d : ℝ) • X) (CAbs * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2))
      * (sig d ⊙ gram ((1 / √d : ℝ) • X))
      * lowProj ((1 / √d : ℝ) • X) (CAbs * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2))‖

/-- A large low block gives a large truncated average. -/
lemma badK_lower (hd : 0 < d) {k : ℕ} (hk : 8 * Real.log d ≤ k) (hk1 : 1 ≤ k)
    (x : Fin d → Fin d → ℝ) (hx : BadK k (mat x)) :
    let β := (k : ℝ) ^ 2 / (d : ℝ) ^ 2
    1 / 4 * ex (2 * k) ≤ ∫⁻ z in qball (qx β x) (1600000 * k), ∫⁻ z' in qball (qx β x) (1600000 * k),
        ex (cL * √(d / k) * ((qx β x *ᵥ z) ⬝ᵥ (sig d ⊙ wmat x) *ᵥ (qx β x *ᵥ z'))) ∂gv d ∂gv d := by
  intro β
  obtain ⟨-, h2, h3⟩ := hx
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 < β := by positivity
  set B := (1 / √d : ℝ) • mat x with hB
  set r := CAbs * β with hr
  set M := sig d ⊙ wmat x with hM
  obtain ⟨u, v, hu, hv, huv⟩ := exists_bilinear_witness _
    (mul_nonneg KL_pos.le (Real.sqrt_nonneg _)) h3
  set s := u.ofLp ⬝ᵥ ((lowProj B r * M * lowProj B r) *ᵥ v.ofLp) with hs
  have huv' : KL * √(k / d) < s := huv
  have hun : ∀ w : Eu d, ‖w‖ = 1 → w.ofLp ⬝ᵥ w.ofLp = 1 := fun w hw => by
    rw [← inner_dot, real_inner_self_eq_norm_sq, hw, one_pow]
  -- lift through the smoothing matrix
  set Y : Mat := specFn B fun g => if g ≤ r then 1 + β⁻¹ * g else 0 with hY
  have hA0 : 0 ≤ AL := by unfold AL; linarith [CAbs_pos]
  have hYn : ‖Y‖ ≤ AL := by
    refine norm_specFn_le B hA0 fun g hg => ?_
    split_ifs with h
    · have h5 : β⁻¹ * g ≤ CAbs := by
        rw [inv_mul_le_iff₀ hβ, mul_comm]; exact h
      rw [abs_of_nonneg (by positivity)]; unfold AL; linarith
    · simpa using hA0
  have hQY : qx β x * Y = lowProj B r := by
    rw [qx_eq, rQ_eq hβ, hY, specFn_mul, lowProj]
    refine specFn_congr _ fun g hg => ?_
    have : 0 < 1 + β⁻¹ * g := by positivity
    split_ifs
    · field_simp
    · simp
  set a : Eu d → Fin d → ℝ := fun w => √k • (Y *ᵥ w.ofLp) with ha
  have hsk : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk0.le
  have haa : ∀ w : Eu d, ‖w‖ = 1 → a w ⬝ᵥ a w ≤ k * AL ^ 2 := by
    intro w hw
    have h4 := dot_mulVec_le Y w.ofLp
    rw [hun w hw, mul_one] at h4
    simp only [ha, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, hsk]
    exact mul_le_mul_of_nonneg_left (h4.trans (pow_le_pow_left₀ (norm_nonneg _) hYn 2)) hk0.le
  have hQa : ∀ w : Eu d, qx β x *ᵥ a w = √k • (lowProj B r *ᵥ w.ofLp) := by
    intro w
    rw [ha]; simp only [mulVec_smul, mulVec_mulVec, hQY]
  have hQaa : ∀ w : Eu d, ‖w‖ = 1 → (qx β x *ᵥ a w) ⬝ᵥ (qx β x *ᵥ a w) ≤ 1600000 * (k : ℝ) / 4 := by
    intro w hw
    have h4 := dot_mulVec_le (lowProj B r) w.ofLp
    rw [hun w hw, mul_one] at h4
    have h5 := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_lowProj_le B r)
    rw [hQa]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, hsk]
    nlinarith [mul_le_mul_of_nonneg_left (h4.trans h5) hk0.le]
  have hhalf : 1 / 2 ≤ gv d (qball (qx β x) (1600000 * (k : ℝ) / 4)) := by
    refine qball_half _ (by positivity) ?_
    have := frobSq_rQ_le hd (mat x) h2 k hk1 hk
    rw [qx_eq]
    linarith
  have key := bilinear_lower (qx β x) M (cL * √(d / k)) (a u) (a v) (hQaa u hu) (hQaa v hv) hhalf
  refine le_trans (mul_le_mul_right (ex_mono ?_) _) key
  have e1 : (qx β x *ᵥ a u) ⬝ᵥ M *ᵥ (qx β x *ᵥ a v) = k * s := by
    rw [hQa, hQa, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsk, hs, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_transpose (lowProj B r)]
    rw [show (lowProj B r)ᵀ = lowProj B r from specFn_transpose _ _]
  have hc : 0 < cL := by unfold cL; norm_num
  have e2 : √(d / k : ℝ) * √(k / d) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hk0.ne', div_self hd0.ne', Real.sqrt_one]
  have h6 : (AL ^ 2 + 2) * k ≤ cL * √(d / k) * (k * s) := by
    calc (AL ^ 2 + 2) * k = cL * KL * k * (√(d / k : ℝ) * √(k / d)) := by
          rw [e2, KL]; field_simp
      _ = cL * √(d / k) * (k * (KL * √(k / d))) := by ring
      _ ≤ _ := by gcongr
  rw [e1]
  nlinarith [haa u hu, haa v hv]

theorem badK_tail (hd : 88000 ≤ d) {k : ℕ} (hk : 8 * Real.log d ≤ k) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    colLaw d {x | BadK k (mat x)} ≤ ENNReal.ofReal (16 * Real.exp (-k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  set β := (k : ℝ) ^ 2 / (d : ℝ) ^ 2 with hβd
  have hβ : 0 < β := by positivity
  obtain ⟨I, hIm, hI, hIle⟩ := avg_fun (R := 1600000 * k) hd (em_qx β) (fun V hV x => qx_act hβ V hV x)
    (by positivity) (cL * √(d / k))
  set a : ℝ := 2600 * (cL * √(d / k)) ^ 2 * (1600000 * k) ^ 2 / d with had
  have ha : a = 2600 / 121000000 * k := by
    rw [had, mul_pow, Real.sq_sqrt (by positivity), cL]; field_simp; norm_num
  have h1 : ∫⁻ x, I x ∂colLaw d ≤ 4 * ex k := by
    refine hIle.trans ?_
    have e : ∀ x : Fin d → Fin d → ℝ, 2 * ex (a * (‖sig d ⊙ wmat x‖ ^ 2 + 25))
        = 2 * ex (25 * a) * ex (a * ‖sig d ⊙ wmat x‖ ^ 2) := by
      intro x; rw [mul_assoc, ← ex_add]; congr 2; ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) (ex_ne_top _))]
    have h2 := sig_sq_mgf (d := d) (by omega) (a := a) (by rw [ha]; positivity) (by rw [ha]; linarith)
    calc _ ≤ 2 * ex (25 * a) * (2 * ex (43008 * a)) := mul_le_mul_right h2 _
      _ = 4 * ex (43033 * a) := by
          rw [show (43033 : ℝ) * a = 25 * a + 43008 * a by ring, ex_add]
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ring
      _ ≤ _ := by
          refine mul_le_mul_right (ex_mono ?_) _
          rw [ha]; linarith
  have h2 : 1 / 4 * ex (2 * k) * colLaw d {x | BadK k (mat x)} ≤ 4 * ex k := by
    refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _)
      ((mul_meas_ge_le_lintegral hIm (1 / 4 * ex (2 * k))).trans h1)
    change 1 / 4 * ex (2 * k) ≤ I x
    rw [hI x hx.1]
    exact badK_lower (by omega) hk hk1 x hx
  have h3 : (4 * ex (-(2 * k))) * (1 / 4 * ex (2 * k)) = 1 := by
    calc _ = (4 * (1 / 4)) * (ex (-(2 * k)) * ex (2 * k)) := by ring
      _ = 1 := by
        rw [← ex_add, neg_add_cancel, ex_zero, mul_one, one_div,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc colLaw d {x | BadK k (mat x)}
      = (4 * ex (-(2 * k))) * (1 / 4 * ex (2 * k) * colLaw d {x | BadK k (mat x)}) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ (4 * ex (-(2 * k))) * (4 * ex k) := mul_le_mul_right h2 _
    _ = 16 * ex (-k) := by
        rw [show -(k : ℝ) = -(2 * k) + k by ring, ex_add, show (16 : ℝ≥0∞) = 4 * 4 by norm_num]; ring
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ex]

/-! ### Assembly -/

/-- The absolute constant in (E3). -/
noncomputable def KE3 : ℝ := 24 + 3 * KL + 41 * √(9 / (√cAbs / 40))

lemma KE3_nonneg : 0 ≤ KE3 := by have := KL_pos; unfold KE3; positivity

lemma lowProj_mul (B : Mat) {r r' : ℝ} (k : Fin d) (hk : lowCount B r ≤ (k : ℕ) + 1)
    (hr' : gEig B k ≤ r') : lowProj B r * lowProj B r' = lowProj B r := by
  rw [lowProj, lowProj, specFn_mul]
  refine specFn_congr' B fun i => ?_
  obtain ⟨j, hj⟩ := eigenvalues_eq_gEig B i
  rw [hj]
  by_cases h : gEig B j ≤ r
  · have h1 : (j : ℕ) + 1 ≤ lowCount B r := by
      rw [← Fin.card_Iic j]
      refine Finset.card_le_card fun i hi => ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (gEig_mono B (Finset.mem_Iic.1 hi)).trans h⟩
    have h2 : gEig B j ≤ r' := (gEig_mono B (by simp only [Fin.le_def]; omega)).trans hr'
    simp [h, h2]
  · simp [h]

/-- Deterministic part. -/
lemma eventE3_of (hd : 88000 ≤ d) (X : Mat) (h1 : EventE1 41 X) (h2 : EntryEvent X)
    (h3 : EventE2 (8 * Real.log d) (1 / 12000) X)
    (h4 : ∀ k : Fin d, 8 * Real.log d ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
      gEig ((1 / √d : ℝ) • X) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2)
    (h5 : ∀ k : Fin d, 8 * Real.log d ≤ (k : ℝ) + 1 → ¬ BadK ((k : ℕ) + 1) X) :
    EventE3 ((1 / √d : ℝ) • X) KE3 := by
  intro r r'
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set B := (1 / √d : ℝ) • X with hB
  set L := Real.log d with hLd
  have hL : 1 ≤ L := by
    rw [hLd, Real.le_log_iff_exp_le hd0]; linarith [Real.exp_one_lt_d9]
  set m := max (lowCount B r) (lowCount B r') with hm
  have hmc : (max (lowCount B r : ℝ) (lowCount B r')) = (m : ℝ) := by rw [hm, Nat.cast_max]
  rw [hmc]
  set q := √(((m : ℝ) + L) / d) with hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set k := max ⌈8 * L⌉₊ m with hk
  have hkL : 8 * L ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkm : m ≤ k := le_max_right _ _
  have hk9 : (k : ℝ) ≤ 9 * (m + L) := by
    have e1 : (⌈8 * L⌉₊ : ℝ) < 8 * L + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [hk, Nat.cast_max]
    exact max_le (by linarith) (by linarith)
  have hP := norm_lowProj_le B r
  have hP' := norm_lowProj_le B r'
  have hsand : ∀ M : Mat, ‖lowProj B r * M * lowProj B r'‖ ≤ ‖M‖ := fun M => by
    calc _ ≤ ‖lowProj B r‖ * ‖M‖ * ‖lowProj B r'‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖M‖ * 1 := by gcongr
      _ = _ := by ring
  have hc1 : 0 < √cAbs / 40 := by have := Real.sqrt_pos.2 cAbs_pos; positivity
  have hKL := KL_pos
  have hsq : √(k / d : ℝ) ≤ 3 * q := by
    rw [hq, show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc]; gcongr
  by_cases hkc : (k : ℝ) ≤ √cAbs / 40 * d
  · have hcd : √cAbs / 40 * d ≤ d := by
      refine mul_le_of_le_one_left hd0.le ?_
      have := Real.sqrt_le_one.2 cAbs_le_one
      linarith
    have hkd : k ≤ d := by exact_mod_cast hkc.trans hcd
    let j : Fin d := ⟨k - 1, by omega⟩
    have hj : (j : ℕ) + 1 = k := Nat.sub_add_cancel hk1
    have hj' : ((j : ℕ) : ℝ) + 1 = k := by exact_mod_cast hj
    have h6 := h4 j (by rw [hj']; exact hkL) (by rw [hj']; exact hkc)
    have h7 := h5 j (by rw [hj']; exact hkL)
    rw [hj'] at h6
    rw [hj] at h7
    set ρ := CAbs * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) with hρ
    have h6' : gEig B j ≤ ρ := by rw [hρ, ← mul_div_assoc]; exact h6
    have hXn : ‖X‖ ^ 2 ≤ 5 * d := by
      have h8 := h1.1
      rw [gram, ← norm_sq_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt hd0.le, one_pow, one_div, inv_mul_le_iff₀ hd0] at h8
      linarith
    have h8 : ‖lowProj B ρ * (sig d ⊙ gram B) * lowProj B ρ‖ ≤ KL * √(k / d) :=
      not_lt.1 fun h => h7 ⟨hXn, h3, h⟩
    have p1 : lowProj B r * lowProj B ρ = lowProj B r :=
      lowProj_mul B j (by rw [hj]; exact (le_max_left _ _).trans hkm) h6'
    have p2 : lowProj B ρ * lowProj B r' = lowProj B r' := by
      have := congrArg transpose (lowProj_mul B (r := r') j
        (by rw [hj]; exact (le_max_right _ _).trans hkm) h6')
      rw [transpose_mul] at this
      simpa only [lowProj, specFn_transpose] using this
    have h9 : ‖lowProj B r * (sig d ⊙ gram B) * lowProj B r'‖ ≤ KL * √(k / d) := by
      have e : lowProj B r * (sig d ⊙ gram B) * lowProj B r'
          = lowProj B r * (lowProj B ρ * (sig d ⊙ gram B) * lowProj B ρ) * lowProj B r' := by
        calc _ = (lowProj B r * lowProj B ρ) * (sig d ⊙ gram B) * (lowProj B ρ * lowProj B r') := by
              rw [p1, p2]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e]
      exact (hsand _).trans h8
    set t := 6 * √(L / d) with ht
    have ht0 : 0 ≤ t := by positivity
    have htq : t ≤ 6 * q := by
      rw [ht, hq]; gcongr; linarith
    have n1 : ‖delta B - 1‖ ≤ t := by
      have e : delta B - 1 = diagonal fun i => gram B i i - 1 := by
        rw [delta, ← diagonal_one, diagonal_sub]
      rw [e, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ht0]
      intro i
      have := h2 i i
      rwa [one_apply_eq] at this
    have n2 : ‖midS (gram B)‖ ≤ 3 * t := midS_norm _ ht0 fun a b hab => by
      have := h2 a b
      rwa [one_apply_ne hab, sub_zero] at this
    have e : lowProj B r * tmat B * lowProj B r' = lowProj B r * (delta B - 1) * lowProj B r'
        + lowProj B r * (sig d ⊙ gram B) * lowProj B r'
        + lowProj B r * midS (gram B) * lowProj B r' := by
      rw [tmat, skew_eq]; simp only [Matrix.mul_add, Matrix.add_mul, add_assoc]
    rw [e]
    have h10 := (norm_add_le _ _).trans (add_le_add (norm_add_le
      (lowProj B r * (delta B - 1) * lowProj B r') (lowProj B r * (sig d ⊙ gram B) * lowProj B r'))
      (le_refl ‖lowProj B r * midS (gram B) * lowProj B r'‖))
    refine h10.trans ?_
    have h11 := (hsand (delta B - 1)).trans n1
    have h12 := (hsand (midS (gram B))).trans n2
    have h13 : KL * √(k / d : ℝ) ≤ KL * (3 * q) := by gcongr
    have h14 : 0 ≤ 41 * √(9 / (√cAbs / 40)) * q := by positivity
    rw [KE3]
    linarith
  · have h6 : ‖lowProj B r * tmat B * lowProj B r'‖ ≤ 41 := (hsand _).trans h1.2.1
    refine h6.trans ?_
    have h7 : 1 ≤ √(9 / (√cAbs / 40)) * q := by
      rw [hq, ← Real.sqrt_mul (by positivity)]
      refine Real.one_le_sqrt.2 ?_
      rw [div_mul_div_comm, one_le_div (by positivity)]
      linarith [not_le.1 hkc]
    have h8 : 0 ≤ (24 + 3 * KL) * q := by positivity
    rw [KE3]
    nlinarith

section RandomMatrix
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma num_small (hd : 88000 ≤ d) : Real.exp (-(d / 200 : ℝ)) ≤ 1 / (d : ℝ) ^ 2 := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have h1 := Real.add_one_le_exp (d / 1200 : ℝ)
  have h2 : Real.exp (d / 200 : ℝ) = Real.exp (d / 1200) ^ 6 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (d / 1200 : ℝ) ^ 6 ≤ Real.exp (d / 1200) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 6
  have h4 : (73 : ℝ) ^ 4 ≤ (d / 1200 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [h2]
  refine le_trans ?_ h3
  have h5 : (d / 1200 : ℝ) ^ 6 = (d / 1200) ^ 4 * (d / 1200) ^ 2 := by ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (d / 1200 : ℝ))
  nlinarith [sq_nonneg (d : ℝ)]

lemma log_small (hd : 88000 ≤ d) : 36 * Real.log d ≤ d := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.log_le_sub_one_of_pos (x := √d) (Real.sqrt_pos.2 (by linarith))
  rw [Real.log_sqrt (by linarith)] at h1
  have h2 : 72 ≤ √(d : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ d)]

/-- **(E3) for Gaussian matrices.**  For `d ≥ 88000`, with an absolute constant, (E3) holds
outside probability `28/d²`. -/
theorem gaussian_E3 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 88000 ≤ d) :
    P {ω | ¬ EventE3 ((1 / √d : ℝ) • X ω) KE3} ≤ ENNReal.ofReal (28 / (d : ℝ) ^ 2) := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set L := Real.log d with hL
  have hexp : Real.exp (-(8 * L)) = 1 / (d : ℝ) ^ 8 := by
    rw [Real.exp_neg, one_div, show (8 : ℝ) * L = ((8 : ℕ) : ℝ) * L by norm_num,
      Real.exp_nat_mul, Real.exp_log hd0]
  set S1 := {ω | ¬ EventE1 41 (X ω)}
  set S2 := {ω | ¬ EntryEvent (X ω)}
  set S3 := {ω | ¬ EventE2 (8 * L) (1 / 12000) (X ω)}
  set S4 := {ω | ¬ ∀ k : Fin d, 8 * L ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
        gEig ((1 / √d : ℝ) • X ω) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
  set S5 : Fin d → Set Ω := fun k =>
    {ω | 8 * L ≤ (k : ℝ) + 1 ∧ BadK ((k : ℕ) + 1) (X ω)} with hS5
  have hsub : {ω | ¬ EventE3 ((1 / √d : ℝ) • X ω) KE3} ⊆ S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ ⋃ k, S5 k))) := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    obtain ⟨a1, a2, a3, a4, a5⟩ := hn
    exact hω (eventE3_of hd (X ω) (not_not.1 a1) (not_not.1 a2) (not_not.1 a3) (not_not.1 a4)
      fun k hk hb => a5 k ⟨hk, hb⟩)
  have b1 : P S1 ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) :=
    (gaussian_E1 hX (by omega)).trans (ENNReal.ofReal_le_ofReal (by
      have := num_small hd
      calc _ ≤ 5 * (1 / (d : ℝ) ^ 2) := by gcongr
        _ = _ := by ring))
  have b2 : P S2 ≤ ENNReal.ofReal (4 / (d : ℝ) ^ 2) :=
    (gaussian_transfer hX EntryEvent).trans (entries_colLaw (by omega) (log_small hd))
  have b3 : P S3 ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 2) :=
    (gaussian_E2 hX (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal (by
      gcongr
      · linarith
      · norm_num))
  have b4 : P S4 ≤ ENNReal.ofReal (2 / (d : ℝ) ^ 2) :=
    (gaussian_gk_upper_all hX (8 * L)).trans (ENNReal.ofReal_le_ofReal (by
      rw [hexp, mul_one_div]
      gcongr
      · linarith
      · norm_num))
  have b5 : ∀ k, P (S5 k) ≤ ENNReal.ofReal (16 / (d : ℝ) ^ 8) := by
    intro k
    by_cases hk : 8 * L ≤ (k : ℝ) + 1
    · have hk' : 8 * L ≤ (((k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; exact hk
      have h1 := gaussian_transfer hX fun M => ¬ BadK ((k : ℕ) + 1) M
      simp only [not_not] at h1
      refine (measure_mono fun ω hω => hω.2).trans (h1.trans
        ((badK_tail hd hk' (by omega) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)))
      calc _ ≤ 16 * Real.exp (-(8 * L)) := by gcongr
        _ = _ := by rw [hexp, mul_one_div]
    · have : S5 k = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hk hω.1
      rw [this]; simp
  have b6 : P (⋃ k, S5 k) ≤ ENNReal.ofReal (16 / (d : ℝ) ^ 2) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => b5 k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hd0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  calc _ ≤ P S1 + (P S2 + (P S3 + (P S4 + P (⋃ k, S5 k)))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
          ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))))))
    _ ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) + (ENNReal.ofReal (4 / (d : ℝ) ^ 2)
        + (ENNReal.ofReal (1 / (d : ℝ) ^ 2) + (ENNReal.ofReal (2 / (d : ℝ) ^ 2)
          + ENNReal.ofReal (16 / (d : ℝ) ^ 2)))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Lemma 3 and Corollary 4 for Gaussian matrices, no event assumed.** -/
theorem gaussian_comparison {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 88000 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    P {ω | ¬ (
        let c := ε ^ 4 / (64 * Real.exp 8)
        let a : Fin d → ℝ := fun k =>
          (1 - gEig ((1 / √d : ℝ) • X ω) k) / (1 + gEig ((1 / √d : ℝ) • X ω) k)
        (∀ s : ℕ, 1 ≤ s → ‖projProduct (X ω) ^ s - symA ((1 / √d : ℝ) • X ω)ᵀ ^ s‖
          ≤ theta d 0 c 41 KE3 s) ∧
        ∀ s : ℕ, 4 ≤ s →
          |(projProduct (X ω) ^ s).trace - ∑ k, a k ^ s|
            ≤ 2 * theta d 0 c 41 KE3 (s / 2) * (6 * √2 * 47 / √c * (d / √s)) ∧
          |frobSq (projProduct (X ω) ^ s) - ∑ k, a k ^ (2 * s)|
            ≤ 4 * theta d 0 c 41 KE3 (s / 2) * (6 * √2 * 47 / √c * (d / √s)))}
      ≤ ENNReal.ofReal (28 / (d : ℝ) ^ 2 + (5 * Real.exp (-(d / 200 : ℝ)) + ε)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add (gaussian_E3 hX hd)
    (gaussian_comparison_of_E3 hX (by omega) hε hε1))
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  by_contra hn
  rw [Set.mem_union, not_or] at hn
  exact hω (not_not.1 hn.2 KE3 KE3_nonneg (not_not.1 hn.1))

end RandomMatrix

end B301

#print axioms B301.gaussian_E3
#print axioms B301.gaussian_comparison
