import TCHSH.Chart
/-! Where the determinant vanishes: value and first derivatives, from the known zero vector. -/
open Matrix Real Finset
noncomputable section
namespace TCHSH

/-! ### a determinant with a known zero vector -/
theorem hasDerivAt_m2 {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {B' : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) 0) (i j k l : Fin 4) :
    HasDerivAt (fun t => m2 (B t) i j k l) (B' i k * B 0 j l + B 0 i k * B' j l - (B' i l * B 0 j k + B 0 i l * B' j k)) 0 :=
  ((h i k).mul (h j l)).sub ((h i l).mul (h j k))
theorem det_deriv_aux {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {B' : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) 0)
    (hr : ∀ j, B 0 0 j = 0) (hc : ∀ i, B 0 i 0 = 0) (h0 : B' 0 0 = 0) : (B 0).det = 0 ∧ HasDerivAt (fun t => (B t).det) 0 0 := by
  constructor
  · exact Matrix.det_eq_zero_of_row_eq_zero 0 hr
  have e : (fun t => (B t).det) = fun t => lap (m2 (B t)) (m2 (B t)) := by funext t; exact det_lap0 _
  rw [e]; unfold lap
  have H := hasDerivAt_m2 h
  have K := (((((H 0 1 0 1).mul (H 2 3 2 3)).sub ((H 0 1 0 2).mul (H 2 3 1 3))).add ((H 0 1 0 3).mul (H 2 3 1 2))).add ((H 0 1 1 2).mul (H 2 3 0 3))).sub
    ((H 0 1 1 3).mul (H 2 3 0 2)) |>.add ((H 0 1 2 3).mul (H 2 3 0 1))
  convert K using 1
  simp only [m2, hr, hc, h0]; ring
theorem det_deriv {F : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {F' : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) 0)
    (hs : ∀ i j, F 0 i j = F 0 j i) (ψ : Fin 4 → ℝ) (hψ : ψ 0 ≠ 0) (h0 : ∀ i, ∑ j, F 0 i j * ψ j = 0) (h1 : ∑ i, ∑ j, ψ i * F' i j * ψ j = 0) :
    (F 0).det = 0 ∧ HasDerivAt (fun t => (F t).det) 0 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin 4) (Fin 4) ℝ, P = !![ψ 0, 0, 0, 0; ψ 1, 1, 0, 0; ψ 2, 0, 1, 0; ψ 3, 0, 0, 1] := ⟨_, rfl⟩
  have dP : P.det = ψ 0 := by rw [hP, det_lap0]; simp [lap, m2]
  have hd : ∀ i j, HasDerivAt (fun t => (Pᵀ * F t * P) i j) ((Pᵀ * F' * P) i j) 0 := by
    intro i j
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ => (h l k).const_mul (Pᵀ i l)).mul_const _
  have c0 : ∀ i, (F 0 * P) i 0 = 0 := by
    intro i; rw [Matrix.mul_apply]; refine Eq.trans ?_ (h0 i); refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [hP]; fin_cases j <;> rfl
  have hc : ∀ i, (Pᵀ * F 0 * P) i 0 = 0 := by
    intro i; rw [Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ => by rw [c0, mul_zero]
  have hsym : (Pᵀ * F 0 * P)ᵀ = Pᵀ * F 0 * P := by
    have : (F 0)ᵀ = F 0 := by ext i j; exact hs j i
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, this, Matrix.mul_assoc]
  have hr : ∀ j, (Pᵀ * F 0 * P) 0 j = 0 := fun j => by rw [← hsym]; exact hc j
  have h00 : (Pᵀ * F' * P) 0 0 = 0 := by
    refine Eq.trans ?_ h1; simp [Matrix.mul_apply, Fin.sum_univ_succ, hP]; ring
  obtain ⟨k1, k2⟩ := det_deriv_aux (B := fun t => Pᵀ * F t * P) hd hr hc h00
  have e : ∀ t, (Pᵀ * F t * P).det = ψ 0 ^ 2 * (F t).det := by intro t; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, dP]; ring
  have p2 : ψ 0 ^ 2 ≠ 0 := pow_ne_zero 2 hψ
  constructor
  · have := k1; simp only [e] at this; exact (mul_eq_zero.mp this).resolve_left p2
  · simp only [e] at k2
    have k3 := k2.const_mul (ψ 0 ^ 2)⁻¹
    rw [mul_zero] at k3; refine k3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    field_simp

/-- a function with quadratic remainder whose multiple has zero value and derivative has no constant or linear part -/
theorem lin_zero {f G : ℝ → ℝ} {l0 l1 D c C : ℝ} (hD : 0 < D) (hc : 0 < c) (hf : ∀ t ∈ Set.Icc 0 D, ∃ a, f t = l0 + t * l1 + t ^ 2 * a ∧ |a| ≤ C)
    (hG : ∀ t ∈ Set.Icc 0 D, G t = c * f t) (h0 : G 0 = 0) (h1 : HasDerivAt G 0 0) : l0 = 0 ∧ l1 = 0 := by
  have e0 : l0 = 0 := by
    obtain ⟨a, ha, -⟩ := hf 0 ⟨le_rfl, hD.le⟩
    have := hG 0 ⟨le_rfl, hD.le⟩
    rw [h0, ha] at this; simp at this; exact this.resolve_left hc.ne'
  refine ⟨e0, ?_⟩
  by_contra hl
  have hl' := abs_pos.mpr hl
  have hC : 0 ≤ C := by obtain ⟨a, -, ha⟩ := hf 0 ⟨le_rfl, hD.le⟩; exact (abs_nonneg _).trans ha
  have h2 := (hasDerivAt_iff_isLittleO.mp h1).def (show 0 < c * |l1| / 4 by positivity)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp h2
  obtain ⟨t, ht⟩ : ∃ t, t = min (min (r / 2) D) (|l1| / (4 * (C + 1))) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min (lt_min (by linarith) hD) (by positivity)
  have t1 : t ≤ r / 2 := ht ▸ (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ D := ht ▸ (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ |l1| / (4 * (C + 1)) := ht ▸ min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at t3
  have h4 := h3 (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos t0]; linarith)
  obtain ⟨a, ha, hac⟩ := hf t ⟨t0.le, t2⟩
  simp only [h0, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs, hG t ⟨t0.le, t2⟩, ha, e0, zero_add] at h4
  rw [show c * (t * l1 + t ^ 2 * a) = (c * t) * (l1 + t * a) by ring, abs_mul, abs_of_pos (mul_pos hc t0), abs_of_pos t0] at h4
  have h5 : |l1 + t * a| ≤ |l1| / 4 := by
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) (mul_pos hc t0); ring
  have h6 : |t * a| ≤ |l1| / 4 := by
    rw [abs_mul, abs_of_pos t0]; nlinarith [mul_le_mul_of_nonneg_left hac t0.le]
  have h7 : |l1| ≤ |l1 + t * a| + |t * a| := by
    calc |l1| = |l1 + t * a - t * a| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

/-! ### the family of matrices -/
/-- the operator as a real matrix, for any trigonometric values and dephasing strengths -/
def FF (p ca sa cb sb ga gb : ℝ) (L : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  s (Real.cos p * 2) • matM (Real.cos p * 2) (√(Real.cos p ^ 2 + 1) * (2 * √2)) ca sa cb sb
    - matK (1 / √2) (Real.cos p * (√(Real.cos p ^ 2 + 1))⁻¹ * √2) (Real.sin p * (√(Real.cos p ^ 2 + 1))⁻¹) ga gb L

theorem det_FF {t ca sa cb sb ga gb first : ℝ} {L : Bool} (h0 : 0 < t) (h1 : t ≤ π / 2) (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1)
    (hf : first * (Real.sin t ^ 2 / 2) ^ 2 = (2 * ca * sa) ^ 2 * (sb ^ 2 - Real.sin t ^ 2 / 2) ^ 2
      + (1 - (2 * ca * sa) ^ 2) * (Real.sin t ^ 2 / 2) ^ 2) :
    (FF t ca sa cb sb ga gb L).det = s (Real.cos t * 2) ^ 3 * coreV ca sa (2 * ca * sa) (ca ^ 2 - sa ^ 2) cb sb ga gb (Real.cos t) (Real.sin t) first L := by
  have hv : (4 - (Real.cos t * 2) ^ 2) / 8 = Real.sin t ^ 2 / 2 := by linear_combination (-1 / 2) * Real.sin_sq_add_cos_sq t
  have hbr := br_pos h0 h1; have hw := w_pos t; have hc := cg_nonneg h0 h1
  have hc1 : 0 < 1 - Real.cos t := by linarith [cg_lt h0 h1]
  have hs := s_eq h0 h1
  have key := det_core (al := Real.cos t * 2) (q := √(Real.cos t ^ 2 + 1) * (2 * √2)) (ca := ca) (sa := sa)
    (cb := cb) (sb := sb) (s := s (Real.cos t * 2)) (first := first)
    (S0 := (√(Real.cos t ^ 2 + 1) * (2 * √2) + Real.cos t * 2 + 2) * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2))
      * ((Real.cos t + 1) / 2) ^ 2 * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 16)⁻¹)
    (sig := √(Real.cos t ^ 2 + 1) * (2 * √2) * 16 * (1 - Real.cos t) ^ 2
      * ((√(Real.cos t ^ 2 + 1) * (2 * √2) + Real.cos t * 2 + 2) * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2)))⁻¹)
    ha hb
    (by linear_combination (4 * √(Real.cos t ^ 2 + 1) ^ 2) * r2_sq + 8 * w_sq t)
    (by
      rw [hv, hs]
      have e4 : (Real.sin t ^ 2 / 2) ^ 2 = (1 - Real.cos t) ^ 2 * (1 + Real.cos t) ^ 2 / 4 := by rw [Real.sin_sq]; ring
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2) = br at *
      have hq : 0 < √(Real.cos t ^ 2 + 1) * (2 * √2) := by positivity
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) = qq at *
      rw [e4]; field_simp; ring)
    (by
      rw [hs]
      have hq : 0 < √(Real.cos t ^ 2 + 1) * (2 * √2) := by positivity
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2) = br at *
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) = qq at *
      field_simp)
    (by rw [hv]; exact hf)
  exact key _ _ _ _ _ _ _ _

theorem T_FF {t a b : ℝ} {L : Bool} (h0 : 0 < t) (h1 : t ≤ π / 2) (ha : a ≤ π / 4) (hL : L = decide (h (Real.cos t * 2) b ≤ π / 4)) :
    T (Real.cos t * 2) a b = ((FF t (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (g a) (g (h (Real.cos t * 2) b)) L).map Complex.ofRealHom).submatrix finProdFinEquiv finProdFinEquiv := by
  have e := T_entry (Real.cos t * 2) a b ha L hL
  rw [c_eq h0 h1, S_eq' h0 h1, q_eq] at e
  ext p r; rw [e p r]; rfl

/-- entries of the derivative -/
def dFF (p ca sa cb sb ga gb ca' sa' cb' sb' ga' gb' : ℝ) (L : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  let al := Real.cos p * 2
  let r0 := 1 / √2
  let r1 := Real.cos p * (√(Real.cos p ^ 2 + 1))⁻¹ * √2
  let r2 := Real.sin p * (√(Real.cos p ^ 2 + 1))⁻¹
  let x := if L then 1 else gb
  let z := if L then gb else 1
  let x' := if L then 0 else gb'
  let z' := if L then gb' else 0
  s al • mat4 0 (-(al * ca')) (-(al * sa')) 0 (-((ca' * cb + ca * cb') * 2)) (-((sa' * cb + sa * cb') * 2)) (-((ca' * sb + ca * sb') * 2)) ((sa' * sb + sa * sb') * 2) 0
    - mat4 0 0 (-(r1 * r0 * ga' / 4)) (-(r1 * x' / 4)) (-(r0 * x' / 4)) (-((r0 * ga' * x + r0 * ga * x') / 4)) (-(r2 * r0 * z' / 4))
      (((r2 * r0 * ga' * z + r2 * r0 * ga * z') / 4)) (-((r2 * ga' * gb + r2 * ga * gb') / 4))
theorem hasDerivAt_mat4 {d xi zi ix xx zx xz zz yy : ℝ → ℝ} {d' xi' zi' ix' xx' zx' xz' zz' yy' : ℝ} (h0 : HasDerivAt d d' 0) (h1 : HasDerivAt xi xi' 0)
    (h2 : HasDerivAt zi zi' 0) (h3 : HasDerivAt ix ix' 0) (h4 : HasDerivAt xx xx' 0) (h5 : HasDerivAt zx zx' 0) (h6 : HasDerivAt xz xz' 0) (h7 : HasDerivAt zz zz' 0)
    (h8 : HasDerivAt yy yy' 0) (i j : Fin 4) :
    HasDerivAt (fun t => mat4 (d t) (xi t) (zi t) (ix t) (xx t) (zx t) (xz t) (zz t) (yy t) i j) (mat4 d' xi' zi' ix' xx' zx' xz' zz' yy' i j) 0 := by
  fin_cases i <;> fin_cases j <;>
  first
  | exact (h0.add h2).add h7 | exact (h0.add h2).sub h7 | exact (h0.sub h2).sub h7 | exact (h0.sub h2).add h7
  | exact h3.add h5 | exact h3.sub h5 | exact h1.add h6 | exact h1.sub h6 | exact h4.sub h8 | exact h4.add h8
theorem hasDerivAt_FF (p : ℝ) {ca sa cb sb ga gb : ℝ → ℝ} {ca' sa' cb' sb' ga' gb' : ℝ} (L : Bool) (h1 : HasDerivAt ca ca' 0) (h2 : HasDerivAt sa sa' 0)
    (h3 : HasDerivAt cb cb' 0) (h4 : HasDerivAt sb sb' 0) (h5 : HasDerivAt ga ga' 0) (h6 : HasDerivAt gb gb' 0) (i j : Fin 4) :
    HasDerivAt (fun t => FF p (ca t) (sa t) (cb t) (sb t) (ga t) (gb t) L i j)
      (dFF p (ca 0) (sa 0) (cb 0) (sb 0) (ga 0) (gb 0) ca' sa' cb' sb' ga' gb' L i j) 0 := by
  have hx : HasDerivAt (fun t => if L then 1 else gb t) (if L then 0 else gb') 0 := by cases L <;> simp [h6, hasDerivAt_const]
  have hz : HasDerivAt (fun t => if L then gb t else 1) (if L then gb' else 0) 0 := by cases L <;> simp [h6, hasDerivAt_const]
  have c0 := fun r : ℝ => hasDerivAt_const (0 : ℝ) r
  refine ((hasDerivAt_mat4 (c0 _) (h1.const_mul _).neg (h2.const_mul _).neg (c0 _) ((h1.mul h3).mul_const 2).neg ((h2.mul h3).mul_const 2).neg
    ((h1.mul h4).mul_const 2).neg ((h2.mul h4).mul_const 2) (c0 _) i j).const_mul (s (Real.cos p * 2))).sub
    (hasDerivAt_mat4 (c0 _) (c0 _) ((h5.const_mul _).div_const 4).neg ((hx.const_mul _).div_const 4).neg ((hx.const_mul _).div_const 4).neg
      (((h5.const_mul _).mul hx).div_const 4).neg ((hz.const_mul _).div_const 4).neg ?_ (((h5.const_mul _).mul h6).div_const 4).neg i j)
  have := (((h5.const_mul (Real.sin p * (√(Real.cos p ^ 2 + 1))⁻¹ * (1 / √2))).mul hz).div_const 4).neg.neg
  simpa using this
theorem FF_symm (p ca sa cb sb ga gb : ℝ) (L : Bool) (i j : Fin 4) : FF p ca sa cb sb ga gb L i j = FF p ca sa cb sb ga gb L j i := by
  fin_cases i <;> fin_cases j <;> rfl
end TCHSH
#print axioms TCHSH.det_deriv
#print axioms TCHSH.lin_zero
#print axioms TCHSH.det_FF
#print axioms TCHSH.T_FF
#print axioms TCHSH.hasDerivAt_FF
