import TSALLIS.Basic

/-! Operator inequalities used by the upper and lower bounds. -/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Noncommutative linear arithmetic with real scalars. -/
macro "nc" : tactic => `(tactic| (
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    smul_sub, mul_one, one_mul, ← mul_assoc]
  try module))

lemma psd {X : Matrix n n ℂ} : 0 ≤ X ↔ X.PosSemidef := nonneg_iff_posSemidef

lemma conj_nn {X : Matrix n n ℂ} (hX : 0 ≤ X) (G : Matrix m n ℂ) : 0 ≤ G * X * Gᴴ :=
  psd.2 ((psd.1 hX).mul_mul_conjTranspose_same G)

lemma conj_mono {X Y : Matrix n n ℂ} (h : X ≤ Y) (G : Matrix m n ℂ) : G * X * Gᴴ ≤ G * Y * Gᴴ := by
  have := conj_nn (sub_nonneg.2 h) G
  rw [Matrix.mul_sub, Matrix.sub_mul] at this; exact sub_nonneg.1 this

lemma hconj_nn {X H : Matrix n n ℂ} (hX : 0 ≤ X) (hH : H.IsHermitian) : 0 ≤ H * X * H := by
  have := conj_nn hX H; rwa [hH.eq] at this

lemma hconj_mono {X Y H : Matrix n n ℂ} (h : X ≤ Y) (hH : H.IsHermitian) :
    H * X * H ≤ H * Y * H := by
  have := conj_mono h H; rwa [hH.eq] at this

lemma herm_smul_one (c : ℝ) : (c • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul]; simp

lemma smul_nn {c : ℝ} (hc : 0 ≤ c) {X : Matrix n n ℂ} (hX : 0 ≤ X) : 0 ≤ c • X :=
  psd.2 ((psd.1 hX).smul hc)

lemma smul_one_mono {c d : ℝ} (h : c ≤ d) : c • (1 : Matrix n n ℂ) ≤ d • 1 := by
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nn (sub_nonneg.2 h) (psd.2 .one)

/-- `X² ≤ c X` for `0 ≤ X ≤ c`. -/
lemma sq_le {X : Matrix n n ℂ} (hX : 0 ≤ X) {c : ℝ} (h : X ≤ c • 1) : X * X ≤ c • X := by
  have hh := (psd.1 hX).1
  have e1 : X * X = cfc (fun x : ℝ => x * x) X := by rw [← fc_mul, fc_id hh]
  have e2 : c • X = cfc (fun x : ℝ => c * x) X := by rw [← fc_smul, fc_id hh]
  rw [e1, e2]
  exact fc_mono fun x hx =>
    mul_le_mul_of_nonneg_right (spec_le hh h hx) (spec_nonneg (psd.1 hX) hx)

lemma rank_one_ac (v : n → ℂ) {g : Matrix n n ℂ} {G : ℝ} (hg : 0 ≤ g) (hG : g ≤ G • 1) :
    0 ≤ g * vecMulVec v (star v) + vecMulVec v (star v) * g
      + G • ((vecMulVec v (star v)).trace.re • 1 - vecMulVec v (star v)) := by
  set P := vecMulVec v (star v) with hP
  have hPp : P.PosSemidef := posSemidef_vecMulVec_self_star v
  set p := P.trace.re with hp
  have hp0 : 0 ≤ p := (Complex.nonneg_iff.1 hPp.trace_nonneg).1
  have hPP : P * P = p • P := by
    have h1 : (star v ⬝ᵥ v) = (p : ℂ) := by
      have h2 : P.trace = star v ⬝ᵥ v := by rw [hP, trace_vecMulVec, dotProduct_comm]
      rw [← h2]
      have := (Complex.nonneg_iff.1 hPp.trace_nonneg).2
      exact Complex.ext rfl (by simpa using this.symm)
    rw [hP, vecMulVec_mul_vecMulVec, h1]
    ext i j; simp [vecMulVec_apply]; ring
  rcases hp0.eq_or_lt with h0 | h0
  · have : P = 0 := hPp.trace_eq_zero_iff.1
      (Complex.ext (by simpa using h0.symm) (by simpa using (Complex.nonneg_iff.1 hPp.trace_nonneg).2.symm))
    rw [← h0, this]; simp
  · have hq : (p • (1 : Matrix n n ℂ) - P).IsHermitian := (herm_smul_one p).sub hPp.1
    have a1 := smul_nn h0.le hg
    have a2 := smul_nn (inv_nonneg.2 h0.le) (hconj_nn hg hPp.1)
    have a3 := smul_nn (inv_nonneg.2 h0.le) (hconj_nn (sub_nonneg.2 hG) hq)
    have e : g * P + P * g + G • (p • 1 - P) =
        p • g + p⁻¹ • (P * g * P) + p⁻¹ • ((p • 1 - P) * (G • 1 - g) * (p • 1 - P)) := by
      have hpi : p⁻¹ * p = 1 := inv_mul_cancel₀ h0.ne'
      have hpi' : p⁻¹ * (p * p) = p := by field_simp
      have e1 : (p • 1 - P) * (G • 1 - g) * (p • 1 - P) =
          (G * (p * p)) • 1 - (p * p) • g - (G * p) • P + p • (P * g) + p • (g * P) - P * g * P := by
        have : (p • 1 - P) * (G • 1 - g) * (p • 1 - P) =
          (G * (p * p)) • 1 - (p * p) • g - (2 * G * p) • P + p • (P * g) + p • (g * P) - P * g * P
            + G • (P * P) := by nc
        rw [this, hPP]; module
      rw [e1]
      simp only [smul_add, smul_sub, smul_smul]
      rw [show p⁻¹ * (G * (p * p)) = G * p by field_simp, hpi', hpi,
        show p⁻¹ * (G * p) = G by field_simp]
      module
    rw [e]; exact add_nonneg (add_nonneg a1 a2) a3

/-- `gκ + κg + G (tr κ - κ) ≥ 0` for `0 ≤ g ≤ G` and `κ ≥ 0`. -/
lemma ac {κ g : Matrix n n ℂ} {G : ℝ} (hκ : 0 ≤ κ) (hg : 0 ≤ g) (hG : g ≤ G • 1) :
    0 ≤ g * κ + κ * g + G • (κ.trace.re • 1 - κ) := by
  obtain ⟨k, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 (psd.1 hκ)
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => rank_one_ac (v i) hg hG
  convert this using 1
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, Matrix.mul_sum,
    Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_smul]

/-- `Xκ + κX ≤ 2ce` for `0 ≤ X ≤ c`, `0 ≤ κ ≤ e`. -/
lemma anti_le {X κ : Matrix n n ℂ} {c e : ℝ} (hX : 0 ≤ X) (hc : X ≤ c • 1) (hκ : 0 ≤ κ)
    (he : κ ≤ e • 1) (hc0 : 0 < c) (he0 : 0 < e) : X * κ + κ * X ≤ (2 * c * e) • 1 := by
  have hH : (e • X - c • κ).IsHermitian :=
    (psd.1 (smul_nn he0.le hX)).1.sub (psd.1 (smul_nn hc0.le hκ)).1
  have h1 : 0 ≤ (e • X - c • κ) * (e • X - c • κ) := by
    have := hconj_nn (X := 1) (psd.2 .one) hH; rwa [mul_one] at this
  have h2 : X * X ≤ (c * c) • 1 := by
    have := (sq_le hX hc).trans (smul_le_smul_of_nonneg_left hc hc0.le)
    rwa [smul_smul] at this
  have h3 : κ * κ ≤ (e * e) • 1 := by
    have := (sq_le hκ he).trans (smul_le_smul_of_nonneg_left he he0.le)
    rwa [smul_smul] at this
  have h4 : 0 ≤ (c * e)⁻¹ • ((e • X - c • κ) * (e • X - c • κ) +
      ((e * e) • ((c * c) • 1 - X * X) + (c * c) • ((e * e) • 1 - κ * κ))) :=
    smul_nn (by positivity) (add_nonneg h1 (add_nonneg
      (smul_nn (by positivity) (sub_nonneg.2 h2)) (smul_nn (by positivity) (sub_nonneg.2 h3))))
  rw [← sub_nonneg]
  convert h4 using 1
  have : (e • X - c • κ) * (e • X - c • κ) +
      ((e * e) • ((c * c) • 1 - X * X) + (c * c) • ((e * e) • 1 - κ * κ)) =
      (c * e) • ((2 * c * e) • (1 : Matrix n n ℂ) - (X * κ + κ * X)) := by nc
  rw [this, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The resolvent `(X + l)⁻¹` by functional calculus. -/
noncomputable def rs (l : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => (x + l)⁻¹) X

lemma rs_mul {X : Matrix n n ℂ} (hX : 0 ≤ X) {l : ℝ} (hl : 0 < l) :
    rs l X * (X + l • 1) = 1 ∧ (X + l • 1) * rs l X = 1 := by
  have hh := (psd.1 hX).1
  have e : X + l • 1 = cfc (fun x : ℝ => x + l) X := by rw [← fc_add, fc_id hh, fc_const l hh]
  have h1 : cfc (fun _ : ℝ => (1 : ℝ)) X = 1 := by rw [fc_const 1 hh, one_smul]
  rw [e, rs, fc_mul, fc_mul, ← h1]
  constructor <;> refine fc_congr fun x hx => ?_ <;>
  · have := spec_nonneg (psd.1 hX) hx
    have : x + l ≠ 0 := by positivity
    field_simp

lemma rs_herm (l : ℝ) (X : Matrix n n ℂ) : (rs l X).IsHermitian := cfc_herm _ X

lemma rs_nn {X : Matrix n n ℂ} (hX : 0 ≤ X) {l : ℝ} (hl : 0 < l) : 0 ≤ rs l X :=
  fc_nonneg fun x hx => by have := spec_nonneg (psd.1 hX) hx; positivity

/-- `n ≤ l (X+l)⁻¹ ≤ 1` with `n = l/(c+l)`, for `0 ≤ X ≤ c`. -/
lemma rs_bd {X : Matrix n n ℂ} (hX : 0 ≤ X) {c l : ℝ} (hl : 0 < l) (hc : X ≤ c • 1) :
    (l / (c + l)) • 1 ≤ l • rs l X ∧ l • rs l X ≤ 1 := by
  have hh := (psd.1 hX).1
  have h1 : cfc (fun _ : ℝ => (1 : ℝ)) X = 1 := by rw [fc_const 1 hh, one_smul]
  rw [← fc_const _ hh, rs, fc_smul]
  constructor
  · refine fc_mono fun x hx => ?_
    have h0 := spec_nonneg (psd.1 hX) hx
    have h2 := spec_le hh hc hx
    rw [div_eq_mul_inv]
    gcongr
  · rw [← h1]
    refine fc_mono fun x hx => ?_
    have h0 := spec_nonneg (psd.1 hX) hx
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

/-- `x²/(x+l) = x - l + l²/(x+l)`. -/
lemma fc_J1 {X : Matrix n n ℂ} (hX : 0 ≤ X) {l : ℝ} (hl : 0 < l) :
    cfc (fun x : ℝ => x ^ 1 * (x / (x + l))) X = X - l • 1 + (l ^ 2) • rs l X := by
  have hh := (psd.1 hX).1
  conv_rhs => rw [← fc_const l hh, rs, fc_smul]; enter [1, 1]; rw [← fc_id hh]
  rw [fc_sub, fc_add]
  refine fc_congr fun x hx => ?_
  have := spec_nonneg (psd.1 hX) hx
  have : x + l ≠ 0 := by positivity
  field_simp; ring

/-- `x³/(x+l) = x² - l x + l² - l³/(x+l)`. -/
lemma fc_J2 {X : Matrix n n ℂ} (hX : 0 ≤ X) {l : ℝ} (hl : 0 < l) :
    cfc (fun x : ℝ => x ^ 2 * (x / (x + l))) X
      = X * X - l • X + (l ^ 2) • 1 - (l ^ 3) • rs l X := by
  have hh := (psd.1 hX).1
  have e1 : X * X = cfc (fun x : ℝ => x * x) X := by rw [← fc_mul, fc_id hh]
  have e2 : l • X = cfc (fun x : ℝ => l * x) X := by rw [← fc_smul, fc_id hh]
  rw [e1, e2, ← fc_const _ hh, rs, fc_smul, fc_sub, fc_add, fc_sub]
  refine fc_congr fun x hx => ?_
  have := spec_nonneg (psd.1 hX) hx
  have : x + l ≠ 0 := by positivity
  field_simp; ring

end TSALLIS
