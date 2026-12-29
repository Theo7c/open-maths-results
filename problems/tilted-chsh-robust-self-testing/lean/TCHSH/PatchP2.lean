import TCHSH.PatchB
import TCHSH.RunP2
import TCHSH.BoxP20
import TCHSH.BoxP21
import TCHSH.BoxP22
import TCHSH.BoxP23
/-! The determinant is positive around the second zero curve `a = 0, b = π/2` for `γ ≤ 1.4`. -/
open Matrix Real
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
/-- the matrix entries in the chart P2 -/
def FP2 (p n y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  FF p (√((√(1 - (n * (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2))) (n * (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 * (√((√(1 - (n * (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) * 2)⁻¹) (Real.sin y) (Real.cos y) ((√((√(1 - (n * (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) + (n * (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 * (√((√(1 - (n * (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) * 2)⁻¹) - 1) * (1 + √2)) ((Real.cos (y * (π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹) + Real.sin (y * (π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹) - 1) * (1 + √2)) false
theorem rho_le {p y : ℝ} (hy : y ∈ Set.Icc 0 (29 / 100)) : (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 ≤ 1 := by
  have h1 : 19 / 20 ≤ Real.cos y := by have := Real.one_sub_sq_div_two_le_cos (x := y); nlinarith [hy.1, hy.2]
  have h2 : (Real.cos y)⁻¹ ≤ 20 / 19 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 : 0 < (Real.cos y)⁻¹ := by have : 0 < Real.cos y := by linarith
                                     positivity
  rw [mul_pow, mul_pow, half_sq]
  have h4 := Real.sin_sq_le_one p; have h5 : (Real.cos y)⁻¹ ^ 2 ≤ (20 / 19) ^ 2 := by gcongr
  nlinarith [mul_le_mul h4 h5 (by positivity) zero_le_one]
theorem detP2 {p n y : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 2) (hn : n ∈ Set.Icc 0 (29 / 100)) (hy : y ∈ Set.Icc 0 (29 / 100)) :
    (FP2 p n y).det = s (Real.cos p * 2) ^ 3 * chartP2 n y p := by
  have hr := rho_le (p := p) hy
  have hcy : 0 < Real.cos y := by have := Real.one_sub_sq_div_two_le_cos (x := y); nlinarith [hy.1, hy.2]
  have hv : (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 * Real.cos y ^ 2 = Real.sin p ^ 2 / 2 := by
    rw [show (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 * Real.cos y ^ 2 = Real.sin p ^ 2 * (1 / √2) ^ 2 * (Real.cos y * (Real.cos y)⁻¹) ^ 2 by ring,
      mul_inv_cancel₀ hcy.ne', half_sq]; ring
  have hr0 : 0 ≤ (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 := sq_nonneg _
  unfold FP2 chartP2; dsimp only
  generalize (Real.sin p * (1 / √2) * (Real.cos y)⁻¹) ^ 2 = ρ at *
  have k0 : 0 ≤ n * ρ := mul_nonneg hn.1 hr0
  have k1 : n * ρ ≤ 1 := by nlinarith [hn.1, hn.2]
  have e2 : √(1 - (n * ρ) ^ 2) ^ 2 = 1 - (n * ρ) ^ 2 := Real.sq_sqrt (by nlinarith)
  have p2 := Real.sqrt_nonneg (1 - (n * ρ) ^ 2)
  generalize √(1 - (n * ρ) ^ 2) = c2 at *
  have ec : √((c2 + 1) * (1 / 2)) ^ 2 = (c2 + 1) * (1 / 2) := Real.sq_sqrt (by positivity)
  have pc : 0 < √((c2 + 1) * (1 / 2)) := Real.sqrt_pos.mpr (by positivity)
  generalize √((c2 + 1) * (1 / 2)) = ca at *
  have es : 2 * ca * (n * ρ * (ca * 2)⁻¹) = n * ρ := by field_simp
  have es2 : (n * ρ * (ca * 2)⁻¹) ^ 2 = (1 - c2) * (1 / 2) := by
    have h : (2 * ca) ^ 2 * (n * ρ * (ca * 2)⁻¹) ^ 2 = (2 * ca) ^ 2 * ((1 - c2) * (1 / 2)) := by
      rw [← mul_pow, es]; linear_combination e2 - 2 * (1 - c2) * ec
    exact mul_left_cancel₀ (by positivity) h
  generalize n * ρ * (ca * 2)⁻¹ = sa at *
  rw [det_FF (first := n ^ 2 * (1 - ρ * 2) + 1) h0 h1 (by rw [ec, es2]; ring) (Real.sin_sq_add_cos_sq y) (by
    rw [es, ← hv]; ring), es, show ca ^ 2 - sa ^ 2 = c2 by rw [ec, es2]; ring]
theorem qfP2 {d u p : ℝ} (hd : d ∈ Set.Icc 0 (29 / 100)) (hu : u ∈ Set.Icc 0 (29 / 100)) (hp : p ∈ Set.Icc 0 (139 / 100)) : QF (L0 annP2 p) d u (chartP2 d u p) := by
  obtain ⟨d0, d1⟩ := hd; obtain ⟨u0, u1⟩ := hu; obtain ⟨p0, p1⟩ := hp
  have R := runP2 d u p
  rcases le_total p (3602879701896397 / 9007199254740992) with h | h
  · exact boxJ (h := annP2_fst ▸ Eval.boxP20) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  rcases le_total p (3602879701896397 / 4503599627370496) with h2 | h2
  · exact boxJ (h := annP2_fst ▸ Eval.boxP21) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  rcases le_total p (5404319552844595 / 4503599627370496) with h3 | h3
  · exact boxJ (h := annP2_fst ▸ Eval.boxP22) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · exact boxJ (h := annP2_fst ▸ Eval.boxP23) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
theorem hd_c2 (ρ : ℝ) : HasDerivAt (fun t => √(1 - (t * ρ) ^ 2)) 0 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const ρ).fun_pow 2).const_sub 1).sqrt (by simp)
  simpa using h
theorem hd_ca (ρ : ℝ) : HasDerivAt (fun t => √((√(1 - (t * ρ) ^ 2) + 1) * (1 / 2))) 0 0 := by
  have h := (((hd_c2 ρ).add_const 1).mul_const (1 / 2)).sqrt (by simp)
  simpa using h
theorem hd_sa (ρ : ℝ) : HasDerivAt (fun t => t * ρ * (√((√(1 - (t * ρ) ^ 2) + 1) * (1 / 2)) * 2)⁻¹) (ρ / 2) 0 := by
  have v : √((√(1 - (0 * ρ) ^ 2) + 1) * (1 / 2)) = 1 := by norm_num
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const ρ).fun_mul (((hd_ca ρ).mul_const 2).fun_inv (by rw [v]; norm_num))
  convert h using 1; rw [v]; ring
theorem posP2 {d u p : ℝ} (h0 : 0 < p) (h1 : p ≤ 139 / 100) (hd : d ∈ Set.Icc 0 (29 / 100)) (hu : u ∈ Set.Icc 0 (29 / 100)) (hne : d ≠ 0 ∨ u ≠ 0) : 0 < (FP2 p d u).det := by
  have h1' : p ≤ π / 2 := by have := Real.pi_gt_d4; linarith
  have hs := pow_pos (s_pos h0 h1') 3
  have z : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (29 / 100) := by constructor <;> norm_num
  have v1 : √((1 + 1) * (1 / 2) : ℝ) = 1 := by norm_num
  have A := curve2 (p := p) h0 h1'
    (ca := fun t => √((√(1 - (t * (Real.sin p * (1 / √2) * (Real.cos 0)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)))
    (sa := fun t => (t * (Real.sin p * (1 / √2) * (Real.cos 0)⁻¹) ^ 2 * (√((√(1 - (t * (Real.sin p * (1 / √2) * (Real.cos 0)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) * 2)⁻¹))
    (cb := fun t => Real.sin 0)
    (sb := fun t => Real.cos 0)
    (ga := fun t => (√((√(1 - (t * (Real.sin p * (1 / √2) * (Real.cos 0)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) + (t * (Real.sin p * (1 / √2) * (Real.cos 0)⁻¹) ^ 2 * (√((√(1 - (t * (Real.sin p * (1 / √2) * (Real.cos 0)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) * 2)⁻¹) - 1) * (1 + √2))
    (gb := fun t => (Real.cos (0 * (π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹) + Real.sin (0 * (π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹) - 1) * (1 + √2))
    (by norm_num) (by simp) (by simp) (by simp) (by norm_num) (by simp)
    (hd_ca _) (hd_sa _) (hasDerivAt_const (0 : ℝ) _) (hasDerivAt_const (0 : ℝ) _) ((((hd_ca _).fun_add (hd_sa _)).sub_const 1).mul_const (1 + √2)) (hasDerivAt_const (0 : ℝ) _)
  have B := curve2 (p := p) h0 h1'
    (ca := fun t => √((√(1 - (0 * (Real.sin p * (1 / √2) * (Real.cos t)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)))
    (sa := fun t => (0 * (Real.sin p * (1 / √2) * (Real.cos t)⁻¹) ^ 2 * (√((√(1 - (0 * (Real.sin p * (1 / √2) * (Real.cos t)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) * 2)⁻¹))
    (cb := fun t => Real.sin t)
    (sb := fun t => Real.cos t)
    (ga := fun t => (√((√(1 - (0 * (Real.sin p * (1 / √2) * (Real.cos t)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) + (0 * (Real.sin p * (1 / √2) * (Real.cos t)⁻¹) ^ 2 * (√((√(1 - (0 * (Real.sin p * (1 / √2) * (Real.cos t)⁻¹) ^ 2) ^ 2) + 1) * (1 / 2)) * 2)⁻¹) - 1) * (1 + √2))
    (gb := fun t => (Real.cos (t * (π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹) + Real.sin (t * (π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹) - 1) * (1 + √2))
    (by norm_num) (by simp) (by simp) (by simp) (by norm_num) (by simp)
    (by simp only [zero_mul]; exact hasDerivAt_const (0 : ℝ) _) (by simp only [zero_mul]; exact hasDerivAt_const (0 : ℝ) _) (Real.hasDerivAt_sin 0) (by simpa using Real.hasDerivAt_cos 0)
    (by simp only [zero_mul]; exact hasDerivAt_const (0 : ℝ) _)
    (by
      have := (((cos_lin ((π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹)).fun_add (sin_lin ((π / 4) * (π / 2 - arcsin (Real.sin p * (1 / √2)))⁻¹))).sub_const 1).mul_const (1 + √2)
      simp only [← mul_assoc] at this; exact this)
  have a1 := lin_zero (l0 := (L0 annP2 p).v) (l1 := (L0 annP2 p).p) (C := 2 ^ 40) (f := fun t => chartP2 t 0 p) (D := 29 / 100) (by norm_num) hs (fun t ht => by
    obtain ⟨a, b, e, k1, -, -, k2, -⟩ := qfP2 ht z ⟨h0.le, h1⟩
    exact ⟨a, by rw [k1]; ring, k2⟩) (fun t ht => detP2 h0 h1' ht z) A.1 A.2
  have b1 := lin_zero (l0 := (L0 annP2 p).v) (l1 := (L0 annP2 p).q) (C := 2 ^ 40) (f := fun t => chartP2 0 t p) (D := 29 / 100) (by norm_num) hs (fun t ht => by
    obtain ⟨a, b, e, k1, -, -, -, k2⟩ := qfP2 z ht ⟨h0.le, h1⟩
    exact ⟨e, by rw [k1]; ring, k2⟩) (fun t ht => detP2 h0 h1' z ht) B.1 B.2
  rw [detP2 h0 h1' hd hu]; exact mul_pos hs (qf_pos (qfP2 hd hu ⟨h0.le, h1⟩) a1.1 a1.2 b1.2 hne)
end TCHSH
#print axioms TCHSH.posP2
