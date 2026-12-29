import TCHSH.PatchB
import TCHSH.RunP1L
import TCHSH.BoxP1L0
import TCHSH.BoxP1L1
import TCHSH.BoxP1L2
import TCHSH.BoxP1L3
import TCHSH.BoxP1L4
/-! The determinant is positive on one side of the first zero curve. Generated file. -/
open Matrix Real
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
/-- the matrix entries in the chart P1L -/
def FP1L (p d u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  FF p ((Real.cos d + Real.sin d) * (1 / √2)) ((Real.cos d - Real.sin d) * (1 / √2))
    (Real.cos (arcsin (Real.sin p * (1 / √2))) * Real.cos (u * arcsin (Real.sin p * (1 / √2))) + Real.sin p * (1 / √2) * Real.sin (u * arcsin (Real.sin p * (1 / √2))))
    (Real.sin p * (1 / √2) * Real.cos (u * arcsin (Real.sin p * (1 / √2))) - Real.cos (arcsin (Real.sin p * (1 / √2))) * Real.sin (u * arcsin (Real.sin p * (1 / √2))))
    ((Real.cos d * √2 - 1) * (1 + √2)) ((Real.cos (u * (π / 4)) * √2 - 1) * (1 + √2)) true
theorem detP1L {p : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 2) (d u : ℝ) : (FP1L p d u).det = s (Real.cos p * 2) ^ 3 * chartP1L d u p := by
  have hr := half_sq
  have hb0 := be_pos h0 h1
  have hsb := sin_be p
  have k := ratio_key hb0 (by linarith [Real.arcsin_le_pi_div_two (Real.sin p * (1 / √2)), Real.pi_pos]) u
  have c1 := Real.cos_sq_add_sin_sq (arcsin (Real.sin p * (1 / √2)))
  rw [hsb] at c1 k
  have hf : (Real.sin p * (1 / √2)) ^ 2 = Real.sin p ^ 2 / 2 := by linear_combination Real.sin p ^ 2 * hr
  unfold FP1L chartP1L; dsimp only
  generalize arcsin (Real.sin p * (1 / √2)) = be at *
  have c2 := Real.cos_sq_add_sin_sq (u * be)
  have c3 := Real.cos_sq_add_sin_sq d
  have q1 : 2 * ((Real.cos d + Real.sin d) * (1 / √2)) * ((Real.cos d - Real.sin d) * (1 / √2)) = 1 - Real.sin d ^ 2 * 2 := by
    linear_combination 2 * (Real.cos d ^ 2 - Real.sin d ^ 2) * hr + c3
  have q2 : ((Real.cos d + Real.sin d) * (1 / √2)) ^ 2 - ((Real.cos d - Real.sin d) * (1 / √2)) ^ 2 = Real.cos d * Real.sin d * 2 := by
    linear_combination 4 * Real.cos d * Real.sin d * hr
  have key := det_FF (ca := (Real.cos d + Real.sin d) * (1 / √2)) (sa := (Real.cos d - Real.sin d) * (1 / √2))
    (cb := Real.cos be * Real.cos (u * be) + Real.sin p * (1 / √2) * Real.sin (u * be)) (sb := Real.sin p * (1 / √2) * Real.cos (u * be) - Real.cos be * Real.sin (u * be))
    (ga := (Real.cos d * √2 - 1) * (1 + √2)) (gb := (Real.cos (u * (π / 4)) * √2 - 1) * (1 + √2)) (L := true)
    (first := (1 - Real.sin d ^ 2 * 2) ^ 2 * ((Real.cos (u * be) - u * Real.cos be * Real.sinc (u * be) * (Real.sinc be)⁻¹) ^ 2 - 1) ^ 2 + (Real.cos d * Real.sin d * 2) ^ 2) h0 h1
    (by linear_combination 2 * (Real.cos d ^ 2 + Real.sin d ^ 2) * hr + c3)
    (by linear_combination (Real.cos (u * be) ^ 2 + Real.sin (u * be) ^ 2) * c1 + c2)
    (by
      rw [q1, ← k, ← hf]
      generalize u * Real.cos be * Real.sinc (u * be) * (Real.sinc be)⁻¹ = t
      generalize Real.sin p * (1 / √2) = z
      linear_combination (4 * Real.sin d ^ 2 * z ^ 4) * c3)
  rw [key, q1, q2]
theorem qfP1L {d u p : ℝ} (hd : d ∈ Set.Icc 0 (1 / 10)) (hu : u ∈ Set.Icc 0 (1 / 10)) (hp : p ∈ Set.Icc 0 (π / 2)) : QF (L0 annP1L p) d u (chartP1L d u p) := by
  have hpi := Real.pi_lt_d20
  obtain ⟨d0, d1⟩ := hd; obtain ⟨u0, u1⟩ := hu; obtain ⟨p0, p1⟩ := hp
  have R := runP1L d u p
  rcases le_total p (3602879701896397 / 9007199254740992) with h | h
  · exact boxJ (h := annP1L_fst ▸ Eval.boxP1L0) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  rcases le_total p (3602879701896397 / 4503599627370496) with h2 | h2
  · exact boxJ (h := annP1L_fst ▸ Eval.boxP1L1) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  rcases le_total p (5404319552844595 / 4503599627370496) with h3 | h3
  · exact boxJ (h := annP1L_fst ▸ Eval.boxP1L2) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  rcases le_total p (3152519739159347 / 2251799813685248) with h4 | h4
  · exact boxJ (h := annP1L_fst ▸ Eval.boxP1L3) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · exact boxJ (h := annP1L_fst ▸ Eval.boxP1L4) (by decide) (by decide) (by decide) (by box) (by box) (by box) R
theorem posP1L {d u p : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 2) (hd : d ∈ Set.Icc 0 (1 / 10)) (hu : u ∈ Set.Icc 0 (1 / 10)) (hne : d ≠ 0 ∨ u ≠ 0) : 0 < (FP1L p d u).det := by
  have hc := cg_nonneg h0 h1
  have hs := pow_pos (s_pos h0 h1) 3
  have z : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have z' : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have g1 : (√2 - 1) * (1 + √2) = 1 := by linear_combination r2_sq
  have A := curve1 (p := p) (a1 := 1) (e1 := 0) hc true (ca := fun t => (Real.cos t + Real.sin t) * (1 / √2)) (sa := fun t => (Real.cos t - Real.sin t) * (1 / √2))
    (cb := fun _ => Real.cos (arcsin (Real.sin p * (1 / √2))) * Real.cos (0 * arcsin (Real.sin p * (1 / √2))) + Real.sin p * (1 / √2) * Real.sin (0 * arcsin (Real.sin p * (1 / √2))))
    (sb := fun _ => Real.sin p * (1 / √2) * Real.cos (0 * arcsin (Real.sin p * (1 / √2))) - Real.cos (arcsin (Real.sin p * (1 / √2))) * Real.sin (0 * arcsin (Real.sin p * (1 / √2))))
    (ga := fun t => (Real.cos t * √2 - 1) * (1 + √2)) (gb := fun _ => (Real.cos (0 * (π / 4)) * √2 - 1) * (1 + √2))
    (by simp) (by simp) (by simpa using cbe_eq p) (by simp) (by simpa using g1) (by simpa using g1)
    (by simpa using ((Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)).mul_const (1 / √2))
    (by simpa using ((Real.hasDerivAt_cos 0).sub (Real.hasDerivAt_sin 0)).mul_const (1 / √2))
    (by simpa using hasDerivAt_const (0 : ℝ) _) (by simpa using hasDerivAt_const (0 : ℝ) _)
    (by simpa using (((Real.hasDerivAt_cos 0).mul_const √2).sub_const 1).mul_const (1 + √2)) (hasDerivAt_const (0 : ℝ) _)
  have B := curve1 (p := p) (a1 := 0) (e1 := arcsin (Real.sin p * (1 / √2))) hc true (ca := fun _ => (Real.cos 0 + Real.sin 0) * (1 / √2)) (sa := fun _ => (Real.cos 0 - Real.sin 0) * (1 / √2))
    (cb := fun t => Real.cos (arcsin (Real.sin p * (1 / √2))) * Real.cos (t * arcsin (Real.sin p * (1 / √2))) + Real.sin p * (1 / √2) * Real.sin (t * arcsin (Real.sin p * (1 / √2))))
    (sb := fun t => Real.sin p * (1 / √2) * Real.cos (t * arcsin (Real.sin p * (1 / √2))) - Real.cos (arcsin (Real.sin p * (1 / √2))) * Real.sin (t * arcsin (Real.sin p * (1 / √2))))
    (ga := fun _ => (Real.cos 0 * √2 - 1) * (1 + √2)) (gb := fun t => (Real.cos (t * (π / 4)) * √2 - 1) * (1 + √2))
    (by simp) (by simp) (by simpa using cbe_eq p) (by simp) (by simpa using g1) (by simpa using g1)
    (by simpa using hasDerivAt_const (0 : ℝ) _) (by simpa using hasDerivAt_const (0 : ℝ) _)
    (by convert ((cos_lin (arcsin (Real.sin p * (1 / √2)))).const_mul (Real.cos (arcsin (Real.sin p * (1 / √2))))).add ((sin_lin (arcsin (Real.sin p * (1 / √2)))).const_mul (Real.sin p * (1 / √2))) using 1; ring)
    (by convert ((cos_lin (arcsin (Real.sin p * (1 / √2)))).const_mul (Real.sin p * (1 / √2))).sub ((sin_lin (arcsin (Real.sin p * (1 / √2)))).const_mul (Real.cos (arcsin (Real.sin p * (1 / √2))))) using 1; rw [cbe_eq]; ring)
    (hasDerivAt_const (0 : ℝ) _)
    (by
      have := ((((cos_lin ((π / 4))).mul_const √2).sub_const 1).mul_const (1 + √2))
      simpa [mul_assoc] using this)
  have a1 := lin_zero (l0 := (L0 annP1L p).v) (l1 := (L0 annP1L p).p) (C := 2 ^ 40) (f := fun t => chartP1L t 0 p) (D := 1 / 10) (by norm_num) hs (fun t ht => by
    obtain ⟨a, b, e, k1, -, -, k2, -⟩ := qfP1L ht ⟨le_rfl, z⟩ ⟨h0.le, h1⟩
    exact ⟨a, by rw [k1]; ring, k2⟩) (fun t _ => detP1L h0 h1 t 0) A.1 A.2
  have b1 := lin_zero (l0 := (L0 annP1L p).v) (l1 := (L0 annP1L p).q) (C := 2 ^ 40) (f := fun t => chartP1L 0 t p) (D := 1 / 10) (by norm_num) hs (fun t ht => by
    obtain ⟨a, b, e, k1, -, -, -, k2⟩ := qfP1L ⟨le_rfl, z'⟩ ht ⟨h0.le, h1⟩
    exact ⟨e, by rw [k1]; ring, k2⟩) (fun t _ => detP1L h0 h1 0 t) B.1 B.2
  rw [detP1L h0 h1]; exact mul_pos hs (qf_pos (qfP1L hd hu ⟨h0.le, h1⟩) a1.1 a1.2 b1.2 hne)
end TCHSH
#print axioms TCHSH.posP1L
