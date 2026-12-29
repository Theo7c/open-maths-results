import TCHSH.Corner
import TCHSH.Charts2
import TCHSH.CovC2h1
import TCHSH.CovC2dH
import TCHSH.CovC2E11
import TCHSH.CovC2dE
import TCHSH.CovC3h1
import TCHSH.CovC3dH
import TCHSH.CovC3E11
import TCHSH.CovC3dE
/-! The operator is positive definite in both corners. -/
open Matrix Real
noncomputable section
namespace TCHSH
theorem sinc_mul (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [Real.sinc_of_ne_zero h]; field_simp
theorem cos_vq (r u : ℝ) : Real.cos (r * u) = 1 - r ^ 2 * vq r u := by
  have h := sinc_mul (r * u * (1 / 2)); have e : r * u = 2 * (r * u * (1 / 2)) := by ring
  unfold vq; rw [e, Real.cos_two_mul, Real.cos_sq', ← h, ← e]; ring
theorem g_vq (r u : ℝ) : (Real.cos (r * u) + Real.sin (r * u) - 1) * (1 + √2) = r * ((u * Real.sinc (r * u) - r * vq r u) * (1 + √2)) := by
  rw [cos_vq, ← sinc_mul (r * u)]; ring
theorem polar {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : ∃ r p, 0 < r ∧ r ^ 2 = a ^ 2 + d ^ 2 ∧ p ∈ Set.Icc 0 (π / 2) ∧ a = r * Real.cos p ∧ d = r * Real.sin p := by
  have hr : 0 < √(a ^ 2 + d ^ 2) := by positivity
  have hr2 : √(a ^ 2 + d ^ 2) ^ 2 = a ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  generalize √(a ^ 2 + d ^ 2) = r at *
  have k : a / r ≤ 1 := by rw [div_le_one hr]; nlinarith
  have k0 : 0 < a / r := by positivity
  refine ⟨r, arccos (a / r), hr, hr2, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr k0.le⟩, ?_, ?_⟩
  · rw [Real.cos_arccos (by linarith) k]; field_simp
  · rw [Real.sin_arccos, show 1 - (a / r) ^ 2 = (d / r) ^ 2 by field_simp; linarith, Real.sqrt_sq (by positivity)]; field_simp
theorem nz4 {x : Fin 4 → ℝ} (h : x ≠ 0) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) : False := h (by ext i; fin_cases i <;> assumption)
theorem r_bd {r : ℝ} (h0 : 0 < r) (h : r ^ 2 ≤ 898 / 10000) : r ≤ 307 / 1024 ∧ 11 ≤ 1 / r ^ 2 := by
  constructor
  · nlinarith
  · rw [le_div_iff₀ (by positivity)]; linarith
section
variable {t a b : ℝ} (h0 : 77 / 64 ≤ t) (h1 : t < π / 2) (ha : 0 < a) (ha1 : a ≤ 27 / 128)
include h0 h1 ha ha1
theorem corner3 (hb0 : 0 < b) (hb : b ≤ be t) (hb1 : b ≤ 13 / 64) : (RR t a b).PosDef := by
  have t0 : 0 < t := by linarith
  have pi4 := Real.pi_lt_d4
  obtain ⟨r, p, hr, hr2, ⟨p0, p1⟩, ea, eb⟩ := polar ha hb0
  obtain ⟨r1, k1⟩ := r_bd hr (by rw [hr2]; nlinarith)
  have gr : r ∈ Set.Icc (0 : ℝ) (307 / 1024) := ⟨hr.le, r1⟩
  have gp : p ∈ Set.Icc (0 : ℝ) (3217 / 2048) := ⟨p0, by linarith⟩
  have gt : t ∈ Set.Icc (77 / 64 : ℝ) (3217 / 2048) := ⟨h0, by linarith⟩
  have c1 := covC3h1 gr gp gt; have c2 := covC3dH gr gp gt; have c3 := covC3E11 gr gp gt; have c4 := covC3dE gr gp gt
  obtain ⟨H, es⟩ := consts (D := be t) (r := r) (p := p) t0 h1.le
  obtain ⟨A, hA⟩ : ∃ A, A = cAt (be t) r p t := ⟨_, rfl⟩
  have eB : bl3 r p t = A.bl3 11 := by rw [hA]; rfl
  rw [eB] at c1 c2 c3 c4; rw [← hA] at H es
  have M : RR t a b = A.s • matM A.al A.q A.ca (A.r * A.saR) A.cd (A.r * A.sdR) - matK (1 / √2) A.c A.S (A.r * A.gaR) (A.r * A.gbR) true := by
    rw [RR_left t0 h1 hb, es, ea, eb, g_eq, g_eq, g_vq,
      show r * Real.sin p / be t * (π / 4) = r * (Real.sin p * (π / 4) * (be t)⁻¹) by ring, g_vq, ← sinc_mul (r * Real.cos p), ← sinc_mul (r * Real.sin p), hA]
    unfold FF; simp only [cAt]; congr 2 <;> ring
  have hh := form3 H (k := 1 / r ^ 2) (by rw [hA]; exact hr) (by rw [hA]; change 1 / r ^ 2 * r ^ 2 = 1; field_simp) (by rw [hA]; exact cos_vq _ _) (by rw [hA]; exact cos_vq _ _)
  rw [M]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [mat4_sub]; exact mat4_symm _ _ _ _ _ _ _ _ _) fun x hx => ?_
  rw [star_trivial, hh x]
  have hrA : A.r = r := by rw [hA]; rfl
  rw [hrA]
  have mono : ∀ u1 u2 v1 v2, (A.bl3 (1 / r ^ 2)).form u1 u2 v1 v2 = (A.bl3 11).form u1 u2 v1 v2 + (1 / r ^ 2 - 11) * (A.e3a * u1 ^ 2 + A.e3b * u2 ^ 2) := by
    intros; simp only [Bl.form, At.bl3]; ring
  rw [mono]
  have n1 := e3a_nn H; have n2 := e3b_nn H; have n3 : 0 ≤ 1 / r ^ 2 - 11 := by linarith
  have n4 : 0 ≤ 1 - A.S := by linarith [H.S]
  have key := (A.bl3 11).form_pos c1 c2 c3 c4 (u1 := r * ((x 0 + x 1 + x 2 + x 3) / 2)) (u2 := r * ((x 0 - x 1 - x 2 + x 3) / 2)) (v1 := (x 0 + x 1 - x 2 - x 3) / 2) (v2 := (x 0 - x 1 + x 2 - x 3) / 2) (by
    by_contra hn; push Not at hn; obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
    have a1 := (mul_eq_zero.mp a1).resolve_left hr.ne'; have a2 := (mul_eq_zero.mp a2).resolve_left hr.ne'
    exact nz4 hx (by linarith) (by linarith) (by linarith) (by linarith))
  positivity
theorem corner2 (hb0 : b < π / 2) (hb : be t < b) (hb1 : π / 2 - b ≤ 53 / 250) : (RR t a b).PosDef := by
  have t0 : 0 < t := by linarith
  have pi4 := Real.pi_lt_d4
  obtain ⟨r, p, hr, hr2, ⟨p0, p1⟩, ea, eb⟩ := polar ha (sub_pos.mpr hb0)
  obtain ⟨r1, k1⟩ := r_bd hr (by rw [hr2]; nlinarith)
  have gr : r ∈ Set.Icc (0 : ℝ) (307 / 1024) := ⟨hr.le, r1⟩
  have gp : p ∈ Set.Icc (0 : ℝ) (3217 / 2048) := ⟨p0, by linarith⟩
  have gt : t ∈ Set.Icc (77 / 64 : ℝ) (3217 / 2048) := ⟨h0, by linarith⟩
  have c1 := covC2h1 gr gp gt; have c2 := covC2dH gr gp gt; have c3 := covC2E11 gr gp gt; have c4 := covC2dE gr gp gt
  obtain ⟨H, es⟩ := consts (D := π / 2 - be t) (r := r) (p := p) t0 h1.le
  obtain ⟨A, hA⟩ : ∃ A, A = cAt (π / 2 - be t) r p t := ⟨_, rfl⟩
  have eB : bl2 r p t = A.bl2 11 := by rw [hA]; rfl
  rw [eB] at c1 c2 c3 c4; rw [← hA] at H es
  have M : RR t a b = A.s • matM A.al A.q A.ca (A.r * A.saR) (A.r * A.sdR) A.cd - matK (1 / √2) A.c A.S (A.r * A.gaR) (A.r * A.gbR) false := by
    rw [RR_right t0 h1 hb, es, ← Real.sin_pi_div_two_sub b, ← Real.cos_pi_div_two_sub b, ea, eb, g_vq,
      show r * Real.sin p * (π / 4) * (π / 2 - be t)⁻¹ = r * (Real.sin p * (π / 4) * (π / 2 - be t)⁻¹) by ring, g_vq, ← sinc_mul (r * Real.cos p), ← sinc_mul (r * Real.sin p), hA]
    unfold FF; simp only [cAt]; congr 2 <;> ring
  have hh := form2 H (k := 1 / r ^ 2) (by rw [hA]; exact hr) (by rw [hA]; change 1 / r ^ 2 * r ^ 2 = 1; field_simp) (by rw [hA]; exact cos_vq _ _) (by rw [hA]; exact cos_vq _ _)
  rw [M]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [mat4_sub]; exact mat4_symm _ _ _ _ _ _ _ _ _) fun x hx => ?_
  rw [star_trivial, hh x]
  have hrA : A.r = r := by rw [hA]; rfl
  rw [hrA]
  have mono : ∀ u1 u2 v1 v2, (A.bl2 (1 / r ^ 2)).form u1 u2 v1 v2 = (A.bl2 11).form u1 u2 v1 v2 + (1 / r ^ 2 - 11) * (A.e2b * u2 ^ 2) := by
    intros; simp only [Bl.form, At.bl2]; ring
  rw [mono]
  have n2 := e2b_nn H; have n3 : 0 ≤ 1 / r ^ 2 - 11 := by linarith
  have z : (1 / √2 : ℝ) ≠ 0 := by positivity
  have key := (A.bl2 11).form_pos c1 c2 c3 c4 (u1 := r * ((x 0 + x 2) * (1 / √2))) (u2 := r * ((x 1 - x 3) * (1 / √2))) (v1 := (x 0 - x 2) * (1 / √2)) (v2 := (x 1 + x 3) * (1 / √2)) (by
    by_contra hn; push Not at hn; obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
    have a1 := (mul_eq_zero.mp ((mul_eq_zero.mp a1).resolve_left hr.ne')).resolve_right z; have a2 := (mul_eq_zero.mp ((mul_eq_zero.mp a2).resolve_left hr.ne')).resolve_right z
    have a3 := (mul_eq_zero.mp a3).resolve_right z; have a4 := (mul_eq_zero.mp a4).resolve_right z
    exact nz4 hx (by linarith) (by linarith) (by linarith) (by linarith))
  positivity
end
end TCHSH
#print axioms TCHSH.corner3
#print axioms TCHSH.corner2
