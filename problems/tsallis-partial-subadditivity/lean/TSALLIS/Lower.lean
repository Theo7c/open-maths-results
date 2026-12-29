import TSALLIS.Ops

/-! Lower bounds for `(W + β)^p` when `0 ≤ W ≤ 1`, `0 ≤ β ≤ θ`. -/

open Matrix Set
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma pw_mul_self {X : Matrix n n ℂ} (hX : 0 ≤ X) {s : ℝ} (hs : 0 ≤ s) :
    pw s X * X = pw (s + 1) X ∧ X * pw s X = pw (s + 1) X := by
  have hh := (psd.1 hX).1
  have h : ∀ x ∈ spectrum ℝ X, x ^ s * x = x ^ (s + 1) := fun x hx => by
    rw [Real.rpow_add_of_nonneg (spec_nonneg (psd.1 hX) hx) hs zero_le_one, Real.rpow_one]
  constructor
  · nth_rw 2 [← fc_id hh]; rw [pw, fc_mul]; exact fc_congr h
  · nth_rw 1 [← fc_id hh]; rw [pw, fc_mul]; exact fc_congr fun x hx => by rw [mul_comm]; exact h x hx

lemma pw_two {X : Matrix n n ℂ} (hX : 0 ≤ X) {s : ℝ} (hs : 0 ≤ s) :
    X * pw s X * X = pw (s + 2) X := by
  rw [(pw_mul_self hX hs).2, (pw_mul_self hX (by linarith)).1]; congr 1; ring

lemma pw_nn {X : Matrix n n ℂ} (hX : 0 ≤ X) (s : ℝ) : 0 ≤ pw s X := psd.2 (pw_psd s (psd.1 hX))

lemma pw_one {X : Matrix n n ℂ} (hX : 0 ≤ X) : pw 1 X = X := by
  simp only [pw, Real.rpow_one]; exact fc_id (psd.1 hX).1

lemma pw_zero {X : Matrix n n ℂ} (hX : 0 ≤ X) : pw 0 X = 1 := by
  simp only [pw, Real.rpow_zero]; rw [fc_const 1 (psd.1 hX).1, one_smul]

section
open scoped Matrix.Norms.L2Operator

/-- Loewner-Heinz, from Mathlib. -/
lemma pw_mono {X Y : Matrix n n ℂ} (hX : 0 ≤ X) (h : X ≤ Y) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    pw p X ≤ pw p Y := by
  have := CFC.rpow_le_rpow hp h
  rwa [CFC.rpow_eq_cfc_real hX, CFC.rpow_eq_cfc_real (hX.trans h)] at this
end

lemma le_add_nn {W β : Matrix n n ℂ} (hβ : 0 ≤ β) : W ≤ W + β := by
  rw [← sub_nonneg]; simpa using hβ

/-- One resolvent at a time. -/
lemma low_res {W β : Matrix n n ℂ} {θ l : ℝ} (hW : 0 ≤ W) (hW1 : W ≤ (1 : ℝ) • 1) (hβ : 0 ≤ β)
    (hθ : β ≤ θ • 1) (hθ0 : 0 ≤ θ) (hl : 0 < l) :
    0 ≤ β + (l ^ 2) • (rs l (W + β) - rs l W) + θ • (l • rs l W - (l / (1 + l)) • 1) := by
  have hb : 0 ≤ W + β := add_nonneg hW hβ
  obtain ⟨q1, q2⟩ := rs_mul hW hl
  obtain ⟨r1, r2⟩ := rs_mul hb hl
  obtain ⟨n1, n2⟩ := rs_bd hW hl hW1
  set Q := rs l W with hQ
  set B := rs l (W + β) with hB
  have hQh : Q.IsHermitian := rs_herm l W
  have e1 : B - Q = -(Q * β * B) := by
    have : Q * ((W + β + l • 1) - (W + l • 1)) * B = Q - B := by
      rw [mul_sub, sub_mul, q1, mul_assoc, r2, mul_one, one_mul]
    have e : (W + β + l • 1) - (W + l • 1) = β := by abel
    rw [e] at this; rw [this]; abel
  have e2 : B - Q = -(B * β * Q) := by
    have : B * ((W + β + l • 1) - (W + l • 1)) * Q = Q - B := by
      rw [mul_sub, sub_mul, r1, mul_assoc, q2, mul_one, one_mul]
    have e : (W + β + l • 1) - (W + l • 1) = β := by abel
    rw [e] at this; rw [this]; abel
  have e3 : B - Q = -(Q * β * Q) + Q * (β * B * β) * Q := by
    have : B = Q - B * β * Q := by rw [sub_eq_add_neg, ← e2]; abel
    rw [e1]; nth_rw 1 [this]; noncomm_ring
  have p1 : 0 ≤ Q * (β * B * β) * Q := hconj_nn (hconj_nn (rs_nn hb hl) (psd.1 hβ).1) hQh
  set ν := l / (1 + l) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν < 1 := by rw [hν, div_lt_one (by positivity)]; linarith
  have hd : 0 < 1 - ν ^ 2 := by nlinarith
  set h := l • Q - ν • 1 with hh
  have hh0 : 0 ≤ h := sub_nonneg.2 n1
  have hh1 : h ≤ (1 - ν) • 1 := by
    rw [hh, sub_smul, one_smul]; exact sub_le_sub_right n2 _
  have hhh : h.IsHermitian := (psd.1 hh0).1
  have lQ : l • Q = h + ν • 1 := by rw [hh]; abel
  have p2 : 0 ≤ (1 - ν ^ 2)⁻¹ • (((1 - ν ^ 2) • 1 - ν • h) * β * ((1 - ν ^ 2) • 1 - ν • h)) :=
    smul_nn (inv_nonneg.2 hd.le) (hconj_nn hβ
      ((herm_smul_one _).sub (psd.1 (smul_nn hν0.le hh0)).1))
  have p3 : 0 ≤ (1 - ν ^ 2)⁻¹ • (h * (θ • 1 - β) * h) :=
    smul_nn (inv_nonneg.2 hd.le) (hconj_nn (sub_nonneg.2 hθ) hhh)
  have p4 : 0 ≤ ((1 - ν ^ 2)⁻¹ * θ) • ((1 - ν) • h - h * h) :=
    smul_nn (by positivity) (sub_nonneg.2 (sq_le hh0 hh1))
  have p5 : 0 ≤ (θ * (1 - (1 - ν ^ 2)⁻¹ * (1 - ν))) • h := by
    refine smul_nn (mul_nonneg hθ0 (sub_nonneg.2 ?_)) hh0
    rw [inv_mul_le_one₀ hd]; nlinarith
  have hsum := add_nonneg (add_nonneg (add_nonneg (add_nonneg p2 p3) p4) p5)
    (smul_nn (sq_nonneg l) p1)
  convert hsum using 1
  rw [e3]
  have e4 : (l ^ 2) • (-(Q * β * Q) + Q * (β * B * β) * Q)
      = -((h + ν • 1) * β * (h + ν • 1)) + (l ^ 2) • (Q * (β * B * β) * Q) := by
    rw [← lQ]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_neg, sq]
  rw [e4]
  have hi : (1 - ν ^ 2)⁻¹ * (1 - ν ^ 2) = 1 := inv_mul_cancel₀ hd.ne'
  set d := (1 - ν ^ 2)⁻¹ with hd'
  have e5 : d • (((1 - ν ^ 2) • 1 - ν • h) * β * ((1 - ν ^ 2) • 1 - ν • h))
      = (1 - ν ^ 2) • β - ν • (h * β + β * h) + (d * ν ^ 2) • (h * β * h) := by
    have : ((1 - ν ^ 2) • 1 - ν • h) * β * ((1 - ν ^ 2) • 1 - ν • h) =
      ((1 - ν ^ 2) * (1 - ν ^ 2)) • β - ((1 - ν ^ 2) * ν) • (h * β + β * h)
        + (ν ^ 2) • (h * β * h) := by nc
    rw [this, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, hi,
      one_mul, one_mul]
  have e6 : (d * ν ^ 2) • (h * β * h) = d • (h * β * h) - h * β * h := by
    rw [show d * ν ^ 2 = d - 1 by linear_combination -hi, sub_smul, one_smul]
  rw [e5, e6]
  nc

/-- `(W+β)^p ≥ W^p - θ (1 - W^(p-1))`, `1 < p < 2`. -/
lemma low_base {W β : Matrix n n ℂ} {θ : ℝ} (hW : 0 ≤ W) (hW1 : W ≤ (1 : ℝ) • 1) (hβ : 0 ≤ β)
    (hθ : β ≤ θ • 1) (hθ0 : 0 ≤ θ) {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2) :
    pw p W - θ • cfc (fun x : ℝ => 1 - x ^ (p - 1)) W ≤ pw p (W + β) := by
  have hb : 0 ≤ W + β := add_nonneg hW hβ
  have hWh := (psd.1 hW).1
  refine le_of_qf ((cfc_herm _ _).sub (by rw [fc_smul]; exact cfc_herm _ _)) (cfc_herm _ _) fun x => ?_
  have qsub : ∀ X Y : Matrix n n ℂ, qf (X - Y) x = qf X x - qf Y x := fun X Y => by
    simp [qf, sub_mulVec, dotProduct_sub]
  have qadd : ∀ X Y : Matrix n n ℂ, qf (X + Y) x = qf X x + qf Y x := fun X Y => by
    simp [qf, add_mulVec, dotProduct_add]
  have qsmul : ∀ (c : ℝ) (X : Matrix n n ℂ), qf (c • X) x = c * qf X x := fun c X => by
    simp [qf, smul_mulVec, dotProduct_smul]
  have q0 : ∀ X : Matrix n n ℂ, 0 ≤ X → 0 ≤ qf X x := fun X h => by
    have := qf_mono h x; simpa [qf] using this
  have s01 : p - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  -- first power part, then the zeroth power part
  have c1 : Comb fun f => qf (cfc f (W + β)) x - qf (cfc f W) x :=
    (comb_qf (psd.1 hb) x).sub (comb_qf (psd.1 hW) x)
  -- the two orders are joined by treating `x^p = x·x^(p-1)` through one integral
  have key := Comb.integral₂ c1 (((Comb.eval zero_le_one).smul (qf 1 x)).sub (comb_qf (psd.1 hW) x)
    |>.smul θ) s01 (fun l hl => by
      have := q0 _ (low_res hW hW1 hβ hθ hθ0 hl)
      have g1 : cfc (fun x : ℝ => x / (x + l)) W = 1 - l • rs l W := by
        have h1 : cfc (fun _ : ℝ => (1 : ℝ)) W = 1 := by rw [fc_const 1 hWh, one_smul]
        rw [← h1, rs, fc_smul, fc_sub]
        refine fc_congr fun y hy => ?_
        have := spec_nonneg (psd.1 hW) hy
        have : y + l ≠ 0 := by positivity
        field_simp; ring
      simp only [fc_J1 hb hl, fc_J1 hW hl, g1]
      simp only [qsub, qadd, qsmul] at this ⊢
      have h3 : (1 : ℝ) / (1 + l) = 1 - l / (1 + l) := by field_simp; ring
      rw [h3]; linarith)
  have h1 : cfc (fun _ : ℝ => (1 : ℝ)) W = 1 := by rw [fc_const 1 hWh, one_smul]
  rw [qsub, qsmul, ← fc_sub, h1, qsub]
  simp only [pw]
  simp only [Real.one_rpow, show (1 : ℝ) + (p - 1) = p by ring] at key
  linarith

/-- The recursion `p → p + 2`. -/
lemma low_step {W β : Matrix n n ℂ} {θ C p : ℝ} {k : ℝ → ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β)
    (hθ : β ≤ θ • 1) (hθ0 : 0 ≤ θ) (hp : 0 ≤ p) (hC : 0 ≤ C) (hCθ : C * θ ^ 2 < 2)
    (hk : ∀ x ∈ spectrum ℝ W, k x ≤ C)
    (h : pw p W - θ • cfc k W ≤ pw p (W + β)) :
    pw (p + 2) W - θ • cfc (fun x => x ^ 2 * k x
      + (1 - x ^ (p + 1) + θ * x * k x) ^ 2 / (2 - C * θ ^ 2)) W ≤ pw (p + 2) (W + β) := by
  have hb : 0 ≤ W + β := add_nonneg hW hβ
  have hWh := (psd.1 hW).1
  have hbh := (psd.1 hb).1
  have hβh := (psd.1 hβ).1
  set X := pw p W - θ • cfc k W with hX
  have hXe : X = cfc (fun x => x ^ p - θ * k x) W := by rw [hX, pw, fc_smul, fc_sub]
  have hX0 : 0 ≤ X + (θ * C) • 1 := by
    rw [hXe, ← fc_const _ hWh, fc_add]
    refine fc_nonneg fun x hx => ?_
    have := Real.rpow_nonneg (spec_nonneg (psd.1 hW) hx) p
    have := mul_le_mul_of_nonneg_left (hk x hx) hθ0
    linarith
  set g := cfc (fun x => x * (x ^ p - θ * k x)) W with hg
  have g1 : W * X = g := by nth_rw 1 [← fc_id hWh]; rw [hXe, fc_mul]
  have g2 : X * W = g := by
    nth_rw 1 [← fc_id hWh]; rw [hXe, fc_mul]; exact fc_congr fun x _ => mul_comm _ _
  set μ := 2 - C * θ ^ 2 with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  set h' := 1 - g with hh'
  have hh'h : h'.IsHermitian := isHermitian_one.sub (cfc_herm _ _)
  have p1 := hconj_nn (sub_nonneg.2 h) hbh
  have p2 := hconj_nn hX0 hβh
  have p3 := smul_nn (mul_nonneg hθ0 hC) (sub_nonneg.2 (sq_le hβ hθ))
  have p4 := smul_nn (inv_nonneg.2 hμ0.le) (hconj_nn hβ ((herm_smul_one μ).sub hh'h))
  have p5 := smul_nn (inv_nonneg.2 hμ0.le) (hconj_nn (sub_nonneg.2 hθ) hh'h)
  have hsum := add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4) p5
  have hT : pw (p + 2) W - θ • cfc (fun x => x ^ 2 * k x
      + (1 - x ^ (p + 1) + θ * x * k x) ^ 2 / μ) W = W * X * W - (θ * μ⁻¹) • (h' * h') := by
    have h1 : h' = cfc (fun x => 1 - x * (x ^ p - θ * k x)) W := by
      rw [hh', hg, ← fc_sub, fc_const 1 hWh, one_smul]
    rw [g1, h1, hg]
    nth_rw 4 [← fc_id hWh]
    rw [pw, fc_mul, fc_mul, fc_smul, fc_smul, fc_sub, fc_sub]
    refine fc_congr fun x hx => ?_
    have hx0 := spec_nonneg (psd.1 hW) hx
    rw [Real.rpow_add_of_nonneg hx0 hp (by norm_num), Real.rpow_add_of_nonneg hx0 hp zero_le_one,
      Real.rpow_one, Real.rpow_two, div_eq_mul_inv]
    ring
  rw [hT, ← pw_two hb hp, ← sub_nonneg]
  convert hsum using 1
  have hi : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ0.ne'
  have e4 : μ⁻¹ • ((μ • 1 - h') * β * (μ • 1 - h')) = μ • β - (h' * β + β * h')
      + μ⁻¹ • (h' * β * h') := by
    have : (μ • 1 - h') * β * (μ • 1 - h') = (μ * μ) • β - μ • (h' * β + β * h')
      + h' * β * h' := by nc
    rw [this, smul_add, smul_sub, smul_smul, smul_smul, ← mul_assoc, hi, one_mul, one_smul]
  have e1 : (W + β) * (pw p (W + β) - X) * (W + β) = (W + β) * pw p (W + β) * (W + β)
      - (W * X * W + β * g + g * β + β * X * β) := by
    rw [← g1]; nth_rw 2 [g1]; rw [← g2]; noncomm_ring
  have e5 : h' * β + β * h' = (2 : ℝ) • β - (g * β + β * g) := by rw [hh']; nc
  rw [e4, e5, e1, hμ]
  nc

end TSALLIS
