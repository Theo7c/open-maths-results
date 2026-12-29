import TCHSH.Ops
/-! Correctness of the checker's functions: sine, cosine, `sin x / x`, inverse, square root and arcsine. -/
open Finset
namespace TCHSH
open Eval

/-! ### Real analysis -/

theorem exp_split (x : ℝ) (n : ℕ) : ∑ m ∈ range (2 * n), ((x : ℂ) * Complex.I) ^ m / m.factorial =
    ((∑ k ∈ range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial : ℝ) : ℂ)
      + ((∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial : ℝ) : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    have hI : Complex.I ^ (2 * n) = (-1) ^ n := by rw [pow_mul, Complex.I_sq]
    rw [mul_pow, mul_pow, pow_succ Complex.I, hI]; push_cast; ring

theorem trig_tail {x : ℝ} {n : ℕ} (hx : |x| / (2 * n).succ ≤ 1 / 2) :
    |Real.cos x - ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial| ≤ |x| ^ (2 * n) / (2 * n).factorial * 2 ∧
    |Real.sin x - ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial| ≤ |x| ^ (2 * n) / (2 * n).factorial * 2 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * n) (by rw [hn]; exact hx)
  rw [hn, exp_split, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  set C := ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial
  set D := ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial
  have e : (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I - ((C : ℂ) + (D : ℂ) * Complex.I)
      = ((Real.cos x - C : ℝ) : ℂ) + ((Real.sin x - D : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e] at h
  constructor
  · refine le_trans ?_ h
    have := Complex.abs_re_le_norm (((Real.cos x - C : ℝ) : ℂ) + ((Real.sin x - D : ℝ) : ℂ) * Complex.I)
    rwa [show (((Real.cos x - C : ℝ) : ℂ) + ((Real.sin x - D : ℝ) : ℂ) * Complex.I).re = Real.cos x - C by
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]; ring] at this
  · refine le_trans ?_ h
    have := Complex.abs_im_le_norm (((Real.cos x - C : ℝ) : ℂ) + ((Real.sin x - D : ℝ) : ℂ) * Complex.I)
    rwa [show (((Real.cos x - C : ℝ) : ℂ) + ((Real.sin x - D : ℝ) : ℂ) * Complex.I).im = Real.sin x - D by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, Complex.ofReal_im]; ring] at this

theorem half_le_sin_sub {u v : ℝ} (hu : -1 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : (v - u) / 2 ≤ Real.sin v - Real.sin u := by
  have h := (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv (f := Real.sin) (C := 1 / 2) Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn (fun x hx => by
      rw [interior_Icc] at hx
      rw [Real.deriv_sin]
      have := Real.one_sub_sq_div_two_le_cos (x := x)
      nlinarith [hx.1, hx.2]) u (Set.left_mem_Icc.mpr huv) v (Set.right_mem_Icc.mpr huv) huv
  linarith

theorem arcsin_near {R X δ : ℝ} (hR : |R| ≤ 9 / 10) (hd : δ ≤ 1 / 20) (h : |Real.sin R - X| ≤ δ) : |Real.arcsin X - R| ≤ 2 * δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans h
  rw [abs_le] at *
  have hpi := Real.pi_gt_three
  constructor
  · have h1 := half_le_sin_sub (u := R - 2 * δ) (v := R) (by linarith) (by linarith) (by linarith)
    have : R - 2 * δ ≤ Real.arcsin X := (Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).mpr (by linarith)
    linarith
  · have h1 := half_le_sin_sub (u := R) (v := R + 2 * δ) (by linarith) (by linarith) (by linarith)
    have : Real.arcsin X ≤ R + 2 * δ := (Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩).mpr (by linarith)
    linarith

theorem inv_near {R X ε : ℝ} (hε : ε ≤ 1 / 2) (h : |1 - X * R| ≤ ε) : |X⁻¹ - R| ≤ 2 * |R| * ε := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans h
  have h1 : 1 / 2 ≤ X * R := by rw [abs_le] at h; linarith [h.2]
  have hX : X ≠ 0 := by rintro rfl; norm_num at h1
  have hR : R ≠ 0 := by rintro rfl; norm_num at h1
  have e : X⁻¹ - R = R * (1 - X * R) / (X * R) := by field_simp
  rw [e, abs_div, abs_mul, abs_of_pos (by linarith : 0 < X * R), div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left h (abs_nonneg R)
  nlinarith [mul_nonneg (abs_nonneg R) h0]

theorem sqrt_near {R X m δ : ℝ} (hm : 0 < m) (hR : m ≤ R) (h : |R * R - X| ≤ δ) : |√X - R| ≤ δ / m := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans h
  rw [le_div_iff₀ hm]
  rcases le_total 0 X with hX | hX
  · have hs := Real.sqrt_nonneg X
    have e : X - R * R = (√X - R) * (√X + R) := by have := Real.mul_self_sqrt hX; nlinarith
    rw [abs_sub_comm, e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √X + R)] at h
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h
  · rw [Real.sqrt_eq_zero_of_nonpos hX, zero_sub, abs_neg, abs_of_pos (by linarith)]
    rw [abs_le] at h; nlinarith [h.2]

/-! ### The checker -/

/-- Horner's rule with signed coefficients, highest first -/
noncomputable def horn (Z : ℝ) : List (Bool × ℝ) → ℝ → ℝ
  | [], R => R
  | q :: l, R => horn Z l (R * Z + sg q.1 q.2)

section
variable {K L : Finset ℕ} {c : Cst} {z : ℕ → ℝ} {k : TM → Bool}

theorem Good.abs_le {t : TM} {X : ℝ} (g0 : Geo K L z) (h : Good K z t X) : |X * 2 ^ 60| ≤ (t.a : ℝ) + t.e := by
  obtain ⟨-, f, -, ha, he⟩ := h
  have h1 : |ev K z f| ≤ t.a := by
    have := abs_ev_le (fun i hi => g0.le i (g0.sub hi)) f; rwa [cast_natAbs, ha] at this
  have := abs_add_le (X * 2 ^ 60 - ev K z f) (ev K z f); rw [sub_add_cancel] at this; linarith

theorem Good.exact {t : TM} {X : ℝ} (h : Good K z t X) : ∃ X', Good K z (Eval.exact t) X' := by
  obtain ⟨hb, f, hf, ha, -⟩ := h
  exact ⟨ev K z f / 2 ^ 60, hb, f, hf, ha, by simp [Eval.exact]⟩

/-- replace the error of an exact polynomial `R` to describe a nearby number `Y` -/
theorem Good.near {t : TM} {R Y : ℝ} {e : ℕ} (h : Good K z t R) (h0 : t.e = 0) (hY : |Y - R| * 2 ^ 60 ≤ (e : ℝ)) :
    Good K z ⟨t.U, e, t.a⟩ Y := by
  obtain ⟨hb, f, hf, ha, he⟩ := h
  refine ⟨hb, f, hf, ha, ?_⟩
  rw [h0, Nat.cast_zero] at he
  have h1 := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  rw [← h1, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]; exact hY

theorem small_ok {t : TM} {X : ℝ} {b : Bool} (g0 : Geo K L z) (h : Good K z t X) (hs : small t b = true) : |X| ≤ 8 / 5 ∧ b = true := by
  obtain ⟨h1, h2⟩ := need_iff hs
  refine ⟨?_, h2⟩
  have h1 : t.a + t.e ≤ 1844674407370955161 := Nat.le_of_ble_eq_true h1
  have h3 := h.abs_le g0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)] at h3
  have h4 : (t.a : ℝ) + t.e ≤ 1844674407370955161 := by exact_mod_cast h1
  have : |X| * 2 ^ 60 ≤ 1844674407370955161 := h3.trans h4
  norm_num at this ⊢; linarith

variable (hc : CstFor K L c) (g0 : Geo K L z)
include hc g0

theorem series_ok {t : TM} {Z : ℝ} (ht : Good K z t Z) : ∀ (l : List (Bool × ℕ)) (l' : List (Bool × ℝ)),
    List.Forall₂ (fun q q' => q.1 = q'.1 ∧ |q'.2 * 2 ^ 60 - (q.2 : ℝ)| ≤ 1) l l' → ∀ (r : TM) (R : ℝ), Good K z r R →
    Eval.series c t l r k = true → ∃ r', Good K z r' (horn Z l' R) ∧ k r' = true := by
  intro l l' hl
  induction hl with
  | nil => intro r R hr h; exact ⟨r, hr, h⟩
  | cons hq _ ih =>
    intro r R hr h
    obtain ⟨u, hu, h⟩ := mul_ok hc g0 hr ht h
    obtain ⟨v, hv, h⟩ := addc_ok hc g0 (by simpa using hq.2) hu h
    rw [hq.1] at hv
    exact ih v _ hv h
end
end TCHSH
#print axioms TCHSH.trig_tail
#print axioms TCHSH.arcsin_near
#print axioms TCHSH.series_ok
