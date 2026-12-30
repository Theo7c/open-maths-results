import Nufft.Construct
import Nufft.Quotient
import Nufft.CosProd
/-!
# An explicit generator for `σ = 2`

`f(s) = cos (πθ √(s - d)) (s - y₀)(s - y₁) / ((s - z₀)(s - z₁))` with `d = 0.68`, `θ = 0.785`,
`y₀ = 0.92`, `y₁ = 4.54`, where `z₀, z₁` are the first two zeros of the cosine.
-/
open Filter Topology Finset

namespace Nufft

/-! ### Log-concavity -/

/-- Non-negative and log-concave on `I` (stated without logarithms). -/
def LC (h : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ s ∈ I, 0 ≤ h s) ∧ ∀ a ∈ I, ∀ c ∈ I, ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
    h a ^ l * h c ^ m ≤ h (l * a + m * c)

lemma LC.mul {h k : ℝ → ℝ} {I : Set ℝ} (hh : LC h I) (hk : LC k I) :
    LC (fun s => h s * k s) I := by
  refine ⟨fun s hs => mul_nonneg (hh.1 s hs) (hk.1 s hs), fun a ha c hc l m hl hm hlm => ?_⟩
  have h1 := hh.2 a ha c hc l m hl hm hlm
  have h2 := hk.2 a ha c hc l m hl hm hlm
  have a1 := hh.1 a ha
  have a2 := hh.1 c hc
  have a3 := hk.1 a ha
  have a4 := hk.1 c hc
  simp only
  rw [Real.mul_rpow a1 a3, Real.mul_rpow a2 a4]
  calc _ = (h a ^ l * h c ^ m) * (k a ^ l * k c ^ m) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

lemma LC.affine {u v : ℝ} {I : Set ℝ} (h : ∀ s ∈ I, 0 ≤ u + v * s) :
    LC (fun s => u + v * s) I := by
  refine ⟨h, fun a ha c hc l m hl hm hlm => ?_⟩
  refine (Real.geom_mean_le_arith_mean2_weighted hl hm (h a ha) (h c hc) hlm).trans ?_
  apply le_of_eq
  linear_combination u * hlm

lemma LC.prod {h : ℕ → ℝ → ℝ} {I : Set ℝ} (hh : ∀ k, LC (h k) I) (n : ℕ) :
    LC (fun s => ∏ k ∈ range n, h k s) I := by
  induction n with
  | zero => simpa using LC.affine (u := 1) (v := 0) (I := I) (by simp)
  | succ n ih => simp_rw [prod_range_succ]; exact ih.mul (hh n)

lemma LC.min_le {h : ℝ → ℝ} {I : Set ℝ} (hh : LC h I) {a s c : ℝ} (ha : a ∈ I) (hc : c ∈ I)
    (h1 : a ≤ s) (h2 : s ≤ c) : min (h a) (h c) ≤ h s := by
  have hs : s ∈ segment ℝ a c := by rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩
  obtain ⟨l, m, hl, hm, hlm, rfl⟩ := hs
  refine le_trans ?_ (hh.2 a ha c hc l m hl hm hlm)
  have h0 : 0 ≤ min (h a) (h c) := le_min (hh.1 a ha) (hh.1 c hc)
  calc min (h a) (h c) = min (h a) (h c) ^ l * min (h a) (h c) ^ m := by
        rw [← Real.rpow_add_of_nonneg h0 hl hm, hlm, Real.rpow_one]
    _ ≤ _ := by
        gcongr
        · exact Real.rpow_nonneg (hh.1 a ha) _
        · exact min_le_left _ _
        · exact min_le_right _ _

/-! ### Numerical bounds for `cos` and `cosh` -/

lemma cos_le_of_le {y₀ y : ℝ} (h0 : 0 ≤ y₀) (h1 : y₀ ≤ 1) (h : y₀ ≤ y) (hy : y ≤ Real.pi) :
    Real.cos y ≤ 1 - y₀^2/2 + y₀^4 * (5/96) := by
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi h0 hy h
  have h3 := (abs_le.mp (Real.cos_bound (x := y₀) (by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at h3
  linarith

/-- Upper bound for `cosh` from a Taylor polynomial at `x/2`. -/
lemma cosh_le_num {x U L : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2)
    (hU : ∑ m ∈ range 9, (x/2)^m / m.factorial + (x/2)^9 * (9 + 1) / (Nat.factorial 9 * 9) ≤ U)
    (hL : L ≤ ∑ m ∈ range 9, x^m / m.factorial) (hL0 : 0 < L) :
    Real.cosh x ≤ (U^2 + 1 / L) / 2 := by
  have h2 := (Real.exp_bound' (x := x/2) (by linarith) (by linarith) (n := 9) (by norm_num))
  have h3 := Real.sum_le_exp_of_nonneg h0 9
  have e1 : Real.exp x = Real.exp (x/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : Real.exp (x/2) ≤ U := h2.trans (by exact_mod_cast hU)
  have h5 : Real.exp x ≤ U^2 := by rw [e1]; gcongr
  have h6 : Real.exp (-x) ≤ 1 / L := by
    rw [Real.exp_neg, ← one_div]; gcongr; exact hL.trans h3
  rw [Real.cosh_eq]; linarith

/-- Lower bound for `cosh`. -/
lemma le_cosh_num {x U L : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2)
    (hU : ∑ m ∈ range 9, (x/2)^m / m.factorial + (x/2)^9 * (9 + 1) / (Nat.factorial 9 * 9) ≤ U)
    (hL : L ≤ ∑ m ∈ range 9, x^m / m.factorial) :
    (L + 1 / U^2) / 2 ≤ Real.cosh x := by
  have h2 := (Real.exp_bound' (x := x/2) (by linarith) (by linarith) (n := 9) (by norm_num))
  have h3 := Real.sum_le_exp_of_nonneg h0 9
  have e1 : Real.exp x = Real.exp (x/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : Real.exp (x/2) ≤ U := h2.trans (by exact_mod_cast hU)
  have h5 : Real.exp x ≤ U^2 := by rw [e1]; gcongr
  have h6 : 1 / U^2 ≤ Real.exp (-x) := by
    rw [Real.exp_neg, ← one_div]; have := Real.exp_pos x; gcongr
  rw [Real.cosh_eq]; linarith

/-! ### The function -/

/-- first zero of the cosine, `0.68 + 0.25/0.785²` -/
noncomputable def z₀ : ℝ := 0.68 + 0.25 / 0.785^2
/-- second zero of the cosine, `0.68 + 2.25/0.785²` -/
noncomputable def z₁ : ℝ := 0.68 + 2.25 / 0.785^2

lemma z₀_bounds : 1.0856 < z₀ ∧ z₀ < 1.0857 := by unfold z₀; constructor <;> norm_num
lemma z₁_bounds : 4.3312 < z₁ ∧ z₁ < 4.3313 := by unfold z₁; constructor <;> norm_num

/-- the partial products that converge to the generator -/
noncomputable def pp (n : ℕ) (s : ℝ) : ℝ :=
  (4 * 0.785^4 / 2.25) * ((0.92 - s) * (4.54 - s)) *
    ∏ k ∈ range n, (1 - 0.785^2 * (s - 0.68) / ((k:ℝ) + 5/2)^2)

lemma factor_nonneg {s : ℝ} (hs : s ≤ 4.54) (k : ℕ) :
    0 ≤ 1 - 0.785^2 * (s - 0.68) / ((k:ℝ) + 5/2)^2 := by
  rw [sub_nonneg, div_le_one (by positivity)]
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma pp_antitone (n : ℕ) {s s' : ℝ} (h : s ≤ s') (h' : s' ≤ 0.92) : pp n s' ≤ pp n s := by
  unfold pp
  have h1 : (0.92 - s') * (4.54 - s') ≤ (0.92 - s) * (4.54 - s) := by nlinarith
  have h2 : ∏ k ∈ range n, (1 - 0.785^2 * (s' - 0.68) / ((k:ℝ) + 5/2)^2) ≤
      ∏ k ∈ range n, (1 - 0.785^2 * (s - 0.68) / ((k:ℝ) + 5/2)^2) :=
    Finset.prod_le_prod₀ (fun k _ => factor_nonneg (by linarith) k) fun k _ => by gcongr
  have h3 : 0 ≤ ∏ k ∈ range n, (1 - 0.785^2 * (s' - 0.68) / ((k:ℝ) + 5/2)^2) :=
    prod_nonneg fun k _ => factor_nonneg (by linarith) k
  have h4 : 0 ≤ (0.92 - s) * (4.54 - s) := mul_nonneg (by linarith) (by linarith)
  exact mul_le_mul (by gcongr) h2 h3 (by positivity)

lemma pp_LC (n : ℕ) : LC (fun s => -pp n s) (Set.Icc 0.92 4.54) := by
  have h1 : LC (fun s : ℝ => (-0.92 : ℝ) + 1 * s) (Set.Icc 0.92 4.54) :=
    LC.affine fun s hs => by linarith [hs.1]
  have h2 : LC (fun s : ℝ => (4.54 : ℝ) + (-1) * s) (Set.Icc 0.92 4.54) :=
    LC.affine fun s hs => by linarith [hs.2]
  have h0 : LC (fun s : ℝ => (4 * 0.785^4 / 2.25 : ℝ) + 0 * s) (Set.Icc 0.92 4.54) :=
    LC.affine fun s hs => by norm_num
  have h3 : LC (fun s : ℝ => ∏ k ∈ range n, ((1 + 0.785^2 * 0.68 / ((k:ℝ) + 5/2)^2) +
      (-(0.785^2 / ((k:ℝ) + 5/2)^2)) * s)) (Set.Icc 0.92 4.54) := by
    refine LC.prod (fun k => LC.affine fun s hs => ?_) n
    have := factor_nonneg hs.2 k
    convert this using 1
    ring
  convert (h0.mul (h1.mul h2)).mul h3 using 2 with s
  unfold pp
  have : ∏ k ∈ range n, (1 - 0.785^2 * (s - 0.68) / ((k:ℝ) + 5/2)^2) =
      ∏ k ∈ range n, ((1 + 0.785^2 * 0.68 / ((k:ℝ) + 5/2)^2) +
        (-(0.785^2 / ((k:ℝ) + 5/2)^2)) * s) := prod_congr rfl fun k _ => by ring
  rw [this]; ring

lemma tendsto_pp {s : ℝ} (h0 : s ≠ z₀) (h1 : s ≠ z₁) :
    Tendsto (fun n => pp n s) atTop (𝓝 (cosq ((Real.pi * 0.785)^2 * (s - 0.68)) *
      ((s^2 + (-5.46) * s + 4.1768) / ((s - z₀) * (s - z₁))))) := by
  have a0 : s - z₀ ≠ 0 := sub_ne_zero.mpr h0
  have a1 : s - z₁ ≠ 0 := sub_ne_zero.mpr h1
  have h := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_cosq_prod (0.785^2 * (s - 0.68)))
  have e : Real.pi^2 * (0.785^2 * (s - 0.68)) = (Real.pi * 0.785)^2 * (s - 0.68) := by ring
  rw [e] at h
  refine (h.mul_const ((s^2 + (-5.46) * s + 4.1768) / ((s - z₀) * (s - z₁)))).congr fun n => ?_
  rw [prod_range_succ', prod_range_succ']
  have e2 : ∏ k ∈ range n, (1 - 0.785^2 * (s - 0.68) / (((k + 1 + 1 : ℕ):ℝ) + 1/2)^2) =
      ∏ k ∈ range n, (1 - 0.785^2 * (s - 0.68) / ((k:ℝ) + 5/2)^2) :=
    prod_congr rfl fun k _ => by push_cast; congr 3; ring
  rw [e2]
  unfold pp
  have f0 : 1 - 0.785^2 * (s - 0.68) / (((0:ℕ):ℝ) + 1/2)^2 = -(4 * 0.785^2) * (s - z₀) := by
    unfold z₀; push_cast; ring
  have f1 : 1 - 0.785^2 * (s - 0.68) / (((0 + 1:ℕ):ℝ) + 1/2)^2 = -(0.785^2/2.25) * (s - z₁) := by
    unfold z₁; push_cast; ring
  rw [f0, f1]
  generalize ∏ k ∈ range n, (1 - 0.785^2 * (s - 0.68) / ((k:ℝ) + 5/2)^2) = P
  field_simp
  ring

set_option maxHeartbeats 1600000 in
-- one long proof with many numerical steps
/-- The generator for `σ = 2` (`b = 1/4`), with rate `0.7299`. -/
theorem generator_two : Nonempty (Generator (1/4) 0.785 (Real.pi * 0.785 * 0.7299)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨z01, z02⟩ := z₀_bounds
  obtain ⟨z11, z12⟩ := z₁_bounds
  have zero0 : cosq ((Real.pi * 0.785)^2 * (z₀ - 0.68)) = 0 := by
    have : (Real.pi * 0.785)^2 * (z₀ - 0.68) = (Real.pi * ((0:ℕ) + 1/2))^2 := by
      unfold z₀; push_cast; ring
    rw [this, cosq_half_int]
  have zero1 : cosq ((Real.pi * 0.785)^2 * (z₁ - 0.68)) = 0 := by
    have : (Real.pi * 0.785)^2 * (z₁ - 0.68) = (Real.pi * ((1:ℕ) + 1/2))^2 := by
      unfold z₁; push_cast; ring
    rw [this, cosq_half_int]
  obtain ⟨f, fr, fd, freal, frc, fgrow, fform⟩ := exists_quotient (-5.46) 4.1768
    (by norm_num : (0:ℝ) ≤ 0.68) (by positivity : 0 ≤ Real.pi * 0.785) zero0 zero1
    (by linarith : z₀ < z₁).ne
  have flim : ∀ s, s ≠ z₀ → s ≠ z₁ → Tendsto (fun n => pp n s) atTop (𝓝 (fr s)) :=
    fun s h0 h1 => by rw [fform s h0 h1]; exact tendsto_pp h0 h1
  -- monotone up to `0.92`
  have anti : ∀ s s', s ≤ s' → s' ≤ 0.92 → fr s' ≤ fr s := fun s s' h h' =>
    le_of_tendsto_of_tendsto' (flim s' (by linarith : s' < z₀).ne (by linarith : s' < z₁).ne)
      (flim s (by linarith : s < z₀).ne (by linarith : s < z₁).ne) fun n => pp_antitone n h h'
  -- unimodal between `0.92` and `4.54`
  have uni : ∀ a s c, 0.92 ≤ a → a ≤ s → s ≤ c → c ≤ 4.54 → a ≠ z₀ → a ≠ z₁ → s ≠ z₀ → s ≠ z₁ →
      c ≠ z₀ → c ≠ z₁ → min (-fr a) (-fr c) ≤ -fr s := by
    intro a s c h1 h2 h3 h4 ha0 ha1 hs0 hs1 hc0 hc1
    refine le_of_tendsto_of_tendsto' ((flim a ha0 ha1).neg.min (flim c hc0 hc1).neg)
      (flim s hs0 hs1).neg fun n => ?_
    exact (pp_LC n).min_le (a := a) (c := c) ⟨h1, by linarith⟩ ⟨by linarith, h4⟩ h2 h3
  have sgn : ∀ s, 0.92 ≤ s → s ≤ 4.54 → s ≠ z₀ → s ≠ z₁ → fr s ≤ 0 := by
    intro s h1 h2 h3 h4
    refine le_of_tendsto' (flim s h3 h4) fun n => ?_
    have := (pp_LC n).1 s ⟨h1, h2⟩
    simp only at this; linarith
  -- values at special points
  have val : ∀ s x R : ℝ, 0 ≤ s - 0.68 → s ≠ z₀ → s ≠ z₁ → x = Real.pi * 0.785 * √(s - 0.68) →
      R = (s^2 + (-5.46) * s + 4.1768) / ((s - z₀) * (s - z₁)) → fr s = Real.cos x * R := by
    intro s x R h h0 h1 hx hR
    have e : (Real.pi * 0.785)^2 * (s - 0.68) = (Real.pi * 0.785 * √(s - 0.68))^2 := by
      rw [mul_pow (Real.pi * 0.785), Real.sq_sqrt h]
    rw [fform s h0 h1, hR, hx, e, cosq_sq]
  have val' : ∀ s x R : ℝ, 0 ≤ 0.68 - s → s ≠ z₀ → s ≠ z₁ → x = Real.pi * 0.785 * √(0.68 - s) →
      R = (s^2 + (-5.46) * s + 4.1768) / ((s - z₀) * (s - z₁)) → fr s = Real.cosh x * R := by
    intro s x R h h0 h1 hx hR
    have e : (Real.pi * 0.785)^2 * (s - 0.68) = -(Real.pi * 0.785 * √(0.68 - s))^2 := by
      rw [mul_pow (Real.pi * 0.785), Real.sq_sqrt h]; ring
    rw [fform s h0 h1, hR, hx, e, cosq_neg_sq]
  -- `s = 9/16`
  have v1 : fr (9/16) ≤ 1 := by
    have hs : √(0.68 - 9/16) ≤ 0.34279 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [val' (9/16) _ _ (by norm_num) (by linarith : (9/16:ℝ) < z₀).ne
      (by linarith : (9/16:ℝ) < z₁).ne rfl rfl]
    have hx : Real.pi * 0.785 * √(0.68 - 9/16) ≤ 0.84538 := by
      calc _ ≤ (3.1416:ℝ) * 0.785 * 0.34279 := by gcongr
        _ ≤ _ := by norm_num
    have hc : Real.cosh (Real.pi * 0.785 * √(0.68 - 9/16)) ≤ 1.38 := by
      have h1 : Real.cosh (Real.pi * 0.785 * √(0.68 - 9/16)) ≤ Real.cosh 0.84538 := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
        exact hx
      refine h1.trans ((cosh_le_num (U := 1.5262) (L := 2.328) (by norm_num) (by norm_num) ?_ ?_
        (by norm_num)).trans (by norm_num)) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hR : ((9/16:ℝ)^2 + (-5.46) * (9/16) + 4.1768) / ((9/16 - z₀) * (9/16 - z₁)) ≤ 0.7214 := by
      unfold z₀ z₁; norm_num
    have hR0 : 0 ≤ ((9/16:ℝ)^2 + (-5.46) * (9/16) + 4.1768) / ((9/16 - z₀) * (9/16 - z₁)) := by
      unfold z₀ z₁; norm_num
    calc _ ≤ (1.38:ℝ) * 0.7214 := by gcongr
      _ ≤ 1 := by norm_num
  -- `s = 25/16`
  have v2 : -1 ≤ fr (25/16) := by
    have hs : √(25/16 - 0.68) ≤ 0.93942 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [val (25/16) _ _ (by norm_num) (by linarith : z₀ < 25/16).ne'
      (by linarith : (25/16:ℝ) < z₁).ne rfl rfl]
    set x := Real.pi * 0.785 * √(25/16 - 0.68) with hx
    have hx0 : 0 ≤ x := by positivity
    have hy : 0.8248 ≤ Real.pi - x := by
      have : x ≤ Real.pi * 0.785 * 0.93942 := by rw [hx]; gcongr
      nlinarith
    have hc := cos_le_of_le (by norm_num) (by norm_num) hy (by linarith)
    rw [Real.cos_pi_sub] at hc
    have hR : ((25/16:ℝ)^2 + (-5.46) * (25/16) + 4.1768) / ((25/16 - z₀) * (25/16 - z₁)) ≤ 1.45 := by
      unfold z₀ z₁; norm_num
    have hR0 : 0 ≤ ((25/16:ℝ)^2 + (-5.46) * (25/16) + 4.1768) /
        ((25/16 - z₀) * (25/16 - z₁)) := by
      unfold z₀ z₁; norm_num
    norm_num at hc
    nlinarith
  -- `s = 49/16`
  have v3 : -1 ≤ fr (49/16) := by
    have hs : 1.5435 ≤ √(49/16 - 0.68) := Real.le_sqrt_of_sq_le (by norm_num)
    have hs' : √(49/16 - 0.68) ≤ 1.544 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [val (49/16) _ _ (by norm_num) (by linarith : z₀ < 49/16).ne'
      (by linarith : (49/16:ℝ) < z₁).ne rfl rfl]
    set x := Real.pi * 0.785 * √(49/16 - 0.68) with hx
    have hx1 : Real.pi * 0.785 * 1.5435 ≤ x := by rw [hx]; gcongr
    have hx2 : x ≤ Real.pi * 0.785 * 1.544 := by rw [hx]; gcongr
    have hc := cos_le_of_le (y₀ := 0.6647) (y := x - Real.pi) (by norm_num) (by norm_num)
      (by nlinarith) (by nlinarith)
    rw [Real.cos_sub_pi] at hc
    have hR : ((49/16:ℝ)^2 + (-5.46) * (49/16) + 4.1768) / ((49/16 - z₀) * (49/16 - z₁)) ≤
        1.2622 := by
      unfold z₀ z₁; norm_num
    have hR0 : 0 ≤ ((49/16:ℝ)^2 + (-5.46) * (49/16) + 4.1768) /
        ((49/16 - z₀) * (49/16 - z₁)) := by
      unfold z₀ z₁; norm_num
    norm_num at hc
    nlinarith
  -- a point in the gap
  obtain ⟨m, hm1, hm2, vm⟩ : ∃ m : ℝ, 25/16 < m ∧ m < 49/16 ∧ fr m < -1 := by
    refine ⟨0.68 + (1/0.785)^2, by norm_num, by norm_num, ?_⟩
    have h1 : z₀ < 0.68 + (1/0.785)^2 := z02.trans (by norm_num)
    have h2 : 0.68 + (1/0.785)^2 < z₁ := lt_trans (by norm_num) z11
    rw [val _ Real.pi _ (by norm_num) h1.ne' h2.ne (by
      rw [add_sub_cancel_left, Real.sqrt_sq (by norm_num)]; ring) rfl, Real.cos_pi]
    unfold z₀ z₁
    norm_num
  -- `s = 1/16`
  have v0 : Real.cosh (Real.pi * 0.785 * 0.7299) ≤ fr (1/16) := by
    have hs : 0.78581 ≤ √(0.68 - 1/16) := Real.le_sqrt_of_sq_le (by norm_num)
    rw [val' (1/16) _ _ (by norm_num) (by linarith : (1/16:ℝ) < z₀).ne
      (by linarith : (1/16:ℝ) < z₁).ne rfl rfl]
    have hx : (1.9378:ℝ) ≤ Real.pi * 0.785 * √(0.68 - 1/16) := by
      calc _ ≤ (3.1415:ℝ) * 0.785 * 0.78581 := by norm_num
        _ ≤ _ := by gcongr
    have hc : (3.5429:ℝ) ≤ Real.cosh (Real.pi * 0.785 * √(0.68 - 1/16)) := by
      have h1 : Real.cosh 1.9378 ≤ Real.cosh (Real.pi * 0.785 * √(0.68 - 1/16)) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
        exact hx
      refine le_trans ?_ ((le_cosh_num (U := 2.6353) (L := 6.942) (by norm_num) (by norm_num)
        ?_ ?_).trans h1) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hc' : Real.cosh (Real.pi * 0.785 * 0.7299) ≤ 3.109 := by
      have h1 : Real.cosh (Real.pi * 0.785 * 0.7299) ≤ Real.cosh 1.80005 := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
        linarith
      refine h1.trans ((cosh_le_num (U := 2.45967) (L := 6.04) (by norm_num) (by norm_num) ?_ ?_
        (by norm_num)).trans (by norm_num)) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hR : (0.879:ℝ) ≤ ((1/16:ℝ)^2 + (-5.46) * (1/16) + 4.1768) /
        ((1/16 - z₀) * (1/16 - z₁)) := by
      unfold z₀ z₁; norm_num
    calc _ ≤ (3.5429:ℝ) * 0.879 := hc'.trans (by norm_num)
      _ ≤ _ := by gcongr
  -- extend bounds over the two removable points by continuity
  have ext : ∀ a c : ℝ, a < c → (∀ s, a ≤ s → s ≤ c → s ≠ z₀ → s ≠ z₁ → |fr s| ≤ 1) →
      ∀ s, a ≤ s → s ≤ c → |fr s| ≤ 1 := by
    intro a c hac h s hs1 hs2
    have hcl : IsClosed {s | |fr s| ≤ 1} := isClosed_le frc.abs continuous_const
    have hd : Dense (({z₀, z₁} : Set ℝ)ᶜ) := (Set.Finite.countable (by simp)).dense_compl ℝ
    have hsub : Set.Ioo a c ∩ ({z₀, z₁} : Set ℝ)ᶜ ⊆ {s | |fr s| ≤ 1} := by
      rintro x ⟨hx, hx'⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx'
      exact h x hx.1.le hx.2.le hx'.1 hx'.2
    have h1 : closure (Set.Ioo a c) ⊆ closure (Set.Ioo a c ∩ ({z₀, z₁} : Set ℝ)ᶜ) :=
      closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    have h2 : s ∈ closure (Set.Ioo a c) := by rw [closure_Ioo hac.ne]; exact ⟨hs1, hs2⟩
    exact hcl.closure_subset_iff.mpr hsub (h1 h2)
  have nz : ∀ s, 1.0857 ≤ s → s ≤ 4.3312 → s ≠ z₀ ∧ s ≠ z₁ := fun s h1 h2 =>
    ⟨(by linarith : z₀ < s).ne', (by linarith : s < z₁).ne⟩
  refine ⟨⟨f, fr, fd, freal, fgrow, ?_, ?_, ?_⟩⟩
  · intro s h1 h2
    norm_num at h1 h2
    refine ext (9/16) (25/16) (by norm_num) (fun s h1 h2 hs0 hs1 => ?_) s h1 h2
    rcases le_total s 0.92 with h | h
    · have h3 := anti (9/16) s h1 h
      have h4 : 0 ≤ fr s := by
        have := anti s 0.92 h le_rfl
        have h5 : fr 0.92 = 0 := by
          rw [fform 0.92 (by linarith : (0.92:ℝ) < z₀).ne (by linarith : (0.92:ℝ) < z₁).ne]
          norm_num
        linarith
      rw [abs_of_nonneg h4]; linarith
    · have h3 := sgn s h (by linarith) hs0 hs1
      rw [abs_of_nonpos h3]
      by_contra hc
      push Not at hc
      have h4 := uni s (25/16) m h h2 hm1.le (by linarith) hs0 hs1
        (nz _ (by norm_num) (by norm_num)).1 (nz _ (by norm_num) (by norm_num)).2
        (nz m (by linarith) (by linarith)).1 (nz m (by linarith) (by linarith)).2
      have : 1 < min (-fr s) (-fr m) := lt_min hc (by linarith)
      linarith
  · intro s h1
    norm_num at h1
    rcases le_total s 4.54 with h | h
    · refine ext (49/16) 4.54 (by norm_num) (fun s h1 h2 hs0 hs1 => ?_) s h1 h
      have h3 := sgn s (by linarith) h2 hs0 hs1
      rw [abs_of_nonpos h3]
      by_contra hc
      push Not at hc
      have h4 := uni m (49/16) s (by linarith) hm2.le h1 h2
        (nz m (by linarith) (by linarith)).1 (nz m (by linarith) (by linarith)).2
        (nz _ (by norm_num) (by norm_num)).1 (nz _ (by norm_num) (by norm_num)).2 hs0 hs1
      have : 1 < min (-fr m) (-fr s) := lt_min (by linarith) hc
      linarith
    · rw [fform s (by linarith : z₀ < s).ne' (by linarith : z₁ < s).ne', abs_mul]
      have h2 : |cosq ((Real.pi * 0.785)^2 * (s - 0.68))| ≤ 1 :=
        abs_cosq_le (mul_nonneg (by positivity) (by linarith))
      have hpos : 0 < (s - z₀) * (s - z₁) := mul_pos (by linarith) (by linarith)
      have h3 : |(s^2 + (-5.46) * s + 4.1768) / ((s - z₀) * (s - z₁))| ≤ 1 := by
        have hnum : 0 ≤ s^2 + (-5.46) * s + 4.1768 := by nlinarith
        rw [abs_of_nonneg (div_nonneg hnum hpos.le), div_le_one hpos]
        have : (s - z₀) * (s - z₁) = s^2 - (z₀ + z₁) * s + z₀ * z₁ := by ring
        rw [this]
        have h4 : z₀ * z₁ ≥ 1.0856 * 4.3312 := by
          have : (0:ℝ) < 1.0856 := by norm_num
          gcongr
        have h5 : (z₀ + z₁) * s ≤ 5.417 * s := by gcongr; linarith
        nlinarith
      calc _ ≤ (1:ℝ) * 1 := by gcongr
        _ = 1 := one_mul 1
  · intro s h1 h2
    norm_num at h2
    exact v0.trans (anti s (1/16) h2 (by norm_num))

end Nufft
