/-
Step M4 of `uniform-power-rate.md` (G7): from the resolvent limits to the limits of single powers.
With `x(p) = p e^{1-p}`: if `Σ_m a_d(m) x(p)^m → 1/(1-p)` for all small real `p`, with bounded
`a_d(m)`, then `a_d(s) → α_s`; likewise with two variables for `β_s`. This replaces the Lagrange
inversion in the paper. No probability in this file.
-/
import Mathlib
import StrictGap

set_option autoImplicit false

namespace B301

open Finset Filter Topology Polynomial

/-- The end point `x(p) = p e^{1-p}` of the characteristic. -/
noncomputable def xp (p : ℝ) : ℝ := p * Real.exp (1 - p)

lemma abs_xp_le {p : ℝ} (hp : |p| ≤ 1 / 32) : |xp p| ≤ 1 / 8 := by
  have h1 := abs_le.1 hp
  have h2 : Real.exp (1 - p) ≤ 4 := by
    calc _ ≤ Real.exp (1 + 1 / 32) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (1 / 32) := Real.exp_add _ _
      _ ≤ 2.7182818286 * (1 + 1 / 32 + (1 / 32) ^ 2) := by
          have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 32) (by norm_num)
          have := (abs_le.1 this).2
          gcongr
          · exact Real.exp_one_lt_d9.le
          · linarith
      _ ≤ 4 := by norm_num
  rw [xp, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ (1 / 32 : ℝ) * 4 := by gcongr
    _ = 1 / 8 := by norm_num

/-! ### Jets at `0` -/

/-- `f = P + O(p^{s+1})` near `0`. -/
def Jet (s : ℕ) (f : ℝ → ℝ) (P : ℝ[X]) : Prop :=
  ∃ C : ℝ, ∀ p : ℝ, |p| ≤ 1 / 32 → |f p - P.eval p| ≤ C * |p| ^ (s + 1)

lemma Jet.unique {s : ℕ} {f : ℝ → ℝ} {P Q : ℝ[X]} (hP : Jet s f P) (hQ : Jet s f Q) :
    P.coeff s = Q.coeff s := by
  obtain ⟨C, hC⟩ := hP
  obtain ⟨C', hC'⟩ := hQ
  by_contra hne
  have h0 : P - Q ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
  have hb : ∀ p : ℝ, |p| ≤ 1 / 32 → |(P - Q).eval p| ≤ (C + C') * |p| ^ (s + 1) := by
    intro p hp
    rw [eval_sub, show P.eval p - Q.eval p = (f p - Q.eval p) - (f p - P.eval p) by ring]
    refine (abs_sub _ _).trans ?_
    linarith [hC p hp, hC' p hp]
  obtain ⟨R, hR, hnd⟩ := (P - Q).exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 0
  rw [C_0, sub_zero] at hR hnd
  set j := (P - Q).rootMultiplicity 0
  have hjs : j ≤ s := by
    by_contra hj
    have : (P - Q).coeff s = 0 := by
      rw [hR, coeff_X_pow_mul', if_neg (by omega)]
    rw [coeff_sub] at this
    exact hne (sub_eq_zero.1 this)
  have hR0 : R.eval 0 ≠ 0 := by
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero] at hnd
  have h1 : ∀ p : ℝ, |p| ≤ 1 / 32 → p ≠ 0 → |R.eval p| ≤ |C + C'| * |p| := by
    intro p hp hp0
    have h2 := hb p hp
    rw [hR, eval_mul, eval_pow, eval_X, abs_mul, abs_pow] at h2
    have hpp : 0 < |p| := abs_pos.2 hp0
    have h3 : |p| ^ (s + 1) ≤ |p| ^ j * |p| := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one hpp.le (by linarith) (by omega)
    have h4 : |p| ^ j * |R.eval p| ≤ |p| ^ j * (|C + C'| * |p|) := by
      calc _ ≤ (C + C') * |p| ^ (s + 1) := h2
        _ ≤ |C + C'| * (|p| ^ j * |p|) := by gcongr; exact le_abs_self _
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h5 : Tendsto (fun p : ℝ => |C + C'| * |p| - |R.eval p|) (𝓝[≠] 0) (𝓝 (0 - |R.eval 0|)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun p : ℝ => |C + C'| * |p| - |R.eval p| := by fun_prop
    simpa using this.tendsto 0
  have h6 : 0 ≤ 0 - |R.eval 0| := by
    refine ge_of_tendsto h5 ?_
    have : ∀ᶠ p : ℝ in 𝓝 0, |p| ≤ 1 / 32 := by
      have := Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 32)
      filter_upwards [this] with p hp
      simpa using hp
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with p hp hp1
    exact sub_nonneg.2 (h1 p hp1 hp)
  have := abs_pos.2 hR0
  linarith

lemma Jet.add {s : ℕ} {f g : ℝ → ℝ} {P Q : ℝ[X]} (hf : Jet s f P) (hg : Jet s g Q) :
    Jet s (fun p => f p + g p) (P + Q) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C + C', fun p hp => ?_⟩
  rw [eval_add, show f p + g p - (P.eval p + Q.eval p) = (f p - P.eval p) + (g p - Q.eval p) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith [hC p hp, hC' p hp]

lemma jet_zero (s : ℕ) : Jet s (fun _ => 0) 0 := ⟨0, fun p _ => by simp⟩

lemma Jet.sum {s : ℕ} {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} {P : ι → ℝ[X]}
    (h : ∀ i ∈ t, Jet s (f i) (P i)) : Jet s (fun p => ∑ i ∈ t, f i p) (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using jet_zero s
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Jet.poly_mul {s : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hf : Jet s f P) (Q : ℝ[X]) :
    Jet s (fun p => Q.eval p * f p) (Q * P) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  refine ⟨B * C, fun p hp => ?_⟩
  have h1 := abs_le.1 hp
  have h2 := hB p ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs] at h2
  rw [eval_mul, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul h2 (hC p hp) (abs_nonneg _) ((abs_nonneg _).trans h2)

/-- Taylor polynomial of `e^{cp}`. -/
noncomputable def expP (s : ℕ) (c : ℝ) : ℝ[X] :=
  ∑ i ∈ range (s + 1), Polynomial.C (c ^ i / i.factorial) * X ^ i

lemma expP_coeff {s i : ℕ} (c : ℝ) (hi : i ≤ s) : (expP s c).coeff i = c ^ i / i.factorial := by
  rw [expP, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]

lemma jet_exp (s : ℕ) (c : ℝ) : Jet s (fun p => Real.exp (c * p)) (expP s c) := by
  refine ⟨|c| ^ (s + 1) * Real.exp |c|, fun p hp => ?_⟩
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((c * p : ℝ) : ℂ) (s + 1)
  have e : (expP s c).eval p = ∑ m ∈ range (s + 1), (c * p) ^ m / m.factorial := by
    rw [expP, eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    simp; ring
  have e2 : Complex.exp ((c * p : ℝ) : ℂ) - ∑ m ∈ range (s + 1), ((c * p : ℝ) : ℂ) ^ m / m.factorial
      = ((Real.exp (c * p) - (expP s c).eval p : ℝ) : ℂ) := by
    rw [e]; push_cast; ring
  rw [e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    mul_pow] at h
  refine h.trans ?_
  have : |c| * |p| ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  calc _ ≤ |c| ^ (s + 1) * |p| ^ (s + 1) * Real.exp |c| := by gcongr
    _ = _ := by ring

lemma jet_congr {s : ℕ} {f g : ℝ → ℝ} {P : ℝ[X]} (hf : Jet s f P)
    (h : ∀ p, |p| ≤ 1 / 32 → g p = f p) : Jet s g P := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun p hp => by rw [h p hp]; exact hC p hp⟩

/-! ### Extraction of one coefficient -/

lemma summable_pow_bound {a : ℕ → ℝ} {M R x : ℝ} (ha : ∀ m, |a m| ≤ M * R ^ m)
    (hx : R * |x| ≤ 1 / 2) (hR : 0 ≤ R) : Summable fun m => a m * x ^ m := by
  have hM : 0 ≤ M := by simpa using (abs_nonneg _).trans (ha 0)
  refine Summable.of_norm_bounded (g := fun m => M * (1 / 2 : ℝ) ^ m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc _ ≤ M * R ^ m * |x| ^ m := by gcongr; exact ha m
    _ = M * (R * |x|) ^ m := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

lemma tail_bound {a : ℕ → ℝ} {M R x : ℝ} (ha : ∀ m, |a m| ≤ M * R ^ m)
    (hx : R * |x| ≤ 1 / 2) (hR : 0 ≤ R) (s : ℕ) :
    |(∑' m, a m * x ^ m) - ∑ m ∈ range (s + 1), a m * x ^ m| ≤ 2 * M * R ^ (s + 1) * |x| ^ (s + 1) := by
  have hM : 0 ≤ M := by simpa using (abs_nonneg _).trans (ha 0)
  have hs := summable_pow_bound ha hx hR
  rw [← hs.sum_add_tsum_nat_add (s + 1), add_sub_cancel_left]
  have hg : HasSum (fun m : ℕ => M * (R * |x|) ^ (s + 1) * (1 / 2 : ℝ) ^ m)
      (M * (R * |x|) ^ (s + 1) * 2) := by
    have := hasSum_geometric_two.mul_left (M * (R * |x|) ^ (s + 1))
    exact this
  have := tsum_of_norm_bounded hg (f := fun m => a (m + (s + 1)) * x ^ (m + (s + 1))) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc _ ≤ M * R ^ (m + (s + 1)) * |x| ^ (m + (s + 1)) := by gcongr; exact ha _
      _ = M * (R * |x|) ^ (s + 1) * (R * |x|) ^ m := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [mul_pow]; ring

/-- **Extraction.** If `(1-p) Σ a_m x(p)^m = Σ γ_k p^k` near `0`, then
`a_s = Σ_{k≤s} γ_k π_s(s-k)`. -/
theorem extract {a γ : ℕ → ℝ} {M M' : ℝ} (ha : ∀ m, |a m| ≤ M) (hγ : ∀ k, |γ k| ≤ M' * 8 ^ k)
    (h : ∀ p : ℝ, |p| ≤ 1 / 32 → (1 - p) * ∑' m, a m * xp p ^ m = ∑' k, γ k * p ^ k) (s : ℕ) :
    a s = ∑ k ∈ range (s + 1), γ k * poi s (s - k) := by
  have ha' : ∀ m, |a m| ≤ M * 1 ^ m := by simpa using ha
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  have hM' : 0 ≤ M' := by simpa using (abs_nonneg _).trans (hγ 0)
  -- the function `e^{-s(1-p)} (1-p) Σ a_m x(p)^m`
  set f : ℝ → ℝ := fun p => Real.exp (-s * (1 - p)) * ((1 - p) * ∑' m, a m * xp p ^ m) with hf
  have hE : ∀ p : ℝ, |p| ≤ 1 / 32 → Real.exp (-s * (1 - p)) ≤ 1 := fun p hp => by
    have := abs_le.1 hp
    rw [Real.exp_le_one_iff]
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  -- first expansion
  have h1 : Jet s f (∑ m ∈ range (s + 1), (Polynomial.C (a m * Real.exp ((m : ℝ) - s)) * X ^ m
      * (1 - X)) * expP s ((s : ℝ) - m)) := by
    have hfin : Jet s (fun p => ∑ m ∈ range (s + 1),
        (Polynomial.C (a m * Real.exp ((m : ℝ) - s)) * X ^ m * (1 - X)).eval p
          * Real.exp (((s : ℝ) - m) * p)) _ :=
      Jet.sum _ fun m _ => (jet_exp s ((s : ℝ) - m)).poly_mul _
    have hrem : Jet s (fun p => Real.exp (-s * (1 - p)) * ((1 - p) *
        ((∑' m, a m * xp p ^ m) - ∑ m ∈ range (s + 1), a m * xp p ^ m))) 0 := by
      refine ⟨2 * (2 * M * 1 ^ (s + 1) * 4 ^ (s + 1)), fun p hp => ?_⟩
      have hx := abs_xp_le hp
      have hx4 : |xp p| ≤ 4 * |p| := by
        have h2 : Real.exp (1 - p) ≤ 4 := by
          by_cases hp0 : p = 0
          · rw [hp0]; have := Real.exp_one_lt_d9; norm_num; linarith
          have h3 := abs_le.1 hp
          calc _ ≤ Real.exp (1 + 1 / 32) := Real.exp_le_exp.2 (by linarith)
            _ ≤ 4 := by
              have := abs_xp_le (p := -(1 / 32)) (by norm_num)
              rw [xp, abs_mul, abs_of_pos (Real.exp_pos _)] at this
              norm_num at this ⊢
              linarith
        rw [xp, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        gcongr
      have ht := tail_bound ha' (x := xp p) (by linarith) zero_le_one s
      have h1p : |1 - p| ≤ 2 := by
        have := abs_le.1 hp
        rw [abs_le]; constructor <;> linarith
      rw [eval_zero, sub_zero, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ 1 * (2 * (2 * M * 1 ^ (s + 1) * |xp p| ^ (s + 1))) := by
            gcongr; exact hE p hp
        _ ≤ 1 * (2 * (2 * M * 1 ^ (s + 1) * (4 * |p|) ^ (s + 1))) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    have := hfin.add hrem
    rw [add_zero] at this
    refine jet_congr this fun p _ => ?_
    simp only [hf]
    have : ∀ m ∈ range (s + 1),
        (Polynomial.C (a m * Real.exp ((m : ℝ) - s)) * X ^ m * (1 - X)).eval p
          * Real.exp (((s : ℝ) - m) * p)
        = Real.exp (-s * (1 - p)) * ((1 - p) * (a m * xp p ^ m)) := by
      intro m _
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
      have : Real.exp (-s * (1 - p)) * Real.exp (1 - p) ^ m
          = Real.exp ((m : ℝ) - s) * Real.exp (((s : ℝ) - m) * p) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [xp, mul_pow]
      linear_combination (-(a m * p ^ m * (1 - p))) * this
    rw [sum_congr rfl this, ← mul_sum, ← mul_sum]
    ring
  -- second expansion
  have h2 : Jet s f (∑ k ∈ range (s + 1),
      (Polynomial.C (γ k * Real.exp (-s)) * X ^ k) * expP s s) := by
    have hfin : Jet s (fun p => ∑ k ∈ range (s + 1),
        (Polynomial.C (γ k * Real.exp (-s)) * X ^ k).eval p * Real.exp ((s : ℝ) * p)) _ :=
      Jet.sum _ fun m _ => (jet_exp s (s : ℝ)).poly_mul _
    have hrem : Jet s (fun p => Real.exp (-s * (1 - p)) *
        ((∑' k, γ k * p ^ k) - ∑ k ∈ range (s + 1), γ k * p ^ k)) 0 := by
      refine ⟨2 * M' * 8 ^ (s + 1), fun p hp => ?_⟩
      have ht := tail_bound hγ (x := p) (by linarith) (by norm_num) s
      rw [eval_zero, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ 1 * (2 * M' * 8 ^ (s + 1) * |p| ^ (s + 1)) := by gcongr; exact hE p hp
        _ = _ := one_mul _
    have := hfin.add hrem
    rw [add_zero] at this
    refine jet_congr this fun p hp => ?_
    simp only [hf]
    rw [h p hp]
    have : ∀ k ∈ range (s + 1),
        (Polynomial.C (γ k * Real.exp (-s)) * X ^ k).eval p * Real.exp ((s : ℝ) * p)
        = Real.exp (-s * (1 - p)) * (γ k * p ^ k) := by
      intro k _
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      have : Real.exp (-s * (1 - p)) = Real.exp (-s) * Real.exp ((s : ℝ) * p) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [sum_congr rfl this, ← mul_sum]
    ring
  have h3 := h1.unique h2
  rw [finsetSum_coeff, finsetSum_coeff] at h3
  have hR : ∀ k ∈ range (s + 1),
      ((Polynomial.C (γ k * Real.exp (-s)) * X ^ k) * expP s s).coeff s = γ k * poi s (s - k) := by
    intro k hk
    have hk' : k ≤ s := by have := mem_range.1 hk; omega
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hk', expP_coeff _ (by omega), poi]
    ring
  rw [sum_congr rfl hR] at h3
  rw [← h3, sum_range_succ, sum_eq_zero, zero_add]
  · rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      sub_mul, one_mul, coeff_sub, coeff_X_mul_zero, expP_coeff _ (by omega)]
    simp
  · intro m hm
    have hm' : m < s := mem_range.1 hm
    obtain ⟨n, hn⟩ : ∃ n, s - m = n + 1 := ⟨s - m - 1, by omega⟩
    have hn' : (s : ℝ) - m = n + 1 := by rw [← Nat.cast_sub hm'.le, hn]; push_cast; ring
    rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hm'.le, hn,
      sub_mul, one_mul, coeff_sub, coeff_X_mul, expP_coeff _ (by omega), expP_coeff _ (by omega),
      hn', Nat.factorial_succ]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ### The series of `U(K)` and `c_k` -/

lemma abs_renU_le (K : ℕ) : |renU K| ≤ 8 ^ K := by
  have he : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h0 := Real.exp_pos 1
    nlinarith
  calc |renU K| ≤ ∑ j ∈ range (K + 1), (K : ℝ) ^ j / j.factorial * Real.exp K := by
        rw [renU, renPhi]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        have hj' : (j : ℝ) ≤ K := by exact_mod_cast (by have := mem_range.1 hj; omega : j ≤ K)
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, add_zero,
          abs_of_nonneg (by have : (0 : ℝ) ≤ K - j := by linarith
                            positivity)]
        have : (0 : ℝ) ≤ K - j := by linarith
        gcongr <;> linarith
    _ = (∑ j ∈ range (K + 1), (K : ℝ) ^ j / j.factorial) * Real.exp K := by rw [sum_mul]
    _ ≤ Real.exp K * Real.exp K := by
        gcongr; exact Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) _
    _ = Real.exp 2 ^ K := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ 8 ^ K := by gcongr

lemma abs_limC_le (k : ℕ) : |limC k| ≤ 2 * 8 ^ k := by
  cases k with
  | zero => simp [limC]
  | succ k =>
    have h1 := abs_renU_le (k + 1)
    have h2 := abs_renU_le k
    have h3 : (0 : ℝ) < 8 ^ k := by positivity
    calc _ ≤ |renU (k + 1)| + |renU k| := abs_sub _ _
      _ ≤ _ := by rw [pow_succ] at *; linarith

lemma exp_small {w : ℝ} (hw : |w| ≤ 1 / 32) : |w| * Real.exp (1 + |w|) ≤ 1 / 8 := by
  have := abs_xp_le (p := -|w|) (by rwa [abs_neg, abs_abs])
  rw [xp, abs_mul, abs_neg, abs_abs, abs_of_pos (Real.exp_pos _), sub_neg_eq_add] at this
  exact this

/-- `Σ U(K) w^K = 1/(1 - w e^{1-w})`. -/
lemma hasSum_renU {w : ℝ} (hw : |w| ≤ 1 / 32) :
    HasSum (fun K => renU K * w ^ K) (1 - w * Real.exp (1 - w))⁻¹ := by
  set F : ℕ × ℕ → ℝ := fun z => (w * Real.exp 1) ^ z.1 * ((-(z.1 * w)) ^ z.2 / z.2.factorial) with hF
  have hinner : ∀ m, HasSum (fun j => F (m, j)) ((w * Real.exp (1 - w)) ^ m) := by
    intro m
    have h := (NormedSpace.expSeries_div_hasSum_exp (-((m : ℝ) * w))).mul_left ((w * Real.exp 1) ^ m)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    rw [mul_pow, mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; ring
  have habs : ∀ m, HasSum (fun j => |F (m, j)|) ((|w| * Real.exp (1 + |w|)) ^ m) := by
    intro m
    have h := (NormedSpace.expSeries_div_hasSum_exp ((m : ℝ) * |w|)).mul_left ((|w| * Real.exp 1) ^ m)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    · funext j
      simp only [hF, abs_mul, abs_pow, abs_div, abs_neg, Nat.abs_cast, abs_of_pos (Real.exp_pos 1)]
    · rw [mul_pow, mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; ring
  have hsum : Summable F := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg fun _ => norm_nonneg _]
    refine ⟨fun m => (habs m).summable, ?_⟩
    simp only [Real.norm_eq_abs]
    simp_rw [fun m => (habs m).tsum_eq]
    exact summable_geometric_of_lt_one (by positivity) (by linarith [exp_small hw])
  have hlt : |w * Real.exp (1 - w)| < 1 := by
    have := abs_xp_le hw
    rw [xp] at this
    linarith
  have htot : HasSum F (1 - w * Real.exp (1 - w))⁻¹ := by
    have h1 := hsum.hasSum.prod_fiberwise hinner
    have h2 := hasSum_geometric_of_norm_lt_one (ξ := w * Real.exp (1 - w)) hlt
    have h5 := hsum.hasSum
    rwa [h1.unique h2] at h5
  have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 htot
  have h4 := h3.sigma fun K => hasSum_fintype _
  convert h4 using 1
  funext K
  simp only [Function.comp_apply, HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal K) (fun z : ℕ × ℕ => F z), renU, renPhi, sum_mul,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ K := by have := mem_range.1 hj; omega
  simp only [hF, Prod.swap_prod_mk]
  rw [Nat.cast_sub hj', add_zero, mul_pow, ← Real.exp_nat_mul, Nat.cast_sub hj', mul_one,
    show w ^ K = w ^ (K - j) * w ^ j by rw [← pow_add]; congr 1; omega,
    show -(((K : ℝ) - j) * w) = (-1) * ((K - j) * w) by ring, mul_pow, mul_pow]
  ring

/-- `Σ c_k w^k = (1-w)/(1 - w e^{1-w})`. -/
lemma hasSum_limC {w : ℝ} (hw : |w| ≤ 1 / 32) :
    HasSum (fun k => limC k * w ^ k) ((1 - w) * (1 - w * Real.exp (1 - w))⁻¹) := by
  have h := hasSum_renU hw
  have h1 : HasSum (fun k => (if k = 0 then 0 else renU (k - 1) * w ^ k))
      (w * (1 - w * Real.exp (1 - w))⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, if_pos, sub_zero]
    convert h.mul_left w using 1
    funext k
    simp [pow_succ]; ring
  convert h.sub h1 using 1
  · funext k
    cases k with
    | zero => simp [limC, renU_zero]
    | succ k => simp [limC]; ring
  · ring

/-! ### Limits of single coefficients -/

/-- The limit of `(1/d) tr R(x(p)) R(x(q))ᵀ`. -/
noncomputable def limBf (p q : ℝ) : ℝ :=
  (1 - p * q) * (1 - p * q * Real.exp (1 - p * q))⁻¹ / ((1 - p) * (1 - q))

lemma ultra_lim {a : ℕ → ℝ} (ha : ∀ d, |a d| ≤ 1) (U : Ultrafilter ℕ) :
    ∃ l, |l| ≤ 1 ∧ Tendsto a U (𝓝 l) := by
  obtain ⟨l, hl, h⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (U.map a) (by
      rw [le_principal_iff]
      exact (Filter.univ_mem' fun e => abs_le.1 (ha e) : a ⁻¹' Set.Icc (-1) 1 ∈ U))
  exact ⟨l, abs_le.2 hl, h⟩

lemma tendsto_series {F : Filter ℕ} {a : ℕ → ℕ → ℝ} {l : ℕ → ℝ} {M x : ℝ} (hx : |x| ≤ 1 / 8)
    (ha : ∀ d m, |a d m| ≤ M) (h : ∀ m, Tendsto (fun d => a d m) F (𝓝 (l m))) :
    Tendsto (fun d => ∑' m, a d m * x ^ m) F (𝓝 (∑' m, l m * x ^ m)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun m => M * (1 / 8 : ℝ) ^ m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)
    (fun m => (h m).mul_const _) (Eventually.of_forall fun d m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have := (abs_nonneg _).trans (ha d m)
  gcongr
  exact ha d m

/-- **`tr A^s/d → α_s`** from the resolvent limits. -/
theorem coeff_limit {a : ℕ → ℕ → ℝ} (ha : ∀ d m, |a d m| ≤ 1)
    (h : ∀ p : ℝ, |p| ≤ 1 / 32 → Tendsto (fun d => ∑' m, a d m * xp p ^ m) atTop (𝓝 (1 - p)⁻¹))
    (s : ℕ) : Tendsto (fun d => a d s) atTop (𝓝 (limA s)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  choose l hl1 hl using fun m => ultra_lim (fun d => ha d m) U
  have key : l s = limA s := by
    have := extract (a := l) (γ := fun k => if k = 0 then 1 else 0) (M := 1) (M' := 1) hl1
      (fun k => by
        split_ifs with h
        · simp [h]
        · simp) (fun p hp => by
        have h1 := tendsto_nhds_unique (tendsto_series (abs_xp_le hp) ha hl) ((h p hp).mono_left hU)
        have h2 := abs_le.1 hp
        rw [h1, mul_inv_cancel₀ (by linarith), tsum_eq_single 0 (fun k hk => by simp [hk])]
        simp) s
    rw [this, sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
    simp [limA]
  rw [← key]
  exact hl s

/-- **`‖A^s‖_F²/d → β_s`** from the two-variable resolvent limits. -/
theorem coeff_limit2 {b : ℕ → ℕ → ℕ → ℝ} (hb : ∀ d m k, |b d m k| ≤ 1)
    (h : ∀ p q : ℝ, |p| ≤ 1 / 32 → |q| ≤ 1 / 32 →
      Tendsto (fun d => ∑' m, (∑' k, b d m k * xp q ^ k) * xp p ^ m) atTop (𝓝 (limBf p q)))
    (s : ℕ) : Tendsto (fun d => b d s s) atTop (𝓝 (limB s)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  choose l hl1 hl using fun m k => ultra_lim (fun d => hb d m k) U
  have hinn : ∀ (c : ℕ → ℝ) (x : ℝ), |x| ≤ 1 / 8 → (∀ k, |c k| ≤ 1) → |∑' k, c k * x ^ k| ≤ 2 := by
    intro c x hx hc
    have := tsum_of_norm_bounded hasSum_geometric_two (f := fun k => c k * x ^ k) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc _ ≤ 1 * (1 / 2 : ℝ) ^ k := by gcongr; exact hc k; linarith
        _ = _ := one_mul _
    exact this
  have hpq : ∀ p q : ℝ, |p| ≤ 1 / 32 → |q| ≤ 1 / 32 → |p * q| ≤ 1 / 32 := by
    intro p q hp hq
    rw [abs_mul]
    nlinarith [abs_nonneg p, abs_nonneg q]
  -- first variable
  have key1 : ∀ q : ℝ, |q| ≤ 1 / 32 → ∑' k, l s k * xp q ^ k
      = ∑ k ∈ range (s + 1), (limC k * q ^ k / (1 - q)) * poi s (s - k) := by
    intro q hq
    have hq1 := abs_le.1 hq
    refine extract (a := fun m => ∑' k, l m k * xp q ^ k) (M := 2) (M' := 4)
      (fun m => hinn _ _ (abs_xp_le hq) (hl1 m)) (fun k => ?_) (fun p hp => ?_) s
    · rw [abs_div, abs_mul, abs_pow, div_le_iff₀ (abs_pos.2 (by linarith))]
      have h1 : 1 / 2 ≤ |1 - q| := le_trans (by linarith) (le_abs_self _)
      have h2 : |q| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
      have h3 : (0 : ℝ) < 8 ^ k := by positivity
      have h4 : |limC k| * |q| ^ k ≤ 2 * 8 ^ k * 1 :=
        mul_le_mul (abs_limC_le k) h2 (by positivity) (by positivity)
      have h5 : 4 * 8 ^ k * (1 / 2) ≤ 4 * 8 ^ k * |1 - q| := by gcongr
      linarith
    · have h1 := tendsto_nhds_unique
        (tendsto_series (a := fun d m => ∑' k, b d m k * xp q ^ k) (F := U) (abs_xp_le hp)
          (fun d m => hinn _ _ (abs_xp_le hq) (hb d m))
          fun m => tendsto_series (a := fun d k => b d m k) (abs_xp_le hq) (fun d k => hb d m k) (hl m))
        ((h p q hp hq).mono_left hU)
      have h2 := (hasSum_limC (hpq p q hp hq)).mul_right (1 - q)⁻¹
      have hp1 := abs_le.1 hp
      have e : (fun k => limC k * (p * q) ^ k * (1 - q)⁻¹)
          = fun k => limC k * q ^ k / (1 - q) * p ^ k := by
        funext k; rw [mul_pow]; ring
      rw [e] at h2
      rw [h1, h2.tsum_eq, limBf]
      have : (1 - p) ≠ 0 := by linarith
      field_simp
  -- second variable
  have key : l s s = limB s := by
    have := extract (a := l s) (γ := fun k => if k ≤ s then limC k * poi s (s - k) else 0)
      (M := 1) (M' := ∑ k ∈ range (s + 1), |limC k * poi s (s - k)|) (hl1 s) (fun k => ?_)
      (fun q hq => ?_) s
    · rw [this, limB]
      refine sum_congr rfl fun k hk => ?_
      rw [if_pos (by have := mem_range.1 hk; omega)]; ring
    · have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
      have h0 : 0 ≤ ∑ k ∈ range (s + 1), |limC k * poi s (s - k)| := sum_nonneg fun _ _ => abs_nonneg _
      split_ifs with hk
      · refine (single_le_sum (f := fun k => |limC k * poi s (s - k)|) (fun _ _ => abs_nonneg _)
          (mem_range.2 (by omega : k < s + 1))).trans ?_
        exact le_mul_of_one_le_right h0 h8
      · rw [abs_zero]; positivity
    · have hq1 := abs_le.1 hq
      rw [key1 q hq, tsum_eq_sum (s := range (s + 1)) (fun k hk => by
        rw [if_neg (by simpa using hk), zero_mul]), mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [if_pos (by have := mem_range.1 hk; omega)]
      have : (1 - q) ≠ 0 := by linarith
      field_simp
  rw [← key]
  exact hl s s

end B301

#print axioms B301.coeff_limit
#print axioms B301.coeff_limit2
