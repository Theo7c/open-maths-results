import RUBIN55.Laurent

/-! Fifth step, part 2: powers of a power series and the triangular system for the Faber
polynomials. Not Problem 5.5. See PROBE.md. -/

open Set Filter Topology Metric

namespace RUBIN55

lemma hasSum_cauchy {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p.1 * g p.2) (a * b) := by
  have h1 : Summable fun k => ‖f k‖ := summable_norm_iff.2 hf.summable
  have h2 : Summable fun k => ‖g k‖ := summable_norm_iff.2 hg.summable
  have h3 := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum
  rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, hf.tsum_eq,
    hg.tsum_eq] at h3

lemma hasSum_coeff_mul {A B : PowerSeries ℂ} {z a b : ℂ}
    (hA : HasSum (fun k => PowerSeries.coeff k A * z ^ k) a)
    (hB : HasSum (fun k => PowerSeries.coeff k B * z ^ k) b) :
    HasSum (fun k => PowerSeries.coeff k (A * B) * z ^ k) (a * b) := by
  have e : (fun k => PowerSeries.coeff k (A * B) * z ^ k) = fun k =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (PowerSeries.coeff p.1 A * z ^ p.1) * (PowerSeries.coeff p.2 B * z ^ p.2) := by
    funext k
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hk : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hz : z ^ k = z ^ p.1 * z ^ p.2 := by rw [← pow_add, hk]
    rw [hz]; ring
  rw [e]
  exact hasSum_cauchy (f := fun k => PowerSeries.coeff k A * z ^ k)
    (g := fun k => PowerSeries.coeff k B * z ^ k) hA hB

lemma hasSum_coeff_pow {A : PowerSeries ℂ} {z a : ℂ}
    (hA : HasSum (fun k => PowerSeries.coeff k A * z ^ k) a) (i : ℕ) :
    HasSum (fun k => PowerSeries.coeff k (A ^ i) * z ^ k) (a ^ i) := by
  induction i with
  | zero =>
    have h := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    simp only [pow_zero]
    convert h using 2 with k
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]
  | succ i ih => rw [pow_succ, pow_succ]; exact hasSum_coeff_mul ih hA

/-- `T t i k c` is the `k`-th coefficient of the `i`-th power of `∑ t c k z^k`. -/
noncomputable def T (t : ℂ → ℕ → ℂ) (i k : ℕ) (c : ℂ) : ℂ :=
  PowerSeries.coeff k (PowerSeries.mk (t c) ^ i)

section
variable {D : Set ℂ} {t : ℂ → ℕ → ℂ}

lemma T_succ (i k : ℕ) (c : ℂ) :
    T t (i + 1) k c = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T t i p.1 c * t c p.2 := by
  simp [T, pow_succ, PowerSeries.coeff_mul]

lemma T_zero (k : ℕ) (c : ℂ) : T t 0 k c = if k = 0 then 1 else 0 := by
  simp [T, PowerSeries.coeff_one]

lemma T_diff (ht : ∀ k, DifferentiableOn ℂ (fun c => t c k) D) (i : ℕ) :
    ∀ k, DifferentiableOn ℂ (T t i k) D := by
  induction i with
  | zero =>
    intro k
    have : T t 0 k = fun _ => if k = 0 then 1 else 0 := funext fun c => T_zero k c
    rw [this]; exact differentiableOn_const _
  | succ i ih =>
    intro k
    have : T t (i + 1) k = fun c => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T t i p.1 c * t c p.2 :=
      funext fun c => T_succ i k c
    rw [this]
    exact DifferentiableOn.fun_sum fun p _ => (ih p.1).mul (ht p.2)

lemma T_lead {c : ℂ} (h0 : t c 0 = 1) (i : ℕ) : T t i 0 c = 1 := by
  induction i with
  | zero => simp [T_zero]
  | succ i ih => simp [T_succ, ih, h0]

lemma T_at_zero (h : ∀ k, t 0 k = if k = 0 then 1 else 0) (i k : ℕ) :
    T t i k 0 = if k = 0 then 1 else 0 := by
  have : PowerSeries.mk (t 0) = 1 := by
    ext k; simp [PowerSeries.coeff_one, h]
  simp [T, this, PowerSeries.coeff_one]

/-- First order in `c`: the `i`-th power has derivative `i t'`. -/
lemma T_deriv {s : ℕ → ℂ} (h : ∀ k, t 0 k = if k = 0 then 1 else 0)
    (ht : ∀ k, HasDerivAt (fun c => t c k) (s k) 0) (i : ℕ) :
    ∀ k, HasDerivAt (T t i k) (i * s k) 0 := by
  induction i with
  | zero =>
    intro k
    have : T t 0 k = fun _ => if k = 0 then 1 else 0 := funext fun c => T_zero k c
    rw [this]; simpa using hasDerivAt_const (0 : ℂ) (if k = 0 then (1 : ℂ) else 0)
  | succ i ih =>
    intro k
    have : T t (i + 1) k = fun c => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T t i p.1 c * t c p.2 :=
      funext fun c => T_succ i k c
    rw [this]
    have h1 := HasDerivAt.fun_sum (u := Finset.HasAntidiagonal.antidiagonal k)
      fun p _ => (ih p.1).mul (ht p.2)
    refine h1.congr_deriv ?_
    simp only [T_at_zero h, h, Finset.sum_add_distrib]
    have e1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (i * s p.1) * (if p.2 = 0 then (1 : ℂ) else 0)
        = i * s k := by
      rw [Finset.sum_eq_single (k, 0)]
      · simp
      · intro p hp hne
        have : p.2 ≠ 0 := fun h0 => hne (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          ext <;> simp <;> omega)
        simp [this]
      · simp
    have e2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (if p.1 = 0 then (1 : ℂ) else 0) * s p.2 = s k := by
      rw [Finset.sum_eq_single (0, k)]
      · simp
      · intro p hp hne
        have : p.1 ≠ 0 := fun h0 => hne (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          ext <;> simp <;> omega)
        simp [this]
      · simp
    rw [e1, e2]; push_cast; ring

end

/-- A lower unitriangular system with holomorphic entries has holomorphic solutions. -/
lemma triangular {D : Set ℂ} {U : ℕ → ℕ → ℂ → ℂ} (hU : ∀ i l, DifferentiableOn ℂ (U i l) D)
    (h1 : ∀ i, ∀ c ∈ D, U i i c = 1) (h0 : ∀ i l, i < l → ∀ c, U i l c = 0) (m : ℕ) :
    ∃ a : ℕ → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (a i) D) ∧ (∀ i, m < i → ∀ c, a i c = 0) ∧
      ∀ c ∈ D, ∀ l N, m < N →
        ∑ i ∈ Finset.range N, a i c * U i l c = if l = m then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    choose! A hA1 hA2 hA3 using ih
    refine ⟨fun i c => (if i = m then 1 else 0) - ∑ l ∈ Finset.range m, U m l c * A l i c,
      fun i => ?_, fun i hi c => ?_, fun c hc l N hN => ?_⟩
    · exact (differentiableOn_const _).sub (DifferentiableOn.fun_sum fun l hl =>
        (hU m l).mul (hA1 l (Finset.mem_range.1 hl) i))
    · have : ∑ l ∈ Finset.range m, U m l c * A l i c = 0 := Finset.sum_eq_zero fun l hl => by
        rw [hA2 l (Finset.mem_range.1 hl) i ((Finset.mem_range.1 hl).trans hi) c, mul_zero]
      simp [this, hi.ne']
    · have e : ∑ i ∈ Finset.range N,
          ((if i = m then 1 else 0) - ∑ j ∈ Finset.range m, U m j c * A j i c) * U i l c
          = U m l c - ∑ j ∈ Finset.range m, U m j c * (if l = j then 1 else 0) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp [ite_mul, hN]
        · simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          rw [← hA3 j hj' c hc l N (hj'.trans hN), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      rcases lt_trichotomy l m with h | h | h
      · simp [h, h.ne]
      · subst h; simp [h1 l c hc]
      · simp [h0 m l h c, h.not_gt, h.ne']

end RUBIN55
