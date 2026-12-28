import Mathlib

/-! Relations in a module that force `t ^ m • u = c • u` (paper, section 3, without determinants). -/

namespace TORNIL
open Finset Polynomial

section blocks
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Block B', `b = b' + 1 ≥ 3`. -/
lemma blockB1 (t c : R) (d b' e : ℕ) (u v : M)
    (h1 : t ^ (b' + d) • u = t ^ b' • v + u)
    (h2 : t ^ (e + b') • v + t ^ e • u = -(c • v) + (c * t ^ d) • u) :
    t ^ (b' + d + (e + b')) • u = c • u ∧ t ^ (b' + d + (e + b')) • v = c • v := by
  constructor
  · linear_combination (norm := module) (t ^ (e + b') + c) • h1 + t ^ b' • h2
  · linear_combination (norm := module) (t ^ (b' + d) - 1) • h2 - (t ^ e - c * t ^ d) • h1

/-- Block B', `b = 2`, two chains only. -/
lemma blockB2 (t c : R) (k : ℕ) (u v : M)
    (h1 : t ^ k • u = t • v - v + c • u) (h2 : t ^ 2 • v = -((c * t) • u) - c • u) :
    t ^ (k + 2) • u = c • u ∧ t ^ (k + 2) • v = c • v := by
  constructor
  · linear_combination (norm := module) t ^ 2 • h1 + (t - 1) • h2
  · linear_combination (norm := module) (t ^ k - c) • h2 - (c * (t + 1)) • h1

/-- Block B', `b = 2`, at least three chains. -/
lemma blockB3 (t c : R) (k L : ℕ) (u v : M)
    (h1 : t ^ k • u = t • v - v)
    (h2 : t ^ L • v = c • v - (c * ∑ i ∈ range k, t ^ i) • u) :
    t ^ (k + L) • u = c • u ∧ t ^ (k + L) • v = c • v := by
  have hs := geom_sum_mul t k
  generalize ∑ i ∈ range k, t ^ i = σ at hs h2
  have hu : (σ * (t - 1)) • u = (t ^ k - 1) • u := by rw [hs]
  have hv : (σ * (t - 1)) • v = (t ^ k - 1) • v := by rw [hs]
  constructor
  · linear_combination (norm := module) (t ^ L - c) • h1 + (t - 1) • h2 - c • hu
  · linear_combination (norm := module) t ^ k • h2 - (c * σ) • h1 - c • hv
end blocks

section S
variable {F R M : Type*} [Field F] [CharZero F] [CommRing R] [Algebra F R]
  [AddCommGroup M] [Module R M]

/-- The weights of the cyclic matrix `S`: `s (2a) = a`, `s (2a+1) = a - e`. -/
def sw (F : Type*) [Field F] (e i : ℕ) : F := ((i / 2 : ℕ) : F) - if i % 2 = 0 then 0 else (e : F)

omit [CharZero F] in
lemma sw_add (e i j : ℕ) : sw F e (i + 2 * j) = sw F e i + j := by
  have h1 : (i + 2 * j) / 2 = i / 2 + j := by omega
  have h2 : (i + 2 * j) % 2 = i % 2 := by omega
  simp only [sw, h1, h2]; push_cast; ring

omit [CharZero F] in
lemma sw_zero (e : ℕ) : sw F e 0 = 0 := by simp [sw]

lemma sw_ne (e i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2 * e) : sw F e i ≠ 0 := by
  unfold sw
  split_ifs with h
  · have : i / 2 ≠ 0 := by omega
    simpa using this
  · rw [sub_ne_zero]
    have : i / 2 ≠ e := by omega
    exact_mod_cast this

/-- The constant making the product of the cyclic weights equal to `ε`. -/
noncomputable def gam (F : Type*) [Field F] (e : ℕ) (ε : F) : F :=
  ε / ∏ m ∈ range (2 * e), sw F e (2 * e - m)

variable (F) in
/-- Coefficients of `exp (-X)`. -/
noncomputable def ec (j : ℕ) : F := (-1) ^ j / (j.factorial : F)

lemma ec_succ (j : ℕ) : ec F (j + 1) * ((j : F) + 1) = -ec F j := by
  have h : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h' : (j : F) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
  simp only [ec, Nat.factorial_succ]; push_cast; field_simp; ring

local notation "a" => algebraMap F R

/-- Block S: the relations of `λ ^ k - λ ^ (k-1) J - S` force `Λ ^ (2e+1) = ε`. -/
theorem blockS (e : ℕ) (ε : F) (hε : ε ≠ 0) (Λ μ : R) (u : ℕ → M)
    (hz : ∀ i, 2 * e < i → u i = 0)
    (h0 : Λ • u 0 = μ • u 1 + a (gam F e ε) • u (2 * e))
    (hr : ∀ i, 1 ≤ i → i ≤ 2 * e → Λ • u i = μ • u (i + 1) + a (sw F e i) • u (i - 1)) :
    ∀ i, Λ ^ (2 * e + 1) • u i = a ε • u i := by
  have hr' : ∀ i, 1 ≤ i → Λ • u i = μ • u (i + 1) + a (sw F e i) • u (i - 1) := by
    intro i hi
    by_cases h : i ≤ 2 * e
    · exact hr i hi h
    · rw [hz i (by omega), hz (i + 1) (by omega)]
      by_cases h' : i = 2 * e + 1
      · have : sw F e i = 0 := by
          have h1 : i / 2 = e := by omega
          have h2 : ¬ i % 2 = 0 := by omega
          simp [sw, h1, h2]
        simp [this]
      · rw [hz (i - 1) (by omega)]; simp
  set U : ℕ → M := fun i => ∑ j ∈ range (e + 1), (a (ec F j) * μ ^ j) • u (i + 2 * j) with hU
  -- the cancellation behind `exp(-μ t²) S exp(μ t²) = S + μ J`
  have core : ∀ i, ∑ j ∈ range (e + 1), (a (ec F j) * μ ^ (j + 1)) • u (i + 1 + 2 * j)
      + ∑ j ∈ range (e + 1), (a (ec F j) * a j * μ ^ j) • u (i + 2 * j - 1) = 0 := by
    intro i
    rw [sum_range_succ, sum_range_succ' (fun j => (a (ec F j) * a j * μ ^ j) • u (i + 2 * j - 1)),
      hz (i + 1 + 2 * e) (by omega)]
    simp only [smul_zero, add_zero, Nat.cast_zero, map_zero, mul_zero, zero_mul, zero_smul]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    have h1 : i + 2 * (j + 1) - 1 = i + 1 + 2 * j := by omega
    have h2 : a (ec F (j + 1)) * a ((j + 1 : ℕ) : F) = - a (ec F j) := by
      rw [← map_mul, ← map_neg, ← ec_succ]; push_cast; rfl
    rw [h1, h2, ← add_smul]
    ring_nf; simp
  have hU1 : ∀ i, 1 ≤ i → Λ • U i = a (sw F e i) • U (i - 1) := by
    intro i hi
    have : Λ • U i = a (sw F e i) • U (i - 1) +
        (∑ j ∈ range (e + 1), (a (ec F j) * μ ^ (j + 1)) • u (i + 1 + 2 * j)
      + ∑ j ∈ range (e + 1), (a (ec F j) * a j * μ ^ j) • u (i + 2 * j - 1)) := by
      simp only [hU, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h1 : i - 1 + 2 * j = i + 2 * j - 1 := by omega
      have h2 : i + 1 + 2 * j = i + 2 * j + 1 := by omega
      have h3 := hr' (i + 2 * j) (by omega)
      rw [sw_add, map_add] at h3
      rw [h1, h2]
      linear_combination (norm := module) (a (ec F j) * μ ^ j) • h3
    rw [this, core, add_zero]
  have hU0 : Λ • U 0 = a (gam F e ε) • U (2 * e) := by
    have hlast : U (2 * e) = u (2 * e) := by
      simp only [hU]
      rw [sum_range_succ', sum_eq_zero fun j _ => by rw [hz _ (by omega), smul_zero]]
      simp [ec]
    have : Λ • U 0 = a (gam F e ε) • u (2 * e) +
        (∑ j ∈ range (e + 1), (a (ec F j) * μ ^ (j + 1)) • u (0 + 1 + 2 * j)
      + ∑ j ∈ range (e + 1), (a (ec F j) * a j * μ ^ j) • u (0 + 2 * j - 1)) := by
      simp only [hU, smul_sum, ← sum_add_distrib]
      rw [sum_range_succ', sum_range_succ' (fun j => _ + _)]
      have h1 : ∀ j ∈ range e, Λ • (a (ec F (j + 1)) * μ ^ (j + 1)) • u (0 + 2 * (j + 1)) =
          (a (ec F (j + 1)) * μ ^ (j + 1 + 1)) • u (0 + 1 + 2 * (j + 1)) +
          (a (ec F (j + 1)) * a ((j + 1 : ℕ) : F) * μ ^ (j + 1)) • u (0 + 2 * (j + 1) - 1) := by
        intro j _
        have h3 := hr' (0 + 2 * (j + 1)) (by omega)
        have h5 : sw F e (0 + 2 * (j + 1)) = ((j + 1 : ℕ) : F) := by
          rw [sw_add, sw_zero, zero_add]
        rw [h5] at h3
        have h2 : 0 + 1 + 2 * (j + 1) = 0 + 2 * (j + 1) + 1 := by omega
        rw [h2]
        linear_combination (norm := module) (a (ec F (j + 1)) * μ ^ (j + 1)) • h3
      rw [sum_congr rfl h1]
      have h4 : a (ec F 0) = 1 := by simp [ec]
      simp only [h4, pow_zero, mul_one, one_smul, mul_zero, add_zero, zero_add, Nat.cast_zero,
        map_zero, zero_smul, pow_one, one_mul]
      rw [h0]; abel
    rw [this, core, add_zero, hlast]
  -- going round the cycle
  set p : ℕ → F := fun m => gam F e ε * ∏ i ∈ range m, sw F e (2 * e - i) with hp
  have hprod : ∏ m ∈ range (2 * e), sw F e (2 * e - m) ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm => sw_ne e _ (by have := mem_range.1 hm; omega) (by omega)
  have hpn : ∀ m, m ≤ 2 * e → p m ≠ 0 := fun m hm =>
    mul_ne_zero (div_ne_zero hε hprod)
      (prod_ne_zero_iff.2 fun i hi => sw_ne e _ (by have := mem_range.1 hi; omega) (by omega))
  have hcyc : ∀ m, m ≤ 2 * e → Λ ^ (m + 1) • U 0 = a (p m) • U (2 * e - m) := by
    intro m
    induction m with
    | zero => intro _; simpa [hp] using hU0
    | succ m ih =>
      intro hm
      rw [pow_succ', mul_smul, ih (by omega), smul_comm, hU1 _ (by omega), smul_smul, ← map_mul]
      have h1 : 2 * e - m - 1 = 2 * e - (m + 1) := by omega
      have h2 : p m * sw F e (2 * e - m) = p (m + 1) := by
        simp only [hp, prod_range_succ]; ring
      rw [h1, h2]
  have hp2 : p (2 * e) = ε := by simp only [hp, gam]; exact div_mul_cancel₀ _ hprod
  have k0 : Λ ^ (2 * e + 1) • U 0 = a ε • U 0 := by
    have := hcyc (2 * e) le_rfl
    rwa [hp2, Nat.sub_self] at this
  have kU : ∀ i, Λ ^ (2 * e + 1) • U i = a ε • U i := by
    intro i
    by_cases hi : i ≤ 2 * e
    · obtain ⟨m, hm, rfl⟩ : ∃ m, m ≤ 2 * e ∧ i = 2 * e - m := ⟨2 * e - i, by omega, by omega⟩
      have hc := hcyc m hm
      have hinv : a (p m)⁻¹ * a (p m) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hpn m hm), map_one]
      have hUi : U (2 * e - m) = (a (p m)⁻¹ * Λ ^ (m + 1)) • U 0 := by
        rw [mul_smul, hc, smul_smul, hinv, one_smul]
      rw [hUi, smul_comm, k0, smul_comm]
    · have : U i = 0 := sum_eq_zero fun j _ => by rw [hz _ (by omega), smul_zero]
      rw [this, smul_zero, smul_zero]
  have key : ∀ n i, 2 * e + 1 ≤ i + n → Λ ^ (2 * e + 1) • u i = a ε • u i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_cases h : 2 * e < i
      · rw [hz i h, smul_zero, smul_zero]
      · have h1 : U i = ∑ j ∈ range e, (a (ec F (j + 1)) * μ ^ (j + 1)) • u (i + 2 * (j + 1))
            + u i := by
          simp only [hU]; rw [sum_range_succ']; simp [ec]
        have h2 := kU i
        rw [h1, smul_add, smul_add, smul_sum, smul_sum] at h2
        have h3 : ∀ j ∈ range e,
            Λ ^ (2 * e + 1) • (a (ec F (j + 1)) * μ ^ (j + 1)) • u (i + 2 * (j + 1)) =
            a ε • (a (ec F (j + 1)) * μ ^ (j + 1)) • u (i + 2 * (j + 1)) := by
          intro j _
          rw [smul_comm, ih (n - 1) (by omega) (i + 2 * (j + 1)) (by omega), smul_comm]
        rw [sum_congr rfl h3] at h2
        exact add_left_cancel h2
  exact fun i => key (2 * e + 1) i (by omega)
end S

section torsion
variable {F : Type*} [Field F]

lemma odd_or (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    (∃ t, Odd t ∧ α ∣ t * β) ∨ (∃ t, Odd t ∧ β ∣ t * α) := by
  obtain ⟨i, x, hx, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hα.ne'
  obtain ⟨j, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hβ.ne'
  rcases le_total i j with h | h
  · refine Or.inl ⟨x, hx, ?_⟩
    rw [mul_comm]; exact mul_dvd_mul_left x ((pow_dvd_pow 2 h).mul_right y)
  · refine Or.inr ⟨y, hy, ?_⟩
    rw [mul_comm]; exact mul_dvd_mul_left y ((pow_dvd_pow 2 h).mul_right x)

/-- Two blocks: opposite signs can be chosen so that the product divides some `X ^ s - 1`. -/
lemma two_blocks (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ c : F, c ≠ 0 ∧ ∃ s, 0 < s ∧
      ((X ^ α - C c) * (X ^ β - C (-c)) : F[X]) ∣ X ^ s - 1 := by
  rcases odd_or α β hα hβ with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · refine ⟨1, one_ne_zero, 2 * (t * β), by have := ht.pos; positivity, ?_⟩
    have h1 : (X ^ α - 1 : F[X]) ∣ X ^ (t * β) - 1 := by obtain ⟨q, hq⟩ := h; rw [hq, pow_mul]; simpa using sub_dvd_pow_sub_pow (_ : F[X]) 1 q
    have h2 : (X ^ β + 1 : F[X]) ∣ X ^ (t * β) + 1 := by
      have := ht.add_dvd_pow_add_pow (X ^ β : F[X]) 1
      rwa [one_pow, ← pow_mul, mul_comm β t] at this
    have := mul_dvd_mul h1 h2
    convert this using 1
    · simp
    · ring
  · refine ⟨-1, by simp, 2 * (t * α), by have := ht.pos; positivity, ?_⟩
    have h1 : (X ^ β - 1 : F[X]) ∣ X ^ (t * α) - 1 := by obtain ⟨q, hq⟩ := h; rw [hq, pow_mul]; simpa using sub_dvd_pow_sub_pow (_ : F[X]) 1 q
    have h2 : (X ^ α + 1 : F[X]) ∣ X ^ (t * α) + 1 := by
      have := ht.add_dvd_pow_add_pow (X ^ α : F[X]) 1
      rwa [one_pow, ← pow_mul, mul_comm α t] at this
    have := mul_dvd_mul h2 h1
    convert this using 1
    · simp
    · ring
end torsion
end TORNIL
