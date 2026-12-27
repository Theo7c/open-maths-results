/-
Steps M7 and M8 (`uniform-power-rate.md`, section 5, estimates (6) and (7)) for Gaussian matrices:
for every `c₂ > 0` there is `d₀` such that for `d ≥ d₀`, outside probability `16/d²`, at once for all
`n ≥ c₂ d²/(log d)³`,
`‖A^n - A₀^n‖_F ≤ d^{-2/5}`, `‖A^n - A₀^n‖₁ ≤ d^{-1/3}`, `|‖A^n‖_F² - ‖A₀^n‖_F²| ≤ d^{-1/3}`.
The trace norm is stated by duality (`TrBd`). Uses steps E1, E2 (lower bound), M2 and
`PowerWeighted`; neither G4 nor the upper bound of G2 is used.
-/
import GaussianM2
import PowerWeighted

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### The weight in an eigenbasis -/

lemma norm_eigU_le (B : Mat) : ‖((isHermitian_gram B).eigenvectorUnitary : Mat)‖ ≤ 1 :=
  norm_le_one_of_dot fun x => le_of_eq (by
    rw [dot_mulVec_transpose, mulVec_mulVec, eigU_mul', one_mulVec])

lemma fro_wR_le {B : Mat} {C : ℝ} (hC : 0 ≤ C) (h : EventEntries B C) {ν : ℝ} (hν : 0 ≤ ν) :
    fro (wR B ν * tmat B * wR B ν)
      ≤ C * √(Real.log d / d) * ∑ k, 1 / (1 + ν * gEig B k) := by
  set U : Mat := ((isHermitian_gram B).eigenvectorUnitary : Mat) with hU
  set e := (isHermitian_gram B).eigenvalues with he
  have hW : gram B = U * diagonal e * Uᵀ := (specFn_id B).symm
  have h1 := fro_weighted_le hC h (eigU_mul' B) hW (a := fun i => 1 / (1 + ν * e i))
    fun i => by have := mul_nonneg hν (eig_nonneg B i); positivity
  have h2 : ∑ i, 1 / (1 + ν * e i) = ∑ k, 1 / (1 + ν * gEig B k) := by
    rw [← trace_specFn B fun g => 1 / (1 + ν * g), specFn, trace_mul_comm, ← Matrix.mul_assoc,
      eigU_mul', Matrix.one_mul, trace_diagonal]
  have h3 : wR B ν = U * diagonal (fun i => √(1 / (1 + ν * e i))) * Uᵀ := by
    rw [wR, specFn]
    simp only [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rfl
  set D : Mat := diagonal fun i => √(1 / (1 + ν * e i)) with hD
  have h4 : wR B ν * tmat B * wR B ν = U * (D * (Uᵀ * tmat B * U) * D) * Uᵀ := by
    rw [h3]; simp only [Matrix.mul_assoc]
  have hn := norm_eigU_le B
  have h5 := fro_mul3_le U (D * (Uᵀ * tmat B * U) * D) Uᵀ hn
    (by rw [norm_transpose']; exact hn) zero_le_one
  rw [h4]
  rw [one_mul, one_mul] at h5
  rw [← h2]
  exact h5.trans h1

lemma term_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    1 / (1 + s ^ 2 * (t + 1) ^ 2) ≤ 2 / s * (1 / (1 + s * t) - 1 / (1 + s * (t + 1))) := by
  have h1 : 0 < 1 + s * t := by positivity
  have h2 : 0 < 1 + s * (t + 1) := by positivity
  have e : 2 / s * (1 / (1 + s * t) - 1 / (1 + s * (t + 1)))
      = 2 / ((1 + s * t) * (1 + s * (t + 1))) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (s * (t + 1) - 1), mul_nonneg hs.le ht, mul_pos hs hs,
    mul_nonneg (mul_pos hs hs).le ht]

/-- `∑ 1/(1 + ν g_j) ≤ K + 2d/√(c₁ν)` from the lower bound (E2). -/
lemma sum_weight_le {B : Mat} {K c₁ ν : ℝ} (hK : 0 ≤ K) (hc : 0 < c₁) (hν : 0 < ν)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 → c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig B k)
    (h0 : ∀ k, 0 ≤ gEig B k) :
    ∑ k, 1 / (1 + ν * gEig B k) ≤ K + 2 * d / √(c₁ * ν) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hK
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcν : 0 < c₁ * ν := by positivity
  set s := √(c₁ * ν) / d with hs
  have hs0 : 0 < s := div_pos (Real.sqrt_pos.2 hcν) hd0
  have hs2 : s ^ 2 = c₁ * ν / (d : ℝ) ^ 2 := by rw [hs, div_pow, Real.sq_sqrt hcν.le]
  set u : ℕ → ℝ := fun j => 1 / (1 + s * (j : ℝ)) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => by simp only [hu]; positivity
  have hdec : ∀ j : ℕ, 1 / (1 + s ^ 2 * ((j : ℝ) + 1) ^ 2) ≤ 2 / s * (u j - u (j + 1)) :=
    fun j => by
      have := term_le hs0 (Nat.cast_nonneg (α := ℝ) j)
      simpa only [hu, Nat.cast_add, Nat.cast_one] using this
  have hterm : ∀ k : Fin d, 1 / (1 + ν * gEig B k)
      ≤ (if ((k : ℕ) : ℝ) + 1 < K then (1 : ℝ) else 0) + 2 / s * (u k - u (k + 1)) := by
    intro k
    have h2 : 0 ≤ 2 / s * (u k - u (k + 1)) := le_trans (by positivity) (hdec k)
    split_ifs with hk
    · have h3 : 1 / (1 + ν * gEig B k) ≤ 1 := by
        rw [div_le_one (by have := mul_nonneg hν.le (h0 k); linarith)]
        linarith [mul_nonneg hν.le (h0 k)]
      linarith
    · rw [zero_add]
      refine le_trans ?_ (hdec k)
      have h4 := mul_le_mul_of_nonneg_left (hE2 k (not_lt.1 hk)) hν.le
      have h5 : s ^ 2 * ((k : ℝ) + 1) ^ 2 = ν * (c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) := by
        rw [hs2]; ring
      exact one_div_le_one_div_of_le (by positivity) (by rw [h5]; linarith)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 : ∑ k : Fin d, (u k - u (k + 1)) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => u j - u (j + 1)) d, Finset.sum_range_sub']
    have : u 0 = 1 := by simp [hu]
    linarith [hu0 d]
  have h7 : ∑ k : Fin d, (if ((k : ℕ) : ℝ) + 1 < K then (1 : ℝ) else 0) ≤ K := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if (j : ℝ) + 1 < K then (1 : ℝ) else 0) d,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (Nat.floor_le hK)
    have : (Finset.range d).filter (fun j : ℕ => (j : ℝ) + 1 < K) ⊆ Finset.range ⌊K⌋₊ := by
      intro j hj
      rw [Finset.mem_range]
      exact Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact (Finset.mem_filter.1 hj).2.le))
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h8 : 2 / s * ∑ k : Fin d, (u k - u (k + 1)) ≤ 2 / s * 1 := by gcongr
  have h9 : 2 / s * 1 = 2 * d / √(c₁ * ν) := by rw [hs]; field_simp
  linarith

/-! ### The estimate for every `n ≥ 1` -/

/-- The three conditions of the good event used in section 5. -/
def EventPow (X : Mat) : Prop :=
  EventE1 41 X ∧ EventE2 (8 * Real.log d) (1 / 12000) X ∧ EventEntries ((1 / √d : ℝ) • X) KM2

noncomputable def KM7 : ℝ := 232 * 47 ^ 4 * KM2

lemma KM7_pos : 0 < KM7 := by rw [KM7, KM2]; norm_num

lemma gEig_nonneg' (B : Mat) (k : Fin d) : 0 ≤ gEig B k := by
  have h : gEig B k ∈ Finset.univ.val.map (isHermitian_gram B).eigenvalues := by
    have h1 : Finset.univ.val.map (isHermitian_gram B).eigenvalues
        = Finset.univ.val.map (gEig B) := by
      rw [← gEig_charpoly, (isHermitian_gram B).roots_charpoly_eq_eigenvalues]; rfl
    rw [h1]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
  rw [← hi]; exact eig_nonneg B i

lemma adm_middle {X : Mat} (h : EventE1 41 X) :
    Adm ((1 / √d : ℝ) • X) (middle ((1 / √d : ℝ) • X)) 47 :=
  ⟨isUnit_det_middle _ fun i => (h.2.2 i).1, middle_form _ fun i => (h.2.2 i).1,
    (norm_middle_le _).trans (by linarith [h.1, h.2.1])⟩

lemma adm_sym {X : Mat} (h : EventE1 41 X) :
    Adm ((1 / √d : ℝ) • X) (1 + gram ((1 / √d : ℝ) • X)) 47 :=
  ⟨isUnit_det_one_add_gram _, sym_form _,
    (norm_add_le _ _).trans (by linarith [h.1, norm_one_le' (d := d)])⟩

lemma projProduct_cay {X : Mat} (hd : 0 < d) (h : EventE1 41 X) :
    projProduct X = cay ((1 / √d : ℝ) • X) (middle ((1 / √d : ℝ) • X)) :=
  projProduct_eq_cay X (by have : (0 : ℝ) < d := by exact_mod_cast hd
                           positivity) fun i => (h.2.2 i).1

/-- **All `n ≥ 1`**: `‖A^n - A₀^n‖_F ≤ C √(log d/d) (8 log d + 220 d/√n)`. -/
theorem pow_diff_all {X : Mat} (hd : 1 ≤ d) (h : EventPow X) {n : ℕ} (hn : 1 ≤ n) :
    fro (projProduct X ^ n - symA ((1 / √d : ℝ) • X)ᵀ ^ n)
      ≤ KM7 * √(Real.log d / d) * (8 * Real.log d + 220 * (d / √n)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hKM : (0 : ℝ) ≤ KM2 := by rw [KM2]; norm_num
  set B := (1 / √d : ℝ) • X with hB
  have hw := weighted_power_diff (adm_middle h1) (adm_sym h1) (by norm_num) hn
  have e : middle B - (1 + gram B) = tmat B := by rw [middle, tmat]; abel
  rw [e] at hw
  rw [projProduct_cay hd h1, symA_transpose_eq_cay]
  have h4 := fro_wR_le hKM h3 hn0.le
  have h5 := sum_weight_le (B := B) (K := 8 * Real.log d) (by positivity) (by norm_num) hn0 h2
    (gEig_nonneg' B)
  have h6 : 2 * (d : ℝ) / √(1 / 12000 * n) ≤ 220 * (d / √n) := by
    have hs : 1 / 110 ≤ √(1 / 12000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    rw [Real.sqrt_mul (by norm_num), ← mul_div_assoc, div_le_div_iff₀ (by positivity) hsn]
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 220 * d * √(n : ℝ))
    linarith
  calc _ ≤ 232 * 47 ^ 4 * (KM2 * √(Real.log d / d) * (8 * Real.log d + 220 * (d / √n))) := by
        refine hw.trans (mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity))
        exact mul_le_mul_of_nonneg_left (h5.trans (by linarith)) (by positivity)
    _ = _ := by rw [KM7]; ring

/-- (2) of the paper: both powers. -/
lemma pow_size {X : Mat} (hd : 1 ≤ d) (h : EventPow X) {n : ℕ} (hn : 1 ≤ n) :
    frobSq (projProduct X ^ n) ≤ 32 * Real.log d + 15510 * (d / √n) ∧
      frobSq (symA ((1 / √d : ℝ) • X)ᵀ ^ n) ≤ 32 * Real.log d + 15510 * (d / √n) := by
  obtain ⟨h1, h2, -⟩ := h
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hK : 0 ≤ 8 * Real.log d := by positivity
  have hs : 1 / 110 ≤ √(1 / 12000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2' : √2 ≤ (3 / 2 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hb : max (4 * (8 * Real.log d)) (2 * √2 * 47 * (d / √(1 / 12000)) / √n)
      ≤ 32 * Real.log d + 15510 * (d / √n) := by
    have h0 : 0 ≤ (d : ℝ) / √n := by positivity
    refine max_le (by linarith) ?_
    have h3 : 1 / √(1 / 12000 : ℝ) ≤ 110 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc _ = 2 * √2 * 47 * (1 / √(1 / 12000)) * (d / √n) := by ring
      _ ≤ 2 * (3 / 2) * 47 * 110 * (d / √n) := by gcongr
      _ ≤ _ := by linarith
  rw [projProduct_cay hd h1, symA_transpose_eq_cay]
  exact ⟨(nash_cay _ _ (adm_middle h1).unit (adm_middle h1).form hK (by norm_num)
      (adm_middle h1).norm h2 hn).trans hb,
    (nash_cay _ _ (adm_sym h1).unit (adm_sym h1).form hK (by norm_num)
      (adm_sym h1).norm h2 hn).trans hb⟩

/-- The range `n ≥ c d²/(log d)³`, constants explicit, no `d` large. -/
lemma pow_range {X : Mat} (hL : 1 ≤ Real.log d) (h : EventPow X) {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : c * (d : ℝ) ^ 2 / Real.log d ^ 3 ≤ n) :
    fro (projProduct X ^ n - symA ((1 / √d : ℝ) • X)ᵀ ^ n)
        ≤ KM7 * (8 + 220 / √c) * (Real.log d ^ 3 / √d) ∧
      fro (projProduct X ^ n) ≤ (32 + 15510 / √c) * Real.log d ∧
      fro (symA ((1 / √d : ℝ) • X)ᵀ ^ n) ≤ (32 + 15510 / √c) * Real.log d := by
  set L := Real.log d with hLd
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h0 => by
    rw [hLd, h0] at hL; norm_num at hL
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hu : (d : ℝ) / √n ≤ L ^ 2 / √c := by
    rw [div_le_div_iff₀ hsn hsc]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hn0.le]
    rw [div_le_iff₀ (by positivity)] at hn
    have h3 : L ^ 3 ≤ (L ^ 2) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hL (by norm_num)
    have := mul_le_mul_of_nonneg_left h3 hn0.le
    linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  refine ⟨?_, ?_⟩
  · have h1 := pow_diff_all hd h hn1
    have h2 : √(L / d) ≤ L / √d := by
      rw [Real.sqrt_div hL0.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨hL0.le, hL2⟩
    have hK := KM7_pos
    calc _ ≤ KM7 * √(L / d) * (8 * L + 220 * (d / √n)) := h1
      _ ≤ KM7 * (L / √d) * (8 * L ^ 2 + 220 * (L ^ 2 / √c)) := by gcongr
      _ = _ := by ring
  · have h1 := pow_size hd h hn1
    set C := 32 + 15510 / √c with hC
    have hC1 : 1 ≤ C := by
      have : 0 ≤ 15510 / √c := by positivity
      linarith
    have h2 : 32 * L + 15510 * (d / √n) ≤ (C * L) ^ 2 := by
      calc _ ≤ 32 * L ^ 2 + 15510 * (L ^ 2 / √c) := by gcongr
        _ = C * L ^ 2 := by rw [hC]; ring
        _ ≤ C ^ 2 * L ^ 2 := by gcongr; nlinarith
        _ = _ := by ring
    exact ⟨Real.sqrt_le_iff.2 ⟨by positivity, h1.1.trans h2⟩,
      Real.sqrt_le_iff.2 ⟨by positivity, h1.2.trans h2⟩⟩

/-! ### Estimates (6) and (7) -/

/-- The conclusion of section 5 for one sample: (6) and (7), all `n ≥ c₂ d²/(log d)³`. -/
def SectionFive (c₂ : ℝ) (X : Mat) : Prop :=
  ∀ n : ℕ, c₂ * (d : ℝ) ^ 2 / Real.log d ^ 3 ≤ n →
    fro (projProduct X ^ n - symA ((1 / √d : ℝ) • X)ᵀ ^ n) ≤ (d : ℝ) ^ (-(2 / 5) : ℝ) ∧
    TrBd (projProduct X ^ n - symA ((1 / √d : ℝ) • X)ᵀ ^ n) ((d : ℝ) ^ (-(1 / 3) : ℝ)) ∧
    |frobSq (projProduct X ^ n) - frobSq (symA ((1 / √d : ℝ) • X)ᵀ ^ n)|
      ≤ (d : ℝ) ^ (-(1 / 3) : ℝ)

lemma abs_frobSq_sub_le (M N : Mat) : |frobSq M - frobSq N| ≤ fro (M - N) * (fro M + fro N) := by
  have h1 : fro M ≤ fro (M - N) + fro N := by simpa using fro_add_le (M - N) N
  have h2 : fro N ≤ fro (M - N) + fro M := by
    have := fro_add_le (-(M - N)) M
    rw [fro_neg] at this
    simpa using this
  have h3 : 0 ≤ fro M + fro N := add_nonneg (fro_nonneg _) (fro_nonneg _)
  rw [← fro_sq, ← fro_sq, show fro M ^ 2 - fro N ^ 2 = (fro M - fro N) * (fro M + fro N) by ring,
    abs_mul, abs_of_nonneg h3]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) h3

open Filter in
lemma eventually_log_pow (C a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, C * (Real.log d ^ k / √d) ≤ (d : ℝ) ^ (a - 1 / 2) := by
  have h1 : (fun x : ℝ => Real.log x ^ (k : ℝ)) =o[atTop] fun x => x ^ a :=
    isLittleO_log_rpow_rpow_atTop _ ha
  have h2 := (h1.def (c := 1 / (|C| + 1)) (by positivity)).and (eventually_ge_atTop (1 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h2] with d hd
  obtain ⟨h3, h4⟩ := hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL := Real.log_nonneg h4
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    at h3
  rw [Real.rpow_sub hd0, ← Real.sqrt_eq_rpow, ← mul_div_assoc]
  have h5 : C * Real.log d ^ k ≤ (d : ℝ) ^ a := by
    calc _ ≤ (|C| + 1) * Real.log d ^ k := by gcongr; linarith [le_abs_self C]
      _ ≤ (|C| + 1) * (1 / (|C| + 1) * (d : ℝ) ^ a) := by gcongr
      _ = _ := by field_simp
  gcongr

/-- **Steps M7, M8, deterministic**: on the good event, (6) and (7) hold for `d ≥ d₀(c₂)`. -/
theorem section_five_det {c₂ : ℝ} (hc : 0 < c₂) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ X : Matrix (Fin d) (Fin d) ℝ, EventPow X → SectionFive c₂ X := by
  set c := c₂ / 3 with hcd
  have hc3 : 0 < c := by positivity
  set C₁ := KM7 * (8 + 220 / √c) with hC₁
  set C₂ := 32 + 15510 / √c with hC₂
  have hK := KM7_pos
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hsmall : ∀ᶠ d : ℕ in Filter.atTop, 1 ≤ Real.log d ∧ Real.log d ^ 3 ≤ c * (d : ℝ) ^ 2 := by
    have h1 := eventually_log_pow (1 / c) 1 one_pos 3
    have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
    filter_upwards [h1, h2, Filter.eventually_ge_atTop 1] with d h3 h4 h5
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h5
    have hd0 : (0 : ℝ) < d := by linarith
    refine ⟨h4, ?_⟩
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
      div_le_iff₀ (Real.sqrt_pos.2 hd0), Real.mul_self_sqrt hd0.le, one_div, inv_mul_le_iff₀ hc3]
      at h3
    exact h3.trans (by gcongr; nlinarith)
  have hall := hsmall.and ((eventually_log_pow C₁ (1 / 10) (by norm_num) 3).and
    (eventually_log_pow (2 * (C₁ * C₂)) (1 / 6) (by norm_num) 4))
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.1 hall
  refine ⟨d₀, fun d hd X hX n hn => ?_⟩
  obtain ⟨⟨hL, hdn⟩, h6, h7⟩ := hd₀ d hd
  rw [show (1 : ℝ) / 10 - 1 / 2 = -(2 / 5) by norm_num] at h6
  rw [show (1 : ℝ) / 6 - 1 / 2 = -(1 / 3) by norm_num] at h7
  have hL0 : 0 < Real.log d := by linarith
  set r := c * (d : ℝ) ^ 2 / Real.log d ^ 3 with hr
  have hr1 : 1 ≤ r := by rw [hr, one_le_div (by positivity)]; exact hdn
  have hn3 : 3 * r ≤ n := by
    refine le_trans (le_of_eq ?_) hn
    rw [hr, hcd]; ring
  set A := projProduct X
  set A₀ := symA ((1 / √d : ℝ) • X)ᵀ
  set x := C₁ * (Real.log d ^ 3 / √d) with hx
  set y := C₂ * Real.log d with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hxy : 2 * (x * y) ≤ (d : ℝ) ^ (-(1 / 3) : ℝ) := by
    refine le_trans (le_of_eq ?_) h7
    rw [hx, hy]; ring
  have hR := fun (m : ℕ) (hm : r ≤ m) => pow_range hL hX hc3 hm
  obtain ⟨b1, b2, b3⟩ := hR n (by linarith)
  refine ⟨b1.trans h6, ?_, ?_⟩
  · obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q : ℕ, p + q = n ∧ n ≤ 2 * p + 1 ∧ n ≤ 2 * q :=
      ⟨n / 2, n - n / 2, by omega, by omega, by omega⟩
    have hp' : (n : ℝ) ≤ 2 * p + 1 := by exact_mod_cast hp
    have hq' : (n : ℝ) ≤ 2 * q := by exact_mod_cast hq
    obtain ⟨p1, p2, -⟩ := hR p (by linarith)
    obtain ⟨q1, -, q3⟩ := hR q (by linarith)
    have e : A ^ n - A₀ ^ n = A ^ p * (A ^ q - A₀ ^ q) + (A ^ p - A₀ ^ p) * A₀ ^ q := by
      rw [← hpq, pow_add, pow_add]; noncomm_ring
    rw [e]
    refine ((trBd_mul _ _).add (trBd_mul _ _)).mono (le_trans ?_ hxy)
    have t1 := mul_le_mul p2 q1 (fro_nonneg _) hy0
    have t2 := mul_le_mul p1 q3 (fro_nonneg _) hx0
    linarith
  · refine (abs_frobSq_sub_le _ _).trans (le_trans ?_ hxy)
    have t := mul_le_mul b1 (add_le_add b2 b3) (add_nonneg (fro_nonneg _) (fro_nonneg _)) hx0
    linarith

/-- The good event of section 5 fails with probability at most `16/d²`. -/
theorem gaussian_eventPow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 88000 ≤ d) :
    P {ω | ¬ EventPow (X ω)} ≤ ENNReal.ofReal (16 / (d : ℝ) ^ 2) := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : P {ω | ¬ EventE1 41 (X ω)} ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) :=
    (gaussian_E1 hX (by omega)).trans (ENNReal.ofReal_le_ofReal (by
      have := num_small hd
      calc _ ≤ 5 * (1 / (d : ℝ) ^ 2) := by gcongr
        _ = _ := by ring))
  have h2 : P {ω | ¬ EventE2 (8 * Real.log d) (1 / 12000) (X ω)}
      ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 2) :=
    (gaussian_E2 hX (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal (by
      gcongr
      · linarith
      · norm_num))
  have h3 := gaussian_entries hX hd
  have hsub : {ω | ¬ EventPow (X ω)} ⊆ {ω | ¬ EventE1 41 (X ω)} ∪
      ({ω | ¬ EventE2 (8 * Real.log d) (1 / 12000) (X ω)} ∪
        {ω | ¬ EventEntries ((1 / √d : ℝ) • X ω) KM2}) := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    exact hω ⟨not_not.1 hn.1, not_not.1 hn.2.1, not_not.1 hn.2.2⟩
  calc _ ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) + (ENNReal.ofReal (1 / (d : ℝ) ^ 2)
        + ENNReal.ofReal (10 / (d : ℝ) ^ 2)) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1
          ((measure_union_le _ _).trans (add_le_add h2 h3))))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Steps M7 and M8 for Gaussian matrices**, estimates (6) and (7) of section 5. For every
`c₂ > 0` there is `d₀` such that for `d ≥ d₀`, outside probability `16/d²`, the same sample satisfies
(6) and (7) for every `n ≥ c₂ d²/(log d)³`. -/
theorem gaussian_section_five {c₂ : ℝ} (hc : 0 < c₂) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
      P {ω | ¬ SectionFive c₂ (X ω)} ≤ ENNReal.ofReal (16 / (d : ℝ) ^ 2) := by
  obtain ⟨d₀, h⟩ := section_five_det hc
  refine ⟨max d₀ 88000, fun d hd Ω _ P _ X hX => ?_⟩
  exact (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω hE =>
    hω (h d ((le_max_left _ _).trans hd) _ hE))).trans
    (gaussian_eventPow hX ((le_max_right _ _).trans hd))

end B301

#print axioms B301.weighted_power_diff
#print axioms B301.pow_diff_all
#print axioms B301.section_five_det
#print axioms B301.gaussian_section_five
