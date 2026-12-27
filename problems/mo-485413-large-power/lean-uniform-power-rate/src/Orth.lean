/-
Linear functionals of a Haar distributed orthogonal matrix are sub-Gaussian with variance `O(1/n)`:
`E exp⟨g,O⟩ ≤ 2 exp(13 ‖g‖_F²/n)`.  Proof: compare with a Gaussian matrix, whose polar part is
averaged over signed cyclic permutations (Jensen).  No concentration theorem on `SO(n)` is used.
-/
import Mathlib
import GaussianE2Full
import Comparison

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The orthogonal group `O(n)`. -/
abbrev Orth (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

lemma orth_mul_transpose (O : Orth n) : (O : Mat) * (O : Mat)ᵀ = 1 := by
  exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 O.2

lemma orth_transpose_mul (O : Orth n) : (O : Mat)ᵀ * (O : Mat) = 1 :=
  mul_eq_one_comm.1 (orth_mul_transpose O)

def mkOrth (M : Mat) (h : M * Mᵀ = 1) : Orth n :=
  ⟨M, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 h⟩

instance : CompactSpace (Orth n) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (isClosed_unitary (R := Mat)) fun M hM => ?_
  intro i _ j _
  have := entry_norm_bound_of_unitary (𝕜 := ℝ) (U := M) hM i j
  exact abs_le.1 this

/-- `⟨g,M⟩ = ∑ g_ij M_ij`. -/
def ip (g M : Mat) : ℝ := ∑ i, ∑ j, g i j * M i j

lemma ip_eq_trace (g M : Mat) : ip g M = (gᵀ * M).trace := by
  simp only [ip, trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_comm

lemma ip_mul (g Q M O : Mat) : ip g (Q * M * O) = ip (Qᵀ * g * Oᵀ) M := by
  rw [ip_eq_trace, ip_eq_trace, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

lemma frobSq_orth (g : Mat) {Q O : Mat} (hQ : Q * Qᵀ = 1) (hO : O * Oᵀ = 1) :
    frobSq (Qᵀ * g * Oᵀ) = frobSq g := by
  have h1 : frobSq (Qᵀ * g * Oᵀ) = frobSq (Qᵀ * g) := by
    rw [← frobSq_transpose, frobSq_eq_trace, transpose_transpose, transpose_mul, transpose_transpose,
      ← frobSq_transpose (Qᵀ * g), frobSq_eq_trace, transpose_transpose]
    congr 1
    calc _ = Qᵀ * g * (Oᵀ * O) * (Qᵀ * g)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.1 hO, Matrix.mul_one]
  rw [h1, frobSq_eq_trace, frobSq_eq_trace, transpose_mul, transpose_transpose]
  congr 1
  calc _ = gᵀ * (Q * Qᵀ) * g := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, Matrix.mul_one]

/-- Laplace transform of a Gaussian matrix. -/
lemma lint_ip (g : Mat) : ∫⁻ x, ex (ip g (mat x)) ∂colLaw n = ex (frobSq g / 2) := by
  have e : ∀ x : Fin n → Fin n → ℝ, ip g (mat x) = ∑ j, x j ⬝ᵥ (fun i => g i j) := by
    intro x
    simp only [ip, mat, of_apply, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [e, ex_sum]
  rw [lint_pi_prod (gv n) (fun j y => ex (y ⬝ᵥ fun i => g i j)) fun i => by
    unfold dotProduct; fun_prop]
  simp_rw [lint_dot]
  rw [← ex_sum, ← Finset.sum_div, ← frobSq_col]

/-! ### Signed cyclic permutations -/

/-- `Q M Qᵀ` has entries `s_i s_j M_{i+c,j+c}`. -/
def sgnShift [NeZero n] (q : (Fin n → Bool) × Fin n) : Mat :=
  of fun i j => if j = i + q.2 then sgn q.1 i else 0

lemma sgnShift_conj [NeZero n] (q : (Fin n → Bool) × Fin n) (M : Mat) (i j : Fin n) :
    (sgnShift q * M * (sgnShift q)ᵀ) i j
      = sgn q.1 i * sgn q.1 j * M (i + q.2) (j + q.2) := by
  simp [sgnShift, mul_apply, transpose_apply]
  ring

lemma sgnShift_orth [NeZero n] (q : (Fin n → Bool) × Fin n) :
    (sgnShift q : Mat) * (sgnShift q)ᵀ = 1 := by
  ext i j
  have := sgnShift_conj q 1 i j
  rw [Matrix.mul_one] at this
  rw [this, one_apply, one_apply]
  by_cases h : i = j
  · subst h; have := sgn_sq q.1 i; simp; nlinarith
  · simp [h]

lemma sum_sgn_mul (i j : Fin n) (h : i ≠ j) :
    ∑ s : Fin n → Bool, sgn s i * sgn s j = 0 := by
  have hinv : Function.Involutive fun s : Fin n → Bool => Function.update s i (!s i) := by
    intro s; ext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have h1 := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) fun s : Fin n → Bool => sgn s i * sgn s j
  have h2 : ∀ s : Fin n → Bool, sgn (Function.Involutive.toPerm _ hinv s) i
        * sgn (Function.Involutive.toPerm _ hinv s) j
      = -(sgn s i * sgn s j) := by
    intro s
    change sgn (Function.update s i (!s i)) i * sgn (Function.update s i (!s i)) j = _
    simp only [sgn, Function.update_self, Function.update_of_ne h.symm]
    cases s i <;> cases s j <;> simp
  simp_rw [h2, Finset.sum_neg_distrib] at h1
  linarith

lemma sum_sgnShift [NeZero n] (M : Mat) :
    ∑ q, sgnShift q * M * (sgnShift q)ᵀ
      = ((Fintype.card ((Fin n → Bool) × Fin n) : ℝ) * (M.trace / n)) • (1 : Mat) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [sgnShift_conj]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  by_cases h : i = j
  · subst h
    have : ∀ s : Fin n → Bool, sgn s i * sgn s i = 1 := fun s => by
      have := sgn_sq s i; nlinarith
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Matrix.smul_apply, one_apply_eq, smul_eq_mul, Fintype.card_prod,
      Fintype.card_fin]
    have e : ∑ c, M (i + c) (i + c) = M.trace :=
      Equiv.sum_comp (Equiv.addLeft i) fun k => M k k
    rw [e]; push_cast; field_simp
  · simp [sum_sgn_mul i j h, h]

/-! ### Jensen for finite averages -/

lemma ex_avg {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) {m : ℝ}
    (hm : ∑ i, y i = Fintype.card ι * m) : (Fintype.card ι : ℝ≥0∞) * ex m ≤ ∑ i, ex (y i) := by
  have h : (Fintype.card ι : ℝ) * Real.exp m ≤ ∑ i, Real.exp (y i) := by
    calc (Fintype.card ι : ℝ) * Real.exp m = ∑ i, Real.exp m * (1 + (y i - m)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hm]
          simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have := Real.add_one_le_exp (y i - m)
          calc _ ≤ Real.exp m * Real.exp (y i - m) := by gcongr; linarith
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
  simp only [ex]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-! ### Polar part -/

lemma eigenvalues_eq_gEig (B : Mat) (i : Fin n) :
    ∃ k, (isHermitian_gram B).eigenvalues i = gEig B k := by
  have h : Multiset.map (isHermitian_gram B).eigenvalues Finset.univ.val
      = Multiset.map (gEig B) Finset.univ.val := by
    rw [← gEig_charpoly, (isHermitian_gram B).roots_charpoly_eq_eigenvalues]
    rfl
  have h1 : (isHermitian_gram B).eigenvalues i ∈ Multiset.map (gEig B) Finset.univ.val := by
    rw [← h]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.1 h1
  exact ⟨k, hk.symm⟩

lemma eigenvalues_le_norm (B : Mat) (i : Fin n) :
    (isHermitian_gram B).eigenvalues i ≤ ‖gram B‖ := by
  have h := spectrum.norm_le_norm_mul_of_mem
    ((isHermitian_gram B).eigenvalues_mem_spectrum_real i)
  have h1 : ‖(1 : Mat)‖ ≤ 1 := norm_le_one_of_dot fun x => by rw [one_mulVec]
  exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right (norm_nonneg _) h1))

lemma specFn_congr' (B : Mat) {f g : ℝ → ℝ}
    (h : ∀ i, f ((isHermitian_gram B).eigenvalues i) = g ((isHermitian_gram B).eigenvalues i)) :
    specFn B f = specFn B g := by simp only [specFn, h]

lemma trace_specFn' (B : Mat) (f : ℝ → ℝ) :
    (specFn B f).trace = ∑ i, f ((isHermitian_gram B).eigenvalues i) := by
  rw [specFn, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, eigU_mul', Matrix.mul_one,
    trace_diagonal]

/-- An invertible `B` has an orthogonal `O` with `tr(BO) = ‖B‖_{S₁} ≥ ‖B‖_F²/‖B‖`. -/
lemma exists_polar (B : Mat) (h0 : ∀ k, 0 < gEig B k) (h5 : ‖gram B‖ ≤ 5) :
    ∃ O : Orth n, (gram B).trace / √5 ≤ (B * (O : Mat)).trace := by
  set H := isHermitian_gram Bᵀ
  have hpos : ∀ i, 0 < H.eigenvalues i := fun i => by
    obtain ⟨k, hk⟩ := eigenvalues_eq_gEig Bᵀ i
    rw [hk, gEig_transpose]; exact h0 k
  have h5' : ‖gram Bᵀ‖ ≤ 5 := by
    have h1 := norm_sq_eq B
    have h2 := norm_sq_eq Bᵀ
    rw [norm_transpose'] at h2
    exact (h2.symm.trans h1).trans_le h5
  set R : Mat := specFn Bᵀ fun x => 1 / √x with hR
  have hBB : B * Bᵀ = specFn Bᵀ fun x => x := by rw [specFn_id, gram, transpose_transpose]
  have hO : (Bᵀ * R)ᵀ * (Bᵀ * R) = 1 := by
    rw [transpose_mul, transpose_transpose, hR, specFn_transpose]
    calc _ = specFn Bᵀ (fun x => 1 / √x) * (B * Bᵀ) * specFn Bᵀ (fun x => 1 / √x) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hBB, specFn_mul, specFn_mul, ← specFn_one Bᵀ]
        refine specFn_congr' Bᵀ fun i => ?_
        have h1 := Real.mul_self_sqrt (hpos i).le
        have h2 : √(H.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
        change 1 / √(H.eigenvalues i) * H.eigenvalues i * (1 / √(H.eigenvalues i)) = 1
        field_simp
        rw [sq, h1]
  refine ⟨mkOrth (Bᵀ * R) (mul_eq_one_comm.1 hO), ?_⟩
  change _ ≤ (B * (Bᵀ * R)).trace
  have ht : (gram B).trace = ∑ i, H.eigenvalues i := by
    rw [gram, trace_mul_comm, hBB, trace_specFn']
  rw [← Matrix.mul_assoc, hBB, hR, specFn_mul, trace_specFn', ht, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Real.sq_sqrt (hpos i).le
  have h2 : 0 < √(H.eigenvalues i) := Real.sqrt_pos.2 (hpos i)
  have h3 : √(H.eigenvalues i) ≤ √5 :=
    Real.sqrt_le_sqrt ((eigenvalues_le_norm Bᵀ i).trans h5')
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (hpos i).le h2 h3

/-! ### Haar measure -/

/-- The Haar probability measure on `O(n)`. -/
noncomputable def haarO (n : ℕ) : Measure (Orth n) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarO n) := ⟨by
  have := Measure.haarMeasure_self (G := Orth n) (K₀ := ⊤)
  simpa [haarO] using this⟩

instance : (haarO n).IsMulLeftInvariant := by unfold haarO; infer_instance

lemma continuous_ip (g : Mat) : Continuous fun O : Orth n => ip g (O : Mat) := by
  unfold ip
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp
    continuous_subtype_val))

/-- Laplace transform of `⟨g,O⟩`. -/
noncomputable def lapO (g : Mat) (c : ℝ) : ℝ≥0∞ := ∫⁻ O : Orth n, ex (c * ip g (O : Mat)) ∂haarO n

lemma lapO_neg (g : Mat) (c : ℝ) : lapO g (-c) = lapO g c := by
  have h : (-1 : Mat) * (-1 : Mat)ᵀ = 1 := by simp
  have := lintegral_mul_left_eq_self (μ := haarO n)
    (fun O : Orth n => ex (c * ip g (O : Mat))) (mkOrth (-1) h)
  rw [lapO, lapO, ← this]
  refine lintegral_congr fun O => ?_
  congr 1
  change _ = c * ip g ((-1 : Mat) * (O : Mat))
  simp [ip, Finset.sum_neg_distrib]

lemma lapO_mono (g : Mat) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : lapO g a ≤ lapO g b := by
  have key : ∀ y : ℝ, ex (a * y) + ex (-a * y) ≤ ex (b * y) + ex (-b * y) := by
    intro y
    simp only [ex]
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.cosh_le_cosh.2 (show |a * y| ≤ |b * y| by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; gcongr)
    rw [Real.cosh_eq, Real.cosh_eq, ← neg_mul, ← neg_mul] at this
    linarith
  have hm : ∀ c : ℝ, Measurable fun O : Orth n => ex (c * ip g (O : Mat)) := fun c =>
    measurable_ex.comp (continuous_const.mul (continuous_ip g)).measurable
  have h : 2 * lapO g a ≤ 2 * lapO g b := by
    calc 2 * lapO g a = lapO g a + lapO g (-a) := by rw [lapO_neg, two_mul]
      _ = ∫⁻ O : Orth n, (ex (a * ip g (O : Mat)) + ex (-a * ip g (O : Mat))) ∂haarO n :=
          (lintegral_add_left (hm a) _).symm
      _ ≤ ∫⁻ O : Orth n, (ex (b * ip g (O : Mat)) + ex (-b * ip g (O : Mat))) ∂haarO n :=
          lintegral_mono fun O => key _
      _ = lapO g b + lapO g (-b) := lintegral_add_left (hm b) _
      _ = _ := by rw [lapO_neg, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h

lemma lapO_le_of_good [NeZero n] (g : Mat) (x : Fin n → Fin n → ℝ)
    (h0 : ∀ k, 0 < gEig ((1 / √n : ℝ) • mat x) k) (h5 : EventE1 41 (mat x)) :
    (Fintype.card ((Fin n → Bool) × Fin n) : ℝ≥0∞) * lapO g (√n / 5)
      ≤ ∑ q, ∫⁻ O : Orth n, ex (ip g (sgnShift q * mat x * (O : Mat))) ∂haarO n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn
  set B : Mat := (1 / √n : ℝ) • mat x with hB
  obtain ⟨O₀, hO₀⟩ := exists_polar B h0 h5.1
  have hx : mat x = (√n : ℝ) • B := by
    rw [hB, smul_smul, mul_one_div_cancel hs.ne', one_smul]
  have htr : (n : ℝ) / 2 ≤ (gram B).trace := by
    rw [trace]
    calc (n : ℝ) / 2 = ∑ _i : Fin n, (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (h5.2.2 i).1
  set τ := (mat x * (O₀ : Mat)).trace / n with hτ
  have hτ' : √n / 5 ≤ τ := by
    have h1 : (n : ℝ) / 5 ≤ (B * (O₀ : Mat)).trace := by
      refine le_trans ?_ hO₀
      have h3 : √(5 : ℝ) ≤ 5 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [hτ, hx, smul_mul, trace_smul, smul_eq_mul, le_div_iff₀ hn]
    nlinarith
  refine (mul_le_mul_right (lapO_mono g (by positivity) hτ') _).trans ?_
  have hinv : ∀ q : (Fin n → Bool) × Fin n,
      ∫⁻ O : Orth n, ex (ip g (sgnShift q * mat x * (O : Mat))) ∂haarO n
        = ∫⁻ O : Orth n, ex (ip g (sgnShift q * (mat x * O₀) * (sgnShift q)ᵀ * (O : Mat)))
            ∂haarO n := by
    intro q
    have hq : (sgnShift q : Mat)ᵀ * ((sgnShift q : Mat)ᵀ)ᵀ = 1 := by
      rw [transpose_transpose]; exact mul_eq_one_comm.1 (sgnShift_orth q)
    rw [← lintegral_mul_left_eq_self (μ := haarO n)
      (fun O : Orth n => ex (ip g (sgnShift q * mat x * (O : Mat)))) (O₀ * mkOrth _ hq)]
    refine lintegral_congr fun O => ?_
    congr 2
    change _ * (((O₀ : Mat) * (sgnShift q)ᵀ) * (O : Mat)) = _
    simp only [Matrix.mul_assoc]
  simp_rw [hinv]
  have hm : ∀ M : Mat, Measurable fun O : Orth n => ex (ip g (M * (O : Mat))) := by
    intro M
    have : ∀ O : Orth n, ip g (M * (O : Mat)) = ip (Mᵀ * g) (O : Mat) := by
      intro O
      have := ip_mul g M (O : Mat) 1
      simpa using this
    simp_rw [this]
    exact measurable_ex.comp (continuous_ip _).measurable
  rw [← lintegral_finsetSum _ fun q _ => hm _, lapO,
    ← lintegral_const_mul _ (show Measurable fun O : Orth n => ex (τ * ip g (O : Mat)) from
      measurable_ex.comp (continuous_const.mul (continuous_ip g)).measurable)]
  refine lintegral_mono fun O => ex_avg _ ?_
  have hlin : ∀ M : (Fin n → Bool) × Fin n → Mat,
      ∑ q, ip g (M q * (O : Mat)) = ip g ((∑ q, M q) * (O : Mat)) := by
    intro M
    simp only [ip_eq_trace, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  rw [hlin, sum_sgnShift, smul_mul, Matrix.one_mul, ip_eq_trace, ip_eq_trace, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  ring

/-- **Sub-Gaussian linear functionals of a Haar orthogonal matrix.** -/
theorem orth_subgaussian (hn : 22000 ≤ n) (g : Mat) :
    ∫⁻ O : Orth n, ex (ip g (O : Mat)) ∂haarO n ≤ 2 * ex (13 * frobSq g / n) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set g' : Mat := (5 / √n) • g with hg'
  have h1 : ∫⁻ O : Orth n, ex (ip g (O : Mat)) ∂haarO n = lapO g' (√n / 5) := by
    refine lintegral_congr fun O => ?_
    congr 1
    simp only [ip, hg', Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    field_simp
  have h2 : frobSq g' = 25 / n * frobSq g := by
    simp only [frobSq, hg', Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow, div_pow]
    rw [Real.sq_sqrt hn0.le]; norm_num
  rw [h1]
  set N : ℝ≥0∞ := (Fintype.card ((Fin n → Bool) × Fin n) : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast Fintype.card_ne_zero
  have hN1 : N ≠ ∞ := ENNReal.natCast_ne_top _
  have hm : ∀ q, Measurable fun p : (Fin n → Fin n → ℝ) × Orth n =>
      ex (ip g' (sgnShift q * mat p.1 * (p.2 : Mat))) := by
    intro q
    refine measurable_ex.comp (Continuous.measurable ?_)
    unfold ip mat
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine continuous_const.mul (Continuous.matrix_elem ?_ i j)
    refine Continuous.matrix_mul (Continuous.matrix_mul continuous_const ?_)
      (continuous_subtype_val.comp continuous_snd)
    exact continuous_matrix fun i j => (continuous_apply i).comp
      ((continuous_apply j).comp continuous_fst)
  set F : (Fin n → Fin n → ℝ) → ℝ≥0∞ := fun x =>
    ∑ q, ∫⁻ O : Orth n, ex (ip g' (sgnShift q * mat x * (O : Mat))) ∂haarO n with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun q _ => (hm q).lintegral_prod_right'
  have hFi : ∫⁻ x, F x ∂colLaw n = N * ex (frobSq g' / 2) := by
    rw [hF, lintegral_finsetSum _ fun q _ => (hm q).lintegral_prod_right']
    have : ∀ q, ∫⁻ x, ∫⁻ O : Orth n, ex (ip g' (sgnShift q * mat x * (O : Mat))) ∂haarO n ∂colLaw n
        = ex (frobSq g' / 2) := by
      intro q
      rw [lintegral_lintegral_swap (hm q).aemeasurable]
      simp_rw [ip_mul, lint_ip, frobSq_orth g' (sgnShift_orth q) (orth_mul_transpose _)]
      simp
    simp_rw [this]
    simp [hN]
  set Bad : Set (Fin n → Fin n → ℝ) := {x | ¬ EventE1 41 (mat x)}
    ∪ {x | ¬ EventE2 0 ((1 / 4 / 2) ^ 4 / (4 * Real.exp 8)) (mat x)} with hBad
  have hbad : colLaw n Bad ≤ 1 / 2 := by
    refine (measure_union_le _ _).trans ?_
    have a1 := eventE1_colLaw hn
    have a2 := eventE2_full_colLaw (d := n) (by omega) (t := 1 / 4 / 2) (by norm_num) (by norm_num)
    refine (add_le_add a1 a2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (q := 1 / 2) ?_).trans (by simp)
    have h3 : Real.exp (-(n / 200 : ℝ)) ≤ 1 / 20 := by
      have h4 := Real.add_one_le_exp (n / 200 : ℝ)
      have h5 : (22000 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hgood : Badᶜ ⊆ {x | N * lapO g' (√n / 5) ≤ F x} := by
    intro x hx
    simp only [hBad, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
    refine lapO_le_of_good g' x (fun k => ?_) hx.1
    refine lt_of_lt_of_le ?_ (hx.2 k (by positivity))
    positivity
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ colLaw n {x | N * lapO g' (√n / 5) ≤ F x} := by
    have a1 : (1 : ℝ≥0∞) ≤ colLaw n Bad + colLaw n Badᶜ := by
      rw [← measure_univ (μ := colLaw n), ← Set.union_compl_self Bad]
      exact measure_union_le _ _
    have a2 : (1 : ℝ≥0∞) ≤ 1 / 2 + colLaw n {x | N * lapO g' (√n / 5) ≤ F x} :=
      a1.trans (add_le_add hbad (measure_mono hgood))
    have a3 : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    nth_rewrite 1 [a3] at a2
    exact (ENNReal.add_le_add_iff_left (by simp)).1 a2
  have hmk := mul_meas_ge_le_lintegral hFm (N * lapO g' (√n / 5)) (μ := colLaw n)
  rw [hFi] at hmk
  have h4 : N * (lapO g' (√n / 5) * (1 / 2)) ≤ N * ex (frobSq g' / 2) := by
    rw [← mul_assoc]; exact (mul_le_mul_right hhalf _).trans hmk
  have h5 := (ENNReal.mul_le_mul_iff_right hN0 hN1).1 h4
  have h6 : lapO g' (√n / 5) ≤ 2 * ex (frobSq g' / 2) := by
    calc _ = 2 * (lapO g' (√n / 5) * (1 / 2)) := by
          rw [mul_comm (lapO _ _), ← mul_assoc, ENNReal.mul_div_cancel (by simp) (by simp), one_mul]
      _ ≤ _ := by gcongr
  refine h6.trans (mul_le_mul_right (ex_mono ?_) _)
  rw [h2]
  have := frobSq_nonneg g
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hn0]
  nlinarith [mul_nonneg this hn0.le]

end B301

#print axioms B301.orth_subgaussian
