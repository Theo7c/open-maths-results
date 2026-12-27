/-
The Nash bound (3c) of `../uniform-in-s-theorem-v2-20261226.md`, in the form with an additive
`K` used in sections 1 to 4 of `../uniform-power-rate-20261227.md`:
`‖A^m‖_F² ≤ C (K + d/√m)`, for the product of projections `A` and for the symmetric `A₀`.
The eigenvalue lower bound (E2) and the norm bound (E1) are HYPOTHESES here.
-/
import Mathlib
import EnergyLemma

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### The scalar recursion -/

/-- The discrete Nash argument. -/
theorem nash_scalar {N : ℕ → ℝ} {K D c : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    (hanti : ∀ m, N (m + 1) ≤ N m)
    (h : ∀ m, ∀ t : ℝ, 0 < t → N m ≤ K + D / t + t ^ 2 * (c * (N m - N (m + 1)))) (m : ℕ) :
    4 * K < N m → m * N m ^ 2 ≤ 16 * c * D ^ 2 := by
  -- one step: `N³ ≤ 32 c D² (N - N')` above the level `4K`
  have step : ∀ m, 4 * K < N m → N m ^ 3 ≤ 2 * (16 * c * D ^ 2) * (N m - N (m + 1)) := by
    intro m hm
    have hN : 0 < N m := by linarith
    have h1 := h m (4 * D / N m) (by positivity)
    have e1 : D / (4 * D / N m) = N m / 4 := by field_simp
    have e2 : (4 * D / N m) ^ 2 * (c * (N m - N (m + 1)))
        = 16 * c * D ^ 2 * (N m - N (m + 1)) / N m ^ 2 := by field_simp; ring
    rw [e1, e2] at h1
    have h2 : N m / 2 ≤ 16 * c * D ^ 2 * (N m - N (m + 1)) / N m ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  induction m with
  | zero =>
    intro hm
    have hs := step 0 hm
    have hN : 0 < N 0 := by linarith
    have hd := hanti 0
    have : 0 < 2 * (16 * c * D ^ 2) * (N 0 - N 1) := lt_of_lt_of_le (by positivity) hs
    have := pos_of_mul_pos_left this (by linarith)
    simp only [Nat.cast_zero, zero_mul]
    linarith
  | succ m ih =>
    intro hm
    have hd := hanti m
    have hm' : 4 * K < N m := hm.trans_le hd
    have hQ := ih hm'
    have hs := step m hm'
    set Q := 16 * c * D ^ 2
    set a := N m
    set b := N (m + 1)
    have hb : 0 < b := by linarith
    have ha : 0 < a := by linarith
    push_cast
    have h1 : a ^ 3 * (a + b) ≤ 2 * Q * (a - b) * (a + b) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    have h2 : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 3 * (a + b) := by
      have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hd 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a),
        mul_pos (pow_pos ha 3) hb, mul_le_mul_of_nonneg_left hd (sq_nonneg a),
        sq_nonneg (a ^ 2)]
    have h3 : (m * b ^ 2) * a ^ 2 ≤ Q * b ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hQ (sq_nonneg b)]
    have h4 : ((m + 1) * b ^ 2) * a ^ 2 ≤ Q * a ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h4 (by positivity)

/-- `nash_scalar` solved for `N m`. -/
theorem nash_scalar' {N : ℕ → ℝ} {K D M : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hM : 0 ≤ M)
    (hanti : ∀ m, N (m + 1) ≤ N m)
    (h : ∀ m, ∀ t : ℝ, 0 < t → N m ≤ K + D / t + t ^ 2 * (M ^ 2 / 2 * (N m - N (m + 1))))
    {m : ℕ} (hm : 1 ≤ m) : N m ≤ max (4 * K) (2 * √2 * M * D / √m) := by
  rcases le_or_gt (N m) (4 * K) with h0 | h0
  · exact h0.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have h1 := nash_scalar hK hD hanti h m h0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm0.le,
    le_div_iff₀ hm0]
  linarith

section Matrices

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Squared Frobenius norm `‖M‖_F²`. -/
def frobSq (M : Mat) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma frobSq_nonneg (M : Mat) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_transpose (M : Mat) : frobSq Mᵀ = frobSq M := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

lemma frobSq_eq_trace (M : Mat) : frobSq M = (Mᵀ * M).trace := by
  rw [← frobSq_transpose]
  simp only [frobSq, trace, diag, mul_apply, transpose_apply, sq]

/-- Frobenius norm by columns. -/
lemma frobSq_mul_col (Y M : Mat) :
    frobSq (Y * M) = ∑ k, (Y *ᵥ fun i => M i k) ⬝ᵥ (Y *ᵥ fun i => M i k) := by
  rw [← frobSq_transpose]
  simp only [frobSq, transpose_apply, mul_apply, dotProduct, mulVec, sq]

lemma frobSq_col (M : Mat) : frobSq M = ∑ k, (fun i => M i k) ⬝ᵥ (fun i => M i k) := by
  simpa using frobSq_mul_col 1 M

lemma dot_eq_norm (x : Fin d → ℝ) : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

lemma dot_mulVec_le (M : Mat) (x : Fin d → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ ^ 2 * (x ⬝ᵥ x) := by
  rw [dot_eq_norm, dot_eq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec M (WithLp.toLp 2 x)) 2

lemma norm_le_one_of_dot {M : Mat} (h : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ x) : ‖M‖ ≤ 1 := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have := h x.ofLp
  rw [dot_eq_norm, dot_eq_norm] at this
  rw [one_mul]
  exact le_of_sq_le_sq this (norm_nonneg _)

lemma norm_mul_le_one {P Q : Mat} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) : ‖P * Q‖ ≤ 1 := by
  have := mul_le_mul hP hQ (norm_nonneg _) zero_le_one
  linarith [norm_mul_le P Q]

lemma frobSq_mul_le (Y M : Mat) : frobSq (Y * M) ≤ ‖Y‖ ^ 2 * frobSq M := by
  rw [frobSq_mul_col, frobSq_col, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => dot_mulVec_le _ _

/-! ### Spectral cut: `‖M‖_F² ≤ #{λ ≤ 1/h} + h ‖Bᵀ M‖_F²` -/

lemma isHermitian_gram (B : Mat) : (gram B).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, gram, transpose_mul, transpose_transpose]

/-- `g_{k+1}`: the eigenvalues of `W = BᵀB` in increasing order, so `gEig B 0` is the
smallest. -/
noncomputable def gEig (B : Mat) (k : Fin d) : ℝ :=
  (isHermitian_gram B).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm k.rev)

lemma gEig_mono (B : Mat) : Monotone (gEig B) := fun i j hij =>
  (isHermitian_gram B).eigenvalues₀_antitone (by simpa [Fin.le_def] using by omega)

/-- `gEig B` lists the eigenvalues of `W`, with multiplicity. -/
lemma gEig_charpoly (B : Mat) :
    (gram B).charpoly.roots = Multiset.map (gEig B) Finset.univ.val := by
  rw [(isHermitian_gram B).roots_charpoly_eq_eigenvalues₀]
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) := Fin.revPerm.trans (finCongr (Fintype.card_fin d).symm)
  have : gEig B = (RCLike.ofReal ∘ (isHermitian_gram B).eigenvalues₀) ∘ e := by
    ext k; simp [gEig, e]
  have h : Multiset.map e Finset.univ.val = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [this, ← Multiset.map_map (RCLike.ofReal ∘ (isHermitian_gram B).eigenvalues₀) e, h]

/-- `W = BᵀB` and `BBᵀ` have the same eigenvalues. -/
lemma gEig_transpose (B : Mat) : gEig Bᵀ = gEig B := by
  have h : (gram Bᵀ).charpoly = (gram B).charpoly := by
    rw [gram, gram, transpose_transpose, charpoly_mul_comm]
  have h1 := (isHermitian_gram Bᵀ).sort_roots_charpoly_eq_eigenvalues₀
  rw [h, (isHermitian_gram B).sort_roots_charpoly_eq_eigenvalues₀] at h1
  ext k
  exact (congrFun (List.ofFn_injective h1) _).symm

lemma card_eigenvalues_le (B : Mat) (r : ℝ) :
    (Finset.univ.filter fun i => (isHermitian_gram B).eigenvalues i ≤ r).card
      = (Finset.univ.filter fun k => gEig B k ≤ r).card := by
  have h : Multiset.map (isHermitian_gram B).eigenvalues Finset.univ.val
      = Multiset.map (gEig B) Finset.univ.val := by
    rw [← gEig_charpoly, (isHermitian_gram B).roots_charpoly_eq_eigenvalues]
    rfl
  have h2 := congrArg (Multiset.countP (· ≤ r)) h
  rw [Multiset.countP_map, Multiset.countP_map] at h2
  exact h2

/-- Contractions have most of their Frobenius norm where `BBᵀ` is large, up to a count. -/
lemma spectral_cut (B M : Mat) (hM : ‖M‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    frobSq M ≤ (Finset.univ.filter fun k => gEig B k ≤ 1 / t ^ 2).card
      + t ^ 2 * frobSq (Bᵀ * M) := by
  have hG := isHermitian_gram Bᵀ
  set U : Mat := (hG.eigenvectorUnitary : Mat) with hU
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUn : ‖Uᵀ‖ ≤ 1 := by
    refine norm_le_one_of_dot fun x => le_of_eq ?_
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hUU, one_mulVec]
  have hspec : B * Bᵀ = U * diagonal hG.eigenvalues * Uᵀ := by
    have := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [hU]
    simpa [gram, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using this
  set P : Mat := Uᵀ * M with hP
  have hP1 : ‖P‖ ≤ 1 := norm_mul_le_one hUn hM
  have e1 : frobSq M = ∑ j, ∑ k, P j k ^ 2 := by
    change _ = frobSq P
    rw [frobSq_eq_trace, frobSq_eq_trace, hP, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]
  have e2 : frobSq (Bᵀ * M) = ∑ j, hG.eigenvalues j * ∑ k, P j k ^ 2 := by
    have : (Bᵀ * M)ᵀ * (Bᵀ * M) = Pᵀ * (diagonal hG.eigenvalues * P) := by
      rw [transpose_mul, transpose_transpose, hP, transpose_mul, transpose_transpose]
      calc Mᵀ * B * (Bᵀ * M) = Mᵀ * (B * Bᵀ) * M := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hspec]; simp only [Matrix.mul_assoc]
    rw [frobSq_eq_trace, this, trace_mul_comm, trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, Matrix.mul_assoc, diagonal_mul, mul_apply]
    simp only [transpose_apply, sq]
  have hrow : ∀ j, ∑ k, P j k ^ 2 ≤ 1 := by
    intro j
    have h := dot_mulVec_le Pᵀ (Pi.single j 1)
    have hn : ‖Pᵀ‖ ≤ 1 := by
      rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [mulVec_single_one] at h
    have h1 : (Pi.single j (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
    rw [h1, mul_one] at h
    have h2 : (Pᵀ.col j) ⬝ᵥ (Pᵀ.col j) = ∑ k, P j k ^ 2 := by
      simp [dotProduct, sq, col]
    rw [← h2]
    exact h.trans (pow_le_one₀ (norm_nonneg _) hn)
  have hpos : ∀ j, 0 ≤ hG.eigenvalues j := by
    have : (gram Bᵀ).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self Bᵀ
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    exact this.eigenvalues_nonneg
  rw [← gEig_transpose, ← card_eigenvalues_le, e1, e2, Finset.card_filter, Nat.cast_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hr : 0 ≤ ∑ k, P j k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  split_ifs with hj
  · have : 0 ≤ t ^ 2 * (hG.eigenvalues j * ∑ k, P j k ^ 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (hpos j) hr)
    push_cast
    linarith [hrow j]
  · have h1 : 1 ≤ t ^ 2 * hG.eigenvalues j := by
      rw [not_le, div_lt_iff₀ (by positivity)] at hj
      linarith
    push_cast
    nlinarith

/-! ### Coercivity, estimate (3b), for `A = I - 2 B L⁻¹ Bᵀ` -/

/-- Common form of the paper's `A` (`L = W + Δ + S`) and `A₀` (`L = W + I`). -/
noncomputable def cay (B L : Mat) : Mat := 1 - (2 : ℝ) • (B * L⁻¹ * Bᵀ)

/-- (3b): `‖Bᵀx‖² ≤ (‖L‖²/2) (‖x‖² - ‖Ax‖²)`. -/
lemma coercive (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) (x : Fin d → ℝ) :
    (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x)
      ≤ ‖L‖ ^ 2 / 2 * (x ⬝ᵥ x - (cay B L *ᵥ x) ⬝ᵥ (cay B L *ᵥ x)) := by
  set p := L⁻¹ *ᵥ (Bᵀ *ᵥ x) with hp
  have hLp : L *ᵥ p = Bᵀ *ᵥ x := by rw [hp, mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]
  have hA : cay B L *ᵥ x = x - (2 : ℝ) • (B *ᵥ p) := by
    rw [cay, sub_mulVec, one_mulVec, smul_mulVec, hp, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  have h1 : x ⬝ᵥ (B *ᵥ p) = p ⬝ᵥ L *ᵥ p := by
    rw [hLp, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h2 : (B *ᵥ p) ⬝ᵥ (B *ᵥ p) = p ⬝ᵥ gram B *ᵥ p := by
    rw [gram, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose]
  have hdrop : x ⬝ᵥ x - (cay B L *ᵥ x) ⬝ᵥ (cay B L *ᵥ x) = 4 * (p ⬝ᵥ (L - gram B) *ᵥ p) := by
    rw [hA, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, dotProduct_comm (B *ᵥ p) x, h1, h2, sub_mulVec,
      dotProduct_sub]
    simp only [smul_eq_mul]
    ring
  rw [hdrop, ← hLp]
  have h3 := dot_mulVec_le L p
  nlinarith [mul_le_mul_of_nonneg_left (hform p) (sq_nonneg ‖L‖)]

lemma cay_contraction (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p) : ‖cay B L‖ ≤ 1 := by
  refine norm_le_one_of_dot fun x => ?_
  have h := coercive B L hL hform x
  have h0 : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_contra hc
  rw [not_le] at hc
  have hneg : ‖L‖ ^ 2 / 2 * (x ⬝ᵥ x - (cay B L *ᵥ x) ⬝ᵥ (cay B L *ᵥ x)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hB : Bᵀ *ᵥ x = 0 := dotProduct_self_eq_zero.1 (le_antisymm (h.trans hneg) h0)
  have : cay B L *ᵥ x = x := by
    rw [cay, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, hB, mulVec_zero, smul_zero,
      sub_zero]
  rw [this] at hc
  exact lt_irrefl _ hc

/-! ### The Nash bound -/

lemma frobSq_pow_antitone {A : Mat} (hA : ‖A‖ ≤ 1) : Antitone fun m => frobSq (A ^ m) := by
  refine antitone_nat_of_succ_le fun m => ?_
  rw [pow_succ']
  refine (frobSq_mul_le _ _).trans (mul_le_of_le_one_left (frobSq_nonneg _) ?_)
  exact pow_le_one₀ (norm_nonneg _) hA

lemma norm_pow_le_one' {A : Mat} (hA : ‖A‖ ≤ 1) (m : ℕ) : ‖A ^ m‖ ≤ 1 := by
  induction m with
  | zero => exact norm_le_one_of_dot fun x => by simp
  | succ m ih =>
    rw [pow_succ]
    exact norm_mul_le_one ih hA

/-- (E2) gives the count `rank Π_h ≤ K + d/√(c₁h)`, with `h = t²`. -/
lemma count_le (B : Mat) {K c₁ : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 → c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig B k)
    {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun k => gEig B k ≤ 1 / t ^ 2).card : ℝ) ≤ K + d / √c₁ / t := by
  have hs : 0 < √c₁ := Real.sqrt_pos.2 hc₁
  have hR : 0 ≤ K + d / √c₁ / t := by positivity
  have key : ∀ k : Fin d, gEig B k ≤ 1 / t ^ 2 → (k : ℕ) < ⌊K + d / √c₁ / t⌋₊ := by
    intro k hk
    have hd : (0 : ℝ) < d := by exact_mod_cast k.pos
    rw [← Nat.succ_le_iff, Nat.le_floor_iff hR]
    push_cast
    rcases le_or_gt K ((k : ℝ) + 1) with h | h
    · have h1 := (hE2 k h).trans hk
      have h2 : (k : ℝ) + 1 ≤ d / √c₁ / t := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [div_pow, div_pow, Real.sq_sqrt hc₁.le, div_div, le_div_iff₀ (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
        linarith
      linarith
    · have : 0 ≤ d / √c₁ / t := by positivity
      linarith
  have hcard : (Finset.univ.filter fun k => gEig B k ≤ 1 / t ^ 2).card
      ≤ ⌊K + d / √c₁ / t⌋₊ := by
    calc _ = ((Finset.univ.filter fun k => gEig B k ≤ 1 / t ^ 2).map Fin.valEmbedding).card :=
          (Finset.card_map _).symm
      _ ≤ (Finset.range ⌊K + d / √c₁ / t⌋₊).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          exact Finset.mem_range.2 (key k hk)
      _ = _ := Finset.card_range _
  exact (Nat.cast_le.2 hcard).trans (Nat.floor_le hR)

/-- Nash bound for the general form `A = I - 2 B L⁻¹ Bᵀ`. -/
theorem nash_cay (B L : Mat) (hL : IsUnit L.det)
    (hform : ∀ p : Fin d → ℝ, (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (L - gram B) *ᵥ p)
    {K c₁ M : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁) (hLM : ‖L‖ ≤ M)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 → c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig B k)
    {m : ℕ} (hm : 1 ≤ m) :
    frobSq (cay B L ^ m) ≤ max (4 * K) (2 * √2 * M * (d / √c₁) / √m) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact le_max_of_le_left (by simpa [frobSq] using hK)
  have hA := cay_contraction B L hL hform
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine nash_scalar' (N := fun m => frobSq (cay B L ^ m)) hK
    (div_pos hd' (Real.sqrt_pos.2 hc₁)) ((norm_nonneg L).trans hLM)
    (fun m => frobSq_pow_antitone hA (Nat.le_succ m)) (fun m t ht => ?_) hm
  have h1 := spectral_cut B (cay B L ^ m) (norm_pow_le_one' hA m) ht
  have h2 := count_le B hK hc₁ hE2 ht
  have h3 : frobSq (Bᵀ * cay B L ^ m)
      ≤ ‖L‖ ^ 2 / 2 * (frobSq (cay B L ^ m) - frobSq (cay B L ^ (m + 1))) := by
    rw [pow_succ' (cay B L) m, frobSq_mul_col, frobSq_mul_col, frobSq_col, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => coercive B L hL hform _
  have h4 : ‖L‖ ^ 2 / 2 * (frobSq (cay B L ^ m) - frobSq (cay B L ^ (m + 1)))
      ≤ M ^ 2 / 2 * (frobSq (cay B L ^ m) - frobSq (cay B L ^ (m + 1))) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (frobSq_pow_antitone hA (Nat.le_succ m)))
    have := pow_le_pow_left₀ (norm_nonneg L) hLM 2
    linarith
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg t)
  linarith

/-! ### The paper's matrices -/

lemma amat_eq_cay (B : Mat) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) :
    amat B = cay B (middle B) := by
  have hl : IsUnit (ell B).det := isUnit_det_ell B fun i => by linarith [hΔ i]
  have h2 : ((2 : ℝ) • ell B)⁻¹ = (2 : ℝ)⁻¹ • (ell B)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_nonsing_inv _ hl]
    norm_num
  rw [amat, cay, middle_eq, h2, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

lemma isUnit_det_middle (B : Mat) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) : IsUnit (middle B).det := by
  rw [middle_eq, det_smul]
  exact ((isUnit_iff_ne_zero.2 two_ne_zero).pow _).mul
    (isUnit_det_ell _ fun i => by linarith [hΔ i])

lemma middle_form (B : Mat) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) (p : Fin d → ℝ) :
    (p ⬝ᵥ p) / 2 ≤ p ⬝ᵥ (middle B - gram B) *ᵥ p := by
  have : middle B - gram B = delta B + skew B := by rw [middle]; abel
  rw [this]
  exact half_le_form _ hΔ p

lemma projProduct_eq_cay (X : Mat) {c : ℝ} (hc : c ≠ 0)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) :
    projProduct X = cay (c • X) (middle (c • X)) := by
  have hcol : ∀ i, 0 < ∑ a, X a i ^ 2 := by
    intro i
    have h := hΔ i
    have e : gram (c • X) i i = c ^ 2 * ∑ a, X a i ^ 2 := by
      simp only [gram, mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e] at h
    exact pos_of_mul_pos_right (by linarith) (sq_nonneg c)
  rw [projProduct_eq_amat X hc hcol, amat_eq_cay _ hΔ]

/-- **Modified Nash bound for the product of projections** (U (3c), and
`‖A^m‖_F² ≤ C (K + d/√m)` in section 1 of the power rate paper). `W = (cX)ᵀ(cX)`;
`hΔ`, `hE1` are what (E1) provides and `hE2` is `g_j ≥ c₁ j²/d²` for `j ≥ K`. -/
theorem projProduct_nash (X : Mat) {c : ℝ} (hc : c ≠ 0)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i)
    {K c₁ M : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁) (hE1 : ‖middle (c • X)‖ ≤ M)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
      c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig (c • X) k)
    {m : ℕ} (hm : 1 ≤ m) :
    frobSq (projProduct X ^ m) ≤ max (4 * K) (2 * √2 * M * (d / √c₁) / √m) := by
  rw [projProduct_eq_cay X hc hΔ]
  exact nash_cay _ _ (isUnit_det_middle _ hΔ) (middle_form _ hΔ) hK hc₁ hE1 hE2 hm

/-- The symmetric comparison matrix `A₀ = (H₀ - 1)(H₀ + 1)⁻¹`, `H₀ = W⁻¹`, written without
inverting `W`: `A₀ = (1 - W)(1 + W)⁻¹`. -/
noncomputable def symA (B : Mat) : Mat := (1 - gram B) * (1 + gram B)⁻¹

lemma isUnit_det_one_add_gram (B : Mat) : IsUnit (1 + gram B).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h : v ⬝ᵥ (1 + gram B) *ᵥ v = v ⬝ᵥ v + (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [add_mulVec, one_mulVec, dotProduct_add, gram, ← mulVec_mulVec, dotProduct_mulVec v Bᵀ,
      vecMul_transpose]
  rw [hMv, dotProduct_zero] at h
  have h1 : 0 ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact hv (dotProduct_self_eq_zero.1 (by linarith))

lemma symA_eq (B : Mat) (hB : IsUnit B.det) :
    symA B = ((gram B)⁻¹ - 1) * ((gram B)⁻¹ + 1)⁻¹ := by
  have hW : IsUnit (gram B).det := by
    rw [gram, det_mul, det_transpose]; exact hB.mul hB
  have h1 := isUnit_det_one_add_gram B
  have e : (gram B)⁻¹ + 1 = (1 + gram B) * (gram B)⁻¹ := by
    rw [Matrix.add_mul, Matrix.one_mul, mul_nonsing_inv _ hW]
  have e' : (gram B)⁻¹ - 1 = (1 - gram B) * (gram B)⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, mul_nonsing_inv _ hW]
  rw [e, e', Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hW, symA, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hW]

lemma symA_eq_cay (B : Mat) : symA B = cay Bᵀ (1 + gram Bᵀ) := by
  have h1 := isUnit_det_one_add_gram B
  have h2 := isUnit_det_one_add_gram Bᵀ
  have hcomm : Bᵀ * (1 + gram Bᵀ) = (1 + gram B) * Bᵀ := by
    simp only [gram, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have h3 : Bᵀ * (1 + gram Bᵀ)⁻¹ = (1 + gram B)⁻¹ * Bᵀ := by
    calc Bᵀ * (1 + gram Bᵀ)⁻¹
        = (1 + gram B)⁻¹ * ((1 + gram B) * Bᵀ) * (1 + gram Bᵀ)⁻¹ := by
          rw [nonsing_inv_mul_cancel_left _ _ h1]
      _ = _ := by rw [← hcomm, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h2]
  have h4 : cay Bᵀ (1 + gram Bᵀ) = (1 + gram B)⁻¹ * (1 - gram B) := by
    have e : (1 - gram B) = (1 + gram B) - (2 : ℝ) • gram B := by rw [two_smul]; abel
    rw [e, Matrix.mul_sub, nonsing_inv_mul _ h1, cay, h3, transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_smul]
    rfl
  have h5 : (1 + gram B) * (1 - gram B) = (1 - gram B) * (1 + gram B) := by noncomm_ring
  rw [h4, symA]
  calc (1 - gram B) * (1 + gram B)⁻¹
      = (1 + gram B)⁻¹ * ((1 + gram B) * (1 - gram B)) * (1 + gram B)⁻¹ := by
        rw [nonsing_inv_mul_cancel_left _ _ h1]
    _ = _ := by rw [h5, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h1]

lemma norm_one_add_gram_transpose (B : Mat) : ‖1 + gram Bᵀ‖ ≤ 1 + ‖gram B‖ := by
  have h1 : ‖(1 : Mat)‖ ≤ 1 := by simpa using norm_pow_le_one' (A := (0 : Mat)) (by simp) 0
  have h2 : ‖gram Bᵀ‖ = ‖gram B‖ := by
    have e1 : gram B = Bᴴ * B := by rw [gram, conjTranspose_eq_transpose_of_trivial]
    have e2 : gram Bᵀ = Bᵀᴴ * Bᵀ := by rw [gram, conjTranspose_eq_transpose_of_trivial]
    have e3 : ‖Bᵀ‖ = ‖B‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [e1, e2, l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose_mul_self, e3]
  exact (norm_add_le _ _).trans (by linarith)

/-- **The same bound for `A₀`** ("the same holds for `A₀`"). -/
theorem symA_nash (B : Mat) {K c₁ M : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁)
    (hE1 : 1 + ‖gram B‖ ≤ M)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 → c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig B k)
    {m : ℕ} (hm : 1 ≤ m) :
    frobSq (symA B ^ m) ≤ max (4 * K) (2 * √2 * M * (d / √c₁) / √m) := by
  rw [symA_eq_cay]
  refine nash_cay _ _ (isUnit_det_one_add_gram _) (fun p => ?_) hK hc₁
    ((norm_one_add_gram_transpose B).trans hE1) (by rwa [gEig_transpose]) hm
  have h0 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [add_sub_cancel_right, one_mulVec]
  linarith

/-! ### Trace norm of powers, in dual form -/

/-- Cauchy–Schwarz for the trace pairing. -/
lemma trace_mul_sq_le (P Q : Mat) : (P * Q).trace ^ 2 ≤ frobSq P * frobSq Q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun x => P x.1 x.2) (fun x => Q x.2 x.1)
  simp only [Fintype.sum_prod_type] at h
  rw [← frobSq_transpose Q]
  exact h

/-- For a contraction `A`, `|tr(A^m Y)| ≤ ‖A^⌊m/2⌋‖_F² ‖Y‖` for every `Y`. By duality this is
`‖A^m‖₁ ≤ ‖A^⌊m/2⌋‖_F²`; the trace norm itself is not defined here. -/
theorem trace_pow_mul_le {A : Mat} (hA : ‖A‖ ≤ 1) (m : ℕ) (Y : Mat) :
    |(A ^ m * Y).trace| ≤ frobSq (A ^ (m / 2)) * ‖Y‖ := by
  set p := m / 2 with hp
  have hm : m = p + (m - p) := by omega
  have e : (A ^ m * Y).trace = (A ^ (m - p) * (Y * A ^ p)).trace := by
    conv_lhs => rw [hm, pow_add, Matrix.mul_assoc, trace_mul_comm]
    rw [Matrix.mul_assoc]
  have h1 := trace_mul_sq_le (A ^ (m - p)) (Y * A ^ p)
  have h2 : frobSq (A ^ (m - p)) ≤ frobSq (A ^ p) := frobSq_pow_antitone hA (by omega)
  have h3 := frobSq_mul_le Y (A ^ p)
  have h0 := frobSq_nonneg (A ^ p)
  rw [e]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg h0 (norm_nonneg _))
  calc _ ≤ _ := h1
    _ ≤ frobSq (A ^ p) * (‖Y‖ ^ 2 * frobSq (A ^ p)) :=
      mul_le_mul h2 h3 (frobSq_nonneg _) h0
    _ = _ := by ring

/-- **Trace-norm Nash bound for the product of projections**, in dual form, `m ≥ 2`. -/
theorem projProduct_trace_nash (X : Mat) {c : ℝ} (hc : c ≠ 0)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i)
    {K c₁ M : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁) (hE1 : ‖middle (c • X)‖ ≤ M)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
      c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig (c • X) k)
    {m : ℕ} (hm : 2 ≤ m) (Y : Mat) :
    |(projProduct X ^ m * Y).trace|
      ≤ max (4 * K) (2 * √2 * M * (d / √c₁) / √(m / 2 : ℕ)) * ‖Y‖ := by
  have hA : ‖projProduct X‖ ≤ 1 := by
    rw [projProduct_eq_cay X hc hΔ]
    exact cay_contraction _ _ (isUnit_det_middle _ hΔ) (middle_form _ hΔ)
  exact (trace_pow_mul_le hA m Y).trans (mul_le_mul_of_nonneg_right
    (projProduct_nash X hc hΔ hK hc₁ hE1 hE2 (by omega)) (norm_nonneg _))

/-- **(3c) in the paper's own terms.** (E1): `‖W‖ ≤ 5`, `‖T‖ ≤ C₀` with `T = Δ - 1 + S`,
`Δ ≥ 1/2`. (E2): `g_j ≥ c₁ j²/d²` for `j ≥ K` (take `K = 0` for U, `K = ⌈C log d⌉` for the
power rate paper). One explicit constant serves `A` and `A₀`. -/
theorem paper_nash (X : Mat) {c : ℝ} (hc : c ≠ 0) {K c₁ C₀ : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) (hW : ‖gram (c • X)‖ ≤ 5)
    (hT : ‖delta (c • X) - 1 + skew (c • X)‖ ≤ C₀)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
      c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig (c • X) k)
    {m : ℕ} (hm : 1 ≤ m) :
    frobSq (projProduct X ^ m) ≤ 4 * K + 2 * √2 * (6 + C₀) / √c₁ * (d / √m) ∧
      frobSq (symA (c • X) ^ m) ≤ 4 * K + 2 * √2 * (6 + C₀) / √c₁ * (d / √m) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans hT
  have hb : max (4 * K) (2 * √2 * (6 + C₀) * (d / √c₁) / √m)
      ≤ 4 * K + 2 * √2 * (6 + C₀) / √c₁ * (d / √m) := by
    have e : 2 * √2 * (6 + C₀) * (d / √c₁) / √m = 2 * √2 * (6 + C₀) / √c₁ * (d / √m) := by ring
    have h0 : 0 ≤ 2 * √2 * (6 + C₀) / √c₁ * (d / √m) := by positivity
    rw [e]
    exact max_le (by linarith) (by linarith)
  exact ⟨(projProduct_nash X hc hΔ hK hc₁
      ((norm_middle_le _).trans (by linarith)) hE2 hm).trans hb,
    (symA_nash _ hK hc₁ (by linarith) hE2 hm).trans hb⟩

/-- All hypotheses of `paper_nash` hold together for `X = I`, `c = 1`: `W = I`, `T = 0`, and
`g_j = 1 ≥ j²/d²`, so `K = 0`, `c₁ = 1`, `C₀ = 0`. -/
theorem hypotheses_consistent :
    (∀ i, 1 / 2 ≤ gram ((1 : ℝ) • (1 : Mat)) i i) ∧ ‖gram ((1 : ℝ) • (1 : Mat))‖ ≤ 5 ∧
      ‖delta ((1 : ℝ) • (1 : Mat)) - 1 + skew ((1 : ℝ) • (1 : Mat))‖ ≤ 0 ∧
      ∀ k : Fin d, (0 : ℝ) ≤ (k : ℝ) + 1 →
        1 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 : ℝ) • (1 : Mat)) k := by
  have hg : gram ((1 : ℝ) • (1 : Mat)) = 1 := by simp [gram]
  have h1 : ‖(1 : Mat)‖ ≤ 1 := by simpa using norm_pow_le_one' (A := (0 : Mat)) (by simp) 0
  have hT : delta ((1 : ℝ) • (1 : Mat)) - 1 + skew ((1 : ℝ) • (1 : Mat)) = 0 := by
    have he : ell ((1 : ℝ) • (1 : Mat)) = 1 := by
      ext i j
      rw [ell, of_apply, hg]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [one_apply_ne h]
    rw [delta, skew, he, hg, transpose_one, sub_self, add_zero, sub_eq_zero]
    simp
  refine ⟨fun i => by rw [hg, one_apply_eq]; norm_num, by rw [hg]; linarith,
    by rw [hT, norm_zero], fun k _ => ?_⟩
  have hk : gEig ((1 : ℝ) • (1 : Mat)) k = 1 := by
    have hmem : gEig ((1 : ℝ) • (1 : Mat)) k ∈ (gram ((1 : ℝ) • (1 : Mat))).charpoly.roots := by
      rw [gEig_charpoly]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)
    rw [hg, charpoly_one, Polynomial.mem_roots'] at hmem
    have := hmem.2
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] at this
    exact sub_eq_zero.1 (by_contra fun hne => pow_ne_zero _ hne this)
  have hd : (0 : ℝ) < d := by exact_mod_cast k.pos
  have hkd : (k : ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
  rw [hk, one_mul, div_le_one (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hkd 2

end Matrices

end B301

#print axioms B301.nash_scalar
#print axioms B301.coercive
#print axioms B301.spectral_cut
#print axioms B301.gEig_charpoly
#print axioms B301.projProduct_nash
#print axioms B301.symA_eq
#print axioms B301.symA_nash
#print axioms B301.trace_pow_mul_le
#print axioms B301.paper_nash
#print axioms B301.projProduct_trace_nash
#print axioms B301.hypotheses_consistent
