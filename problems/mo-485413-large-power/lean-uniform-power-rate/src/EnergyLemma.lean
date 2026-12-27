/-
B3-01: the finite energy lemma (uniform-power-rate-20261227.md, section 2).

Deterministic statements only: the abstract lemma, and both estimates of section 2 for the
paper's matrices.  This is NOT the uniform power rate theorem: no probability and no
trace/Frobenius estimates.
-/
import Mathlib

set_option autoImplicit false

namespace B301

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Energy lost by `x` in one application of `T`. -/
def drop (T : E →L[𝕜] E) (x : E) : ℝ := ‖x‖ ^ 2 - ‖T x‖ ^ 2

omit [CompleteSpace E] in
lemma drop_nonneg {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) (x : E) : 0 ≤ drop T x := by
  have h : ‖T x‖ ≤ ‖x‖ := by simpa using T.le_of_opNorm_le hT x
  exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)

omit [CompleteSpace E] in
/-- The energy drops along an orbit telescope. -/
lemma sum_drop_le (T : E →L[𝕜] E) (x : E) (n : ℕ) :
    ∑ i ∈ Finset.range n, drop T ((T ^ i) x) ≤ ‖x‖ ^ 2 := by
  have h : ∀ i, drop T ((T ^ i) x) = ‖(T ^ i) x‖ ^ 2 - ‖(T ^ (i + 1)) x‖ ^ 2 := by
    intro i
    simp only [drop, pow_succ' T i, mul_apply_eq_comp]
  simp only [h]
  rw [Finset.sum_range_sub' (fun i => ‖(T ^ i) x‖ ^ 2)]
  simp

/-- **Finite energy lemma.**  If `A` is a contraction and the form of `1 - A` is bounded by
`M` times the square roots of the one-step energy drops of `A` and of `A†`, then
`(m + 1) ‖A ^ m (1 - A)‖ ≤ M` for every `m`. -/
theorem energy_lemma (A : E →L[𝕜] E) (hA : ‖A‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y : E,
      ‖⟪y, (1 - A) x⟫_𝕜‖ ^ 2 ≤ M ^ 2 * drop A x * drop (adjoint A) y)
    (m : ℕ) : ((m : ℝ) + 1) * ‖A ^ m * (1 - A)‖ ≤ M := by
  have hA' : ‖adjoint A‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- bound for the sesquilinear form
  have key : ∀ x y : E,
      ((m : ℝ) + 1) * ‖⟪y, (A ^ m * (1 - A)) x⟫_𝕜‖ ≤ M * ‖x‖ * ‖y‖ := by
    intro x y
    let a : ℕ → ℝ := fun i => drop A ((A ^ i) x)
    let b : ℕ → ℝ := fun i => drop (adjoint A) ((adjoint A ^ i) y)
    have ha : ∀ i, 0 ≤ a i := fun i => drop_nonneg hA _
    have hb : ∀ i, 0 ≤ b i := fun i => drop_nonneg hA' _
    have term : ∀ i ∈ Finset.range (m + 1),
        ‖⟪y, (A ^ m * (1 - A)) x⟫_𝕜‖ ≤ M * (√(a i) * √(b (m - i))) := by
      intro i hi
      have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
      have hc : Commute (1 - A) (A ^ i) :=
        ((Commute.one_left A).sub_left (Commute.refl A)).pow_right i
      have hsplit : A ^ m * (1 - A) = A ^ (m - i) * ((1 - A) * A ^ i) := by
        rw [hc.eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel him]
      have hadj : adjoint (A ^ (m - i)) = adjoint A ^ (m - i) := by
        simp only [← star_eq_adjoint, star_pow]
      have hmove : ⟪y, (A ^ m * (1 - A)) x⟫_𝕜
          = ⟪(adjoint A ^ (m - i)) y, (1 - A) ((A ^ i) x)⟫_𝕜 := by
        rw [hsplit, mul_apply_eq_comp, mul_apply_eq_comp, ← hadj, adjoint_inner_left]
      rw [hmove]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have := h ((A ^ i) x) ((adjoint A ^ (m - i)) y)
      rw [mul_pow, mul_pow, Real.sq_sqrt (ha i), Real.sq_sqrt (hb _), ← mul_assoc]
      exact this
    have hsum := Finset.sum_le_sum term
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    rw [Nat.cast_add, Nat.cast_one] at hsum
    refine hsum.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    refine (Real.sum_sqrt_mul_sqrt_le _ (f := a) (g := fun i => b (m - i))
      ha (fun i => hb _)).trans ?_
    have hax : ∑ i ∈ Finset.range (m + 1), a i ≤ ‖x‖ ^ 2 := sum_drop_le A x (m + 1)
    have hby : ∑ i ∈ Finset.range (m + 1), b (m - i) ≤ ‖y‖ ^ 2 := by
      have := Finset.sum_range_reflect b (m + 1)
      simp only [Nat.add_sub_cancel] at this
      rw [this]
      exact sum_drop_le (adjoint A) y (m + 1)
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _)
    · exact (Real.sqrt_le_sqrt hax).trans_eq (Real.sqrt_sq (norm_nonneg _))
    · exact (Real.sqrt_le_sqrt hby).trans_eq (Real.sqrt_sq (norm_nonneg _))
  -- from the form to the operator norm
  have hop : ‖A ^ m * (1 - A)‖ ≤ M / ((m : ℝ) + 1) := by
    refine opNorm_le_bound _ (div_nonneg hM hm.le) fun x => ?_
    set z := (A ^ m * (1 - A)) x with hz
    rcases (norm_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (div_nonneg hM hm.le) (norm_nonneg _)
    · have := key x z
      rw [← hz, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      refine le_of_mul_le_mul_right ?_ hpos
      linarith [this, show ((m : ℝ) + 1) * ‖z‖ ^ 2 = ‖z‖ * ((m : ℝ) + 1) * ‖z‖ by ring]
  rw [le_div_iff₀ hm] at hop
  linarith

/-! ### Instantiation for the Cayley transform `A = 1 - 2 (Z + 1)⁻¹` -/

omit [CompleteSpace E] in
/-- Energy identity: with `x = Z u + u` and `A x = Z u - u`. -/
lemma norm_add_sq_sub_norm_sub_sq (u w : E) :
    ‖w + u‖ ^ 2 - ‖w - u‖ ^ 2 = 4 * RCLike.re ⟪u, w⟫_𝕜 := by
  rw [norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), inner_re_symm (𝕜 := 𝕜) w u]
  ring

/-- **Cayley instantiation.**  `R` is a two-sided inverse of `Z + 1`, `Z + 1 = C† L C`,
`‖L‖ ≤ M`, and the real part of `Z` dominates `C† C / 2`.  Then `A = 1 - 2 R` satisfies
`(m + 1) ‖A ^ m (1 - A)‖ ≤ M` for every `m`.

In the paper: `C = D^{1/2}`, `L = W + Δ + S`, `Z = D + D^{1/2} T D^{1/2}`. -/
theorem cayley_energy_bound (Z R C L : E →L[𝕜] E)
    (hR : (Z + 1) * R = 1) (hR' : R * (Z + 1) = 1)
    (hfac : Z + 1 = adjoint C * L * C) {M : ℝ} (hL : ‖L‖ ≤ M)
    (hre : ∀ u : E, ‖C u‖ ^ 2 ≤ 2 * RCLike.re ⟪u, Z u⟫_𝕜) :
    ‖(1 : E →L[𝕜] E) - 2 • R‖ ≤ 1 ∧
      ∀ m : ℕ, ((m : ℝ) + 1) *
        ‖(1 - 2 • R) ^ m * (1 - (1 - 2 • R))‖ ≤ M := by
  set A : E →L[𝕜] E := 1 - 2 • R with hAdef
  have hM : 0 ≤ M := (norm_nonneg L).trans hL
  -- the energy drop of `A`
  have hx : ∀ x : E, drop A x = 4 * RCLike.re ⟪R x, Z (R x)⟫_𝕜 := by
    intro x
    have h1 : x = Z (R x) + R x := by
      simpa using (DFunLike.congr_fun hR x).symm
    have h2 : A x = Z (R x) - R x := by
      have : A x = x - (R x + R x) := by simp [hAdef, two_nsmul]
      rw [this]
      conv_lhs => arg 1; rw [h1]
      abel
    rw [drop, h2]
    conv_lhs => arg 1; arg 1; arg 1; rw [h1]
    exact norm_add_sq_sub_norm_sub_sq _ _
  -- the energy drop of `A†`
  have hy : ∀ y : E, drop (adjoint A) y
      = 4 * RCLike.re ⟪adjoint R y, Z (adjoint R y)⟫_𝕜 := by
    intro y
    set v := adjoint R y with hv
    have h1 : y = adjoint Z v + v := by
      have h := congrArg star hR'
      rw [star_mul, star_add, star_one] at h
      simpa [star_eq_adjoint] using (DFunLike.congr_fun h y).symm
    have h2 : adjoint A y = adjoint Z v - v := by
      have : adjoint A y = y - (v + v) := by
        simp [hAdef, hv, ← star_eq_adjoint, two_nsmul]
      rw [this]
      conv_lhs => arg 1; rw [h1]
      abel
    rw [drop, h2]
    conv_lhs => arg 1; arg 1; arg 1; rw [h1]
    rw [norm_add_sq_sub_norm_sub_sq (𝕜 := 𝕜), adjoint_inner_right, inner_re_symm (𝕜 := 𝕜)]
  have hCx : ∀ x : E, ‖C (R x)‖ ^ 2 ≤ drop A x / 2 := by
    intro x; rw [hx]; linarith [hre (R x)]
  have hCy : ∀ y : E, ‖C (adjoint R y)‖ ^ 2 ≤ drop (adjoint A) y / 2 := by
    intro y; rw [hy]; linarith [hre (adjoint R y)]
  have hA : ‖A‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have h0 : 0 ≤ drop A x := by linarith [hCx x, sq_nonneg ‖C (R x)‖]
    exact sub_nonneg.1 h0
  refine ⟨hA, fun m => energy_lemma A hA hM (fun x y => ?_) m⟩
  -- the middle form
  have hform : ⟪y, (1 - A) x⟫_𝕜 = 2 * ⟪C (adjoint R y), L (C (R x))⟫_𝕜 := by
    have h1 : (1 - A) x = R x + R x := by simp [hAdef, two_nsmul]
    have h2 : (adjoint C) (L (C (R x))) = x := by
      have := DFunLike.congr_fun (show (adjoint C * L * C) * R = 1 by rw [← hfac, hR]) x
      simpa using this
    have h3 : ⟪y, R x⟫_𝕜 = ⟪C (adjoint R y), L (C (R x))⟫_𝕜 := by
      rw [← adjoint_inner_right C, h2, adjoint_inner_left]
    rw [h1, inner_add_right, h3, two_mul]
  have hbound : ‖⟪y, (1 - A) x⟫_𝕜‖ ≤ 2 * (M * ‖C (R x)‖ * ‖C (adjoint R y)‖) := by
    rw [hform, norm_mul, RCLike.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (L.le_of_opNorm_le hL _) (norm_nonneg _)
  have hdx : 0 ≤ drop A x := drop_nonneg hA x
  calc ‖⟪y, (1 - A) x⟫_𝕜‖ ^ 2
      ≤ (2 * (M * ‖C (R x)‖ * ‖C (adjoint R y)‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = 4 * M ^ 2 * (‖C (R x)‖ ^ 2 * ‖C (adjoint R y)‖ ^ 2) := by ring
    _ ≤ 4 * M ^ 2 * ((drop A x / 2) * (drop (adjoint A) y / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (hCx x) (hCy y) (sq_nonneg _) (by linarith)
    _ = M ^ 2 * drop A x * drop (adjoint A) y := by ring

/-! ### The paper's matrices

`B = X / √d`, `W = Bᵀ B`, `Δ = diag W`, `ℓ` the lower triangle of `W` with its diagonal,
`S = ℓ - ℓᵀ`.  Norms of matrices are the Euclidean operator norm. -/

section PaperMatrices

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `W = Bᵀ B`. -/
def gram (B : Mat) : Mat := Bᵀ * B

/-- Lower triangle of `W`, diagonal included. -/
def ell (B : Mat) : Mat := Matrix.of fun i j => if j ≤ i then gram B i j else 0

/-- `Δ = diag W`. -/
def delta (B : Mat) : Mat := diagonal fun i => gram B i i

/-- `S = ℓ - ℓᵀ`. -/
def skew (B : Mat) : Mat := ell B - (ell B)ᵀ

/-- `L = W + Δ + S`. -/
def middle (B : Mat) : Mat := gram B + delta B + skew B

/-- `A = I - B ℓ⁻¹ Bᵀ`, that is `I - X ℓ⁻¹ Xᵀ / d`. -/
noncomputable def amat (B : Mat) : Mat := 1 - B * (ell B)⁻¹ * Bᵀ

/-- `Z = B⁻ᵀ (Δ + S) B⁻¹`. -/
noncomputable def zmat (B : Mat) : Mat := (B⁻¹)ᵀ * (delta B + skew B) * B⁻¹

lemma gram_symm (B : Mat) (i j : Fin d) : gram B i j = gram B j i := by
  simp only [gram, mul_apply, transpose_apply, mul_comm]

lemma ell_add_transpose (B : Mat) : ell B + (ell B)ᵀ = gram B + delta B := by
  ext i j
  simp only [ell, delta, Matrix.add_apply, transpose_apply, of_apply, diagonal_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h.le, h.not_ge, h.ne, gram_symm B j i]
  · subst h; simp
  · simp [h.le, h.not_ge, h.ne']

/-- `W + Δ + S = 2 ℓ`. -/
lemma middle_eq (B : Mat) : middle B = (2 : ℝ) • ell B := by
  rw [middle, ← ell_add_transpose, skew, two_smul]
  abel

lemma isUnit_det_ell (B : Mat) (h : ∀ i, gram B i i ≠ 0) : IsUnit (ell B).det := by
  have ht : (ell B).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : i < j := hij
    simp [ell, this.not_ge]
  rw [det_of_isLowerTriangular _ ht, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  simpa [ell] using h i

/-- The quadratic form of `Δ + S` is that of `Δ`. -/
lemma dotProduct_delta_skew (B : Mat) (v : Fin d → ℝ) :
    v ⬝ᵥ (delta B + skew B) *ᵥ v = ∑ i, gram B i i * v i ^ 2 := by
  have hS : v ⬝ᵥ skew B *ᵥ v = 0 := by
    have h : v ⬝ᵥ (ell B)ᵀ *ᵥ v = v ⬝ᵥ ell B *ᵥ v := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    rw [skew, sub_mulVec, dotProduct_sub, h, sub_self]
  rw [add_mulVec, dotProduct_add, hS, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [delta, mulVec_diagonal]
  ring

lemma half_le_form (B : Mat) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) (v : Fin d → ℝ) :
    (v ⬝ᵥ v) / 2 ≤ v ⬝ᵥ (delta B + skew B) *ᵥ v := by
  rw [dotProduct_delta_skew, dotProduct, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [hΔ i, sq_nonneg (v i)]

lemma isUnit_det_delta_skew (B : Mat) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) :
    IsUnit (delta B + skew B).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h := half_le_form B hΔ v
  rw [hMv, dotProduct_zero] at h
  refine hv (dotProduct_self_eq_zero.1 (le_antisymm (by linarith) ?_))
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- The three algebraic identities: `Z + 1 = C† L C` with `C = B⁻¹`, and `(Z + 1)⁻¹ = B L⁻¹ Bᵀ`
written as `(1 - A) / 2`. -/
lemma factorisation (B : Mat) (hB : IsUnit B.det) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) :
    zmat B + 1 = (B⁻¹)ᵀ * middle B * B⁻¹ ∧
      (zmat B + 1) * ((2 : ℝ)⁻¹ • (B * (ell B)⁻¹ * Bᵀ)) = 1 ∧
      ((2 : ℝ)⁻¹ • (B * (ell B)⁻¹ * Bᵀ)) * (zmat B + 1) = 1 := by
  have hl : IsUnit (ell B).det := isUnit_det_ell B fun i => by linarith [hΔ i]
  have hBt : IsUnit (Bᵀ).det := by rwa [det_transpose]
  have h1 : (B⁻¹)ᵀ * gram B * B⁻¹ = 1 := by
    rw [gram, transpose_nonsing_inv, ← Matrix.mul_assoc, nonsing_inv_mul _ hBt,
      Matrix.one_mul, mul_nonsing_inv _ hB]
  have hfac : zmat B + 1 = (B⁻¹)ᵀ * middle B * B⁻¹ := by
    rw [zmat, middle, add_assoc (gram B), Matrix.mul_add _ (gram B), Matrix.add_mul _ _ B⁻¹, h1,
      add_comm]
  have hR : (zmat B + 1) * ((2 : ℝ)⁻¹ • (B * (ell B)⁻¹ * Bᵀ)) = 1 := by
    rw [hfac, middle_eq, transpose_nonsing_inv]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_left B _ hB, mul_nonsing_inv_cancel_left (ell B) _ hl,
      nonsing_inv_mul _ hBt]
  exact ⟨hfac, hR, mul_eq_one_comm.1 hR⟩

/-- `‖B x‖`-style coercivity: `‖Z⁻¹‖ ≤ 2 ‖W‖`, and `Z` is invertible. -/
lemma zmat_inv (B : Mat) (hB : IsUnit B.det) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) :
    IsUnit (zmat B).det ∧ ‖(zmat B)⁻¹‖ ≤ 2 * ‖gram B‖ := by
  have hZ : IsUnit (zmat B).det := by
    have hC : IsUnit (B⁻¹).det := isUnit_nonsing_inv_det _ hB
    rw [zmat, det_mul, det_mul, det_transpose]
    exact (hC.mul (isUnit_det_delta_skew B hΔ)).mul hC
  refine ⟨hZ, ?_⟩
  have hW : ‖gram B‖ = ‖B‖ * ‖B‖ := by
    rw [gram, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self]
  set φ := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) with hφ
  rw [cstar_norm_def, ← hφ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set u := φ (zmat B)⁻¹ x with hu
  set w := φ B⁻¹ u with hw
  have hZu : φ (zmat B) u = x := by
    rw [hu, ← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv _ hZ, map_one]
    rfl
  have hBw : φ B w = u := by
    rw [hw, ← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv _ hB, map_one]
    rfl
  have huw : ‖u‖ ≤ ‖B‖ * ‖w‖ := by
    rw [← hBw, cstar_norm_def, ← hφ]
    exact (φ B).le_opNorm w
  have hco : ‖w‖ ^ 2 / 2 ≤ ⟪u, x⟫_ℝ := by
    have h := half_le_form B hΔ w.ofLp
    have e1 : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have e2 : w.ofLp ⬝ᵥ (delta B + skew B) *ᵥ w.ofLp = ⟪u, x⟫_ℝ := by
      have hwu : w.ofLp = B⁻¹ *ᵥ u.ofLp := by rw [hw, hφ, ofLp_toEuclideanCLM]
      have hxu : x.ofLp = zmat B *ᵥ u.ofLp := by rw [← hZu, hφ, ofLp_toEuclideanCLM]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hxu, dotProduct_comm _ u.ofLp,
        zmat, ← mulVec_mulVec, ← mulVec_mulVec, ← hwu, dotProduct_mulVec u.ofLp,
        vecMul_transpose, ← hwu]
    rwa [e1, e2] at h
  have hcs : ⟪u, x⟫_ℝ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm _ _
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have h2 : ‖u‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) huw 2
  have h3 : ‖w‖ ^ 2 ≤ 2 * (‖u‖ * ‖x‖) := by linarith
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖B‖))
  rw [hW]
  linarith [h4, show ‖u‖ * ‖u‖ = ‖u‖ ^ 2 by ring,
    show 2 * (‖B‖ * ‖B‖) * ‖x‖ * ‖u‖ = ‖B‖ ^ 2 * (2 * (‖u‖ * ‖x‖)) by ring]

/-- **First estimate of section 2 for the paper's matrix** `A = I - B ℓ⁻¹ Bᵀ`:
`‖A‖ ≤ 1` and `(m + 1) ‖A ^ m (I - A)‖ ≤ ‖W + Δ + S‖`. -/
theorem paper_first_estimate (B : Mat) (hB : IsUnit B.det) (hΔ : ∀ i, 1 / 2 ≤ gram B i i) :
    ‖amat B‖ ≤ 1 ∧
      ∀ m : ℕ, ((m : ℝ) + 1) * ‖amat B ^ m * (1 - amat B)‖ ≤ ‖middle B‖ := by
  obtain ⟨hfac, hR, hR'⟩ := factorisation B hB hΔ
  set φ := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) with hφ
  set R : Mat := (2 : ℝ)⁻¹ • (B * (ell B)⁻¹ * Bᵀ) with hRdef
  have hadj : ∀ M : Mat, ContinuousLinearMap.adjoint (φ M) = φ Mᵀ := by
    intro M
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hre : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖φ B⁻¹ u‖ ^ 2 ≤ 2 * RCLike.re ⟪u, φ (zmat B) u⟫_ℝ := by
    intro u
    have h := half_le_form B hΔ (B⁻¹ *ᵥ u.ofLp)
    have e1 : (B⁻¹ *ᵥ u.ofLp) ⬝ᵥ (B⁻¹ *ᵥ u.ofLp) = ‖φ B⁻¹ u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hφ,
        ofLp_toEuclideanCLM]
    have e2 : (B⁻¹ *ᵥ u.ofLp) ⬝ᵥ (delta B + skew B) *ᵥ (B⁻¹ *ᵥ u.ofLp)
        = ⟪u, φ (zmat B) u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hφ, ofLp_toEuclideanCLM,
        dotProduct_comm _ u.ofLp, zmat, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec u.ofLp, vecMul_transpose]
    rw [e1, e2] at h
    rw [RCLike.re_to_real]
    linarith
  have h := cayley_energy_bound (φ (zmat B)) (φ R) (φ B⁻¹) (φ (middle B))
    (by rw [← map_one φ, ← map_add, ← map_mul, hR])
    (by rw [← map_one φ, ← map_add, ← map_mul, hR'])
    (by rw [hadj, ← map_mul, ← map_mul, ← map_one φ, ← map_add, hfac])
    (M := ‖middle B‖) (le_of_eq (by rw [cstar_norm_def])) hre
  have hA : (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) - 2 • φ R
      = φ (amat B) := by
    have h2 : (2 : ℕ) • R = B * (ell B)⁻¹ * Bᵀ := by
      rw [hRdef, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    rw [← map_nsmul, h2, amat, map_sub, map_one]
  rw [hA] at h
  simpa only [cstar_norm_def, ← hφ, map_mul, map_pow, map_sub, map_one] using h

/-- The paper's constant: `‖W + Δ + S‖ ≤ ‖W‖ + 1 + ‖T‖` with `T = Δ - 1 + S`, so E1 bounds it. -/
lemma norm_middle_le (B : Mat) :
    ‖middle B‖ ≤ ‖gram B‖ + 1 + ‖delta B - 1 + skew B‖ := by
  have h : middle B = gram B + 1 + (delta B - 1 + skew B) := by
    rw [middle]; abel
  have h11 : ‖(1 : Mat)‖ ≤ 1 := by
    rw [cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h11)) le_rfl)

/-- **Second estimate of section 2 for the paper's matrices**:
`(m + 1) ‖A ^ m Z⁻¹‖ ≤ ‖W + Δ + S‖ (1 + 2 ‖W‖) / 2`. -/
theorem paper_second_estimate (B : Mat) (hB : IsUnit B.det)
    (hΔ : ∀ i, 1 / 2 ≤ gram B i i) (m : ℕ) :
    ((m : ℝ) + 1) * ‖amat B ^ m * (zmat B)⁻¹‖ ≤ ‖middle B‖ * (1 + 2 * ‖gram B‖) / 2 := by
  obtain ⟨_, hR, hR'⟩ := factorisation B hB hΔ
  obtain ⟨hZ, hZn⟩ := zmat_inv B hB hΔ
  have h1 := (paper_first_estimate B hB hΔ).2 m
  set Z := zmat B with hZdef
  set R : Mat := (2 : ℝ)⁻¹ • (B * (ell B)⁻¹ * Bᵀ) with hRdef
  have hA : 1 - amat B = R + R := by
    rw [amat, sub_sub_cancel, hRdef, ← add_smul]
    norm_num
  have hinv : Z⁻¹ = R + R * Z⁻¹ := by
    have h : R * Z = 1 - R := by
      rw [eq_sub_iff_add_eq, ← hR', Matrix.mul_add, Matrix.mul_one]
    have := congrArg (· * Z⁻¹) h
    simp only [Matrix.sub_mul, Matrix.one_mul, mul_nonsing_inv_cancel_right Z R hZ] at this
    rw [eq_sub_iff_add_eq] at this
    exact this.symm
  have hsplit : amat B ^ m * Z⁻¹
      = (2 : ℝ)⁻¹ • (amat B ^ m * (1 - amat B) * (1 + Z⁻¹)) := by
    have h : (1 - amat B) * (1 + Z⁻¹) = (2 : ℝ) • Z⁻¹ := by
      rw [hA, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, two_smul]
      conv_rhs => rw [hinv]
      abel
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ),
      one_smul]
  have h11 : ‖(1 : Mat)‖ ≤ 1 := by
    rw [cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h2 : ‖1 + Z⁻¹‖ ≤ 1 + 2 * ‖gram B‖ := (norm_add_le _ _).trans (add_le_add h11 hZn)
  rw [hsplit, norm_smul, norm_inv, Real.norm_ofNat]
  have h3 := norm_mul_le (amat B ^ m * (1 - amat B)) (1 + Z⁻¹)
  have h4 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
  linarith [h4, h5]

/-! ### From the product of projections to `A = I - B ℓ⁻¹ Bᵀ` -/

/-- `(I - v_{d} v_{d}ᵀ) ⋯ (I - v_1 v_1ᵀ)`, where `v_i` is the `i`-th column of `X`
divided by its Euclidean length. -/
noncomputable def projProduct (X : Mat) : Mat :=
  ((List.ofFn fun i : Fin d =>
    (1 : Mat) - (∑ a, X a i ^ 2)⁻¹ • vecMulVec (fun a => X a i) (fun a => X a i)).reverse).prod

/-- Product of `I - v_i v_iᵀ` for columns `v_i` of `V`, as `I - V (I + L)⁻¹ Vᵀ`. -/
lemma prod_eq_one_sub (V N : Mat)
    (hN : ∀ i j, N i j = if j < i then ∑ a, V a i * V a j else 0) :
    ((List.ofFn fun i : Fin d =>
        (1 : Mat) - vecMulVec (fun a => V a i) (fun a => V a i)).reverse).prod
      = 1 - V * (1 + N)⁻¹ * Vᵀ := by
  have hunit : IsUnit (1 + N).det := by
    have ht : (1 + N).BlockTriangular OrderDual.toDual := by
      intro i j hij
      have h : i < j := hij
      simp [hN, h.ne, h.asymm]
    rw [det_of_isLowerTriangular _ ht]
    simp [hN]
  set Y : Mat := (1 + N)⁻¹ * Vᵀ with hY
  have hrec : ∀ i b, Y i b = V b i - ∑ j, N i j * Y j b := by
    intro i b
    have h : (1 + N) * Y = Vᵀ := by rw [hY, mul_nonsing_inv_cancel_left _ _ hunit]
    have := congrFun (congrFun h i) b
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, mul_apply, transpose_apply] at this
    linarith
  set F : Fin d → Mat := fun i => 1 - vecMulVec (fun a => V a i) (fun a => V a i) with hF
  -- partial products
  have hpart : ∀ k ≤ d, (((List.ofFn F).take k).reverse).prod
      = 1 - Matrix.of fun a b => ∑ i : Fin d, if i.val < k then V a i * Y i b else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      ext a b
      simp [Matrix.one_apply]
    | succ k ih =>
      intro hk
      have hk' : k < d := hk
      set p : Fin d := ⟨k, hk'⟩ with hp
      have hlen : k < (List.ofFn F).length := by simpa using hk'
      rw [List.take_succ_eq_append_getElem hlen, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons, ih hk'.le, List.getElem_ofFn]
      set Q : Mat := Matrix.of fun a b => ∑ i : Fin d, if i.val < k then V a i * Y i b else 0
        with hQ
      have hrow : ∀ b, ∑ a, V a p * (1 - Q) a b = Y p b := by
        intro b
        rw [hrec p b]
        simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp [Matrix.one_apply]
        · simp only [hQ, of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hjk : (j < p) ↔ j.val < k := Iff.rfl
          rw [hN]
          by_cases hj : j.val < k
          · simp only [ite_eq_left hj, ite_eq_left (hjk.2 hj), Finset.sum_mul, mul_assoc]
          · simp [ite_eq_right hj, ite_eq_right (mt hjk.1 hj)]
      have hstep : F p * (1 - Q) = 1 - Q - Matrix.of fun a b => V a p * Y p b := by
        rw [hF]
        simp only
        rw [Matrix.sub_mul, Matrix.one_mul]
        congr 1
        ext a b
        rw [mul_apply, of_apply, ← hrow b, Finset.mul_sum]
        simp only [vecMulVec_apply, mul_assoc]
      refine hstep.trans ?_
      rw [sub_sub]
      congr 1
      ext a b
      have hsum : ∀ i : Fin d, (if i.val < k + 1 then V a i * Y i b else 0)
          = (if i.val < k then V a i * Y i b else 0) + if i = p then V a i * Y i b else 0 := by
        intro i
        have hip : i = p ↔ i.val = k := by rw [Fin.ext_iff]
        rcases lt_trichotomy i.val k with h | h | h
        · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by rw [hip]; omega), add_zero]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (hip.2 h), zero_add]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [hip]; omega), add_zero]
      simp only [hQ, Matrix.add_apply, of_apply, hsum, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
  have h := hpart d le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h, Matrix.mul_assoc, ← hY]
  congr 1
  ext a b
  simp [mul_apply]

/-- The paper's product of projections is `I - B ℓ⁻¹ Bᵀ` for `B = c X`, any `c ≠ 0`
(the paper takes `c = 1/√d`). -/
theorem projProduct_eq_amat (X : Mat) {c : ℝ} (hc : c ≠ 0) (hX : ∀ i, 0 < ∑ a, X a i ^ 2) :
    projProduct X = amat (c • X) := by
  set r : Fin d → ℝ := fun i => √(∑ a, X a i ^ 2) with hr
  have hr0 : ∀ i, r i ≠ 0 := fun i => (Real.sqrt_pos.2 (hX i)).ne'
  have hr2 : ∀ i, r i ^ 2 = ∑ a, X a i ^ 2 := fun i => Real.sq_sqrt (hX i).le
  set V : Mat := X * diagonal fun i => (r i)⁻¹ with hV
  set N : Mat := Matrix.of fun i j => if j < i then ∑ a, V a i * V a j else 0 with hNdef
  have hVa : ∀ a i, V a i = X a i * (r i)⁻¹ := fun a i => by rw [hV, mul_diagonal]
  have hprod : projProduct X = 1 - V * (1 + N)⁻¹ * Vᵀ := by
    rw [← prod_eq_one_sub V N (fun i j => by rw [hNdef, of_apply]), projProduct]
    have h : (fun i : Fin d => (1 : Mat)
          - (∑ a, X a i ^ 2)⁻¹ • vecMulVec (fun a => X a i) (fun a => X a i))
        = fun i => 1 - vecMulVec (fun a => V a i) (fun a => V a i) := by
      funext i
      congr 1
      ext a b
      rw [Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply, hVa, hVa, ← hr2, smul_eq_mul]
      field_simp
    rw [h]
  -- rescaling `1 + N` to `ℓ`
  set D : Mat := diagonal fun i => c * r i with hD
  have hDd : IsUnit D.det := by
    rw [hD, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ => mul_ne_zero hc (hr0 i)
  have hB : c • X = V * D := by
    rw [hV, hD, Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (diagonal fun i => (r i)⁻¹ * (c * r i)) = c • (1 : Mat) := by
      rw [smul_one_eq_diagonal]
      congr 1
      funext i
      have := hr0 i
      field_simp
    rw [this, Matrix.mul_smul, Matrix.mul_one]
  have hgram : ∀ i j, gram (c • X) i j = c * r i * (∑ a, V a i * V a j) * (c * r j) := by
    intro i j
    rw [gram, mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hr0 i
    have := hr0 j
    simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul, hVa]
    field_simp
  have hl : ell (c • X) = D * (1 + N) * D := by
    ext i j
    rw [hD, mul_diagonal, diagonal_mul, Matrix.add_apply, hNdef, of_apply, Matrix.one_apply, ell,
      of_apply, hgram]
    rcases lt_trichotomy i j with h | h | h
    · simp [h.not_ge, h.ne, h.asymm]
    · subst h
      have h1 : ∑ a, V a i * V a i = 1 := by
        have h2 : ∀ a, V a i * V a i = X a i ^ 2 * (r i ^ 2)⁻¹ := fun a => by
          rw [hVa]; ring
        simp only [h2, ← Finset.sum_mul, hr2]
        exact mul_inv_cancel₀ (hX i).ne'
      simp [h1]
    · simp [h.le, h.ne', h]
  have hDt : Dᵀ = D := by rw [hD, diagonal_transpose]
  rw [hprod, amat, hl, hB, transpose_mul V D, hDt, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left D _ hDd, nonsing_inv_mul_cancel_left D _ hDd]

/-- **Both estimates, stated for the product of projections.** -/
theorem projection_product_bounds (X : Mat) {c : ℝ} (hc : c ≠ 0) (hX : IsUnit X.det)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) :
    ‖projProduct X‖ ≤ 1 ∧ ∀ m : ℕ,
      ((m : ℝ) + 1) * ‖projProduct X ^ m * (1 - projProduct X)‖ ≤ ‖middle (c • X)‖ ∧
      ((m : ℝ) + 1) * ‖projProduct X ^ m * (zmat (c • X))⁻¹‖
        ≤ ‖middle (c • X)‖ * (1 + 2 * ‖gram (c • X)‖) / 2 := by
  have hcol : ∀ i, 0 < ∑ a, X a i ^ 2 := by
    intro i
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) fun h => ?_
    have h0 : ∀ a, X a i = 0 := fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (X a i)).1 h.symm a
        (Finset.mem_univ a)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact hX.ne_zero (det_eq_zero_of_column_eq_zero i h0)
  have hB : IsUnit (c • X).det := by
    rw [det_smul]
    exact ((isUnit_iff_ne_zero.2 hc).pow _).mul hX
  rw [projProduct_eq_amat X hc hcol]
  exact ⟨(paper_first_estimate _ hB hΔ).1, fun m =>
    ⟨(paper_first_estimate _ hB hΔ).2 m, paper_second_estimate _ hB hΔ m⟩⟩

end PaperMatrices

end B301

#print axioms B301.energy_lemma
#print axioms B301.cayley_energy_bound
#print axioms B301.paper_first_estimate
#print axioms B301.paper_second_estimate
#print axioms B301.norm_middle_le
#print axioms B301.projProduct_eq_amat
#print axioms B301.projection_product_bounds
