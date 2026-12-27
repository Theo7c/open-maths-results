/-
Upper half of (E2), deterministic part.  Changed proof (U uses the bidiagonal form C5):
compare `tr (t + W)⁻¹` with the diagonal entries of `(t + W)⁻¹`, each of which is governed by
one column given the others.
-/
import Mathlib
import Comparison

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `(t + BᵀB)⁻¹`. -/
noncomputable def reso (t : ℝ) (B : Mat) : Mat := (t • (1 : Mat) + gram B)⁻¹

lemma reso_form (t : ℝ) (B : Mat) (v : Fin d → ℝ) :
    v ⬝ᵥ (t • (1 : Mat) + gram B) *ᵥ v = t * (v ⬝ᵥ v) + (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, gram,
    ← mulVec_mulVec, dotProduct_mulVec v Bᵀ, vecMul_transpose]

lemma reso_isUnit {t : ℝ} (ht : 0 < t) (B : Mat) : IsUnit (t • (1 : Mat) + gram B).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h := reso_form t B v
  rw [hMv, dotProduct_zero] at h
  have h1 := dot_self_nonneg (B *ᵥ v)
  have h2 := dot_self_nonneg v
  exact hv (dotProduct_self_eq_zero.1 (by nlinarith))

lemma reso_mul {t : ℝ} (ht : 0 < t) (B : Mat) (b : Fin d → ℝ) :
    t • (reso t B *ᵥ b) + gram B *ᵥ (reso t B *ᵥ b) = b := by
  have h : (t • (1 : Mat) + gram B) *ᵥ (reso t B *ᵥ b) = b := by
    rw [reso, mulVec_mulVec, mul_nonsing_inv _ (reso_isUnit ht B), one_mulVec]
  rwa [add_mulVec, smul_mulVec, one_mulVec] at h

lemma reso_transpose (t : ℝ) (B : Mat) : (reso t B)ᵀ = reso t B := by
  rw [reso, transpose_nonsing_inv, transpose_add, transpose_smul, transpose_one, gram,
    transpose_mul, transpose_transpose]

lemma reso_quad {t : ℝ} (ht : 0 < t) (B : Mat) (b : Fin d → ℝ) :
    b ⬝ᵥ reso t B *ᵥ b = t * ((reso t B *ᵥ b) ⬝ᵥ (reso t B *ᵥ b))
      + (B *ᵥ (reso t B *ᵥ b)) ⬝ᵥ (B *ᵥ (reso t B *ᵥ b)) := by
  rw [← reso_form, add_mulVec, smul_mulVec, one_mulVec, reso_mul ht, dotProduct_comm]

lemma reso_quad_nonneg {t : ℝ} (ht : 0 < t) (B : Mat) (b : Fin d → ℝ) :
    0 ≤ b ⬝ᵥ reso t B *ᵥ b := by
  rw [reso_quad ht]
  exact add_nonneg (mul_nonneg ht.le (dot_self_nonneg _)) (dot_self_nonneg _)

lemma reso_eq_specFn {t : ℝ} (ht : 0 < t) (B : Mat) :
    reso t B = specFn B fun g => 1 / (t + g) := by
  refine inv_eq_right_inv ?_
  have e : t • (1 : Mat) = specFn B fun _ => t := by
    rw [specFn, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      eigU_mul]
  rw [← specFn_id B, e, specFn_add, specFn_mul, ← specFn_one B]
  refine specFn_congr B fun x hx => ?_
  have : t + x ≠ 0 := by linarith
  field_simp

lemma trace_reso {t : ℝ} (ht : 0 < t) (B : Mat) :
    (reso t B).trace = ∑ k, 1 / (t + gEig B k) := by
  rw [reso_eq_specFn ht, trace_specFn]

lemma trace_reso_transpose {t : ℝ} (ht : 0 < t) (B : Mat) :
    (reso t Bᵀ).trace = (reso t B).trace := by
  rw [trace_reso ht, trace_reso ht, gEig_transpose]

lemma gEig_nonneg (B : Mat) (k : Fin d) : 0 ≤ gEig B k := by
  have h : gEig B k ∈ (gram B).charpoly.roots := by
    rw [gEig_charpoly]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)
  rw [(isHermitian_gram B).roots_charpoly_eq_eigenvalues, Multiset.mem_map] at h
  obtain ⟨i, _, hi⟩ := h
  rw [← hi]
  exact eig_nonneg B i

/-- `Cᵢ` has column `j` zero, and `B = C + b e_jᵀ`. -/
lemma gram_transpose_split {B C : Mat} {j : Fin d} {b : Fin d → ℝ} (hCj : ∀ a, C a j = 0)
    (hBC : ∀ a i, B a i = C a i + if i = j then b a else 0) :
    gram Bᵀ = gram Cᵀ + vecMulVec b b := by
  ext a a'
  rw [gram, gram, transpose_transpose, transpose_transpose, Matrix.add_apply, mul_apply, mul_apply,
    vecMulVec_apply]
  simp only [transpose_apply, hBC]
  have : ∀ i, (C a i + if i = j then b a else 0) * (C a' i + if i = j then b a' else 0)
      = C a i * C a' i + if i = j then b a * b a' else 0 := by
    intro i
    split_ifs with h
    · subst h; rw [hCj, hCj]; ring
    · ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Deleting one column raises the trace of the resolvent by at most `1/t`. -/
lemma trace_reso_delete {t : ℝ} (ht : 0 < t) {B C : Mat} {j : Fin d} {b : Fin d → ℝ}
    (hCj : ∀ a, C a j = 0) (hBC : ∀ a i, B a i = C a i + if i = j then b a else 0) :
    (reso t Cᵀ).trace ≤ (reso t B).trace + 1 / t := by
  rw [← trace_reso_transpose ht B]
  have hs := gram_transpose_split hCj hBC
  have hu := reso_isUnit ht Bᵀ
  have hv := reso_isUnit ht Cᵀ
  set r := reso t Bᵀ *ᵥ b with hr
  set r' := reso t Cᵀ *ᵥ b with hr'
  -- `R_C - R_B = R_B b bᵀ R_C`
  have e1 : reso t Cᵀ - reso t Bᵀ = vecMulVec r r' := by
    have h1 : reso t Bᵀ * vecMulVec b b * reso t Cᵀ = vecMulVec r r' := by
      rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, reso_transpose]
    have h2 : vecMulVec b b = (t • (1 : Mat) + gram Bᵀ) - (t • (1 : Mat) + gram Cᵀ) := by
      rw [hs]; abel
    rw [← h1, h2, Matrix.mul_sub, Matrix.sub_mul, reso, reso, nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hv, Matrix.mul_one]
  have e2 : (reso t Cᵀ).trace = (reso t Bᵀ).trace + r ⬝ᵥ r' := by
    have := congrArg trace e1
    rw [trace_sub, trace_vecMulVec] at this
    linarith
  -- `r = (1 - β) r'`, `β = b ⬝ r`
  have e3 : r = r' - (b ⬝ᵥ r) • r' := by
    have h1 := congrArg (fun M => M *ᵥ b) e1
    simp only [sub_mulVec, ← hr, ← hr'] at h1
    rw [vecMulVec_mulVec] at h1
    have h4 : r' ⬝ᵥ b = b ⬝ᵥ r' := dotProduct_comm _ _
    -- use the other order of the resolvent identity
    have e1' : reso t Cᵀ - reso t Bᵀ = vecMulVec r' r := by
      have := congrArg transpose e1
      rwa [transpose_sub, reso_transpose, reso_transpose, transpose_vecMulVec] at this
    have h2 := congrArg (fun M => M *ᵥ b) e1'
    simp only [sub_mulVec, ← hr, ← hr'] at h2
    rw [vecMulVec_mulVec] at h2
    have h3 : r' - r = (b ⬝ᵥ r) • r' := by
      rw [h2, dotProduct_comm r b]
      ext i; simp [mul_comm]
    rw [← h3]; abel
  have hq := reso_quad ht Bᵀ b
  rw [← hr] at hq
  have hq' := reso_quad ht Cᵀ b
  rw [← hr'] at hq'
  set β := b ⬝ᵥ r with hβ
  have hβ0 : 0 ≤ β := reso_quad_nonneg ht Bᵀ b
  have hβ1 : β = (1 - β) * (b ⬝ᵥ r') := by
    conv_lhs => rw [hβ, e3]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  have hp : 0 ≤ b ⬝ᵥ r' := reso_quad_nonneg ht Cᵀ b
  have hβ2 : β ≤ 1 := by
    by_contra h
    have : (1 - β) * (b ⬝ᵥ r') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp
    linarith
  have e4 : r ⬝ᵥ r' = (1 - β) * (r' ⬝ᵥ r') := by
    conv_lhs => rw [e3]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have h5 : t * (r' ⬝ᵥ r') ≤ b ⬝ᵥ r' := by
    rw [hq']; linarith [dot_self_nonneg (Cᵀ *ᵥ r')]
  have h6 : t * (r ⬝ᵥ r') ≤ 1 := by
    rw [e4]
    have := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - β)
    linarith
  rw [e2]
  have : r ⬝ᵥ r' ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  linarith

/-- The `j`-th diagonal entry of the resolvent, bounded below through column `j`:
`1 ≤ [(t+W)⁻¹]_jj · t (1 + bᵀ (t + CCᵀ)⁻¹ b)`. -/
lemma reso_diag {t : ℝ} (ht : 0 < t) {B C : Mat} {j : Fin d} {b : Fin d → ℝ}
    (hCj : ∀ a, C a j = 0) (hBC : ∀ a i, B a i = C a i + if i = j then b a else 0) :
    1 ≤ reso t B j j * (t + t * (b ⬝ᵥ reso t Cᵀ *ᵥ b)) := by
  set w := reso t Cᵀ *ᵥ b with hw
  set u := Cᵀ *ᵥ w with hu
  set e : Fin d → ℝ := Pi.single j 1 with he
  have huj : u j = 0 := by simp [hu, mulVec, dotProduct, hCj]
  have hw1 : t • w + C *ᵥ u = b := by
    have := reso_mul ht Cᵀ b
    rwa [gram, transpose_transpose, ← mulVec_mulVec] at this
  have hBe : B *ᵥ e = b := by
    ext a; rw [he, mulVec_single_one, col_apply, hBC, hCj]; simp
  have hBu : B *ᵥ u = C *ᵥ u := by
    ext a
    simp only [mulVec, dotProduct, hBC]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · subst h; rw [huj]; ring
    · ring
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have heu : e ⬝ᵥ u = 0 := by simp [he, huj]
  have hue : u ⬝ᵥ e = 0 := by rw [dotProduct_comm, heu]
  -- the test vector `v = e_j - u`
  have hform : (e - u) ⬝ᵥ (t • (1 : Mat) + gram B) *ᵥ (e - u) = t + t * (b ⬝ᵥ w) := by
    have h1 : B *ᵥ (e - u) = t • w := by
      rw [mulVec_sub, hBe, hBu, ← hw1]; abel
    have h2 := reso_quad ht Cᵀ b
    rw [← hw, ← hu] at h2
    rw [reso_form, h1, h2, sub_dotProduct, dotProduct_sub, dotProduct_sub, hee, heu, hue,
      smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  set z := reso t B *ᵥ e with hz
  have hGz : (t • (1 : Mat) + gram B) *ᵥ z = e := by
    rw [hz, reso, mulVec_mulVec, mul_nonsing_inv _ (reso_isUnit ht B), one_mulVec]
  have hzz : e ⬝ᵥ z = reso t B j j := by
    rw [hz, he, mulVec_single_one, single_one_dotProduct, col_apply]
  -- positivity of the form on `e - u - s z`
  have hpos : ∀ s : ℝ, 0 ≤ (t + t * (b ⬝ᵥ w)) - 2 * s + s ^ 2 * reso t B j j := by
    intro s
    have h1 : 0 ≤ ((e - u) - s • z) ⬝ᵥ (t • (1 : Mat) + gram B) *ᵥ ((e - u) - s • z) := by
      rw [reso_form]
      exact add_nonneg (mul_nonneg ht.le (dot_self_nonneg _)) (dot_self_nonneg _)
    have h3 : (e - u) ⬝ᵥ e = 1 := by rw [sub_dotProduct, hee, hue, sub_zero]
    have h4 : z ⬝ᵥ (t • (1 : Mat) + gram B) *ᵥ (e - u) = 1 := by
      have hsym : (t • (1 : Mat) + gram B)ᵀ = t • (1 : Mat) + gram B := by
        rw [transpose_add, transpose_smul, transpose_one, gram, transpose_mul, transpose_transpose]
      rw [dot_mulVec_transpose, hsym, hGz, dotProduct_comm, h3]
    rw [mulVec_sub, mulVec_smul, hGz, sub_dotProduct, dotProduct_sub, dotProduct_sub, hform,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h3, h4,
      dotProduct_comm z e, hzz] at h1
    simp only [smul_eq_mul] at h1
    linarith
  set D := reso t B j j with hD
  set z' := t + t * (b ⬝ᵥ w) with hz'
  have hz0 : 0 < z' := by
    have := mul_nonneg ht.le (reso_quad_nonneg ht Cᵀ b)
    rw [hz']; linarith
  -- `s = z'` gives `z' ≤ z'² D`
  have := hpos z'
  have h7 : z' * 1 ≤ z' * (D * z') := by nlinarith
  exact le_of_mul_le_mul_left h7 hz0

/-- Cauchy–Schwarz: `d² ≤ tr (t+W)⁻¹ · Σ_j z_j` if `1 ≤ [(t+W)⁻¹]_jj z_j`. -/
lemma sq_le_trace_mul {R : Mat} {z : Fin d → ℝ} (hz : ∀ j, 0 < z j)
    (h : ∀ j, 1 ≤ R j j * z j) : (d : ℝ) ^ 2 ≤ R.trace * ∑ j, z j := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun j => (√(z j))⁻¹) (fun j => √(z j))
  have h2 : ∀ j, (√(z j))⁻¹ * √(z j) = 1 := fun j => inv_mul_cancel₀ (Real.sqrt_pos.2 (hz j)).ne'
  have h3 : ∀ j, √(z j) ^ 2 = z j := fun j => Real.sq_sqrt (hz j).le
  simp only [h2, inv_pow, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => (hz j).le))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [diag_apply, inv_le_iff_one_le_mul₀ (hz j)]
  exact h j

/-- (E2), lower half, bounds the trace of the resolvent: `Σ 1/(τ² + g_k) ≤ 2d/(√c τ)`. -/
lemma sum_reso_le {g : Fin d → ℝ} {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hg : ∀ k : Fin d, c * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ g k) :
    ∑ k, 1 / (τ ^ 2 + g k) ≤ 2 * d / (√c * τ) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set a := √c / d with ha
  have ha0 : 0 < a := div_pos (Real.sqrt_pos.2 hc) hd0
  have hterm : ∀ k : Fin d, 1 / (τ ^ 2 + g k)
      ≤ 2 / a * (1 / (τ + a * (k : ℕ))) - 2 / a * (1 / (τ + a * ((k : ℕ) + 1 : ℕ))) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    set u := τ + a * ((k : ℕ) : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have e1 : τ + a * (((k : ℕ) + 1 : ℕ) : ℝ) = u + a := by rw [hu]; push_cast; ring
    have e2 : c * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 = (a * ((k : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, ha, div_pow, Real.sq_sqrt hc.le]; ring
    have h1 := hg k
    rw [e2] at h1
    have h2 : (u + a) ^ 2 ≤ 2 * (τ ^ 2 + g k) := by
      have : u + a = τ + a * ((k : ℝ) + 1) := by rw [hu]; ring
      rw [this]
      nlinarith [sq_nonneg (τ - a * ((k : ℝ) + 1))]
    have e3 : 2 / a * (1 / u) - 2 / a * (1 / (u + a)) = 2 / (u * (u + a)) := by
      field_simp; ring
    rw [e1, e3, div_le_div_iff₀ (by nlinarith [sq_nonneg (u + a)]) (by positivity)]
    nlinarith
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun k : ℕ =>
      2 / a * (1 / (τ + a * (k : ℝ))) - 2 / a * (1 / (τ + a * ((k + 1 : ℕ) : ℝ))),
    Finset.sum_range_sub' fun k : ℕ => 2 / a * (1 / (τ + a * (k : ℝ)))]
  have h1 : 0 ≤ 2 / a * (1 / (τ + a * (d : ℝ))) := by positivity
  have h2 : 2 / a * (1 / (τ + a * ((0 : ℕ) : ℝ))) = 2 * d / (√c * τ) := by
    have := (Real.sqrt_pos.2 hc).ne'
    rw [ha]; push_cast; field_simp; simp
  linarith

/-- **Upper bound for one eigenvalue.**  If (E2) holds with constant `c` and
`Σ_j z_j < 4 τ d/(ε√c)`, `τ = 8κ/(ε√c d)`, `κ = k+1`, then `g_κ ≤ 65536/(ε⁴c³) κ²/d²`. -/
lemma eig_upper {B : Mat} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (k : Fin d)
    (hE2 : ∀ k : Fin d, c * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig B k) {Z : ℝ}
    (hZ : (d : ℝ) ^ 2 ≤ (reso ((8 * ((k : ℝ) + 1) / (ε * √c * d)) ^ 2) B).trace * Z)
    (hZ2 : Z < 4 * (8 * ((k : ℝ) + 1) / (ε * √c * d)) * d / (ε * √c)) :
    gEig B k ≤ 65536 / (ε ^ 4 * c ^ 3) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast k.pos
  set q := √c with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hc
  have hq2 : q ^ 2 = c := Real.sq_sqrt hc.le
  set κ : ℝ := (k : ℝ) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set τ := 8 * κ / (ε * q * d) with hτ
  have hτ0 : 0 < τ := by positivity
  set μ := 32 / (ε * c) with hμ
  have hμ0 : 0 < μ := by positivity
  rw [trace_reso (by positivity)] at hZ
  set S := ∑ k, 1 / (τ ^ 2 + gEig B k) with hS
  -- lower bound for `S`
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by
    have := gEig_nonneg B i; positivity
  have hS1 : ε * q * d / (4 * τ) < S := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hZ; nlinarith
    have h1 : (d : ℝ) ^ 2 < S * (4 * τ * d / (ε * q)) :=
      hZ.trans_lt (mul_lt_mul_of_pos_left hZ2 h)
    rw [div_lt_iff₀ (by positivity)]
    have e : S * (4 * τ * d / (ε * q)) = S * (4 * τ) * d / (ε * q) := by ring
    rw [e, lt_div_iff₀ (by positivity)] at h1
    have : (ε * q * d) * d < (S * (4 * τ)) * d := by linarith
    exact lt_of_mul_lt_mul_right this hd0.le
  by_contra hcon
  rw [not_le] at hcon
  have hbig : (μ * τ) ^ 2 < gEig B k := by
    refine lt_of_eq_of_lt ?_ hcon
    rw [hμ, hτ, ← hq2]; field_simp; ring
  -- upper bound for `S`
  have hterm : ∀ i : Fin d, 1 / (τ ^ 2 + gEig B i)
      ≤ (if i < k then 1 / τ ^ 2 else 0) + 2 * (1 / ((μ * τ) ^ 2 + gEig B i)) := by
    intro i
    have h0 := gEig_nonneg B i
    have h2 : 0 ≤ 2 * (1 / ((μ * τ) ^ 2 + gEig B i)) := by positivity
    split_ifs with hik
    · have : 1 / (τ ^ 2 + gEig B i) ≤ 1 / τ ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · have h3 := hbig.trans_le (gEig_mono B (not_lt.1 hik))
      rw [zero_add, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg τ]
  have hS2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← hS, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, show (Finset.univ.filter fun a => a < k) = Finset.Iio k by ext; simp,
    Fin.card_Iio] at hS2
  have hS3 := sum_reso_le hc (mul_pos hμ0 hτ0) hE2
  have e1 : ((k : ℕ) : ℝ) * (1 / τ ^ 2) ≤ ε * q * d / (8 * τ) := by
    have h1 : ((k : ℕ) : ℝ) ≤ κ := by rw [hκ]; linarith
    have h2 : κ * (1 / τ ^ 2) = ε * q * d / (8 * τ) := by
      have : κ = ε * q * d * τ / 8 := by rw [hτ]; field_simp
      rw [this]; field_simp
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h2
  have e2 : 2 * (2 * d / (q * (μ * τ))) = ε * q * d / (8 * τ) := by
    rw [hμ, ← hq2]; field_simp; ring
  have e3 : ε * q * d / (8 * τ) + ε * q * d / (8 * τ) = ε * q * d / (4 * τ) := by field_simp; norm_num
  linarith

/-- If (E2), lower half, holds from index `k` on, then
`Σ_i 1/(τ² + g_i) ≤ k/τ² + 2d/(√c τ)`. -/
lemma sum_reso_le' {g : Fin d → ℝ} {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (h0 : ∀ i, 0 ≤ g i)
    (k : Fin d) (hg : ∀ i, k ≤ i → c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ g i) :
    ∑ i, 1 / (τ ^ 2 + g i) ≤ (k : ℕ) * (1 / τ ^ 2) + 2 * d / (√c * τ) := by
  have h1 : ∀ i : Fin d, 1 / (τ ^ 2 + g i) ≤ (if i < k then 1 / τ ^ 2 else 0)
      + 1 / (τ ^ 2 + c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) := by
    intro i
    split_ifs with h
    · have h2 : 1 / (τ ^ 2 + g i) ≤ 1 / τ ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by linarith [h0 i])
      have h3 : 0 ≤ 1 / (τ ^ 2 + c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) := by positivity
      linarith
    · rw [zero_add]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hg i (not_lt.1 h)])
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun a => a < k) = Finset.Iio k by ext; simp, Fin.card_Iio]
  exact add_le_add_right (sum_reso_le hc hτ fun i => le_rfl) _

/-- `eig_upper` with absolute constants: only the lower bounds from index `k` on are used. -/
lemma eig_upper_tail {B : Mat} {c : ℝ} (hc : 0 < c) (k : Fin d)
    (hE2 : ∀ i, k ≤ i → c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig B i) {Z : ℝ}
    (hZ : (d : ℝ) ^ 2 ≤ (reso ((40 * ((k : ℝ) + 1) / (√c * d)) ^ 2) B).trace * Z)
    (hZ2 : Z < 800 * ((k : ℝ) + 1) / c) :
    gEig B k ≤ 40960000 / c ^ 3 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast k.pos
  set q := √c with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hc
  have hq2 : q ^ 2 = c := Real.sq_sqrt hc.le
  set κ : ℝ := (k : ℝ) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set τ := 40 * κ / (q * d) with hτ
  have hτ0 : 0 < τ := by positivity
  have hκτ : κ = q * d * τ / 40 := by rw [hτ]; field_simp
  set μ := 160 / c with hμ
  have hμ0 : 0 < μ := by positivity
  have hg0 := gEig_nonneg B
  rw [trace_reso (by positivity)] at hZ
  set S := ∑ k, 1 / (τ ^ 2 + gEig B k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by have := hg0 i; positivity
  have hS1 : q * d / (20 * τ) < S := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hZ; nlinarith
    have h1 : (d : ℝ) ^ 2 < S * (800 * κ / c) := hZ.trans_lt (mul_lt_mul_of_pos_left hZ2 h)
    have e : 800 * κ / c = 20 * τ * d / q := by rw [hκτ, ← hq2]; field_simp; norm_num
    rw [e, ← mul_div_assoc, lt_div_iff₀ hq0] at h1
    rw [div_lt_iff₀ (by positivity)]
    have : (q * d) * d < (S * (20 * τ)) * d := by linarith
    exact lt_of_mul_lt_mul_right this hd0.le
  by_contra hcon
  rw [not_le] at hcon
  have hbig : (μ * τ) ^ 2 < gEig B k := by
    refine lt_of_eq_of_lt ?_ hcon
    rw [hμ, hτ, ← hq2]; field_simp; norm_num
  have hterm : ∀ i : Fin d, 1 / (τ ^ 2 + gEig B i) ≤ (if i < k then 1 / τ ^ 2 else 0)
      + 2 * (1 / ((μ * τ) ^ 2 + c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2)) := by
    intro i
    have h2 : 0 ≤ 2 * (1 / ((μ * τ) ^ 2 + c * ((i : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2)) := by positivity
    split_ifs with hik
    · have : 1 / (τ ^ 2 + gEig B i) ≤ 1 / τ ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hg0 i])
      linarith
    · have h3 := hbig.trans_le (gEig_mono B (not_lt.1 hik))
      have h4 := hE2 i (not_lt.1 hik)
      have h5 : 0 < gEig B i := lt_trans (by positivity) h3
      rw [zero_add, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg τ]
  have hS2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← hS, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, show (Finset.univ.filter fun a => a < k) = Finset.Iio k by ext; simp,
    Fin.card_Iio] at hS2
  have hS3 := sum_reso_le (d := d) hc (mul_pos hμ0 hτ0) fun i => le_rfl
  have e1 : ((k : ℕ) : ℝ) * (1 / τ ^ 2) ≤ q * d / (40 * τ) := by
    have h1 : ((k : ℕ) : ℝ) ≤ κ := by rw [hκ]; linarith
    have h2 : κ * (1 / τ ^ 2) = q * d / (40 * τ) := by rw [hκτ]; field_simp
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h2
  have e2 : 2 * (2 * d / (q * (μ * τ))) = q * d / (40 * τ) := by
    rw [hμ, ← hq2]; field_simp; norm_num
  have e3 : q * d / (40 * τ) + q * d / (40 * τ) = q * d / (20 * τ) := by field_simp; norm_num
  linarith

end
end B301

#print axioms B301.trace_reso_delete
#print axioms B301.reso_diag
#print axioms B301.eig_upper
#print axioms B301.eig_upper_tail
