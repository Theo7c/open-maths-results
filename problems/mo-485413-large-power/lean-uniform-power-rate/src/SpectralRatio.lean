/-
R = `../uniform-power-rate-20261227.md` (public: `uniform-power-rate.md`), section 6:
the diagonal comparison matrix.  Scalar facts about `a = (1-g)/(1+g)`, and the block argument
for a matrix whose powers are close to those of `diag (a_i)`.  Deterministic.
-/
import Mathlib
import BlockMargin

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### Scalars -/

lemma cayS_eq {g : ℝ} (hg : 0 ≤ g) : cayS g = 1 - 2 * g / (1 + g) := by
  have : 1 + g ≠ 0 := by linarith
  rw [cayS]; field_simp; ring

lemma cayS_ge {l : ℝ} (hl : 0 ≤ l) : 1 - 2 * l ≤ cayS l := by
  rw [cayS_eq hl]
  have : 2 * l / (1 + l) ≤ 2 * l := div_le_self (by linarith) (by linarith)
  linarith

lemma cayS_le {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) : cayS l ≤ 1 - l := by
  rw [cayS, div_le_iff₀ (by linarith)]; nlinarith

/-- `|a(g)| ≤ a(l) (1 - (g-l)/20)` for `l ≤ g ≤ 5`, `l ≤ 1/20`. -/
lemma abs_cayS_ratio {l g : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1 / 20) (hlg : l ≤ g) (hg : g ≤ 5) :
    |cayS g| ≤ cayS l * (1 - (g - l) / 20) := by
  have h1l : 0 < 1 + l := by linarith
  have h1g : 0 < 1 + g := by linarith
  have e : cayS l * (1 - (g - l) / 20) = (1 - l) * (20 - (g - l)) / (20 * (1 + l)) := by
    rw [cayS]; field_simp
  rw [e, cayS, abs_div, abs_of_pos h1g, div_le_div_iff₀ h1g (by positivity)]
  have hgl : 0 ≤ g - l := by linarith
  have hp : 0 ≤ (g - l) * (5 - g) := mul_nonneg hgl (by linarith)
  rcases le_total g 1 with h | h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg hgl hl, mul_nonneg hgl (mul_nonneg hl (by linarith : 0 ≤ g)),
      mul_nonneg hgl (by linarith : 0 ≤ 1 - g)]
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg hl (by linarith : 0 ≤ 5 - g), mul_nonneg hl (by linarith : 0 ≤ g - 1),
      mul_nonneg (by linarith : 0 ≤ g - 1) (by linarith : 0 ≤ 5 - g),
      mul_nonneg (mul_nonneg hl (by linarith : 0 ≤ g - 1)) (by linarith : 0 ≤ 5 - g),
      mul_nonneg hl (by linarith : 0 ≤ 1 / 20 - l),
      mul_nonneg (mul_nonneg hl (by linarith : 0 ≤ 1 / 20 - l)) (by linarith : 0 ≤ g)]

lemma pow_le_inv {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (h : r ≤ 1 - u) (m : ℕ) :
    r ^ m ≤ 1 / (1 + m * u) := by
  have hm : 0 < 1 + (m : ℝ) * u := by positivity
  rw [le_div_iff₀ hm]
  have h1 : 1 + (m : ℝ) * u ≤ (1 + u) ^ m := one_add_mul_le_pow (by linarith) m
  calc r ^ m * (1 + m * u) ≤ r ^ m * (1 + u) ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (r * (1 + u)) ^ m := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)

/-- The ratio `a(g)/a(l)`. -/
noncomputable def ratio (l g : ℝ) : ℝ := cayS g / cayS l

lemma cayS_pos {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1 / 20) : 0 < cayS l :=
  lt_of_lt_of_le (by linarith) (cayS_ge hl)

lemma abs_ratio_le {l g : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1 / 20) (hlg : l ≤ g) (hg : g ≤ 5) :
    |ratio l g| ≤ 1 - (g - l) / 20 := by
  have h0 := cayS_pos hl hl1
  rw [ratio, abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_comm]
  exact abs_cayS_ratio hl hl1 hlg hg

lemma abs_ratio_le_one {l g : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1 / 20) (hlg : l ≤ g) (hg : g ≤ 5) :
    |ratio l g| ≤ 1 := (abs_ratio_le hl hl1 hlg hg).trans (by linarith)

/-- `|a(g)/a(l)|^m ≤ 20 κ l/g` as soon as `m ≥ 1/(κ l)`. -/
lemma ratio_pow_le {l g κ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 20) (hlg : l ≤ g) (hg : g ≤ 5)
    (hκ : 1 ≤ κ) {m : ℕ} (hm : 1 ≤ m * (κ * l)) : |ratio l g| ^ m ≤ 20 * κ * (l / g) := by
  have hg0 : 0 < g := by linarith
  refine (pow_le_inv (abs_nonneg _) (by linarith) (abs_ratio_le hl.le hl1 hlg hg) m).trans ?_
  rw [show 20 * κ * (l / g) = 20 * κ * l / g by ring, div_le_div_iff₀ (by positivity) hg0]
  have h1 := mul_le_mul_of_nonneg_right hm (sub_nonneg.2 hlg)
  have h2 : l ≤ κ * l := le_mul_of_one_le_left hl.le hκ
  nlinarith

/-- The gap: `|a(g)/a(l)|^m ≤ 1 - γ/320` for `g ≥ l'`, `γ = 1 - l/l'`, `m ≥ 1/(8l)`. -/
lemma ratio_pow_gap {l l' g : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 20) (hll : l < l') (hlg : l' ≤ g)
    (hg : g ≤ 5) {m : ℕ} (hm : 1 ≤ m * (8 * l)) :
    |ratio l g| ^ m ≤ 1 - (1 - l / l') / 320 := by
  have hl' : 0 < l' := hl.trans hll
  have hg0 : 0 < g := by linarith
  set γ := 1 - l / l' with hγ
  have hγ0 : 0 < γ := by rw [hγ]; have := (div_lt_one hl').2 hll; linarith
  have hγ1 : γ ≤ 1 := by rw [hγ]; have : 0 < l / l' := by positivity
                         linarith
  refine (pow_le_inv (abs_nonneg _) (by linarith)
    (abs_ratio_le hl.le hl1 (hll.le.trans hlg) hg) m).trans ?_
  have h1 : γ * l ≤ g - l := by
    have h2 : γ * l' = l' - l := by rw [hγ]; field_simp
    have h3 : γ * l ≤ γ * l' := mul_le_mul_of_nonneg_left hll.le hγ0.le
    linarith
  have h4 : γ ≤ m * (8 * (g - l)) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ m * 8 by positivity)
    have h6 := mul_le_mul_of_nonneg_left hm hγ0.le
    linarith
  have h7 : γ / 160 ≤ m * ((g - l) / 20) := by linarith
  have h8 : (0 : ℝ) < 1 + m * ((g - l) / 20) := by linarith
  rw [div_le_iff₀ h8]
  nlinarith [mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 1 - γ / 320 by linarith)]

/-- Negative ratios are at most `3/4` in modulus. -/
lemma ratio_neg {l g : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1 / 20) (hlg : l ≤ g) (hg : g ≤ 5)
    (h : ratio l g < 0) : |ratio l g| ≤ 3 / 4 := by
  have h0 := cayS_pos hl hl1
  have h1g : 0 < 1 + g := by linarith
  have h1 : cayS g < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (not_lt.1 hc) h0.le))
  have h2 : -cayS g ≤ 2 / 3 := by
    rw [cayS, ← neg_div, div_le_div_iff₀ h1g (by norm_num)]; linarith
  have h3 : 19 / 21 ≤ cayS l := by
    rw [cayS, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  rw [ratio, abs_div, abs_of_pos h0, abs_of_neg h1, div_le_iff₀ h0]
  linarith

/-! ### Diagonal traces -/

lemma rest_diag (i₀ : Fin d) (y : Fin d → ℝ) :
    pRest i₀ * diagonal y * pRest i₀ = diagonal fun i => if i = i₀ then 0 else y i := by
  rw [pRest, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

lemma frobSq_diag (y : Fin d → ℝ) : frobSq (diagonal y) = ∑ i, y i ^ 2 := by
  rw [frobSq_eq_trace, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

lemma abs_diag_le_norm (Y : Mat) (i : Fin d) : |Y i i| ≤ ‖Y‖ := by
  have h := abs_dot_le (Pi.single i 1) (Y *ᵥ Pi.single i 1)
  have h1 : len (Pi.single i 1 : Fin d → ℝ) = 1 := by simp [len]
  have h2 := len_mulVec_le Y (Pi.single i 1)
  rw [h1, mul_one] at h2
  rw [h1, one_mul] at h
  simpa using h.trans h2

lemma trBd_diag (y : Fin d → ℝ) : TrBd (diagonal y) (∑ i, |y i|) := fun Y => by
  rw [trace, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [diag_apply, diagonal_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact abs_diag_le_norm Y i

/-! ### The block argument -/

/-- `‖diag (a(g_i))^m‖_F ≤ 16 ∑ l/g_i` for `m ≥ 1/(24 l)`. -/
lemma fro_diag_pow {g : Fin d → ℝ} {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 20)
    (hlg : ∀ i, l ≤ g i) (hg : ∀ i, g i ≤ 5) (hS1 : 1 ≤ ∑ i, l / g i) {m : ℕ}
    (hm : 1 ≤ (m : ℝ) * (24 * l)) :
    fro (diagonal fun i => cayS (g i) ^ m : Mat) ≤ 16 * ∑ i, l / g i := by
  have ha0 := cayS_pos hl.le hl1
  have ha1 := cayS_le hl.le (by linarith : l ≤ 1)
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [fro_sq, frobSq_diag]
  have h1 : ∀ i, (cayS (g i) ^ m) ^ 2 ≤ 240 * (l / g i) := fun i => by
    have h2 : |cayS (g i)| ≤ |ratio l (g i)| := by
      rw [ratio, abs_div, abs_of_pos ha0, le_div_iff₀ ha0]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    have h3 : (cayS (g i) ^ m) ^ 2 = |cayS (g i)| ^ (m * 2) := by
      rw [pow_mul, ← abs_pow, sq_abs]
    rw [h3]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 _).trans ?_
    have := ratio_pow_le hl hl1 (hlg i) (hg i) (κ := 12) (by norm_num) (m := m * 2)
      (by push_cast; linarith)
    linarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum]
  nlinarith

/-- Trace norm of `A^(p+q) - diag^(p+q)` from the Frobenius norms at `p` and `q`. -/
lemma trace_diff {A : Mat} {g : Fin d → ℝ} {l f : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 20)
    (hlg : ∀ i, l ≤ g i) (hg : ∀ i, g i ≤ 5) (hf : 0 ≤ f) (hf1 : 24 * f ≤ 1)
    (hS1 : 1 ≤ ∑ i, l / g i) {p q : ℕ}
    (hp : fro (A ^ p - diagonal fun i => cayS (g i) ^ p) ≤ 24 * f)
    (hq : fro (A ^ q - diagonal fun i => cayS (g i) ^ q) ≤ 24 * f)
    (hpl : 1 ≤ (p : ℝ) * (24 * l)) (hql : 1 ≤ (q : ℝ) * (24 * l)) :
    TrBd (A ^ (p + q) - diagonal fun i => cayS (g i) ^ (p + q))
      (792 * (f * ∑ i, l / g i)) := by
  have hDp := fro_diag_pow hl hl1 hlg hg hS1 hpl
  have hDq := fro_diag_pow hl hl1 hlg hg hS1 hql
  have hDmul : (diagonal fun i => cayS (g i) ^ (p + q) : Mat)
      = (diagonal fun i => cayS (g i) ^ p) * diagonal fun i => cayS (g i) ^ q := by
    simp only [diagonal_mul_diagonal, pow_add]
  set S := ∑ i, l / g i
  set Dp : Mat := diagonal fun i => cayS (g i) ^ p
  set Dq : Mat := diagonal fun i => cayS (g i) ^ q
  have e : A ^ (p + q) - Dp * Dq = A ^ p * (A ^ q - Dq) + (A ^ p - Dp) * Dq := by
    rw [pow_add]; noncomm_ring
  have hAp : fro (A ^ p) ≤ 17 * S := by
    have h1 := fro_add_le (A ^ p - Dp) Dp
    rw [sub_add_cancel] at h1
    linarith
  rw [hDmul, e]
  refine ((trBd_mul _ _).add (trBd_mul _ _)).mono ?_
  have h1 := mul_le_mul hAp hq (fro_nonneg _) (by linarith)
  have h2 := mul_le_mul hp hDq (fro_nonneg _) (by linarith)
  linarith

/-- The first block is `NearDiag` its diagonal reference. -/
lemma near_first {i₀ : Fin d} {Q G₁ : Mat} {w : Fin d → ℝ} {δ τ : ℝ}
    (hw : w i₀ = 1) (hQs : Q = diagonal w + G₁) (hG : fro G₁ ≤ δ) (hδ : δ ≤ 1 / 100)
    (hG1 : TrBd G₁ (1 / 10)) (hτ : TrBd (pRest i₀ * diagonal w * pRest i₀) τ) (hτ0 : 0 ≤ τ)
    (hδτ : δ * τ ≤ 1 / 100) :
    NearDiag i₀ (1 / 4) (1 / 4) Q (diagonal w) ∧ Q i₀ i₀ ≤ 1 + δ := by
  have hent : |G₁ i₀ i₀| ≤ δ := (abs_diag_le_norm G₁ i₀).trans ((norm_le_fro _).trans hG)
  have hQ0 : Q i₀ i₀ = 1 + G₁ i₀ i₀ := by rw [hQs, Matrix.add_apply, diagonal_apply_eq, hw]
  have hx1 : 1 - δ ≤ Q i₀ i₀ := by rw [hQ0]; linarith [(abs_le.1 hent).1]
  have hx2 : Q i₀ i₀ ≤ 1 + δ := by rw [hQ0]; linarith [(abs_le.1 hent).2]
  have fs : ∀ K R M : Mat, ‖K‖ ≤ 1 → ‖R‖ ≤ 1 → fro (K * M * R) ≤ fro M := fun K R M hK hR =>
    (fro_mul_le' _ _).trans ((mul_le_of_le_one_right (fro_nonneg _) hR).trans
      ((fro_mul_le _ _).trans (mul_le_of_le_one_left (fro_nonneg _) hK)))
  refine ⟨⟨by linarith, ?_, ?_, ?_⟩, hx2⟩
  · have e : pRest i₀ * Q * pOne i₀ = pRest i₀ * G₁ * pOne i₀ := by
      have : pRest i₀ * diagonal w * pOne i₀ = 0 := by
        rw [pRest, pOne, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_zero]
        congr 1; ext i; split_ifs <;> simp
      rw [hQs, Matrix.mul_add, Matrix.add_mul, this, zero_add]
    rw [e]
    exact (fs _ _ _ (norm_pRest_le _) (norm_pOne_le _)).trans (by linarith)
  · have e : pOne i₀ * Q * pRest i₀ = pOne i₀ * G₁ * pRest i₀ := by
      have : pOne i₀ * diagonal w * pRest i₀ = 0 := by
        rw [pRest, pOne, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_zero]
        congr 1; ext i; split_ifs <;> simp
      rw [hQs, Matrix.mul_add, Matrix.add_mul, this, zero_add]
    rw [e]
    exact (fs _ _ _ (norm_pOne_le _) (norm_pRest_le _)).trans (by linarith)
  · have e : pRest i₀ * Q * pRest i₀ - Q i₀ i₀ • (pRest i₀ * diagonal w * pRest i₀)
        = pRest i₀ * G₁ * pRest i₀
          + (1 - Q i₀ i₀) • (pRest i₀ * diagonal w * pRest i₀) := by
      rw [sub_smul, one_smul]
      conv_lhs => rw [hQs, Matrix.mul_add, Matrix.add_mul, ← hQs]
      abel
    rw [e]
    have b1 : TrBd (pRest i₀ * G₁ * pRest i₀) (1 / 10) := by
      have c1 := (hG1.mul_left (by norm_num) (pRest i₀)).mono
        (mul_le_of_le_one_left (by norm_num) (norm_pRest_le i₀))
      exact (c1.mul_right (by norm_num) (pRest i₀)).mono
        (mul_le_of_le_one_left (by norm_num) (norm_pRest_le i₀))
    have b2 := (hτ.smul (1 - Q i₀ i₀)).mono (mul_le_mul_of_nonneg_right
      (show |1 - Q i₀ i₀| ≤ δ by rw [abs_le]; constructor <;> linarith) hτ0)
    exact (b1.add b2).mono (by linarith)

/-- Powers of the ratios: lower bound, and square against first power. -/
lemma ratio_signs {l g : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 20) (hlg : l ≤ g) (hg : g ≤ 5) (s : ℕ) :
    -(3 / 4 : ℝ) ^ s ≤ ratio l g ^ s ∧
      (ratio l g ^ s) ^ 2 ≤ ratio l g ^ s + 2 * (3 / 4 : ℝ) ^ s := by
  have hr1 := abs_ratio_le_one hl.le hl1 hlg hg
  have hp : (0 : ℝ) ≤ (3 / 4) ^ s := by positivity
  rcases le_or_gt 0 (ratio l g) with h | h
  · have h1 : 0 ≤ ratio l g ^ s := by positivity
    have h2 : ratio l g ^ s ≤ 1 := pow_le_one₀ h ((le_abs_self _).trans hr1)
    constructor <;> nlinarith
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) (ratio_neg hl.le hl1 hlg hg h) s
    rw [← abs_pow] at h1
    have h2 : |ratio l g ^ s| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hr1
    have h3 : (ratio l g ^ s) ^ 2 ≤ |ratio l g ^ s| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (ratio l g ^ s)]
    constructor <;> linarith [(abs_le.1 h1).1]

/-- **R section 6 in eigenvector coordinates.** If the powers of `A` stay within `Φ/(m+1)`
(Frobenius) of those of `diag (a(g_i))`, and `l Φ ∑ l/g_i` is small against the relative gap
`1 - l/l'`, then `tr A^s > ‖A^s‖_F²` for every `s ≥ 10/l` with `d (3/4)^s ≤ 1/8`. -/
theorem diag_range {A : Mat} {g : Fin d → ℝ} {i₀ : Fin d} {l l' Φ : ℝ} (hgi : g i₀ = l)
    (hl : 0 < l) (hl1 : l ≤ 1 / 20) (hll : l < l') (hg : ∀ i, g i ≤ 5)
    (hg' : ∀ i, i ≠ i₀ → l' ≤ g i) (hΦ0 : 0 ≤ Φ)
    (hdiff : ∀ m : ℕ, ((m : ℝ) + 1) * fro (A ^ m - diagonal fun i => cayS (g i) ^ m) ≤ Φ)
    (hsmall : 2 * 10 ^ 7 * (l * Φ) * ∑ i, l / g i ≤ 1 - l / l')
    {s : ℕ} (hs : 10 ≤ s * l) (hds : d * (3 / 4 : ℝ) ^ s ≤ 1 / 8) :
    frobSq (A ^ s) < (A ^ s).trace := by
  have hl' : 0 < l' := hl.trans hll
  have hlg : ∀ i, l ≤ g i := fun i => by
    by_cases h : i = i₀
    · rw [h, hgi]
    · exact hll.le.trans (hg' i h)
  have hgpos : ∀ i, 0 < g i := fun i => hl.trans_le (hlg i)
  set a := cayS l with ha
  have ha0 : 0 < a := cayS_pos hl.le hl1
  have ha1 : a ≤ 1 - l := cayS_le hl.le (by linarith)
  set S := ∑ i, l / g i with hS
  have hS1 : 1 ≤ S := by
    have := Finset.single_le_sum (f := fun i => l / g i) (s := Finset.univ)
      (fun i _ => (div_pos hl (hgpos i)).le) (Finset.mem_univ i₀)
    simpa [hgi, div_self hl.ne'] using this
  set γ := 1 - l / l' with hγ
  have hγ1 : γ ≤ 1 := by
    have : 0 < l / l' := by positivity
    linarith
  have hγ0 : 0 < γ := by have := (div_lt_one hl').2 hll; linarith
  have hlΦ : 0 ≤ l * Φ := by positivity
  have hlΦS : l * Φ ≤ l * Φ * S := le_mul_of_one_le_right hlΦ hS1
  -- block length
  set n := ⌈1 / (8 * l)⌉₊ with hn
  have hn1 : 1 ≤ n * (8 * l) := by
    have := Nat.le_ceil (1 / (8 * l))
    rwa [div_le_iff₀ (by positivity)] at this
  have hn2 : n * l ≤ 7 / 40 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / (8 * l) by positivity)
    have h2 := mul_le_mul_of_nonneg_right this.le hl.le
    have h3 : (1 / (8 * l) + 1) * l = 1 / 8 + l := by field_simp
    rw [h3] at h2; linarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn1; norm_num at hn1
    · exact h
  have hn3 : 3 ≤ n := by
    by_contra h
    have : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    nlinarith
  -- `s = k n + n'` with `n ≤ n' < 2 n`
  have hsn : n ≤ s := by
    by_contra h
    have : (s : ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
    nlinarith
  obtain ⟨k, n', hk, hn'1, hn'2⟩ : ∃ k n' : ℕ, s = n * k + n' ∧ n ≤ n' ∧ n' < 2 * n := by
    refine ⟨s / n - 1, n + s % n, ?_, by omega, by have := Nat.mod_lt s hn0; omega⟩
    have h1 := Nat.div_add_mod s n
    have h2 : 1 ≤ s / n := (Nat.one_le_div_iff hn0).2 hsn
    obtain ⟨j, hj⟩ : ∃ j, s / n = j + 1 := ⟨s / n - 1, by omega⟩
    rw [hj] at h1 ⊢
    simp only [Nat.add_sub_cancel]
    rw [mul_add, mul_one] at h1
    omega
  have hk40 : 40 ≤ k := by
    by_contra h
    have h1 : s ≤ n * 41 := by
      have : n * k ≤ n * 39 := Nat.mul_le_mul_left n (by omega)
      omega
    have h2 : (s : ℝ) ≤ n * 41 := by exact_mod_cast h1
    nlinarith
  -- lower bound for `a^m`
  have hapow : ∀ m : ℕ, m ≤ 2 * n → 3 / 10 ≤ a ^ m := fun m hm => by
    have h1 : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * l) by linarith) m
    have h3 : (1 + -(2 * l)) ^ m ≤ a ^ m := by
      refine pow_le_pow_left₀ (by linarith) ?_ m
      have := cayS_ge hl.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 hl.le
    linarith
  -- normalised differences
  set δ := 27 * (l * Φ) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδS : δ * S ≤ γ / 320 / 2000 := by
    have : δ * S = 27 * (l * Φ * S) := by rw [hδ]; ring
    rw [this]; linarith
  have hδ1 : δ ≤ γ / 320 / 2000 := (le_mul_of_one_le_right hδ0 hS1).trans hδS
  have hdiffm : ∀ (m : ℕ) (κ : ℝ), 0 < κ → 1 ≤ m * (κ * l) →
      fro (A ^ m - diagonal fun i => cayS (g i) ^ m) ≤ κ * (l * Φ) := fun m κ hκ hm => by
    have h1 := hdiff m
    set f := fro (A ^ m - diagonal fun i => cayS (g i) ^ m) with hf
    have hf0 : 0 ≤ f := fro_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hm hf0
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ * l by positivity)
    have h4 : 0 ≤ κ * l * f := by positivity
    linarith
  have hr0 : ratio l (g i₀) = 1 := by rw [hgi, ratio, div_self ha0.ne']
  have hsplit : ∀ m : ℕ, (a ^ m)⁻¹ • A ^ m = diagonal (fun i => ratio l (g i) ^ m)
      + (a ^ m)⁻¹ • (A ^ m - diagonal fun i => cayS (g i) ^ m) := fun m => by
    have : (diagonal fun i => ratio l (g i) ^ m : Mat)
        = (a ^ m)⁻¹ • diagonal fun i => cayS (g i) ^ m := by
      rw [← diagonal_smul]; congr 1; ext i
      simp only [Pi.smul_apply, smul_eq_mul, ratio, div_pow]; rw [div_eq_inv_mul]
    rw [this, ← smul_add, add_sub_cancel]
  have hinv : ∀ m : ℕ, m ≤ 2 * n → |(a ^ m)⁻¹| ≤ 10 / 3 := fun m hm => by
    rw [abs_of_pos (by positivity)]
    exact (inv_anti₀ (by norm_num) (hapow m hm)).trans (by norm_num)
  have hGb : ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      fro ((a ^ m)⁻¹ • (A ^ m - diagonal fun i => cayS (g i) ^ m)) ≤ δ := fun m h1 h2 => by
    have h3 : (n : ℝ) ≤ m := by exact_mod_cast h1
    have h4 := hdiffm m 8 (by norm_num)
      (hn1.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
    rw [fro_smul]
    refine (mul_le_mul (hinv m h2) h4 (fro_nonneg _) (by norm_num)).trans ?_
    rw [hδ]; linarith
  -- the reference diagonal has trace norm `≤ 160 S` off the first coordinate
  have hτ : ∀ m : ℕ, n ≤ m →
      TrBd (pRest i₀ * diagonal (fun i => ratio l (g i) ^ m) * pRest i₀) (160 * S) :=
    fun m hm => by
    rw [rest_diag]
    refine (trBd_diag _).mono ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ 160 * (l / g i) := by have := div_pos hl (hgpos i); linarith
    split_ifs with h
    · simpa using h0
    · rw [abs_pow]
      have h3 : (n : ℝ) ≤ m := by exact_mod_cast hm
      have := ratio_pow_le hl hl1 (hlg i) (hg i) (κ := 8) (by norm_num)
        (hn1.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
      linarith
  -- trace norm of the first difference
  have hG1 : TrBd ((a ^ n')⁻¹ • (A ^ n' - diagonal fun i => cayS (g i) ^ n')) (1 / 10) := by
    obtain ⟨p, q, hpq, hp1, hp2⟩ : ∃ p q : ℕ, p + q = n' ∧ p ≤ q ∧ n' ≤ 3 * p :=
      ⟨n' / 2, n' - n' / 2, by omega, by omega, by omega⟩
    have h3p : (n : ℝ) ≤ 3 * p := by exact_mod_cast (hn'1.trans hp2)
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hp1
    have hpl : 1 ≤ (p : ℝ) * (24 * l) := by
      have := mul_le_mul_of_nonneg_right h3p (show 0 ≤ 8 * l by positivity)
      linarith
    have hql : 1 ≤ (q : ℝ) * (24 * l) :=
      hpl.trans (mul_le_mul_of_nonneg_right hpq' (by positivity))
    have h1 := trace_diff hl hl1 hlg hg hlΦ (by linarith) hS1
      (hdiffm p 24 (by norm_num) hpl) (hdiffm q 24 (by norm_num) hql) hpl hql
    rw [hpq] at h1
    refine (h1.smul (a ^ n')⁻¹).mono ?_
    refine (mul_le_mul_of_nonneg_right (hinv n' hn'2.le) (by positivity)).trans ?_
    linarith
  -- the first block
  set G₁ := (a ^ n')⁻¹ • (A ^ n' - diagonal fun i => cayS (g i) ^ n') with hG₁
  have hG₁f : fro G₁ ≤ δ := hGb n' hn'1 hn'2.le
  set Q := (a ^ n')⁻¹ • A ^ n' with hQ
  have hQs : Q = diagonal (fun i => ratio l (g i) ^ n') + G₁ := hsplit n'
  have hδτ : δ * (160 * S) = 160 * (δ * S) := by ring
  obtain ⟨hnear, hx2⟩ := near_first (i₀ := i₀) (by simp only [hr0, one_pow]) hQs hG₁f
    (by linarith) hG1 (hτ n' hn'1) (by positivity) (by rw [hδτ]; linarith)
  have hx0 : 0 < Q i₀ i₀ := hnear.pos
  -- all blocks
  set V := (a ^ n)⁻¹ • A ^ n with hVd
  have hcomm : V * Q = Q * V := by
    rw [hVd, hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← pow_add,
      ← pow_add, add_comm n n', smul_comm]
  have hrk : ∀ k : ℕ, (fun i => (ratio l (g i) ^ n) ^ k * ratio l (g i) ^ n')
      = fun i => ratio l (g i) ^ (n * k + n') := fun k => by
    ext i; rw [← pow_mul, ← pow_add]
  have hit := NearDiag.iterate (i₀ := i₀) (ρ := 1 / 4) (η := 1 / 4) (δ := δ) (θ := 1 - γ / 320)
    (τ := 160 * S) (Q := Q) (V := V) (v := fun i => ratio l (g i) ^ n)
    (w := fun i => ratio l (g i) ^ n') (by norm_num) (by norm_num) (by norm_num) hδ0
    (by linarith) (by linarith) (by positivity) (by linarith)
    (by
      have : 3 * δ * (160 * S) = 480 * (δ * S) := by ring
      rw [this]; linarith)
    (hsplit n) (by simp only [hr0, one_pow])
    (fun i hi => by rw [abs_pow]; exact ratio_pow_gap hl hl1 hll (hg' i hi) (hg i) hn1)
    (hGb n le_rfl (by omega)) hcomm hnear (fun k => by rw [hrk]; exact hτ _ (by nlinarith)) k
  rw [hrk, ← hk] at hit
  obtain ⟨hN, hx⟩ := hit
  have hAs : A ^ s = a ^ s • (V ^ k * Q) := by
    have h1 : a ^ s ≠ 0 := by positivity
    have h2 : V ^ k * Q = (a ^ s)⁻¹ • A ^ s := by
      rw [hVd, hQ, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_mul, ← pow_add,
        ← hk, inv_pow, ← mul_inv, ← pow_mul, ← pow_add, ← hk]
    rw [h2, smul_smul, mul_inv_cancel₀ h1, one_smul]
  rw [hAs]
  -- size of the leading entry
  have hlam : a ^ s * (V ^ k * Q) i₀ i₀ ≤ 1 / 32 := by
    have h1 : a ^ n ≤ 8 / 9 := by
      refine (pow_le_inv ha0.le hl.le ha1 n).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : a ^ n * (1 + 2 * δ) ≤ 9 / 10 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + 2 * δ by linarith)
      linarith
    have h3 : a ^ n' ≤ 1 := pow_le_one₀ ha0.le (by linarith)
    have h4 : a ^ s * (V ^ k * Q) i₀ i₀
        ≤ (a ^ n * (1 + 2 * δ)) ^ k * (a ^ n' * Q i₀ i₀) := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ a ^ s by positivity)
      refine this.trans_eq ?_
      rw [hk, pow_add, pow_mul, mul_pow]; ring
    have h5 : a ^ n' * Q i₀ i₀ ≤ 1 + δ :=
      (mul_le_of_le_one_left (by linarith) h3).trans hx2
    have h6 : (a ^ n * (1 + 2 * δ)) ^ k ≤ (9 / 10) ^ 40 :=
      (pow_le_pow_left₀ (by positivity) h2 k).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk40)
    refine h4.trans ((mul_le_mul h6 h5 (mul_nonneg (by positivity) (by linarith))
      (by positivity)).trans ?_)
    have h7 : 1 + δ ≤ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (by norm_num)
  -- the diagonal margin
  have hneg := fun i => ratio_signs hl hl1 (hlg i) (hg i) s
  have hcard : ∑ _i : Fin d, (3 / 4 : ℝ) ^ s ≤ 1 / 8 := by simpa using hds
  have hp : (0 : ℝ) ≤ (3 / 4) ^ s := by positivity
  refine hN.margin (by norm_num) (by norm_num) (by norm_num) (by positivity) hlam rfl ?_ ?_
  · rw [rest_diag, trace_diagonal]
    have : -∑ _i : Fin d, (3 / 4 : ℝ) ^ s
        ≤ ∑ i, if i = i₀ then 0 else ratio l (g i) ^ s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · linarith
      · exact (hneg i).1
    linarith
  · rw [rest_diag, trace_diagonal, frobSq_diag]
    have : ∑ i, (if i = i₀ then 0 else ratio l (g i) ^ s) ^ 2
        ≤ ∑ i, ((if i = i₀ then 0 else ratio l (g i) ^ s) + 2 * (3 / 4 : ℝ) ^ s) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · simpa using hp
      · exact (hneg i).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    linarith

end

end B301

#print axioms B301.diag_range
