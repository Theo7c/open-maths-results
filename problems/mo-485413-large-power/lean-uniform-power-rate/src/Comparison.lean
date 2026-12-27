/-
U = `../uniform-in-s-theorem-v2-20261226.md`, section 4: Lemma 3 with the paper's cut-offs and
Corollary 4, for the product of projections.  Deterministic: (E1), (E2), (E3) are HYPOTHESES.
Stated with the additive `K` of R = `../uniform-power-rate-20261227.md`, section 1; U is `K = 0`.
This is NOT the uniform or the rate theorem.
-/
import Mathlib
import KeyEstimate

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- `rank Π`: the number of eigenvalues of `W` that are `≤ r`. -/
noncomputable def lowCount (B : Mat) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun k => gEig B k ≤ r).card

/-- `T = Δ - 1 + S`. -/
def tmat (B : Mat) : Mat := delta B - 1 + skew B

/-- **(E3)** with constant `K₃`: `‖P_k T P_l‖ ≤ K₃ √((max(k,l) + log d)/d)`, where `P_k` projects
on the `k` lowest eigenvalues of `W`.  It is asked only for `P_k` that are spectral projections
`{g ≤ r}` (then `k = lowCount B r`), which is part of the paper's (E3). -/
def EventE3 (B : Mat) (K₃ : ℝ) : Prop := ∀ r r' : ℝ,
  ‖lowProj B r * tmat B * lowProj B r'‖
    ≤ K₃ * √((max (lowCount B r : ℝ) (lowCount B r') + Real.log d) / d)

/-- The paper's `ϑ(s) = C (s^{-1/8} + √((K + log d)/d))`, with explicit constants. -/
noncomputable def theta (d : ℕ) (K c₁ C₀ K₃ : ℝ) (s : ℕ) : ℝ :=
  (2 * √((6 + C₀) ^ 3) + 10 * C₀ + K₃ * √(1 / √c₁)) * (s : ℝ) ^ (-(1 / 8) : ℝ)
    + K₃ * √((K + Real.log d) / d)

lemma theta_anti {K c₁ C₀ K₃ : ℝ} (hC₀ : 0 ≤ C₀) (hK₃ : 0 ≤ K₃) {p q : ℕ} (hp : 1 ≤ p)
    (hpq : p ≤ q) : theta d K c₁ C₀ K₃ q ≤ theta d K c₁ C₀ K₃ p := by
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp) (by exact_mod_cast hpq) (by norm_num)

lemma theta_nonneg {K c₁ C₀ K₃ : ℝ} (hC₀ : 0 ≤ C₀) (hK₃ : 0 ≤ K₃) (s : ℕ) :
    0 ≤ theta d K c₁ C₀ K₃ s := by
  unfold theta; positivity

lemma middle_sub (B : Mat) : middle B - (1 + gram B) = tmat B := by
  rw [middle, tmat]; abel

lemma sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 : 0 ≤ √x * √y := by positivity
  nlinarith

/-- **Lemma 3** (U, section 4): `‖A^s - A₀^s‖ ≤ ϑ(s)` for every `s ≥ 1`. -/
theorem paper_lemma3 (X : Mat) {c : ℝ} (hc : c ≠ 0) {K c₁ C₀ K₃ : ℝ}
    (hK : 0 ≤ K) (hc₁ : 0 < c₁) (hK₃ : 0 ≤ K₃)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) (hW : ‖gram (c • X)‖ ≤ 5)
    (hT : ‖tmat (c • X)‖ ≤ C₀)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
      c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig (c • X) k)
    (hE3 : EventE3 (c • X) K₃) {s : ℕ} (hs : 1 ≤ s) :
    ‖projProduct X ^ s - symA (c • X)ᵀ ^ s‖ ≤ theta d K c₁ C₀ K₃ s := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans hT
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  -- `σ = s^{1/8}`, `h* = σ⁶`, `h' = σ⁴`
  set σ : ℝ := (s : ℝ) ^ (1 / 8 : ℝ) with hσ
  have hσ1 : 1 ≤ σ := Real.one_le_rpow hs' (by norm_num)
  have hσ0 : 0 < σ := by linarith
  have hσ8 : σ ^ 8 = s := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hσi : (s : ℝ) ^ (-(1 / 8) : ℝ) = 1 / σ := by rw [Real.rpow_neg hs0.le, ← hσ, one_div]
  have hM : ‖middle (c • X)‖ ≤ 6 + C₀ := (norm_middle_le _).trans (by
    have : ‖delta (c • X) - 1 + skew (c • X)‖ ≤ C₀ := hT
    linarith)
  have hM0 : ‖1 + gram (c • X)‖ ≤ 6 + C₀ := (norm_one_add_gram_le _).trans (by linarith)
  have h := key_estimate (c • X) (middle (c • X)) (isUnit_det_middle _ hΔ) (middle_form _ hΔ)
    (h := σ ^ 6) (h' := σ ^ 4) (one_le_pow₀ hσ1) (by positivity) s
  rw [middle_sub, ← projProduct_eq_cay X hc hΔ] at h
  -- the two terms from (3e)
  have hdec : ∀ x : ℝ, 0 ≤ x → x ≤ 6 + C₀ →
      √(x ^ 3 * σ ^ 6 / ((s : ℝ) + 1)) ≤ √((6 + C₀) ^ 3) * (1 / σ) := by
    intro x hx0 hx
    rw [show √((6 + C₀) ^ 3) * (1 / σ) = √((6 + C₀) ^ 3 * (1 / σ) ^ 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    have h1 : σ ^ 6 / ((s : ℝ) + 1) ≤ (1 / σ) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show σ ^ 6 * σ ^ 2 = σ ^ 8 by ring]
    rw [mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ hx0 hx 3) h1 (by positivity) (by positivity)
  -- the summation by parts term
  have hlow : 10 * ‖tmat (c • X)‖ * √(σ ^ 4) / √(σ ^ 6) ≤ 10 * C₀ * (1 / σ) := by
    have e4 : √(σ ^ 4) = σ ^ 2 := by
      rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have e6 : √(σ ^ 6) = σ ^ 3 := by
      rw [show σ ^ 6 = (σ ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e4, e6, show 10 * ‖tmat (c • X)‖ * σ ^ 2 / σ ^ 3 = 10 * ‖tmat (c • X)‖ * (1 / σ) by
      field_simp]
    gcongr
  -- the (E3) term
  have hhigh : ‖lowProj (c • X) (1 / σ ^ 4) * tmat (c • X) * lowProj (c • X) (1 / σ ^ 6)‖
      ≤ K₃ * (√((K + Real.log d) / d) + √(1 / √c₁) * (1 / σ)) := by
    refine (hE3 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK₃)
    have hcount : ∀ t : ℝ, σ ^ 2 ≤ t →
        (lowCount (c • X) (1 / t ^ 2) : ℝ) ≤ K + d / √c₁ / σ ^ 2 := by
      intro t ht
      have h1 := count_le (c • X) hK hc₁ hE2 (lt_of_lt_of_le (by positivity) ht)
      refine h1.trans (add_le_add_right ?_ _)
      gcongr
    have h1 := hcount (σ ^ 2) le_rfl
    have h2 := hcount (σ ^ 3) (pow_le_pow_right₀ hσ1 (by norm_num))
    rw [← pow_mul] at h1 h2
    have hsum : (max (lowCount (c • X) (1 / σ ^ 4) : ℝ) (lowCount (c • X) (1 / σ ^ 6))
        + Real.log d) / d ≤ (K + Real.log d) / d + 1 / √c₁ * (1 / σ) ^ 2 := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp; positivity
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      rw [div_le_iff₀ hd']
      have e : ((K + Real.log d) / d + 1 / √c₁ * (1 / σ) ^ 2) * d
          = K + d / √c₁ / σ ^ 2 + Real.log d := by
        field_simp; ring
      rw [e]
      linarith [max_le h1 h2]
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    have hx : 0 ≤ (K + Real.log d) / d := by positivity
    have hy : 0 ≤ 1 / √c₁ * (1 / σ) ^ 2 := by positivity
    refine (Real.sqrt_le_sqrt hsum).trans ((sqrt_add_le' hx hy).trans_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have ha := hdec _ (norm_nonneg _) hM
  have hb := hdec _ (norm_nonneg _) hM0
  rw [theta, hσi]
  refine h.trans ?_
  linarith [show (2 * √((6 + C₀) ^ 3) + 10 * C₀ + K₃ * √(1 / √c₁)) * (1 / σ)
      + K₃ * √((K + Real.log d) / d)
    = √((6 + C₀) ^ 3) * (1 / σ) + √((6 + C₀) ^ 3) * (1 / σ)
      + K₃ * (√((K + Real.log d) / d) + √(1 / √c₁) * (1 / σ)) + 10 * C₀ * (1 / σ) by ring]

/-! ### Corollary 4 -/

lemma frobSq_mul_le' (Y M : Mat) : frobSq (Y * M) ≤ frobSq Y * ‖M‖ ^ 2 := by
  rw [← frobSq_transpose, transpose_mul, ← frobSq_transpose Y, ← norm_transpose' M, mul_comm]
  exact frobSq_mul_le _ _

/-- Corollary 4 for any two contractions: closeness in operator norm at `s/2` and trace-class
size at `s/4` give closeness of the trace and of the squared Frobenius norm. -/
theorem trace_frob_compare {A A₀ : Mat} (hA : ‖A‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) {s : ℕ} {ϑ N : ℝ}
    (hD : ∀ q, s / 2 ≤ q → ‖A ^ q - A₀ ^ q‖ ≤ ϑ)
    (hN : frobSq (A ^ (s / 2 / 2)) ≤ N) (hN₀ : frobSq (A₀ ^ (s / 2 / 2)) ≤ N) :
    |(A ^ s).trace - (A₀ ^ s).trace| ≤ 2 * ϑ * N ∧
      |frobSq (A ^ s) - frobSq (A₀ ^ s)| ≤ 4 * ϑ * N := by
  set p := s / 2 with hp
  set q := s - p with hq
  have hpq : p ≤ q := by omega
  have hs : s = p + q := by omega
  have hϑ : 0 ≤ ϑ := (norm_nonneg _).trans (hD p le_rfl)
  have hN0 : 0 ≤ N := (frobSq_nonneg _).trans hN
  have hAN : ∀ n, p / 2 ≤ n → frobSq (A ^ n) ≤ N := fun n hn => (frobSq_pow_antitone hA hn).trans hN
  have hAN₀ : ∀ n, p / 2 ≤ n → frobSq (A₀ ^ n) ≤ N := fun n hn =>
    (frobSq_pow_antitone hA₀ hn).trans hN₀
  have e : A ^ s - A₀ ^ s = A ^ p * (A ^ q - A₀ ^ q) + (A ^ p - A₀ ^ p) * A₀ ^ q := by
    rw [hs, pow_add, pow_add, Matrix.mul_sub, Matrix.sub_mul]; abel
  constructor
  · rw [← trace_sub, e, trace_add, trace_mul_comm (A ^ p - A₀ ^ p)]
    have h1 := (trace_pow_mul_le hA p (A ^ q - A₀ ^ q)).trans
      (mul_le_mul (hAN _ le_rfl) (hD q hpq) (norm_nonneg _) hN0)
    have h2 := (trace_pow_mul_le hA₀ q (A ^ p - A₀ ^ p)).trans
      (mul_le_mul (hAN₀ _ (Nat.div_le_div_right hpq)) (hD p le_rfl) (norm_nonneg _) hN0)
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hpair : ∀ P Q : Mat, frobSq P ≤ N * ϑ ^ 2 → frobSq Q ≤ N → |(Pᵀ * Q).trace| ≤ ϑ * N := by
      intro P Q hP hQ
      refine abs_le_of_sq_le_sq ((trace_mul_sq_le Pᵀ Q).trans ?_) (by positivity)
      rw [frobSq_transpose]
      exact (mul_le_mul hP hQ (frobSq_nonneg _) (by positivity)).trans_eq (by ring)
    have hsq : ∀ n, p ≤ n → ‖A ^ n - A₀ ^ n‖ ^ 2 ≤ ϑ ^ 2 := fun n hn =>
      pow_le_pow_left₀ (norm_nonneg _) (hD n hn) 2
    set P₁ := A ^ p * (A ^ q - A₀ ^ q) with hP₁
    set P₂ := (A ^ p - A₀ ^ p) * A₀ ^ q with hP₂
    have h1 : frobSq P₁ ≤ N * ϑ ^ 2 := (frobSq_mul_le' _ _).trans
      (mul_le_mul (hAN p (Nat.div_le_self _ _)) (hsq q hpq) (sq_nonneg _) hN0)
    have h2 : frobSq P₂ ≤ N * ϑ ^ 2 := (frobSq_mul_le _ _).trans
      ((mul_le_mul (hsq p le_rfl) (hAN₀ q (by omega)) (frobSq_nonneg _) (sq_nonneg _)).trans_eq
        (mul_comm _ _))
    have e2 : frobSq (A ^ s) - frobSq (A₀ ^ s) = (P₁ᵀ * A ^ s).trace + (P₂ᵀ * A ^ s).trace
        + ((P₁ᵀ * A₀ ^ s).trace + (P₂ᵀ * A₀ ^ s).trace) := by
      have e3 : (((A ^ s)ᵀ) * A₀ ^ s).trace = (((A₀ ^ s)ᵀ) * A ^ s).trace := by
        rw [← trace_transpose, transpose_mul, transpose_transpose]
      rw [← trace_add, ← trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← transpose_add, ← e,
        transpose_sub, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, frobSq_eq_trace,
        frobSq_eq_trace, e3]
      ring
    have hs1 := hAN s (by omega)
    have hs2 := hAN₀ s (by omega)
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_add_le (P₁ᵀ * A ^ s).trace (P₂ᵀ * A ^ s).trace
    have h4 := abs_add_le (P₁ᵀ * A₀ ^ s).trace (P₂ᵀ * A₀ ^ s).trace
    linarith [hpair _ _ h1 hs1, hpair _ _ h2 hs1, hpair _ _ h1 hs2, hpair _ _ h2 hs2]

/-- `tr f(W) = Σ_k f(g_k)`. -/
lemma trace_specFn (B : Mat) (f : ℝ → ℝ) : (specFn B f).trace = ∑ k, f (gEig B k) := by
  have h : Multiset.map (isHermitian_gram B).eigenvalues Finset.univ.val
      = Multiset.map (gEig B) Finset.univ.val := by
    rw [← gEig_charpoly, (isHermitian_gram B).roots_charpoly_eq_eigenvalues]
    rfl
  have h2 := congrArg (fun m => (Multiset.map f m).sum) h
  simp only [Multiset.map_map] at h2
  rw [specFn, trace_mul_comm, ← Matrix.mul_assoc, eigU_mul', Matrix.one_mul, trace_diagonal]
  exact h2

/-- `tr A₀^s = Σ_k a_k^s`, `a_k = (1-g_k)/(1+g_k)`. -/
lemma trace_symA_pow (B : Mat) (s : ℕ) :
    (symA Bᵀ ^ s).trace = ∑ k, ((1 - gEig B k) / (1 + gEig B k)) ^ s := by
  rw [symA_eq_specFn, specFn_pow, trace_specFn, gEig_transpose]
  rfl

/-- `‖A₀^s‖_F² = Σ_k a_k^{2s}`. -/
lemma frobSq_symA_pow (B : Mat) (s : ℕ) :
    frobSq (symA Bᵀ ^ s) = ∑ k, ((1 - gEig B k) / (1 + gEig B k)) ^ (2 * s) := by
  rw [← trace_symA_pow, frobSq_eq_trace, two_mul, pow_add, symA_eq_specFn, specFn_pow,
    specFn_transpose]

/-- **Corollary 4** (U, section 4).  On (E1), (E2), (E3), for every `s ≥ 4`, both
`|tr A^s - Σ a_k^s|` and `|‖A^s‖_F² - Σ a_k^{2s}|` are at most
`4 ϑ(⌊s/2⌋) (4K + C d/√s)`; the paper is `K = 0`. -/
theorem paper_corollary4 (X : Mat) {c : ℝ} (hc : c ≠ 0) {K c₁ C₀ K₃ : ℝ}
    (hK : 0 ≤ K) (hc₁ : 0 < c₁) (hK₃ : 0 ≤ K₃)
    (hΔ : ∀ i, 1 / 2 ≤ gram (c • X) i i) (hW : ‖gram (c • X)‖ ≤ 5)
    (hT : ‖tmat (c • X)‖ ≤ C₀)
    (hE2 : ∀ k : Fin d, K ≤ (k : ℝ) + 1 →
      c₁ * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig (c • X) k)
    (hE3 : EventE3 (c • X) K₃) {s : ℕ} (hs : 4 ≤ s) :
    let a : Fin d → ℝ := fun k => (1 - gEig (c • X) k) / (1 + gEig (c • X) k)
    let N : ℝ := 4 * K + 6 * √2 * (6 + C₀) / √c₁ * (d / √s)
    |(projProduct X ^ s).trace - ∑ k, a k ^ s| ≤ 2 * theta d K c₁ C₀ K₃ (s / 2) * N ∧
      |frobSq (projProduct X ^ s) - ∑ k, a k ^ (2 * s)|
        ≤ 4 * theta d K c₁ C₀ K₃ (s / 2) * N := by
  intro a N
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans hT
  have hm : 1 ≤ s / 2 / 2 := by omega
  have hA : ‖projProduct X‖ ≤ 1 := by
    rw [projProduct_eq_cay X hc hΔ]
    exact cay_contraction _ _ (isUnit_det_middle _ hΔ) (middle_form _ hΔ)
  have hA₀ : ‖symA (c • X)ᵀ‖ ≤ 1 := by
    rw [symA_transpose_eq_cay]
    exact cay_contraction _ _ (isUnit_det_one_add_gram _) (sym_form _)
  -- the Nash bound at `⌊⌊s/2⌋/2⌋ ≥ s/9`
  have hb : max (4 * K) (2 * √2 * (6 + C₀) * (d / √c₁) / √(s / 2 / 2 : ℕ)) ≤ N := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hm0 : (0 : ℝ) < (s / 2 / 2 : ℕ) := by exact_mod_cast hm
    have h9 : (s : ℝ) ≤ 9 * (s / 2 / 2 : ℕ) := by exact_mod_cast (by omega : s ≤ 9 * (s / 2 / 2))
    have hr : √s ≤ 3 * √(s / 2 / 2 : ℕ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hm0.le]; linarith
    have hi : 1 / √(s / 2 / 2 : ℕ) ≤ 3 / √s := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hm0) (Real.sqrt_pos.2 hs0)]; linarith
    have h0 : 0 ≤ 6 * √2 * (6 + C₀) / √c₁ * (d / √s) := by positivity
    refine max_le (by simp only [N]; linarith) ?_
    calc _ = 2 * √2 * (6 + C₀) * (d / √c₁) * (1 / √(s / 2 / 2 : ℕ)) := by ring
      _ ≤ 2 * √2 * (6 + C₀) * (d / √c₁) * (3 / √s) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 6 * √2 * (6 + C₀) / √c₁ * (d / √s) := by ring
      _ ≤ N := by simp only [N]; linarith
  have hM : ‖middle (c • X)‖ ≤ 6 + C₀ := (norm_middle_le _).trans (by
    have : ‖delta (c • X) - 1 + skew (c • X)‖ ≤ C₀ := hT
    linarith)
  have hN := (projProduct_nash X hc hΔ hK hc₁ hM hE2 hm).trans hb
  have hN₀ : frobSq (symA (c • X)ᵀ ^ (s / 2 / 2)) ≤ N := by
    refine le_trans ?_ hb
    rw [symA_transpose_eq_cay]
    exact nash_cay _ _ (isUnit_det_one_add_gram _) (sym_form _) hK hc₁
      ((norm_one_add_gram_le _).trans (by linarith)) hE2 hm
  have h := trace_frob_compare hA hA₀ (s := s) (fun q hq =>
    (paper_lemma3 X hc hK hc₁ hK₃ hΔ hW hT hE2 hE3 (by omega : 1 ≤ q)).trans
      (theta_anti hC₀ hK₃ (by omega) hq)) hN hN₀
  rwa [trace_symA_pow, frobSq_symA_pow] at h

/-- The hypotheses of `paper_lemma3` and `paper_corollary4` hold together for `X = I`, `c = 1`
(`K = 0`, `c₁ = 1`, `C₀ = 0`, `K₃ = 0`). -/
theorem hypotheses_consistent' :
    (∀ i, 1 / 2 ≤ gram ((1 : ℝ) • (1 : Mat)) i i) ∧ ‖gram ((1 : ℝ) • (1 : Mat))‖ ≤ 5 ∧
      ‖tmat ((1 : ℝ) • (1 : Mat))‖ ≤ 0 ∧
      (∀ k : Fin d, (0 : ℝ) ≤ (k : ℝ) + 1 →
        1 * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 : ℝ) • (1 : Mat)) k) ∧
      EventE3 ((1 : ℝ) • (1 : Mat)) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hypotheses_consistent (d := d)
  have hT : tmat ((1 : ℝ) • (1 : Mat)) = 0 := norm_le_zero_iff.1 h3
  exact ⟨h1, h2, h3, h4, fun r r' => by rw [hT]; simp⟩

end
end B301

#print axioms B301.paper_lemma3
#print axioms B301.trace_frob_compare
#print axioms B301.trace_symA_pow
#print axioms B301.frobSq_symA_pow
#print axioms B301.paper_corollary4
#print axioms B301.hypotheses_consistent'
