/-
PARTIAL (k = 3 only). Compiles, no `sorry`.
Contents: LINK 2 (`extremiserExists_proved`). Helper names start with `lk`.
-/
import RitzK3.LinksA

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 13. LINK 2, tools: contractions and signed transport -/

/-- Hermitian contraction, through its quadratic form. -/
def LkC {n : ℕ} (M : LkM n n) : Prop := M.IsHermitian ∧ ∀ z, |lkR z (M *ᵥ z)| ≤ lkN z

theorem lk_smul_herm {n : ℕ} (t : ℝ) (E : LkM n n) (hE : E.IsHermitian) :
    ((t : ℂ) • E).IsHermitian := by
  have h2 : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  show ((t : ℂ) • E)ᴴ = (t : ℂ) • E
  rw [conjTranspose_smul, h2, hE.eq]

theorem lk_form_swap {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR s (M *ᵥ e) = lkR e (M *ᵥ s) := by
  rw [lkR_mulVec, hM.eq, lkR_comm]

theorem lk_form_add {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR (e + s) (M *ᵥ (e + s)) =
      lkR e (M *ᵥ e) + 2 * lkR e (M *ᵥ s) + lkR s (M *ᵥ s) := by
  have l : ∀ u v w : Fin n → ℂ, lkR (u + v) w = lkR u w + lkR v w := by
    intro u v w
    rw [lkR_comm (u + v) w, lkR_add, lkR_comm w u, lkR_comm w v]
  rw [mulVec_add, lkR_add, l, l, lk_form_swap M hM e s]
  ring

theorem lk_form_sub {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR (e - s) (M *ᵥ (e - s)) =
      lkR e (M *ᵥ e) - 2 * lkR e (M *ᵥ s) + lkR s (M *ᵥ s) := by
  have l : ∀ u v w : Fin n → ℂ, lkR (u - v) w = lkR u w - lkR v w := by
    intro u v w
    rw [lkR_comm (u - v) w, lkR_sub, lkR_comm w u, lkR_comm w v]
  rw [mulVec_sub, lkR_sub, l, l, lk_form_swap M hM e s]
  ring

/-- Polarisation: a Hermitian contraction as a bilinear form. -/
theorem lk_polar {n : ℕ} (M : LkM n n) (hM : LkC M) (e s : Fin n → ℂ) :
    lkR e (M *ᵥ s) ≤ (lkN e + lkN s) / 2 := by
  have h1 := (abs_le.1 (hM.2 (e + s))).2
  have h2 := (abs_le.1 (hM.2 (e - s))).1
  rw [lk_form_add M hM.1, lkN_add] at h1
  rw [lk_form_sub M hM.1, lkN_sub] at h2
  linarith

theorem lkC_neg {n : ℕ} (M : LkM n n) (hM : LkC M) : LkC (-M) := by
  refine ⟨hM.1.neg, fun z => ?_⟩
  rw [neg_mulVec, lkR_neg, abs_neg]
  exact hM.2 z

/-- The vector with the single entry `a` in place `i`. -/
theorem lk_pick {n : ℕ} (i : Fin n) (a : ℂ) (w : Fin n → ℂ) :
    lkR (fun k => if k = i then a else 0) w = (star a * w i).re := by
  have h : ∑ k, star (if k = i then a else 0) * w k = star a * w i := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  exact congrArg Complex.re h

theorem lk_pickN {n : ℕ} (i : Fin n) (a : ℂ) :
    lkN (fun k => if k = i then a else 0) = (star a * a).re := by
  have h := lk_pick i a fun k => if k = i then a else 0
  have h2 : (if i = i then a else 0) = a := if_pos rfl
  have h3 : lkN (fun k => if k = i then a else 0) = (star a * (if i = i then a else 0)).re := h
  rw [h3, h2]

theorem lk_pickM {n : ℕ} (M : LkM n n) (i j : Fin n) :
    (M *ᵥ fun k => if k = j then (1 : ℂ) else 0) i = M i j := by
  show ∑ k, M i k * (if k = j then (1 : ℂ) else 0) = M i j
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem lkC_entry {n : ℕ} (M : LkM n n) (hM : LkC M) (i j : Fin n) : ‖M i j‖ ≤ 2 := by
  have key : ∀ a : ℂ, (star a * a).re = 1 → (star a * M i j).re ≤ 1 := by
    intro a ha
    have h := lk_polar M hM (fun k => if k = i then a else 0) fun k => if k = j then (1 : ℂ) else 0
    rw [lk_pick, lk_pickN, lk_pickN, lk_pickM, ha, star_one, one_mul, Complex.one_re] at h
    linarith
  have k1 : (M i j).re ≤ 1 := by
    have h := key 1 (by simp)
    rw [star_one, one_mul] at h
    exact h
  have k2 : -(M i j).re ≤ 1 := by
    have h := key (-1) (by simp)
    rw [star_neg, star_one, neg_mul, one_mul, Complex.neg_re] at h
    exact h
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have k3 : (M i j).im ≤ 1 := by
    have h := key Complex.I (by rw [hI, neg_mul, Complex.I_mul_I, neg_neg, Complex.one_re])
    rw [hI, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h
    exact h
  have k4 : -(M i j).im ≤ 1 := by
    have h := key (-Complex.I) (by
      rw [star_neg, hI, neg_neg, mul_neg, Complex.I_mul_I, neg_neg, Complex.one_re])
    rw [star_neg, hI, neg_neg, Complex.I_mul_re] at h
    exact h
  have h1 : |(M i j).re| ≤ 1 := abs_le.2 ⟨by linarith, k1⟩
  have h2 : |(M i j).im| ≤ 1 := abs_le.2 ⟨by linarith, k3⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem lk_tr_frame {m : ℕ} (a : LkM 3 m) (H : LkM 3 3) :
    (a * aᴴ * H).trace = (aᴴ * H * a).trace := by
  rw [Matrix.mul_assoc a, trace_mul_comm a]

/-- **Signed transport**: one contraction serves all signs. -/
theorem lk_signed (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian) (e : Fin 3 → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) : ∃ M : LkM 3 3, LkC M ∧
      ∑ i : Fin 3, e i * ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) ≤
        (M * (H - K)).trace.re := by
  classical
  obtain ⟨a, ha, h1⟩ := lk_transport H K hH hK (fun _ => 1) (fun _ => one_pos)
    (Finset.univ.filter fun i => e i = 1) _ rfl
  obtain ⟨b, hb, h2⟩ := lk_transport K H hK hH (fun _ => 1) (fun _ => one_pos)
    (Finset.univ.filter fun i => ¬ e i = 1) _ rfl
  have h1' := h1 a ha ⟨1, by rw [lkD_one _ fun _ => rfl, Matrix.one_mul, Matrix.mul_one]⟩
  have h2' := h2 b hb ⟨1, by rw [lkD_one _ fun _ => rfl, Matrix.one_mul, Matrix.mul_one]⟩
  refine ⟨a * aᴴ - b * bᴴ,
    ⟨(isHermitian_mul_conjTranspose_self a).sub (isHermitian_mul_conjTranspose_self b),
      fun z => ?_⟩, ?_⟩
  · rw [sub_mulVec, lkR_sub, lk_gram, lk_gram]
    have n1 := lkN_nonneg (aᴴ *ᵥ z)
    have n2 := lkN_nonneg (bᴴ *ᵥ z)
    have b1 := lk_bessel a ha z
    have b2 := lk_bessel b hb z
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have s1 : ∑ i ∈ Finset.univ.filter (fun i => e i = 1),
        e i * ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) =
        ∑ i ∈ Finset.univ.filter (fun i => e i = 1),
          ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2, one_mul]
    have s2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ e i = 1),
        e i * ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) =
        ∑ i ∈ Finset.univ.filter (fun i => ¬ e i = 1),
          ((eigs K hK).getD (i : ℕ) 0 - (eigs H hH).getD (i : ℕ) 0) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(he i).resolve_left (Finset.mem_filter.1 hi).2]
        ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e i = 1), s1, s2,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      lk_tr_frame, lk_tr_frame, lk_tr_frame, lk_tr_frame, Complex.sub_re, Complex.sub_re,
      Complex.sub_re]
    linarith

theorem lk_sign (x : ℝ) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ |x| = e * x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, neg_one_mul]⟩

theorem lk_tr_move {d k : ℕ} (A : LkM d d) (X : LkM d k) (M : LkM k k) :
    (A * (X * M * Xᴴ)).trace = (M * (Xᴴ * A * X)).trace := by
  have h1 : A * (X * M * Xᴴ) = (A * X) * (M * Xᴴ) := by simp only [Matrix.mul_assoc]
  have h2 : (M * Xᴴ) * (A * X) = M * (Xᴴ * A * X) := by simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_comm, h2]

/-! ## 14. A crude bound with a constant that tends to 1

`F ≤ s₁τ₁ + s₂τ₂ + s₃τ₃` with `τᵢ = √(2 - 2cᵢ)`, the singular values of `X - Y`. -/

theorem lk_diag_le {n : ℕ} (a : Fin n → ℝ) (p : Fin n → ℂ) (G : ℝ)
    (h : ∀ i, p i = 0 ∨ a i ≤ G) : lkR p (lkD a *ᵥ p) ≤ G * lkN p := by
  have e : ∀ i, (lkD a *ᵥ p) i = (a i : ℂ) * p i := fun i => mulVec_diagonal _ _ i
  rw [lkR_sum, lkN_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [e i, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rcases h i with h | h
  · rw [h]
    simp
  · nlinarith [mul_le_mul_of_nonneg_right h
      (add_nonneg (sq_nonneg (p i).re) (sq_nonneg (p i).im))]

theorem lk_diag_ge {n : ℕ} (a : Fin n → ℝ) (p : Fin n → ℂ) (G : ℝ) (h : ∀ i, G ≤ a i) :
    G * lkN p ≤ lkR p (lkD a *ᵥ p) := by
  have h1 := lk_diag_le (fun i => -a i) p (-G) fun i => Or.inr (neg_le_neg (h i))
  rw [lkD_neg, neg_mulVec, lkR_neg] at h1
  linarith

theorem lk_norm_gram {d k : ℕ} (E : LkM d k) (p : Fin k → ℂ) :
    lkN (E *ᵥ p) = lkR p ((Eᴴ * E) *ᵥ p) := by
  show lkR (E *ᵥ p) (E *ᵥ p) = _
  rw [lkR_mulVec, mulVec_mulVec, lkR_comm]

/-- Weighted Bessel inequality for two orthogonal frames. -/
theorem lk_weight {d : ℕ} (E T : LkM d 3) (a b : Fin 3 → ℝ) (hE : Eᴴ * E = lkD a)
    (hT : Tᴴ * T = lkD b) (hET : Eᴴ * T = 0) (g : ℝ) (hg : 0 < g) (v : Fin d → ℂ)
    (ha : ∀ i, (Eᴴ *ᵥ v) i = 0 ∨ a i ≤ g ^ 2) (hb : ∀ i, b i ≤ 4) :
    lkN (Eᴴ *ᵥ v) / g ^ 2 + lkN (Tᴴ *ᵥ v) / 4 ≤ lkN v := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (g ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg2 : 0 < g ^ 2 := by positivity
  have hαg : α * g ^ 2 = 1 := by rw [hα]; exact inv_mul_cancel₀ hg2.ne'
  have h1 : lkR v (E *ᵥ (Eᴴ *ᵥ v)) = lkN (Eᴴ *ᵥ v) := lkR_mulVec E v _
  have h2 : lkR v (T *ᵥ (Tᴴ *ᵥ v)) = lkN (Tᴴ *ᵥ v) := lkR_mulVec T v _
  have h3 : lkN (E *ᵥ (Eᴴ *ᵥ v)) ≤ g ^ 2 * lkN (Eᴴ *ᵥ v) := by
    rw [lk_norm_gram, hE]
    exact lk_diag_le a _ _ ha
  have h4 : lkN (T *ᵥ (Tᴴ *ᵥ v)) ≤ 4 * lkN (Tᴴ *ᵥ v) := by
    rw [lk_norm_gram, hT]
    exact lk_diag_le b _ _ fun i => Or.inr (hb i)
  have h5 : lkR (E *ᵥ (Eᴴ *ᵥ v)) (T *ᵥ (Tᴴ *ᵥ v)) = 0 := by
    have h6 : Eᴴ *ᵥ (T *ᵥ (Tᴴ *ᵥ v)) = 0 := by rw [mulVec_mulVec, hET, zero_mulVec]
    have h7 : ∀ w : Fin 3 → ℂ, lkR w 0 = 0 := by
      intro w
      show (star w ⬝ᵥ (0 : Fin 3 → ℂ)).re = 0
      rw [dotProduct_zero, Complex.zero_re]
    rw [lkR_comm, lkR_mulVec, h6, lkR_comm, h7]
  have h8 := lkN_nonneg (v - ((α : ℂ) • (E *ᵥ (Eᴴ *ᵥ v)) + ((1 / 4 : ℝ) : ℂ) • (T *ᵥ (Tᴴ *ᵥ v))))
  have h9 : lkR ((α : ℂ) • (E *ᵥ (Eᴴ *ᵥ v))) (((1 / 4 : ℝ) : ℂ) • (T *ᵥ (Tᴴ *ᵥ v))) = 0 := by
    rw [lkR_smul, lkR_comm, lkR_smul, lkR_comm, h5, mul_zero, mul_zero]
  rw [lkN_sub, lkR_add, lkR_smul, lkR_smul, lkN_add, lkN_smul, lkN_smul, h9, h1, h2] at h8
  have h10 := mul_le_mul_of_nonneg_left h3 (sq_nonneg α)
  have h11 : α ^ 2 * (g ^ 2 * lkN (Eᴴ *ᵥ v)) = α * lkN (Eᴴ *ᵥ v) := by
    calc α ^ 2 * (g ^ 2 * lkN (Eᴴ *ᵥ v)) = α * (α * g ^ 2) * lkN (Eᴴ *ᵥ v) := by ring
      _ = α * lkN (Eᴴ *ᵥ v) := by rw [hαg, mul_one]
  rw [h11] at h10
  have h12 : lkN (Eᴴ *ᵥ v) / g ^ 2 = α * lkN (Eᴴ *ᵥ v) := by rw [hα, div_eq_inv_mul]
  rw [h12]
  linarith

theorem lk_sum_gram {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) :
    (X + Y)ᴴ * (X + Y) = lkD fun i => 2 + 2 * c i := by
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hX, hY, h,
    lk_cos_symm X Y c h]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.one_apply_eq, lkD_app]
    push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, lkD_ne _ hij]
    ring

theorem lk_cross_gram {d : ℕ} (X Y : LkM d 3) (c : Fin 3 → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) : (X - Y)ᴴ * (X + Y) = 0 := by
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hX, hY, h,
    lk_cos_symm X Y c h, add_comm (lkD c) 1, sub_self]

/-- Eigenvalue `j` of `X M X* - Y M Y*` is at most `g` as soon as `2 - 2 cᵢ ≤ g²` for `i ≥ j`. -/
theorem lk_crude_level {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (c : Fin 3 → ℝ) (hXY : Xᴴ * Y = lkD c) (M : LkM 3 3) (hM : LkC M)
    (hD : (X * M * Xᴴ - Y * M * Yᴴ).IsHermitian) (j : ℕ) (hj : j < d) (g : ℝ) (hg : 0 < g)
    (hgj : ∀ i : Fin 3, j ≤ (i : ℕ) → 2 - 2 * c i ≤ g ^ 2) :
    (eigs _ hD).getD j 0 ≤ g := by
  refine lk_top_le (ι := {i : Fin 3 // (i : ℕ) < j}) _ hD (fun i => lkCo (X - Y)ᴴ i.1) g j hj ?_ ?_
  · have h := Fintype.card_le_of_injective
      (fun i : {i : Fin 3 // (i : ℕ) < j} => (⟨(i.1 : ℕ), i.2⟩ : Fin j))
      (fun a b hab => Subtype.ext (Fin.ext (Fin.mk.inj_iff.1 hab)))
    rw [Fintype.card_fin] at h
    exact h
  · intro v hv
    have hv' : ∀ i : Fin 3, (i : ℕ) < j → ((X - Y)ᴴ *ᵥ v) i = 0 := fun i hi => hv ⟨i, hi⟩
    have hc1 := lk_cos_le X Y c hX hY hXY
    have hw := lk_weight (X - Y) (X + Y) _ _ (lk_diff_gram X Y c hX hY hXY)
      (lk_sum_gram X Y c hX hY hXY) (lk_cross_gram X Y c hX hY hXY) g hg v
      (fun i => by
        by_cases hi : (i : ℕ) < j
        · exact Or.inl (hv' i hi)
        · exact Or.inr (hgj i (not_lt.1 hi)))
      (fun i => by
        have := hc1 i
        show 2 + 2 * c i ≤ 4
        linarith)
    have hform : lkR v ((X * M * Xᴴ - Y * M * Yᴴ) *ᵥ v) =
        lkR ((X - Y)ᴴ *ᵥ v) (M *ᵥ ((X + Y)ᴴ *ᵥ v)) := by
      have e1 : ∀ Z : LkM d 3, lkR v ((Z * M * Zᴴ) *ᵥ v) = lkR (Zᴴ *ᵥ v) (M *ᵥ (Zᴴ *ᵥ v)) := by
        intro Z
        rw [← mulVec_mulVec, ← mulVec_mulVec, lkR_mulVec]
      have l : ∀ u w z : Fin 3 → ℂ, lkR (u - w) z = lkR u z - lkR w z := by
        intro u w z
        rw [lkR_comm (u - w) z, lkR_sub, lkR_comm z u, lkR_comm z w]
      rw [sub_mulVec, lkR_sub, e1, e1, conjTranspose_sub, conjTranspose_add, sub_mulVec,
        add_mulVec, mulVec_add, lkR_add, l, l, lk_form_swap M hM.1 (Xᴴ *ᵥ v) (Yᴴ *ᵥ v)]
      ring
    have hp := lk_polar M hM (((2 / g : ℝ) : ℂ) • ((X - Y)ᴴ *ᵥ v)) ((X + Y)ᴴ *ᵥ v)
    rw [lkR_comm, lkR_smul, lkR_comm, lkN_smul, ← hform] at hp
    have h1 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ g / 2)
    have h2 := mul_le_mul_of_nonneg_left hw hg.le
    have h3 : g / 2 * (2 / g * lkR v ((X * M * Xᴴ - Y * M * Yᴴ) *ᵥ v)) =
        lkR v ((X * M * Xᴴ - Y * M * Yᴴ) *ᵥ v) := by
      field_simp
    have h4 : g / 2 * (((2 / g) ^ 2 * lkN ((X - Y)ᴴ *ᵥ v) + lkN ((X + Y)ᴴ *ᵥ v)) / 2) =
        g * (lkN ((X - Y)ᴴ *ᵥ v) / g ^ 2 + lkN ((X + Y)ᴴ *ᵥ v) / 4) := by
      ring
    rw [h3, h4] at h1
    exact h1.trans h2

/-- `√(2 - 2cⱼ)`, continued by `0`. -/
noncomputable def lkTw (c : Fin 3 → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (2 - 2 * (if h : j < 3 then c ⟨j, h⟩ else 1))

theorem lkTw_of_lt (c : Fin 3 → ℝ) (j : ℕ) (h : j < 3) :
    lkTw c j = Real.sqrt (2 - 2 * c ⟨j, h⟩) := by
  unfold lkTw
  rw [dif_pos h]

theorem lkTw_antitone (c : Fin 3 → ℝ) (hc : Monotone c) (hc1 : ∀ i, c i ≤ 1) :
    Antitone (lkTw c) := by
  intro i j hij
  unfold lkTw
  refine Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) 2)
  by_cases hj : j < 3
  · have hi : i < 3 := hij.trans_lt hj
    rw [dif_pos hj, dif_pos hi]
    exact hc (Fin.mk_le_mk.2 hij)
  · rw [dif_neg hj]
    by_cases hi : i < 3
    · rw [dif_pos hi]
      exact hc1 _
    · rw [dif_neg hi]

theorem lk_crude_all (X Y : LkM 6 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hXY : Xᴴ * Y = lkD c) (M : LkM 3 3) (hM : LkC M)
    (hD : (X * M * Xᴴ - Y * M * Yᴴ).IsHermitian) (j : ℕ) (hj : j < 6) :
    (j < 3 → (eigs _ hD).getD j 0 ≤ lkTw c j) ∧ (3 ≤ j → (eigs _ hD).getD j 0 ≤ 0) := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  constructor
  · intro h3
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h0 : 0 ≤ lkTw c j := Real.sqrt_nonneg _
    refine lk_crude_level X Y hX hY c hXY M hM hD j hj _ (by linarith) fun i hi => ?_
    have h1 : lkTw c j ^ 2 = 2 - 2 * c ⟨j, h3⟩ := by
      rw [lkTw_of_lt c j h3]
      exact Real.sq_sqrt (by linarith [hc1 ⟨j, h3⟩])
    have h2 : c ⟨j, h3⟩ ≤ c i := hc hi
    nlinarith [mul_nonneg h0 hε.le, sq_nonneg ε]
  · intro h3
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact lk_crude_level X Y hX hY c hXY M hM hD j hj ε hε fun i hi => absurd i.2 (by omega)

theorem lk_conj_herm {d : ℕ} (X : LkM d 3) (M : LkM 3 3) (hM : M.IsHermitian) :
    (X * M * Xᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose X hM

theorem lk_crude (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hXY : Xᴴ * Y = lkD c)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTw c j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  choose e he1 he2 using fun i : Fin 3 =>
    lk_sign ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0)
  obtain ⟨M, hM, h1⟩ := lk_signed _ _ hXA hYA e he1
  have hD : (X * M * Xᴴ - Y * M * Yᴴ).IsHermitian :=
    (lk_conj_herm X M hM.1).sub (lk_conj_herm Y M hM.1)
  have hnegD : -(X * M * Xᴴ - Y * M * Yᴴ) = X * (-M) * Xᴴ - Y * (-M) * Yᴴ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hD' : (X * (-M) * Xᴴ - Y * (-M) * Yᴴ).IsHermitian :=
    (lk_conj_herm X _ hM.1.neg).sub (lk_conj_herm Y _ hM.1.neg)
  have hup := lk_crude_all X Y hX hY c hc hXY M hM hD
  have hum := lk_crude_all X Y hX hY c hc hXY (-M) (lkC_neg M hM) hD'
  have hbot : ∀ j, j < 6 → (eigs _ hD).getD (6 - 1 - j) 0 = -(eigs _ hD').getD j 0 := by
    intro j hj
    have h2 := lk_eigs_neg _ hD hD.neg j hj
    rw [lk_eigs_congr hnegD hD.neg hD'] at h2
    linarith
  have htr : (X * M * Xᴴ - Y * M * Yᴴ).trace = 0 := by
    have h2 : ∀ Z : LkM 6 3, Zᴴ * Z = 1 → (Z * M * Zᴴ).trace = M.trace := by
      intro Z hZ
      rw [trace_mul_cycle, hZ, Matrix.one_mul]
    rw [trace_sub, h2 X hX, h2 Y hY, sub_self]
  have hT := lemmaT_proved A _ hA hD 3 (by norm_num) (lkTw c) (lkTw_antitone c hc hc1)
    (fun j => Real.sqrt_nonneg _) htr
    (fun j hj => (hup j (by omega)).1 hj)
    (fun j hj => by
      rw [hbot j (by omega)]
      exact neg_le_neg ((hum j (by omega)).1 hj))
    (fun j hj hj6 => (hup j hj6).2 hj)
    (fun j hj hj6 => by
      rw [hbot j hj6]
      exact neg_nonneg.2 ((hum j hj6).2 hj))
  have hmove : (A * (X * M * Xᴴ - Y * M * Yᴴ)).trace = (M * (Xᴴ * A * X - Yᴴ * A * Y)).trace := by
    rw [Matrix.mul_sub, trace_sub, lk_tr_move, lk_tr_move, ← trace_sub, ← Matrix.mul_sub]
  rw [hmove] at hT
  refine le_trans (le_of_eq ?_) (h1.trans hT)
  unfold total
  exact Finset.sum_congr rfl fun i _ => he2 i

theorem lk_bound_tau {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    bound A X Y hA hM = ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j :=
  Finset.sum_congr rfl fun j hj => by
    rw [lk_sines_tau X Y c hc hc0 hXY hM j (Finset.mem_range.1 hj)]

/-- The ratio is at most `r` whenever `r² (1 + c₀) ≥ 2`. -/
theorem lk_crude_ratio (A : LkM 6 6) (hA : A.IsHermitian) (X Y : LkM 6 3) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (r : ℝ) (hr : 0 ≤ r)
    (h : 2 ≤ r ^ 2 * (1 + c 0)) : total A X Y hXA hYA ≤ r * bound A X Y hA hM := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  refine (lk_crude A hA X Y hX hY c hc hXY hXA hYA).trans ?_
  rw [lk_bound_tau A hA X Y c hc hc0 hXY hM, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj3 := Finset.mem_range.1 hj
  have h1 : lkTw c j ≤ r * lkTau c j := by
    rw [lkTw_of_lt c j hj3, lkTau_of_lt c j hj3]
    have h2 : c 0 ≤ c ⟨j, hj3⟩ := hc (Fin.zero_le _)
    have h3 : 0 ≤ 1 - c ⟨j, hj3⟩ := by linarith [hc1 ⟨j, hj3⟩]
    have h4 : 0 ≤ r ^ 2 * (1 + c ⟨j, hj3⟩) - 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
    have h5 : 2 - 2 * c ⟨j, hj3⟩ ≤ r ^ 2 * (1 - c ⟨j, hj3⟩ ^ 2) := by
      nlinarith [mul_nonneg h3 h4]
    have h6 := Real.sqrt_le_sqrt h5
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at h6
    exact h6
  calc spread A hA (j + 1) * lkTw c j ≤ spread A hA (j + 1) * (r * lkTau c j) :=
        mul_le_mul_of_nonneg_left h1 (sp_spread_nonneg A hA _)
    _ = r * (spread A hA (j + 1) * lkTau c j) := by ring

/-! ## 15. Diagonal coordinates: `A` diagonal, `X`, `Y` principal -/

/-- The sines. -/
noncomputable def lkS (c : Fin 3 → ℝ) (i : Fin 3) : ℝ := Real.sqrt (1 - c i ^ 2)

/-- The weights `(σ₁, σ₂, σ₃, -σ₃, -σ₂, -σ₁)`. -/
def lkW (s : Fin 3 → ℝ) : Fin 6 → ℝ := ![s 0, s 1, s 2, -s 2, -s 1, -s 0]

/-- The weights `(1, 1, 1, 0, 0, 0)`. -/
def lkP6 : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]

/-- Admissible data. -/
def LkP (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) : Prop :=
  Antitone l ∧ Monotone c ∧ (∀ i, 0 ≤ c i) ∧ Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ Xᴴ * Y = lkD c

theorem lk_hh (l : Fin 6 → ℝ) (X : LkM 6 3) : (Xᴴ * lkD l * X).IsHermitian :=
  isHermitian_conjTranspose_mul_mul X (lkD_herm l)

/-- `F`. -/
noncomputable def lkF (l : Fin 6 → ℝ) (X Y : LkM 6 3) : ℝ :=
  ∑ i : Fin 3, |(eigs _ (lk_hh l X)).getD (i : ℕ) 0 - (eigs _ (lk_hh l Y)).getD (i : ℕ) 0|

/-- `R`. -/
noncomputable def lkB (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) : ℝ := ∑ i, l i * lkW (lkS c) i

theorem lkW_sum (s : Fin 3 → ℝ) (l : Fin 6 → ℝ) : ∑ i, l i * lkW s i =
    (l 0 - l 5) * s 0 + (l 1 - l 4) * s 1 + (l 2 - l 3) * s 2 := by
  have w0 : lkW s 0 = s 0 := rfl
  have w1 : lkW s 1 = s 1 := rfl
  have w2 : lkW s 2 = s 2 := rfl
  have w3 : lkW s 3 = -s 2 := rfl
  have w4 : lkW s 4 = -s 1 := rfl
  have w5 : lkW s 5 = -s 0 := rfl
  rw [Fin.sum_univ_six, w0, w1, w2, w3, w4, w5]
  ring

theorem lk_bound_w (A : LkM 6 6) (hA : A.IsHermitian) (mu : Fin 6 → ℝ)
    (he : ∀ i : Fin 6, (eigs A hA).getD (i : ℕ) 0 = mu i) (X Y : LkM 6 3) (c : Fin 3 → ℝ)
    (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    bound A X Y hA hM = ∑ i, mu i * lkW (lkS c) i := by
  have s1 : spread A hA (0 + 1) = mu 0 - mu 5 := by
    unfold spread
    rw [if_pos (by norm_num)]
    exact congrArg₂ (· - ·) (he 0) (he 5)
  have s2 : spread A hA (1 + 1) = mu 1 - mu 4 := by
    unfold spread
    rw [if_pos (by norm_num)]
    exact congrArg₂ (· - ·) (he 1) (he 4)
  have s3 : spread A hA (2 + 1) = mu 2 - mu 3 := by
    unfold spread
    rw [if_pos (by norm_num)]
    exact congrArg₂ (· - ·) (he 2) (he 3)
  have t0 : lkTau c 0 = lkS c 0 := lkTau_of_lt c 0 (by norm_num)
  have t1 : lkTau c 1 = lkS c 1 := lkTau_of_lt c 1 (by norm_num)
  have t2 : lkTau c 2 = lkS c 2 := lkTau_of_lt c 2 (by norm_num)
  rw [lk_bound_tau A hA X Y c hc hc0 hXY hM, lkW_sum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, s1, s2, s3, t0, t1, t2,
    zero_add]

theorem lk_diag_eig (l : Fin 6 → ℝ) (hl : Antitone l) (h : (lkD l).IsHermitian) (i : Fin 6) :
    (eigs (lkD l) h).getD (i : ℕ) 0 = l i :=
  lk_eigs_of_diag (lkD l) 1 h l hl (by rw [conjTranspose_one, Matrix.mul_one])
    (by rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]) i

theorem lk_bound_B (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) (hp : LkP l c X Y)
    (hA : (lkD l).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    bound (lkD l) X Y hA hM = lkB l c :=
  lk_bound_w (lkD l) hA l (lk_diag_eig l hp.1 hA) X Y c hp.2.1 hp.2.2.1 hp.2.2.2.2.2 hM

theorem lk_total_F (l : Fin 6 → ℝ) (X Y : LkM 6 3) (hX : (Xᴴ * lkD l * X).IsHermitian)
    (hY : (Yᴴ * lkD l * Y).IsHermitian) : total (lkD l) X Y hX hY = lkF l X Y := rfl

theorem lk_rot (U : LkM 6 6) (hU : U * Uᴴ = 1) (X Y : LkM 6 3) :
    (Uᴴ * X)ᴴ * (Uᴴ * Y) = Xᴴ * Y := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU,
    Matrix.one_mul]

theorem lk_rot_form (U D : LkM 6 6) (X : LkM 6 3) :
    (Uᴴ * X)ᴴ * D * (Uᴴ * X) = Xᴴ * (U * D * Uᴴ) * X := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- It is enough to bound diagonal data in principal bases. -/
theorem lk_from_diag (L : ℝ) (h : ∀ l c X Y, LkP l c X Y → lkF l X Y ≤ L * lkB l c) :
    TotalBound 6 L := by
  intro A X Y hA hX hY hM hXX hYY
  obtain ⟨U, l, hl, hle, -, hU2, hAe⟩ := sp_diag A hA
  obtain ⟨X', Y', c, hX', hY', hXY, hc, hc0, -, eX, eY, eS⟩ := lk_principal X Y hXX hYY
  have h1 := isHermitian_conjTranspose_mul_mul X' hA
  have h2 := isHermitian_conjTranspose_mul_mul Y' hA
  have h3 := isHermitian_conjTranspose_mul_self (X'ᴴ * Y')
  have hp : LkP l c (Uᴴ * X') (Uᴴ * Y') :=
    ⟨hl, hc, hc0, (lk_rot U hU2 X' X').trans hX', (lk_rot U hU2 Y' Y').trans hY',
      (lk_rot U hU2 X' Y').trans hXY⟩
  have hf : ∀ Z : LkM 6 3, (Uᴴ * Z)ᴴ * lkD l * (Uᴴ * Z) = Zᴴ * A * Z := by
    intro Z
    rw [lk_rot_form, ← hAe]
  have ht : total A X Y hX hY = lkF l (Uᴴ * X') (Uᴴ * Y') := by
    unfold total lkF
    rw [lk_eigs_congr (hf X') (lk_hh l _) h1, lk_eigs_congr (hf Y') (lk_hh l _) h2]
    exact Finset.sum_congr rfl fun i _ => by rw [eX A hA h1 hX i i.2, eY A hA h2 hY i i.2]
  have hb : bound A X Y hA hM = lkB l c := by
    have h4 := lk_bound_w A hA l hle X' Y' c hc hc0 hXY h3
    refine Eq.trans ?_ h4
    exact Finset.sum_congr rfl fun j hj => by rw [eS h3 hM j (Finset.mem_range.1 hj)]
  rw [ht, hb]
  exact h _ _ _ _ hp

theorem lkD_affine {n : ℕ} (r s : ℝ) (a : Fin n → ℝ) :
    lkD (fun i => r * a i + s) = (r : ℂ) • lkD a + (s : ℂ) • (1 : LkM n n) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, lkD_app, Matrix.one_apply_eq,
      smul_eq_mul]
    push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, lkD_ne _ h, Matrix.one_apply_ne h,
      smul_eq_mul, mul_zero, add_zero]

theorem lk_conj_affine {n p : ℕ} (V : LkM p n) (W : LkM n p) (D : LkM n n) (r s : ℂ) :
    V * (r • D + s • (1 : LkM n n)) * W = r • (V * D * W) + s • (V * W) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]

theorem lk_eig_affine (l : Fin 6 → ℝ) (r s : ℝ) (hr : 0 ≤ r) (X : LkM 6 3) (hX : Xᴴ * X = 1)
    (i : Fin 3) : (eigs _ (lk_hh (fun j => r * l j + s) X)).getD (i : ℕ) 0 =
      r * (eigs _ (lk_hh l X)).getD (i : ℕ) 0 + s := by
  obtain ⟨U, lam, h1, h2, h3, h4, h5⟩ := sp_diag _ (lk_hh l X)
  rw [h2 i]
  refine lk_eigs_of_diag _ U _ (fun j => r * lam j + s) ?_ h4 ?_ i
  · intro a b hab
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 hab) hr) le_rfl
  · have h5' : Xᴴ * lkD l * X = U * lkD lam * Uᴴ := h5
    rw [lkD_affine r s l, lkD_affine r s lam, lk_conj_affine, lk_conj_affine, hX, h4, h5']

theorem lkF_affine (l : Fin 6 → ℝ) (r s : ℝ) (hr : 0 ≤ r) (X Y : LkM 6 3) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) : lkF (fun j => r * l j + s) X Y = r * lkF l X Y := by
  unfold lkF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lk_eig_affine l r s hr X hX i, lk_eig_affine l r s hr Y hY i]
  have h : ∀ a b : ℝ, r * a + s - (r * b + s) = r * (a - b) := fun a b => by ring
  rw [h, abs_mul, abs_of_nonneg hr]

theorem lkB_affine (l : Fin 6 → ℝ) (r s : ℝ) (c : Fin 3 → ℝ) :
    lkB (fun j => r * l j + s) c = r * lkB l c := by
  unfold lkB
  rw [lkW_sum, lkW_sum]
  ring

theorem lkS_nonneg (c : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ lkS c i := Real.sqrt_nonneg _

theorem lkB_ge (l : Fin 6 → ℝ) (hl : Antitone l) (c : Fin 3 → ℝ) :
    (l 0 - l 5) * lkS c 0 ≤ lkB l c := by
  unfold lkB
  rw [lkW_sum]
  have h1 : l 4 ≤ l 1 := hl (by decide)
  have h2 : l 3 ≤ l 2 := hl (by decide)
  have h3 := mul_nonneg (sub_nonneg.2 h1) (lkS_nonneg c 1)
  have h4 := mul_nonneg (sub_nonneg.2 h2) (lkS_nonneg c 2)
  linarith

theorem lk_ratio_F (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) (hp : LkP l c X Y) (r : ℝ)
    (hr : 0 ≤ r) (h : 2 ≤ r ^ 2 * (1 + c 0)) : lkF l X Y ≤ r * lkB l c := by
  have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  have h1 := lk_crude_ratio (lkD l) (lkD_herm l) X Y hp.2.2.2.1 hp.2.2.2.2.1 c hp.2.1 hp.2.2.1
    hp.2.2.2.2.2 (lk_hh l X) (lk_hh l Y) hM r hr h
  rw [lk_total_F, lk_bound_B l c X Y hp] at h1
  exact h1

/-- It is enough to treat `l₀ = 1`, `l₅ = 0`. -/
theorem lk_normal (L : ℝ) (h : ∀ l c X Y, LkP l c X Y → l 0 = 1 → l 5 = 0 →
    lkF l X Y ≤ L * lkB l c) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) : lkF l X Y ≤ L * lkB l c := by
  have h05 : l 5 ≤ l 0 := hp.1 (by decide)
  rcases h05.eq_or_lt with h0 | h0
  · have h1 := lk_ratio_F l c X Y hp 2 zero_le_two (by nlinarith [hp.2.2.1 0])
    have e : ∀ i j : Fin 6, i ≤ j → l i - l j = 0 := by
      intro i j hij
      have a1 : l j ≤ l i := hp.1 hij
      have a2 : l i ≤ l 0 := hp.1 (Fin.zero_le i)
      have a3 : l 5 ≤ l j := hp.1 (Fin.le_last j)
      linarith
    have hB : lkB l c = 0 := by
      unfold lkB
      rw [lkW_sum, e 0 5 (by decide), e 1 4 (by decide), e 2 3 (by decide)]
      ring
    rw [hB, mul_zero] at h1 ⊢
    exact h1
  · have hd : 0 < l 0 - l 5 := sub_pos.2 h0
    have hi : 0 < (l 0 - l 5)⁻¹ := inv_pos.2 hd
    have hm : (l 0 - l 5)⁻¹ * (l 0 - l 5) = 1 := inv_mul_cancel₀ hd.ne'
    have hp' : LkP (fun j => (l 0 - l 5)⁻¹ * l j + -((l 0 - l 5)⁻¹ * l 5)) c X Y :=
      ⟨fun a b hab => add_le_add (mul_le_mul_of_nonneg_left (hp.1 hab) hi.le) le_rfl, hp.2⟩
    have h1 := h _ c X Y hp'
      (by
        show (l 0 - l 5)⁻¹ * l 0 + -((l 0 - l 5)⁻¹ * l 5) = 1
        linarith)
      (by
        show (l 0 - l 5)⁻¹ * l 5 + -((l 0 - l 5)⁻¹ * l 5) = 0
        ring)
    rw [lkF_affine l _ _ hi.le X Y hp.2.2.2.1 hp.2.2.2.2.1, lkB_affine] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    have h3 : ∀ x : ℝ, (l 0 - l 5) * ((l 0 - l 5)⁻¹ * x) = x := fun x => by
      rw [← mul_assoc, mul_comm (l 0 - l 5), hm, one_mul]
    have h4 : (l 0 - l 5) * (L * ((l 0 - l 5)⁻¹ * lkB l c)) = L * lkB l c := by
      rw [mul_left_comm, h3]
    rw [h3, h4] at h2
    exact h2

/-! ## 16. Compactness and the maximiser -/

theorem lk_closed_all {τ : Type*} [TopologicalSpace τ] {ι : Sort*} (P : ι → τ → Prop)
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  have e : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by
    ext x
    exact Set.mem_iInter.symm
  rw [e]
  exact isClosed_iInter h

theorem lk_closed_le {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f g : Fin n → Fin n → τ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) (hg : ∀ i j, Continuous (g i j)) :
    IsClosed {x | ∀ i j, i ≤ j → f i j x ≤ g i j x} := by
  refine lk_closed_all (fun i x => ∀ j, i ≤ j → f i j x ≤ g i j x) fun i => ?_
  refine lk_closed_all (fun j x => i ≤ j → f i j x ≤ g i j x) fun j => ?_
  exact lk_closed_all (fun (_ : i ≤ j) x => f i j x ≤ g i j x) fun _ =>
    isClosed_le (hf i j) (hg i j)

theorem lk_closed_and {τ : Type*} [TopologicalSpace τ] {P Q : τ → Prop} (h1 : IsClosed {x | P x})
    (h2 : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} := h1.inter h2

theorem lk_box_mat {ι κ : Type*} (ρ : ℝ) :
    IsCompact {M : Matrix ι κ ℂ | ∀ i j, ‖M i j‖ ≤ ρ} := by
  have h : IsCompact {M : ι → κ → ℂ | ∀ i j, ‖M i j‖ ≤ ρ} := by
    have e : {M : ι → κ → ℂ | ∀ i j, ‖M i j‖ ≤ ρ} =
        Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ => Metric.closedBall (0 : ℂ) ρ := by
      ext M
      constructor
      · intro h i _ j _
        exact mem_closedBall_zero_iff.2 (h i j)
      · intro h i j
        exact mem_closedBall_zero_iff.1 (h i (Set.mem_univ i) j (Set.mem_univ j))
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact h

theorem lk_box_vec {n : ℕ} : IsCompact {a : Fin n → ℝ | ∀ i, a i ∈ Set.Icc (0 : ℝ) 1} := by
  have e : {a : Fin n → ℝ | ∀ i, a i ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    ext a
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  rw [e]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem lk_iso_entry {d k : ℕ} (X : LkM d k) (hX : Xᴴ * X = 1) (i : Fin d) (j : Fin k) :
    ‖X i j‖ ≤ 1 := by
  have h1 : lkN (fun s => X s j) = 1 := by
    rw [lk_col, hX, Matrix.one_apply_eq, Complex.one_re]
  have h2 : lkN (fun s => X s j) = ∑ s, ‖X s j‖ ^ 2 := sp_norm_dot _
  have h3 : ‖X i j‖ ^ 2 ≤ ∑ s, ‖X s j‖ ^ 2 :=
    Finset.single_le_sum (f := fun s => ‖X s j‖ ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← h2, h1] at h3
  nlinarith [norm_nonneg (X i j)]

/-- The parameter space. -/
abbrev LkT := (Fin 6 → ℝ) × (Fin 3 → ℝ) × LkM 6 3 × LkM 6 3

/-- Normalised data on which the crude ratio bound does not yet give `r`. -/
def lkK (r : ℝ) : Set LkT :=
  {p | LkP p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.1 0 = 1 ∧ p.1 5 = 0 ∧ r ^ 2 * (1 + p.2.1 0) ≤ 2}

theorem lk_cl (i : Fin 6) : Continuous fun p : LkT => p.1 i :=
  (continuous_apply i).comp continuous_fst

theorem lk_cc (i : Fin 3) : Continuous fun p : LkT => p.2.1 i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

theorem lk_cX : Continuous fun p : LkT => p.2.2.1 :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)

theorem lk_cY : Continuous fun p : LkT => p.2.2.2 :=
  continuous_snd.comp (continuous_snd.comp continuous_snd)

theorem lk_cD {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → Fin n → ℝ)
    (hf : ∀ i, Continuous fun x => f x i) : Continuous fun x => lkD (f x) :=
  Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hf i))

theorem lkK_closed (r : ℝ) : IsClosed (lkK r) := by
  have h1 : IsClosed {p : LkT | Antitone p.1} := by
    have h := lk_closed_le (fun (_ : Fin 6) j (p : LkT) => p.1 j) (fun i _ p => p.1 i)
      (fun _ j => lk_cl j) fun i _ => lk_cl i
    have e : {p : LkT | Antitone p.1} = {p : LkT | ∀ i j, i ≤ j → p.1 j ≤ p.1 i} := by
      ext p
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [e]
    exact h
  have h2 : IsClosed {p : LkT | Monotone p.2.1} := by
    have h := lk_closed_le (fun (i : Fin 3) _ (p : LkT) => p.2.1 i) (fun _ j p => p.2.1 j)
      (fun i _ => lk_cc i) fun _ j => lk_cc j
    have e : {p : LkT | Monotone p.2.1} = {p : LkT | ∀ i j, i ≤ j → p.2.1 i ≤ p.2.1 j} := by
      ext p
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [e]
    exact h
  have h3 : IsClosed {p : LkT | ∀ i, 0 ≤ p.2.1 i} :=
    lk_closed_all (fun i (p : LkT) => 0 ≤ p.2.1 i) fun i =>
      isClosed_le continuous_const (lk_cc i)
  have h4 : IsClosed {p : LkT | p.2.2.1ᴴ * p.2.2.1 = 1} :=
    isClosed_eq (lk_cX.matrix_conjTranspose.matrix_mul lk_cX) continuous_const
  have h5 : IsClosed {p : LkT | p.2.2.2ᴴ * p.2.2.2 = 1} :=
    isClosed_eq (lk_cY.matrix_conjTranspose.matrix_mul lk_cY) continuous_const
  have h6 : IsClosed {p : LkT | p.2.2.1ᴴ * p.2.2.2 = lkD p.2.1} :=
    isClosed_eq (lk_cX.matrix_conjTranspose.matrix_mul lk_cY) (lk_cD _ lk_cc)
  have h7 : IsClosed {p : LkT | p.1 0 = 1} := isClosed_eq (lk_cl 0) continuous_const
  have h8 : IsClosed {p : LkT | p.1 5 = 0} := isClosed_eq (lk_cl 5) continuous_const
  have h9 : IsClosed {p : LkT | r ^ 2 * (1 + p.2.1 0) ≤ 2} :=
    isClosed_le (continuous_const.mul (continuous_const.add (lk_cc 0))) continuous_const
  exact lk_closed_and (lk_closed_and h1 (lk_closed_and h2 (lk_closed_and h3
    (lk_closed_and h4 (lk_closed_and h5 h6))))) (lk_closed_and h7 (lk_closed_and h8 h9))

theorem lkK_compact (r : ℝ) : IsCompact (lkK r) := by
  refine (lk_box_vec.prod (lk_box_vec.prod ((lk_box_mat 1).prod (lk_box_mat 1)))).of_isClosed_subset
    (lkK_closed r) ?_
  rintro ⟨l, c, X, Y⟩ ⟨hp, h0, h5, -⟩
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp
  have h0' : l 0 = 1 := h0
  have h5' : l 5 = 0 := h5
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ⟨hc0 i, lk_cos_le X Y c hX hY hXY i⟩,
    lk_iso_entry X hX, lk_iso_entry Y hY⟩
  · have h : l 5 ≤ l i := hl (Fin.le_last i)
    exact h5'.symm.le.trans h
  · have h : l i ≤ l 0 := hl (Fin.zero_le i)
    exact h.trans h0'.le

theorem lkF_cont : Continuous fun p : LkT => lkF p.1 p.2.2.1 p.2.2.2 := by
  have hD := lk_cD (fun p : LkT => p.1) lk_cl
  refine continuous_finsetSum _ fun i _ => Continuous.abs (Continuous.sub ?_ ?_)
  · exact lk_eigs_cont (fun p : LkT => p.2.2.1ᴴ * lkD p.1 * p.2.2.1)
      ((lk_cX.matrix_conjTranspose.matrix_mul hD).matrix_mul lk_cX) (fun p => lk_hh _ _) i i.2
  · exact lk_eigs_cont (fun p : LkT => p.2.2.2ᴴ * lkD p.1 * p.2.2.2)
      ((lk_cY.matrix_conjTranspose.matrix_mul hD).matrix_mul lk_cY) (fun p => lk_hh _ _) i i.2

theorem lkB_cont : Continuous fun p : LkT => lkB p.1 p.2.1 := by
  have hs : ∀ i, Continuous fun p : LkT => lkS p.2.1 i := fun i =>
    (continuous_const.sub ((lk_cc i).pow 2)).sqrt
  have e : (fun p : LkT => lkB p.1 p.2.1) = fun p : LkT => (p.1 0 - p.1 5) * lkS p.2.1 0 +
      (p.1 1 - p.1 4) * lkS p.2.1 1 + (p.1 2 - p.1 3) * lkS p.2.1 2 :=
    funext fun p => lkW_sum (lkS p.2.1) p.1
  rw [e]
  exact ((((lk_cl 0).sub (lk_cl 5)).mul (hs 0)).add (((lk_cl 1).sub (lk_cl 4)).mul (hs 1))).add
    (((lk_cl 2).sub (lk_cl 3)).mul (hs 2))

theorem lkK_pos (r : ℝ) (hr : 1 < r) (p : LkT) (hp : p ∈ lkK r) : 0 < lkB p.1 p.2.1 := by
  obtain ⟨hP, h0, h5, h⟩ := hp
  have hc0 : 0 ≤ p.2.1 0 := hP.2.2.1 0
  have h1 : p.2.1 0 < 1 := by
    by_contra hge
    have h2 : 1 ≤ p.2.1 0 := not_lt.1 hge
    have h3 : 1 < r ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 h2)]
  have h2 : 0 < lkS p.2.1 0 := Real.sqrt_pos.2 (by
    nlinarith [mul_pos (sub_pos.2 h1) (by linarith : (0 : ℝ) < 1 + p.2.1 0)])
  have h3 := lkB_ge p.1 hP.1 p.2.1
  rw [h0, h5, sub_zero, one_mul] at h3
  exact h2.trans_le h3

/-- A continuous ratio with positive denominator attains its maximum on a compact set. -/
theorem lk_attain_gen {T : Type*} [TopologicalSpace T] (K : Set T) (hK : IsCompact K) (F B : T → ℝ)
    (hF : Continuous F) (hB : Continuous B) (hpos : ∀ p ∈ K, 0 < B p) (p₀ : T) (h₀ : p₀ ∈ K) :
    ∃ q ∈ K, ∀ p ∈ K, F p / B p ≤ F q / B q := by
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨p₀, h₀⟩
    (hF.continuousOn.div hB.continuousOn fun p hp => (hpos p hp).ne')
  exact ⟨q, hq, fun p hp => isMaxOn_iff.1 hmax p hp⟩

/-- The ratio attains its maximum on the compact set. -/
theorem lk_attain (r : ℝ) (hr : 1 < r) (p₀ : LkT) (h₀ : p₀ ∈ lkK r) :
    ∃ q ∈ lkK r, ∀ p ∈ lkK r, lkF p.1 p.2.2.1 p.2.2.2 / lkB p.1 p.2.1 ≤
      lkF q.1 q.2.2.1 q.2.2.2 / lkB q.1 q.2.1 := by
  exact lk_attain_gen (lkK r) (lkK_compact r) _ _ lkF_cont lkB_cont (lkK_pos r hr) p₀ h₀

/-- **The maximiser.** -/
theorem lk_max (hno : ¬ TotalBound 6 1) : ∃ (L : ℝ) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ)
    (X Y : LkM 6 3), 1 < L ∧ LkP l c X Y ∧ 0 < lkB l c ∧ lkF l X Y = L * lkB l c ∧
      TotalBound 6 L := by
  obtain ⟨l, c, X, Y, hp, h0, h5, hlt⟩ : ∃ l c X Y, LkP l c X Y ∧ l 0 = 1 ∧ l 5 = 0 ∧
      lkB l c < lkF l X Y := by
    by_contra h
    refine hno (lk_from_diag 1 (lk_normal 1 fun l c X Y hp h0 h5 => ?_))
    by_contra h2
    refine h ⟨l, c, X, Y, hp, h0, h5, ?_⟩
    have h3 := not_le.1 h2
    rwa [one_mul] at h3
  have hc0 := hp.2.2.1 0
  have hB0 : 0 ≤ lkB l c := by
    have h1 := lkB_ge l hp.1 c
    rw [h0, h5, sub_zero, one_mul] at h1
    exact (lkS_nonneg c 0).trans h1
  have h2B := lk_ratio_F l c X Y hp 2 zero_le_two (by nlinarith)
  have hB : 0 < lkB l c := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = lkF l X Y / lkB l c := ⟨_, rfl⟩
  have hrB : lkF l X Y = r * lkB l c := by rw [hr, div_mul_cancel₀ _ hB.ne']
  have hr1 : 1 < r := by rw [hr, one_lt_div hB]; exact hlt
  have hmem : ((l, c, X, Y) : LkT) ∈ lkK r := by
    refine ⟨hp, h0, h5, ?_⟩
    show r ^ 2 * (1 + c 0) ≤ 2
    by_contra hgt
    have hgt' := not_le.1 hgt
    have h1c : 0 < 1 + c 0 := by linarith
    have hq : 0 ≤ 2 / (1 + c 0) := by positivity
    have h1 : Real.sqrt (2 / (1 + c 0)) ^ 2 * (1 + c 0) = 2 := by
      rw [Real.sq_sqrt hq, div_mul_cancel₀ _ h1c.ne']
    have h2 := lk_ratio_F l c X Y hp _ (Real.sqrt_nonneg _) h1.ge
    rw [hrB] at h2
    have h3 : r ≤ Real.sqrt (2 / (1 + c 0)) := le_of_mul_le_mul_right h2 hB
    have h4 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ r) h3 2
    have h5 := mul_le_mul_of_nonneg_right h4 h1c.le
    linarith
  obtain ⟨q, hq, hmax⟩ := lk_attain r hr1 (l, c, X, Y) hmem
  have hqB := lkK_pos r hr1 q hq
  obtain ⟨L, hL⟩ : ∃ L, L = lkF q.1 q.2.2.1 q.2.2.2 / lkB q.1 q.2.1 := ⟨_, rfl⟩
  have hmax' : ∀ p ∈ lkK r, lkF p.1 p.2.2.1 p.2.2.2 / lkB p.1 p.2.1 ≤ L := by
    intro p hp'
    rw [hL]
    exact hmax p hp'
  have hrL : r ≤ L := by
    have h1 : lkF l X Y / lkB l c ≤ L := hmax' (l, c, X, Y) hmem
    rw [hr]
    exact h1
  refine ⟨L, q.1, q.2.1, q.2.2.1, q.2.2.2, hr1.trans_le hrL, hq.1, hqB, ?_, ?_⟩
  · rw [hL, div_mul_cancel₀ _ hqB.ne']
  · refine lk_from_diag L (lk_normal L fun l' c' X' Y' hp' h0' h5' => ?_)
    by_cases hc : r ^ 2 * (1 + c' 0) ≤ 2
    · have h1 : ((l', c', X', Y') : LkT) ∈ lkK r := ⟨hp', h0', h5', hc⟩
      have h2 : lkF l' X' Y' / lkB l' c' ≤ L := hmax' (l', c', X', Y') h1
      have h3 : 0 < lkB l' c' := lkK_pos r hr1 (l', c', X', Y') h1
      exact (div_le_iff₀ h3).1 h2
    · have h1 := lk_ratio_F l' c' X' Y' hp' r (by linarith) (not_le.1 hc).le
      have h2 : 0 ≤ lkB l' c' := by
        have h3 := lkB_ge l' hp'.1 c'
        rw [h0', h5', sub_zero, one_mul] at h3
        exact (lkS_nonneg c' 0).trans h3
      exact h1.trans (mul_le_mul_of_nonneg_right hrL h2)

/-! ## 17. First order variation of `A` at the maximiser -/

theorem lkS_antitone (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i) {i j : Fin 3}
    (hij : i ≤ j) : lkS c j ≤ lkS c i :=
  Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (hc0 i) (hc hij) 2) 1)

theorem lkW_antitone (s : Fin 3 → ℝ) (h01 : s 1 ≤ s 0) (h12 : s 2 ≤ s 1) (h2 : 0 ≤ s 2) :
    Antitone (lkW s) := by
  have h3 : -s 2 ≤ s 2 := by linarith
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i
  · exact h01
  · exact h12
  · exact h3
  · exact neg_le_neg h12
  · exact neg_le_neg h01

theorem lkP6_antitone : Antitone lkP6 := by
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i
  · exact le_refl (1 : ℝ)
  · exact le_refl (1 : ℝ)
  · exact zero_le_one' ℝ
  · exact le_refl (0 : ℝ)
  · exact le_refl (0 : ℝ)

theorem lk_tr_D {n : ℕ} (a : Fin n → ℝ) : (lkD a).trace.re = ∑ i, a i := by
  rw [trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

theorem lk_tr_diag {n : ℕ} (U : LkM n n) (hU : Uᴴ * U = 1) (a b : Fin n → ℝ) :
    ((U * lkD a * Uᴴ) * (U * lkD b * Uᴴ)).trace.re = ∑ i, a i * b i := by
  have h : (U * lkD a * Uᴴ) * (U * lkD b * Uᴴ) = U * (lkD a * lkD b) * Uᴴ := by
    calc (U * lkD a * Uᴴ) * (U * lkD b * Uᴴ) = U * lkD a * (Uᴴ * U) * lkD b * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (lkD a * lkD b) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U]
  rw [h, trace_mul_cycle, hU, Matrix.one_mul, lkD_mul, lk_tr_D]

/-- von Neumann's inequality against a diagonal matrix. -/
theorem lk_vn_left {n : ℕ} (U : LkM n n) (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) (a b : Fin n → ℝ)
    (ha : Antitone a) (hb : Antitone b) :
    (lkD a * (U * lkD b * Uᴴ)).trace.re ≤ ∑ i, a i * b i :=
  sp_trace_le (lkD a) (U * lkD b * Uᴴ) 1 U a b ha hb (by rw [conjTranspose_one, Matrix.mul_one])
    (by rw [conjTranspose_one, Matrix.mul_one]) h1 h2
    (by rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]) rfl

theorem lk_vn_right {n : ℕ} (U : LkM n n) (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) (a b : Fin n → ℝ)
    (ha : Antitone a) (hb : Antitone b) :
    ((U * lkD a * Uᴴ) * lkD b).trace.re ≤ ∑ i, a i * b i :=
  sp_trace_le (U * lkD a * Uᴴ) (lkD b) U 1 a b ha hb h1 h2
    (by rw [conjTranspose_one, Matrix.mul_one]) (by rw [conjTranspose_one, Matrix.mul_one]) rfl
    (by rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul])

theorem lk_pert (A E : LkM 6 6) (X : LkM 6 3) (t : ℝ) (M : LkM 3 3) :
    (M * (Xᴴ * A * X - Xᴴ * (A + (t : ℂ) • E) * X)).trace.re =
      -(t * (E * (X * M * Xᴴ)).trace.re) := by
  have h : Xᴴ * A * X - Xᴴ * (A + (t : ℂ) • E) * X = -((t : ℂ) • (Xᴴ * E * X)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [h, Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul, smul_eq_mul, Complex.neg_re,
    Complex.re_ofReal_mul, lk_tr_move]

theorem lk_tr_pert (A E Q : LkM 6 6) (t : ℝ) : ((A + (t : ℂ) • E) * Q).trace.re =
    (A * Q).trace.re + t * (E * Q).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]

/-- The stationarity defect. -/
noncomputable def lkPsi (L : ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3) (M N : LkM 3 3) (U : LkM 6 6) :
    LkM 6 6 := X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • (U * lkD (lkW (lkS c)) * Uᴴ)

/-- **Step `t > 0`.** Uses maximality at `A + tE`. -/
theorem lk_dir_pos (L : ℝ) (hL : 0 ≤ L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hatt : lkF l X Y = L * lkB l c) (hT : TotalBound 6 L) (E : LkM 6 6)
    (hE : E.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ∃ (M N : LkM 3 3) (U : LkM 6 6), LkC M ∧ LkC N ∧ U * Uᴴ = 1 ∧
      (E * lkPsi L c X Y M N U).trace.re ≤ 0 ∧
      0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re +
        t * (E * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re := by
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp
  have hA' : (lkD l + (t : ℂ) • E).IsHermitian := (lkD_herm l).add (lk_smul_herm t E hE)
  have hXA := isHermitian_conjTranspose_mul_mul X hA'
  have hYA := isHermitian_conjTranspose_mul_mul Y hA'
  have hM0 := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  choose e he1 he2 using fun i : Fin 3 =>
    lk_sign ((eigs _ (lk_hh l X)).getD (i : ℕ) 0 - (eigs _ (lk_hh l Y)).getD (i : ℕ) 0)
  obtain ⟨M, hM, m1⟩ := lk_signed _ _ (lk_hh l X) hXA e he1
  obtain ⟨N, hN, n1⟩ := lk_signed _ _ (lk_hh l Y) hYA (fun i => -e i) (fun i => by
    rcases he1 i with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg]))
  rw [lk_pert] at m1 n1
  have hF : lkF l X Y ≤ -(t * (E * (X * M * Xᴴ)).trace.re) + -(t * (E * (Y * N * Yᴴ)).trace.re) +
      total (lkD l + (t : ℂ) • E) X Y hXA hYA := by
    refine le_trans ?_ (add_le_add (add_le_add m1 n1) le_rfl)
    unfold lkF total
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    try beta_reduce
    rw [he2 i]
    have h1 : e i * ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0) ≤
        |(eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0| := by
      rcases he1 i with h | h
      · rw [h, one_mul]
        exact le_abs_self _
      · rw [h, neg_one_mul]
        exact neg_le_abs _
    linarith
  obtain ⟨U, mu, hmu, hmue, hU1, hU2, hAe⟩ := sp_diag _ hA'
  have hAe' : lkD l + (t : ℂ) • E = U * lkD mu * Uᴴ := hAe
  have hs01 := lkS_antitone c hc hc0 (by decide : (0 : Fin 3) ≤ 1)
  have hs12 := lkS_antitone c hc hc0 (by decide : (1 : Fin 3) ≤ 2)
  have hW := lkW_antitone (lkS c) hs01 hs12 (lkS_nonneg c 2)
  have a2 := hT _ X Y hA' hXA hYA hM0 hX hY
  have a3 : bound (lkD l + (t : ℂ) • E) X Y hA' hM0 =
      (lkD l * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re +
        t * (E * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re := by
    rw [lk_bound_w _ hA' mu hmue X Y c hc hc0 hXY hM0, ← lk_tr_diag U hU1 mu (lkW (lkS c)),
      ← hAe', lk_tr_pert]
  have a4 : (lkD l * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re ≤ lkB l c :=
    lk_vn_left U hU1 hU2 l _ hl hW
  refine ⟨M, N, U, hM, hN, hU2, ?_, ?_⟩
  · have a5 : (E * lkPsi L c X Y M N U).trace.re = (E * (X * M * Xᴴ)).trace.re +
        (E * (Y * N * Yᴴ)).trace.re - L * (E * (U * lkD (lkW (lkS c)) * Uᴴ)).trace.re := by
      unfold lkPsi
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, trace_sub, trace_add, trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
    rw [a5]
    rw [a3] at a2
    have a6 := mul_le_mul_of_nonneg_left a4 hL
    rw [hatt] at hF
    by_contra hneg
    have a7 := mul_pos ht (not_le.1 hneg)
    nlinarith
  · have b1 := lk_vn_right U hU1 hU2 mu lkP6 hmu lkP6_antitone
    rw [← lk_tr_diag U hU1 mu lkP6, ← hAe', lk_tr_pert, lk_tr_pert] at b1
    rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re]
    linarith

/-! ### The limit `t → 0` -/

theorem lkR_cont {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) (z : Fin n → ℂ) : Continuous fun x => lkR z (f x *ᵥ z) := by
  have h1 : Continuous fun x => f x *ᵥ z := hf.matrix_mulVec continuous_const
  have h2 : Continuous fun x => star z ⬝ᵥ (f x *ᵥ z) := Continuous.dotProduct continuous_const h1
  exact Complex.continuous_re.comp h2

theorem lk_conj_cont {τ : Type*} [TopologicalSpace τ] (Z : LkM 6 3) (f : τ → LkM 3 3)
    (hf : Continuous f) : Continuous fun x => Z * f x * Zᴴ := by
  have h1 : Continuous fun x => Z * f x := continuous_const.matrix_mul hf
  exact h1.matrix_mul continuous_const

theorem lkC_closed {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) : IsClosed {x | LkC (f x)} := by
  have h1 : IsClosed {x | (f x)ᴴ = f x} := isClosed_eq hf.matrix_conjTranspose hf
  have h2 : IsClosed {x | ∀ z, |lkR z (f x *ᵥ z)| ≤ lkN z} := by
    exact lk_closed_all (fun z x => |lkR z (f x *ᵥ z)| ≤ lkN z) fun z =>
      isClosed_le (lkR_cont f hf z).abs continuous_const
  exact h1.inter h2

theorem lk_trace_cont {τ : Type*} [TopologicalSpace τ] (E : LkM 6 6) (f : τ → LkM 6 6)
    (hf : Continuous f) : Continuous fun x => (E * f x).trace.re := by
  have h1 : Continuous fun x => E * f x := continuous_const.matrix_mul hf
  exact Complex.continuous_re.comp h1.matrix_trace

theorem lk_unit_entry {n : ℕ} (U : LkM n n) (hU : U * Uᴴ = 1) (i j : Fin n) : ‖U i j‖ ≤ 1 :=
  lk_iso_entry U (mul_eq_one_comm.1 hU) i j

/-- **Step `t = 0`.** -/
theorem lk_dir_zero (L : ℝ) (hL : 0 ≤ L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hatt : lkF l X Y = L * lkB l c) (hT : TotalBound 6 L) (E : LkM 6 6)
    (hE : E.IsHermitian) :
    ∃ (M N : LkM 3 3) (U : LkM 6 6), LkC M ∧ LkC N ∧ U * Uᴴ = 1 ∧
      (E * lkPsi L c X Y M N U).trace.re ≤ 0 ∧
      0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6), Z = {p |
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ LkC p.2.1 ∧ LkC p.2.2.1 ∧ p.2.2.2 * p.2.2.2ᴴ = 1 ∧
      (E * lkPsi L c X Y p.2.1 p.2.2.1 p.2.2.2).trace.re ≤ 0 ∧
      0 ≤ (lkD l * (p.2.2.2 * lkD lkP6 * p.2.2.2ᴴ - lkD lkP6)).trace.re +
        p.1 * (E * (p.2.2.2 * lkD lkP6 * p.2.2.2ᴴ - lkD lkP6)).trace.re} := ⟨_, rfl⟩
  have c1 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.1 := continuous_fst
  have c2 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.2.1 :=
    continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have cU : ∀ D : LkM 6 6, Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 =>
      p.2.2.2 * D * p.2.2.2ᴴ := fun D =>
    (c4.matrix_mul continuous_const).matrix_mul c4.matrix_conjTranspose
  have cPsi : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 =>
      lkPsi L c X Y p.2.1 p.2.2.1 p.2.2.2 :=
    ((lk_conj_cont X _ c2).add (lk_conj_cont Y _ c3)).sub
      ((cU (lkD (lkW (lkS c)))).const_smul (L : ℂ))
  have cPi : Continuous fun p : ℝ × LkM 3 3 × LkM 3 3 × LkM 6 6 =>
      p.2.2.2 * lkD lkP6 * p.2.2.2ᴴ - lkD lkP6 := (cU (lkD lkP6)).sub continuous_const
  have hclosed : IsClosed Z := by
    rw [hZ]
    exact lk_closed_and (isClosed_Icc.preimage c1) (lk_closed_and (lkC_closed _ c2)
      (lk_closed_and (lkC_closed _ c3) (lk_closed_and
        (isClosed_eq (c4.matrix_mul c4.matrix_conjTranspose) continuous_const)
        (lk_closed_and (isClosed_le (lk_trace_cont E _ cPsi) continuous_const)
          (isClosed_le continuous_const ((lk_trace_cont (lkD l) _ cPi).add
            (c1.mul (lk_trace_cont E _ cPi))))))))
  have hcomp : IsCompact Z := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((lk_box_mat 2).prod
      ((lk_box_mat 2).prod (lk_box_mat 1)))).of_isClosed_subset hclosed ?_
    rw [hZ]
    rintro ⟨t, M, N, U⟩ ⟨h1, h2, h3, h4, -, -⟩
    exact ⟨h1, lkC_entry M h2, lkC_entry N h3, lk_unit_entry U h4⟩
  have hTc : IsClosed (Prod.fst '' Z) := (hcomp.image continuous_fst).isClosed
  have hmem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Prod.fst '' Z := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    obtain ⟨M, N, U, h1, h2, h3, h4, h5⟩ :=
      lk_dir_pos L hL l c X Y hp hatt hT E hE _ (one_div_pos.2 hn)
    refine ⟨(1 / ((n : ℝ) + 1), M, N, U), ?_, rfl⟩
    rw [hZ]
    exact ⟨⟨(one_div_pos.2 hn).le, hn1⟩, h1, h2, h3, h4, h5⟩
  have h0 : (0 : ℝ) ∈ Prod.fst '' Z :=
    hTc.mem_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Eventually.of_forall hmem)
  obtain ⟨⟨t, M, N, U⟩, hq, ht⟩ := h0
  have ht' : t = 0 := ht
  subst ht'
  rw [hZ] at hq
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hq
  refine ⟨M, N, U, h1, h2, h3, h4, ?_⟩
  have h6 : 0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re +
      0 * (E * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re := h5
  rw [zero_mul, add_zero] at h6
  exact h6

/-! ## 18. A gap `λ₃ > λ₄` splits the limit frame into blocks -/

theorem lk_gap_real (l a : Fin 6 → ℝ) (hl : Antitone l) (hgap : l 3 < l 2) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) (hs : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = 3)
    (h : l 0 + l 1 + l 2 ≤
      l 0 * a 0 + l 1 * a 1 + l 2 * a 2 + l 3 * a 3 + l 4 * a 4 + l 5 * a 5) :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (l 2 + l 3) / 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (l 2 - l 3) / 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  have l01 : l 1 ≤ l 0 := hl (by decide)
  have l12 : l 2 ≤ l 1 := hl (by decide)
  have l34 : l 4 ≤ l 3 := hl (by decide)
  have l45 : l 5 ≤ l 4 := hl (by decide)
  have q0 := mul_nonneg (by linarith : 0 ≤ l 0 - m - k) (sub_nonneg.2 (h1 0))
  have q1 := mul_nonneg (by linarith : 0 ≤ l 1 - m - k) (sub_nonneg.2 (h1 1))
  have q2 := mul_nonneg (by linarith : 0 ≤ l 2 - m - k) (sub_nonneg.2 (h1 2))
  have q3 := mul_nonneg (by linarith : 0 ≤ m - k - l 3) (h0 3)
  have q4 := mul_nonneg (by linarith : 0 ≤ m - k - l 4) (h0 4)
  have q5 := mul_nonneg (by linarith : 0 ≤ m - k - l 5) (h0 5)
  have hs' := congrArg (fun x => m * x) hs
  have hs2 : m * (a 0 + a 1 + a 2 + a 3 + a 4 + a 5) = m * 3 := hs'
  have hkk : k * ((1 - a 0) + (1 - a 1) + (1 - a 2) + a 3 + a 4 + a 5) ≤ 0 := by
    clear hm hk hs'
    nlinarith [q0, q1, q2, q3, q4, q5, hs2, h]
  have hz : (1 - a 0) + (1 - a 1) + (1 - a 2) + a 3 + a 4 + a 5 ≤ 0 := by
    by_contra hne
    have := mul_pos hk0 (not_le.1 hne)
    linarith
  have b0 := h1 0
  have b1 := h1 1
  have b2 := h1 2
  have b3 := h0 3
  have b4 := h0 4
  have b5 := h0 5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem lk_sq_zero (x y z : ℂ) (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have k : ∀ w : ℂ, ‖w‖ ^ 2 ≤ 0 → w = 0 := fun w hw =>
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hw (sq_nonneg _)))
  have hx := sq_nonneg ‖x‖
  have hy := sq_nonneg ‖y‖
  have hz := sq_nonneg ‖z‖
  exact ⟨k x (by linarith), k y (by linarith), k z (by linarith)⟩

theorem lk_block (l : Fin 6 → ℝ) (hl : Antitone l) (hgap : l 3 < l 2) (U : LkM 6 6)
    (hU : U * Uᴴ = 1) (h : 0 ≤ (lkD l * (U * lkD lkP6 * Uᴴ - lkD lkP6)).trace.re) :
    (∀ i j : Fin 6, (i : ℕ) < 3 → 3 ≤ (j : ℕ) → U i j = 0) ∧
      ∀ i j : Fin 6, 3 ≤ (i : ℕ) → (j : ℕ) < 3 → U i j = 0 := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  obtain ⟨a, ha⟩ : ∃ a : Fin 6 → ℝ, ∀ i, a i = ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 :=
    ⟨_, fun i => rfl⟩
  have hrow : ∀ i, a i + (‖U i 3‖ ^ 2 + ‖U i 4‖ ^ 2 + ‖U i 5‖ ^ 2) = 1 := by
    intro i
    have h1 := sp_row_sum U hU i
    rw [Fin.sum_univ_six] at h1
    rw [ha i]
    linarith
  have hcol : ∀ j, ‖U 0 j‖ ^ 2 + ‖U 1 j‖ ^ 2 + ‖U 2 j‖ ^ 2 + ‖U 3 j‖ ^ 2 + ‖U 4 j‖ ^ 2 +
      ‖U 5 j‖ ^ 2 = 1 := by
    intro j
    have h1 := sp_row_sum Uᴴ (by rw [conjTranspose_conjTranspose]; exact hU') j
    have h2 : ∀ i, ‖Uᴴ j i‖ = ‖U i j‖ := fun i => by rw [conjTranspose_apply, norm_star]
    rw [Fin.sum_univ_six, h2, h2, h2, h2, h2, h2] at h1
    exact h1
  have t1 : (lkD l * (U * lkD lkP6 * Uᴴ)).trace.re = ∑ i, l i * a i := by
    have h1 : lkD l * (U * lkD lkP6 * Uᴴ) = lkD l * U * lkD lkP6 * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1]
    refine (sp_trace_entries U l lkP6).trans (Finset.sum_congr rfl fun i _ => ?_)
    have p0 : lkP6 0 = 1 := rfl
    have p1 : lkP6 1 = 1 := rfl
    have p2 : lkP6 2 = 1 := rfl
    have p3 : lkP6 3 = 0 := rfl
    have p4 : lkP6 4 = 0 := rfl
    have p5 : lkP6 5 = 0 := rfl
    rw [Fin.sum_univ_six, p0, p1, p2, p3, p4, p5, ha i]
    ring
  have t2 : (lkD l * lkD lkP6).trace.re = l 0 + l 1 + l 2 := by
    have p0 : lkP6 0 = 1 := rfl
    have p1 : lkP6 1 = 1 := rfl
    have p2 : lkP6 2 = 1 := rfl
    have p3 : lkP6 3 = 0 := rfl
    have p4 : lkP6 4 = 0 := rfl
    have p5 : lkP6 5 = 0 := rfl
    rw [lkD_mul, lk_tr_D, Fin.sum_univ_six, p0, p1, p2, p3, p4, p5]
    ring
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, t1, t2, Fin.sum_univ_six] at h
  have hs : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = 3 := by
    rw [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5]
    linarith [hcol 0, hcol 1, hcol 2]
  have hn : ∀ x y z : ℂ, 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := fun x y z => by positivity
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := lk_gap_real l a hl hgap
    (fun i => by rw [ha i]; exact hn _ _ _)
    (fun i => by linarith [hrow i, hn (U i 3) (U i 4) (U i 5)]) hs (by linarith)
  have hi : ∀ i : Fin 6, (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 ∨
      (i : ℕ) = 5 := fun i => by
    have := i.2
    omega
  have hup : ∀ i : Fin 6, (i : ℕ) < 3 → a i = 1 := by
    intro i h3
    rcases hi i with h4 | h4 | h4 | h4 | h4 | h4
    · obtain rfl : i = 0 := Fin.ext h4
      exact e0
    · obtain rfl : i = 1 := Fin.ext h4
      exact e1
    · obtain rfl : i = 2 := Fin.ext h4
      exact e2
    all_goals exact absurd h3 (by omega)
  have hlo : ∀ i : Fin 6, 3 ≤ (i : ℕ) → a i = 0 := by
    intro i h3
    rcases hi i with h4 | h4 | h4 | h4 | h4 | h4
    · exact absurd h3 (by omega)
    · exact absurd h3 (by omega)
    · exact absurd h3 (by omega)
    · obtain rfl : i = 3 := Fin.ext h4
      exact e3
    · obtain rfl : i = 4 := Fin.ext h4
      exact e4
    · obtain rfl : i = 5 := Fin.ext h4
      exact e5
  constructor
  · intro i j h3 h4
    have h5 := hrow i
    rw [hup i h3] at h5
    obtain ⟨z3, z4, z5⟩ := lk_sq_zero (U i 3) (U i 4) (U i 5) (by linarith)
    rcases hi j with h6 | h6 | h6 | h6 | h6 | h6
    · exact absurd h4 (by omega)
    · exact absurd h4 (by omega)
    · exact absurd h4 (by omega)
    · obtain rfl : j = 3 := Fin.ext h6
      exact z3
    · obtain rfl : j = 4 := Fin.ext h6
      exact z4
    · obtain rfl : j = 5 := Fin.ext h6
      exact z5
  · intro i j h3 h4
    have h5 := ha i
    rw [hlo i h3] at h5
    obtain ⟨z0, z1, z2⟩ := lk_sq_zero (U i 0) (U i 1) (U i 2) h5.symm
    rcases hi j with h6 | h6 | h6 | h6 | h6 | h6
    · obtain rfl : j = 0 := Fin.ext h6
      exact z0
    · obtain rfl : j = 1 := Fin.ext h6
      exact z1
    · obtain rfl : j = 2 := Fin.ext h6
      exact z2
    all_goals exact absurd h4 (by omega)

/-! ### Block diagonal 6 x 6 matrices -/

/-- `Fin 6` as two blocks. -/
def lkE : Fin 6 ≃ Fin 3 ⊕ Fin 3 := (finSumFinEquiv (m := 3) (n := 3)).symm

theorem lkE_inl (a : Fin 3) : ((lkE.symm (Sum.inl a) : Fin 6) : ℕ) = a := rfl

theorem lkE_inr (a : Fin 3) : ((lkE.symm (Sum.inr a) : Fin 6) : ℕ) = 3 + a := rfl

/-- `G₁ ⊕ G₂`. -/
def lkUp (G₁ G₂ : LkM 3 3) : LkM 6 6 := (fromBlocks G₁ 0 0 G₂).submatrix lkE lkE

theorem lkUp_mul (A B C D : LkM 3 3) : lkUp A B * lkUp C D = lkUp (A * C) (B * D) := by
  unfold lkUp
  have h : (fromBlocks A 0 0 B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromBlocks C 0 0 D : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) =
      fromBlocks (A * C) 0 0 (B * D) := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [submatrix_mul_equiv, h]

theorem lkUp_star (A B : LkM 3 3) : (lkUp A B)ᴴ = lkUp Aᴴ Bᴴ := by
  unfold lkUp
  rw [conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero]

theorem lkUp_one : lkUp 1 1 = 1 := by
  unfold lkUp
  rw [fromBlocks_one, submatrix_one_equiv]

theorem lkUp_inj {A B C D : LkM 3 3} (h : lkUp A B = lkUp C D) : A = C ∧ B = D := by
  have e : ∀ (G₁ G₂ : LkM 3 3) (a b : Fin 3 ⊕ Fin 3),
      lkUp G₁ G₂ (lkE.symm a) (lkE.symm b) = fromBlocks G₁ 0 0 G₂ a b := by
    intro G₁ G₂ a b
    show fromBlocks G₁ 0 0 G₂ (lkE (lkE.symm a)) (lkE (lkE.symm b)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · ext i j
    have h1 := e A B (Sum.inl i) (Sum.inl j)
    rw [h, e] at h1
    exact h1.symm
  · ext i j
    have h1 := e A B (Sum.inr i) (Sum.inr j)
    rw [h, e] at h1
    exact h1.symm

theorem lkUp_of (U : LkM 6 6) (h1 : ∀ i j : Fin 6, (i : ℕ) < 3 → 3 ≤ (j : ℕ) → U i j = 0)
    (h2 : ∀ i j : Fin 6, 3 ≤ (i : ℕ) → (j : ℕ) < 3 → U i j = 0) :
    ∃ V₁ V₂ : LkM 3 3, U = lkUp V₁ V₂ := by
  refine ⟨Matrix.of fun a b => U (lkE.symm (Sum.inl a)) (lkE.symm (Sum.inl b)),
    Matrix.of fun a b => U (lkE.symm (Sum.inr a)) (lkE.symm (Sum.inr b)), ?_⟩
  ext i j
  obtain ⟨a, rfl⟩ := lkE.symm.surjective i
  obtain ⟨b, rfl⟩ := lkE.symm.surjective j
  unfold lkUp
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases a with a | a
  · rcases b with b | b
    · rfl
    · exact h1 _ _ (by rw [lkE_inl]; exact a.2) (by rw [lkE_inr]; omega)
  · rcases b with b | b
    · exact h2 _ _ (by rw [lkE_inr]; omega) (by rw [lkE_inl]; exact b.2)
    · rfl

theorem lkUp_W (s : Fin 3 → ℝ) :
    lkD (lkW s) = lkUp (lkD s) (lkD fun i => -s (Fin.rev i)) := by
  unfold lkUp
  rw [fromBlocks_diagonal, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Constraints on the two spectral blocks. -/
def LkG (lo hi tr : ℝ) (G : LkM 3 3) : Prop :=
  G.IsHermitian ∧ (∀ z, lo * lkN z ≤ lkR z (G *ᵥ z)) ∧ (∀ z, lkR z (G *ᵥ z) ≤ hi * lkN z) ∧
    G.trace = (tr : ℂ)

theorem lkG_of (lo hi tr : ℝ) (V : LkM 3 3) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (a : Fin 3 → ℝ)
    (hlo : ∀ i, lo ≤ a i) (hhi : ∀ i, a i ≤ hi) (htr : ∑ i, a i = tr) :
    LkG lo hi tr (V * lkD a * Vᴴ) := by
  have hf : ∀ z, lkR z ((V * lkD a * Vᴴ) *ᵥ z) = lkR (Vᴴ *ᵥ z) (lkD a *ᵥ (Vᴴ *ᵥ z)) := by
    intro z
    rw [← mulVec_mulVec, ← mulVec_mulVec, lkR_mulVec]
  have hn : ∀ z, lkN (Vᴴ *ᵥ z) = lkN z := fun z =>
    lk_iso Vᴴ (by rw [conjTranspose_conjTranspose]; exact h2) z
  refine ⟨isHermitian_mul_mul_conjTranspose V (lkD_herm a), fun z => ?_, fun z => ?_, ?_⟩
  · rw [hf, ← hn z]
    exact lk_diag_ge a _ lo hlo
  · rw [hf, ← hn z]
    exact lk_diag_le a _ hi fun i => Or.inr (hhi i)
  · rw [trace_mul_cycle, h1, Matrix.one_mul, trace_diagonal, ← htr, Complex.ofReal_sum]

theorem lkG_C (lo hi tr : ℝ) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (G : LkM 3 3) (hG : LkG lo hi tr G) :
    LkC G := by
  refine ⟨hG.1, fun z => ?_⟩
  have hn := lkN_nonneg z
  have a1 := hG.2.1 z
  have a2 := hG.2.2.1 z
  have a3 := mul_nonneg h0 hn
  have a4 := mul_le_mul_of_nonneg_right h1 hn
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## 19. Separation: the point of least norm -/

theorem lk_fro {n : ℕ} (z : LkM n n) (hz : z.IsHermitian) :
    (z * z).trace.re = ∑ j, lkN fun s => z s j := by
  have h : z * z = zᴴ * z := by rw [hz.eq]
  rw [h, Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (lk_col z j).symm

/-- The one-variable inequality behind the least norm argument. -/
theorem lk_min_real (f g b : ℝ) (hf : 0 < f) (hg : 0 ≤ g) (hb : b ≤ 0)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f ≤ f + 2 * t * (b - f) + t ^ 2 * g) : False := by
  have hs : 0 < f + g := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = f / (f + g) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos hf hs
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hs]; linarith
  have hts : t * (f + g) = f := by rw [ht, div_mul_cancel₀ _ hs.ne']
  have hm := h t ht0.le ht1
  have p1 : t * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hb
  have p2 : 0 < t * f := mul_pos ht0 hf
  have p3 : t * (t * (f + g)) = t * f := by rw [hts]
  have p4 : 0 ≤ t ^ 2 * f := mul_nonneg (sq_nonneg t) hf.le
  linarith

/-- A compact convex set of Hermitian matrices that meets every half space `tr (E z) ≤ 0`
contains `0`. -/
theorem lk_sep {n : ℕ} (S : Set (LkM n n)) (hS : IsCompact S) (hne : S.Nonempty)
    (hH : ∀ z ∈ S, z.IsHermitian)
    (hconv : ∀ z ∈ S, ∀ w ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → z + (t : ℂ) • (w - z) ∈ S)
    (hdir : ∀ E : LkM n n, E.IsHermitian → ∃ z ∈ S, (E * z).trace.re ≤ 0) :
    (0 : LkM n n) ∈ S := by
  have hcont : Continuous fun z : LkM n n => (z * z).trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_mul continuous_id).matrix_trace
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  obtain ⟨w, hw, hzw⟩ := hdir z (hH z hz)
  have f0 : 0 ≤ (z * z).trace.re := by
    rw [lk_fro z (hH z hz)]
    exact Finset.sum_nonneg fun j _ => lkN_nonneg _
  have g0 : 0 ≤ ((w - z) * (w - z)).trace.re := by
    rw [lk_fro (w - z) ((hH w hw).sub (hH z hz))]
    exact Finset.sum_nonneg fun j _ => lkN_nonneg _
  have hexp : ∀ t : ℝ, ((z + (t : ℂ) • (w - z)) * (z + (t : ℂ) • (w - z))).trace.re =
      (z * z).trace.re + 2 * t * ((z * w).trace.re - (z * z).trace.re) +
        t ^ 2 * ((w - z) * (w - z)).trace.re := by
    intro t
    have hc : ((w - z) * z).trace = (z * (w - z)).trace := trace_mul_comm _ _
    have he : (z * (w - z)).trace.re = (z * w).trace.re - (z * z).trace.re := by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [hc, he]
    ring
  have f1 : (z * z).trace.re = 0 := by
    by_contra hne0
    refine lk_min_real _ _ _ (lt_of_le_of_ne f0 (Ne.symm hne0)) g0 hzw fun t ht0 ht1 => ?_
    rw [← hexp t]
    exact isMinOn_iff.1 hmin _ (hconv z hz w hw t ht0 ht1)
  have hcol : ∀ j, (fun s => z s j) = 0 := by
    intro j
    have h1 := Finset.single_le_sum (f := fun j => lkN fun s => z s j)
      (fun j _ => lkN_nonneg _) (Finset.mem_univ j)
    have h2 : lkN (fun s => z s j) ≤ ∑ j, lkN fun s => z s j := h1
    rw [← lk_fro z (hH z hz), f1] at h2
    exact lkN_eq_zero _ h2
  have hz0 : z = 0 := by
    ext s j
    exact congrFun (hcol j) s
  rw [← hz0]
  exact hz

theorem lk_form_conv (M M' : LkM 3 3) (t : ℝ) (z : Fin 3 → ℂ) :
    lkR z ((M + (t : ℂ) • (M' - M)) *ᵥ z) =
      lkR z (M *ᵥ z) + t * (lkR z (M' *ᵥ z) - lkR z (M *ᵥ z)) := by
  rw [add_mulVec, smul_mulVec, sub_mulVec, lkR_add, lkR_smul, lkR_sub]

theorem lk_mid (a b lo hi t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (a1 : lo ≤ a) (a2 : a ≤ hi)
    (b1 : lo ≤ b) (b2 : b ≤ hi) : lo ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ hi := by
  have h2 : 0 ≤ 1 - t := sub_nonneg.2 h1
  constructor
  · nlinarith [mul_nonneg h2 (sub_nonneg.2 a1), mul_nonneg h0 (sub_nonneg.2 b1)]
  · nlinarith [mul_nonneg h2 (sub_nonneg.2 a2), mul_nonneg h0 (sub_nonneg.2 b2)]

theorem lkC_conv (M M' : LkM 3 3) (h : LkC M) (h' : LkC M') (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    LkC (M + (t : ℂ) • (M' - M)) := by
  refine ⟨h.1.add (lk_smul_herm t _ (h'.1.sub h.1)), fun z => ?_⟩
  rw [lk_form_conv]
  have a := abs_le.1 (h.2 z)
  have b := abs_le.1 (h'.2 z)
  exact abs_le.2 (lk_mid _ _ _ _ t h0 h1 a.1 a.2 b.1 b.2)

theorem lkG_conv (lo hi tr : ℝ) (M M' : LkM 3 3) (h : LkG lo hi tr M) (h' : LkG lo hi tr M')
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : LkG lo hi tr (M + (t : ℂ) • (M' - M)) := by
  refine ⟨h.1.add (lk_smul_herm t _ (h'.1.sub h.1)), fun z => ?_, fun z => ?_, ?_⟩
  · rw [lk_form_conv]
    exact (lk_mid _ _ _ _ t h0 h1 (h.2.1 z) (h.2.2.1 z) (h'.2.1 z) (h'.2.2.1 z)).1
  · rw [lk_form_conv]
    exact (lk_mid _ _ _ _ t h0 h1 (h.2.1 z) (h.2.2.1 z) (h'.2.1 z) (h'.2.2.1 z)).2
  · rw [trace_add, trace_smul, trace_sub, h.2.2.2, h'.2.2.2, sub_self, smul_zero, add_zero]

/-! ## 20. The determinant step -/

theorem lk_spec (M : LkM 3 3) (hM : M.IsHermitian) : ∃ lam : Fin 3 → ℝ,
    (∀ i, ∃ z, lkN z = 1 ∧ lkR z (M *ᵥ z) = lam i) ∧ M.det = ((∏ i, lam i : ℝ) : ℂ) ∧
      M.trace.re = ∑ i, lam i := by
  obtain ⟨U, lam, -, -, h3, h4, h5⟩ := sp_diag M hM
  have h5' : M = U * lkD lam * Uᴴ := h5
  refine ⟨lam, fun i => ⟨fun s => U s i, ?_, ?_⟩, ?_, ?_⟩
  · rw [lk_col, h3, Matrix.one_apply_eq, Complex.one_re]
  · have h6 : M * U = U * lkD lam := by
      rw [h5', Matrix.mul_assoc, h3, Matrix.mul_one]
    have h7 : M *ᵥ (fun s => U s i) = (lam i : ℂ) • fun s => U s i := by
      funext s
      have h8 : (M * U) s i = U s i * (lam i : ℂ) := by
        rw [h6]
        exact mul_diagonal _ _ _ _
      show (M * U) s i = (lam i : ℂ) * U s i
      rw [h8, mul_comm]
    have h9 : lkR (fun s => U s i) (fun s => U s i) = 1 := by
      have h10 := lk_col U i
      rw [h3, Matrix.one_apply_eq, Complex.one_re] at h10
      exact h10
    rw [h7, lkR_smul, h9, mul_one]
  · rw [h5', det_mul, det_mul, mul_right_comm, ← det_mul, h4, det_one, one_mul, det_diagonal,
      Complex.ofReal_prod]
  · rw [h5', trace_mul_cycle, h3, Matrix.one_mul, lk_tr_D]

theorem lk_det_C (M : LkM 3 3) (hM : LkC M) : ‖M.det‖ ≤ 1 := by
  obtain ⟨lam, h1, h2, -⟩ := lk_spec M hM.1
  have h3 : ∀ i, |lam i| ≤ 1 := by
    intro i
    obtain ⟨z, hz, hz2⟩ := h1 i
    have h4 := hM.2 z
    rw [hz2, hz] at h4
    exact h4
  rw [h2, Complex.norm_real, Real.norm_eq_abs, Fin.prod_univ_three, abs_mul, abs_mul]
  have h4 : |lam 0| * |lam 1| ≤ 1 := by
    nlinarith [h3 0, h3 1, abs_nonneg (lam 0), abs_nonneg (lam 1)]
  nlinarith [h3 2, abs_nonneg (lam 2), mul_nonneg (abs_nonneg (lam 0)) (abs_nonneg (lam 1))]

theorem lk_det_G (s : Fin 3 → ℝ) (h2 : 0 ≤ s 2) (h12 : s 2 ≤ s 1) (h01 : s 1 ≤ s 0)
    (G : LkM 3 3) (hG : LkG (s 2) (s 0) (s 0 + s 1 + s 2) G) :
    s 0 * s 1 * s 2 ≤ ‖G.det‖ := by
  obtain ⟨lam, h3, h4, h5⟩ := lk_spec G hG.1
  have h6 : ∀ i, s 2 ≤ lam i ∧ lam i ≤ s 0 := by
    intro i
    obtain ⟨z, hz, hz2⟩ := h3 i
    have a1 := hG.2.1 z
    have a2 := hG.2.2.1 z
    rw [hz2, hz, mul_one] at a1 a2
    exact ⟨a1, a2⟩
  rw [hG.2.2.2, Complex.ofReal_re, Fin.sum_univ_three] at h5
  have h7 := prod_three_ge (s 0) (s 1) (s 2) (lam 0) (lam 1) (lam 2) h2 h12 h01 (h6 0).1 (h6 0).2
    (h6 1).1 (h6 1).2 (h6 2).1 (h6 2).2 h5.symm
  rw [h4, Complex.norm_real, Real.norm_eq_abs, Fin.prod_univ_three]
  exact h7.trans (le_abs_self _)

theorem lk_det_up (A B : LkM 3 3) : (lkUp A B).det = A.det * B.det := by
  unfold lkUp
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

/-- `[X Y]` as a square matrix. -/
def lkJoin (X Y : LkM 6 3) : LkM 6 6 := (fromCols X Y).submatrix id lkE

theorem lk_join_mul (X Y : LkM 6 3) (M N : LkM 3 3) :
    lkJoin X Y * lkUp M N * (lkJoin X Y)ᴴ = X * M * Xᴴ + Y * N * Yᴴ := by
  unfold lkJoin lkUp
  have h : (fromCols X Y : Matrix (Fin 6) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromBlocks M 0 0 N : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
      (fromRows Xᴴ Yᴴ : Matrix (Fin 3 ⊕ Fin 3) (Fin 6) ℂ) = X * M * Xᴴ + Y * N * Yᴴ := by
    simp only [fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, zero_add]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, h, submatrix_id_id]

theorem lk_join_det (X Y : LkM 6 3) (c : Fin 3 → ℝ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) :
    ((lkJoin X Y)ᴴ * lkJoin X Y).det = ((∏ i, (1 - c i * c i) : ℝ) : ℂ) := by
  have h1 : (lkJoin X Y)ᴴ * lkJoin X Y =
      (fromBlocks 1 (lkD c) (lkD c) 1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ).submatrix
        lkE lkE := by
    unfold lkJoin
    have h : (fromRows Xᴴ Yᴴ : Matrix (Fin 3 ⊕ Fin 3) (Fin 6) ℂ) *
        (fromCols X Y : Matrix (Fin 6) (Fin 3 ⊕ Fin 3) ℂ) = fromBlocks 1 (lkD c) (lkD c) 1 := by
      rw [fromRows_mul_fromCols, hX, hY, hXY, lk_cos_symm X Y c hXY]
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, h]
  have h2 : (1 : LkM 3 3) - lkD c * lkD c = lkD fun i => 1 - c i * c i := by
    rw [lkD_mul]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, lkD_app]
      push_cast
      ring
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, lkD_ne _ hij]
      ring
  rw [h1, det_submatrix_equiv_self, det_fromBlocks_one₁₁, h2, det_diagonal, Complex.ofReal_prod]

theorem lk_det_contra (L : ℝ) (hL : 1 < L) (c : Fin 3 → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hs2 : 0 < lkS c 2) (X Y : LkM 6 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (hXY : Xᴴ * Y = lkD c) (M N G₁ G₂ : LkM 3 3)
    (hM : LkC M) (hN : LkC N)
    (h1 : LkG (lkS c 2) (lkS c 0) (lkS c 0 + lkS c 1 + lkS c 2) G₁)
    (h2 : LkG (lkS c 2) (lkS c 0) (lkS c 0 + lkS c 1 + lkS c 2) G₂)
    (h0 : X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • lkUp G₁ (-G₂) = 0) : False := by
  have hs01 := lkS_antitone c hc hc0 (by decide : (0 : Fin 3) ≤ 1)
  have hs12 := lkS_antitone c hc hc0 (by decide : (1 : Fin 3) ≤ 2)
  have g1 := lk_det_G (lkS c) hs2.le hs12 hs01 G₁ h1
  have g2 := lk_det_G (lkS c) hs2.le hs12 hs01 G₂ h2
  have hP : 0 < lkS c 0 * lkS c 1 * lkS c 2 :=
    mul_pos (mul_pos (hs2.trans_le (hs12.trans hs01)) (hs2.trans_le hs12)) hs2
  have hsq : ∀ i, lkS c i ^ 2 = 1 - c i * c i := by
    intro i
    have h3 : 0 ≤ 1 - c i ^ 2 := by nlinarith [hc0 i, hc1 i]
    have h4 : lkS c i ^ 2 = 1 - c i ^ 2 := Real.sq_sqrt h3
    rw [h4]
    ring
  have hprod : ∏ i, (1 - c i * c i) = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by
    rw [Fin.prod_univ_three, ← hsq 0, ← hsq 1, ← hsq 2]
    ring
  have hD := sub_eq_zero.1 h0
  rw [← lk_join_mul] at hD
  have hdet := congrArg (fun Z : LkM 6 6 => ‖Z.det‖) hD
  have hdet' : ‖(lkJoin X Y * lkUp M N * (lkJoin X Y)ᴴ).det‖ =
      ‖((L : ℂ) • lkUp G₁ (-G₂)).det‖ := hdet
  have hJ : ‖(lkJoin X Y)ᴴ.det‖ * ‖(lkJoin X Y).det‖ = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by
    rw [← norm_mul, ← det_mul, lk_join_det X Y c hX hY hXY, hprod, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hR : ‖((L : ℂ) • lkUp G₁ (-G₂)).det‖ = L ^ 6 * (‖G₁.det‖ * ‖G₂.det‖) := by
    rw [det_smul, Fintype.card_fin, lk_det_up, det_neg, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hL)]
  rw [hR, det_mul, det_mul, lk_det_up, norm_mul, norm_mul, norm_mul] at hdet'
  have m1 := lk_det_C M hM
  have m2 := lk_det_C N hN
  have hMN : ‖M.det‖ * ‖N.det‖ ≤ 1 := by
    nlinarith [norm_nonneg M.det, norm_nonneg N.det]
  have hMN0 : 0 ≤ ‖M.det‖ * ‖N.det‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hleft : ‖(lkJoin X Y).det‖ * (‖M.det‖ * ‖N.det‖) * ‖(lkJoin X Y)ᴴ.det‖ ≤
      (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by
    calc ‖(lkJoin X Y).det‖ * (‖M.det‖ * ‖N.det‖) * ‖(lkJoin X Y)ᴴ.det‖ =
          (‖(lkJoin X Y)ᴴ.det‖ * ‖(lkJoin X Y).det‖) * (‖M.det‖ * ‖N.det‖) := by ring
      _ = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 * (‖M.det‖ * ‖N.det‖) := by rw [hJ]
      _ ≤ (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hMN (sq_nonneg _)
      _ = (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := mul_one _
  have hright : (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 ≤ ‖G₁.det‖ * ‖G₂.det‖ := by
    rw [sq]
    exact mul_le_mul g1 g2 hP.le (hP.le.trans g1)
  have hL6 : 1 < L ^ 6 := one_lt_pow₀ hL (by norm_num)
  have hP2 : 0 < (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 := by positivity
  have h3 : L ^ 6 * (lkS c 0 * lkS c 1 * lkS c 2) ^ 2 ≤ L ^ 6 * (‖G₁.det‖ * ‖G₂.det‖) :=
    mul_le_mul_of_nonneg_left hright (by linarith)
  have h4 := mul_lt_mul_of_pos_right hL6 hP2
  rw [one_mul] at h4
  linarith

/-! ## 21. At a maximiser with `σ₃ > 0` there is no gap -/

/-- The parameter set of the separation step. -/
abbrev LkV := LkM 3 3 × LkM 3 3 × LkM 3 3 × LkM 3 3

def lkZ (s : Fin 3 → ℝ) : Set LkV :=
  {p | LkC p.1 ∧ LkC p.2.1 ∧ LkG (s 2) (s 0) (s 0 + s 1 + s 2) p.2.2.1 ∧
    LkG (s 2) (s 0) (s 0 + s 1 + s 2) p.2.2.2}

noncomputable def lkPhi (L : ℝ) (X Y : LkM 6 3) (p : LkV) : LkM 6 6 :=
  X * p.1 * Xᴴ + Y * p.2.1 * Yᴴ - (L : ℂ) • lkUp p.2.2.1 (-p.2.2.2)

theorem lkUp_cont {τ : Type*} [TopologicalSpace τ] (f g : τ → LkM 3 3) (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => lkUp (f x) (g x) :=
  (Continuous.matrix_fromBlocks hf continuous_const continuous_const hg).matrix_submatrix lkE lkE

theorem lkG_closed {τ : Type*} [TopologicalSpace τ] (lo hi tr : ℝ) (f : τ → LkM 3 3)
    (hf : Continuous f) : IsClosed {x | LkG lo hi tr (f x)} := by
  have hz := lkR_cont f hf
  have h1 : IsClosed {x | (f x)ᴴ = f x} := isClosed_eq hf.matrix_conjTranspose hf
  have h2 : IsClosed {x | ∀ z, lo * lkN z ≤ lkR z (f x *ᵥ z)} :=
    lk_closed_all (fun z x => lo * lkN z ≤ lkR z (f x *ᵥ z)) fun z =>
      isClosed_le continuous_const (hz z)
  have h3 : IsClosed {x | ∀ z, lkR z (f x *ᵥ z) ≤ hi * lkN z} :=
    lk_closed_all (fun z x => lkR z (f x *ᵥ z) ≤ hi * lkN z) fun z =>
      isClosed_le (hz z) continuous_const
  have h4 : IsClosed {x | (f x).trace = (tr : ℂ)} := isClosed_eq hf.matrix_trace continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem lkZ_compact (s : Fin 3 → ℝ) (h2 : 0 ≤ s 2) (h0 : s 0 ≤ 1) : IsCompact (lkZ s) := by
  have c1 : Continuous fun p : LkV => p.1 := continuous_fst
  have c2 : Continuous fun p : LkV => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : LkV => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : LkV => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hcl : IsClosed (lkZ s) := lk_closed_and (lkC_closed _ c1) (lk_closed_and (lkC_closed _ c2)
    (lk_closed_and (lkG_closed _ _ _ _ c3) (lkG_closed _ _ _ _ c4)))
  refine ((lk_box_mat 2).prod ((lk_box_mat 2).prod ((lk_box_mat 2).prod
    (lk_box_mat 2)))).of_isClosed_subset hcl ?_
  rintro ⟨M, N, G₁, G₂⟩ ⟨hM, hN, h3, h4⟩
  exact ⟨lkC_entry M hM, lkC_entry N hN, lkC_entry G₁ (lkG_C _ _ _ h2 h0 G₁ h3),
    lkC_entry G₂ (lkG_C _ _ _ h2 h0 G₂ h4)⟩

theorem lkPhi_cont (L : ℝ) (X Y : LkM 6 3) : Continuous (lkPhi L X Y) := by
  have c1 : Continuous fun p : LkV => p.1 := continuous_fst
  have c2 : Continuous fun p : LkV => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : LkV => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : LkV => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact ((lk_conj_cont X _ c1).add (lk_conj_cont Y _ c2)).sub
    ((lkUp_cont _ _ c3 c4.neg).const_smul (L : ℂ))

theorem lkUp_herm (A B : LkM 3 3) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (lkUp A B).IsHermitian := by
  show (lkUp A B)ᴴ = lkUp A B
  rw [lkUp_star, hA.eq, hB.eq]

theorem lkPhi_herm (L : ℝ) (X Y : LkM 6 3) (p : LkV) (h1 : p.1.IsHermitian)
    (h2 : p.2.1.IsHermitian) (h3 : p.2.2.1.IsHermitian) (h4 : p.2.2.2.IsHermitian) :
    (lkPhi L X Y p).IsHermitian :=
  ((lk_conj_herm X _ h1).add (lk_conj_herm Y _ h2)).sub
    (lk_smul_herm L _ (lkUp_herm _ _ h3 h4.neg))

theorem lkUp_line (A B C D : LkM 3 3) (t : ℂ) :
    lkUp (A + t • (C - A)) (-(B + t • (D - B))) =
      lkUp A (-B) + t • (lkUp C (-D) - lkUp A (-B)) := by
  ext i j
  unfold lkUp
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, submatrix_apply]
  rcases lkE i with a | a
  · rcases lkE j with b | b
    · simp only [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
    · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, sub_self, smul_zero, add_zero]
  · rcases lkE j with b | b
    · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, sub_self, smul_zero, add_zero]
    · simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.neg_apply, smul_eq_mul]
      ring

theorem lkPhi_line (L : ℝ) (X Y : LkM 6 3) (M N G₁ G₂ M' N' G₁' G₂' : LkM 3 3) (t : ℂ) :
    lkPhi L X Y (M + t • (M' - M), N + t • (N' - N), G₁ + t • (G₁' - G₁), G₂ + t • (G₂' - G₂)) =
      lkPhi L X Y (M, N, G₁, G₂) +
        t • (lkPhi L X Y (M', N', G₁', G₂') - lkPhi L X Y (M, N, G₁, G₂)) := by
  have h1 : ∀ (Z : LkM 6 3) (a b : LkM 3 3), Z * (a + t • (b - a)) * Zᴴ =
      Z * a * Zᴴ + t • (Z * b * Zᴴ - Z * a * Zᴴ) := by
    intro Z a b
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul]
  show X * (M + t • (M' - M)) * Xᴴ + Y * (N + t • (N' - N)) * Yᴴ -
      (L : ℂ) • lkUp (G₁ + t • (G₁' - G₁)) (-(G₂ + t • (G₂' - G₂))) =
    X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • lkUp G₁ (-G₂) +
      t • (X * M' * Xᴴ + Y * N' * Yᴴ - (L : ℂ) • lkUp G₁' (-G₂') -
        (X * M * Xᴴ + Y * N * Yᴴ - (L : ℂ) • lkUp G₁ (-G₂)))
  rw [h1, h1, lkUp_line]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lk_no_gap (L : ℝ) (hL : 1 < L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hatt : lkF l X Y = L * lkB l c) (hT : TotalBound 6 L)
    (hs2 : 0 < lkS c 2) (hgap : l 3 < l 2) : False := by
  have hp' := hp
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp'
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hs01 := lkS_antitone c hc hc0 (by decide : (0 : Fin 3) ≤ 1)
  have hs12 := lkS_antitone c hc hc0 (by decide : (1 : Fin 3) ≤ 2)
  have hs0 : lkS c 0 ≤ 1 := by
    have h1 : lkS c 0 ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg (c 0)])
    rwa [Real.sqrt_one] at h1
  have hlohi : ∀ i, lkS c 2 ≤ lkS c i ∧ lkS c i ≤ lkS c 0 := fun i =>
    ⟨lkS_antitone c hc hc0 (Fin.le_last i), lkS_antitone c hc hc0 (Fin.zero_le i)⟩
  have hdir : ∀ E : LkM 6 6, E.IsHermitian →
      ∃ z ∈ lkPhi L X Y '' lkZ (lkS c), (E * z).trace.re ≤ 0 := by
    intro E hE
    obtain ⟨M, N, U, hM, hN, hU, h1, h2⟩ :=
      lk_dir_zero L (by linarith) l c X Y hp hatt hT E hE
    obtain ⟨z1, z2⟩ := lk_block l hl hgap U hU h2
    obtain ⟨V₁, V₂, hV⟩ := lkUp_of U z1 z2
    have hVV : lkUp (V₁ * V₁ᴴ) (V₂ * V₂ᴴ) = lkUp 1 1 := by
      rw [← lkUp_mul, ← lkUp_star, ← hV, hU, lkUp_one]
    obtain ⟨v1, v2⟩ := lkUp_inj hVV
    have hQ : U * lkD (lkW (lkS c)) * Uᴴ = lkUp (V₁ * lkD (lkS c) * V₁ᴴ)
        (-(V₂ * lkD (fun i => lkS c (Fin.rev i)) * V₂ᴴ)) := by
      rw [lkUp_W, hV, lkUp_star, lkUp_mul, lkUp_mul, lkD_neg, Matrix.mul_neg, Matrix.neg_mul]
    refine ⟨_, ⟨(M, N, V₁ * lkD (lkS c) * V₁ᴴ, V₂ * lkD (fun i => lkS c (Fin.rev i)) * V₂ᴴ),
      ⟨hM, hN, ?_, ?_⟩, rfl⟩, ?_⟩
    · exact lkG_of _ _ _ V₁ (mul_eq_one_comm.1 v1) v1 _ (fun i => (hlohi i).1)
        (fun i => (hlohi i).2) (Fin.sum_univ_three _)
    · refine lkG_of _ _ _ V₂ (mul_eq_one_comm.1 v2) v2 _ (fun i => (hlohi _).1)
        (fun i => (hlohi _).2) ?_
      have h3 : ∑ i : Fin 3, lkS c (Fin.rev i) = lkS c 2 + lkS c 1 + lkS c 0 :=
        Fin.sum_univ_three _
      rw [h3]
      ring
    · have h4 : lkPhi L X Y (M, N, V₁ * lkD (lkS c) * V₁ᴴ,
          V₂ * lkD (fun i => lkS c (Fin.rev i)) * V₂ᴴ) = lkPsi L c X Y M N U := by
        unfold lkPsi
        rw [hQ]
        rfl
      rw [h4]
      exact h1
  have h0 : (0 : LkM 6 6) ∈ lkPhi L X Y '' lkZ (lkS c) := by
    refine lk_sep _ ((lkZ_compact (lkS c) hs2.le hs0).image (lkPhi_cont L X Y)) ?_ ?_ ?_ hdir
    · obtain ⟨z, hz, -⟩ := hdir 0 isHermitian_zero
      exact ⟨z, hz⟩
    · rintro z ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact lkPhi_herm L X Y p h1.1 h2.1 h3.1 h4.1
    · rintro z ⟨⟨M, N, G₁, G₂⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ w ⟨⟨M', N', G₁', G₂'⟩, ⟨k1, k2, k3, k4⟩, rfl⟩
        t ht0 ht1
      exact ⟨_, ⟨lkC_conv M M' h1 k1 t ht0 ht1, lkC_conv N N' h2 k2 t ht0 ht1,
        lkG_conv _ _ _ G₁ G₁' h3 k3 t ht0 ht1, lkG_conv _ _ _ G₂ G₂' h4 k4 t ht0 ht1⟩,
        lkPhi_line L X Y M N G₁ G₂ M' N' G₁' G₂' (t : ℂ)⟩
  obtain ⟨⟨M, N, G₁, G₂⟩, ⟨h1, h2, h3, h4⟩, h5⟩ := h0
  exact lk_det_contra L hL c hc hc0 hc1 hs2 X Y hX hY hXY M N G₁ G₂ h1 h2 h3 h4 h5

/-! ## 22. LINK 2 -/

theorem lk_build (A : LkM 6 6) (X Y : LkM 6 3) (c : Fin 3 → ℝ) (L : ℝ) (hA : A.IsHermitian)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc : Monotone c) (hL : 1 < L)
    (hs : spread A hA 3 = 0) (hb : 0 < bound A X Y hA hM)
    (hatt : total A X Y hXA hYA = L * bound A X Y hA hM) (hT : TotalBound 6 L) :
    Nonempty Extremiser :=
  ⟨{ A := A
     X := X
     Y := Y
     c := c
     L := L
     hA := hA
     hX := hXA
     hY := hYA
     hM := hM
     hXX := hX
     hYY := hY
     principal := hXY
     c_nonneg := hc0
     c_mono := hc
     c_le_one := lk_cos_le X Y c hX hY hXY
     one_lt_L := hL
     spread_three := hs
     bound_pos := hb
     attained := hatt
     maximal := hT }⟩

/-- If `σ₃ = 0` the two frames share a vector and span at most 5 dimensions. -/
theorem lk_five (X Y : LkM 6 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hXY : Xᴴ * Y = lkD c) (h2 : c 2 = 1) :
    ∃ Q : LkM 6 5, Qᴴ * Q = 1 ∧ Q * (Qᴴ * X) = X ∧ Q * (Qᴴ * Y) = Y := by
  have hcol : ∀ s, Y s 2 = X s 2 := by
    have h1 : lkN (fun s => (X - Y) s 2) ≤ 0 := by
      have h5 : ((X - Y)ᴴ * (X - Y)) 2 2 = ((2 - 2 * c 2 : ℝ) : ℂ) := by
        rw [lk_diff_gram X Y c hX hY hXY]
        exact lkD_app _ 2
      rw [lk_col, h5, Complex.ofReal_re, h2]
      norm_num
    have h3 := lkN_eq_zero _ h1
    intro s
    have h4 : X s 2 - Y s 2 = 0 := congrFun h3 s
    exact (sub_eq_zero.1 h4).symm
  obtain ⟨Q, hQ, hQX, hQY⟩ := lk_compress_two (n := 5) X
    (Y.submatrix id (Fin.castSucc : Fin 2 → Fin 3)) (by norm_num) (by norm_num)
  refine ⟨Q, hQ, hQX, ?_⟩
  have hmv : ∀ {q : ℕ} (Z : LkM 6 q) (s : Fin 6) (j : Fin q),
      (Q * (Qᴴ * Z)) s j = ((Q * Qᴴ) *ᵥ fun r => Z r j) s := by
    intro q Z s j
    rw [← Matrix.mul_assoc]
    rfl
  ext s j
  induction j using Fin.lastCases with
  | last =>
    have h5 : (fun r => Y r (Fin.last 2)) = fun r => X r (Fin.last 2) := funext fun r => hcol r
    rw [hmv, h5, ← hmv X s (Fin.last 2), hQX]
    exact (hcol s).symm
  | cast k =>
    have h6 := congrFun (congrFun hQY s) k
    rw [hmv] at h6
    rw [hmv]
    exact h6

/-- Case `σ₃ = 0`: compress to 5 dimensions and pad; the spread `s₃` disappears. -/
theorem lk_drop (L : ℝ) (hL : 1 < L) (l : Fin 6 → ℝ) (c : Fin 3 → ℝ) (X Y : LkM 6 3)
    (hp : LkP l c X Y) (hB : 0 < lkB l c) (hatt : lkF l X Y = L * lkB l c)
    (hT : TotalBound 6 L) (h2 : c 2 = 1) : Nonempty Extremiser := by
  have hp' := hp
  obtain ⟨-, hc, hc0, hX, hY, hXY⟩ := hp'
  have hL0 : 0 < L := by linarith
  obtain ⟨Q, hQ, hQX, hQY⟩ := lk_five X Y hX hY c hXY h2
  have hA := lkD_herm l
  have hA5 := isHermitian_conjTranspose_mul_mul Q hA
  have hP := lkPad_herm Q _ hA5 ((eigs _ hA5).getD (5 / 2) 0)
  have hsp := lk_pad_spread (by norm_num) Q hQ _ hA5 hP
  have hs5 : spread _ hA5 3 = 0 := spread_eq_zero _ hA5 3 (by norm_num)
  have hs3 : spread _ hP 3 = 0 :=
    le_antisymm ((hsp 3).trans hs5.le) (sp_spread_nonneg _ hP 3)
  have hform : ∀ Z : LkM 6 3, Q * (Qᴴ * Z) = Z →
      Zᴴ * lkPad Q (Qᴴ * lkD l * Q) ((eigs _ hA5).getD (5 / 2) 0) * Z = Zᴴ * lkD l * Z := by
    intro Z hZ
    rw [← lk_compress_form (lkPad Q (Qᴴ * lkD l * Q) ((eigs _ hA5).getD (5 / 2) 0)) Q Z Z hZ hZ,
      lkPad_compress Q hQ, lk_compress_form (lkD l) Q Z Z hZ hZ]
  have hXA := isHermitian_conjTranspose_mul_mul X hP
  have hYA := isHermitian_conjTranspose_mul_mul Y hP
  have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
  have ht : total _ X Y hXA hYA = L * lkB l c := by
    rw [← hatt]
    unfold total lkF
    rw [lk_eigs_congr (hform X hQX) hXA (lk_hh l X), lk_eigs_congr (hform Y hQY) hYA (lk_hh l Y)]
  have hb1 : bound _ X Y hP hM ≤ lkB l c := by
    rw [← lk_bound_B l c X Y hp hA hM]
    unfold bound
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      ((hsp (j + 1)).trans (spread_compression_proved (lkD l) hA Q hQ hA5 (j + 1)))
      (lk_sines_nonneg X Y hM j (Finset.mem_range.1 hj))
  have hb2 := hT _ X Y hP hXA hYA hM hX hY
  rw [ht] at hb2
  have hb3 : bound _ X Y hP hM = lkB l c := le_antisymm hb1 (le_of_mul_le_mul_left hb2 hL0)
  exact lk_build _ X Y c L hP hXA hYA hM hX hY hXY hc0 hc hL hs3 (by rw [hb3]; exact hB)
    (by rw [ht, hb3]) hT

/-- **LINK 2** (statement `ExtremiserExists`). -/
theorem extremiserExists_proved : ExtremiserExists := by
  intro hno
  obtain ⟨L, l, c, X, Y, hL, hp, hB, hatt, hT⟩ := lk_max hno
  have hp' := hp
  obtain ⟨hl, hc, hc0, hX, hY, hXY⟩ := hp'
  rcases (lk_cos_le X Y c hX hY hXY 2).eq_or_lt with h2 | h2
  · exact lk_drop L hL l c X Y hp hB hatt hT h2
  · have hs2 : 0 < lkS c 2 := Real.sqrt_pos.2 (by
      nlinarith [mul_pos (sub_pos.2 h2) (by linarith [hc0 2] : (0 : ℝ) < 1 + c 2)])
    have h32 : l 3 ≤ l 2 := hl (by decide)
    have hgap : l 2 - l 3 = 0 := by
      rcases h32.eq_or_lt with h3 | h3
      · rw [h3, sub_self]
      · exact (lk_no_gap L hL l c X Y hp hatt hT hs2 h3).elim
    have hA := lkD_herm l
    have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
    have hs : spread (lkD l) hA 3 = 0 := by
      unfold spread
      rw [if_pos (by norm_num)]
      refine Eq.trans ?_ hgap
      exact congrArg₂ (· - ·) (lk_diag_eig l hl hA 2) (lk_diag_eig l hl hA 3)
    exact lk_build (lkD l) X Y c L hA (lk_hh l X) (lk_hh l Y) hM hX hY hXY hc0 hc hL hs
      (by rw [lk_bound_B l c X Y hp]; exact hB)
      (by rw [lk_total_F, lk_bound_B l c X Y hp]; exact hatt) hT

end OMA.S_g_knyazev_argentati_sine.K3
