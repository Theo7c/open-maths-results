/-
LINK 3, part A. The counting lemma used for steps 4, 6 and 12, and its trace form.
Helper names start with `ml`.
-/
import RitzK3.LinksA

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Matrices with columns chosen from two matrices -/

/-- Column `l` is that of `U` if `p l`, otherwise that of `W`. -/
def mlCol {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) : LkM d 3 :=
  Matrix.of fun i l => if p l then U i l else W i l

/-- The part of `w` on the columns with `p`. -/
def mlSel (p : Fin 3 → Bool) (w : Fin 3 → ℂ) : Fin 3 → ℂ := fun l => if p l then w l else 0

theorem mlCol_mulVec {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) (w : Fin 3 → ℂ) :
    mlCol p U W *ᵥ w = U *ᵥ mlSel p w + W *ᵥ mlSel (fun l => !p l) w := by
  funext i
  show ∑ l, mlCol p U W i l * w l = ∑ l, U i l * mlSel p w l + ∑ l, W i l * mlSel _ w l
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases h : p l <;> simp [mlCol, mlSel, h]

theorem mlCol_diag {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) (A : LkM d d) (l : Fin 3) :
    ((mlCol p U W)ᴴ * A * mlCol p U W) l l =
      if p l then (Uᴴ * A * U) l l else (Wᴴ * A * W) l l := by
  cases h : p l <;> simp [mlCol, Matrix.mul_apply, h]

theorem mlCol_flip {d : ℕ} (p : Fin 3 → Bool) (U W : LkM d 3) :
    mlCol (fun l => !p l) U W = mlCol p W U := by
  ext i l
  cases h : p l <;> simp [mlCol, h]

theorem ml_sel_iso {q : Fin 3 → Bool} {F : LkM 3 3}
    (hF : ∀ l m, q l = true → q m = true → (Fᴴ * F) l m = if l = m then 1 else 0)
    (w : Fin 3 → ℂ) (hw : ∀ l, q l = false → w l = 0) : lkN (F *ᵥ w) = lkN w := by
  show lkR (F *ᵥ w) (F *ᵥ w) = lkR w w
  rw [lkR_comm, lkR_mulVec, mulVec_mulVec, lkR_sum, lkR_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases h : q l
  · rw [hw l h]
    simp
  · have h1 : ((Fᴴ * F) *ᵥ w) l = w l := by
      show ∑ m, (Fᴴ * F) l m * w m = w l
      rw [Finset.sum_eq_single l]
      · rw [hF l l h h, if_pos rfl, one_mul]
      · intro m _ hm
        cases h2 : q m
        · rw [hw m h2, mul_zero]
        · rw [hF l m h h2, if_neg (Ne.symm hm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ l) h
    rw [h1]

/-! ## 2. The count -/

/-- Data for one level: eigenvalue number `e` of `± D` is at most `sig`. -/
def MlLevel (c : Fin 3 → ℝ) (F F' : LkM 3 3) (sig : ℝ) (e : ℕ) : Prop :=
  ∃ (T r cc : Fin 3 → ℝ) (B : Finset (Fin 3)), (∀ i, 0 < T i) ∧ (∀ l, r l ≠ 0) ∧
    lkD T * F = F' * lkD r ∧ (∀ i, 0 ≤ cc i ∧ cc i ≤ 1 ∧ Real.sqrt (1 - cc i ^ 2) ≤ sig) ∧
    (∀ i j l, F i l ≠ 0 → F j l ≠ 0 → cc i = cc j) ∧ B.card ≤ e ∧
    ∀ i, i ∉ B → 2 * c i * T i = cc i * (1 + T i ^ 2)

/-- `F`, `F'` have orthonormal columns within each sign class. -/
def MlOrth (p : Fin 3 → Bool) (F : LkM 3 3) : Prop :=
  ∀ l m, p l = p m → (Fᴴ * F) l m = if l = m then 1 else 0

theorem ml_count {d : ℕ} (X Y : LkM d 3) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ)
    (hXY : Xᴴ * Y = lkD c) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (p : Fin 3 → Bool) (F F' : LkM 3 3)
    (hF : MlOrth p F) (hF' : MlOrth p F') (sig : ℝ) (e : ℕ) (he : e < d)
    (hL : MlLevel c F F' sig e) :
    (eigs _ (lk_gram_diff_herm (mlCol p (X * F) (Y * F')) (mlCol p (Y * F') (X * F)))).getD e 0 ≤
      sig := by
  obtain ⟨T, r, cc, B, hT, hr, hTF, hcc, hcpl, hB, hlev⟩ := hL
  obtain ⟨sg, hsg⟩ : ∃ sg : Fin 3 → ℝ, ∀ i, sg i = Real.sqrt (1 - cc i ^ 2) := ⟨_, fun i => rfl⟩
  have hsg0 : ∀ i, 0 ≤ sg i := fun i => by rw [hsg i]; exact Real.sqrt_nonneg _
  have hsig : ∀ i, sg i ≤ sig := fun i => by rw [hsg i]; exact (hcc i).2.2
  have hsig0 : 0 ≤ sig := (hsg0 0).trans (hsig 0)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 → ℝ, ∀ i, k i = cc i / (1 + sg i) := ⟨_, fun i => rfl⟩
  have hkk : ∀ i, k i * cc i = 1 - sg i ∧ k i ^ 2 * (1 + sg i) = 1 - sg i ∧
      cc i * (1 + k i ^ 2) = 2 * k i := by
    intro i
    have h1 : (0 : ℝ) < 1 + sg i := by linarith [hsg0 i]
    have h2 : k i * (1 + sg i) = cc i := by rw [hk i]; exact div_mul_cancel₀ _ h1.ne'
    have h : cc i ^ 2 + sg i ^ 2 = 1 := by
      rw [hsg i]; exact lk_sqrt_sq _ (hcc i).1 (hcc i).2.1
    have h3 : k i * cc i = 1 - sg i := by
      apply mul_right_cancel₀ h1.ne'
      linear_combination cc i * h2 + h
    have h4 : k i ^ 2 * (1 + sg i) = 1 - sg i := by linear_combination k i * h2 + h3
    exact ⟨h3, h4, by linear_combination (-(1 + k i ^ 2)) * h2 + k i * h4⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin 3 → ℝ, ∀ i l, F i l ≠ 0 → k i = K l := by
    have h : ∀ l, ∃ x : ℝ, ∀ i, F i l ≠ 0 → k i = x := by
      intro l
      by_cases h : ∃ i, F i l ≠ 0
      · obtain ⟨i, hi⟩ := h
        refine ⟨k i, fun j hj => ?_⟩
        rw [hk, hk, hsg, hsg, hcpl j i l hj hi]
      · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h⟩
    choose K hK using h
    exact ⟨K, fun i l => hK l i⟩
  have hKF : lkD k * F = F * lkD K := by
    ext i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : F i l = 0
    · rw [h, mul_zero, zero_mul]
    · rw [hK i l h, mul_comm]
  have eT : ∀ w, F' *ᵥ (lkD r *ᵥ w) = lkD T *ᵥ (F *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, hTF]
  have eK : ∀ w, F *ᵥ (lkD K *ᵥ w) = lkD k *ᵥ (F *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, hKF]
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → Bool, q = fun l => !p l := ⟨_, rfl⟩
  have hqt : ∀ l, q l = true → p l = false := fun l h => by simpa [hq] using h
  have hqf : ∀ l, q l = false → p l = true := fun l h => by simpa [hq] using h
  have ip : ∀ (G : LkM 3 3), MlOrth p G → ∀ w, (∀ l, p l = false → w l = 0) →
      lkN (G *ᵥ w) = lkN w := fun G hG w hw =>
    ml_sel_iso (q := p) (fun l m h1 h2 => hG l m (h1.trans h2.symm)) w hw
  have iq : ∀ (G : LkM 3 3), MlOrth p G → ∀ w, (∀ l, p l = true → w l = 0) →
      lkN (G *ᵥ w) = lkN w := fun G hG w hw =>
    ml_sel_iso (q := q) (fun l m h1 h2 => hG l m ((hqt l h1).trans (hqt m h2).symm)) w
      (fun l h => hw l (hqf l h))
  -- the two halves
  obtain ⟨u, hu⟩ : ∃ u : (Fin 3 → ℂ) → Fin 3 → ℂ, ∀ s, u s = F *ᵥ mlSel p s := ⟨_, fun s => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (Fin 3 → ℂ) → Fin 3 → ℂ, ∀ s, v s = F *ᵥ mlSel q s := ⟨_, fun s => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 3 → (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ∀ i s, φ i s = u s i - (k i : ℂ) * v s i := by
    refine ⟨fun i => lkCo (F * lkD (fun l => if p l then 1 else 0)) i -
      (k i : ℂ) • lkCo (F * lkD (fun l => if p l then 0 else 1)) i, fun i s => ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, lkCo_apply, lkCo_apply, hu, hv,
      ← mulVec_mulVec, ← mulVec_mulVec, smul_eq_mul]
    congr 3
    · congr 1
      funext l
      rw [mulVec_diagonal]
      cases h : p l <;> simp [mlSel, h]
    · congr 1
      funext l
      rw [mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hq, h]
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule ℂ (Fin 3 → ℂ),
      S = LinearMap.ker (LinearMap.pi fun i : B => φ i) := ⟨_, rfl⟩
  have hSd : 3 ≤ e + Module.finrank ℂ S := by
    have h := lk_ker_dim (fun i : B => φ i)
    rw [← hSdef, Module.finrank_fin_fun, Fintype.card_coe] at h
    omega
  have hS : ∀ s ∈ S, ∀ i ∈ B, u s i = (k i : ℂ) * v s i := by
    intro s hs i hi
    rw [hSdef, LinearMap.mem_ker] at hs
    have h := congrFun hs ⟨i, hi⟩
    have h' : φ i s = 0 := h
    rw [hφ] at h'
    exact sub_eq_zero.1 h'
  obtain ⟨up, hup⟩ : ∃ up : S →ₗ[ℂ] (Fin 3 → ℂ), ∀ (s : S) l, up s l =
      if p l then (s : Fin 3 → ℂ) l else (r l : ℂ) * (s : Fin 3 → ℂ) l := by
    refine ⟨(lkD fun l => if p l then 1 else r l).mulVecLin ∘ₗ S.subtype, fun s l => ?_⟩
    show ((lkD fun l => if p l then 1 else r l) *ᵥ (s : Fin 3 → ℂ)) l = _
    rw [mulVec_diagonal]
    cases h : p l <;> simp [h]
  obtain ⟨um, hum⟩ : ∃ um : S →ₗ[ℂ] (Fin 3 → ℂ), ∀ (s : S) l, um s l =
      if p l then -((r l : ℂ) * ((K l : ℂ) * (s : Fin 3 → ℂ) l)) else
        -((K l : ℂ) * (s : Fin 3 → ℂ) l) := by
    refine ⟨(lkD fun l => if p l then -(r l * K l) else -K l).mulVecLin ∘ₗ S.subtype,
      fun s l => ?_⟩
    show ((lkD fun l => if p l then -(r l * K l) else -K l) *ᵥ (s : Fin 3 → ℂ)) l = _
    rw [mulVec_diagonal]
    cases h : p l <;> simp [h, mul_assoc]
  have hw : ∀ s : S, mlCol p (X * F) (Y * F') *ᵥ up s + mlCol p (Y * F') (X * F) *ᵥ um s =
      X *ᵥ (fun i => u s i - (k i : ℂ) * v s i) +
        Y *ᵥ (fun i => (T i : ℂ) * (v s i - (k i : ℂ) * u s i)) := by
    intro s
    have a1 : mlSel p (up s) = mlSel p s := by
      funext l
      cases h : p l <;> simp [mlSel, hup, h]
    have a2 : mlSel q (up s) = lkD r *ᵥ mlSel q s := by
      funext l
      rw [mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hup, hq, h]
    have a3 : mlSel p (um s) = -(lkD r *ᵥ (lkD K *ᵥ mlSel p s)) := by
      funext l
      rw [Pi.neg_apply, mulVec_diagonal, mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hum, h]
    have a4 : mlSel q (um s) = -(lkD K *ᵥ mlSel q s) := by
      funext l
      rw [Pi.neg_apply, mulVec_diagonal]
      cases h : p l <;> simp [mlSel, hum, hq, h]
    have b1 : (fun i => u s i - (k i : ℂ) * v s i) = u s - lkD k *ᵥ v s := by
      funext i
      rw [Pi.sub_apply, mulVec_diagonal]
    have b2 : (fun i => (T i : ℂ) * (v s i - (k i : ℂ) * u s i)) =
        lkD T *ᵥ v s - lkD T *ᵥ (lkD k *ᵥ u s) := by
      funext i
      rw [Pi.sub_apply, mulVec_diagonal, mulVec_diagonal, mulVec_diagonal]
      ring
    rw [mlCol_mulVec, mlCol_mulVec, ← hq, a1, a2, a3, a4, b1, b2, mulVec_neg, mulVec_neg,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, eT, eT, eK, eK, ← hu,
      ← hv, mulVec_sub, mulVec_sub]
    abel
  have hsplit : ∀ x a b : Fin 3 → ℂ, (∀ l, x l = if p l then a l else b l) →
      (∀ l, p l = false → a l = 0) → (∀ l, p l = true → b l = 0) → lkN x = lkN a + lkN b := by
    intro x a b h1 h2 h3
    rw [lkN_sum, lkN_sum, lkN_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1 l]
    cases h : p l
    · rw [h2 l h]; simp
    · rw [h3 l h]; simp
  have hdiff : ∀ s : S, lkN (up s) - lkN (um s) =
      ∑ i, (((u s i).re ^ 2 + (u s i).im ^ 2) * (1 - k i ^ 2 * T i ^ 2) +
        ((v s i).re ^ 2 + (v s i).im ^ 2) * (T i ^ 2 - k i ^ 2)) := by
    intro s
    have n1 : lkN (up s) = lkN (u s) + lkN (lkD T *ᵥ v s) := by
      rw [hsplit (up s) (mlSel p s) (lkD r *ᵥ mlSel q s), hu, hv, ip F hF, ← eT, iq F' hF']
      · intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
      · intro l h; simp [mlSel, h]
      · intro l
        rw [mulVec_diagonal]
        cases h : p l <;> simp [mlSel, hup, hq, h]
      · intro l h; simp [mlSel, h]
      · intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
    have n2 : lkN (um s) = lkN (lkD T *ᵥ (lkD k *ᵥ u s)) + lkN (lkD k *ᵥ v s) := by
      rw [hsplit (um s) (lkD r *ᵥ (lkD K *ᵥ mlSel p fun l => -(s : Fin 3 → ℂ) l))
        (lkD K *ᵥ mlSel q fun l => -(s : Fin 3 → ℂ) l)]
      · have g1 : lkN (lkD T *ᵥ (lkD k *ᵥ u s)) =
            lkN (lkD r *ᵥ (lkD K *ᵥ mlSel p (s : Fin 3 → ℂ))) := by
          rw [hu, ← eK, ← eT, ip F' hF']
          intro l h; rw [mulVec_diagonal, mulVec_diagonal]; simp [mlSel, h]
        have g2 : lkN (lkD k *ᵥ v s) = lkN (lkD K *ᵥ mlSel q (s : Fin 3 → ℂ)) := by
          rw [hv, ← eK, iq F hF]
          intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
        rw [g1, g2, lkN_sum, lkN_sum, lkN_sum, lkN_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
        · simp only [mulVec_diagonal]
          cases h : p l <;> simp [mlSel, h]
        · simp only [mulVec_diagonal]
          cases h : p l <;> simp [mlSel, hq, h]
      · intro l
        simp only [mulVec_diagonal]
        cases h : p l <;> simp [mlSel, hum, hq, h]
      · intro l h; rw [mulVec_diagonal, mulVec_diagonal]; simp [mlSel, h]
      · intro l h; rw [mulVec_diagonal]; simp [mlSel, hq, h]
    rw [n1, n2, lkN_sum, lkN_sum, lkN_sum, lkN_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec_diagonal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hcond : ∀ s : S, ∀ i, 2 * c i * T i = cc i * (1 + T i ^ 2) ∨
      ((u s i).re = k i * (v s i).re ∧ (u s i).im = k i * (v s i).im) := by
    intro s i
    by_cases hi : i ∈ B
    · right
      rw [hS s s.2 i hi, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨rfl, rfl⟩
    · exact Or.inl (hlev i hi)
  obtain ⟨z, hz⟩ : ∃ z : S → Fin 3 → ℝ, ∀ s i, z s i =
      ((u s i).re ^ 2 + (u s i).im ^ 2) * (1 - k i ^ 2 * T i ^ 2) +
        ((v s i).re ^ 2 + (v s i).im ^ 2) * (T i ^ 2 - k i ^ 2) := ⟨_, fun s i => rfl⟩
  have hest : ∀ s : S, lkN (mlCol p (X * F) (Y * F') *ᵥ up s + mlCol p (Y * F') (X * F) *ᵥ um s) =
      ∑ i, sg i * z s i := by
    intro s
    rw [hw s, lk_two_norm X Y hX hY c hXY]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [hz]
    exact lk_scal _ _ _ _ (T i) (c i) (cc i) (sg i) (k i) (hkk i).1 (hkk i).2.1 (hkk i).2.2
      (hcond s i)
  have hz0 : ∀ s i, 0 ≤ z s i := by
    intro s i
    rw [hz]
    rcases (hsg0 i).eq_or_lt with h0 | hpos
    · obtain ⟨k1, k2, -⟩ := hkk i
      rw [← h0, sub_zero] at k1
      rw [← h0, sub_zero, add_zero, mul_one] at k2
      exact lk_scal_zero _ _ _ _ (T i) (c i) (cc i) (k i) (hc1 i) (hT i).le (hcc i).1 k1 k2
        (hcond s i)
    · refine (mul_nonneg_iff_of_pos_left hpos).1 ?_
      rw [← lk_scal _ _ _ _ (T i) (c i) (cc i) (sg i) (k i) (hkk i).1 (hkk i).2.1 (hkk i).2.2
        (hcond s i)]
      have q1 := sq_nonneg (((u s i).re - k i * (v s i).re) +
        c i * (T i * ((v s i).re - k i * (u s i).re)))
      have q2 := sq_nonneg (((u s i).im - k i * (v s i).im) +
        c i * (T i * ((v s i).im - k i * (u s i).im)))
      have hci : 0 ≤ c i := hc0 i
      have h1 : 0 ≤ 1 - c i ^ 2 := by nlinarith [hc1 i]
      have q3 := mul_nonneg h1 (sq_nonneg (T i * ((v s i).re - k i * (u s i).re)))
      have q4 := mul_nonneg h1 (sq_nonneg (T i * ((v s i).im - k i * (u s i).im)))
      linarith
  refine lk_count _ _ _ sig hsig0 up um ?_ (fun s => ?_) (fun s => ?_) e he hSd
  · intro s h1 _
    refine Subtype.ext (funext fun l => ?_)
    have h2 := congrFun h1 l
    rw [hup] at h2
    cases h : p l
    · rw [h] at h2
      exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (hr l))
    · rw [h] at h2
      exact h2
  · rw [hest s, hdiff s, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hz]
    exact mul_le_mul_of_nonneg_right (hsig i) (hz0 s i)
  · have h := hdiff s
    have h1 : 0 ≤ lkN (up s) - lkN (um s) := by
      rw [h]
      exact Finset.sum_nonneg fun i _ => by rw [← hz]; exact hz0 s i
    linarith

/-! ## 3. The trace form -/

/-- **Trace bound from levels.** -/
theorem ml_key {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (p : Fin 3 → Bool) (F F' : LkM 3 3) (hF : MlOrth p F)
    (hF' : MlOrth p F') (tau : ℕ → ℝ) (htau : Antitone tau) (htau0 : ∀ j, 0 ≤ tau j)
    (hL : ∀ e, e < 3 → MlLevel c F F' (tau e) e) :
    ∑ l, (if p l then (1 : ℝ) else -1) *
      (((Fᴴ * (Xᴴ * A * X) * F) l l).re - ((F'ᴴ * (Yᴴ * A * Y) * F') l l).re) ≤
        ∑ j ∈ Finset.range 3, spread A hA (j + 1) * tau j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hg : ∀ (Z : LkM d 3) (G : LkM 3 3), Zᴴ * Z = 1 → MlOrth p G → ∀ l,
      ((Z * G)ᴴ * (1 : LkM d d) * (Z * G)) l l = 1 := by
    intro Z G hZ hG l
    rw [Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ,
      Matrix.one_mul, hG l l rfl, if_pos rfl]
  have htr : ∀ U W : LkM d 3, (∀ l, (Uᴴ * (1 : LkM d d) * U) l l = 1) →
      (∀ l, (Wᴴ * (1 : LkM d d) * W) l l = 1) →
      ((mlCol p U W)ᴴ * mlCol p U W).trace = 3 := by
    intro U W h1 h2
    have h3 : ∀ l, ((mlCol p U W)ᴴ * mlCol p U W) l l = 1 := by
      intro l
      have h := mlCol_diag p U W 1 l
      rw [Matrix.mul_one] at h
      rw [h, h1, h2, ite_self]
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply,
      Matrix.diag_apply, h3, h3, h3]
    norm_num
  have h := lk_traceT A hA (mlCol p (X * F) (Y * F')) (mlCol p (Y * F') (X * F)) hd
    (by rw [htr _ _ (hg X F hX hF) (hg Y F' hY hF'), htr _ _ (hg Y F' hY hF') (hg X F hX hF)])
    tau htau htau0
    (fun e he => ml_count X Y hX hY c hXY hc0 hc1 p F F' hF hF' _ e (by omega) (hL e he))
    (fun e he => by
      have h1 := ml_count X Y hX hY c hXY hc0 hc1 (fun l => !p l) F F'
        (fun l m h => hF l m (Bool.not_inj h)) (fun l m h => hF' l m (Bool.not_inj h)) _ e
        (by omega) (hL e he)
      rw [lk_eigs_congr (by rw [mlCol_flip, mlCol_flip]) _ (lk_gram_diff_herm _ _)] at h1
      exact h1)
  refine le_trans (le_of_eq ?_) h
  rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, mlCol_diag, mlCol_diag, lk_trace_mul, lk_trace_mul]
  cases h : p l <;> simp

end OMA.S_g_knyazev_argentati_sine.K3
