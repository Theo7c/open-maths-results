import RitzThree.Flags
import RitzThree.Limit

/-!
Shared engine for signed sums with few terms. A small orthonormal family `B₀` (columns in `ℂᵏ`) and
an orthonormal family `E` with `C B₀ = E Z` are fed to the reflection certificate; the result is a
bound for `∑ e a * change a` as soon as the partial traces compare with the partial sums of `e`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. Coordinate vectors, factorisation of isometries -/

theorem ip_e {n : ℕ} (p : Fin n) (w : Fin n → ℂ) :
    star (Pi.single p (1 : ℂ) : Fin n → ℂ) ⬝ᵥ w = w p := by
  show ∑ s, star ((Pi.single p (1 : ℂ) : Fin n → ℂ) s) * w s = w p
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, star_one, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ p) h

theorem mulVec_e {m n : ℕ} (M : Mat m n) (p : Fin n) :
    M *ᵥ (Pi.single p (1 : ℂ) : Fin n → ℂ) = fun s => M s p := by
  funext s
  show ∑ t, M s t * (Pi.single p (1 : ℂ) : Fin n → ℂ) t = M s p
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, mul_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

theorem form_smul {n : ℕ} (T : Mat n n) (a : ℂ) (x : Fin n → ℂ) :
    (star (a • x) ⬝ᵥ (T *ᵥ (a • x))).re = ‖a‖ ^ 2 * (star x ⬝ᵥ (T *ᵥ x)).re := by
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, sp_star_mul,
    smul_eq_mul, Complex.re_ofReal_mul]

theorem form_e {n : ℕ} (T : Mat n n) (a : ℂ) (p : Fin n) :
    (star (a • (Pi.single p (1 : ℂ) : Fin n → ℂ)) ⬝ᵥ
      (T *ᵥ (a • (Pi.single p (1 : ℂ) : Fin n → ℂ)))).re = ‖a‖ ^ 2 * (T p p).re := by
  rw [form_smul, ip_e, mulVec_e]

theorem iso_factor {k n : ℕ} (E B : Mat k n) (hE : Eᴴ * E = 1) (hB : Bᴴ * B = 1)
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range E.mulVecLin) :
    ∃ Q : Mat n n, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ B = E * Q := by
  have hfix : E * (Eᴴ * B) = B := by
    ext s j
    have hj : (fun t => B t j) ∈ LinearMap.range E.mulVecLin :=
      h ⟨Pi.single j 1, mulVec_e B j⟩
    obtain ⟨z, hz⟩ := hj
    have hz' : E *ᵥ z = fun t => B t j := hz
    have h1 : E *ᵥ (Eᴴ *ᵥ fun t => B t j) = fun t => B t j := by
      have h2 : Eᴴ *ᵥ (E *ᵥ z) = z := by rw [mulVec_mulVec, hE, one_mulVec]
      rw [← hz', h2]
    exact congrFun h1 s
  have h1 : (Eᴴ * B)ᴴ * (Eᴴ * B) = 1 := by
    have h2 : (Eᴴ * B)ᴴ * (Eᴴ * B) = Bᴴ * (E * (Eᴴ * B)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h2, hfix, hB]
  exact ⟨Eᴴ * B, h1, mul_eq_one_comm.1 h1, hfix.symm⟩

/-! ## 2. Bounds for quadratic forms from eigenvalues -/

theorem form_le_of_eigs {n : ℕ} (T : Mat n n) (hT : T.IsHermitian) (t : ℝ)
    (h : ∀ i : Fin n, (eigs T hT).getD i.val 0 ≤ t) (x : Fin n → ℂ) :
    (star x ⬝ᵥ (T *ᵥ x)).re ≤ t * (star x ⬝ᵥ x).re := by
  obtain ⟨U, lam, -, hg, -, hU, hd⟩ := sp_diag T hT
  rw [← sp_coord_form T U lam hd, ← sp_coord_norm U hU, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← hg i]
  exact h i

theorem form_ge_of_eigs {n : ℕ} (T : Mat n n) (hT : T.IsHermitian) (t : ℝ)
    (h : ∀ i : Fin n, t ≤ (eigs T hT).getD i.val 0) (x : Fin n → ℂ) :
    t * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (T *ᵥ x)).re := by
  obtain ⟨U, lam, -, hg, -, hU, hd⟩ := sp_diag T hT
  rw [← sp_coord_form T U lam hd, ← sp_coord_norm U hU, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← hg i]
  exact h i

theorem form_abs_of_eigs {n : ℕ} (T : Mat n n) (hT : T.IsHermitian)
    (h : ∀ i : Fin n, |(eigs T hT).getD i.val 0| ≤ 1) (x : Fin n → ℂ) :
    |(star x ⬝ᵥ (T *ᵥ x)).re| ≤ (star x ⬝ᵥ x).re := by
  have h1 := form_le_of_eigs T hT 1 (fun i => (abs_le.1 (h i)).2) x
  have h2 := form_ge_of_eigs T hT (-1) (fun i => (abs_le.1 (h i)).1) x
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sn_le_one {k : ℕ} (c : Fin k → ℝ) (j : ℕ) : sn c j ≤ 1 := by
  unfold sn
  split_ifs
  · exact sig_le_one _
  · exact zero_le_one

/-- A matrix majorised by the comparison spectrum has norm at most one. -/
theorem maj_abs {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (D : Mat d d) (hD : D.IsHermitian) (hmaj : Majorized (eigs D hD) (spectralVector d c))
    (x : Fin d → ℂ) : |(star x ⬝ᵥ (D *ᵥ x)).re| ≤ (star x ⬝ᵥ x).re := by
  refine form_abs_of_eigs D hD (fun i => ?_) x
  obtain ⟨hle, htot⟩ := (majorized_iff X Y c hP D hD).1 hmaj
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by
    have := i.2
    omega
  obtain ⟨U, lam, hlam, hg, -, -, -⟩ := sp_diag D hD
  have hfirst := hle 1 hd
  rw [Finset.sum_range_one, Finset.sum_range_one] at hfirst
  have hlast := hle (d - 1) (Nat.sub_le _ _)
  have h1 := Finset.sum_range_succ (fun i => (eigs D hD).getD i 0) (d - 1)
  have h2 := Finset.sum_range_succ (fun i => vfun d c i) (d - 1)
  rw [show d - 1 + 1 = d by omega] at h1 h2
  have h3 : ∑ i ∈ Finset.range d, vfun d c i = 0 := sum_vfun d c
  have hv0 : vfun d c 0 ≤ 1 := by
    unfold vfun
    linarith [sn_le_one c 0, sn_nonneg c (d - 1 - 0)]
  have hv1 : -1 ≤ vfun d c (d - 1) := by
    unfold vfun
    linarith [sn_nonneg c (d - 1), sn_le_one c (d - 1 - (d - 1))]
  have hup : (eigs D hD).getD i.val 0 ≤ (eigs D hD).getD 0 0 := by
    have h4 : (eigs D hD).getD 0 0 = lam ⟨0, hd⟩ := hg ⟨0, hd⟩
    rw [hg i, h4]
    exact hlam (Fin.le_def.2 (Nat.zero_le _))
  have hlo : (eigs D hD).getD (d - 1) 0 ≤ (eigs D hD).getD i.val 0 := by
    have h4 : (eigs D hD).getD (d - 1) 0 = lam ⟨d - 1, by omega⟩ := hg ⟨d - 1, by omega⟩
    rw [hg i, h4]
    refine hlam (Fin.le_def.2 ?_)
    have := i.2
    show i.val ≤ d - 1
    omega
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## 3. The certificate, moved to `B₀` and `E` -/

/-- `-1` at `l`, `1` elsewhere. -/
def sgn {n : ℕ} (l p : Fin n) : ℝ := if p = l then -1 else 1

/-- The unit column at `l`. -/
def unitCol {n : ℕ} (l : Fin n) : Mat n 1 := Matrix.of fun s _ => if s = l then 1 else 0

theorem unitCol_iso {n : ℕ} (l : Fin n) : (unitCol l)ᴴ * unitCol l = 1 := by
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single l]
  · simp [unitCol]
  · intro b _ hb
    simp [unitCol, hb]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem reflP_unitCol {n : ℕ} (l : Fin n) : reflP (unitCol l) = lkD (sgn l) := by
  ext s t
  have h : (unitCol l * (unitCol l)ᴴ) s t =
      (if s = l then (1 : ℂ) else 0) * star (if t = l then (1 : ℂ) else 0) := by
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rfl
  unfold reflP
  rw [Matrix.sub_apply, Matrix.smul_apply, h, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    rw [lkD_app]
    unfold sgn
    by_cases hs : s = l
    · simp [hs]
      norm_num
    · simp [hs]
  · rw [lkD_ne _ hst]
    by_cases hs : s = l
    · have ht : t ≠ l := fun h => hst (hs.trans h.symm)
      simp [hst, ht]
    · simp [hst, hs]

theorem reflP_conj {n p : ℕ} (V : Mat n n) (hV : V * Vᴴ = 1) (A : Mat n p) :
    V * reflP (Vᴴ * A) * Vᴴ = reflP A := by
  unfold reflP
  have h : V * ((Vᴴ * A) * (Vᴴ * A)ᴴ) * Vᴴ = (V * Vᴴ) * (A * Aᴴ) * (V * Vᴴ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, h, hV,
    Matrix.one_mul, Matrix.mul_one]

theorem engine (hC : PrincipalCertP) {d k n : ℕ} (hn : n ≤ k) (h2 : 2 ≤ n) (A : Mat d d)
    (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hpos : ∀ i, 0 < c i) (B₀ E : Mat k n) (hB₀ : B₀ᴴ * B₀ = 1) (hE : Eᴴ * E = 1) (Z : Mat n n)
    (hZ : lkD c * B₀ = E * Z) (l : Fin n) :
    ∃ T : Mat n n, T.IsHermitian ∧ T.trace.re = (n : ℝ) - 2 ∧
      (∀ x, |(star x ⬝ᵥ (T *ᵥ x)).re| ≤ (star x ⬝ᵥ x).re) ∧
      (∀ x y, lkD c *ᵥ (B₀ *ᵥ x) = E *ᵥ y →
        |(star x ⬝ᵥ (lkD (sgn l) *ᵥ x)).re - (star y ⬝ᵥ (T *ᵥ y)).re| ≤ (star x ⬝ᵥ x).re) ∧
      ((Xᴴ * A * X) * (B₀ * lkD (sgn l) * B₀ᴴ)).trace.re -
        ((Yᴴ * A * Y) * (E * T * Eᴴ)).trace.re ≤ Rm A hA c n := by
  have hX : Xᴴ * X = 1 := hP.1
  have hXY : Xᴴ * Y = lkD c := hP.2.2.1
  have hYX : Yᴴ * X = lkD c := lk_cos_symm X Y c hXY
  obtain ⟨B, R, γ, hB, hR, hBr, hRr, hP', hγ⟩ := compression hn X Y c hP hpos B₀ hB₀
  obtain ⟨V, hV1, hV2, hBV⟩ := iso_factor B₀ B hB₀ hB hBr.le
  obtain ⟨Q, hQ1, hQ2, hRQ⟩ := iso_factor E R hE hR (by
    rw [hRr]
    have h : diag c * B₀ = E * Z := hZ
    rw [h]
    exact range_mul_le E Z)
  have hA1 : (Vᴴ * unitCol l)ᴴ * (Vᴴ * unitCol l) = 1 := by
    have h : (Vᴴ * unitCol l)ᴴ * (Vᴴ * unitCol l) = (unitCol l)ᴴ * ((V * Vᴴ) * unitCol l) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h, hV2, Matrix.one_mul, unitCol_iso]
  obtain ⟨N, hN, hNe, hNt, hD, hmaj⟩ :=
    hC (X * B) (Y * R) γ (Vᴴ * unitCol l) le_rfl h2 hP' hA1
  have hTT : ∀ y, (star y ⬝ᵥ ((Q * N * Qᴴ) *ᵥ y)) = star (Qᴴ *ᵥ y) ⬝ᵥ (N *ᵥ (Qᴴ *ᵥ y)) := by
    intro y
    have h := sp_compress Qᴴ N y
    rwa [conjTranspose_conjTranspose] at h
  have hQs : (Qᴴ)ᴴ * Qᴴ = 1 := by rw [conjTranspose_conjTranspose, hQ2]
  have hDeq : diff (X * B) (Y * R) (reflP (Vᴴ * unitCol l)) N =
      X * (B₀ * lkD (sgn l) * B₀ᴴ) * Xᴴ - Y * (E * (Q * N * Qᴴ) * Eᴴ) * Yᴴ := by
    have h1 : (X * B) * reflP (Vᴴ * unitCol l) * (X * B)ᴴ =
        X * (B₀ * (V * reflP (Vᴴ * unitCol l) * Vᴴ) * B₀ᴴ) * Xᴴ := by
      rw [hBV, conjTranspose_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h3 : (Y * R) * N * (Y * R)ᴴ = Y * (E * (Q * N * Qᴴ) * Eᴴ) * Yᴴ := by
      rw [hRQ, conjTranspose_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    unfold diff
    rw [h1, h3, reflP_conj V hV2, reflP_unitCol]
  have hd : 0 < d := lt_of_lt_of_le (by omega) (sp_isometry_le X hP.1)
  refine ⟨Q * N * Qᴴ, isHermitian_mul_mul_conjTranspose Q hN, ?_, fun x => ?_, fun x y hxy => ?_, ?_⟩
  · have h : (Q * N * Qᴴ).trace = N.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul]
    rw [h, hNt, Complex.ofReal_re]
    push_cast
    ring
  · rw [hTT, ← sp_isometry Qᴴ hQs x]
    exact form_abs_of_eigs N hN hNe _
  · have h1 := maj_abs _ _ γ hP' _ hD hmaj (X *ᵥ (B₀ *ᵥ x))
    rw [sp_isometry X hX, sp_isometry B₀ hB₀, ← sp_compress X, hDeq] at h1
    have h3 : Xᴴ * (X * (B₀ * lkD (sgn l) * B₀ᴴ) * Xᴴ - Y * (E * (Q * N * Qᴴ) * Eᴴ) * Yᴴ) * X =
        B₀ * lkD (sgn l) * B₀ᴴ - (lkD c)ᴴ * (E * (Q * N * Qᴴ) * Eᴴ) * lkD c := by
      have h4 : Xᴴ * (X * (B₀ * lkD (sgn l) * B₀ᴴ) * Xᴴ) * X =
          (Xᴴ * X) * (B₀ * lkD (sgn l) * B₀ᴴ) * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
      have h5 : Xᴴ * (Y * (E * (Q * N * Qᴴ) * Eᴴ) * Yᴴ) * X =
          (Xᴴ * Y) * (E * (Q * N * Qᴴ) * Eᴴ) * (Yᴴ * X) := by simp only [Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, h4, h5, hX, hXY, hYX, Matrix.one_mul, Matrix.mul_one,
        lkD_star]
    rw [h3, Matrix.sub_mulVec, dotProduct_sub, sp_compress (lkD c), hxy, Complex.sub_re] at h1
    have h6 : ∀ (F : Mat k n) (S : Mat n n), Fᴴ * F = 1 → ∀ z,
        star (F *ᵥ z) ⬝ᵥ ((F * S * Fᴴ) *ᵥ (F *ᵥ z)) = star z ⬝ᵥ (S *ᵥ z) := by
      intro F S hF z
      rw [← sp_compress F]
      have h7 : Fᴴ * (F * S * Fᴴ) * F = (Fᴴ * F) * S * (Fᴴ * F) := by
        simp only [Matrix.mul_assoc]
      rw [h7, hF, Matrix.one_mul, Matrix.mul_one]
    rw [h6 B₀ _ hB₀, h6 E _ hE] at h1
    exact h1
  · have h1 := trace_le_Rc _ _ γ hP' A _ hA hD hd hmaj
    rw [hDeq, Matrix.mul_sub, trace_sub, lk_tr_move, lk_tr_move, Matrix.trace_mul_comm,
      Matrix.trace_mul_comm (E * (Q * N * Qᴴ) * Eᴴ), Complex.sub_re] at h1
    exact h1.trans (Rm_mono hn A hA c γ (fun i => (hpos i).le) hγ n)

/-! ## 4. Partial traces as Gram matrices -/

/-- Indicator of the first `r` indices. -/
def ind {k : ℕ} (r : ℕ) (a : Fin k) : ℝ := if a.val < r then 1 else 0

/-- Projection onto the first `r` columns of `f`. -/
def flagP {k : ℕ} (f : Mat k k) (r : ℕ) : Mat k k := f * lkD (ind r) * fᴴ

def gram {k n : ℕ} (f : Mat k k) (r : ℕ) (E : Mat k n) : Mat n n := Eᴴ * flagP f r * E

theorem partialTr_gram {k n : ℕ} (f : Mat k k) (r : ℕ) (E : Mat k n) (T : Mat n n) :
    partialTr f (E * T * Eᴴ) r = (gram f r E * T).trace.re := by
  have h1 : (flagP f r * (E * T * Eᴴ)).trace.re = _ := trace_flag f (E * T * Eᴴ) (ind r)
  have h2 : (flagP f r * (E * T * Eᴴ)).trace = (T * gram f r E).trace := lk_tr_move _ _ _
  rw [Matrix.trace_mul_comm, ← h2, h1]
  unfold partialTr
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold ind
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

theorem gram_entry {k n : ℕ} (f : Mat k k) (r : ℕ) (E : Mat k n) (q p : Fin n) :
    gram f r E q p = star (fun s => E s q) ⬝ᵥ (flagP f r *ᵥ fun s => E s p) := by
  unfold gram
  rw [Matrix.mul_assoc]
  rfl

theorem flagP_apply {k : ℕ} (f : Mat k k) (r : ℕ) (v : Fin k → ℂ) :
    flagP f r *ᵥ v = f *ᵥ fun a => (ind r a : ℂ) * spCoord f a v := by
  unfold flagP
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext a
  rw [mulVec_diagonal]
  rfl

theorem flagP_high {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (v : Fin k → ℂ)
    (hv : v ∈ high f r) : flagP f r *ᵥ v = 0 := by
  rw [flagP_apply]
  have h : (fun a => (ind r a : ℂ) * spCoord f a v) = 0 := by
    funext a
    unfold ind
    split_ifs with ha
    · rw [(mem_high_coord f hf r v).1 hv a ha, mul_zero]
      rfl
    · rw [Complex.ofReal_zero, zero_mul]
      rfl
  rw [h, mulVec_zero]

theorem flagP_low {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (v : Fin k → ℂ)
    (hv : v ∈ low f r) : flagP f r *ᵥ v = v := by
  rw [flagP_apply]
  have h : (fun a => (ind r a : ℂ) * spCoord f a v) = fᴴ *ᵥ v := by
    funext a
    show (ind r a : ℂ) * spCoord f a v = spCoord f a v
    unfold ind
    split_ifs with ha
    · rw [Complex.ofReal_one, one_mul]
    · rw [(mem_low_coord f hf r v).1 hv a (not_lt.1 ha), mul_zero]
  rw [h, mulVec_mulVec, mul_eq_one_comm.1 hf, one_mulVec]

theorem flagP_herm {k : ℕ} (f : Mat k k) (r : ℕ) : (flagP f r).IsHermitian :=
  isHermitian_mul_mul_conjTranspose f (lkD_herm _)

theorem gram_herm {k n : ℕ} (f : Mat k k) (r : ℕ) (E : Mat k n) : (gram f r E).IsHermitian :=
  isHermitian_conjTranspose_mul_mul E (flagP_herm f r)

theorem gram_high {k n : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (E : Mat k n) (p : Fin n)
    (hp : (fun s => E s p) ∈ high f r) (q : Fin n) : gram f r E q p = 0 ∧ gram f r E p q = 0 := by
  have h : gram f r E q p = 0 := by rw [gram_entry, flagP_high f hf r _ hp, dotProduct_zero]
  refine ⟨h, ?_⟩
  rw [← (gram_herm f r E).apply p q, h, star_zero]

theorem gram_low {k n : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (E : Mat k n)
    (hE : Eᴴ * E = 1) (p : Fin n) (hp : (fun s => E s p) ∈ low f r) (q : Fin n) :
    gram f r E q p = (1 : Mat n n) q p ∧ gram f r E p q = (1 : Mat n n) p q := by
  have h : gram f r E q p = (1 : Mat n n) q p := by
    rw [gram_entry, flagP_low f hf r _ hp, ← hE]
    rfl
  refine ⟨h, ?_⟩
  rw [← (gram_herm f r E).apply p q, h, ← (isHermitian_one (n := Fin n) (α := ℂ)).apply p q]

theorem gram_form {k n : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (E : Mat k n)
    (hE : Eᴴ * E = 1) (x : Fin n → ℂ) :
    0 ≤ (star x ⬝ᵥ (gram f r E *ᵥ x)).re ∧
      (star x ⬝ᵥ (gram f r E *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  unfold gram
  rw [sp_compress, ← sp_isometry E hE x, ← sp_coord_form (flagP f r) f (ind r) rfl,
    ← sp_coord_norm f (mul_eq_one_comm.1 hf)]
  constructor
  · refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ (sq_nonneg _)
    unfold ind
    split_ifs <;> norm_num
  · refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    unfold ind
    split_ifs <;> norm_num

theorem gram_diag {k n : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (r : ℕ) (E : Mat k n)
    (hE : Eᴴ * E = 1) (p : Fin n) : 0 ≤ (gram f r E p p).re ∧ (gram f r E p p).re ≤ 1 := by
  have h := gram_form f hf r E hE (Pi.single p 1)
  rw [ip_e, ip_e, mulVec_e, Pi.single_eq_same, Complex.one_re] at h
  exact h

theorem gram_full {k n : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (E : Mat k n) (hE : Eᴴ * E = 1) :
    gram f k E = 1 := by
  ext q p
  refine (gram_low f hf k E hE p ?_ q).1
  exact (mem_low_coord f hf k _).2 fun a ha => absurd a.2 (not_lt.2 ha)

theorem trace_mul_lkD {n : ℕ} (G : Mat n n) (s : Fin n → ℝ) :
    (G * lkD s).trace.re = ∑ p, s p * (G p p).re := by
  rw [Matrix.trace_mul_comm]
  unfold Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]

/-! ## 5. Trace of a product of two small matrices -/

theorem eig_top_le {n : ℕ} (T : Mat n n) (hT : T.IsHermitian) (t : ℝ)
    (h : ∀ x, (star x ⬝ᵥ (T *ᵥ x)).re ≤ t * (star x ⬝ᵥ x).re) (i : Fin n) :
    (eigs T hT).getD i.val 0 ≤ t :=
  sp_courant_fischer_le T hT ⊤ t i.val i.2
    (by rw [finrank_top, Module.finrank_fin_fun]; omega) fun v _ => h v

theorem eig_top_ge {n : ℕ} (T : Mat n n) (hT : T.IsHermitian) (t : ℝ)
    (h : ∀ x, t * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (T *ᵥ x)).re) (i : Fin n) :
    t ≤ (eigs T hT).getD i.val 0 :=
  sp_courant_fischer_ge T hT ⊤ t i.val i.2
    (by rw [finrank_top, Module.finrank_fin_fun]; exact i.2) fun v _ => h v

/-- A nonpositive diagonal entry forces the last eigenvalue to be nonpositive. -/
theorem last_eig_nonpos {n : ℕ} (T : Mat n n) (hT : T.IsHermitian) (p : Fin n)
    (h : (T p p).re ≤ 0) (i : Fin n) (hi : n ≤ i.val + 1) : (eigs T hT).getD i.val 0 ≤ 0 := by
  have hne : (Pi.single p (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 p
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  refine sp_courant_fischer_le T hT (Submodule.span ℂ {Pi.single p 1}) 0 i.val i.2 ?_ ?_
  · rw [finrank_span_singleton hne]
    exact hi
  · intro v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [form_e, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h

theorem trace_eig {n : ℕ} (G T : Mat n n) (hT : T.IsHermitian) :
    ∃ q : Fin n → Fin n → ℂ, (∀ a, star (q a) ⬝ᵥ q a = 1) ∧
      (G * T).trace.re = ∑ a : Fin n, (eigs T hT).getD a.val 0 *
        (star (q a) ⬝ᵥ (G *ᵥ q a)).re := by
  obtain ⟨U, lam, -, hg, hU, -, hd⟩ := sp_diag T hT
  refine ⟨fun a s => U s a, fun a => ?_, ?_⟩
  · have h : (Uᴴ * U) a a = 1 := by rw [hU, Matrix.one_apply_eq]
    exact h
  · have h1 := trace_flag U G lam
    rw [← hd, Matrix.trace_mul_comm] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun a _ => by rw [hg a]

/-- `0 ≤ G ≤ 1`, `T ≤ 1`, and at most `m` eigenvalues of `T` are positive. -/
theorem trace_le_count {n : ℕ} (G T : Mat n n) (hT : T.IsHermitian)
    (hG0 : ∀ x, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re)
    (hG1 : ∀ x, (star x ⬝ᵥ (G *ᵥ x)).re ≤ (star x ⬝ᵥ x).re)
    (hT1 : ∀ x, (star x ⬝ᵥ (T *ᵥ x)).re ≤ (star x ⬝ᵥ x).re) (m : ℕ) (hm : m ≤ n)
    (hz : ∀ i : Fin n, m ≤ i.val → (eigs T hT).getD i.val 0 ≤ 0) :
    (G * T).trace.re ≤ m := by
  obtain ⟨q, hq, htr⟩ := trace_eig G T hT
  have hs : (∑ a : Fin n, if a.val < m then (1 : ℝ) else 0) = m := by
    rw [sum_fin_lt (fun _ => (1 : ℝ)) m hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  rw [htr, ← hs]
  refine Finset.sum_le_sum fun a _ => ?_
  have h0 := hG0 (q a)
  have h1 := hG1 (q a)
  rw [hq a, Complex.one_re] at h1
  have h2 : (eigs T hT).getD a.val 0 ≤ 1 :=
    eig_top_le T hT 1 (fun x => by rw [one_mul]; exact hT1 x) a
  split_ifs with ha
  · nlinarith
  · exact mul_nonpos_of_nonpos_of_nonneg (hz a (not_lt.1 ha)) h0

theorem trace_mul_nonneg {n : ℕ} (G T : Mat n n) (hT : T.IsHermitian)
    (hG0 : ∀ x, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re)
    (hT0 : ∀ x, 0 ≤ (star x ⬝ᵥ (T *ᵥ x)).re) : 0 ≤ (G * T).trace.re := by
  obtain ⟨q, -, htr⟩ := trace_eig G T hT
  rw [htr]
  refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ (hG0 _)
  exact eig_top_ge T hT 0 (fun x => by rw [zero_mul]; exact hT0 x) a

/-! ## 6. The bound for a weighted sum of changes -/

/-- What the certificate says about the small matrix `T`. -/
structure Small {k n : ℕ} (c : Fin k → ℝ) (B₀ E : Mat k n) (l : Fin n) (T : Mat n n) : Prop where
  herm : T.IsHermitian
  tr : T.trace.re = (n : ℝ) - 2
  le_one : ∀ x, (star x ⬝ᵥ (T *ᵥ x)).re ≤ (star x ⬝ᵥ x).re
  neg : ∀ (q : Fin n) (ρ : ℝ), ρ ≠ 0 →
    lkD c *ᵥ (fun s => B₀ s l) = (ρ : ℂ) • (fun s => E s q) → (T q q).re ≤ 0
  pos : ∀ (p q : Fin n) (ρ : ℝ), p ≠ l → ρ ≠ 0 →
    lkD c *ᵥ (fun s => B₀ s p) = (ρ : ℂ) • (fun s => E s q) → 0 ≤ (T q q).re

theorem engine_bound (hC : PrincipalCertP) {d k n : ℕ} (hn : n ≤ k) (h2 : 2 ≤ n) (A : Mat d d)
    (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hP : Principal X Y c) (hpos : ∀ i, 0 < c i)
    (f g : Mat k k) (η κ : Fin k → ℝ) (hη : Antitone η) (hκ : Antitone κ)
    (hηe : ∀ i : Fin k, (eigs _ hX).getD i.val 0 = η i)
    (hκe : ∀ i : Fin k, (eigs _ hY).getD i.val 0 = κ i)
    (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (hfd : Xᴴ * A * X = f * lkD η * fᴴ) (hgd : Yᴴ * A * Y = g * lkD κ * gᴴ)
    (B₀ E : Mat k n) (hB₀ : B₀ᴴ * B₀ = 1) (hE : Eᴴ * E = 1) (Z : Mat n n)
    (hZ : lkD c * B₀ = E * Z) (l : Fin n) (e : Fin k → ℝ) (hsum : ∑ a, e a = (n : ℝ) - 2)
    (hH : ∀ r ≤ k, (∑ a : Fin k, if a.val < r then e a else 0) ≤
      ∑ p, sgn l p * (gram f r B₀ p p).re)
    (hK : ∀ T, Small c B₀ E l T → ∀ r ≤ k,
      (gram g r E * T).trace.re ≤ ∑ a : Fin k, if a.val < r then e a else 0) :
    ∑ a, e a * change hX hY a ≤ Rm A hA c n := by
  obtain ⟨T, hT, hTt, hT1, hTs, htr⟩ := engine hC hn h2 A X Y c hA hP hpos B₀ E hB₀ hE Z hZ l
  have hxe : ∀ (p q : Fin n) (ρ : ℝ),
      lkD c *ᵥ (fun s => B₀ s p) = (ρ : ℂ) • (fun s => E s q) →
      |sgn l p - ‖(ρ : ℂ)‖ ^ 2 * (T q q).re| ≤ 1 := by
    intro p q ρ h
    have h1 := hTs (Pi.single p 1) ((ρ : ℂ) • Pi.single q 1) (by
      rw [mulVec_e, mulVec_smul, mulVec_e, h])
    rw [form_e, ip_e, ip_e, mulVec_e] at h1
    change |(lkD (sgn l) p p).re - _| ≤ ((Pi.single p 1 : Fin n → ℂ) p).re at h1
    rw [lkD_app, Complex.ofReal_re, Pi.single_eq_same,
      Complex.one_re] at h1
    exact h1
  have hρ : ∀ ρ : ℝ, ρ ≠ 0 → 0 < ‖(ρ : ℂ)‖ ^ 2 := fun ρ h =>
    pow_pos (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 h)) 2
  have hS : Small c B₀ E l T := by
    refine ⟨hT, hTt, fun x => (abs_le.1 (hT1 x)).2, fun q ρ h0 h => ?_, fun p q ρ hp h0 h => ?_⟩
    · have h1 := (abs_le.1 (hxe l q ρ h)).1
      have h3 : sgn l l = -1 := if_pos rfl
      rw [h3] at h1
      by_contra h4
      have h5 := mul_pos (hρ ρ h0) (not_le.1 h4)
      linarith
    · have h1 := (abs_le.1 (hxe p q ρ h)).2
      have h3 : sgn l p = 1 := if_neg hp
      rw [h3] at h1
      by_contra h4
      have h5 := mul_neg_of_pos_of_neg (hρ ρ h0) (not_le.1 h4)
      linarith
  have hHp : ∀ r, partialTr f (B₀ * lkD (sgn l) * B₀ᴴ) r = ∑ p, sgn l p * (gram f r B₀ p p).re :=
    fun r => by rw [partialTr_gram, trace_mul_lkD]
  have hsg : ∑ p : Fin n, sgn l p = (n : ℝ) - 2 := by
    have h : ∀ p : Fin n, sgn l p = 1 - if p = l then 2 else 0 := by
      intro p
      unfold sgn
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ l), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have h1 := trace_ge_of_partial f (B₀ * lkD (sgn l) * B₀ᴴ) η e hη
    (fun r hr => by rw [hHp]; exact hH r hr) (by
      rw [hHp, gram_full f hf B₀ hB₀, hsum, ← hsg]
      exact Finset.sum_congr rfl fun p _ => by rw [Matrix.one_apply_eq, Complex.one_re, mul_one])
  have h3 := trace_le_of_partial g (E * T * Eᴴ) κ e hκ
    (fun r hr => by rw [partialTr_gram]; exact hK T hS r hr) (by
      rw [partialTr_gram, gram_full g hg E hE, Matrix.one_mul, hTt, hsum])
  have h4 : f * diag η * fᴴ = Xᴴ * A * X := hfd.symm
  have h5 : g * diag κ * gᴴ = Yᴴ * A * Y := hgd.symm
  rw [h4] at h1
  rw [h5] at h3
  have h6 : ∑ a, e a * change hX hY a = ∑ a, η a * e a - ∑ a, κ a * e a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Endpoint.change
    rw [hηe, hκe]
    ring
  rw [h6]
  linarith

/-! ## 7. Vectors -/

theorem normalize {k : ℕ} (v : Fin k → ℂ) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ip ((r : ℂ) • v) ((r : ℂ) • v) = 1 := by
  have h0 : 0 < (star v ⬝ᵥ v).re := sp_dot_pos v hv
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (star v ⬝ᵥ v).re := ⟨_, rfl⟩
  rw [← hn] at h0
  have hvv : star v ⬝ᵥ v = (n : ℂ) := by
    refine Complex.ext (by rw [Complex.ofReal_re, hn]) ?_
    rw [Complex.ofReal_im]
    have h : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
    exact Complex.conj_eq_iff_im.1 h
  have hs := Real.sqrt_pos.2 h0
  refine ⟨(Real.sqrt n)⁻¹, inv_pos.2 hs, ?_⟩
  unfold ip
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, hvv, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have h : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ * n = 1 := by
    have h1 := Real.mul_self_sqrt h0.le
    have h2 := hs.ne'
    field_simp
    nlinarith
  rw [h, Complex.ofReal_one]

/-- `ip u` as a linear map. -/
def ipL {k : ℕ} (u : Fin k → ℂ) : (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun := ip u
  map_add' x y := dotProduct_add _ _ _
  map_smul' a x := dotProduct_smul _ _ _

/-- `v ↦ C v - ⟨e, C v⟩ e`. -/
def cut {k : ℕ} (c : Fin k → ℝ) (e : Fin k → ℂ) : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
  (lkD c).mulVecLin - (LinearMap.toSpanSingleton ℂ _ e) ∘ₗ (ipL e) ∘ₗ (lkD c).mulVecLin

theorem cut_apply {k : ℕ} (c : Fin k → ℝ) (e v : Fin k → ℂ) :
    cut c e v = lkD c *ᵥ v - ip e (lkD c *ᵥ v) • e := rfl

theorem ip_cut {k : ℕ} (c : Fin k → ℝ) (e v : Fin k → ℂ) (he : ip e e = 1) :
    ip e (cut c e v) = 0 := by
  rw [cut_apply]
  show star e ⬝ᵥ (_ - _) = 0
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h : star e ⬝ᵥ e = 1 := he
  rw [h, mul_one]
  exact sub_self _

theorem diag_inj {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (v : Fin k → ℂ)
    (h : lkD c *ᵥ v = 0) : v = 0 := by
  have h1 : (lkD fun i => (c i)⁻¹) * lkD c = 1 := by
    rw [lkD_mul]
    exact lkD_one _ fun i => inv_mul_cancel₀ (hpos i).ne'
  rw [← one_mulVec v, ← h1, ← mulVec_mulVec, h, mulVec_zero]

/-- `cut` is injective on the orthogonal complement of `u` when `C u = ρ e`. -/
theorem cut_ne_zero {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (u e v : Fin k → ℂ) (ρ : ℝ)
    (hρ : ρ ≠ 0) (hu : ip u u = 1) (hue : lkD c *ᵥ u = (ρ : ℂ) • e) (huv : ip u v = 0)
    (hv : cut c e v = 0) : v = 0 := by
  rw [cut_apply] at hv
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ip e (lkD c *ᵥ v) := ⟨_, rfl⟩
  rw [← ha] at hv
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  have h1 : lkD c *ᵥ (v - (a * (ρ : ℂ)⁻¹) • u) = 0 := by
    rw [mulVec_sub, mulVec_smul, hue, smul_smul, mul_assoc, inv_mul_cancel₀ hρ', mul_one]
    exact hv
  have h2 := diag_inj c hpos _ h1
  have h3 : v = (a * (ρ : ℂ)⁻¹) • u := sub_eq_zero.1 h2
  have h4 : ip u v = a * (ρ : ℂ)⁻¹ := by
    conv_lhs => rw [h3]
    show star u ⬝ᵥ (_ • u) = _
    rw [dotProduct_smul]
    have h5 : star u ⬝ᵥ u = 1 := hu
    rw [h5, smul_eq_mul, mul_one]
  rw [huv] at h4
  rw [h3, ← h4, zero_smul]

/-- A nonzero `u` in the top flag of `f` with `L u` in the bottom flag of `g`. -/
theorem cross_low {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (L : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (r : Fin k) :
    ∃ u : Fin k → ℂ, u ≠ 0 ∧ u ∈ low f (r.val + 1) ∧ L u ∈ high g r.val := by
  have hcard : (Finset.Ioi r).card + (Finset.Iio r).card < Module.finrank ℂ (Fin k → ℂ) := by
    rw [Fin.card_Ioi, Fin.card_Iio, Module.finrank_fin_fun]
    have := r.2
    omega
  obtain ⟨u, hu0, hu1, hu2⟩ := sp_exists_two (spCoord f) (fun a => spCoord g a ∘ₗ L) _ _ hcard
  exact ⟨u, hu0,
    (mem_low_coord f hf _ _).2 fun a ha => hu1 a (Finset.mem_Ioi.2 (Fin.lt_def.2 ha)),
    (mem_high_coord g hg _ _).2 fun a ha => hu2 a (Finset.mem_Iio.2 (Fin.lt_def.2 ha))⟩

/-- A nonzero `u` in the bottom flag of `f` with `L u` in the top flag of `g`. -/
theorem cross_high {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (L : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (r : Fin k) :
    ∃ u : Fin k → ℂ, u ≠ 0 ∧ u ∈ high f r.val ∧ L u ∈ low g (r.val + 1) := by
  have hcard : (Finset.Iio r).card + (Finset.Ioi r).card < Module.finrank ℂ (Fin k → ℂ) := by
    rw [Fin.card_Ioi, Fin.card_Iio, Module.finrank_fin_fun]
    have := r.2
    omega
  obtain ⟨u, hu0, hu1, hu2⟩ := sp_exists_two (spCoord f) (fun a => spCoord g a ∘ₗ L) _ _ hcard
  exact ⟨u, hu0,
    (mem_high_coord f hf _ _).2 fun a ha => hu1 a (Finset.mem_Iio.2 (Fin.lt_def.2 ha)),
    (mem_low_coord g hg _ _).2 fun a ha => hu2 a (Finset.mem_Ioi.2 (Fin.lt_def.2 ha))⟩

theorem low_mono {k : ℕ} (f : Mat k k) {r s : ℕ} (h : r ≤ s) : low f r ≤ low f s :=
  Submodule.span_mono fun _ ⟨a, ha, hv⟩ => ⟨a, ha.trans_le h, hv⟩

theorem high_anti {k : ℕ} (f : Mat k k) {r s : ℕ} (h : r ≤ s) : high f s ≤ high f r :=
  Submodule.span_mono fun _ ⟨a, ha, hv⟩ => ⟨a, h.trans ha, hv⟩

theorem ip_smul_right {k : ℕ} (a : ℂ) (u v : Fin k → ℂ) : ip u (a • v) = a * ip u v :=
  dotProduct_smul _ _ _

theorem ip_smul_left_real {k : ℕ} (a : ℝ) (u v : Fin k → ℂ) :
    ip ((a : ℂ) • u) v = (a : ℂ) * ip u v := by
  unfold ip
  rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]

theorem ip_symm_zero {k : ℕ} {u v : Fin k → ℂ} (h : ip u v = 0) : ip v u = 0 := by
  rw [ip_swap u v, h, star_zero]

/-- Partial sums of a coordinate vector. -/
theorem psum_single {k : ℕ} (i : Fin k) (r : ℕ) :
    (∑ a : Fin k, if a.val < r then (if a = i then (1 : ℝ) else 0) else 0) =
      if i.val < r then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg hb, ite_self]
  · intro h
    exact absurd (Finset.mem_univ i) h

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.engine
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.engine_bound
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.cut_ne_zero
