import TSALLIS.Core

/-! From blocks to `w^r ≤ 1 - w_A^r ⊗ 1 + 1 ⊗ w_B^r`, with `w_A` diagonal. -/

open Matrix Set Kronecker
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Diagonal block. -/
def bl (M : Matrix (A × B) (A × B) ℂ) (j : A) : Matrix B B ℂ := M.submatrix (Prod.mk j) (Prod.mk j)

/-- Block diagonal matrix. -/
def bd (F : A → Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

/-- Embedding of a block. -/
def em (j : A) : Matrix (A × B) B ℂ := Matrix.of fun p k => if p = (j, k) then 1 else 0

lemma mul_em (M : Matrix (A × B) (A × B) ℂ) (j : A) (p : A × B) (k : B) :
    (M * (em j : Matrix (A × B) B ℂ)) p k = M p (j, k) := by simp [em, mul_apply]

lemma em_mul (F : Matrix B B ℂ) (j : A) (p : A × B) (k : B) :
    ((em j : Matrix (A × B) B ℂ) * F) p k = if p.1 = j then F p.2 k else 0 := by
  obtain ⟨i, l⟩ := p
  by_cases h : i = j
  · simp [em, mul_apply, h]
  · simp [em, mul_apply, h]

lemma bd_herm {F : A → Matrix B B ℂ} (hF : ∀ j, (F j).IsHermitian) : (bd F).IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j
  · subst h; simpa [bd] using (hF i).apply k l
  · simp [bd, h, Ne.symm h]

lemma cfc_bd (f : ℝ → ℝ) {F : A → Matrix B B ℂ} (hF : ∀ j, (F j).IsHermitian) :
    cfc f (bd F) = bd fun j => cfc f (F j) := by
  ext p ⟨j, k⟩
  have h := intertwine f (hF j) (bd_herm hF) (em j) (by
    ext q l; rw [em_mul, mul_em]; by_cases h : q.1 = j <;> simp [bd, h])
  have := congrFun (congrFun h p) k
  rw [em_mul, mul_em] at this
  rw [← this]; by_cases h : p.1 = j <;> simp [bd, h]

lemma qf_bd (F : A → Matrix B B ℂ) (x : A × B → ℂ) :
    qf (bd F) x = ∑ j, qf (F j) fun k => x (j, k) := by
  simp only [qf, ← Complex.re_sum]
  congr 1
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, bd, of_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

lemma qf_sq {n : Type*} [Fintype n] {S : Matrix n n ℂ} (hS : S.IsHermitian) (x : n → ℂ) :
    qf (S * S) x = ‖WithLp.toLp 2 (S *ᵥ x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, qf, ← mulVec_mulVec, dotProduct_mulVec]
  have : star x ᵥ* S = star (S *ᵥ x) := by rw [star_mulVec, hS.eq]
  rw [this]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma half_sq {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : 0 ≤ X) :
    pw (1 / 2) X * pw (1 / 2) X = X := by
  have hh := (psd.1 hX).1
  conv_rhs => rw [← fc_id hh]
  rw [pw, fc_mul]
  refine fc_congr fun x hx => ?_
  rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (spec_nonneg (psd.1 hX) hx)]

/-- Lemma 1 of the paper, by Cauchy-Schwarz and without inverses. -/
lemma pinch {M : Matrix (A × B) (A × B) ℂ} (hM : 0 ≤ M) {a : A → ℝ} (ha : ∀ j, 0 ≤ a j)
    (h1 : ∑ j, a j = 1) {F : A → Matrix B B ℂ} (hF : ∀ j, 0 ≤ F j)
    (h : ∀ j, bl M j ≤ a j • F j) : M ≤ bd F := by
  refine le_of_qf (psd.1 hM).1 (bd_herm fun j => (psd.1 (hF j)).1) fun x => ?_
  have hSh : (pw (1 / 2) M).IsHermitian := cfc_herm _ _
  set S := pw (1 / 2) M
  have hSS : S * S = M := half_sq hM
  let y : A → (A × B → ℂ) := fun j p => if p.1 = j then x p else 0
  have hxy : x = ∑ j, y j := by ext p; simp [y]
  have q0 : ∀ j, 0 ≤ qf (F j) fun k => x (j, k) := fun j => by
    have := qf_mono (hF j) fun k => x (j, k); simpa [qf] using this
  have e1 : ∀ j, ‖WithLp.toLp 2 (S *ᵥ y j)‖ ^ 2 ≤ a j * qf (F j) fun k => x (j, k) := fun j => by
    rw [← qf_sq hSh, hSS]
    have h2 := qf_mono (h j) fun k => x (j, k)
    have e2 : qf (a j • F j) (fun k => x (j, k)) = a j * qf (F j) fun k => x (j, k) := by
      simp [qf, smul_mulVec, dotProduct_smul]
    rw [e2] at h2
    refine le_trans (le_of_eq ?_) h2
    simp only [qf]; congr 1
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, y, bl, submatrix_apply, Pi.star_apply]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ite_true]; congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    · intro i _ hi; simp [hi]
    · simp
  have e3 : ∀ j, ‖WithLp.toLp 2 (S *ᵥ y j)‖ ≤ √(a j) * √(qf (F j) fun k => x (j, k)) := fun j => by
    rw [← Real.sqrt_mul (ha j)]; exact Real.le_sqrt_of_sq_le (e1 j)
  have e4 : ‖WithLp.toLp 2 (S *ᵥ x)‖ ≤ √(qf (bd F) x) := by
    have e5 : WithLp.toLp 2 (S *ᵥ x) = ∑ j, WithLp.toLp 2 (S *ᵥ y j) := by
      conv_lhs => rw [hxy, mulVec_sum]
      ext p; simp
    rw [e5, qf_bd]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => e3 j).trans ?_)
    refine (Real.sum_sqrt_mul_sqrt_le _ ha q0).trans ?_
    rw [h1, Real.sqrt_one, one_mul]
  have e6 : 0 ≤ qf (bd F) x := by rw [qf_bd]; exact Finset.sum_nonneg fun j _ => q0 j
  rw [← hSS, qf_sq hSh]
  calc _ ≤ √(qf (bd F) x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e4 2
    _ = _ := Real.sq_sqrt e6

/-- Lemma B of the paper in block form, for `0 < r`. -/
lemma blockB {W b : Matrix B B ℂ} {a r : ℝ} (hW : 0 ≤ W) (hWb : W ≤ b) (hWa : W ≤ a • 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) :
    W ≤ a • cfc (fun t : ℝ => (1 - a ^ r + t ^ r) ^ r⁻¹) b := by
  have hb := hW.trans hWb
  have hbh := (psd.1 hb).1
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0] at hWa ⊢; simpa using hWa
  set l := a ^ r with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos h0 r
  have hl1 : l ≤ 1 := Real.rpow_le_one ha0 ha1 hr.le
  have hD : ∀ t : ℝ, 0 ≤ t → 0 < (1 - l) * t + l * a := fun t ht => by
    have := mul_nonneg (sub_nonneg.2 hl1) ht; positivity
  -- harmonic mean
  have H : W ≤ cfc (fun t : ℝ => a * (t / ((1 - l) * t + l * a))) b := by
    rcases hl1.eq_or_lt with h1 | h1
    · refine hWb.trans (le_of_eq ?_)
      conv_lhs => rw [← fc_id hbh]
      refine fc_congr fun t _ => ?_
      rw [h1, sub_self, zero_mul, zero_add, one_mul, mul_div_cancel₀ _ h0.ne']
    have hl1' : 0 < 1 - l := by linarith
    set Y := cfc (fun t : ℝ => (1 - l) * t / ((1 - l) * t + l * a)) b with hY
    set Z := cfc (fun t : ℝ => l * a / ((1 - l) * t + l * a)) b with hZ
    have hYh : Y.IsHermitian := cfc_herm _ _
    have hZh : Z.IsHermitian := cfc_herm _ _
    have hYZ : Z = 1 - Y := by
      have h1 : cfc (fun _ : ℝ => (1 : ℝ)) b = 1 := by rw [fc_const 1 hbh, one_smul]
      rw [← h1, hY, hZ, fc_sub]
      refine fc_congr fun t ht => ?_
      have := (hD t (spec_nonneg (psd.1 hb) ht)).ne'
      field_simp; ring
    have p1 := smul_nn (show 0 ≤ (l * (1 - l))⁻¹ by positivity)
      (hconj_nn hW ((herm_smul_one (1 - l)).sub hYh))
    have p2 := smul_nn (inv_pos.2 hl1').le (sub_nonneg.2 (hconj_mono hWa hYh))
    have p3 := smul_nn (inv_pos.2 hl0).le (sub_nonneg.2 (hconj_mono hWb hZh))
    have e : cfc (fun t : ℝ => a * (t / ((1 - l) * t + l * a))) b
        = (1 - l)⁻¹ • (Y * (a • 1) * Y) + l⁻¹ • (Z * b * Z) := by
      have ib : Z * b * Z = Z * cfc (fun x : ℝ => x) b * Z := by rw [fc_id hbh]
      rw [← fc_const _ hbh, ib]
      rw [hY, hZ, fc_mul, fc_mul, fc_mul, fc_mul, fc_smul, fc_smul, fc_add]
      refine fc_congr fun t ht => ?_
      have := (hD t (spec_nonneg (psd.1 hb) ht)).ne'
      field_simp
    rw [e, ← sub_nonneg]
    convert add_nonneg (add_nonneg p1 p2) p3 using 1
    have e1 : (l * (1 - l))⁻¹ • (((1 - l) • 1 - Y) * W * ((1 - l) • 1 - Y))
        = (1 - l)⁻¹ • (Y * W * Y) + l⁻¹ • ((1 - Y) * W * (1 - Y)) - W := by
      have c1 : (l * (1 - l))⁻¹ * ((1 - l) * (1 - l)) = l⁻¹ - 1 := by field_simp
      have c2 : (l * (1 - l))⁻¹ * (1 - l) = l⁻¹ := by field_simp
      have c3 : (l * (1 - l))⁻¹ = (1 - l)⁻¹ + l⁻¹ := by field_simp; ring
      have : ((1 - l) • 1 - Y) * W * ((1 - l) • 1 - Y)
        = ((1 - l) * (1 - l)) • W - (1 - l) • (Y * W + W * Y) + Y * W * Y := by nc
      rw [this, smul_add, smul_sub, smul_smul, smul_smul, c1, c2, c3]; nc
    rw [e1, hYZ, smul_sub, smul_sub]; abel
  refine H.trans ?_
  rw [fc_smul]
  refine fc_mono fun t ht => mul_le_mul_of_nonneg_left ?_ ha0
  have t0 := spec_nonneg (psd.1 hb) ht
  have Y0 : 0 ≤ 1 - l + t ^ r := by have := Real.rpow_nonneg t0 r; linarith
  rcases t0.eq_or_lt with h | h
  · rw [← h, zero_div]; rw [← h] at Y0; exact Real.rpow_nonneg Y0 _
  have hv : 0 < t / a := by positivity
  have g1 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hl1) hl0.le zero_le_one
    (Real.rpow_nonneg hv.le r) (by ring)
  have g2 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hl1) hl0.le zero_le_one
    (inv_nonneg.2 hv.le) (by ring)
  rw [Real.one_rpow, one_mul, mul_one] at g1 g2
  have e1 : l * (t / a) ^ r = t ^ r := by
    rw [Real.div_rpow t0 ha0, ← hl]; field_simp
  rw [e1] at g1
  have g3 : (t / a) ^ l ≤ (1 - l + t ^ r) ^ r⁻¹ := by
    have := Real.rpow_le_rpow (by positivity) g1 (inv_pos.2 hr).le
    rwa [← Real.rpow_mul hv.le, ← Real.rpow_mul hv.le,
      show r * l * r⁻¹ = l by field_simp] at this
  have hvl : 0 < (t / a) ^ l := Real.rpow_pos_of_pos hv l
  rw [Real.inv_rpow hv.le] at g2
  have e2 : t / ((1 - l) * t + l * a) = (1 - l + l * (t / a)⁻¹)⁻¹ := by
    have := (hD t t0).ne'
    have h3 : 1 - l + l * (t / a)⁻¹ = ((1 - l) * t + l * a) / t := by field_simp
    rw [h3, inv_div]
  rw [e2]
  exact (inv_le_of_inv_le₀ hvl g2).trans g3

/-- Marginal on `B`. -/
def mB (w : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ := ∑ j, bl w j

lemma bl_nn {w : Matrix (A × B) (A × B) ℂ} (hw : 0 ≤ w) (j : A) : 0 ≤ bl w j :=
  psd.2 ((psd.1 hw).submatrix _)

lemma bl_le {w : Matrix (A × B) (A × B) ℂ} (hw : 0 ≤ w) (j : A) : bl w j ≤ mB w :=
  Finset.single_le_sum (f := fun j => bl w j) (fun i _ => bl_nn hw i) (Finset.mem_univ j)

/-- `(L_r)` in block form, every `r > 0`. -/
theorem Lr {w : Matrix (A × B) (A × B) ℂ} (hw : 0 ≤ w) {a : A → ℝ}
    (ha : ∀ j, (bl w j).trace.re = a j) (h1 : ∑ j, a j = 1) {r : ℝ} (hr : 0 < r) :
    pw r w ≤ bd fun j => (1 - a j ^ r) • 1 + pw r (mB w) := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => ha j ▸ tr_nn (bl_nn hw j)
  have ha1 : ∀ j, a j ≤ 1 := fun j => h1 ▸ Finset.single_le_sum (fun i _ => ha0 i) (Finset.mem_univ j)
  have hb : 0 ≤ mB w := Finset.sum_nonneg fun j _ => bl_nn hw j
  have hbh := (psd.1 hb).1
  have hF : ∀ j, 0 ≤ (1 - a j ^ r) • (1 : Matrix B B ℂ) + pw r (mB w) := fun j =>
    add_nonneg (smul_nn (sub_nonneg.2 (Real.rpow_le_one (ha0 j) (ha1 j) hr.le)) (psd.2 .one))
      (pw_nn hb r)
  have hmtr : (mB w).trace.re = 1 := by
    rw [mB, trace_sum, Complex.re_sum, ← h1]; exact Finset.sum_congr rfl fun j _ => ha j
  rcases le_or_gt r 1 with hr1 | hr1
  · -- Lemma B and Loewner-Heinz
    have p := pinch hw ha0 h1
      (F := fun j => cfc (fun t : ℝ => (1 - a j ^ r + t ^ r) ^ r⁻¹) (mB w))
      (fun j => fc_nonneg fun t ht => by
        have := Real.rpow_nonneg (spec_nonneg (psd.1 hb) ht) r
        have := Real.rpow_le_one (ha0 j) (ha1 j) hr.le
        exact Real.rpow_nonneg (by linarith) _)
      (fun j => blockB (bl_nn hw j) (bl_le hw j) (ha j ▸ le_tr (psd.1 (bl_nn hw j)))
        (ha0 j) (ha1 j) hr)
    refine (pw_mono hw p ⟨hr.le, hr1⟩).trans (le_of_eq ?_)
    rw [pw, cfc_bd _ fun j => cfc_herm _ _]
    congr 1; ext1 j
    rw [fc_comp _ _ hbh, pw, ← fc_const _ hbh, fc_add]
    refine fc_congr fun t ht => ?_
    have := Real.rpow_nonneg (spec_nonneg (psd.1 hb) ht) r
    have := Real.rpow_le_one (ha0 j) (ha1 j) hr.le
    rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  · refine pinch (pw_nn hw r) ha0 h1 hF fun j => ?_
    have hSh : (pw (1 / 2) w).IsHermitian := cfc_herm _ _
    have hSS : pw (1 / 2) w * pw (1 / 2) w = w := half_sq hw
    have hSpS : pw (1 / 2) w * pw (r - 1) w * pw (1 / 2) w = pw r w := by
      simp only [pw]; rw [fc_mul, fc_mul]
      refine fc_congr fun x hx => ?_
      have x0 := spec_nonneg (psd.1 hw) hx
      rw [← Real.rpow_add_of_nonneg x0 (by norm_num) (by linarith),
        ← Real.rpow_add_of_nonneg x0 (by linarith) (by norm_num)]
      congr 1; ring
    set S := pw (1 / 2) w
    let G : A → Matrix B (A × B) ℂ := fun i => S.submatrix (Prod.mk i) id
    have hGH : ∀ i, (G i)ᴴ = S.submatrix id (Prod.mk i) := fun i => by
      simp only [G, conjTranspose_submatrix, hSh.eq]
    have g1 : ∀ i, G i * (G i)ᴴ = bl w i := fun i => by
      rw [hGH, ← hSS]; ext k l; simp [G, bl, mul_apply]
    have g2 : ∑ i, (G i)ᴴ * G i = w := by
      simp only [hGH]; nth_rw 1 [← hSS]
      ext p q; simp [G, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    have g3 : G j * pw (r - 1) w * (G j)ᴴ = bl (pw r w) j := by
      rw [hGH, ← hSpS]; ext k l; simp [G, bl, mul_apply]
    have hκ : 0 ≤ w - (G j)ᴴ * G j := by
      rw [sub_nonneg]; refine le_trans ?_ g2.le
      exact Finset.single_le_sum (f := fun i => (G i)ᴴ * G i)
        (fun i _ => psd.2 (posSemidef_conjTranspose_mul_self _)) (Finset.mem_univ j)
    have hwtr : w.trace.re = 1 := by
      rw [← hmtr, mB, trace_sum]; congr 1
      simp [trace, bl, Fintype.sum_prod_type]
    have hat : a j = (G j * (G j)ᴴ).trace.re := by rw [g1, ha]
    have := block (G j) hκ (sub_nonneg.2 (bl_le hw j)) hat
      (by rw [trace_sub, Complex.sub_re, trace_mul_comm, ← hat, hwtr]; ring)
      (by rw [trace_sub, Complex.sub_re, hmtr, ha]; ring) (show 0 < r - 1 by linarith)
    rwa [add_sub_cancel, g1, add_sub_cancel, g3, sub_add_cancel] at this

end TSALLIS
