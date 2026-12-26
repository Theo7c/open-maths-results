/-
LINK 3, part B. Steps 4 and 6, equal signs, and the limit to right angles.
-/
import RitzK3.MultipliersA

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-- Singular frame of `diag t` on an isometry, for any positive `t`. -/
theorem ml_sframe (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) {m : ℕ} (P : LkM 3 m) (hP : Pᴴ * P = 1) :
    ∃ (V : LkM m m) (r : Fin m → ℝ) (B : LkM 3 m), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Bᴴ * B = 1 ∧
      lkD t * (P * V) = B * lkD r ∧ ∀ j, 0 < r j := by
  obtain ⟨V, lam, -, -, hV1, hV2, hd⟩ :=
    sp_diag _ (isHermitian_conjTranspose_mul_self (lkD t * P))
  have hPV : (P * V)ᴴ * (P * V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hV1]
  have hgram : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) = lkD lam := by
    have h1 : (lkD t * (P * V))ᴴ * (lkD t * (P * V)) =
        Vᴴ * ((lkD t * P)ᴴ * (lkD t * P)) * V := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h3 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hd, h3, hV1, Matrix.one_mul, Matrix.mul_one]
  have hpos : ∀ j, 0 < lam j := by
    intro j
    have h1 := lk_col (P * V) j
    rw [hPV, Matrix.one_apply_eq, Complex.one_re] at h1
    have h2 := lkN_pos _ (lk_diag_ne ht _ h1)
    have h3 := lk_col (lkD t * (P * V)) j
    rw [hgram, lkD_app, Complex.ofReal_re] at h3
    rw [← h3]
    exact h2
  obtain ⟨r, hr⟩ : ∃ r : Fin m → ℝ, ∀ j, r j = Real.sqrt (lam j) := ⟨_, fun j => rfl⟩
  have hr0 : ∀ j, 0 < r j := fun j => by rw [hr]; exact Real.sqrt_pos.2 (hpos j)
  have hr2 : ∀ j, lam j = r j * r j := fun j => by rw [hr, Real.mul_self_sqrt (hpos j).le]
  refine ⟨V, r, lkD t * (P * V) * lkD fun j => (r j)⁻¹, hV1, hV2, ?_, ?_, hr0⟩
  · have h1 : (lkD t * (P * V) * lkD fun j => (r j)⁻¹)ᴴ *
        (lkD t * (P * V) * lkD fun j => (r j)⁻¹) =
        (lkD fun j => (r j)⁻¹) * ((lkD t * (P * V))ᴴ * (lkD t * (P * V))) *
          lkD fun j => (r j)⁻¹ := by
      rw [conjTranspose_mul (lkD t * (P * V)), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hgram, lkD_mul, lkD_mul]
    refine lkD_one _ fun j => ?_
    have h2 := (hr0 j).ne'
    rw [hr2 j]
    field_simp
  · rw [Matrix.mul_assoc _ (lkD fun j => (r j)⁻¹), lkD_mul,
      lkD_one _ fun j => inv_mul_cancel₀ (hr0 j).ne', Matrix.mul_one]

/-- Transport with a singular frame. -/
theorem ml_tr (H K : LkM 3 3) (hH : H.IsHermitian) (hK : K.IsHermitian) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (I : Finset (Fin 3)) (m : ℕ) (hI : I.card = m) :
    ∃ (a b : LkM 3 m) (r : Fin m → ℝ), aᴴ * a = 1 ∧ bᴴ * b = 1 ∧ (∀ j, 0 < r j) ∧
      lkD t * a = b * lkD r ∧
      ∑ i ∈ I, ((eigs H hH).getD (i : ℕ) 0 - (eigs K hK).getD (i : ℕ) 0) ≤
        ∑ l, (((aᴴ * H * a) l l).re - ((bᴴ * K * b) l l).re) := by
  obtain ⟨a, ha, htr⟩ := lk_transport H K hH hK t ht I m hI
  obtain ⟨V, r, B, hV1, hV2, hB, htB, hr⟩ := ml_sframe t ht a ha
  have h1 := htr B hB ⟨lkD r * Vᴴ, by
    rw [← Matrix.mul_assoc, ← htB, Matrix.mul_assoc, Matrix.mul_assoc a, hV2, Matrix.mul_one]⟩
  have h2 : ((a * V)ᴴ * H * (a * V)).trace = (aᴴ * H * a).trace := by
    have h3 : (a * V)ᴴ * H * (a * V) = Vᴴ * (aᴴ * H * a * V) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc _ V, hV2, Matrix.mul_one]
  refine ⟨a * V, B, r, ?_, hB, hr, htB, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, ha, Matrix.one_mul, hV1]
  · rw [← h2, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib] at h1
    exact h1

/-- **Three indices, any signs.** -/
theorem ml_three {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i)
    (tau : ℕ → ℝ) (htau : Antitone tau) (htau0 : ∀ j, 0 ≤ tau j)
    (hL : ∀ (F F' : LkM 3 3) (r : Fin 3 → ℝ), (∀ l, 0 < r l) → lkD t * F = F' * lkD r →
      ∀ e, e < 3 → MlLevel c F F' (tau e) e) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * tau j := by
  obtain ⟨h, hh⟩ : ∃ h : Fin 3 → ℝ, ∀ i, h i = (eigs _ hXA).getD (i : ℕ) 0 := ⟨_, fun i => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 3 → ℝ, ∀ i, κ i = (eigs _ hYA).getD (i : ℕ) 0 := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin 3), I = Finset.univ.filter fun i => κ i ≤ h i := ⟨_, rfl⟩
  have htot : total A X Y hXA hYA = ∑ i ∈ I, (h i - κ i) + ∑ i ∈ Iᶜ, (κ i - h i) := by
    have h1 : total A X Y hXA hYA = ∑ i, |h i - κ i| :=
      Finset.sum_congr rfl fun i _ => by rw [hh, hκ]
    rw [h1, ← Finset.sum_add_sum_compl I]
    congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · rw [hI, Finset.mem_filter] at hi
      exact abs_of_nonneg (sub_nonneg.2 hi.2)
    · rw [Finset.mem_compl, hI, Finset.mem_filter] at hi
      have h2 : h i < κ i := not_le.1 fun h3 => hi ⟨Finset.mem_univ i, h3⟩
      rw [abs_of_neg (sub_neg.2 h2), neg_sub]
  obtain ⟨m, hm⟩ : ∃ m, I.card = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Iᶜ.card = n := ⟨_, rfl⟩
  have hmn : m + n = 3 := by
    rw [← hm, ← hn, Finset.card_add_card_compl, Fintype.card_fin]
  obtain ⟨a, b, r, ha, hb, hr, hab, h1⟩ := ml_tr _ _ hXA hYA t ht I m hm
  obtain ⟨b2, a2, r2, hb2, ha2, hr2, hab2, h2⟩ :=
    ml_tr _ _ hYA hXA (fun i => (t i)⁻¹) (fun i => inv_pos.2 (ht i)) Iᶜ n hn
  have hab2' : lkD t * a2 = b2 * lkD fun l => (r2 l)⁻¹ := by
    have h3 : lkD t * (a2 * lkD r2) = b2 := by
      rw [← hab2, ← Matrix.mul_assoc, lkD_mul, lkD_one _ fun i => mul_inv_cancel₀ (ht i).ne',
        Matrix.one_mul]
    rw [← h3, Matrix.mul_assoc, Matrix.mul_assoc, lkD_mul,
      lkD_one _ fun i => mul_inv_cancel₀ (hr2 i).ne', Matrix.mul_one]
  let e : Fin 3 ≃ Fin m ⊕ Fin n := (finCongr hmn.symm).trans finSumFinEquiv.symm
  let F : LkM 3 3 := (fromCols a a2).submatrix id e
  let F' : LkM 3 3 := (fromCols b b2).submatrix id e
  let p : Fin 3 → Bool := fun l => (e l).isLeft
  let s : Fin 3 → ℝ := fun l => Sum.elim r (fun l => (r2 l)⁻¹) (e l)
  have horth : ∀ (u : LkM 3 m) (v : LkM 3 n), uᴴ * u = 1 → vᴴ * v = 1 →
      MlOrth p ((fromCols u v).submatrix id e) := by
    intro u v hu hv l l' hll
    have g : (((fromCols u v).submatrix id e)ᴴ * (fromCols u v).submatrix id e) l l' =
        ((fromCols u v)ᴴ * fromCols u v) (e l) (e l') := rfl
    have hinj : (l = l') ↔ (e l = e l') := e.injective.eq_iff.symm
    rw [g]
    simp only [hinj]
    have hll' : (e l).isLeft = (e l').isLeft := hll
    generalize e l = x at hll' ⊢
    generalize e l' = y at hll' ⊢
    rcases x with x | x <;> rcases y with y | y
    · have g2 : ((fromCols u v)ᴴ * fromCols u v) (Sum.inl x) (Sum.inl y) = (uᴴ * u) x y := rfl
      rw [g2, hu, Matrix.one_apply]
      simp only [Sum.inl.injEq]
    · simp at hll'
    · simp at hll'
    · have g2 : ((fromCols u v)ᴴ * fromCols u v) (Sum.inr x) (Sum.inr y) = (vᴴ * v) x y := rfl
      rw [g2, hv, Matrix.one_apply]
      simp only [Sum.inr.injEq]
  have hs : ∀ l, 0 < s l := by
    intro l
    show 0 < Sum.elim r (fun l => (r2 l)⁻¹) (e l)
    rcases e l with x | x
    · exact hr x
    · exact inv_pos.2 (hr2 x)
  have hTF : lkD t * F = F' * lkD s := by
    ext i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    show (t i : ℂ) * fromCols a a2 i (e l) =
      fromCols b b2 i (e l) * ((Sum.elim r (fun l => (r2 l)⁻¹) (e l) : ℝ) : ℂ)
    rcases e l with x | x
    · have g := congrFun (congrFun hab i) x
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g
      exact g
    · have g := congrFun (congrFun hab2' i) x
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g
      exact g
  have hkey := ml_key hd A hA X Y hX hY c hc0 hXY p F F' (horth a a2 ha ha2) (horth b b2 hb hb2)
    tau htau htau0 (hL F F' s hs hTF)
  refine le_trans ?_ hkey
  have hsum : ∑ l, (if p l then (1 : ℝ) else -1) *
      (((Fᴴ * (Xᴴ * A * X) * F) l l).re - ((F'ᴴ * (Yᴴ * A * Y) * F') l l).re) =
      ∑ x : Fin m ⊕ Fin n, (if x.isLeft then (1 : ℝ) else -1) *
        ((((fromCols a a2)ᴴ * (Xᴴ * A * X) * fromCols a a2) x x).re -
          (((fromCols b b2)ᴴ * (Yᴴ * A * Y) * fromCols b b2) x x).re) :=
    Equiv.sum_comp e fun x : Fin m ⊕ Fin n => (if x.isLeft then (1 : ℝ) else -1) *
        ((((fromCols a a2)ᴴ * (Xᴴ * A * X) * fromCols a a2) x x).re -
          (((fromCols b b2)ᴴ * (Yᴴ * A * Y) * fromCols b b2) x x).re)
  rw [hsum, Fintype.sum_sum_type, htot]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hh, hκ])) (h1.trans ?_)
    refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [Sum.isLeft_inl, if_pos rfl, one_mul]
    rfl
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hh, hκ])) (h2.trans ?_)
    refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [Sum.isLeft_inr, if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    rfl

/-- **Step 4** for `c 0 > 0`. -/
theorem ml_step4_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c 0 := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨t, -, ht1, hct⟩ := lk_mult c hc h0
  have ht : ∀ i, 0 < t i := fun i => zero_lt_one.trans_le (ht1 i)
  refine ml_three hd A hA X Y hX hY c hc0 hXY hXA hYA t ht (fun _ => lkTau c 0)
    (fun _ _ _ => le_rfl) (fun _ => lkTau_nonneg c 0) fun F F' r hr hF e _ => ?_
  exact ⟨t, r, fun _ => c 0, ∅, ht, fun l => (hr l).ne', hF,
    fun _ => ⟨hc0 0, hc1 0, le_of_eq (lkTau_of_lt c 0 (by norm_num)).symm⟩, fun _ _ _ _ _ => rfl,
    Nat.zero_le _, fun i _ => hct i⟩

/-- **Step 6** for `c 0 > 0`: at most two distinct angles. -/
theorem ml_step6_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (h2 : c 0 = c 1 ∨ c 1 = c 2)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0.le.trans (hc (Fin.zero_le i))
  have hc1 := lk_cos_le X Y c hX hY hXY
  obtain ⟨t, -, ht1, hct⟩ := lk_mult c hc h0
  have ht : ∀ i, 0 < t i := fun i => zero_lt_one.trans_le (ht1 i)
  refine ml_three hd A hA X Y hX hY c hc0 hXY hXA hYA t ht (lkTau c)
    (lkTau_antitone c hc hc0 hc1) (lkTau_nonneg c) fun F F' r hr hF e he => ?_
  have hlow : ∀ e : ℕ, lkTau c 0 ≤ lkTau c e → MlLevel c F F' (lkTau c e) e := fun e h =>
    ⟨t, r, fun _ => c 0, ∅, ht, fun l => (hr l).ne', hF,
      fun _ => ⟨hc0 0, hc1 0, (le_of_eq (lkTau_of_lt c 0 (by norm_num)).symm).trans h⟩,
      fun _ _ _ _ _ => rfl, Nat.zero_le _, fun i _ => hct i⟩
  -- the rescaled multiplier
  have hhigh : ∀ (e : ℕ) (j : Fin 3) (B : Finset (Fin 3)), Real.sqrt (1 - c j ^ 2) ≤ lkTau c e →
      B.card ≤ e → (∀ i, i ∉ B → t i = t j ∧ c i = c j) → MlLevel c F F' (lkTau c e) e := by
    intro e j B h1 hB h
    have hj := inv_pos.2 (ht j)
    refine ⟨fun i => (t j)⁻¹ * t i, fun l => (t j)⁻¹ * r l, fun _ => c j, B,
      fun i => mul_pos hj (ht i), fun l => (mul_pos hj (hr l)).ne', ?_,
      fun _ => ⟨hc0 j, hc1 j, h1⟩, fun _ _ _ _ _ => rfl, hB, fun i hi => ?_⟩
    · ext i l
      have g := congrFun (congrFun hF i) l
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at g ⊢
      push_cast
      linear_combination ((t j : ℂ)⁻¹) * g
    · obtain ⟨g1, g2⟩ := h i hi
      simp only
      rw [g1, g2, inv_mul_cancel₀ (ht j).ne']
      ring
  interval_cases e
  · exact hlow 0 le_rfl
  · rcases h2 with h2 | h2
    · refine hlow 1 (le_of_eq ?_)
      rw [lkTau_of_lt c 0 (by norm_num), lkTau_of_lt c 1 (by norm_num)]
      show Real.sqrt (1 - c 0 ^ 2) = Real.sqrt (1 - c 1 ^ 2)
      rw [h2]
    · have h12 : t 2 = t 1 := by
        have g1 := hct 1
        have g2 := hct 2
        rw [← h2] at g2
        have g3 : (t 2 - t 1) * (c 0 * (t 1 + t 2) - 2 * c 1) = 0 := by linear_combination g1 - g2
        rcases mul_eq_zero.1 g3 with g4 | g4
        · linarith
        · have g5 : c 0 * (t 1 * t 2 - 1) = 0 := by linear_combination t 1 * g4 + g1
          have g6 := (mul_eq_zero.1 g5).resolve_left h0.ne'
          nlinarith [ht1 1, ht1 2, mul_nonneg (sub_nonneg.2 (ht1 1)) (sub_nonneg.2 (ht1 2))]
      refine hhigh 1 1 {0} (le_of_eq (lkTau_of_lt c 1 (by norm_num)).symm) (by simp) ?_
      intro i hi
      fin_cases i
      · simp at hi
      · exact ⟨rfl, rfl⟩
      · exact ⟨h12, h2.symm⟩
  · refine hhigh 2 2 {0, 1} (le_of_eq (lkTau_of_lt c 2 (by norm_num)).symm) (by simp) ?_
    intro i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · exact ⟨rfl, rfl⟩

/-! ## The limit `c 0 → 0` -/

/-- A bound on `total` for all tilted frames passes to the limit. -/
theorem ml_lim {d : ℕ} (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian)
    (R : ℝ) (h : ∀ (e : ℝ) (c' : Fin 3 → ℝ) (hH : ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian),
      (lkTilt X Y c e)ᴴ * lkTilt X Y c e = 1 → Xᴴ * lkTilt X Y c e = lkD c' → Monotone c' →
      0 < c' 0 → (∀ i, c i ≤ c' i) → (∀ i j, c i = c j → c' i = c' j) →
      total A X (lkTilt X Y c e) hXA hH ≤ R) : total A X Y hXA hYA ≤ R := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hH : ∀ e, ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian := fun e =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hYc := lkTilt_cont X Y c hc0
  have hcont : Continuous fun e => total A X (lkTilt X Y c e) hXA (hH e) := by
    refine continuous_finsetSum _ fun i _ => (continuous_const.sub ?_).abs
    exact lk_eigs_cont (fun e => (lkTilt X Y c e)ᴴ * A * lkTilt X Y c e)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  have h0 : total A X Y hXA hYA = total A X (lkTilt X Y c 0) hXA (hH 0) := by
    unfold total
    rw [lk_eigs_congr (by rw [lkTilt_zero]) (hH 0) hYA]
  rw [h0]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := lk_tilt X Y hX hY c hc hc0 hc1 hXY e he
  refine h e c' (hH e) h1 h2 h3 h4 h5 fun i j hij => ?_
  have h6 : ∀ l, (c' l : ℂ) = ((c l : ℂ) + ((|e| : ℝ) : ℂ)) *
      (((Real.sqrt (1 + 2 * |e| * c l + |e| ^ 2))⁻¹ : ℝ) : ℂ) := by
    intro l
    have h7 := congrFun (congrFun h2 l) l
    unfold lkTilt at h7
    rw [lkD_app, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, hX, hXY,
      Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, lkD_app,
      smul_eq_mul, mul_one] at h7
    exact h7.symm
  have h8 : (c' i : ℂ) = (c' j : ℂ) := by rw [h6, h6, hij]
  exact_mod_cast h8

theorem mlTau_le {c c' : Fin 3 → ℝ} (hc0 : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ c' i) (j : ℕ) :
    lkTau c' j ≤ lkTau c j := by
  unfold lkTau
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  by_cases hj : j < 3
  · rw [dif_pos hj, dif_pos hj]
    exact pow_le_pow_left₀ (hc0 _) (h _) 2
  · rw [dif_neg hj, dif_neg hj]

/-- **Step 4.** -/
theorem ml_step4 {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c 0 := by
  refine ml_lim A hA X Y hX hY c hc hc0 hXY hXA hYA _ fun e c' hH h1 h2 h3 h4 h5 _ => ?_
  refine (ml_step4_pos hd A hA X _ hX h1 c' h3 h4 h2 hXA hH).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 0) (sp_spread_nonneg A hA _)

/-- **Step 6.** -/
theorem ml_step6 {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (h2 : c 0 = c 1 ∨ c 1 = c 2)
    (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    total A X Y hXA hYA ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  refine ml_lim A hA X Y hX hY c hc hc0 hXY hXA hYA _ fun e c' hH h1 g2 h3 h4 h5 h6 => ?_
  refine (ml_step6_pos hd A hA X _ hX h1 c' h3 h4 g2 (h2.imp (h6 0 1) (h6 1 2)) hXA hH).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 j) (sp_spread_nonneg A hA _)

/-- The two one-sided sums, for changes of one sign. -/
theorem ml_same_pos {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (h0 : 0 < c 0)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    |∑ i : Fin 3, ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0)| ≤
      ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  have h1 := lk_same_sign A hA X Y hX hY c hc h0 hXY hXA hYA Finset.univ 3 (by simp) (by omega)
  have h2 := lk_same_sign A hA Y X hY hX c hc h0 (lk_cos_symm X Y c hXY) hYA hXA Finset.univ 3
    (by simp) (by omega)
  refine abs_le.2 ⟨?_, h1⟩
  rw [Finset.sum_sub_distrib] at h2 ⊢
  linarith

/-- **Equal signs.** -/
theorem ml_same {d : ℕ} (hd : 6 ≤ d) (A : LkM d d) (hA : A.IsHermitian) (X Y : LkM d 3)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (c : Fin 3 → ℝ) (hc : Monotone c) (hc0 : ∀ i, 0 ≤ c i)
    (hXY : Xᴴ * Y = lkD c) (hXA : (Xᴴ * A * X).IsHermitian) (hYA : (Yᴴ * A * Y).IsHermitian) :
    |∑ i : Fin 3, ((eigs _ hXA).getD (i : ℕ) 0 - (eigs _ hYA).getD (i : ℕ) 0)| ≤
      ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
  have hc1 := lk_cos_le X Y c hX hY hXY
  have hH : ∀ e, ((lkTilt X Y c e)ᴴ * A * lkTilt X Y c e).IsHermitian := fun e =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hYc := lkTilt_cont X Y c hc0
  have hcont : Continuous fun e => |∑ i : Fin 3, ((eigs _ hXA).getD (i : ℕ) 0 -
      (eigs _ (hH e)).getD (i : ℕ) 0)| := by
    refine (continuous_finsetSum _ fun i _ => continuous_const.sub ?_).abs
    exact lk_eigs_cont (fun e => (lkTilt X Y c e)ᴴ * A * lkTilt X Y c e)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  rw [← lk_eigs_congr (by rw [lkTilt_zero]) (hH 0) hYA]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := lk_tilt X Y hX hY c hc hc0 hc1 hXY e he
  refine (ml_same_pos hd A hA X _ hX h1 c' h3 h4 h2 hXA (hH e)).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mlTau_le hc0 h5 j) (sp_spread_nonneg A hA _)

end OMA.S_g_knyazev_argentati_sine.K3
