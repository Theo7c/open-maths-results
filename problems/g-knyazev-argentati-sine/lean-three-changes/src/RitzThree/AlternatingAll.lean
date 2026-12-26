import RitzThree.Alternating
import RitzThree.MidVectors

/-!
The alternating pattern `|Δᵢ - Δⱼ + Δₗ| ≤ R₃` for all `i < j < l`, every `k` and `d`. The case
`k = 3` (`RegistryK3`) is a hypothesis here. Same argument as `Alternating`, with `mid_vectors`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-- Lower bounds for the partial traces on the side of `X`. -/
theorem mid_lower {k : ℕ} (f : Mat k k) (hf : fᴴ * f = 1) (x u u' : Fin k → ℂ) (i j l : Fin k)
    (hij : i < j) (hjl : j < l)
    (hB : (colsOf ![x, u, u'])ᴴ * colsOf ![x, u, u'] = 1) (hx : x ∈ low f (i.val + 1))
    (hul : u ∈ low f (l.val + 1))
    (hu : u' ∈ high f j.val) (S : Mat 3 3) (hS : Good S (Pi.single 0 1)) (hS1 : 0 ≤ (S 1 1).re)
    (r : ℕ) :
    ((if i.val < r then 1 else 0) - (if j.val < r then 1 else 0) + if l.val < r then 1 else 0 : ℝ) ≤
      (gram f r (colsOf ![x, u, u']) * S).trace.re := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  rcases lt_or_ge l.val r with hlr | hlr
  · have h0 := (gram_low f hf r (colsOf ![x, u, u']) hB 0 (low_mono f (by omega) hx) 0).1
    have h1 := gram_low f hf r (colsOf ![x, u, u']) hB 1 (low_mono f (by omega) hul)
    have hG2 := gram_diag f hf r _ hB 2
    have hGh := gram_herm f r (colsOf ![x, u, u'])
    obtain ⟨-, -, -, -, -, hS2⟩ := good_e0 hS
    have h22 : (S 2 2).re = -(S 1 1).re := by linarith
    have h3 := mul_le_mul_of_nonneg_right hG2.2 hS1
    rw [trace_split _ S hS, trace_sub_mul, h0, (h1 1).1, (h1 2).1, (h1 2).2, Matrix.one_apply_eq,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide),
      if_pos (by omega), if_pos (by omega), if_pos hlr, one_mul, zero_mul, zero_mul, add_zero,
      zero_add, Complex.add_re, Complex.add_re, re_mul_herm _ hGh, Complex.one_re, h22]
    linarith
  have hhigh := fun h : r ≤ j.val => gram_high f hf r (colsOf ![x, u, u']) 2 (high_anti f h hu)
  have hlow := fun h : i.val < r =>
    gram_low f hf r (colsOf ![x, u, u']) hB 0 (low_mono f (Nat.succ_le_of_lt h) hx) 0
  have hGh := gram_herm f r (colsOf ![x, u, u'])
  have hGf := gram_form f hf r _ hB
  have hG0 := gram_diag f hf r _ hB 0
  have hG1 := gram_diag f hf r _ hB 1
  obtain ⟨G, hG⟩ : ∃ G, G = gram f r (colsOf ![x, u, u']) := ⟨_, rfl⟩
  rw [← hG] at hhigh hlow hGh hGf hG0 hG1 ⊢
  rw [trace_split G S hS, if_neg (not_lt.2 hlr), add_zero, Complex.add_re]
  rcases lt_or_ge j.val r with hj | hj
  · -- at most one eigenvalue of `-S₂` is positive
    have hTh : (-(S.submatrix ![1, 2] ![1, 2])).IsHermitian := (hS.herm.submatrix _).neg
    have h := trace_le_count (G.submatrix ![1, 2] ![1, 2]) _ hTh (fun v => (sub_bounds hGf v).1)
      (fun v => (sub_bounds hGf v).2) (fun v => by
        obtain ⟨y, h1, h2⟩ := sub_form S ![1, 2] (inj_pair 1 2 (by decide)) v
        rw [neg_mulVec, dotProduct_neg, Complex.neg_re, h2, ← h1]
        linarith [hS.form_ge y]) 1 (by norm_num) fun a ha =>
          last_eig_nonpos _ hTh 0 (by
            show (-(S 1 1)).re ≤ 0
            rw [Complex.neg_re]
            linarith) a (by omega)
    rw [Matrix.mul_neg, trace_neg, Complex.neg_re, Nat.cast_one] at h
    have h0 := (hlow (hij'.trans hj)).1
    rw [Matrix.one_apply_eq] at h0
    rw [if_pos (hij'.trans hj), if_pos hj, h0, Complex.one_re]
    linarith
  · have h2 := hhigh hj
    have hred : (G.submatrix ![1, 2] ![1, 2] * S.submatrix ![1, 2] ![1, 2]).trace.re =
        (G 1 1).re * (S 1 1).re := by
      rw [trace_sub_mul, (h2 1).1, (h2 1).2, (h2 2).1, zero_mul, zero_mul, zero_mul, add_zero,
        add_zero, add_zero, re_mul_herm _ hGh]
    have h3 := mul_nonneg hG1.1 hS1
    rw [hred, if_neg (not_lt.2 hj), sub_zero]
    rcases lt_or_ge i.val r with hi | hi
    · have h0 := (hlow hi).1
      rw [Matrix.one_apply_eq] at h0
      rw [if_pos hi, h0, Complex.one_re]
      linarith
    · rw [if_neg (not_lt.2 hi)]
      linarith [hG0.1]

/-- Upper bounds for the partial traces on the side of `Y`. -/
theorem mid_upper {k : ℕ} (g : Mat k k) (hg : gᴴ * g = 1) (y w w' : Fin k → ℂ) (i j l : Fin k)
    (hij : i < j) (hjl : j < l)
    (hE : (colsOf ![y, w, w'])ᴴ * colsOf ![y, w, w'] = 1) (hy : y ∈ high g l.val)
    (hw : w ∈ high g i.val) (hw' : w' ∈ low g (j.val + 1)) (T : Mat 3 3)
    (hT : Good T (Pi.single 0 1)) (hT1 : 0 ≤ (T 1 1).re) (r : ℕ) :
    (gram g r (colsOf ![y, w, w']) * T).trace.re ≤
      ((if i.val < r then 1 else 0) - (if j.val < r then 1 else 0) +
        if l.val < r then 1 else 0 : ℝ) := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  obtain ⟨-, -, -, -, -, hT2⟩ := good_e0 hT
  rcases lt_or_ge l.val r with hlr | hlr
  · have h1 := gram_low g hg r (colsOf ![y, w, w']) hE 2 (low_mono g (by omega) hw')
    have hG0 := gram_diag g hg r _ hE 0
    have hG1 := gram_diag g hg r _ hE 1
    have hGh := gram_herm g r (colsOf ![y, w, w'])
    have h3 := mul_le_mul_of_nonneg_right hG1.2 hT1
    rw [trace_split _ T hT, trace_sub_mul, (h1 1).1, (h1 1).2, (h1 2).1, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide), if_pos (by omega),
      if_pos (by omega), if_pos hlr, one_mul, zero_mul, zero_mul, add_zero, zero_add,
      Complex.add_re, Complex.add_re, re_mul_herm _ hGh]
    linarith [hG0.2]
  have h00 := (gram_high g hg r (colsOf ![y, w, w']) 0 (high_anti g hlr hy) 0).1
  have hhigh := fun h : r ≤ i.val => gram_high g hg r (colsOf ![y, w, w']) 1 (high_anti g h hw)
  have hlow := fun h : j.val < r =>
    gram_low g hg r (colsOf ![y, w, w']) hE 2 (low_mono g (Nat.succ_le_of_lt h) hw')
  have hGh := gram_herm g r (colsOf ![y, w, w'])
  have hGf := gram_form g hg r _ hE
  have hG1 := gram_diag g hg r _ hE 1
  have hG2 := gram_diag g hg r _ hE 2
  obtain ⟨G, hG⟩ : ∃ G, G = gram g r (colsOf ![y, w, w']) := ⟨_, rfl⟩
  rw [← hG] at h00 hhigh hlow hGh hGf hG1 hG2 ⊢
  rw [trace_split G T hT, if_neg (not_lt.2 hlr), add_zero, h00, zero_add]
  rcases lt_or_ge i.val r with hi | hi
  · rcases lt_or_ge j.val r with hj | hj
    · have h2 := hlow hj
      rw [if_pos hi, if_pos hj, trace_sub_mul, (h2 1).1, (h2 1).2, (h2 2).1,
        Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide), Matrix.one_apply_eq,
        zero_mul, zero_mul, one_mul, add_zero, zero_add, Complex.add_re, re_mul_herm _ hGh]
      have h3 := mul_le_mul_of_nonneg_right hG1.2 hT1
      linarith
    · have hTh : (T.submatrix ![1, 2] ![1, 2]).IsHermitian := hT.herm.submatrix _
      have h := trace_le_count (G.submatrix ![1, 2] ![1, 2]) _ hTh
        (fun v => (sub_bounds hGf v).1) (fun v => (sub_bounds hGf v).2) (fun v => by
          obtain ⟨y, h1, h2⟩ := sub_form T ![1, 2] (inj_pair 1 2 (by decide)) v
          rw [h2, ← h1]
          exact hT.form_le y) 1 (by norm_num) fun a ha =>
            last_eig_nonpos _ hTh 1 (by
              show (T 2 2).re ≤ 0
              linarith) a (by omega)
      rw [Nat.cast_one] at h
      rw [if_pos hi, if_neg (not_lt.2 hj), sub_zero]
      exact h
  · have h2 := hhigh hi
    rw [if_neg (not_lt.2 hi), if_neg (by omega), sub_zero, trace_sub_mul, (h2 1).1, (h2 2).1,
      (h2 2).2, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, re_mul_herm _ hGh]
    exact mul_nonpos_of_nonneg_of_nonpos hG2.1 (by linarith)

theorem mid_pos (h3 : RegistryK3) {d k : ℕ} (hd : 2 * k ≤ d) (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hP : Principal X Y c) (hpos : ∀ i, 0 < c i)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    change hX hY i - change hX hY j + change hX hY l ≤ Rm A hA c 3 := by
  have hk := three_le hij hjl
  have hk1 : 1 ≤ k := by omega
  obtain ⟨f, η, hη, hηe, hf, -, hfd⟩ := sp_diag _ hX
  obtain ⟨g, κ, hκ, hκe, hg, -, hgd⟩ := sp_diag _ hY
  obtain ⟨x₀, hx0, hx1, hx2⟩ := cross_low f g hf hg (lkD c).mulVecLin i
  have hx2' : lkD c *ᵥ x₀ ∈ high g i.val := hx2
  obtain ⟨t, -, hx⟩ := normalize x₀ hx0
  obtain ⟨x, hxdef⟩ : ∃ x, x = (t : ℂ) • x₀ := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hxl : x ∈ low f (i.val + 1) := by
    rw [hxdef]
    exact Submodule.smul_mem _ _ hx1
  have hCx : lkD c *ᵥ x ∈ high g i.val := by
    rw [hxdef, mulVec_smul]
    exact Submodule.smul_mem _ _ hx2'
  have hchange : change hX hY i - change hX hY j + change hX hY l =
      (η i - η j + η l) - (κ i - κ j + κ l) := by
    unfold Endpoint.change
    rw [hηe, hηe, hηe, hκe, hκe, hκe]
    ring
  by_cases hcase : ∃ y ∈ high g l.val, ip y y = 1 ∧ c ⟨0, hk1⟩ ≤ ‖ip x (lkD c *ᵥ y)‖
  · obtain ⟨y, hyh, hy, hnear⟩ := hcase
    have h1 := one_dim hk1 A X Y c hA hP x y hx hy hnear
    have h2 := low_form _ f η hη hf hfd i x hxl
    have h4 := high_form _ g κ hκ hg hgd l y hyh
    have hx' : star x ⬝ᵥ x = 1 := hx
    have hy' : star y ⬝ᵥ y = 1 := hy
    rw [hx', Complex.one_re, mul_one] at h2
    rw [hy', Complex.one_re, mul_one] at h4
    have h5 := Rm_le A hA c (show 1 ≤ 3 by norm_num)
    have h6 := hκ hij.le
    have h7 := hη hjl.le
    rw [hchange]
    linarith
  · have hfar' : ∀ y ∈ high g l.val, ip y y = 1 → ‖ip x (lkD c *ᵥ y)‖ < c ⟨0, hk1⟩ :=
      fun y h1 h2 => not_le.1 fun h => hcase ⟨y, h1, h2, h⟩
    have hcmin : ∀ a, c ⟨0, hk1⟩ ≤ c a := fun a => hP.2.2.2.1 (Fin.le_def.2 (Nat.zero_le _))
    obtain ⟨y, u, u', w, w', Z, hBo, hEo, ⟨hul, hu', hyh, hwh, hwl⟩, hz1, hz2, hZ⟩ :=
      mid_vectors f g hf hg c hpos _ hcmin i j l hij hjl x hx hxl hCx hfar'
    have hy : ip y y = 1 := hEo.1
    have hfar := hfar' y hyh hy
    have hB := ortho_three x u u' hBo
    have hE := ortho_three y w w' hEo
    obtain ⟨S, T, hS, hT, hn, htr⟩ :=
      engine_three h3 hk (by omega) A X Y c hA hP hpos _ _ hB hE Z hZ
    have hs2 : sn c 0 ^ 2 = 1 - c ⟨0, hk1⟩ ^ 2 := by
      have h1 : sn c 0 = sig (c ⟨0, hk1⟩) := sn_fin c ⟨0, hk1⟩
      rw [h1]
      exact sig_sq _ (hpos _).le (hP.2.2.2.2.2 _)
    have hfar2 := pow_lt_pow_left₀ hfar (norm_nonneg _) (two_ne_zero)
    have hsign := sign_two X Y c hP.1 hP.2.1 hP.2.2.1 _ _
      (isHermitian_mul_mul_conjTranspose _ hS.herm) (isHermitian_mul_mul_conjTranspose _ hT.herm)
      x y hx hy (conj_fix x u u' S hB hS) (conj_fix y w w' T hE hT) (sn c 0) (sn_nonneg c 0)
      (by
        rw [hs2]
        change ‖star x ⬝ᵥ (lkD c *ᵥ y)‖ ^ 2 < _ at hfar2
        linarith) hn
    obtain ⟨hs1, ht1⟩ := hsign
    rw [form_conj, good_form hS _ hz1] at hs1
    rw [form_conj, good_form hT _ hz2] at ht1
    have hsw : ‖ip y (lkD c *ᵥ x)‖ = ‖ip x (lkD c *ᵥ y)‖ := by
      rw [← ip_diag c y x, ip_swap x (lkD c *ᵥ y), norm_star]
    have e1 : ((colsOf ![x, u, u'])ᴴ *ᵥ (lkD c *ᵥ y)) 0 = ip x (lkD c *ᵥ y) := rfl
    have e2 : ((colsOf ![y, w, w'])ᴴ *ᵥ (lkD c *ᵥ x)) 0 = ip y (lkD c *ᵥ x) := rfl
    rw [e1] at hs1
    rw [e2, hsw] at ht1
    have pos_of : ∀ a b q : ℝ, a ^ 2 < a ^ 2 + b ^ 2 * q → 0 ≤ q := by
      intro a b q h
      by_contra hq
      have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (not_le.1 hq).le
      linarith
    have hS1 : 0 ≤ (S 1 1).re := pos_of _ _ _ hs1
    have hT1 : 0 ≤ (T 1 1).re := pos_of _ _ _ ht1
    obtain ⟨e, he⟩ : ∃ e : Fin k → ℝ, e = fun a => (if a = i then (1 : ℝ) else 0) -
        (if a = j then 1 else 0) + if a = l then 1 else 0 := ⟨_, rfl⟩
    have hps : ∀ r, (∑ a : Fin k, if a.val < r then e a else 0) = (if i.val < r then 1 else 0) -
        (if j.val < r then 1 else 0) + if l.val < r then 1 else 0 := fun r => by
      rw [he]
      exact psum_alt i j l r
    have hsum : ∑ a, e a = 1 := by
      have h := sum_alt i j l fun _ => 1
      simp only [mul_one] at h
      rw [he, h]
      norm_num
    have h1 := trace_ge_of_partial f (colsOf ![x, u, u'] * S * (colsOf ![x, u, u'])ᴴ) η e hη
      (fun r _ => by
        rw [partialTr_gram, hps]
        exact mid_lower f hf x u u' i j l hij hjl hB hxl hul hu' S hS hS1 r) (by
        rw [partialTr_gram, gram_full f hf _ hB, Matrix.one_mul, hS.tr, hsum, Complex.one_re])
    have h2 := trace_le_of_partial g (colsOf ![y, w, w'] * T * (colsOf ![y, w, w'])ᴴ) κ e hκ
      (fun r _ => by
        rw [partialTr_gram, hps]
        exact mid_upper g hg y w w' i j l hij hjl hE hyh hwh hwl T hT hT1 r) (by
        rw [partialTr_gram, gram_full g hg _ hE, Matrix.one_mul, hT.tr, hsum, Complex.one_re])
    have h4 : f * diag η * fᴴ = Xᴴ * A * X := hfd.symm
    have h5 : g * diag κ * gᴴ = Yᴴ * A * Y := hgd.symm
    rw [h4] at h1
    rw [h5] at h2
    have hsw' : ∀ v : Fin k → ℝ, ∑ a, v a * e a = v i - v j + v l := by
      intro v
      rw [← sum_alt i j l v, he]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hsw' η] at h1
    rw [hsw' κ] at h2
    rw [hchange]
    linarith

theorem mid_up (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    change hX hY i - change hX hY j + change hX hY l ≤ rhs hA hM 3 := by
  have hk := three_le hij hjl
  have hup := transfer_pos hk (fun a => (if a = i then (1 : ℝ) else 0) -
      (if a = j then 1 else 0) + if a = l then 1 else 0) (by
        intro d A X Y c hA hX hY hM hd hP hc
        rw [rhs_eq_Rm A X Y c hA hP hM _ hk]
        beta_reduce
        rw [sum_alt]
        exact mid_pos h3 hd A X Y c hA hX hY hP hc i j l hij hjl)
    A X Y hA hX hY hM hXX hYY
  beta_reduce at hup
  rwa [sum_alt] at hup

/-- **The pattern `(+,-,+)` and its negative, all `i < j < l`.** -/
theorem mid_alt (h3 : RegistryK3) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    |change hX hY i - change hX hY j + change hX hY l| ≤ rhs hA hM 3 := by
  have h1 := mid_up h3 A X Y hA hX hY hM hXX hYY i j l hij hjl
  have hM' := isHermitian_conjTranspose_mul_self (Yᴴ * X)
  have h2 := mid_up h3 A Y X hA hY hX hM' hYY hXX i j l hij hjl
  rw [change_swap hX hY, change_swap hX hY, change_swap hX hY,
    rhs_swap hA hXX hYY hM hM' 3 (three_le hij hjl)] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.mid_alt
