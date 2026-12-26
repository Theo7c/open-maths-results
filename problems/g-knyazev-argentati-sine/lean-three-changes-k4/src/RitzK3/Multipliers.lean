/-
LINK 3: an extremiser gives the 3 x 3 core data (steps 3.6, 3.7, 3.8). Assembly.
-/
import RitzK3.MultipliersC
import RitzK3.MultipliersF

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

theorem ml_psd (M : LkM 3 3) (hM : Mᴴ = M) (h : ∀ v, lkN (M *ᵥ v) ≤ lkN v) :
    (1 - M * M).PosSemidef := by
  have hH : (1 - M * M).IsHermitian := by
    show (1 - M * M)ᴴ = 1 - M * M
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hM]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have h1 : 0 ≤ (star v ⬝ᵥ ((1 - M * M) *ᵥ v)).re := by
    have h2 : lkR v ((1 - M * M) *ᵥ v) = lkN v - lkN (M *ᵥ v) := by
      rw [sub_mulVec, one_mulVec, lkR_sub, ← mulVec_mulVec, lkR_mulVec, hM]
      rfl
    show 0 ≤ lkR v ((1 - M * M) *ᵥ v)
    rw [h2]
    exact sub_nonneg.2 (h v)
  have h3 : (star v ⬝ᵥ ((1 - M * M) *ᵥ v)).im = 0 := by
    have h4 : Star.star (star v ⬝ᵥ ((1 - M * M) *ᵥ v)) = star v ⬝ᵥ ((1 - M * M) *ᵥ v) := by
      rw [← star_dotProduct_star, star_star, star_mulVec, hH.eq, ← dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.1 h4
  exact Complex.le_def.2 ⟨h1, h3.symm⟩

/-- **LINK 3.** -/
theorem multipliersExist_proved : MultipliersExist := by
  rintro ⟨E⟩
  obtain ⟨A, X, Y, c, L, hA, hX, hY, hM, hXX, hYY, hXY, hc0, hc, hc1, hL, hs3, hR, hatt, hmax⟩ := E
  have h6 : 6 ≤ 6 := le_rfl
  have hB : bound A X Y hA hM = ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j :=
    Finset.sum_congr rfl fun j hj => by
      rw [lk_sines_tau X Y c hc hc0 hXY hM j (Finset.mem_range.1 hj)]
  -- the extremiser beats the bound
  have hbeat : ¬ total A X Y hX hY ≤ ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
    rw [← hB, hatt]
    intro h
    nlinarith
  have hc01 : c 0 < c 1 := lt_of_le_of_ne (hc (by decide)) fun h =>
    hbeat (ml_step6 h6 A hA X Y hXX hYY c hc hc0 hXY (Or.inl h) hX hY)
  have hc12 : c 1 < c 2 := lt_of_le_of_ne (hc (by decide)) fun h =>
    hbeat (ml_step6 h6 A hA X Y hXX hYY c hc hc0 hXY (Or.inr h) hX hY)
  have hcs : StrictMono c := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · exact hc01
    · exact hc12
  have hs1 := sp_spread_nonneg A hA 1
  have hs2 : 0 < spread A hA 2 := by
    refine lt_of_le_of_ne (sp_spread_nonneg A hA 2) fun h => hbeat ?_
    have h1 := ml_step4 h6 A hA X Y hXX hYY c hc hc0 hXY hX hY
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 ⊢
    norm_num only at h1 ⊢
    rw [← h, hs3] at h1 ⊢
    linarith
  have hs21 : spread A hA 2 ≤ spread A hA 1 := by
    have e1 := sp_getD_antitone A hA 0 1 (by norm_num) (by norm_num)
    have e2 := sp_getD_antitone A hA 4 5 (by norm_num) (by norm_num)
    unfold spread
    rw [if_pos (by norm_num), if_pos (by norm_num)]
    norm_num only
    linarith
  have ht0 : lkTau c 0 = Real.sqrt (1 - c 0 ^ 2) := lkTau_of_lt c 0 (by norm_num)
  have ht1 : lkTau c 1 = Real.sqrt (1 - c 1 ^ 2) := lkTau_of_lt c 1 (by norm_num)
  have c1lt : c 1 < 1 := hc12.trans_le (hc1 2)
  have t1p : 0 < lkTau c 1 := by
    rw [ht1]
    exact Real.sqrt_pos.2 (by nlinarith [hc0 1])
  have t10 : lkTau c 1 < lkTau c 0 := by
    rw [ht0, ht1]
    exact Real.sqrt_lt_sqrt (by nlinarith [hc0 1]) (by nlinarith [hc0 0])
  -- Ritz values and signs
  obtain ⟨U, h, hhm, hhe, hU, -, hHU⟩ := sp_diag _ hX
  obtain ⟨V, kap, hkm, hke, hV, -, hKV⟩ := sp_diag _ hY
  have hh : h = fun i : Fin 3 => (eigs _ hX).getD (i : ℕ) 0 := funext fun i => (hhe i).symm
  have hk : kap = fun i : Fin 3 => (eigs _ hY).getD (i : ℕ) 0 := funext fun i => (hke i).symm
  have hT : total A X Y hX hY = ∑ i, |h i - kap i| := by
    rw [hh, hk]; rfl
  obtain ⟨e, hee⟩ : ∃ e : Fin 3 → ℝ, e = fun i => if kap i < h i then 1 else -1 := ⟨_, rfl⟩
  have he : ∀ i, e i * e i = 1 := by
    intro i
    rw [hee]
    show (if kap i < h i then (1 : ℝ) else -1) * (if kap i < h i then 1 else -1) = 1
    split_ifs <;> norm_num
  have hsg : ∀ i, e i * (h i - kap i) = |h i - kap i| := by
    intro i
    rw [hee]
    show (if kap i < h i then (1 : ℝ) else -1) * (h i - kap i) = _
    split_ifs with hi
    · rw [one_mul, abs_of_pos (sub_pos.2 hi)]
    · rw [neg_one_mul, abs_of_nonpos (sub_nonpos.2 (not_lt.1 hi))]
  have hdelta : ∀ i, h i ≠ kap i := by
    intro i hi
    apply hbeat
    have h1 := lk_subset 2 (Or.inr rfl) 6 A X Y hA hX hY hM hXX hYY (Finset.univ.erase i) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    have h2 : total A X Y hX hY = ∑ j ∈ Finset.univ.erase i, |(eigs _ hX).getD (j : ℕ) 0 -
        (eigs _ hY).getD (j : ℕ) 0| := by
      unfold total
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hhe, hke, hi, sub_self, abs_zero,
        zero_add]
    rw [← hB, h2]
    unfold bound
    rw [Finset.sum_range_succ _ 2, hs3, zero_mul, add_zero]
    exact h1
  have hsame := ml_same h6 A hA X Y hXX hYY c hc hc0 hXY hX hY
  have hsame' : |∑ i, (h i - kap i)| ≤
      ∑ j ∈ Finset.range 3, spread A hA (j + 1) * lkTau c j := by
    rw [hh, hk]; exact hsame
  have hmixed : ∃ i j, e i = 1 ∧ e j = -1 := by
    by_contra hno
    apply hbeat
    refine le_trans ?_ hsame'
    rw [hT]
    by_cases h1 : ∃ i, e i = 1
    · obtain ⟨i, hi⟩ := h1
      have h2 : ∀ j, e j = 1 := fun j =>
        (mul_self_eq_one_iff.1 (he j)).resolve_right fun hj => hno ⟨i, j, hi, hj⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (le_abs_self _)
      rw [← hsg, h2, one_mul]
    · have h2 : ∀ j, e j = -1 := fun j =>
        (mul_self_eq_one_iff.1 (he j)).resolve_left fun hj => h1 ⟨j, hj⟩
      refine le_trans (le_of_eq ?_) (neg_le_abs _)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hsg, h2, neg_one_mul]
  -- multipliers
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ℝ,
      g = fun i : Fin 3 => L / 2 * spread A hA ((i : ℕ) + 1) * lkTau c i := ⟨_, rfl⟩
  have g0 : g 0 = L / 2 * spread A hA 1 * lkTau c 0 := by rw [hg]; rfl
  have g1 : g 1 = L / 2 * spread A hA 2 * lkTau c 1 := by rw [hg]; rfl
  have g2 : g 2 = 0 := by
    have h1 : g 2 = L / 2 * spread A hA 3 * lkTau c 2 := by rw [hg]; rfl
    rw [h1, hs3, mul_zero, zero_mul]
  have hL2 : 0 < L / 2 := by linarith
  obtain ⟨M, N, aM, aN, eX, eY⟩ := ml_mult A hA X Y c L hX hY hM hXX hYY hXY hc0 hc1 hcs
    (by linarith) hs3 hmax hatt h kap e g hh hk he hsg (fun i => congrFun hg i) U V hU hV hHU hKV
  refine ⟨{
    c := c, g := g, h := h, kap := kap, e := e, H := Xᴴ * A * X, K := Yᴴ * A * Y,
    T := Yᴴ * A * X, M := M, N := N, U := U, V := V
    c_zero := hc0 0, c_01 := hc01, c_12 := hc12, c_two := hc1 2
    g_01 := ?_, g_1 := ?_, g_2 := g2
    U_unitary := hU, V_unitary := hV, h_antitone := hhm, kap_antitone := hkm
    H_eq := hHU, K_eq := hKV, delta_ne := hdelta, e_eq := fun i => congrFun hee i
    mixed := hmixed, M_herm := aM.herm, N_herm := aN.herm
    M_contraction := ml_psd M aM.herm aM.contr, N_contraction := ml_psd N aN.herm aN.contr
    M_comm := aM.comm, N_comm := aN.comm, M_trace := aM.tr, N_trace := aN.tr
    eqX := eX, eqY := eY, value := ?_, no_decoupling := ?_ }⟩
  · rw [g0, g1, mul_assoc, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hL2
    exact (mul_lt_mul_of_pos_left t10 hs2).trans_le
      (mul_le_mul_of_nonneg_right hs21 (t1p.trans t10).le)
  · rw [g1]
    exact mul_pos (mul_pos hL2 hs2) t1p
  · rw [aM.val, aN.val, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ i, (e i * h i - e i * kap i) = total A X Y hX hY := by
      rw [hT]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hsg]
    rw [h1, hatt, hB, g0, g1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only
    rw [hs3]
    ring
  · rintro ⟨i, hi⟩
    exact hbeat (ml_dec h6 A hA X Y hXX hYY c hc hc0 hXY hX hY i hi)

end OMA.S_g_knyazev_argentati_sine.K3
