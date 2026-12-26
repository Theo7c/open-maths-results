import RitzEnd.Extend

/-!
Module 3: reduction of a signed sum of Ritz value changes to `2 k ≤ d`, principal bases and
strictly positive cosines. Valid for any real weights `e` and any `m ≤ k`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. The right side read from the cosines -/

/-- `s₁ σ₁ + … + s_m σ_m`, the sines read from the cosines `c`. -/
def Rm {d k : ℕ} (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, spread A hA (j + 1) * sn c j

theorem rhs_eq_Rm {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian)
    (hP : Principal X Y c) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) (hm : m ≤ k) :
    rhs hA hM m = Rm A hA c m := by
  unfold rhs Rm
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.1 hj) hm
  have h1 : (sines X Y hM).getD j 0 = sn c j := by
    have h := lk_sines_principal X Y c hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.1 hM ⟨j, hjk⟩
    exact h.trans (sn_fin c ⟨j, hjk⟩).symm
  rw [h1]

/-- Fewer, larger cosines give a smaller right side. -/
theorem Rm_mono {d k n : ℕ} (hn : n ≤ k) (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ)
    (γ : Fin n → ℝ) (h0 : ∀ i, 0 ≤ c i) (h : ∀ i : Fin n, c (Fin.castLE hn i) ≤ γ i) (m : ℕ) :
    Rm A hA γ m ≤ Rm A hA c m := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sp_spread_nonneg A hA _)
  by_cases hj : j < n
  · have h1 : sn γ j = sig (γ ⟨j, hj⟩) := sn_fin γ ⟨j, hj⟩
    have h2 : sn c j = sig (c ⟨j, hj.trans_le hn⟩) := sn_fin c ⟨j, hj.trans_le hn⟩
    rw [h1, h2]
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (h0 _) (h ⟨j, hj⟩) 2) 1)
  · have h1 : sn γ j = 0 := dif_neg hj
    rw [h1]
    exact sn_nonneg c j

/-! ## 2. Principal bases -/

theorem principal_data {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y) :
    ∃ (X' Y' : Mat d k) (c : Fin k → ℝ) (hX' : (X'ᴴ * A * X').IsHermitian)
      (hY' : (Y'ᴴ * A * Y').IsHermitian), Principal X' Y' c ∧
      change hX' hY' = change hX hY ∧ ∀ m ≤ k, Rm A hA c m = rhs hA hM m := by
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hP⟩ := principalChange_proved X Y hXX hYY
  have hform : ∀ (Z : Mat d k) (W : Mat k k),
      (Z * W)ᴴ * A * (Z * W) = Wᴴ * (Zᴴ * A * Z) * W := by
    intro Z W
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hX' := isHermitian_conjTranspose_mul_mul (X * U) hA
  have hY' := isHermitian_conjTranspose_mul_mul (Y * V) hA
  have heig : ∀ (Z : Mat d k) (W : Mat k k), Wᴴ * W = 1 → W * Wᴴ = 1 →
      ∀ (h1 : ((Z * W)ᴴ * A * (Z * W)).IsHermitian) (h2 : (Zᴴ * A * Z).IsHermitian)
      (i : Fin k), (eigs _ h1).getD i.val 0 = (eigs _ h2).getD i.val 0 := by
    intro Z W hW1 hW2 h1 h2 i
    have h3 := isHermitian_conjTranspose_mul_mul W h2
    rw [lk_eigs_congr (hform Z W) h1 h3]
    exact lk_eigs_unitary _ W hW1 hW2 h2 h3 i i.2
  refine ⟨X * U, Y * V, c, hX', hY', hP, ?_, fun m hm => ?_⟩
  · funext i
    unfold Endpoint.change
    rw [heig X U hU1 hU2 hX' hX i, heig Y V hV1 hV2 hY' hY i]
  · have hM' := isHermitian_conjTranspose_mul_self ((X * U)ᴴ * (Y * V))
    rw [← rhs_eq_Rm A (X * U) (Y * V) c hA hP hM' m hm]
    unfold rhs
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.1 hj) hm
    have h2 : ((X * U)ᴴ * (Y * V))ᴴ * ((X * U)ᴴ * (Y * V)) =
        Vᴴ * ((Xᴴ * Y)ᴴ * (Xᴴ * Y)) * V := by
      have h3 : (X * U)ᴴ * (Y * V) = Uᴴ * (Xᴴ * Y) * V := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      have h4 : (Uᴴ * (Xᴴ * Y) * V)ᴴ * (Uᴴ * (Xᴴ * Y) * V) =
          Vᴴ * ((Xᴴ * Y)ᴴ * ((U * Uᴴ) * (Xᴴ * Y))) * V := by
        rw [conjTranspose_mul, conjTranspose_mul Uᴴ, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [h3, h4, hU2, Matrix.one_mul]
    have h5 := isHermitian_conjTranspose_mul_mul V hM
    have h6 : (sines (X * U) (Y * V) hM').getD j 0 = (sines X Y hM).getD j 0 := by
      rw [lk_sines_getD _ _ hM' j hjk, lk_sines_getD _ _ hM j hjk, lk_eigs_congr h2 hM' h5,
        lk_eigs_unitary _ V hV1 hV2 hM h5 _ (by omega)]
    rw [h6]

/-! ## 3. A continuous family with positive cosines -/

theorem tilt_exists {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (hd : 2 * k ≤ d) : ∃ (Yt : ℝ → Mat d k) (ct : ℝ → Fin k → ℝ), Continuous Yt ∧ Yt 0 = Y ∧
      ∀ t, t ≠ 0 → Principal X (Yt t) (ct t) ∧ (∀ i, 0 < ct t i) ∧ ∀ i, c i ≤ ct t i := by
  obtain ⟨U, hXU, hUU, hY⟩ := complete_split X Y c hP hd
  have hX : Xᴴ * X = 1 := hP.1
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨ct, hct⟩ : ∃ ct : ℝ → Fin k → ℝ, ∀ t i, ct t i = max (c i) (min |t| 1) :=
    ⟨_, fun t i => rfl⟩
  obtain ⟨Yt, hYt⟩ : ∃ Yt : ℝ → Mat d k, ∀ t,
      Yt t = X * lkD (ct t) + U * lkD (fun i => sig (ct t i)) := ⟨_, fun t => rfl⟩
  have hge : ∀ t i, c i ≤ ct t i := fun t i => by
    rw [hct]
    exact le_max_left _ _
  have hb0 : ∀ t i, 0 ≤ ct t i := fun t i => (h0 i).trans (hge t i)
  have hb1 : ∀ t i, ct t i ≤ 1 := fun t i => by
    rw [hct]
    exact max_le (h1 i) (min_le_right _ _)
  have hct0 : ct 0 = c := funext fun i => by
    rw [hct, abs_zero, min_eq_left zero_le_one, max_eq_left (h0 i)]
  have hctc : ∀ i, Continuous fun t => ct t i := by
    intro i
    simp only [hct]
    exact continuous_const.max (continuous_abs.min continuous_const)
  have hsigc : ∀ i, Continuous fun t => sig (ct t i) := by
    intro i
    have h := hctc i
    unfold sig
    fun_prop
  have hdiag : ∀ f : ℝ → Fin k → ℝ, (∀ i, Continuous fun t => f t i) →
      Continuous fun t => lkD (f t) := fun f hf =>
    Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hf i))
  refine ⟨Yt, ct, ?_, ?_, fun t ht => ⟨⟨hX, ?_, ?_, ?_, hb0 t, hb1 t⟩, fun i => ?_, hge t⟩⟩
  · have h : Yt = fun t => X * lkD (ct t) + U * lkD (fun i => sig (ct t i)) := funext hYt
    rw [h]
    exact (continuous_const.matrix_mul (hdiag ct hctc)).add
      (continuous_const.matrix_mul (hdiag (fun t i => sig (ct t i)) hsigc))
  · rw [hYt, hct0]
    exact hY.symm
  · have hUU' : Uᴴ * U = lkD fun _ : Fin k => (1 : ℝ) := by
      rw [hUU, lkD_one (fun _ : Fin k => (1 : ℝ)) fun _ => rfl]
    show (Yt t)ᴴ * Yt t = 1
    rw [hYt, comb_gram X U _ hX hXU hUU']
    refine lkD_one _ fun i => ?_
    nlinarith [sig_sq _ (hb0 t i) (hb1 t i)]
  · show Xᴴ * Yt t = lkD (ct t)
    rw [hYt, Matrix.mul_add, ← Matrix.mul_assoc, hX, Matrix.one_mul, ← Matrix.mul_assoc, hXU,
      Matrix.zero_mul, add_zero]
  · intro i j hij
    rw [hct, hct]
    exact max_le_max (hm hij) le_rfl
  · rw [hct]
    exact lt_max_of_lt_right (lt_min (abs_pos.2 ht) one_pos)

/-! ## 4. The transfer -/

/-- The bound for positive cosines and `2 k ≤ d`, in principal bases. -/
def PosBound (k m : ℕ) (e : Fin k → ℝ) : Prop :=
  ∀ {d : ℕ} (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian), 2 * k ≤ d →
    Principal X Y c → (∀ i, 0 < c i) → ∑ r, e r * change hX hY r ≤ Rm A hA c m

theorem limit_nonneg {k m : ℕ} (e : Fin k → ℝ) (h : PosBound k m e) {d : ℕ} (A : Mat d d)
    (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hd : 2 * k ≤ d) (hP : Principal X Y c) :
    ∑ r, e r * change hX hY r ≤ Rm A hA c m := by
  obtain ⟨Yt, ct, hYc, hY0, hYt⟩ := tilt_exists X Y c hP hd
  have hH : ∀ t, ((Yt t)ᴴ * A * Yt t).IsHermitian := fun t =>
    isHermitian_conjTranspose_mul_mul _ hA
  have hcont : Continuous fun t => ∑ r, e r * change hX (hH t) r := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.sub ?_)
    exact lk_eigs_cont (fun t => (Yt t)ᴴ * A * Yt t)
      ((hYc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hYc) hH i i.2
  have h0 : ∑ r, e r * change hX hY r = ∑ r, e r * change hX (hH 0) r := by
    unfold Endpoint.change
    rw [lk_eigs_congr (by rw [hY0]) (hH 0) hY]
  rw [h0]
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
  obtain ⟨hPt, hpos, hge⟩ := hYt t ht
  exact (h A X (Yt t) (ct t) hA hX (hH t) hd hPt hpos).trans
    (Rm_mono le_rfl A hA c (ct t) hP.2.2.2.2.1 hge m)

/-- Removal of the condition `2 k ≤ d`, by padding `A` at its median. -/
theorem pad_down {k m : ℕ} (e : Fin k → ℝ) (h : PosBound k m e) {d : ℕ} (A : Mat d d)
    (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hP : Principal X Y c) :
    ∑ r, e r * change hX hY r ≤ Rm A hA c m := by
  by_cases hd : 2 * k ≤ d
  · exact limit_nonneg e h A X Y c hA hX hY hd hP
  have hkd : k ≤ d := sp_isometry_le X hP.1
  have hle : d ≤ 2 * k := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q : Mat (2 * k) d, Qᴴ * Q = 1 :=
    ⟨_, lk_isom_sub (1 : Mat (2 * k) (2 * k)) (by rw [conjTranspose_one, Matrix.one_mul])
      (Fin.castLE hle) (Fin.castLE_injective hle)⟩
  have hA' := lkPad_herm Q A hA ((eigs A hA).getD (d / 2) 0)
  have hg : ∀ (Z W : Mat d k), (Q * Z)ᴴ * (Q * W) = Zᴴ * W := by
    intro Z W
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  have hf : ∀ Z : Mat d k, (Q * Z)ᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * (Q * Z) =
      Zᴴ * A * Z := by
    intro Z
    have h1 : (Q * Z)ᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * (Q * Z) =
        Zᴴ * (Qᴴ * lkPad Q A ((eigs A hA).getD (d / 2) 0) * Q) * Z := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, lkPad_compress Q hQ]
  have hP' : Principal (Q * X) (Q * Y) c :=
    ⟨(hg X X).trans hP.1, (hg Y Y).trans hP.2.1, (hg X Y).trans hP.2.2.1, hP.2.2.2⟩
  have hX' := isHermitian_conjTranspose_mul_mul (Q * X) hA'
  have hY' := isHermitian_conjTranspose_mul_mul (Q * Y) hA'
  have hmain := limit_nonneg e h _ (Q * X) (Q * Y) c hA' hX' hY' le_rfl hP'
  have hch : change hX' hY' = change hX hY := by
    funext i
    unfold Endpoint.change
    rw [lk_eigs_congr (hf X) hX' hX, lk_eigs_congr (hf Y) hY' hY]
  rw [hch] at hmain
  refine hmain.trans (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_right (lk_pad_spread (by omega) Q hQ A hA hA' (j + 1)) (sn_nonneg c j)

/-- **Transfer.** To bound a weighted sum of changes by the first `m` terms of the right side, one
may assume `2 k ≤ d`, principal bases and positive cosines. -/
theorem transfer_pos {k m : ℕ} (hm : m ≤ k) (e : Fin k → ℝ)
    (h : ∀ {d : ℕ} (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian)
      (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
      (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), 2 * k ≤ d → Principal X Y c →
      (∀ i, 0 < c i) → ∑ r, e r * change hX hY r ≤ rhs hA hM m)
    {d : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y) :
    ∑ r, e r * change hX hY r ≤ rhs hA hM m := by
  have hpos : PosBound k m e := by
    intro d A X Y c hA hX hY hd hP hc
    have hM := isHermitian_conjTranspose_mul_self (Xᴴ * Y)
    rw [← rhs_eq_Rm A X Y c hA hP hM m hm]
    exact h A X Y c hA hX hY hM hd hP hc
  obtain ⟨X', Y', c, hX', hY', hP, hch, hr⟩ := principal_data A X Y hA hX hY hM hXX hYY
  rw [← hch, ← hr m hm]
  exact pad_down e hpos A X' Y' c hA hX' hY' hP

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.rhs_eq_Rm
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.principal_data
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.transfer_pos
