import RitzEnd.Transport

/-!
Link 7: from distinct cosines in `(0,1)` and `d ≥ 2k` to all principal frames, by compactness of
the contractions, then down to `k ≤ d < 2k` by zero rows.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. Contractions -/

theorem lkC_of_eigs {k : ℕ} (N : Mat k k) (hN : N.IsHermitian)
    (h : ∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) : LkC N := by
  obtain ⟨W, n, -, hg, -, hW2, hd⟩ := sp_diag N hN
  refine ⟨hN, fun v => ?_⟩
  have h1 : lkR v (N *ᵥ v) = ∑ j, n j * ‖spCoord W j v‖ ^ 2 := (sp_coord_form N W n hd v).symm
  have h2 : lkN v = ∑ j, ‖spCoord W j v‖ ^ 2 := (sp_coord_norm W hW2 v).symm
  rw [h1, h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖spCoord W j v‖)]
  have h3 : |n j| ≤ 1 := by
    rw [← hg j]
    exact h j
  exact mul_le_of_le_one_left (sq_nonneg _) h3

theorem eigs_of_lkC {k : ℕ} (N : Mat k k) (h : LkC N) (i : Fin k) :
    |(eigs N h.1).getD i.val 0| ≤ 1 := by
  obtain ⟨W, n, -, hg, hW1, hW2, hd⟩ := sp_diag N h.1
  obtain ⟨v, hv⟩ : ∃ v : Fin k → ℂ, v = W *ᵥ Pi.single i 1 := ⟨_, rfl⟩
  have hco : ∀ j, ‖spCoord W j v‖ ^ 2 = if j = i then (1 : ℝ) else 0 := by
    intro j
    rw [spCoord_apply, hv, mulVec_mulVec, hW1, one_mulVec, Pi.single_apply]
    split_ifs <;> simp
  have h1 : lkR v (N *ᵥ v) = n i := by
    have h' : lkR v (N *ᵥ v) = ∑ j, n j * ‖spCoord W j v‖ ^ 2 := (sp_coord_form N W n hd v).symm
    rw [h']
    simp [hco]
  have h2 : lkN v = 1 := by
    have h' : lkN v = ∑ j, ‖spCoord W j v‖ ^ 2 := (sp_coord_norm W hW2 v).symm
    rw [h']
    simp [hco]
  have h3 := h.2 v
  rw [h1, h2] at h3
  rw [hg i]
  exact h3

/-! ## 2. The limit in dimension `d ≥ 2k` -/

/-- Completion of the plane vectors to `k` orthonormal columns orthogonal to `X`. -/
theorem complete_split {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (hd : 2 * k ≤ d) : ∃ U : Mat d k, Xᴴ * U = 0 ∧ Uᴴ * U = 1 ∧
      Y = X * lkD c + U * lkD fun i => sig (c i) := by
  obtain ⟨U0, hXU, hUU, hY⟩ := frame_split X Y c hP
  have hX : Xᴴ * X = 1 := hP.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin k ⊕ Fin k → Fin d, (∀ i : Fin k, (f (Sum.inl i) : ℕ) = i) ∧
      (∀ i : Fin k, (f (Sum.inr i) : ℕ) = k + i) :=
    ⟨Sum.elim (fun i => ⟨i, by omega⟩) (fun i => ⟨k + i, by omega⟩), fun i => rfl, fun i => rfl⟩
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h
    all_goals have h' := congrArg Fin.val h
    all_goals simp only [hf1, hf2] at h'
    all_goals have ha := a.2
    all_goals have hb := b.2
    · exact congrArg Sum.inl (Fin.ext h')
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨g, hg⟩ : ∃ g : Fin k ⊕ Fin k → EuclideanSpace ℂ (Fin d),
      g = Sum.elim (lkVec X) (lkVec U0) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Set (Fin k ⊕ Fin k),
      s = {x | Sum.elim (fun _ => True) (fun i => c i < 1) x} := ⟨_, rfl⟩
  have hUX : U0ᴴ * X = 0 := by
    have h := congrArg conjTranspose hXU
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have horth : Orthonormal ℂ (s.domRestrict g) := by
    classical
    refine orthonormal_iff_ite.2 ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    show inner ℂ (g a) (g b) = _
    simp only [Subtype.mk.injEq]
    rw [hg]
    rcases a with a | a <;> rcases b with b | b
    · simp only [Sum.elim_inl, Sum.inl.injEq]
      rw [lk_inner_vec, hX, Matrix.one_apply]
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [lk_inner_vec, hXU, Matrix.zero_apply]
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [lk_inner_vec, hUX, Matrix.zero_apply]
    · have hca : c a < 1 := by
        rw [hs] at ha
        exact ha
      simp only [Sum.elim_inr, Sum.inr.injEq]
      rw [lk_inner_vec, hUU]
      by_cases hab : a = b
      · subst hab
        rw [lkD_app, if_pos hca, if_pos rfl, Complex.ofReal_one]
      · rw [lkD_ne _ hab, if_neg hab]
  obtain ⟨b, hb⟩ := extend_family f hf g s horth
  obtain ⟨u, hu⟩ : ∃ u : Fin k → EuclideanSpace ℂ (Fin d), u = fun i => b (f (Sum.inr i)) :=
    ⟨_, rfl⟩
  have huo : Orthonormal ℂ u := by
    rw [hu]
    exact b.orthonormal.comp (fun i => f (Sum.inr i))
      (fun i j h => Sum.inr_injective (hf h))
  refine ⟨lkMat u, ?_, (lk_orth (lkMat u)).1 huo, ?_⟩
  · ext i j
    rw [← lk_inner_vec, Matrix.zero_apply, lkVec_mat]
    have h2 : b (f (Sum.inl i)) = lkVec X i := by
      have h := hb (Sum.inl i) (by rw [hs]; exact trivial)
      rw [h, hg]
      rfl
    have h3 : f (Sum.inl i) ≠ f (Sum.inr j) := fun h => Sum.inl_ne_inr (hf h)
    rw [← h2, hu]
    exact b.orthonormal.2 h3
  · have h2 : (lkMat u * lkD fun i => sig (c i)) = U0 * lkD fun i => sig (c i) := by
      ext a i
      rw [mul_diagonal, mul_diagonal]
      dsimp only
      by_cases h : c i < 1
      · have h3 : b (f (Sum.inr i)) = lkVec U0 i := by
          have h' := hb (Sum.inr i) (by rw [hs]; exact h)
          rw [h', hg]
          rfl
        have h4 : lkMat u a i = U0 a i := by
          show (u i).ofLp a = _
          rw [hu]
          show (b (f (Sum.inr i))).ofLp a = _
          rw [h3]
          rfl
        rw [h4]
      · rw [le_antisymm (h1 i) (not_lt.1 h), sig_one, Complex.ofReal_zero, mul_zero, mul_zero]
    rw [h2]
    exact hY

theorem limit_step (hGen : GenericCertP) {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ)
    (A : Mat k p) (hd : 2 * k ≤ d) (h1p : 1 ≤ p) (hpk : p + 1 ≤ k) (hP : Principal X Y c)
    (hA : Aᴴ * A = 1) : CertP X Y c A := by
  obtain ⟨U, hXU, hUU, hY⟩ := complete_split X Y c hP hd
  have hX : Xᴴ * X = 1 := hP.1
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin k → ℝ, ∀ i : Fin k, γ i = ((i : ℕ) + 1) / (k + 1) :=
    ⟨_, fun i => rfl⟩
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hγ0 : ∀ i, 0 < γ i := fun i => by
    rw [hγ]
    positivity
  have hγ1 : ∀ i, γ i < 1 := fun i => by
    rw [hγ, div_lt_one hk1]
    have h : ((i : ℕ) : ℝ) < k := by exact_mod_cast i.2
    linarith
  have hγm : StrictMono γ := fun i j hij => by
    rw [hγ, hγ, div_lt_div_iff_of_pos_right hk1]
    have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    linarith
  obtain ⟨ct, hct⟩ : ∃ ct : ℝ → Fin k → ℝ, ∀ t i, ct t i = (1 - |t|) * c i + |t| * γ i :=
    ⟨_, fun t i => rfl⟩
  obtain ⟨Yt, hYt⟩ : ∃ Yt : ℝ → Mat d k, ∀ t,
      Yt t = X * lkD (ct t) + U * lkD (fun i => sig (ct t i)) := ⟨_, fun t => rfl⟩
  have habs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t| = t := fun t ht => abs_of_nonneg ht.1
  have hprin : ∀ t ∈ Set.Icc (0 : ℝ) 1, Principal X (Yt t) (ct t) := by
    intro t ht
    have ht0 := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hb0 : ∀ i, 0 ≤ ct t i := fun i => by
      rw [hct, habs t ht]
      exact add_nonneg (mul_nonneg ht1 (h0 i)) (mul_nonneg ht0 (hγ0 i).le)
    have hb1 : ∀ i, ct t i ≤ 1 := fun i => by
      rw [hct, habs t ht]
      nlinarith [mul_le_mul_of_nonneg_left (h1 i) ht1, mul_le_mul_of_nonneg_left (hγ1 i).le ht0]
    have hYY : (Yt t)ᴴ * Yt t = 1 := by
      have hUU' : Uᴴ * U = lkD fun _ : Fin k => (1 : ℝ) := by
        rw [hUU, lkD_one (fun _ : Fin k => (1 : ℝ)) fun _ => rfl]
      rw [hYt, comb_gram X U _ hX hXU hUU']
      refine lkD_one _ fun i => ?_
      nlinarith [sig_sq _ (hb0 i) (hb1 i)]
    have hXY : Xᴴ * Yt t = lkD (ct t) := by
      rw [hYt, Matrix.mul_add, ← Matrix.mul_assoc, hX, Matrix.one_mul, ← Matrix.mul_assoc, hXU,
        Matrix.zero_mul, add_zero]
    refine ⟨hX, hYY, hXY, fun i j hij => ?_, hb0, hb1⟩
    rw [hct, hct, habs t ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm hij) ht1)
      (mul_le_mul_of_nonneg_left (hγm.monotone hij) ht0)
  have hct0 : ct 0 = c := funext fun i => by
    rw [hct, abs_zero, sub_zero, one_mul, zero_mul, add_zero]
  have hY0 : Yt 0 = Y := by
    rw [hYt, hct0]
    exact hY.symm
  obtain ⟨H, hH⟩ : ∃ H : ℝ × Mat k k → Mat d d, ∀ q, H q =
      diff X (Yt q.1) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (q.2 + q.2ᴴ)) := ⟨_, fun q => rfl⟩
  have hsym : ∀ N : Mat k k, ((((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ)).IsHermitian := by
    intro N
    show (_ : Mat k k)ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Nᴴ,
      Complex.star_def, Complex.conj_ofReal]
  have hsym' : ∀ N : Mat k k, N.IsHermitian → (((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ) = N := by
    intro N hN
    rw [hN.eq, ← two_smul ℂ N, smul_smul]
    have h : (((1 / 2 : ℝ)) : ℂ) * 2 = 1 := by push_cast; norm_num
    rw [h, one_smul]
  have hHh : ∀ q, (H q).IsHermitian := fun q => by
    rw [hH]
    exact diff_herm _ _ _ _ (reflP_herm A) (hsym _)
  have hctc : ∀ i, Continuous fun t => ct t i := by
    intro i
    simp only [hct]
    fun_prop
  have hsigc : ∀ i, Continuous fun t => sig (ct t i) := by
    intro i
    have h := hctc i
    unfold sig
    fun_prop
  have hdiag : ∀ f : ℝ → Fin k → ℝ, (∀ i, Continuous fun t => f t i) →
      Continuous fun t => lkD (f t) := fun f hf =>
    Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hf i))
  have hYtc : Continuous Yt := by
    have h : Yt = fun t => X * lkD (ct t) + U * lkD (fun i => sig (ct t i)) := funext hYt
    rw [h]
    exact (continuous_const.matrix_mul (hdiag ct hctc)).add
      (continuous_const.matrix_mul (hdiag (fun t i => sig (ct t i)) hsigc))
  have hHc : Continuous H := by
    have h : H = fun q => diff X (Yt q.1) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (q.2 + q.2ᴴ)) :=
      funext hH
    rw [h]
    unfold diff
    have hY1 : Continuous fun q : ℝ × Mat k k => Yt q.1 := hYtc.comp continuous_fst
    have hN1 : Continuous fun q : ℝ × Mat k k => (((1 / 2 : ℝ)) : ℂ) • (q.2 + q.2ᴴ) :=
      by
        have h2 : Continuous fun q : ℝ × Mat k k => q.2 + q.2ᴴ :=
          continuous_snd.add continuous_snd.matrix_conjTranspose
        exact h2.const_smul (((1 / 2 : ℝ)) : ℂ)
    exact continuous_const.sub ((hY1.matrix_mul hN1).matrix_mul hY1.matrix_conjTranspose)
  have hsn : ∀ i, Continuous fun t => sn (ct t) i := by
    intro i
    unfold sn
    split_ifs with h
    · exact hsigc ⟨i, h⟩
    · exact continuous_const
  have heig : ∀ i < d, Continuous fun q => (eigs (H q) (hHh q)).getD i 0 := fun i hi =>
    lk_eigs_cont H hHc hHh i hi
  have hsum : ∀ j ≤ d,
      Continuous fun q => ∑ i ∈ Finset.range j, (eigs (H q) (hHh q)).getD i 0 := fun j hj =>
    continuous_finsetSum _ fun i hi => heig i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
  have hvs : ∀ j, Continuous fun q : ℝ × Mat k k =>
      ∑ i ∈ Finset.range j, vfun d (ct q.1) i := fun j =>
    continuous_finsetSum _ fun i _ =>
      ((hsn i).comp continuous_fst).sub ((hsn (d - 1 - i)).comp continuous_fst)
  obtain ⟨cond, hcond⟩ : ∃ cond : Set (ℝ × Mat k k), cond =
      {q | LkC q.2} ∩ {q | q.2.trace = (((k : ℝ) - 2 * p : ℝ) : ℂ)} ∩
      (⋂ j, ⋂ (_ : j ≤ d), {q | ∑ i ∈ Finset.range j, (eigs (H q) (hHh q)).getD i 0 ≤
        ∑ i ∈ Finset.range j, vfun d (ct q.1) i}) ∩
      {q | ∑ i ∈ Finset.range d, (eigs (H q) (hHh q)).getD i 0 = 0} := ⟨_, rfl⟩
  have hclosed : IsClosed cond := by
    rw [hcond]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact lkC_closed Prod.snd continuous_snd
    · exact isClosed_eq continuous_snd.matrix_trace continuous_const
    · exact isClosed_iInter fun j => isClosed_iInter fun hj => isClosed_le (hsum j hj) (hvs j)
    · exact isClosed_eq (hsum d le_rfl) continuous_const
  have hcomp : IsCompact ((Set.Icc (0 : ℝ) 1 ×ˢ {N : Mat k k | ∀ i j, ‖N i j‖ ≤ 2}) ∩ cond) :=
    (isCompact_Icc.prod (lk_box_mat 2)).of_isClosed_subset
      ((isClosed_Icc.prod (lk_box_mat 2).isClosed).inter hclosed) Set.inter_subset_left
  have hIoc : Set.Ioc (0 : ℝ) 1 ⊆
      Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ {N : Mat k k | ∀ i j, ‖N i j‖ ≤ 2}) ∩ cond) := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have ht0 := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hstrict : StrictMono (ct t) := by
      intro i j hij
      rw [hct, hct, habs t htI]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hm hij.le) ht1)
        (mul_lt_mul_of_pos_left (hγm hij) ht0)
    have hopen : ∀ i, 0 < ct t i ∧ ct t i < 1 := by
      intro i
      rw [hct, habs t htI]
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (h0 i)) (mul_pos ht0 (hγ0 i))
      · nlinarith [mul_le_mul_of_nonneg_left (h1 i) ht1, mul_lt_mul_of_pos_left (hγ1 i) ht0]
    obtain ⟨N, hN, hNc, hNt, hD, hmaj⟩ :=
      hGen X (Yt t) (ct t) A hd h1p hpk (hprin t htI) hstrict hopen hA
    have hC := lkC_of_eigs N hN hNc
    have hHN : H (t, N) = diff X (Yt t) (reflP A) N := by
      rw [hH]
      show diff X (Yt t) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ)) = _
      rw [hsym' N hN]
    obtain ⟨hle, htot⟩ := (majorized_iff X (Yt t) (ct t) (hprin t htI) _ hD).1 hmaj
    have he := lk_eigs_congr hHN (hHh (t, N)) hD
    refine ⟨(t, N), ⟨⟨htI, fun i j => lkC_entry N hC i j⟩, ?_⟩, rfl⟩
    rw [hcond]
    refine ⟨⟨⟨hC, hNt⟩, ?_⟩, ?_⟩
    · refine Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hj => ?_
      show ∑ i ∈ Finset.range j, (eigs (H (t, N)) (hHh (t, N))).getD i 0 ≤ _
      rw [he]
      exact hle j hj
    · show ∑ i ∈ Finset.range d, (eigs (H (t, N)) (hHh (t, N))).getD i 0 = 0
      rw [he]
      exact htot
  have h00 : (0 : ℝ) ∈
      Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ {N : Mat k k | ∀ i j, ‖N i j‖ ≤ 2}) ∩ cond) := by
    have h := closure_minimal hIoc (hcomp.image continuous_fst).isClosed
    rw [closure_Ioc (zero_ne_one (α := ℝ))] at h
    exact h ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨t, N⟩, ⟨-, hq⟩, ht⟩ := h00
  have ht' : t = 0 := ht
  subst ht'
  rw [hcond] at hq
  obtain ⟨⟨⟨hC, hNt⟩, hle⟩, htot⟩ := hq
  have hN : N.IsHermitian := hC.1
  have hHN : H (0, N) = diff X Y (reflP A) N := by
    rw [hH]
    show diff X (Yt 0) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ)) = _
    rw [hsym' N hN, hY0]
  have hD : (diff X Y (reflP A) N).IsHermitian := diff_herm _ _ _ _ (reflP_herm A) hN
  have he := lk_eigs_congr hHN (hHh (0, N)) hD
  refine ⟨N, hN, eigs_of_lkC N hC, hNt, hD, ?_⟩
  refine (majorized_iff X Y c hP _ hD).2 ⟨fun j hj => ?_, ?_⟩
  · have h := Set.mem_iInter.1 (Set.mem_iInter.1 hle j) hj
    change ∑ i ∈ Finset.range j, (eigs (H (0, N)) (hHh (0, N))).getD i 0 ≤
      ∑ i ∈ Finset.range j, vfun d (ct 0) i at h
    rwa [he, hct0] at h
  · change ∑ i ∈ Finset.range d, (eigs (H (0, N)) (hHh (0, N))).getD i 0 = 0 at htot
    rwa [he] at htot

/-! ## 3. Zero rows removed: `d ≤ e` -/

theorem sum_neg_reflect (f : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n)
    (h : ∑ i ∈ Finset.range n, f i = 0) :
    ∑ i ∈ Finset.range m, -f (n - 1 - i) = ∑ i ∈ Finset.range (n - m), f i := by
  have h1 : ∑ i ∈ Finset.range m, f (n - 1 - i) = ∑ i ∈ Finset.range m, f (n - m + i) := by
    rw [← Finset.sum_range_reflect (fun i => f (n - m + i)) m]
    refine Finset.sum_congr rfl fun i hi => congrArg f ?_
    have := Finset.mem_range.1 hi
    omega
  have h2 := Finset.sum_range_add f (n - m) m
  rw [show n - m + m = n by omega, h] at h2
  rw [Finset.sum_neg_distrib, h1]
  linarith

theorem descend {d e k p : ℕ} (J : Mat e d) (hJ : Jᴴ * J = 1) (X Y : Mat d k) (c : Fin k → ℝ)
    (A : Mat k p) (hA : Aᴴ * A = 1) (hP : Principal X Y c) (hC : CertP (J * X) (J * Y) c A) :
    CertP X Y c A := by
  have hg : ∀ (Z W : Mat d k), (J * Z)ᴴ * (J * W) = Zᴴ * W := by
    intro Z W
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hP' : Principal (J * X) (J * Y) c :=
    ⟨(hg X X).trans hP.1, (hg Y Y).trans hP.2.1, (hg X Y).trans hP.2.2.1, hP.2.2.2⟩
  obtain ⟨N, hN, hNc, hNt, hD', hmaj⟩ := hC
  have hD : (diff X Y (reflP A) N).IsHermitian := diff_herm _ _ _ _ (reflP_herm A) hN
  refine ⟨N, hN, hNc, hNt, hD, ?_⟩
  have hde := sp_isometry_le J hJ
  have hpad : diff (J * X) (J * Y) (reflP A) N = J * diff X Y (reflP A) N * Jᴴ := by
    unfold diff
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hcomp : Jᴴ * diff (J * X) (J * Y) (reflP A) N * J = diff X Y (reflP A) N := by
    have h : Jᴴ * (J * diff X Y (reflP A) N * Jᴴ) * J =
        (Jᴴ * J) * diff X Y (reflP A) N * (Jᴴ * J) := by
      simp only [Matrix.mul_assoc]
    rw [hpad, h, hJ, Matrix.one_mul, Matrix.mul_one]
  have hcompn : Jᴴ * (-diff (J * X) (J * Y) (reflP A) N) * J = -diff X Y (reflP A) N := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hcomp]
  have hint : ∀ i < d, (eigs _ hD).getD i 0 ≤ (eigs _ hD').getD i 0 := by
    intro i hi
    have hQ := isHermitian_conjTranspose_mul_mul J hD'
    have h := (sp_interlacing _ hD' J hJ hQ).1 i hi
    rwa [lk_eigs_congr hcomp hQ hD] at h
  have hintn : ∀ i < d, (eigs _ hD.neg).getD i 0 ≤ (eigs _ hD'.neg).getD i 0 := by
    intro i hi
    have hQ := isHermitian_conjTranspose_mul_mul J hD'.neg
    have h := (sp_interlacing _ hD'.neg J hJ hQ).1 i hi
    rwa [lk_eigs_congr hcompn hQ hD.neg] at h
  have htr : (diff X Y (reflP A) N).trace = 0 → ∑ i ∈ Finset.range d, (eigs _ hD).getD i 0 = 0 := by
    intro h
    rw [← sp_trace_eq_eigs _ hD, h, Complex.zero_re]
  have htot : ∑ i ∈ Finset.range d, (eigs _ hD).getD i 0 = 0 := by
    refine htr ?_
    have hiso : ∀ (Z : Mat d k), Zᴴ * Z = 1 → ∀ M : Mat k k, (Z * M * Zᴴ).trace = M.trace := by
      intro Z hZ M
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
    have hrank : (reflP A).trace = N.trace := by
      rw [hNt]
      unfold reflP
      rw [trace_sub, trace_smul, Matrix.trace_mul_comm, hA, trace_one, trace_one,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      push_cast
      ring
    unfold diff
    rw [trace_sub, hiso X hP.1, hiso Y hP.2.1, hrank, sub_self]
  obtain ⟨hle, htot'⟩ := (majorized_iff (J * X) (J * Y) c hP' _ hD').1 hmaj
  have hm : Monotone c := hP.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, -⟩ := proj_diag X Y c hP hrk hr
  have hz := sn_zero c h1 hr
  have hvW : ∀ n m, ∑ i ∈ Finset.range m, vfun n c i ≤ ∑ i ∈ Finset.range m, sn c i := by
    intro n m
    exact Finset.sum_le_sum fun i _ => sub_le_self _ (sn_nonneg c _)
  have hW : ∀ m, r ≤ m → ∑ i ∈ Finset.range m, sn c i = ∑ i ∈ Finset.range r, sn c i := by
    intro m hrm
    symm
    refine Finset.sum_subset (Finset.range_mono hrm) fun i _ hi => ?_
    exact hz i (by simpa using hi)
  have hA1 : ∀ j ≤ d, ∑ i ∈ Finset.range j, (eigs _ hD).getD i 0 ≤
      ∑ i ∈ Finset.range j, sn c i := by
    intro j hj
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) ((hle j (hj.trans hde)).trans (hvW e j))
    exact hint i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
  have hA2 : ∀ j ≤ d, ∑ i ∈ Finset.range j, (eigs _ hD).getD i 0 ≤
      ∑ i ∈ Finset.range (d - j), sn c i := by
    intro j hj
    have e1 : ∑ i ∈ Finset.range j, (eigs _ hD).getD i 0 =
        ∑ i ∈ Finset.range (d - j), (eigs _ hD.neg).getD i 0 := by
      have h := sum_neg_reflect (fun i => (eigs _ hD).getD i 0) d (d - j) (by omega) htot
      rw [show d - (d - j) = j by omega] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      exact (lk_eigs_neg _ hD hD.neg i (by omega)).symm
    have hm' : d - j ≤ e := le_trans (Nat.sub_le _ _) hde
    have e2 : ∑ i ∈ Finset.range (d - j), (eigs _ hD'.neg).getD i 0 =
        ∑ i ∈ Finset.range (e - (d - j)), (eigs _ hD').getD i 0 := by
      have h := sum_neg_reflect (fun i => (eigs _ hD').getD i 0) e (d - j) hm' htot'
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      exact lk_eigs_neg _ hD' hD'.neg i (by omega)
    have e3 : ∑ i ∈ Finset.range (e - (d - j)), vfun e c i =
        ∑ i ∈ Finset.range (d - j), vfun e c i := by
      have h := sum_neg_reflect (vfun e c) e (d - j) hm' (sum_vfun e c)
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [vfun_reflect c (by omega : i < e), neg_neg]
    rw [e1]
    refine le_trans (Finset.sum_le_sum fun i hi => hintn i ?_) ?_
    · have := Finset.mem_range.1 hi
      omega
    rw [e2]
    exact (hle _ (Nat.sub_le _ _)).trans (e3.le.trans (hvW e _))
  refine (majorized_iff X Y c hP _ hD).2 ⟨fun j hj => ?_, htot⟩
  have hsplit : ∑ i ∈ Finset.range j, vfun d c i = ∑ i ∈ Finset.range j, sn c i +
      ∑ i ∈ Finset.range (d - j), sn c i - ∑ i ∈ Finset.range r, sn c i := by
    have h2 : ∑ i ∈ Finset.range j, sn c (d - 1 - i) =
        ∑ i ∈ Finset.range d, sn c i - ∑ i ∈ Finset.range (d - j), sn c i := by
      have h3 : ∑ i ∈ Finset.range j, sn c (d - 1 - i) =
          ∑ i ∈ Finset.range j, sn c (d - j + i) := by
        rw [← Finset.sum_range_reflect (fun i => sn c (d - j + i)) j]
        refine Finset.sum_congr rfl fun i hi => congrArg (sn c) ?_
        have := Finset.mem_range.1 hi
        omega
      have h4 := Finset.sum_range_add (sn c) (d - j) j
      rw [show d - j + j = d by omega] at h4
      rw [h3, h4]
      ring
    unfold vfun
    rw [Finset.sum_sub_distrib, h2, hW d (by omega)]
    ring
  rw [hsplit]
  rcases le_total r j with h | h
  · rw [hW j h]
    linarith [hA2 j hj]
  · rw [hW (d - j) (by omega)]
    linarith [hA1 j hj]

/-! ## 4. All principal frames -/

theorem principalCert_of_generic (hGen : GenericCertP) : PrincipalCertP := by
  intro d k p X Y c A h1p hpk hP hA
  obtain ⟨e, hde, hke⟩ : ∃ e, d ≤ e ∧ 2 * k ≤ e :=
    ⟨max d (2 * k), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨J, hJ⟩ : ∃ J : Mat e d, Jᴴ * J = 1 :=
    ⟨_, lk_isom_sub (1 : Mat e e) (by rw [conjTranspose_one, Matrix.one_mul]) (Fin.castLE hde)
      (Fin.castLE_injective hde)⟩
  have hg : ∀ (Z W : Mat d k), (J * Z)ᴴ * (J * W) = Zᴴ * W := by
    intro Z W
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hP' : Principal (J * X) (J * Y) c :=
    ⟨(hg X X).trans hP.1, (hg Y Y).trans hP.2.1, (hg X Y).trans hP.2.2.1, hP.2.2.2⟩
  exact descend J hJ X Y c A hA hP (limit_step hGen (J * X) (J * Y) c A hke h1p hpk hP' hA)

end

end OMA.S_g_knyazev_argentati_sine.Endpoint
